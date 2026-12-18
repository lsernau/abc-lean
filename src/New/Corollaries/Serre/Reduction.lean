import Lib.Modular.Galois.TorsionRepresentation
import New.Corollaries.Serre.Conjugates

/-!
# From a curve whose image does not contain `SL₂` to a point of small image

This is the first step of the proof of Serre uniformity from `abc`: it replaces a counterexample by
a well chosen curve of its isogeny class, given as a point `P` of the upper half-plane.

Let `W` be an elliptic curve over a number field `F` of degree `d`, without complex multiplication
over `ℂ`, and let `p ≥ 5` be a prime with `p > 2 d`. The curve has *large image* (`HasLargeImage`)
if the Galois image on the `p`-torsion contains `SL₂(𝔽_p)`, and is `GL₂(𝔽_p)` when `p` does not
divide the discriminant of `F`. If `W` does not have large image, there is a *point of small image*
`P` (`SmallImagePoint`) such that `j P` has at most `d` conjugates (`exists_smallImagePoint`). This
bound is all that `Serre.Main` keeps of `W`.

Idea: the determinant is the cyclotomic character, so the claim on `GL₂` follows from the first,
and the image of `W` does not contain `SL₂(𝔽_p)`. After Elkies, take `P` isogenous to `W` and
*central*: no isogeny of square degree leads to a conjugate with another `j`. An automorphism over
`F` fixes `W`, so it moves `P` by an isogeny of square degree; hence `j P ∈ F`. As `p > 2 d`, the
image of `P` over `ℚ(j P)` does not contain `SL₂(𝔽_p)` either.
-/

open UpperHalfPlane Matrix Modular NumberField IsDedekindDomain Module
open WeierstrassCurve
open scoped Classical MatrixGroups Nat

namespace Serre

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]

/-- The curve `W` over `F` has *large image* at `p`: in some basis `e` of the `p`-torsion over the
algebraic closure, the Galois image `torsionImage e` contains `SL₂(𝔽_p)`, and it is `GL₂(𝔽_p)` if
`p` does not divide the discriminant of `F`. It is the conclusion of Serre uniformity, with both
cases in one basis. -/
def HasLargeImage (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ W.GeometricPoint, IsTorsionBasis e ∧
    GeneralLinearGroup.det.ker ≤ torsionImage e ∧ (¬(p : ℤ) ∣ discr F → torsionImage e = ⊤)

/-- **Reduction to a point of small image.** Let `W` be an elliptic curve without complex
multiplication over `F`, and let `p ≥ 5` be a prime larger than `2 [F : ℚ]` at which `W` does not
have large image. Then there is a point of small image `P` at `p` with at most `[F : ℚ]`
conjugates. -/
theorem exists_smallImagePoint {W : WeierstrassCurve F} [W.IsElliptic] (five_le : 5 ≤ p)
    (hF : 2 * finrank ℚ F < p) (hW : ¬W.HasComplexMultiplication) (small : ¬HasLargeImage W p) :
    ∃ S : SmallImagePoint p, S.conjugates.card ≤ finrank ℚ F := by
  -- Let `τ` uniformise `W`, with the torsion basis `e`. The Galois image misses `SL₂`.
  let _ : Algebra F ℂ := (Classical.arbitrary (F →+* ℂ)).toAlgebra
  obtain ⟨τ, j_eq⟩ := jInvariant_surjective (algebraMap F ℂ W.j)
  obtain ⟨hτ, e, he, galois⟩ := exists_torsionRep hW j_eq p
  have misses : ¬GeneralLinearGroup.det.ker ≤ torsionImage e := fun contains ↦
    small ⟨e, he, contains, eq_top_of_ker_det_le galois contains⟩
  -- A central point `P` of the isogeny class has `j P ∈ F`, and its image misses `SL₂` too.
  obtain ⟨P, A, hA, isCentral⟩ :=
    hτ.exists_isCentral (j_eq ▸ (IsAlgebraic.of_finite ℚ W.j).algebraMap)
  obtain ⟨j, hj⟩ : ∃ j, algebraMap F ℂ j = jInvariant P :=
    IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun σ ↦
      isCentral.map_eq (σ := σ.toRingEquiv) hA.isIsogenousInDegree (by simp [j_eq])
  let S : SmallImagePoint p :=
    { five_le, P, isCentral
      nonCM := hτ.of_isIsogeny hA
      isAlgebraic := hj ▸ (IsAlgebraic.of_finite ℚ j).algebraMap
      not_ker_det_le := mt (ker_det_le_of_isIsogeny galois hτ hF hA) misses }
  exact ⟨S, S.card_conjugates_le hj⟩

end Serre
