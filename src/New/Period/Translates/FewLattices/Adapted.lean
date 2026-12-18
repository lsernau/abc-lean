import New.Period.AlgebraicPoint.InnerMarking
import New.Period.AlgebraicPoint.Continuity
import New.Period.Translates.FarFromCommuting.Criterion
import New.Period.Translates.FarFromCommuting.FixedSimpleIdeal
import New.Period.Translates.Components.ToralMatrix

/-!
# Matrices made from an adapted torus have two values

This file supplies the hypothesis of the count of lattices in `FewLattices.Main`. Let `U` be the
derived Mumford–Tate algebra of the point `y`, `M ⊇ U` an *envelope* (`IsEnvelope`), and `𝔢` a
simple ideal of `M_ℂ`. A matrix has *two values* `1 ≠ a` on `𝔢` (`HasTwoValues`) if it fixes a
nonzero vector in each nonzero `U`-submodule and its Killing adjoint has the eigenvalue `a` in `𝔢`.
Then it cannot commute with `U`, as its fixed vectors would fill `𝔢`; `CrudeSlice` draws the
consequence. The *lift* `L` is a point fixed by a rational torus and thought of as isogenous to `y`
modulo `p`, like the canonical lift of an ordinary elliptic curve. The adelic automorphism
`w = L.w` identifies their level structures, and `v.actionAt w` is its action on `𝔤_ℂ` through a
place `v`.

The lift is *adapted* to `M` (`IsAdapted`) if, off `p`, the image of the torus under `w` normalises
`M_ℂ`, contains a regular element `X` of the Galois Lie algebra, and commutes with the centraliser
of `X` in `M_ℂ`. Let the tower be bounded and quasi-split (`CongruenceTower.IsSmall`) and `y`
defined over a number field. Then `X` has the centraliser in `M_ℂ` of a grading `h` in the derived
Galois algebra `𝔰 ≤ U_ℂ` (`IsHull.exists_inf_kerAd_eq`, `IsAdapted.exists_grading`). In an envelope
`h` commutes with a nonzero
vector of each nonzero `U`-module in `M_ℂ`, and so does the image of the torus
(`IsAdapted.exists_mem_centralizer_torusAt`). Main result (`IsAdapted.hasTwoValues_proj`): the
projection onto the degrees in `m ℤ` for a grading in the image has the two values `1` and `0`, if
other degrees occur in `𝔢`. Two values pass to the Galois conjugates (`IsHull.hasTwoValues_conj`).
By a theorem of Tate type `h` does not commute with all of a nonzero `𝔰`-module in `M_ℂ`; this gives
a nilpotent vector in each such module that does not commute with `𝔢`
(`IsAdapted.exists_mem_degreePart`).
-/

open ConjAct Matrix Matrix.GeneralLinearGroup Submodule
open scoped Matrix.Norms.Elementwise

noncomputable section

/-- **Projections with two values.** Let the Killing form be nondegenerate, and let `ad ρ` be
diagonalisable with integer eigenvalues, the degrees. Let it map the `U`-module `N` into itself,
with a degree outside `m ℤ`, and let `ρ` commute with a nonzero vector of each nonzero submodule.
Then the projection onto the degrees in `m ℤ` has the two values `1` and `0` on `N`
(`HasTwoValues`). -/
theorem LieLattice.IsGradingElement.hasTwoValues_proj {n m : ℕ} {L : LieLattice n} {U N ρ S}
    (graded : L.IsGradingElement ρ S) (hL : L.IsKilling) (normal : ρ ∈ N.normalizer)
    (other : ¬ N ≤ L.multipleDegrees m ρ)
    (meets : ∀ I ≤ N, I ≠ ⊥ → U ≤ I.normalizer → ∃ z ∈ I, z ≠ 0 ∧ ⁅ρ, z⁆ = 0) :
    L.HasTwoValues U N 0 (L.proj (L.multipleDegrees m ρ)) where
  ne := one_ne_zero
  meets I le ne stable := by
    -- A vector that commutes with `ρ` has degree zero, so the projection fixes it.
    obtain ⟨z, hz, z_ne, commutes⟩ := meets I le ne stable
    have degree : z ∈ L.degreePart ρ 0 := L.mem_degreePart_zero.2 commutes
    exact ⟨z, hz, z_ne, by simp [graded.proj_multipleDegrees_mulVec hL degree]⟩
  exists_eigenvector := by
    -- Take a homogeneous vector `η ∈ N` whose degree `j` is not a multiple of `m`.
    obtain ⟨j, η, mem, degree, outside⟩ :
        ∃ j, ∃ η ∈ N, η ∈ L.degreePart ρ j ∧ η ∉ L.multipleDegrees m ρ := by
      by_contra! inside
      exact other (graded.le_of_forall_mem_degreePart normal inside)
    have not_dvd : ¬ (m : ℤ) ∣ j := fun dvd ↦ outside (L.mem_degrees_of_subset degree (by simpa))
    -- The projection is self-adjoint and kills `η`.
    refine ⟨η, mem, fun zero ↦ outside (by simp [zero]), ?_⟩
    rw [hL.killingAdjoint_proj, graded.proj_multipleDegrees_mulVec hL degree,
      ite_eq_right not_dvd, zero_smul]

namespace HermitianDatum

variable {n m l : ℕ} [Fact l.Prime] {D : HermitianDatum n} {T : D.CongruenceTower}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {M : Submodule ℚ (Fin n → ℚ)} {v : PadicPlace l}

local notation "𝔲" => complexSpan (derivedMumfordTateAlgebra D y)
local notation "𝔰" => CongruenceTower.derivedGaloisLieAlgebra T v y

namespace IsHull

open CongruenceTower

variable {σ : GrowthScale} {s : ℕ} (hM : D.IsHull y M) (hT : T.IsSmall σ s)
  (hy : T.IsDefinedOver k y)
include hM

/-- The derived Galois algebra lies in `𝔲`, so in the hull. -/
theorem derivedGaloisLieAlgebra_le : 𝔰 ≤ M.complexSpan :=
  (derivedGaloisLieAlgebra_le_complexSpan hM.mem).trans hM.complexSpan_le

/-- The Galois image keeps each ideal of `M_ℂ`, as it acts by inner automorphisms. -/
theorem actionAt_mulVec_mem {I u} (ideal : IsIdeal I M.complexSpan)
    (hu : u ∈ T.galoisImage k y) : ∀ a ∈ I, (v.actionAt u).1 *ᵥ a ∈ I := fun a ha ↦ by
  obtain ⟨_, -, marking⟩ := hu hM.mem
  obtain ⟨g, hg, agrees⟩ :=
    marking.actionAt_mem_innerGroup hM.isNormalisedSubalgebra hM.isSemisimpleSubalgebra v
  rw [← agrees a (ideal.le ha)]
  exact D.mulVec_mem_of_mem_elementaryGroup ideal.normalizes hg a ha

/-- If a matrix has two values on a simple ideal `𝔢` of `M_ℂ` (`HasTwoValues`), so have its Galois
conjugates, as the Galois image keeps `𝔲` and `𝔢`. -/
theorem hasTwoValues_conj {𝔢 a A u} (ideal : D.IsSimpleIdeal M.complexSpan 𝔢)
    (values : D.HasTwoValues 𝔲 𝔢 a A) (hu : u ∈ T.galoisImage k y) :
    D.HasTwoValues 𝔲 𝔢 a (toConjAct (v.actionAt u) • A) := by
  -- The automorphism `g` keeps `𝔲` and `𝔢`, and carries each eigenvector of `A` to one of
  -- `g A g⁻¹`.
  set g := v.actionAt u
  have aut : g ∈ D.autGroup ℂ := actionAt_mem_autGroup v u
  have keeps : ∀ b ∈ 𝔲, g.1 *ᵥ b ∈ 𝔲 :=
    actionAt_mulVec_mem_complexSpan (isNormalisedSubalgebra_derivedMumfordTateAlgebra hM.mem) hu
  have keeps_inv : ∀ z ∈ 𝔢, g⁻¹.1 *ᵥ z ∈ 𝔢 := by
    simpa only [map_inv] using hM.actionAt_mulVec_mem (v := v) ideal.toIsIdeal (inv_mem hu)
  have ne {z} (z_ne : z ≠ 0) : g.1 *ᵥ z ≠ 0 := (smul_ne_zero_iff_ne g).2 z_ne
  have conj (C z) : (g.1 * C * g⁻¹.1) *ᵥ g.1 *ᵥ z = g.1 *ᵥ C *ᵥ z := by
    simp only [← mulVec_mulVec, inv_mulVec_mulVec]
  change D.HasTwoValues 𝔲 𝔢 a (g.1 * A * g⁻¹.1)
  refine { values with meets S S_le S_ne stable := ?_, exists_eigenvector := ?_ }
  · -- The preimage `S'` of a nonzero submodule `S` is a nonzero submodule.
    let S' := S.comap g.1.mulVecLin
    have le : S' ≤ 𝔢 := fun z hz ↦ g.inv_mulVec_mulVec z ▸ keeps_inv _ (S_le hz)
    have image : S'.map g.1.mulVecLin = S :=
      map_comap_eq_of_surjective (mulVec_surjective_iff_isUnit.2 g.isUnit) S
    have S'_ne : S' ≠ ⊥ := fun zero ↦ S_ne (by rw [← image, zero, Submodule.map_bot])
    have normal : 𝔲 ≤ S'.normalizer := fun b hb ↦
      comap_transporter_le (fun _ _ ↦ aut.mulVec_lie ..) (stable (keeps b hb))
    -- Take the image of a fixed vector in it.
    obtain ⟨z, hz, z_ne, fixed : A *ᵥ z = z⟩ := values.meets S' le S'_ne normal
    exact ⟨g.1 *ᵥ z, hz, ne z_ne, by rw [conj, fixed]⟩
  · -- The adjoint of `g` is `g⁻¹`, so that of `g A g⁻¹` is the conjugate of that of `A`.
    have adjoint : D.killingAdjoint (g.1 * A * g⁻¹.1) = g.1 * D.killingAdjoint A * g⁻¹.1 := by
      simp only [D.isKilling.killingAdjoint_mul, D.isKilling.killingAdjoint_of_mem_autGroup, aut,
        inv_mem, inv_inv, mul_assoc]
    obtain ⟨η, mem, η_ne, eigen⟩ := values.exists_eigenvector
    exact ⟨g.1 *ᵥ η, hM.actionAt_mulVec_mem ideal.toIsIdeal hu η mem, ne η_ne,
      by rw [adjoint, conj, eigen, mulVec_smul]⟩

include hT hy

/-- **A theorem of Tate type.** Let the tower satisfy `IsSmall σ s`, let `y` be
defined over the number field `k`, and let `M` be a hull of `y` (`IsHull`). Then what commutes with
the Galois Lie algebra at a place `v` commutes with `M_ℂ`. -/
theorem centralizer_galoisLieAlgebraAt_le :
    (T.galoisLieAlgebraAt v y).centralizer ≤ M.complexSpan.centralizer := by
  rw [centralizer_galoisLieAlgebraAt hT hy, D.centralizer_piBaseChange]
  exact piBaseChange_mono hM.stabilizer_le

/-- So the Galois Lie algebra acts on `M_ℂ` through the derived Galois algebra `𝔰`. -/
theorem galoisLieAlgebraAt_le_sup : T.galoisLieAlgebraAt v y ≤ 𝔰 ⊔ M.complexSpan.centralizer :=
  (CongruenceTower.galoisLieAlgebraAt_le_sup hy).trans
    (sup_le_sup_left (hM.centralizer_galoisLieAlgebraAt_le hT hy) _)

variable (v) in
/-- No nonzero element of `M_ℂ` commutes with `𝔰`. -/
theorem disjoint_centralizer : Disjoint M.complexSpan (centralizer 𝔰) := by
  refine disjoint_def.2 fun z hz central ↦ ?_
  have commutes : T.galoisLieAlgebraAt v y ≤ D.kerAd z :=
    (hM.galoisLieAlgebraAt_le_sup hT hy).trans (sup_le central (D.centralizer_le_kerAd hz))
  exact hM.isSemisimpleSubalgebra_complexSpan.eq_zero_of_mem_centralizer hz
    (hM.centralizer_galoisLieAlgebraAt_le hT hy commutes)

/-- The centraliser in `M_ℂ` of a regular element `X` of the Galois Lie algebra is that of a grading
`η` in the derived Galois algebra `𝔰`, and each `b ∈ 𝔰` that commutes with `η` acts by a polynomial
in `ad X`. The bound for the degrees of `η` is not sharp; it matters only that it depends on nothing
but the rank `n`. -/
theorem exists_inf_kerAd_eq {X} (regular : D.IsRegularIn (T.galoisLieAlgebraAt v y) X) :
    ∃ η ∈ 𝔰, D.IsBoundedGrading (2 * n ^ 2 * (9 * n).factorial * 8 ^ n) η ∧
      M.complexSpan ⊓ D.kerAd η = M.complexSpan ⊓ D.kerAd X ∧
        𝔰 ⊓ D.kerAd η ≤ D.polynomialsIn (D.ad ℂ X) := by
  -- The derived algebra `𝔰` has no centraliser in `M_ℂ`, and `X` normalises both.
  have h𝔰 : D.IsSemisimpleSubalgebra 𝔰 := isSemisimpleSubalgebra_derivedGaloisLieAlgebra hy
  have le : 𝔰 ≤ M.complexSpan := hM.derivedGaloisLieAlgebra_le
  have free : Disjoint M.complexSpan (centralizer 𝔰) := hM.disjoint_centralizer v hT hy
  have normal : X ∈ normalizer 𝔰 ⊓ M.complexSpan.normalizer :=
    ⟨isIdeal_derivedGaloisLieAlgebra.normalizes regular.mem,
      galoisLieAlgebraAt_le_normalizer hM.isNormalisedSubalgebra regular.mem⟩
  -- Such a semisimple `X` has the same centraliser in `M_ℂ` as a bounded grading `η ∈ 𝔰`.
  obtain ⟨η, mem, graded, eq : M.complexSpan ⊓ D.kerAd η = M.complexSpan ⊓ D.kerAd X⟩ :=
    h𝔰.exists_inf_kerAd_eq D.isKilling hM.isSemisimpleSubalgebra_complexSpan le free normal
      regular.isSemisimple
  -- A `b ∈ 𝔰` that commutes with `η` commutes with `X`, so by regularity acts by a polynomial in
  -- it.
  refine ⟨η, mem, graded, eq, fun b ⟨hb, kills⟩ ↦ ?_⟩
  have commutes : b ∈ D.kerAd X := (eq.le ⟨le hb, kills⟩).2
  exact regular.ad_mem_adjoin ⟨isIdeal_derivedGaloisLieAlgebra.le hb, commutes⟩

end IsHull

namespace CongruenceTower

/-- The `l`-component of an automorphism in the group `T.K` carries a grading (an element `a` with
`ad a` diagonalisable and integer eigenvalues, the degrees) to a grading with the same bound on
degrees. -/
theorem _root_.LieLattice.IsBoundedGrading.actionAt {c a} (graded : D.IsBoundedGrading c a)
    (v : PadicPlace l) (w : T.K) : D.IsBoundedGrading c ((v.actionAt w).1 *ᵥ a) :=
  graded.map (actionAt_mem_autGroup v w)

/-- If the image of a vector under an adelic automorphism is a bounded grading, so is the vector. -/
theorem _root_.LieLattice.IsBoundedGrading.of_actionAt {c a} {w : T.K}
    (graded : D.IsBoundedGrading c ((v.actionAt w).1 *ᵥ a)) : D.IsBoundedGrading c a :=
  (v.actionAt w).inv_mulVec_mulVec a ▸ graded.map (inv_mem (actionAt_mem_autGroup v w))

namespace ToralLift

variable (L : T.ToralLift y) {ρ : Fin n → ℂ}

variable (M) in
/-- The lift `L`, a point isogenous to `y` modulo `p` with a rational torus that fixes it, is
*adapted* to the envelope `M` (`IsEnvelope`) if the following holds at each place over a prime
`l ≠ p`. The image of the torus under the isogeny (`torusAt`) normalises `M_ℂ`, contains a regular
element `X` of the Lie algebra of the `l`-adic Galois image, and commutes with the centraliser of
`X` in `M_ℂ`. In use `X` is the logarithm of Frobenius. For `M = [mt, mt] = 𝔰𝔩₂` the canonical lift
of an ordinary elliptic curve is an example, with `X` spanning the image of its torus. The structure
`AdaptedLift` of the folder `Denominator` is a stronger notion. -/
structure IsAdapted : Prop extends D.IsEnvelope y M where
  /-- The image of the torus normalises `M_ℂ`. -/
  le_normalizer {l : ℕ} [Fact l.Prime] (v : PadicPlace l) :
    l ≠ L.p → L.torusAt v ≤ M.complexSpan.normalizer
  /-- It contains a regular element `X` and commutes with the centraliser of `X` in `M_ℂ`. -/
  exists_isRegularIn {l : ℕ} [Fact l.Prime] (v : PadicPlace l) : l ≠ L.p →
    ∃ X ∈ L.torusAt v, D.IsRegularIn (T.galoisLieAlgebraAt v y) X ∧
      L.torusAt v ≤ (M.complexSpan ⊓ D.kerAd X).centralizer

namespace IsAdapted

variable {L} {σ : GrowthScale} {s : ℕ} (adapted : L.IsAdapted M)
  (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y) (l_ne : l ≠ L.p)
include adapted hT hy l_ne

variable (v) in
/-- Let the tower satisfy `IsSmall σ s`, let `y` be defined over the number field `k`,
and let the lift `L` be adapted to `M` (`IsAdapted`). At a place `v` off `p` there is a grading `h`
(`ad h` is diagonalisable with integer eigenvalues) in the derived Galois algebra `𝔰` such that the
image of the torus contains the centraliser of `h` in `𝔰`, which is therefore a Cartan subalgebra,
and commutes with the centraliser of `h` in `M_ℂ`. The regular element need not lie in `M_ℂ`, but
`h` does. -/
theorem exists_grading : ∃ h ∈ D.cocharacters 𝔰,
    𝔰 ⊓ D.kerAd h ≤ L.torusAt v ∧ L.torusAt v ≤ (M.complexSpan ⊓ D.kerAd h).centralizer := by
  -- In `M_ℂ` the centraliser of the regular element `X` is that of a grading `h`. In `𝔰` it acts by
  -- polynomials in `ad X`, so lies in the torus.
  obtain ⟨X, mem, regular, central⟩ := adapted.exists_isRegularIn v l_ne
  obtain ⟨h, h_mem, graded, eq : M.complexSpan ⊓ D.kerAd h = M.complexSpan ⊓ D.kerAd X,
      polynomial : 𝔰 ⊓ D.kerAd h ≤ D.polynomialsIn (D.ad ℂ X)⟩ :=
    adapted.exists_inf_kerAd_eq hT hy regular
  exact ⟨h, graded.mem_cocharacters h_mem, polynomial.trans (L.polynomialsIn_le_torusAt X mem),
    by rwa [eq]⟩

variable (v) in
/-- **Each module has weight zero for the torus.** In the setting of `exists_grading`, each nonzero
`[mt, mt]`-module `S` in `M_ℂ` holds a nonzero vector that commutes with the image of the torus. -/
theorem exists_mem_centralizer_torusAt {S} (le : S ≤ M.complexSpan) (ne : S ≠ ⊥)
    (stable : 𝔲 ≤ S.normalizer) : ∃ x ∈ S, x ≠ 0 ∧ x ∈ (L.torusAt v).centralizer := by
  -- A vector `x ∈ S` that commutes with the grading `h` commutes with the torus.
  obtain ⟨h, ⟨h_mem, graded⟩, -, central⟩ := adapted.exists_grading v hT hy l_ne
  obtain ⟨x, ⟨hx, commutes : x ∈ D.kerAd h⟩, x_ne⟩ :=
    adapted.exists_mem_kerAd (derivedGaloisLieAlgebra_le_complexSpan adapted.mem h_mem)
      graded.isSemisimple_ad le stable ne
  exact ⟨x, hx, x_ne, le_transporter_comm.1 central ⟨le hx, commutes⟩⟩

variable {𝔢 : Submodule ℂ (Fin n → ℂ)} (ideal : D.IsSimpleIdeal M.complexSpan 𝔢)
include ideal

omit hT hy in
variable (v) in
/-- Off `p` the image of the torus normalises `M_ℂ`, so each of its simple ideals. -/
theorem torusAt_le_normalizer : L.torusAt v ≤ 𝔢.normalizer :=
  (adapted.le_normalizer v l_ne).trans
    (adapted.isSemisimpleSubalgebra_complexSpan.normalizer_le_of_isIdeal ideal.toIsIdeal)

/-- **Two values from the torus.** In the setting of `exists_grading` let `𝔢` be a simple ideal of
`M_ℂ`, and let `ρ` lie in the complex torus of `L`, with `ad ρ`
diagonalisable with integer eigenvalues, its degrees. Let `w ρ` have a degree outside `m ℤ` on `𝔢`.
Then the conjugate by `w = L.w` of the projection onto the degrees
in `m ℤ` has the two values `1` and `0` on `𝔢` (`HasTwoValues`). For example, if `w ρ` has the
degrees `-1`, `0`, `1` on `𝔢 = 𝔰𝔩₃` and `m = 2`, the projection is the identity on a copy of `𝔤𝔩₂`
and zero on the degrees `±1`. For `m = 0` it is the projection onto the centraliser of `ρ`.
`DegreeDivisibility` uses the contrapositive to show that all degrees lie in `m ℤ`. -/
theorem hasTwoValues_proj {J} (mem : ρ ∈ L.𝔷.complexSpan) (graded : D.IsGradingElement ρ J)
    (other : ¬ 𝔢 ≤ D.multipleDegrees m (L.transport v ρ)) :
    D.HasTwoValues 𝔲 𝔢 0 (toConjAct (v.actionAt L.w) • D.proj (D.multipleDegrees m ρ)) := by
  -- Conjugation by `w` gives the projection onto the degrees in `m ℤ` for the grading `w ρ`. It
  -- lies in the image of the torus, so normalises `𝔢`.
  have aut := actionAt_mem_autGroup v L.w
  rw [D.conj_proj_degrees aut]
  have toral : L.transport v ρ ∈ L.torusAt v := mem_map_of_mem mem
  refine (graded.map aut).hasTwoValues_proj D.isKilling
    (adapted.torusAt_le_normalizer v l_ne ideal toral) other fun S le ne stable ↦ ?_
  -- A vector of the submodule `S` commutes with the torus, so with `w ρ`.
  obtain ⟨x, hx, x_ne, central⟩ :=
    adapted.exists_mem_centralizer_torusAt v hT hy l_ne (le.trans ideal.le) ne stable
  exact ⟨x, hx, x_ne, mem_centralizer_iff.1 central _ toral⟩

/-- **Nilpotent vectors in a Galois module.** Let the tower satisfy `IsSmall σ s`, and
let `y` be defined over the number field `k`. Let the lift `L` be adapted to `M`, and let `𝔢` be a
simple ideal of `M_ℂ`. At a place `v` off `p` let the derived Galois algebra `𝔰` normalise a
subspace `Q ≤ M_ℂ` that does not commute with `𝔢`. Then some `x ∈ Q` does not commute with `𝔢` and
has `⁅h, x⁆ = j x`, for an integer `j ≠ 0` and a grading `h` in the image of the torus of `L`. Such
an `x` is nilpotent. -/
theorem exists_mem_degreePart {Q} (normal : 𝔰 ≤ Q.normalizer) (moves : ¬ Q ≤ 𝔢.centralizer)
    (le : Q ≤ M.complexSpan) : ∃ h ∈ D.cocharacters (L.torusAt v), ∃ j ≠ 0,
      ∃ x ∈ Q ⊓ D.degreePart h j, x ∉ 𝔢.centralizer := by
  obtain ⟨h, ⟨mem, graded⟩, toral, central⟩ := adapted.exists_grading v hT hy l_ne
  refine ⟨h, ⟨toral ⟨mem, lie_self h⟩, graded⟩, ?_⟩
  -- If this fails, the vectors of `Q` of degree `≠ 0` commute with `𝔢`. So do those of degree zero,
  -- as we show now, hence all of `Q`.
  by_contra! kills
  refine moves <| graded.le_of_forall_mem_degreePart (normal mem) fun j x hx degree ↦ ?_
  obtain ne | rfl := ne_or_eq j 0
  · exact kills j ne x ⟨hx, degree⟩
  -- Let `x` have degree zero. Its brackets with the `b ∈ 𝔰` of each degree `i` commute with `𝔢`.
  have brackets : 𝔰 ≤ 𝔢.centralizer.comap (LieAlgebra.ad ℂ _ x) := by
    refine graded.le_of_forall_mem_degreePart
      ((isSemisimpleSubalgebra_derivedGaloisLieAlgebra hy).ad_mem h mem) fun i b hb hi ↦ ?_
    rw [mem_comap, LieAlgebra.ad_apply, lie_mem_comm]
    obtain ne | rfl := ne_or_eq i 0
    · exact kills i ne _ ⟨normal hb x hx, by simpa using D.lie_mem_degrees hi degree⟩
    -- In degree zero `b` lies in the torus, so commutes with `x`.
    rw [D.mem_degreePart_zero] at hi degree
    simp [mem_centralizer_iff'.1 (central (toral ⟨hb, hi⟩)) x ⟨le hx, degree⟩]
  -- By Tate only zero in `𝔢` commutes with `𝔰`. So `x` commutes with `𝔢`.
  exact ideal.mem_centralizer_of_lie_mem (ideal.normalizes (le hx))
    (adapted.derivedGaloisLieAlgebra_le.trans ideal.normalizes)
    ((adapted.disjoint_centralizer v hT hy).mono_left ideal.le)
    fun b hb ↦ lie_mem_comm.1 (brackets hb)

end IsAdapted

end ToralLift

end CongruenceTower

end HermitianDatum


