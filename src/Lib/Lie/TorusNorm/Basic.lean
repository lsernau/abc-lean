import Lib.Field.PointSpecialization
import Lib.Lie.Lattice.BaseChange
import Lib.Hermitian.Automorphism.RationalGroup
import Lib.Hermitian.SpecialPoint.Basic
import Lib.Lie.Grading.Commuting

/-!
# The norm of a cocharacter

This file constructs rational automorphisms that fix a point of a hermitian symmetric domain, as
norms from a number field. Here `D` is a Lie algebra `𝔤` on `ℤⁿ` with such a domain, `𝔷` a rational
torus that fixes the point `x`, `F` a number field, and `φ` runs over the embeddings `F → ℂ`. An
element `h ∈ 𝔷_F` with `ad h` diagonalisable with integer eigenvalues defines a cocharacter: `u ^ h`
is the automorphism that multiplies the eigenspace for `k` by `u ^ k` (`gradingCocharacter`).

The conjugates `φ(h)` commute, so for `u ∈ Fˣ` the product `∏_φ φ(u ^ h)` is fixed by `Aut ℂ`: it is
a rational matrix `torusNorm h u`. Its properties follow factor by factor
(`IsTorusAt.torusNorm_induction`). Its eigenvalues are the numbers `∏_φ φ(u) ^ m φ`, with the
degrees `m φ` of common eigenvectors (`IsTorusAt.torusNorm_mulVec`). `Lib.Lie.TorusNorm.Rotation`
shows that it is an automorphism of the domain that fixes `x`. For the Hodge cocharacter of a
special point this is the reflex norm.

Reference: Deligne, Variétés de Shimura: interprétation modulaire, et techniques de construction de
modèles canoniques, 1979, 2.2.2–2.2.4; cf. Orr, arXiv 1812.06819.
-/

open Matrix Submodule

noncomputable section

variable {n : ℕ} {F : Type} [Field F]

/-- The norm at `u` of the cocharacter of the grading `h`: the product `∏_φ φ(u ^ h)` over the
complex embeddings of `F`, where `u ^ h` multiplies the `k`-eigenspace of `ad h` by `u ^ k`. If the
product is not a rational matrix, the value is arbitrary. For a Hodge cocharacter it is the reflex
norm. -/
def LieLattice.torusNorm (L : LieLattice n) [NumberField F] (h : Fin n → F) (u : Fˣ) :
    GL (Fin n) ℚ :=
  Function.invFun (·.map (Rat.castHom ℂ))
    (Finset.univ.toList.map fun φ : F →+* ℂ ↦ L.gradingCocharacter (φ ∘ h) (u.map φ)).prod

namespace HermitianDatum

variable {D : HermitianDatum n} {𝔷 : Submodule ℚ (Fin n → ℚ)} {x : Fin n → ℝ} {h : Fin n → F}

/-- A vector is a cocharacter of a rational subspace if and only if a conjugate of it is one. -/
theorem comp_mem_cocharacters_iff [CharZero F] (φ : F →+* ℂ) :
    φ ∘ h ∈ D.cocharacters 𝔷.complexSpan ↔ h ∈ D.cocharacters (𝔷.piBaseChange F) :=
  and_congr (ringHom_comp_mem_piBaseChange_iff φ) (D.isGradingElement_comp_iff φ)

namespace IsTorusAt

/-- The conjugates `φ(h)` of a vector `h` of the torus commute. -/
theorem lie_comp_comp [CharZero F] (torus : D.IsTorusAt 𝔷 x) (mem : h ∈ 𝔷.piBaseChange F)
    (φ ψ : F →+* ℂ) : ⁅φ ∘ h, ψ ∘ h⁆ = 0 :=
  torus.lie_eq_zero ((ringHom_comp_mem_piBaseChange_iff φ).2 mem)
    ((ringHom_comp_mem_piBaseChange_iff ψ).2 mem)

variable [NumberField F] (torus : D.IsTorusAt 𝔷 x) (hh : h ∈ D.cocharacters (𝔷.piBaseChange F))
  (u : Fˣ)
include torus hh

/-- **The norm is the product of the conjugates.** Let `h` be a cocharacter of the torus over `F`,
with the value `u ^ h` at `u ∈ Fˣ`. Let `r` relate invertible matrices to elements of a commutative
monoid, let it hold at `1` and `1`, and let it persist when these are multiplied by `φ(u ^ h)` and
`m φ`, for each embedding `φ : F → ℂ`. Then it relates the norm of `u ^ h` to the product of the
`m φ`. -/
theorem torusNorm_induction {M : Type} [CommMonoid M] {r : GL (Fin n) ℂ → M → Prop}
    {m : (F →+* ℂ) → M} (one : r 1 1) (mul : ∀ ⦃φ : F →+* ℂ⦄ ⦃g a⦄, r g a →
      r (D.gradingCocharacter (φ ∘ h) (u.map φ) * g) (m φ * a)) :
    r ((D.torusNorm h u).map (Rat.castHom ℂ)) (∏ φ, m φ) := by
  -- The factors `f φ` commute, and an automorphism `σ` of `ℂ` permutes them.
  let f (φ : F →+* ℂ) := D.gradingCocharacter (φ ∘ h) (u.map φ)
  have commute (φ ψ) : Commute (f φ) (f ψ) := .units_of_val <|
    (hh.2.comp ψ).commute_gradingCocharacter <| .symm <| (hh.2.comp φ).commute_gradingCocharacter <|
      D.commute_ad_of_lie_eq_zero (torus.lie_comp_comp hh.1 ψ φ)
  let N := (Finset.univ.toList.map f).prod
  have fixed (σ : ℂ ≃+* ℂ) : N.map σ.toRingHom = N := by
    let e : Equiv.Perm (F →+* ℂ) := .ofBijective σ.toRingHom.comp <|
      Finite.injective_iff_bijective.1 fun _ _ ↦ (RingHom.cancel_left σ.injective).1
    have permutes : GeneralLinearGroup.map σ.toRingHom ∘ f = f ∘ e :=
      funext fun φ ↦ (hh.2.comp φ).map_gradingCocharacter ..
    have reorder : (Finset.univ.toList.map e).Perm Finset.univ.toList := by
      simp [← Multiset.coe_eq_coe, ← Multiset.map_coe]
    rw [map_list_prod, List.map_map, permutes, ← List.map_map]
    exact (reorder.map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall commute))
  -- So their product `N` is rational.
  have rational : ∃ α : GL (Fin n) ℚ, α.map (Rat.castHom ℂ) = N :=
    N.exists_map_eq_of_forall_mem_range _ fun i j ↦
      Complex.mem_range_of_forall_ringEquiv_eq _ fun σ _ ↦ congr($(fixed σ) i j)
  rw [show (D.torusNorm h u).map _ = N from Function.invFun_eq rational, ← Finset.prod_map_toList]
  exact List.prod_hom_rel _ one mul

/-- The norm of `u ^ h` multiplies a common eigenvector of the `ad φ(h)`, of degrees `m φ`, by
`∏_φ φ(u) ^ m φ`. -/
theorem torusNorm_mulVec {v} {m : (F →+* ℂ) → ℤ}
    (degree : ∀ φ : F →+* ℂ, v ∈ D.degreePart (φ ∘ h) (m φ)) :
    (D.torusNorm h u).1.map (↑) *ᵥ v = (∏ φ, φ u.1 ^ m φ) • v := by
  have factor (φ : F →+* ℂ) : (D.gradingCocharacter (φ ∘ h) (u.map φ)).1 *ᵥ v = φ u ^ m φ • v :=
    D.gradingCocharacter_mulVec (hh.2.comp φ) (degree φ)
  exact torus.torusNorm_induction hh u (r := fun g c ↦ g.1 *ᵥ v = c • v) (by simp)
    fun φ g c eq ↦ by simp [← mulVec_mulVec, eq, mulVec_smul, factor, smul_smul, mul_comm]

/-- **Eigenvalues on an invariant subspace.** Let the `ad φ(h)` act on the columns of `B` by
matrices that are diagonal in one basis `P`, with integer entries `w j φ`. Then so does the norm of
`u ^ h`, with the entries `∏_φ φ(u) ^ w j φ`. -/
theorem torusNorm_mul_eq_mul_conjDiagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix (Fin n) ι ℂ} {P : GL ι ℂ} {w : ι → (F →+* ℂ) → ℤ}
    (acts : ∀ φ : F →+* ℂ, D.ad ℂ (φ ∘ h) * B = B * conjDiagonal P (w · φ)) :
    (D.torusNorm h u).1.map ((↑) : ℚ → ℂ) * B = B * conjDiagonal P fun j ↦ ∏ φ, φ u.1 ^ w j φ :=
  -- The matrix `B` maps the columns of `P` to common eigenvectors.
  mul_eq_mul_conjDiagonal_iff.2 fun j ↦ torus.torusNorm_mulVec hh u fun φ ↦
    D.mem_degreePart.2 (mul_eq_mul_conjDiagonal_iff.1 (acts φ) j)

/-- In a basis `P` in which each `ad φ(h)` is diagonal with integer entries `w i φ`, the norm of
`u ^ h` is diagonal with entries `∏_φ φ(u) ^ w i φ`. -/
theorem torusNorm_eq_conjDiagonal {P : GL (Fin n) ℂ} {w : Fin n → (F →+* ℂ) → ℤ}
    (diagonal : ∀ φ : F →+* ℂ, D.ad ℂ (φ ∘ h) = conjDiagonal P (w · φ)) :
    (D.torusNorm h u).1.map (↑) = conjDiagonal P fun i ↦ ∏ φ, φ u.1 ^ w i φ := by
  simpa using torus.torusNorm_mul_eq_mul_conjDiagonal hh u (B := 1) (P := P) (w := w) (by simpa)

end IsTorusAt

end HermitianDatum

