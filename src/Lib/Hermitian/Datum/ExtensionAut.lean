import Lib.Hermitian.Adele.Away
import Lib.Hermitian.SpecialPoint.TorusAtPoint
import Lib.Hermitian.Datum.Extension

/-!
# Automorphisms of a Weil restriction

This file constructs automorphisms of a hermitian datum extended to a totally real field. Let `𝔤` be
the Lie algebra of a datum `D` (`HermitianDatum`: the analogue of an adjoint Shimura datum with a
lattice). The data
`E` (`WeilRestriction`) give a totally real number field `F ⊂ ℂ`, and `𝔤 ⊗ F` viewed over `ℚ` is
again a datum, the Weil restriction `E.datum`. Its complexification is a product of copies of `𝔤_ℂ`,
one for each embedding `ψ` of `F`, with projections `evalAt ψ`, and a point `x` has the diagonal
image `x ⊗ 1`.

An automorphism `g` of `𝔤` extends to `g ⊗ 1` (`extendHom`), which preserves the domain if `g` does
and has the common denominator and congruence level of `g` (`isHecke_extendHom`,
`extendAut_mem_congruenceSubgroup`). `New.Period` uses this.
-/

open Matrix NumberField

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

namespace WeilRestriction

variable (E : D.WeilRestriction) {K : Type} [CommRing K]

/-! ### Extension of automorphisms -/

variable (K) in
/-- The homomorphism `g ↦ g ⊗ 1` from the invertible matrices on `𝔤` to those on `𝔤 ⊗ F`, over a
ring `K`; it transports rational, integral and adelic automorphisms to the extended datum. -/
def extendHom : GL (Fin n) K →* GL (Fin E.lieDim) K :=
  Units.map (tensorOne finProdFinEquiv).toMonoidHom

@[simp] theorem coe_extendHom (g : GL (Fin n) K) :
    (E.extendHom K g).1 = tensorOne finProdFinEquiv g.1 := rfl

/-- Extension commutes with a change `κ` of the ring of coefficients. -/
theorem map_extendHom {K' : Type} [CommRing K'] (κ : K →+* K') (g : GL (Fin n) K) :
    GeneralLinearGroup.map κ (E.extendHom K g) = E.extendHom K' (g.map κ) :=
  Units.ext (map_tensorOne κ.map_zero)

/-- The map `g ⊗ 1` acts as `g` on the copy of `𝔤` indexed by any embedding `ψ` of `F`. -/
theorem evalAt_mul_tensorOne {K : Type} [Field K] (ψ : E.F →+* K) (g : Matrix (Fin n) (Fin n) K) :
    E.evalAt ψ * tensorOne (finProdFinEquiv (n := Module.finrank ℚ E.F)) g = g * E.evalAt ψ := by
  -- Either side takes `eⱼ ⊗ bₐ` to `ψ(bₐ) g eⱼ`.
  ext i p
  rw [Matrix.mul_apply, sum_evalAt_mul]
  simp [Matrix.mul_apply, evalAt_apply, tensorOne_apply, blockDiagonal_apply, mul_comm]

/-- The map `β ⊗ 1` takes `z ⊗ 1` to `β z ⊗ 1`. -/
theorem tensorOne_mulVec_diagonalPoint (β : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    tensorOne finProdFinEquiv β *ᵥ E.diagonalPoint z = E.diagonalPoint (β *ᵥ z) := by
  -- A real vector is determined by its complex components. Each component of either side is `β z`,
  -- as `β ⊗ 1` acts on it as `β` and the diagonal embedding as `1`.
  refine Complex.ofRealHom.injective.comp_left (E.eq_of_eval_mulVec_eq fun σ ↦ ?_)
  simp only [RingHom.comp_mulVec, map_tensorOne (map_zero _), mulVec_mulVec _ (E.eval σ),
    evalAt_mul_tensorOne]
  simp [Matrix.mul_assoc]

/-- The diagonal embedding intertwines a rational matrix `g` with `g ⊗ 1` on real points. -/
theorem diagonal_mulVec_ratAct (g : GL (Fin n) ℚ) (z : Fin n → ℝ) :
    E.diagonalPoint (g • z) = E.extendHom ℚ g • E.diagonalPoint z :=
  (E.tensorOne_mulVec_diagonalPoint ..).symm.trans
    (congrArg (· *ᵥ _) (map_tensorOne Rat.cast_zero).symm)

/-- If `β` is an automorphism of `𝔤_ℝ` that preserves the domain, then `β ⊗ 1` is one for the
extended datum: it preserves brackets, as it acts as `β` on each component, and maps the base
point to the diagonal image of a point of the domain. -/
theorem isRealAut_tensorOne {β : Matrix (Fin n) (Fin n) ℝ} (hβ : D.IsRealAut β) :
    E.datum.IsRealAut (tensorOne finProdFinEquiv β) := by
  have hom : E.datum.IsEndomorphism (tensorOne finProdFinEquiv β) :=
    E.isHom_of_evalAt Complex.ofRealHom fun φ ↦ by
      rw [map_tensorOne (map_zero _), evalAt_mul_tensorOne]
      exact (hβ.isHom.map _).mul (E.isHom_evalAt _)
  have mem : tensorOne finProdFinEquiv β *ᵥ E.diagonalPoint D.base ∈ E.datum.domain := by
    rw [tensorOne_mulVec_diagonalPoint]
    exact E.mapsTo_diagonal (hβ.mapsTo base_mem_domain)
  exact isRealAut_of_mulVec_mem ⟨hβ.isUnit.map _, hom⟩ base_mem_domain mem

/-- If `g` is a rational automorphism that preserves the domain, then so is `g ⊗ 1`. -/
theorem extendHom_mem_rationalGroup {g : GL (Fin n) ℚ} (hg : g ∈ D.rationalGroup) :
    E.extendHom ℚ g ∈ E.datum.rationalGroup :=
  (map_tensorOne Rat.cast_zero).symm.subst (E.isRealAut_tensorOne hg)

/-- If `g` is a rational automorphism that preserves the domain, with `N g` and `N g⁻¹` integral
(`IsHecke`), then the same is true of `g ⊗ 1`. -/
theorem isHecke_extendHom {N : ℕ} {g : GL (Fin n) ℚ} (hg : D.IsHecke N g) :
    E.datum.IsHecke N (E.extendHom ℚ g) := by
  -- At each prime `l` the condition concerns the entries of `g ⊗ 1` and of its inverse `g⁻¹ ⊗ 1`.
  refine ⟨hg.pos, E.extendHom_mem_rationalGroup hg.mem, fun l _ ↦ ?_⟩
  have integral := hg.hasDenominator l
  simp only [isBoundedWithInverse_inv_norm_natCast_iff hg.pos, E.map_extendHom, ← map_inv,
    coe_extendHom, tensorOne_apply, reindex_apply, submatrix_apply, blockDiagonal_apply]
    at integral ⊢
  intro p q
  split_ifs
  · -- In a diagonal block they are entries of `g` and `g⁻¹`.
    exact integral p.divNat q.divNat
  · -- Elsewhere they are zero.
    simp

/-- The extension `γ ⊗ 1` of an integral automorphism `γ`. -/
def extendAut (γ : D.aut) : E.datum.aut :=
  ⟨E.extendHom ℤ γ, mem_aut_iff.2 ((map_tensorOne Int.cast_zero).symm.subst
    (E.isRealAut_tensorOne (isRealAut_coe γ)))⟩

/-- Extension maps the principal congruence subgroup of level `M` of the datum into that of the
extended datum. -/
theorem extendAut_mem_congruenceSubgroup {M : ℕ} {γ : D.aut} (hγ : γ ∈ D.congruenceSubgroup M) :
    E.extendAut γ ∈ E.datum.congruenceSubgroup M :=
  map_tensorOne_eq_one hγ Int.cast_zero

/-- If an adelic matrix `a` lies in `GL(ℤ̂)` and is congruent to one modulo `M`, so is `a ⊗ 1`. -/
theorem extendHom_mem_adelicLevel {M : ℕ} [NeZero M] {a : GL (Fin n) FiniteAdele}
    (mem : a ∈ FiniteAdele.congruenceSubgroup _ M) :
    E.extendHom _ a ∈ FiniteAdele.congruenceSubgroup _ M := by
  obtain ⟨v, rfl, congr⟩ := FiniteAdele.mem_congruenceSubgroup_iff_exists_profinite.1 mem
  rw [← E.map_extendHom, FiniteAdele.map_ofProfinite_mem_congruenceSubgroup_iff, coe_extendHom,
    map_tensorOne_eq_one congr]

end WeilRestriction

end HermitianDatum
