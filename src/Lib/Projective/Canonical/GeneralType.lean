import Lib.Pluricanonical.Values
import Lib.Pluricanonical.GeneralType
import Lib.Pluricanonical.Transport
import Lib.Projective.Variety

/-!
# Pluricanonical forms given by their coefficients

Here `K` is a function field over `k` in characteristic zero, `z` is a transcendence basis, and the
derivations `D` are the `∂/∂zᵢ`. An element `g` of `K` stands for the form `g (dz₁ ∧ ⋯ ∧ dzₙ)^m`,
and `IsRegularCoefficient` says that this form has no pole at any discrete valuation ring
containing `k`. If `g ≠ 0` and the `g zᵢ` are regular in this sense, then `K` is of general type
(`isGeneralType_of_isRegularCoefficient`), because the local rings of prime divisors are such
rings. This is used in `Lib.Projective.Canonical.Uniqueness`.
-/

namespace FunctionField

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {z : Fin n → K}

/-- The determinant of the matrix `(Dᵢ uⱼ)` is the Jacobian `jacobian D u`. -/
theorem det_derivation_eq_jacobian (D : Fin n → Derivation k K K) (u : Fin n → K) :
    (Matrix.of fun i j ↦ D i (u j)).det = jacobian D u :=
  (Matrix.det_transpose _).symm

variable [CharZero k]

/-- In characteristic zero, a form with regular coefficient takes regular values on regular vector
fields at each discrete valuation ring that contains `k`. -/
theorem mem_formsAt_of_regular (hz : IsTranscendenceBasis k z) {g : K}
    (hg : IsRegularCoefficient (partials k z) m g)
    (O : ValuationSubring K) (discrete : IsDiscreteValuationRing O) (hO : O.IsOver k) :
    g ∈ formsAt k ∅ O z m := by
  -- The form is `a (du)^m` with `a` and `u` in `O`.
  obtain ⟨a, u, rfl⟩ := hg O discrete hO
  rw [det_derivation_eq_jacobian]
  exact mul_jacobian_pow_mem_formsAt hz a.2 (u · |>.2)

/-- Let `K / k` be finitely generated with the transcendence basis `z`. If `g ≠ 0` and the forms
`g (dz)^m` and `g zᵢ (dz)^m` are regular at all discrete valuation rings over `k`, then `K` is of
general type. -/
theorem isGeneralType_of_isRegularCoefficient (fg : Algebra.EssFiniteType k K)
    (hz : IsTranscendenceBasis k z) {g : K} (g_ne : g ≠ 0)
    (regular : IsRegularCoefficient (partials k z) m g)
    (regular_mul : ∀ i, IsRegularCoefficient (partials k z) m (g * z i)) : IsGeneralType k K := by
  -- Take the form with the coefficient `g`. Divisorial valuation rings are discrete.
  obtain ⟨coeff, values⟩ : ∃ coeff : PluriForm k K n m ≃ₗ[K] K, ∀ u : Fin m → Fin n → K,
      coeff (PiTensorProduct.tprod K fun e ↦ topWedge k (u e)) =
        ∏ e, jacobian (partials k z) (u e) := hz.exists_linearEquiv_pluriForm m
  have form {f : K} (hf : IsRegularCoefficient (partials k z) m f) {O : ValuationSubring K}
      (hO : IsDivisorial k O) : IsRegularOn O (coeff.symm f) := by
    obtain ⟨a, u, rfl⟩ := hf O hO.isDiscreteValuationRing hO.isOver
    refine ⟨1, fun _ ↦ a, fun _ _ i ↦ u i, fun _ ↦ a.2, fun _ _ i ↦ (u i).2, coeff.injective ?_⟩
    simp [values fun _ i ↦ u i, det_derivation_eq_jacobian]
  refine ⟨fg, n, m, z, coeff.symm g, hz, coeff.symm.map_ne_zero_iff.2 g_ne,
    fun O hO ↦ ⟨form regular hO, fun i ↦ ?_⟩⟩
  rw [← map_smul, smul_eq_mul, mul_comm]
  exact form (regular_mul i) hO

end FunctionField
