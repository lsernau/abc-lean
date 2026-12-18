import Lib.NumberField.House.Bounds
import Lib.PowerSeries.Majorant

/-!
# Polynomials over `ℤ` with prescribed Taylor coefficients at an algebraic integer

This file finds polynomials over `ℤ` with bounded coefficients whose first `m` Taylor coefficients
at an algebraic integer `θ` are prescribed, up to a fixed linear map (Hermite interpolation). Here
`θ` generates a Galois number field `F` of degree `d`. The norm of an integer of `F` is its *house*,
the largest absolute value of its conjugates, and the norm of a vector is the largest norm of an
entry.

For every vector `V` of `m` integers of `F`, some polynomial over `ℤ` of degree less than `d m` with
coefficients at most `K ^ m ‖V‖` has the Taylor coefficients `T V`
(`exists_bounded_hermite_interpolation`). Here `K` depends on `θ` only, and `T` is a nonsingular
triangular matrix independent of `V`. The polynomial is the sum of the conjugates of
`∑ₗ Vₗ (X - θ) ^ l g ^ m`, where `g` is the product of the `X - σ θ` over the automorphisms `σ ≠ 1`:
the other conjugates vanish at `θ` to the order `m`. Used in `New.Zeta.HeightUpperBound.Integers`.
-/

open Function Polynomial NumberField Finset Module Matrix
open scoped House NNReal

namespace ParabolicBundle

variable {F : Type} [Field F] [NumberField F] {θ : 𝓞 F} {m : ℕ}

local notation "d" => finrank ℚ F

/-- Let `q` vanish to the order `m` at `σ θ` for all automorphisms `σ ≠ 1`. The sum of the
conjugates of `q` has the same first `m` Taylor coefficients at `θ`. -/
theorem taylor_sum_smul_coeff {q : (𝓞 F)[X]}
    (dvd : ∀ σ : Gal(F/ℚ), σ ≠ 1 → (X - C (σ • θ)) ^ m ∣ q) {k : ℕ} (lt : k < m) :
    (taylor θ (∑ σ : Gal(F/ℚ), σ • q)).coeff k = (taylor θ q).coeff k := by
  -- All conjugates but `q` vanish at `θ` to the order `m`.
  have vanishes (σ : Gal(F/ℚ)) (ne : σ ≠ 1) : (taylor θ (σ • q)).coeff k = 0 := by
    have order : (X - C θ) ^ m ∣ σ • q := by
      simpa [smul_sub]
        using map_dvd (MulSemiringAction.toRingHom _ (𝓞 F)[X] σ) (dvd σ⁻¹ (inv_ne_one.2 ne))
    exact X_pow_dvd_iff.1 (X_sub_C_pow_dvd_iff.1 order) k lt
  simp [Fintype.sum_eq_single 1 vanishes]

/-- **Hermite interpolation over `ℤ`, with a bound.** Let the `d` conjugates of `θ` be distinct.
There is a constant `K`, and for all `m` there is a lower triangular `m × m` matrix `T` over `𝓞 F`
with nonzero determinant, with the following property. For every vector `V` of integers of `F`, the
vector `T V` consists of the first `m` Taylor coefficients at `θ` of a polynomial `Z` of degree
less than `d m`, whose coefficients are rational integers (they lie in the least subring `⊥`) of
absolute value at most `K ^ m ‖V‖`. -/
theorem exists_bounded_hermite_interpolation [IsGalois ℚ F]
    (injective : Injective fun σ : Gal(F/ℚ) => σ • θ) : ∃ K : ℝ≥0, ∀ m : ℕ,
    ∃ T : Matrix (Fin m) (Fin m) (𝓞 F), T.det ≠ 0 ∧ T.IsLowerTriangular ∧
      ∀ V, ∃ Z : (𝓞 F)[X], Z.degree < (d * m : ℕ) ∧
        (∀ i, ‖Z.coeff i‖ ≤ K ^ m * ‖V‖ ∧ Z.coeff i ∈ (⊥ : Subring _)) ∧
        ∀ k : Fin m, (taylor θ Z).coeff k = (T *ᵥ V) k := by
  -- The polynomial `g` has the `d - 1` other conjugates of `θ` as its roots.
  classical
  let g := Lagrange.nodal (univ.erase 1) fun σ : Gal(F/ℚ) => σ • θ
  have degree_g : g.natDegree + 1 = d := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    simpa [g] using card_erase_add_one (mem_univ (1 : Gal(F/ℚ)))
  have value_ne : g.eval θ ≠ 0 := Lagrange.eval_nodal_not_at_node fun σ mem => by
    simpa using injective.ne (ne_of_mem_erase mem).symm
  -- The polynomials `p l` have coefficients at most `K ^ m`. The columns of `T` are their Taylor
  -- coefficients at `θ`; the diagonal entries are `g(θ) ^ m`.
  obtain ⟨K, coeff_le⟩ := exists_norm_coeff_pow_mul_pow_le (X - C θ) g
  refine ⟨2 ^ d * K, fun m => ?_⟩
  let p (l : Fin m) := (X - C θ) ^ l.1 * g ^ m
  let T : Matrix (Fin m) (Fin m) (𝓞 F) := .of fun k l => (taylor θ (p l)).coeff k
  have entry (k l) : T k l = if l ≤ k then (taylor θ g ^ m).coeff (k - l) else 0 := by
    simp [T, p, coeff_X_pow_mul']
  have triangular : T.IsLowerTriangular := fun k l lt => (entry k l).trans (ite_eq_right lt.not_ge)
  have det_ne : T.det ≠ 0 := triangular.det_ne_zero_iff.2 fun k => by
    simp [entry, coeff_zero_eq_eval_zero, taylor_eval, value_ne]
  refine ⟨T, det_ne, triangular, fun V => ?_⟩
  -- Let `q` be the combination of the `p l` with the coefficients `V l`. The sum `Z` of its
  -- conjugates has the traces of the coefficients of `q` as its coefficients.
  let q := ∑ l, C (V l) * p l
  let Z := ∑ σ : Gal(F/ℚ), σ • q
  have trace (i) : Z.coeff i = Algebra.trace ℤ _ (q.coeff i) := by
    ext
    simpa [Z, ← Algebra.coe_trace_int]
      using! (trace_eq_sum_automorphisms (K := ℚ) (q.coeff i : F)).symm
  refine ⟨Z, (degree_lt_iff_coeff_zero ..).2 fun i le => ?degree,
    fun i => ⟨?size, by simp [trace]⟩, fun k => ?jets⟩
  case degree =>
    have degree_lt (l) : (p l).natDegree < d * m := by
      grw [natDegree_mul_le, natDegree_pow_le, natDegree_pow_le, natDegree_X_sub_C, ← degree_g]
      lia
    have zero (l) : (p l).coeff i = 0 := coeff_eq_zero_of_natDegree_lt ((degree_lt l).trans_le le)
    simp [trace, q, zero]
  case size =>
    have term_le (l) : ‖(C (V l) * p l).coeff i‖ ≤ ‖V‖ * K ^ m := by
      grw [coeff_C_mul, norm_mul_le, norm_le_pi_norm V, coeff_le l m i l.2.le]
    calc _ ≤ d * ‖q.coeff i‖ := by
          simpa [trace, House.norm_eq_house, ← Algebra.coe_trace_int]
            using abs_trace_le_finrank_mul_house (q.coeff i : F)
      _ ≤ (d * m : ℕ) * K ^ m * ‖V‖ := by
          grw [finsetSum_coeff, norm_sum_le, term_le, Fin.sum_const]
          exact le_of_eq (by push_cast; ring)
      _ ≤ _ := by
          grw [Nat.lt_two_pow_self.le (a := d * m)]
          simp [mul_pow, pow_mul]
  case jets =>
    have order (σ : Gal(F/ℚ)) (ne : σ ≠ 1) := calc (X - C (σ • θ)) ^ m
      _ ∣ g ^ m := pow_dvd_pow_of_dvd (Lagrange.X_sub_C_dvd_nodal _ (by simpa)) m
      _ ∣ q := dvd_sum fun l _ => (dvd_mul_left ..).mul_left _
    calc _ = (taylor θ q).coeff k := taylor_sum_smul_coeff order k.2
      _ = ∑ l, V l * (taylor θ (p l)).coeff k := by simp [q]
      _ = (T *ᵥ V) k := sum_congr rfl fun l _ => mul_comm ..

end ParabolicBundle
