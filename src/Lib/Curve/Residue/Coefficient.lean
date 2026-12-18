import Lib.Curve.Differential.Expansion
import Lib.Curve.Residue.Tate

/-!
# Residues as Laurent coefficients

This file identifies Tate's residue, which is defined as a trace, with the classical residue of a
Laurent series. Here `K` is a function field of one variable over a perfect field `k`, and `P` is a
place of degree one. The residue of `ω` at `P` is the coefficient of `X⁻¹` in `ω / dX`, for any
expansion of `K` in Laurent series at `P` (`Place.res_eq_coeff`). The reason is that, for a
uniformiser `u`, both vanish on regular forms and on `du / uⁿ`, `n ≥ 2`, and are one on `du / u`.
For algebraically closed `k` also `res (df / f) = ord f`, which gives the argument principle
(`finsum_res_inv_smul_diff`).

Used for polar parts (`Lib.Curve.Divisor.PolarPart`) and for duality on models
(`Lib.StableReduction.Models.Duality`), among others.

Reference: Tate, Residues of differentials on curves, Ann. ENS 1968, Thm 2; Stichtenoth, Algebraic
Function Fields and Codes, 1993, ch. 4.
-/

open WithZero
open scoped LaurentSeries

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] [PerfectField k]

namespace Place

variable {P : Place k K}

/-- At a place `P` of degree one, `res (f ω) = f(P) res ω` if `f` is regular at `P` and `ω` has at
most a simple pole there. -/
theorem res_smul_of_simple_pole (hP : P.deg = 1) {f : K} (hf : P.1 f ≤ 1) {ω : Ω[K⁄k]}
    (hω : -1 ≤ P.ordForm ω) : P.res (f • ω) = P.value f * P.res ω := by
  obtain rfl | ω_ne := eq_or_ne ω 0
  · simp
  -- The function `f - f(P)` vanishes at `P`, so `(f - f(P)) ω` has no residue.
  have vanishes : P.1 (f - algebraMap k K (P.value f)) ≤ exp (-1) :=
    P.valuation_le_exp_neg_one (P.mem_fibre_value hP hf)
  simpa [sub_smul, sub_eq_zero] using
    (P.forall_res_smul_eq_zero_iff_le_ordForm ω_ne).2 hω _ vanishes

open LaurentSeries in
/-- **The residue is a Laurent coefficient.** Let `j` expand the functions in Laurent series at a
place `P`, which then has degree one, with `u = X + ⋯`. The residue of `ω` at `P` is the
coefficient of `X⁻¹` in the expansion `ω / dX`. -/
theorem res_eq_coeff {u : K} {j : K →ₐ[k] k⸨X⸩} (hj : P.IsExpansionAlong u j) (ω : Ω[K⁄k]) :
    P.res ω = (expandForm j ω).coeff (-1) := by
  -- The coefficient is a linear form `ρ` on the differentials.
  let ρ : Module.Dual k Ω[K⁄k] := formCoeff j 0
  have value (f g) : ρ (f • diff k g) = (j f * derivative k (j g)).coeff (-1) := by
    simp [ρ, formCoeff, -derivative_apply]
  -- Write `ω = f du`, and let `V` be the space of the `φ` with `res (φ du) = ρ (φ du)`.
  have hu : P.ord u = 1 := hj.ord_eq
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero (P.diff_ne_zero_of_ord_eq_one hu) ω
  let V : Submodule k K := (P.res.eqLocus ρ).comap (.smulRight .id (diff k u))
  change f ∈ V
  -- Both vanish on regular forms, as `φ` and the derivative of `u` are power series.
  have regular (φ) (hφ : φ ∈ P.ring) : φ ∈ V := by
    have series : (0 : ℤ) ≤ (j φ * derivative k (j u)).orderTop :=
      le_orderTop_mul (hj.mem_ring_iff.1 hφ) hj.startsWith.derivative.le
    simpa [V, res_smul_diff_eq_zero_of_le_one hφ (P.mem_ring_of_ord_eq_one hu), value] using
      (le_orderTop_iff.1 series (-1) (by simp)).symm
  have pole : ∀ n > 0, u⁻¹ ^ n ∈ V
    | 1, _ => by
      -- Both take `du / u` to one.
      have trace_one : Algebra.trace k P.ResidueField 1 = 1 := by
        rw [← map_one (algebraMap k _), Algebra.trace_algebraMap, ← deg, hj.deg_eq_one, one_smul]
      simpa [V, value, trace_one, coeff_neg_one_inv_mul_derivative_eq_order, hj.order_map, hu,
        -derivative_apply] using res_div_smul_diff hu 1
    | n + 2, _ => by
      -- Both vanish on `vⁿ dv = -v ^ (n + 2) du`, for `v = 1 / u`.
      have higher : P.res (u⁻¹ ^ n • diff k u⁻¹) = ρ (u⁻¹ ^ n • diff k u⁻¹) := by
        rw [res_pow_smul_diff, value, map_pow, coeff_neg_one_pow_mul_derivative_eq_zero]
      simpa [V, Derivation.leibniz_inv, smul_smul, ← pow_add, -inv_pow] using higher
  -- The function `f` is a combination `e` of these powers plus a regular function.
  obtain ⟨e, mem, close⟩ := hj.exists_zero_le_orderTop_sub pole (j f)
  have rest : f - e ∈ P.ring := hj.mem_ring_iff.2 (by simpa using close)
  simpa using add_mem mem (regular _ rest)

/-- Over an algebraically closed field `k`, the residue of `df / f` is the order of `f`, as an
element of `k`. -/
theorem res_inv_smul_diff [IsAlgClosed k] (f : K) : P.res (f⁻¹ • diff k f) = P.ord f := by
  obtain ⟨j, -, hj⟩ := P.exists_isExpansionAlong P.deg_eq_one P.ord_uniformizer
  simp [res_eq_coeff hj, LaurentSeries.coeff_neg_one_inv_mul_derivative_eq_order, hj.order_map,
    -LaurentSeries.derivative_apply]

/-- `df / f` has at most a simple pole. -/
theorem neg_one_le_ordForm_inv_smul_diff (f : K) : -1 ≤ P.ordForm (f⁻¹ • diff k f) := by
  rcases eq_or_ne (diff k f) 0 with hdf | hdf
  · simp [hdf]
  rw [P.ordForm_smul (inv_ne_zero (ne_zero_of_diff_ne_zero hdf)) hdf]
  linarith [P.ord_sub_one_le_ordForm_diff hdf, P.1.ord_inv f]

/-- Over an algebraically closed field, `res (g df / f) = g(P) ord f` if `g` is regular at `P`. -/
theorem res_smul_inv_smul_diff [IsAlgClosed k] {g : K} (hg : P.1 g ≤ 1) (f : K) :
    P.res (g • f⁻¹ • diff k f) = P.value g * P.ord f := by
  rw [res_smul_of_simple_pole P.deg_eq_one hg (neg_one_le_ordForm_inv_smul_diff f),
    res_inv_smul_diff]

/-- A differential has a nonzero residue at only finitely many places. -/
theorem finite_support_res (ω : Ω[K⁄k]) :
    (Function.support fun P : Place k K ↦ P.res ω).Finite := by
  refine (finite_support_ordForm ω).subset fun P res_ne_zero ordForm_eq_zero ↦ ?_
  exact res_ne_zero (res_eq_zero_of_ordForm_nonneg ordForm_eq_zero.ge)

end Place

/-! ### Residues on sets of places -/

open Classical in
/-- **The argument principle.** Over an algebraically closed field `k`, the sum of the residues of
`df / f` at the places of `S` is the number of zeros minus the number of poles of `f` in `S`,
counted with multiplicity, as an element of `k`. -/
theorem finsum_res_inv_smul_diff [IsAlgClosed k] (S : Set (Place k K)) (f : K) :
    ∑ᶠ P ∈ S, P.res (f⁻¹ • diff k f) = Divisor.deg ((div k f).filter (· ∈ S)) := by
  simpa [Place.res_inv_smul_diff, Divisor.deg_filter] using
    ((Int.castAddHom k).map_finsum_mem' ((finite_support_ord k f).inter_of_right S)).symm

end Curve
