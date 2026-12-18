import Lib.Modular.Functions.Basic
import Lib.Modular.Hecke.Isogeny

/-!
# The invariant derivative

This file bounds the leading coefficient of a modular function at a zero, at the infinite and at the
finite places. For `q = exp (2 π i τ)`, the derivation `∂ = (E₄ E₆ / Δ) q d/dq` (`invariantDeriv`)
commutes with `SL(2, ℤ)` and with automorphisms of `ℂ` applied to the coefficients, and adds only
the denominator `N` to expansions in `q ^ (1 / N)`. If `f` has a zero of order `μ` at a point where
`E₄ E₆ ≠ 0`, then `∂ ^ μ f / μ!` (`taylorCoeff`) is its leading coefficient in a parameter `t` with
`∂ t = 1`.

If `f` grows at most like a power of `j`, the maximum principle bounds this number by a power of `j`
(`norm_taylorCoeff_le`). If moreover the expansions of `f` have coefficients in a valuation ring, it
is integral up to `μ!` and a power of a common denominator of `j` and `1 / N`
(`pow_mul_iterate_invariantDeriv_mem`). `Lib.Modular.Functions.LocalIntersection` sharpens this when
`f` has further zeros nearby.
-/

open UpperHalfPlane ModularForm Derivative Filter Topology Real LaurentSeries
open scoped MatrixGroups Manifold

namespace Modular

variable {N μ : ℕ} {f g : ℍ → ℂ} {τ : ℍ}

/-- The derivation `∂ = (E₄ E₆ / Δ) q d/dq` with `q = exp (2 π i τ)`. The factor of weight `-2`
makes it map modular functions to modular functions. -/
noncomputable def invariantDeriv (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  E₄ τ * E₆ τ / discriminant τ * normalizedDerivOfComplex f τ

/-- The value `∂ ^ μ f / μ!` at `τ`, for the invariant derivative `∂`. At a zero of
order `μ` where `E₄ E₆ ≠ 0` it is the leading coefficient of `f` in a local parameter `t` with
`∂ t = 1`. For `μ ≥ 1` it is `0` where `E₄ E₆ = 0`. -/
noncomputable def taylorCoeff (μ : ℕ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  invariantDeriv^[μ] f τ / μ.factorial

theorem mdifferentiable_invariantDeriv (hf : MDiff f) : MDiff (invariantDeriv f) :=
  ((E₄.holo'.mul E₆.holo').div mdifferentiable_discriminant discriminant_ne_zero).mul
    (normalizedDerivOfComplex_mdifferentiable hf)

/-! ### The leading coefficient at a zero -/

/-- If `t` and `K` are holomorphic and `t τ = 0`, then the `μ`-th Taylor coefficient of `t ^ μ K` at
`τ` is the value of `(∂ t) ^ μ K`. -/
theorem taylorCoeff_pow_mul {t K : ℍ → ℂ} (ht : MDiff t) (hK : MDiff K) (zero : t τ = 0) :
    taylorCoeff μ (t ^ μ * K) τ = invariantDeriv t τ ^ μ * K τ := by
  -- Each derivative takes one factor `t` off, up to terms that vanish at `τ`.
  rw [taylorCoeff, div_eq_iff (mod_cast μ.factorial_ne_zero)]
  induction μ generalizing K with
  | zero => simp
  | succ μ ih =>
    let K' := (μ + 1 : ℂ) • invariantDeriv t * K + t * invariantDeriv K
    have hK' : MDiff K' := (((mdifferentiable_invariantDeriv ht).const_smul _).mul hK).add
      (ht.mul (mdifferentiable_invariantDeriv hK))
    have leibniz : invariantDeriv (t ^ (μ + 1) * K) = t ^ μ * K' := by
      ext z
      simp [K', invariantDeriv, normalizedDerivOfComplex_mul _ _ (ht.pow (μ + 1)) hK,
        normalizedDerivOfComplex_pow _ _ ht]
      ring
    rw [Function.iterate_succ_apply, leibniz, ih hK']
    simp [K', zero, Nat.factorial_succ]
    ring

/-- If `f = (z - τ) ^ μ K`, then the `μ`-th Taylor coefficient of `f` at `τ` is the value of
`(E₄ E₆ / (2 π i Δ)) ^ μ K`. -/
theorem taylorCoeff_coe_sub_pow_mul {K : ℍ → ℂ} (hK : MDiff K) :
    taylorCoeff μ ((fun z : ℍ => (z - τ : ℂ)) ^ μ * K) τ =
      (E₄ τ * E₆ τ / discriminant τ * (2 * π * Complex.I)⁻¹) ^ μ * K τ := by
  have deriv_eq : deriv ((fun z : ℍ => (z - τ : ℂ)) ∘ ofComplex) τ = 1 := by
    simpa [Function.comp_def] using (eventuallyEq_coe_comp_ofComplex τ.im_pos).deriv_eq
  rw [taylorCoeff_pow_mul (mdifferentiable_coe_sub τ) hK (sub_self _), invariantDeriv,
    normalizedDerivOfComplex, deriv_eq, mul_one]

/-- If `f` and `g` are holomorphic and `f` vanishes at `τ` to order at least `μ`, then the `μ`-th
Taylor coefficient of `g f` is `g τ` times that of `f`. -/
theorem taylorCoeff_mul (hg : MDiff g) (hf : MDiff f) (le_order : μ ≤ orderAt f τ) :
    taylorCoeff μ (g * f) τ = g τ * taylorCoeff μ f τ := by
  obtain ⟨K, hK, rfl⟩ := exists_eq_sub_pow_mul hf le_order
  rw [mul_left_comm, taylorCoeff_coe_sub_pow_mul (hg.mul hK), taylorCoeff_coe_sub_pow_mul hK,
    Pi.mul_apply, mul_left_comm]

/-- Let `f` vanish to order at least `μ` at a point without complex multiplication. Its `μ`-th
Taylor coefficient there is zero if and only if the order is larger than `μ`. -/
theorem taylorCoeff_eq_zero_iff (hf : MDiff f) (nonCM : NonCM τ)
    (le_order : μ ≤ orderAt f τ) : taylorCoeff μ f τ = 0 ↔ orderAt f τ ≠ μ := by
  -- Write `f = (z - τ) ^ μ K`. Both sides say that `K τ = 0`, since `E₄ E₆` vanishes only at points
  -- with complex multiplication.
  obtain ⟨K, hK, rfl⟩ := exists_eq_sub_pow_mul hf le_order
  have ht := mdifferentiable_coe_sub τ
  rw [taylorCoeff_coe_sub_pow_mul hK, orderAt_mul (ht.pow μ) hK, orderAt_pow ht, orderAt_coe_sub]
  simp [orderAt_eq_zero_iff hK, discriminant_ne_zero,
    mul_ne_zero_iff.1 nonCM.E₄_mul_E₆_ne_zero]

/-- At a point without complex multiplication, a function vanishes to order at least `μ` if and only
if its Taylor coefficients below `μ` are zero. -/
theorem le_orderAt_iff_taylorCoeff_eq_zero (hf : MDiff f) (nonCM : NonCM τ) :
    μ ≤ orderAt f τ ↔ ∀ k < μ, taylorCoeff k f τ = 0 := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    rw [Nat.forall_lt_succ_right, ← ih, Nat.cast_succ, ENat.add_one_le_iff (by simp),
      lt_iff_le_and_ne']
    exact and_congr_right fun le => (taylorCoeff_eq_zero_iff hf nonCM le).symm

/-- **A bound in the manner of Schwarz's lemma.**
Let `f` be holomorphic with `|f Δ ^ a| ≤ e ^ B` on `Im z ≥ 1 / 2`. If `f`
vanishes at `τ` to order at least `μ`, its `μ`-th Taylor coefficient there has absolute value at
most `(e ^ 58 max 1 |j τ|) ^ (μ + a) e ^ B`. The hypothesis `3 / 4 ≤ Im τ` holds on the standard
fundamental domain. -/
theorem norm_taylorCoeff_le (hf : MDiff f) (le_order : μ ≤ orderAt f τ) (hτ : 3 / 4 ≤ τ.im)
    {a : ℕ} {B : ℝ} (size : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z * discriminant z ^ a‖ ≤ exp B) :
    ‖taylorCoeff μ f τ‖ ≤ exp ((μ + a) * (log⁺ ‖jInvariant τ‖ + 58) + B) := by
  -- Write `f = (z - τ) ^ μ K` and bound `Φ = K Δ ^ a` on the circle of radius `1 / 4`.
  obtain ⟨K, hK, rfl⟩ := exists_eq_sub_pow_mul hf le_order
  let Φ := K * discriminant ^ a
  have high {z : ℂ} (hz : z ∈ Metric.closedBall (τ : ℂ) (1 / 4)) : 1 / 2 ≤ z.im := by
    grind [Complex.im_le_norm (τ - z), mem_closedBall_iff_norm', Complex.sub_im, coe_im]
  have holo : DiffContOnCl ℂ (Φ ∘ ofComplex) (Metric.ball τ (1 / 4)) :=
    (UpperHalfPlane.mdifferentiable_iff.1 (hK.mul (mdifferentiable_discriminant.pow a)))
      |>.diffContOnCl_ball fun z hz => one_half_pos.trans_le (high hz)
  have on_circle (z : ℂ) (hz : z ∈ Metric.sphere (τ : ℂ) (1 / 4)) :
      ‖Φ (ofComplex z)‖ ≤ 4 ^ μ * exp B := by
    have lower := high (Metric.sphere_subset_closedBall hz)
    lift z to ℍ using by linarith
    grw [← size z lower]
    simp [Φ, mem_sphere_iff_norm.1 hz, mul_assoc]
  -- Cauchy's estimate bounds the value at the centre.
  have Φ_le : ‖Φ τ‖ ≤ 4 ^ μ * exp B := by
    simpa using
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 (by norm_num) holo on_circle
  -- The coefficient is `(E₄ E₆ / 2 π i) ^ μ Φ τ / Δ ^ (μ + a)`.
  replace hτ : 1 / 2 ≤ τ.im := by linarith
  calc _ = (‖E₄ τ‖ * ‖E₆ τ‖ / (2 * π)) ^ μ * ‖Φ τ‖ * ‖discriminant τ‖⁻¹ ^ (μ + a) := by
        rw [taylorCoeff_coe_sub_pow_mul hK]
        simp [Φ, abs_of_pos pi_pos, pow_add, mul_pow, div_pow]
        field [norm_ne_zero_iff.2 (discriminant_ne_zero τ)]
    _ ≤ (exp 3 ^ 3 * exp 3 ^ 4 / (2 * 2)) ^ μ * (4 ^ μ * exp B) *
          exp (log⁺ ‖jInvariant τ‖ + 37) ^ (μ + a) := by
        grw [norm_E₄_le hτ, norm_E₆_le hτ, ← two_le_pi, Φ_le, inv_norm_discriminant_le hτ]
    _ = exp 21 ^ μ * exp (log⁺ ‖jInvariant τ‖ + 37) ^ (μ + a) * exp B := by
        norm_num [← exp_nat_mul _ 3, ← exp_nat_mul _ 4, ← exp_add, div_pow, field]
    _ ≤ _ := by
        simp only [← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_add]
        linarith [a.cast_nonneg (α := ℝ)]

/-! ### The derivative of a form of weight zero

The forms are indexed by `SL(2, ℤ / N)`, which acts on itself by left multiplication. -/

variable [NeZero N] {S : Subring ℂ} {O : ValuationSubring ℂ} {a : ℕ} {σ : ℂ ≃+* ℂ}
  {f f' : SL(2, ZMod N) → QSeriesFunction N} {i : SL(2, ZMod N)}

/-- The invariant derivative `∂ = (E₄ E₆ / Δ) q d/dq` of a function with a `q`-expansion, together
with its own expansion. -/
noncomputable def QSeriesFunction.invariantDeriv (F : QSeriesFunction N) : QSeriesFunction N :=
  levelOneMonomial N 1 1 (-1) * F.deriv

@[simp] theorem QSeriesFunction.coe_invariantDeriv (F : QSeriesFunction N) :
    F.invariantDeriv = Modular.invariantDeriv F := by
  simp [funext_iff, invariantDeriv, Modular.invariantDeriv, div_eq_mul_inv]

/-- The derivative of a form of weight zero is a form of weight two, by the chain rule. -/
theorem deriv_mem_forms (hf : f ∈ forms N _ 0) : (fun g => (f g).deriv) ∈ forms N _ 2 := by
  intro γ g τ
  set F := f (γ * g)
  have slash_eq : ⇑F ∣[(0 : ℤ)] γ = f g :=
    funext fun z => by simpa [F, SL_slash_apply] using hf γ g z
  have chain : D (f g) = D F ∣[(2 : ℤ)] γ := by
    simp [← slash_eq, normalizedDerivOfComplex_SL_slash F.mdifferentiable, ← Pi.zero_def]
  simp [chain, SL_slash_apply, F, field]

/-- The derivation `∂` maps forms of weight zero to forms of weight zero, as `E₄ E₆ / Δ` has weight
`-2`. -/
theorem invariantDeriv_mem_forms (hf : f ∈ forms N _ 0) :
    (fun g => (f g).invariantDeriv) ∈ forms N _ 0 := by
  simpa using! SetLike.mul_mem_graded (levelOneMonomial_mem_forms 1 1 (-1)) (deriv_mem_forms hf)

/-- The derivation `∂` adds the denominator `N` to an expansion in `exp (2 π i τ / N)`: if `F` has
its coefficients in `S` and `t / N ∈ S`, then so has `t ∂ F`. -/
theorem smul_invariantDeriv_mem_coeffSubring {F : QSeriesFunction N} {t : ℂ}
    (hF : F.series ∈ coeffSubring S) (ht : t / N ∈ S) :
    (t • F.invariantDeriv).series ∈ coeffSubring S := by
  rw [QSeriesFunction.invariantDeriv, ← mul_smul_comm, map_mul]
  refine mul_mem (levelOneMonomial_mem_coeffSubring S) fun n => ?_
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm] using
    S.mul_mem ht (S.mul_mem (intCast_mem S n) (hF n))

/-- If the pole of `F` at `∞` is no worse than that of `j ^ a`, then the pole of `∂ F` is no worse
than that of `j ^ (a + 1)`, since `q d/dq` only multiplies each coefficient by a number. -/
theorem le_orderTop_invariantDeriv {F : QSeriesFunction N}
    (hF : (-(a * N) : ℤ) ≤ F.series.orderTop) :
    (-((a + 1 : ℕ) * N) : ℤ) ≤ F.invariantDeriv.series.orderTop := by
  have deriv : (-(a * N) : ℤ) ≤ F.deriv.series.orderTop := le_orderTop_of_coeff_eq_zero hF
  exact le_orderTop_mul (startsWith_levelOneMonomial N 1 1 (-1)).le deriv (by grind)

/-- **Integrality of the derivatives.** Let `O` be a valuation subring of `ℂ` and `f` a form of
weight zero whose poles at the cusps have order at most that of `j ^ a`. Suppose that the
`q`-expansions of `c f` have their coefficients in `O`. If `s j(τ)` and `s / N` lie in `O`, then so
does the value at `τ` of `s ^ (a + 2 μ) c ∂ ^ μ (f i)`, where `∂` is the invariant derivative. -/
theorem pow_mul_iterate_invariantDeriv_mem {c s : ℂ} (hf : f ∈ forms N _ 0)
    (mem : ∀ g, (c • f g).series ∈ coeffSubring O.toSubring)
    (pole_le : ∀ g, (-(a * N) : ℤ) ≤ (f g).series.orderTop)
    (hsj : s * jInvariant τ ∈ O) (hsN : s / N ∈ O) :
    s ^ (a + 2 * μ) * (c * invariantDeriv^[μ] (f i) τ) ∈ O := by
  have hs : s ∈ O := by simpa [NeZero.ne] using mul_mem hsN (natCast_mem O N)
  induction μ generalizing f a c with
  | zero =>
    simpa using pow_mul_apply_mem_valuationSubring (Submodule.smul_mem _ c hf) mem
      (fun g => by simpa using le_orderTop_smul (pole_le g) c) hs hsj i
  | succ μ ih =>
    -- Each derivative adds a simple pole at the cusps and the denominator `N`.
    have next : s ^ (a + 1 + 2 * μ) * (s * c * invariantDeriv^[μ] (f i).invariantDeriv τ) ∈ O :=
      ih (f := fun g => (f g).invariantDeriv) (invariantDeriv_mem_forms hf)
        (fun g => by simpa [QSeriesFunction.invariantDeriv, mul_smul] using
          smul_invariantDeriv_mem_coeffSubring (mem g) hsN)
        fun g => le_orderTop_invariantDeriv (pole_le g)
    convert next using 1
    simp only [Function.iterate_succ_apply, QSeriesFunction.coe_invariantDeriv]
    ring

/-- The derivatives of conjugate functions are conjugate: `σ` fixes the integer coefficients of
`E₄ E₆ / Δ`, and the factor `n / N` by which `q d/dq` multiplies the `n`-th coefficient. -/
theorem QSeriesFunction.IsConjugate.invariantDeriv {F F' : QSeriesFunction N}
    (conj : F.IsConjugate σ F') : F.invariantDeriv.IsConjugate σ F'.invariantDeriv := by
  refine .mul (mapRingHom_levelOneMonomial ..) ?_
  ext n
  simpa using .inl (conj.map_coeff n)

/-- Let `f` be a form of weight zero. Let an automorphism `σ` of `ℂ` carry the expansion of each
`f g` to that of `f' g`, and `j τ` to `j τ'`. Then for some `g` it carries all Taylor coefficients
of `f i` at `τ` to those of `f' g` at `τ'`. -/
theorem exists_map_taylorCoeff_eq_of_isConjugate (hf : f ∈ forms N _ 0)
    (conj : ∀ g, (f g).IsConjugate σ (f' g)) {τ' : ℍ} (hj : σ (jInvariant τ) = jInvariant τ') :
    ∃ g, ∀ μ, σ (taylorCoeff μ (f i) τ) = taylorCoeff μ (f' g) τ' := by
  -- One index `g` serves all pairs of conjugate forms, so all derivatives.
  refine (exists_sheet_map_apply_eq_of_isConjugate (N := N) hj i).imp fun g hg μ => ?_
  suffices eq : σ (invariantDeriv^[μ] (f i) τ) = invariantDeriv^[μ] (f' g) τ' by
    simp [taylorCoeff, eq]
  induction μ generalizing f f' with
  | zero => exact hg f hf f' conj
  | succ μ ih => simpa using ih (invariantDeriv_mem_forms hf) fun g => (conj g).invariantDeriv

end Modular
