import Lib.Khovanskii.Poly
import New.Shimura.ZilberPink.Counting.MovingChart

/-!
# Free parameters for the coordinates near a cusp

This file parametrises the coordinates near a cusp of a Shimura variety by a real vector space, for
`TameNearCusp`: the Bézout bounds of the point count for Zilber–Pink are stated for equations on a
vector space, without inequalities. A point near a cusp has *depths* `t_j ≥ 0`, like `Im τ` in the
upper half plane, and *ratios* `w_l`, quotients of automorphic forms with values in a small polydisc
(`MovingChart`). For free real vectors `a`, `b` the map `cuspParam K` puts `t_j = K log (1 + a_j²)`
and takes the `u_i = squash b_i` as the real and imaginary parts of the `16 w_l`. Here `squash` is
the inverse of `u ↦ u / (1 - u²)`, so that `u` fills the cube `|u_i| < 1`. For `K ≠ 0` the values
include all `t ≥ 0` with `‖w‖ ≤ 1 / 32` (`exists_cuspParam_eq`), and they have `‖w‖ ≤ 1 / 8`.

A moving form is a polynomial in the `exp (t_j / K)`, and this choice makes it a polynomial in `a`
(`exp_logMonomial_cuspParam`). Also `b`, `exp (-t_j)` and the derivative of `(t, w)` are polynomials
in `a`, `w` and the inverses of `1 + a²`, `1 ∓ u²` (`hasPolyDeriv_cuspParam`). For a family `𝒢` of
real functions with weights, `IsPolyIn 𝒢 d f` says that `f` is a polynomial of weighted degree at
most `d` in `𝒢`, as the count in `QuotientsOfForms` needs. `IsPoly` also allows the coordinates
`(a, b)`, and `HasPolyDeriv` says that `df` is such a polynomial.
-/

open Complex ComplexOrder HermitianDatum Khovanskii SeveralVariables Sum

noncomputable section

/-! ### The line and the interval -/

/-- The inverse of the map `u ↦ u / (1 - u²)` from the interval `(-1, 1)` onto the line: an
algebraic bijection from the line onto the interval, used to remove the inequality `u² < 1`. -/
def squash (x : ℝ) : ℝ := 2 * x / (1 + √(1 + 4 * x ^ 2))

theorem one_sub_squash_sq (x : ℝ) : 1 - squash x ^ 2 = 2 / (1 + √(1 + 4 * x ^ 2)) := by
  have square := Real.sq_sqrt (show 0 ≤ 1 + 4 * x ^ 2 by positivity)
  unfold squash
  field_simp at square ⊢
  linarith

theorem one_sub_squash_sq_pos (x : ℝ) : 0 < 1 - squash x ^ 2 := by
  rw [one_sub_squash_sq]
  positivity

/-- The map `u ↦ u / (1 - u²)` takes `squash x` back to `x`. -/
theorem squash_div_one_sub_sq (x : ℝ) : squash x / (1 - squash x ^ 2) = x := by
  rw [one_sub_squash_sq, squash]
  field

/-- Every point of the interval `(-1, 1)` is a value of `squash`. -/
theorem exists_squash_eq {u : ℝ} (hu : u ^ 2 < 1) : ∃ x, squash x = u := by
  have pos := sub_pos.2 hu
  have root : √(1 + 4 * (u / (1 - u ^ 2)) ^ 2) = (1 + u ^ 2) / (1 - u ^ 2) :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 (by field)
  exact ⟨_, by rw [squash, root]; field⟩

/-- The derivative of `u = squash x` is `(1 - u²)² / (1 + u²)`. -/
theorem hasDerivAt_squash (x : ℝ) :
    HasDerivAt squash ((1 - squash x ^ 2) ^ 2 * (1 + squash x ^ 2)⁻¹) x := by
  -- It is the inverse of the derivative of `u ↦ u / (1 - u²)`.
  have pos := one_sub_squash_sq_pos x
  have inverse : HasDerivAt (fun u ↦ u / (1 - u ^ 2))
      ((1 + squash x ^ 2) / (1 - squash x ^ 2) ^ 2) (squash x) :=
    ((hasDerivAt_id' _).fun_div ((hasDerivAt_pow 2 (squash x)).const_sub 1) pos.ne').congr_deriv
      (by ring)
  have continuous : ContinuousAt squash x := by
    unfold squash
    fun_prop (disch := positivity)
  exact (inverse.of_local_left_inverse continuous (by positivity)
    (.of_forall squash_div_one_sub_sq)).congr_deriv (by field)

/-! ### Depths and ratios -/

variable {m d : ℕ} {κ : Type} (K : ℕ) (x : (Fin m → ℝ) × (κ ⊕ κ → ℝ))

/-- The coordinates `(t, w)` near a cusp as functions of free variables `x = (a, b)` in a real
vector space. The real depth `t_j = K log (1 + a_j²) ≥ 0` says how far a point is translated towards
the cusp along its `j`-th generator, like `Im τ` in the upper half plane. The ratio
`w_l = (u + i u') / 16`, formed from two coordinates of `u = squash b`, stands for the value of a
quotient of automorphic forms that serves as a local coordinate; the factor `1 / 16` gives
`‖w‖ ≤ 1 / 8`. -/
def cuspParam : (Fin m → ℂ) × (κ → ℂ) :=
  (fun j ↦ (K * Real.log (1 + x.1 j ^ 2) : ℝ),
    fun l ↦ ⟨16⁻¹ * squash (x.2 (inl l)), 16⁻¹ * squash (x.2 (inr l))⟩)

/-- The positive numbers `1 + a_j²` and `1 ∓ u_i²`, for `x = (a, b)` and `u = squash b`. They are
the denominators of `b` and of the derivative of `cuspParam` as rational functions of `a` and
`u`. -/
def cuspDenominator : (Fin m → ℝ) × (κ ⊕ κ → ℝ) × (κ ⊕ κ → ℝ) :=
  (1 + x.1 ^ 2, 1 - (squash ∘ x.2) ^ 2, 1 + (squash ∘ x.2) ^ 2)

/-- The numbers `1 + a_j²` and `1 ∓ u_i²` are invertible. -/
theorem cuspDenominator_mul_inv : cuspDenominator x * (cuspDenominator x)⁻¹ = 1 := by
  have ne (y : ℝ) : 1 + y ^ 2 ≠ 0 := by positivity
  simp [cuspDenominator, Prod.ext_iff, funext_iff, ne, (one_sub_squash_sq_pos _).ne']

/-- The depths are real and nonnegative. -/
theorem cuspParam_nonneg (j) : 0 ≤ (cuspParam K x).1 j :=
  zero_le_real.2 <|
    mul_nonneg K.cast_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))

/-- The depths solve `exp (t_j / K) = 1 + a_j²`. -/
theorem exp_mul_cuspParam [NeZero K] (j) (n : ℕ) :
    exp (n / K * (cuspParam K x).1 j) = ((1 + x.1 j ^ 2) ^ n : ℝ) := by
  simp [cuspParam, ← mul_assoc, NeZero.ne, exp_nat_mul, ← ofReal_exp, Real.exp_log,
    add_pos_of_pos_of_nonneg, sq_nonneg]

/-- So the monomials of a moving form (`movingForm`) are real polynomials in `a`. -/
theorem exp_logMonomial_cuspParam [NeZero K] (b : Fin m → ZMod K) :
    exp (logMonomial b (cuspParam K x).1) = (∏ j, (1 + x.1 j ^ 2) ^ (b j).val : ℝ) := by
  simp [logMonomial, exp_sum, exp_mul_cuspParam, -ZMod.natCast_val]

variable [Fintype κ]

/-- Both `q = exp (-t) / 8` and the ratios `w` have norm at most `1 / 8`. -/
theorem norm_cuspArg_cuspParam_le : ‖cuspArg (cuspParam K x)‖ ≤ 8⁻¹ := by
  -- The depths are nonnegative, and `‖w_l‖² = (u² + u'²) / 16²` with `u², u'² < 1`.
  refine max_le (norm_cuspArg_fst_le fun j ↦ (cuspParam_nonneg K x j).1) ?_
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun l ↦ le_of_sq_le_sq ?_ (by norm_num)
  rw [Complex.sq_norm, cuspArg, cuspParam, normSq_mk]
  linarith [one_sub_squash_sq_pos (x.2 (inl l)), one_sub_squash_sq_pos (x.2 (inr l))]

/-- The values of `cuspParam` lie in the domain `‖(q, w)‖ < 5 / 8` of the charts near a cusp. -/
theorem cuspParam_mem_cuspDomain : cuspParam K x ∈ cuspDomain :=
  Set.mem_preimage.2 <| mem_ball_zero_iff.2 ((norm_cuspArg_cuspParam_le K x).trans_lt (by norm_num))

/-- For `K ≠ 0`, every pair of depths `t ≥ 0` and ratios `w` with `‖w‖ ≤ 1 / 32` is a value of
`cuspParam K`. -/
theorem exists_cuspParam_eq [NeZero K] {t : Fin m → ℂ} (ht : 0 ≤ t) {w : κ → ℂ}
    (hw : ‖w‖ ≤ 32⁻¹) : ∃ x, cuspParam K x = (t, w) := by
  -- The depths are real. Solve `1 + a² = exp (t / K)`.
  lift t to Fin m → ℝ using fun j ↦ (ht j).2.symm
  have square (j) : √(Real.exp (t j / K) - 1) ^ 2 = Real.exp (t j / K) - 1 :=
    Real.sq_sqrt (by simpa using div_nonneg (zero_le_real.1 (ht j)) K.cast_nonneg)
  have small {y : ℝ} {l} (le : |y| ≤ ‖w l‖) : (16 * y) ^ 2 < 1 := by
    grw [mul_pow, ← sq_abs y, le, norm_le_pi_norm, hw]
    norm_num
  choose b hb using fun l ↦ exists_squash_eq (small (w l).abs_re_le_norm)
  choose c hc using fun l ↦ exists_squash_eq (small (w l).abs_im_le_norm)
  exact ⟨(fun j ↦ √(Real.exp (t j / K) - 1), Sum.elim b c),
    by simp [cuspParam, hb, hc, square, mul_div_cancel₀, NeZero.ne]⟩

/-! ### Degrees

Below `depth` and `inverse` say that `a` and the inverses of the denominators have degree at most
one in a family `𝒢`, and `ratio` says that `w` has degree at most `d`. -/

variable {K} {𝒢 : FunctionFamily ((Fin m → ℝ) × (κ ⊕ κ → ℝ))} (depth : IsPolyIn 𝒢 1 Prod.fst)
  (ratio : IsPolyIn 𝒢 d (cuspParam K · |>.2)) (inverse : IsPolyIn 𝒢 1 fun x ↦ (cuspDenominator x)⁻¹)

omit [Fintype κ] in
include depth in
/-- The monomial `∏ (1 + a_j²) ^ b_j` of a moving form (`exp_logMonomial_cuspParam`) has degree at
most `2 m K`, as `b_j ≤ K`. -/
theorem isPolyIn_monomial [NeZero K] (b : Fin m → ZMod K) :
    IsPolyIn 𝒢 (m * (K * 2)) fun x ↦ ∏ j, (1 + x.1 j ^ 2) ^ (b j).val := by
  refine (IsPolyIn.prod fun j _ ↦
    ((IsPolyIn.const 1).add ((isPolyIn_pi_iff.1 depth j).pow 2)).pow _).mono ?_
  grw [ZMod.val_le]
  simp

include ratio

omit [Fintype κ] in
include inverse in
/-- For `(t, w) = cuspParam K (a, b)` the pair `cuspArg (t, w) = (q, w)`, `q_j = exp (-t_j) / 8`,
has degree at most `K + d` in `𝒢`, if `w` has degree at most `d` and the inverse denominators at
most one. For `exp (-t_j) = (1 + a_j²) ^ (-K)`; the factor `1 / 8` only scales `q`. -/
theorem isPolyIn_cuspArg : IsPolyIn 𝒢 (K + d) fun x ↦ cuspArg (cuspParam K x) := by
  have power (j) : IsPolyIn 𝒢 (K * 1) fun x ↦ (1 + x.1 j ^ 2)⁻¹ ^ K :=
    isPolyIn_pi_iff.1 (inverse.fst.pow K) j
  have exp_eq (a : ℝ) : (1 + a ^ 2)⁻¹ ^ K = Real.exp (-(K * Real.log (1 + a ^ 2))) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), inv_pow]
  refine .prodMk (isPolyIn_pi_iff.2 fun j ↦ ?_) (ratio.mono le_add_self)
  refine (((power j).map (.toSpanSingleton ℝ ℂ 8⁻¹)).mono (by omega)).congr fun x ↦ ?_
  simp [cuspParam, exp_eq, div_eq_mul_inv, -inv_pow]

/-- The coordinates of `u` are the real and imaginary parts of `16 w`. -/
theorem isPolyIn_squash : IsPolyIn 𝒢 d fun x ↦ squash ∘ x.2 :=
  have entry (l) : IsPolyIn 𝒢 d fun x ↦
      (⟨16⁻¹ * squash (x.2 (inl l)), 16⁻¹ * squash (x.2 (inr l))⟩ : ℂ) := isPolyIn_pi_iff.1 ratio l
  isPolyIn_pi_iff.2 fun
    | inl l => ((entry l).map (16 • reLm)).congr (by simp)
    | inr l => ((entry l).map (16 • imLm)).congr (by simp)

include depth

/-- The denominators `1 + a²` and `1 ∓ u²` have degree at most `2 d + 2`. -/
theorem isPolyIn_cuspDenominator : IsPolyIn 𝒢 (2 * d + 2) cuspDenominator :=
  have square := ((isPolyIn_squash ratio).pow 2).mono le_self_add
  ((IsPolyIn.const 1).add ((depth.pow 2).mono le_add_self)).prodMk
    (((IsPolyIn.const 1).sub square).prodMk ((IsPolyIn.const 1).add square))

include inverse

/-- The parameters `a` and `b = u / (1 - u²)` have degree at most `d + 1`. -/
theorem isPolyIn_id_of_cuspParam : IsPolyIn 𝒢 (d + 1) id :=
  (depth.mono le_add_self).prodMk <|
    ((isPolyIn_squash ratio).mul inverse.snd.fst).congr fun x ↦ funext fun i ↦
      squash_div_one_sub_sq (x.2 i)

/-- The derivative of the coordinates `(t, w) = cuspParam K (a, b)` is a polynomial of degree at
most `4 d + 5` in `𝒢` and `(a, b)`. For `dt = 2 K a da / (1 + a²)`, and `w` is linear in
`u = squash b`, where `du = (1 - u²)² db / (1 + u²)`. -/
theorem hasPolyDeriv_cuspParam : HasPolyDeriv 𝒢 (4 * d + 5) (cuspParam K) := by
  -- A function `f` applied to each coordinate of `L x` has the derivative `f' (L x) * L`.
  have pointwise {ι} [Fintype ι] {f f' : ℝ → ℝ} (h : ∀ y, HasDerivAt f (f' y) y)
      (L : _ →L[ℝ] ι → ℝ) {e} (poly : IsPolyIn 𝒢 e fun x ↦ f' ∘ L x) :
      HasPolyDeriv 𝒢 e fun x ↦ f ∘ L x :=
    have deriv (x) : HasFDerivAt (f ∘ L ·) ((f' ∘ L x) • L) x := hasFDerivAt_pi'.2 fun i ↦
      (h _).comp_hasFDerivAt x (hasFDerivAt_pi'.1 L.hasFDerivAt i)
    .of_hasFDerivAt deriv <| (poly.smul (.const (d := 0) L)).mono_left (subset_adjoin id)
  have log (a : ℝ) :
      HasDerivAt (fun a ↦ K * Real.log (1 + a ^ 2)) (2 * K * (a * (1 + a ^ 2)⁻¹)) a :=
    ((((hasDerivAt_pow 2 a).const_add 1).log (by positivity)).const_mul _).congr_deriv (by ring)
  -- For the depths `f' = 2 K a / (1 + a²)` has degree `1 + 1`.
  have depths : HasPolyDeriv 𝒢 (1 + 1) fun x j ↦ K * Real.log (1 + x.1 j ^ 2) :=
    pointwise log (.fst ..) ((depth.mul inverse.fst).const_smul (2 * K))
  -- For `u = squash b` the derivative `f' = (1 - u²)² / (1 + u²)` has degree `2 (2 d + 2) + 1`.
  have squashed : HasPolyDeriv 𝒢 (2 * (2 * d + 2) + 1) fun x ↦ squash ∘ x.2 :=
    pointwise hasDerivAt_squash (.snd ..)
      (((isPolyIn_cuspDenominator depth ratio).snd.fst.pow 2).mul inverse.snd.snd)
  -- The ratios are the image of `u` under a linear map `Λ`, so `cuspParam K x = (t, Λ u)`.
  let Λ : (κ ⊕ κ → ℝ) →L[ℝ] κ → ℂ := .pi fun l ↦
    equivRealProdCLM.symm ∘L ((16⁻¹ : ℝ) • .prod (.proj (inl l)) (.proj (inr l)))
  exact ((depths.map (.piMap fun _ ↦ ofRealCLM)).mono (by omega)).prodMk
    ((squashed.map Λ).mono (by omega))
