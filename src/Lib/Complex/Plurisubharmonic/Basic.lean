import Lib.Analysis.Integral.Semicontinuous
import Lib.Complex.Plurisubharmonic.Defs
import Lib.Complex.Levi.Holomorphic

/-!
# First properties of plurisubharmonic functions

This file gives the rules for building plurisubharmonic functions `w : E → [-∞, ∞)` on a complex
normed space `E`. They are stated at one point `z`, and come from rules for the lower bound
`∂∂̄u ≥ c` at the centre of a disc (`LaplacianGE`). This bound holds for constants, with
`c = 0`. It passes to larger functions with the same value at the centre, it scales with nonnegative
factors, and adding a `C²` function `g` adds `∂∂̄g` to it (`LaplacianGE.add`). As `log |m|` is
harmonic off the zeros of a holomorphic `m`, adding `log f` adds `q(0)` if `|m| exp (|t|² q)`
touches `f` from below (`LaplacianGE.add_log_of_minorant`).

Constants are plurisubharmonic. The property is preserved by holomorphic substitutions, nonnegative
multiples and maxima, by adding a `C²` function with nonnegative Levi form
(`PlurisubharmonicAt.add_coe`), and by adding `log ‖f‖` for holomorphic `f`
(`PlurisubharmonicAt.add_log_enorm`). The basic example is `log |f|`.

Reference: Hörmander, *Notions of Convexity*, 1994, §§3.2, 4.1.
-/

open Filter Topology Set Metric Real

namespace SeveralVariables

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F] {w w₁ w₂ : E → EReal}
  {φ : E → ℝ} {z : E}

/-- Adding `c |t|²` to a `C²` function on the plane adds `c` to its Levi form. -/
theorem _root_.ContDiffAt.add_mul_norm_sq {h : ℂ → ℝ} {z : ℂ} (hh : ContDiffAt ℝ 2 h z) (c : ℝ) :
    ContDiffAt ℝ 2 (fun t ↦ h t + c * ‖t‖ ^ 2) z ∧
      leviFormDiag (fun t ↦ h t + c * ‖t‖ ^ 2) z 1 = leviFormDiag h z 1 + c := by
  have square : ContDiffAt ℝ 2 (fun t : ℂ ↦ c * ‖t‖ ^ 2) z :=
    contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ)
  exact ⟨hh.add square, by simp [leviFormDiag_add hh square, leviFormDiag_const_mul,
    leviFormDiag_norm_sq_id]⟩

/-! ### Test functions -/

/-- If `φ` touches `w` from above at `g x` and `g` is twice continuously complex differentiable at
`x`, then `φ ∘ g` touches `w ∘ g` from above at `x`. -/
theorem TouchesFromAbove.comp {φ w z} (hφ : TouchesFromAbove φ w z) {g : E' → E} {x : E'}
    (hg : ContDiffAt ℂ 2 g x) (eq : g x = z) : TouchesFromAbove (φ ∘ g) (w ∘ g) x := by
  subst eq
  exact ⟨hφ.contDiffAt.comp x (hg.restrict_scalars ℝ), hg.continuousAt hφ.eventually_le, hφ.eq⟩

/-- A lower bound for the Laplacian of `w` on the line through `z` in the direction `v` is a lower
bound for the Levi form on `v` of each `C²` function that touches `w` from above at `z`. -/
theorem TouchesFromAbove.le_leviFormDiag [CompleteSpace E] (hφ : TouchesFromAbove φ w z) {v : E}
    {c : ℝ} (line : LaplacianGE (fun t ↦ w (z + t • v)) c) : c ≤ leviFormDiag φ z v := by
  rw [← leviFormDiag_comp_line hφ.contDiffAt]
  exact line _ (hφ.comp (by fun_prop) (by simp))

/-- If `φ` touches `a w` from above and `a > 0`, then `φ / a` touches `w` from above. -/
theorem TouchesFromAbove.inv_mul {φ} {w : E → EReal} {z} {a : ℝ}
    (hφ : TouchesFromAbove φ (a * w ·) z) (ha : 0 < a) : TouchesFromAbove (a⁻¹ * φ ·) w z :=
  have cancel (x : EReal) : x = (a⁻¹ : ℝ) * (a * x) := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha.ne', EReal.coe_one, one_mul]
  ⟨contDiffAt_const.mul hφ.1, hφ.2.mono fun t le ↦ by grw [cancel (w t), le, EReal.coe_mul],
    by rw [cancel (w z), hφ.eq, EReal.coe_mul]⟩

/-- **Strict test functions.** If `∂∂̄u ≥ 0` fails at `0`, then some `C²` function `ψ` with
`∂∂̄ψ < 0` near `0` meets `u` at `0` and exceeds it by `c |t|²` nearby, where `c > 0`. -/
theorem exists_le_sub_mul_norm_sq_of_not_laplacianGE {u : ℂ → EReal} (not : ¬LaplacianGE u 0) :
    ∃ ψ : ℂ → ℝ, u 0 = ψ 0 ∧ ∃ c > 0, ∀ᶠ t in 𝓝 0,
      ContDiffAt ℝ 2 ψ t ∧ leviFormDiag ψ t 1 < 0 ∧ u t ≤ (ψ t - c * ‖t‖ ^ 2 : ℝ) := by
  -- Add a small multiple of `|t|²` to a test function `φ` with `∂∂̄φ < 0` at `0`.
  obtain ⟨φ, ⟨smooth, le, eq⟩, neg⟩ := by simpa [LaplacianGE] using not
  obtain ⟨c, hc, lt : c < -leviFormDiag φ 0 1⟩ := exists_between (neg_pos.2 neg)
  let ψ (t) := φ t + c * ‖t‖ ^ 2
  obtain ⟨hψ : ContDiffAt ℝ 2 ψ 0, levi⟩ := smooth.add_mul_norm_sq c
  have near : ∀ᶠ t in 𝓝 0, leviFormDiag ψ t 1 < 0 :=
    (continuousAt_leviFormDiag (y := id) hψ continuousAt_id continuousAt_const).eventually_lt_const
      (levi.trans_lt (by linarith))
  exact ⟨ψ, by simpa [ψ], c, hc, (hψ.eventually (by simp)).and (near.and (by simpa [ψ]))⟩

/-! ### Lower bounds for the Laplacian -/

/-- The Laplacian of a constant is nonnegative: a test function has a minimum at the centre. -/
theorem laplacianGE_const (a : EReal) : LaplacianGE (fun _ ↦ a) 0 := by
  rintro φ ⟨smooth, le, rfl⟩
  exact leviFormDiag_nonneg_of_isLocalMin smooth (mod_cast le) 1

namespace LaplacianGE

variable {u v : ℂ → EReal} {c c' : ℝ}

/-- At a point where a function is `-∞`, each lower bound for its Laplacian holds. -/
theorem of_eq_bot (bot : u 0 = ⊥) : LaplacianGE u c :=
  fun _ touches ↦ by simpa [bot] using touches.eq

theorem mono (hu : LaplacianGE u c) (le : c' ≤ c) : LaplacianGE u c' :=
  fun φ touches ↦ le.trans (hu φ touches)

/-- A lower bound for the Laplacian of `u` holds for each `v ≥ u` with `v 0 = u 0`. -/
theorem of_eventuallyLE (hu : LaplacianGE u c) (le : u ≤ᶠ[𝓝 0] v) (eq : u 0 = v 0) :
    LaplacianGE v c :=
  fun φ ⟨smooth, above, meets⟩ ↦ hu φ ⟨smooth, le.trans above, eq.trans meets⟩

/-- Adding a `C²` function `g` adds `∂∂̄g` to the Laplacian at `0`. -/
theorem add (hu : LaplacianGE u c) {g : ℂ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    LaplacianGE (fun t ↦ u t + g t) (c + leviFormDiag g 0 1) := by
  intro φ ⟨smooth, above, eq⟩
  have touches : TouchesFromAbove (fun t ↦ φ t - g t) u 0 :=
    ⟨smooth.sub hg, by simpa [EReal.le_sub_iff_add_le], by simp [← eq, EReal.add_sub_cancel_right]⟩
  linarith [hu _ touches, leviFormDiag_sub smooth hg 1]

/-- Let `m` be holomorphic and `q` continuous at `0`, and let `|m(t)|` be at most
`exp (-|t|² q(t)) f(t)` near `0`, with equality at `0`. Then adding `log f` adds at least `q(0)` to
the Laplacian at `0`. -/
theorem add_log_of_minorant (hu : LaplacianGE u c) {f q : ℂ → ℝ} {m : ℂ → ℂ}
    (hm : AnalyticAt ℂ m 0) (hq : ContinuousAt q 0) (touches : ‖m 0‖ = f 0)
    (below : ∀ᶠ t in 𝓝 0, ‖m t‖ ≤ exp (-(‖t‖ ^ 2 * q t)) * f t) :
    LaplacianGE (fun t ↦ u t + ENNReal.log ‖f t‖ₑ) (c + q 0) := by
  -- For `b < q 0` the function `log |m| + b |t|²` is a minorant, and `log |m|` is harmonic.
  obtain zero | ne := eq_or_ne (m 0) 0
  · exact .of_eq_bot (by simp [← touches, zero])
  suffices ∀ b < q 0, LaplacianGE (fun t ↦ u t + ENNReal.log ‖f t‖ₑ) (c + b) from fun φ test ↦
    le_sub_iff_add_le'.1 <| le_of_forall_lt_imp_le_of_dense fun b lt ↦
      le_sub_iff_add_le'.2 (this b lt φ test)
  intro b lt
  obtain ⟨smooth, levi⟩ := (hm.contDiffAt_log_norm ne).add_mul_norm_sq b
  have minorant : LaplacianGE (fun t ↦ u t + (log ‖m t‖ + b * ‖t‖ ^ 2 : ℝ)) (c + b) :=
    (hu.add smooth).mono (by simp [levi, leviFormDiag_log_norm hm ne])
  refine minorant.of_eventuallyLE ?_ (by simp [← touches, ENNReal.log_enorm_of_ne_zero ne])
  filter_upwards [hm.continuousAt.eventually_ne ne, hq.eventually_const_lt lt, below]
    with t ne b_lt below
  rw [Real.exp_neg, le_inv_mul_iff₀' (exp_pos _)] at below
  gcongr
  calc _ = ENNReal.log ‖‖m t‖ * exp (‖t‖ ^ 2 * b)‖ₑ := by
        simp [ENNReal.log_enorm_of_ne_zero, log_mul, ne, mul_comm, -eNorm_mul]
    _ ≤ ENNReal.log ‖f t‖ₑ := by grw [eNorm_eq_ofReal (by positivity), b_lt, below, ofReal_le_eNorm]

/-- If `∂∂̄u ≥ c` and `a ≥ 0`, then `∂∂̄ (a u) ≥ a c`. -/
theorem const_mul (hu : LaplacianGE u c) {a : ℝ} (ha : 0 ≤ a) :
    LaplacianGE (fun t ↦ a * u t) (a * c) := by
  -- For `a > 0` divide the test function by `a`.
  obtain rfl | pos := ha.eq_or_lt
  · simpa using laplacianGE_const 0
  intro φ hφ
  simpa only [leviFormDiag_const_mul, le_inv_mul_iff₀ pos] using hu _ (hφ.inv_mul pos)

end LaplacianGE

/-! ### Plurisubharmonicity at a point -/

/-- If `w` is plurisubharmonic at `g x` and `g` is holomorphic at `x`, then `w ∘ g` is
plurisubharmonic at `x`. -/
theorem PlurisubharmonicAt.comp {g : E' → E} {x : E'} (h : PlurisubharmonicAt w (g x))
    (hg : AnalyticAt ℂ g x) : PlurisubharmonicAt (w ∘ g) x :=
  ⟨h.1.comp hg.continuousAt, h.2,
    fun γ hγ centre ↦ h.laplacianGE (g ∘ γ) (hg.comp_of_eq hγ centre) (congrArg g centre)⟩

/-- A `C²` function that touches a plurisubharmonic function from above has a nonnegative Levi form
at the point of contact. -/
theorem PlurisubharmonicAt.leviFormDiag_nonneg [CompleteSpace E] (h : PlurisubharmonicAt w z)
    (touches : TouchesFromAbove φ w z) (v : E) : 0 ≤ leviFormDiag φ z v :=
  touches.le_leviFormDiag (h.laplacianGE (z + · • v) (by fun_prop) (by simp))

/-- Let `w₁ ≤ w₂` near `z` with equality at `z`, and let `w₂` be upper semicontinuous at `z`. If
`w₁` is plurisubharmonic at `z`, so is `w₂`. -/
theorem PlurisubharmonicAt.of_eventuallyLE (h : PlurisubharmonicAt w₁ z)
    (hw₂ : UpperSemicontinuousAt w₂ z) (hle : ∀ᶠ y in 𝓝 z, w₁ y ≤ w₂ y) (heq : w₁ z = w₂ z) :
    PlurisubharmonicAt w₂ z where
  upperSemicontinuousAt := hw₂
  ne_top := heq ▸ h.ne_top
  laplacianGE | γ, hγ, rfl => (h.laplacianGE γ hγ rfl).of_eventuallyLE (hγ.continuousAt hle) heq

theorem PlurisubharmonicAt.congr (h : PlurisubharmonicAt w₁ z) (heq : w₁ =ᶠ[𝓝 z] w₂) :
    PlurisubharmonicAt w₂ z := by
  refine h.of_eventuallyLE (fun c hc ↦ ?_) heq.le heq.eq_of_nhds
  filter_upwards [h.upperSemicontinuousAt c (heq.eq_of_nhds.trans_lt hc), heq] with y hlt hy
  exact hy.symm.trans_lt hlt

/-- Constants other than `+∞` are plurisubharmonic. -/
theorem plurisubharmonicAt_const {c : EReal} (hc : c ≠ ⊤) : PlurisubharmonicAt (fun _ ↦ c) z :=
  ⟨upperSemicontinuousAt_const, hc, fun _ _ _ ↦ laplacianGE_const c⟩

/-- A `C²` function with nonnegative Levi form at `z` can be added to a function that is
plurisubharmonic at `z`. -/
theorem PlurisubharmonicAt.add_coe [CompleteSpace E] (h : PlurisubharmonicAt w z)
    (hφ : ContDiffAt ℝ 2 φ z) (nonneg : ∀ v, 0 ≤ leviFormDiag φ z v) :
    PlurisubharmonicAt (fun y ↦ w y + φ y) z := by
  refine ⟨h.upperSemicontinuousAt.add_coe hφ.continuousAt,
    EReal.add_ne_top h.ne_top (EReal.coe_ne_top _), ?_⟩
  rintro γ hγ rfl
  have on_disc : 0 ≤ leviFormDiag (φ ∘ γ) 0 1 := leviFormDiag_comp_right hφ hγ 1 ▸ nonneg _
  exact ((h.laplacianGE γ hγ rfl).add (hφ.comp 0 (hγ.contDiffAt.restrict_scalars ℝ))).mono
    (by simpa)

/-- A `C²` function with nonnegative Levi form at `z` is plurisubharmonic at `z`. -/
theorem plurisubharmonicAt_coe [CompleteSpace E] (hφ : ContDiffAt ℝ 2 φ z)
    (nonneg : ∀ v, 0 ≤ leviFormDiag φ z v) : PlurisubharmonicAt (φ ·) z := by
  simpa using (plurisubharmonicAt_const EReal.zero_ne_top).add_coe hφ nonneg

/-- If a `C²` function `u` on `ℂ` has `Δu / 4 ≤ b` at `z`, then `b |t|² - u` is plurisubharmonic
at the point `z`. -/
theorem plurisubharmonicAt_mul_norm_sq_sub {u : ℂ → ℝ} {z : ℂ} {b : ℝ} (hu : ContDiffAt ℝ 2 u z)
    (le : leviFormDiag u z 1 ≤ b) : PlurisubharmonicAt (fun t ↦ (b * ‖t‖ ^ 2 - u t : ℝ)) z := by
  obtain ⟨square, levi⟩ := by simpa using (contDiffAt_const (x := z) (c := 0)).add_mul_norm_sq b
  refine plurisubharmonicAt_coe (square.sub hu) fun v ↦ ?_
  rw [← mul_one v, ← smul_eq_mul, leviFormDiag_smul_right, leviFormDiag_sub square hu, levi]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 le)

/-- If `w` is plurisubharmonic at `z` and `c ≥ 0`, so is `c w`. -/
theorem PlurisubharmonicAt.const_mul (h : PlurisubharmonicAt w z) {c : ℝ} (hc : 0 ≤ c) :
    PlurisubharmonicAt (fun y ↦ c * w y) z := by
  have multiple : ContinuousAt (fun x : EReal ↦ c * x) (w z) :=
    EReal.Tendsto.const_mul tendsto_id (by simp) (by simp)
  exact ⟨multiple.comp_upperSemicontinuousAt h.1 (monotone_mul_left_of_nonneg (mod_cast hc)),
    by simp [EReal.mul_ne_top, hc, h.ne_top],
    fun γ hγ centre ↦ mul_zero c ▸ (h.laplacianGE γ hγ centre).const_mul hc⟩

/-- If `w₁` and `w₂` are plurisubharmonic at `z`, so is their maximum. -/
theorem PlurisubharmonicAt.max (h₁ : PlurisubharmonicAt w₁ z) (h₂ : PlurisubharmonicAt w₂ z) :
    PlurisubharmonicAt (fun y ↦ max (w₁ y) (w₂ y)) z := by
  -- The function that is larger at `z` lies below the maximum and agrees with it at `z`.
  obtain hw₁ | hw₂ := max_choice (w₁ z) (w₂ z)
  · exact h₁.of_eventuallyLE (h₁.1.sup h₂.1) (.of_forall fun _ ↦ le_max_left ..) hw₁.symm
  · exact h₂.of_eventuallyLE (h₁.1.sup h₂.1) (.of_forall fun _ ↦ le_max_right ..) hw₂.symm

/-- If `w` is plurisubharmonic at `z` and `f` is analytic at `z` with `f z ≠ 0`, then so is
`w + a log |f|`, for a real `a` of either sign. -/
theorem PlurisubharmonicAt.add_mul_log_norm [CompleteSpace E] (h : PlurisubharmonicAt w z) (a : ℝ)
    {f : E → ℂ} (hf : AnalyticAt ℂ f z) (ne : f z ≠ 0) :
    PlurisubharmonicAt (fun x ↦ w x + (a * log ‖f x‖ : ℝ)) z :=
  h.add_coe (contDiffAt_const.mul (hf.contDiffAt_log_norm ne))
    (by simp [leviFormDiag_const_mul, leviFormDiag_log_norm hf ne])

/-- If `w` is plurisubharmonic at `z` and `f` is a map to a normed space that is analytic at `z`,
then `w + log ‖f‖` is plurisubharmonic at `z`. Here `log 0 = -∞`, and `f z` may be zero. -/
theorem PlurisubharmonicAt.add_log_enorm (h : PlurisubharmonicAt w z) {f : E → F}
    (hf : AnalyticAt ℂ f z) : PlurisubharmonicAt (fun y ↦ w y + ENNReal.log ‖f y‖ₑ) z := by
  -- The sum is upper semicontinuous, as neither term is `+∞`.
  have usc := h.upperSemicontinuousAt.add'
    (ENNReal.continuous_log.continuousAt.comp hf.continuousAt.eNorm).upperSemicontinuousAt
    (EReal.continuousAt_add (.inl h.ne_top) (.inr (by simp)))
  refine ⟨usc, EReal.add_ne_top h.ne_top (by simp), ?_⟩
  rintro γ hγ rfl
  -- For a norming functional `l` of `f z`, the function `|l ∘ f|` lies below `‖f‖` and agrees with
  -- it at `z`.
  obtain ⟨l, norm_l, hl⟩ := exists_dual_vector'' ℂ (f (γ 0))
  have below (t) : ‖l (f (γ t))‖ ≤ ‖f (γ t)‖ := by simpa using l.le_of_opNorm_le norm_l _
  simpa using! (h.laplacianGE γ hγ rfl).add_log_of_minorant (f := fun t ↦ ‖f (γ t)‖) (q := 0)
    ((l.analyticAt _).comp (hf.comp hγ)) continuousAt_const (by simp [hl]) (by simp [below])

/-- The logarithm of the norm of a holomorphic map is plurisubharmonic. -/
theorem plurisubharmonicAt_log_enorm {f : E → F} (hf : AnalyticAt ℂ f z) :
    PlurisubharmonicAt (fun y ↦ ENNReal.log ‖f y‖ₑ) z := by
  simpa using (plurisubharmonicAt_const EReal.zero_ne_top).add_log_enorm hf

end SeveralVariables
