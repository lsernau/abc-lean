import Lib.Automorphic.Form
import Lib.Automorphic.Series.Poincare
import Lib.Complex.Holomorphic.ExponentialType
import Lib.Hermitian.Cusp.Family
import Lib.Hermitian.Automorphism.RealApproximation

/-!
# Growth and decay of a form along a cusp

This file estimates an automorphic form on the part of a hermitian symmetric domain that leads to a
cusp. A cusp `a` is given by commuting nilpotent integral vectors `N_j` of the Lie algebra. For `x`
in the domain and `Im z_j ≥ 0`, the point `exp (∑ z_j ad N_j) x` lies in the domain. It is
holomorphic and of polynomial growth in `z` (`Cusp.isPolyBounded_translate`). The weight `k` slash
operator turns `f` into a holomorphic function of `z`, its value along the cusp (`Cusp.slashValue`),
which is at most the Petersson norm of `f` at that point.

Let `f` have weight `k > 0` for an arithmetic group and bounded Petersson norm (`boundedForms`, the
cusp forms). Along each rational ray its value is periodic and tends to zero, so it decays
exponentially, and so does the Petersson norm of `f` (`Cusp.peterssonNorm_le_exp`). The estimates
are used in `Cusp.MaximumPrinciple` and `Cusp.DecayRate`.

Reference: Borel, Automorphic forms on reductive groups, 2007, Prop 7.7, Cor 7.8, Thm 7.9 of the
preprint.
-/

open Matrix Complex Filter Topology SeveralVariables
open scoped Matrix.Norms.Operator

noncomputable section

namespace HermitianDatum

variable {n k : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {x y : Fin n → ℝ}
  {f : (Fin n → ℝ) → ℂ}

namespace Cusp

variable (a : D.Cusp) {z : Fin a.m → ℂ}

/-- The translation `exp (∑ z_j ad N_j)` is bounded by a polynomial in `‖z‖`. -/
theorem isPolyBounded_translation {l : Filter (Fin a.m → ℂ)} :
    IsPolyBounded l a.translation id :=
  have linear : IsPolyBounded l (fun z => D.ad ℂ (a.combination z)) id :=
    ((D.ad ℂ ∘ₗ a.combination).restrictScalars ℝ).isPolyBounded
  ((linear.norm.add (isPolyBounded_const 1)).pow 2).of_le (.of_forall a.norm_translation_le)

/-- The automorphy factor of `exp (∑ z_j ad N_j)` at `x` is bounded by a polynomial in `‖z‖`. -/
theorem isPolyBounded_automorphyFactor {l : Filter (Fin a.m → ℂ)} :
    IsPolyBounded l (fun z => D.automorphyFactor (a.translation z) x) id := by
  have entry (i j) : IsPolyBounded l (a.translation · i j) id :=
    a.isPolyBounded_translation.norm.of_le (.of_forall fun _ => norm_apply_le_linfty_opNorm ..)
  -- It is a determinant, so a polynomial in linear forms in these entries.
  have linear (p : _ × _) :
      IsPolyBounded l (fun z => (D.coframe * (a.translation z * D.hodgeFrame x)) p.1 p.2) id := by
    simp only [Matrix.mul_apply]
    fun_prop
  simpa [eval_det_mvPolynomialX] using!
    (IsPolyBounded.pi linear).aeval_mvPolynomial (mvPolynomialX _ _ ℂ).det

/-! ### Families of translates -/

variable {a}

/-- For `Im z_j ≥ 0` the translation by `z` takes `x` to a point of the domain, which is the value
of `translate`. -/
theorem isTranslate_translate (hx : x ∈ D.domain) (hz : ∀ j, 0 ≤ (z j).im) :
    D.IsTranslate (a.translation z) x (D.translate (a.translation z) x) :=
  have ⟨_, hy⟩ := a.exists_isTranslate z hz x hx
  hy.translate_eq ▸ hy

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {e : E}
  {ζ : E → Fin a.m → ℂ} (hβ : D.IsHolomorphicMap β {e}) (hζ : AnalyticAt ℂ ζ e)
include hβ hζ

/-- Near `e`, let `β` be a holomorphic map to the domain and `ζ` an analytic family of parameters.
If the translate of `β e` by `exp (∑ ζ_j(e) ad N_j)` lies in the domain, it is holomorphic near
`e`. -/
theorem isHolomorphicMap_translate (hy : D.IsTranslate (a.translation (ζ e)) (β e) y) :
    D.IsHolomorphicMap (fun e => D.translate (a.translation (ζ e)) (β e)) {e} :=
  -- The translate `g x` is the point of the frame `g E_x`. This matrix is analytic in `e`, and the
  -- point of a frame is holomorphic in the frame.
  let B (e) i j := (a.translation (ζ e) * D.hodgeFrame (β e)) i j
  have frame : AnalyticAt ℂ B e := analyticAt_matrix_iff_pi.1
    (((a.analyticAt_translation _).comp hζ).matrix_mul (hβ.analyticAt_hodgeFrame rfl))
  have point : D.IsHolomorphicMap (fun B => D.framePoint (of B)) {B e} :=
    (framePoint_eq_and_isHolomorphicMap hy.isFrame).2
  point.comp (forall_eq.2 frame) (Set.mapsTo_singleton.2 rfl)

variable (a) in
/-- Near `e`, let `β` be a holomorphic map to the domain and `ζ` an analytic family of parameters.
Then the automorphy factor at `β e` of the translation by `ζ e` is analytic in `e`. -/
theorem analyticAt_automorphyFactor :
    AnalyticAt ℂ (fun e => D.automorphyFactor (a.translation (ζ e)) (β e)) e :=
  hβ.analyticOnNhd_automorphyFactor (fun i j => forall_eq.2 <|
    analyticAt_matrix_iff.1 ((a.analyticAt_translation _).comp hζ) i j) e rfl

end Family

/-- For `Im z_j ≥ 0` the point `exp (∑ z_j ad N_j) x` is bounded by a polynomial in `‖z‖`. -/
theorem isPolyBounded_translate (hx : x ∈ D.domain) :
    IsPolyBounded (𝓟 {z | ∀ j, 0 ≤ (z j).im}) (fun z => D.translate (a.translation z) x) id := by
  -- At the translate `y` the metric `√k(y, y)` is at most `b / ‖y‖`, and at least `√k(x, x) / |j|`.
  obtain ⟨b, kernel⟩ := D.exists_kernelMetric_mul_le
  let J (z) := ‖D.automorphyFactor (a.translation z) x‖
  have factor :
      IsPolyBounded (𝓟 {z | ∀ j, 0 ≤ (z j).im}) J id := a.isPolyBounded_automorphyFactor.norm
  refine (factor.const_mul (b / D.kernelMetric x)).of_le (eventually_principal.2 fun z hz => ?_)
  set y := D.translate (a.translation z) x
  have hy : D.IsTranslate (a.translation z) x y := isTranslate_translate hx hz
  rw [div_mul_eq_mul_div, le_div_iff₀ (mod_cast kernelMetric_pos hx)]
  calc ‖y‖ * D.kernelMetric x ≤ (1 + ‖y‖) * (D.kernelMetric y * J z) := by
        grw [a.kernelMetric_le_mul_norm_automorphyFactor hz hy, ← zero_le_one, zero_add]
    _ ≤ b * J z := by grw [← mul_assoc, mul_comm (1 + _), kernel y hy.1]

/-! ### The value along the cusp -/

variable (a) in
/-- The value of `f` along the cusp, as a function of the parameters `z`: the value at `x` of the
slash `f(g x) / j(g, x) ^ k` by `g = exp (∑ z_j ad N_j)`, scaled by the metric at `x` so that its
absolute value is the Petersson norm of this slash. It is meaningful if `g x` lies in the domain, as
it does if all `Im z_j ≥ 0`. For a modular form on the upper half plane it is a constant times
`f(x + z)`. -/
def slashValue (k : ℕ) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (z : Fin a.m → ℂ) : ℂ :=
  f (D.translate (a.translation z) x) *
    (D.kernelMetric x / D.automorphyFactor (a.translation z) x) ^ k

/-- Let `Im z = t`, and let `∑ t_j N_j` be `∑ l_j e j` in a polydisc at `x`. The Petersson norm of
`f` at `y = exp (∑ z_j ad N_j) x` is the absolute value of `slashValue` at `z` times the `k`-th
power of `∏ (1 + l_j) ^ a_j`, the factor by which the translation multiplies volumes. -/
theorem peterssonNorm_eq_norm_slashValue_mul {t} {P : D.Polydisc x} {l}
    (eq : a.combination t = P.combination l) (pos : ∀ j, 0 < 1 + l j)
    (hy : D.IsTranslate (a.translation z) x y) (ht : ∀ j, (z j).im = t j) :
    D.peterssonNorm k f y = ‖a.slashValue k f x z‖ * P.volumeFactor (1 + l ·) ^ k := by
  have metric : D.kernelMetric y = D.kernelMetric x * P.volumeFactor (1 + l ·) /
      ‖D.automorphyFactor (a.translation z) x‖ :=
    eq_div_of_mul_eq (norm_ne_zero_iff.2 hy.automorphyFactor_ne_zero)
      (kernelMetric_mul_norm_automorphyFactor eq pos hy ht)
  simp [peterssonNorm, slashValue, hy.translate_eq, metric, mul_pow, div_pow, field]

/-- For `Im z_j ≥ 0` the value along the cusp at `z` is at most the Petersson norm at
`y = exp (∑ z_j ad N_j) x` in absolute value. -/
theorem norm_slashValue_le_peterssonNorm (hz : ∀ j, 0 ≤ (z j).im)
    (hy : D.IsTranslate (a.translation z) x y) :
    ‖a.slashValue k f x z‖ ≤ D.peterssonNorm k f y := by
  have metric : D.kernelMetric x / ‖D.automorphyFactor (a.translation z) x‖ ≤ D.kernelMetric y :=
    div_le_of_le_mul₀ (norm_nonneg _) (by positivity)
      (a.kernelMetric_le_mul_norm_automorphyFactor hz hy)
  grw [peterssonNorm, ← metric]
  simp [slashValue, hy.translate_eq]

/-- Let `ζ` be an analytic family of parameters with `Im ζ_j ≥ 0` at `e`. If `f` is analytic along
the translates of `x`, so is its value along the cusp, since the automorphy factor is analytic and
nonzero. -/
theorem analyticAt_slashValue {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {e : E}
    {ζ : E → Fin a.m → ℂ} (hx : x ∈ D.domain) (hζ : AnalyticAt ℂ ζ e) (upper : ∀ j, 0 ≤ (ζ e j).im)
    (value : AnalyticAt ℂ (fun e => f (D.translate (a.translation (ζ e)) x)) e) :
    AnalyticAt ℂ (fun e => a.slashValue k f x (ζ e)) e :=
  value.mul <| .pow (analyticAt_const.div
    (a.analyticAt_automorphyFactor (isHolomorphicMap_const hx) hζ)
    (isTranslate_translate hx upper).automorphyFactor_ne_zero) k

/-- The value along the cusp of a holomorphic function is complex differentiable at every `z` with
all `Im z_j ≥ 0`. -/
theorem differentiableAt_slashValue (hf : D.IsHolomorphic f) (hx : x ∈ D.domain)
    (hz : ∀ j, 0 ≤ (z j).im) : DifferentiableAt ℂ (a.slashValue k f x) z :=
  have orbit := isHolomorphicMap_translate (isHolomorphicMap_const hx) analyticAt_id
    (isTranslate_translate (a := a) hx hz)
  (analyticAt_slashValue hx analyticAt_id hz (hf.analyticOnNhd_comp orbit z rfl)).differentiableAt

/-! ### Decay along a rational ray

Here `N = ∑ e_j N_j` has natural coefficients, and `ζ` runs through the upper half plane. -/

variable [Γ.FiniteIndex] {e : Fin a.m → ℕ}

variable (a e) in
/-- Let `f` have weight `k` for a group `Γ` of finite index. Along the ray `exp (ζ ad N) x` its
value `slashValue` has a period `2 i`, where `i` is a positive integer of at most the index of
`Γ`. -/
theorem exists_slashValue_add_eq (hf : D.HasWeight Γ k f) (hx : x ∈ D.domain) :
    ∃ i ∈ Set.Ioc 0 Γ.index, ∀ ζ : ℂ, 0 ≤ ζ.im →
      a.slashValue k f x (fun j => (ζ + (2 * i : ℝ)) * e j) = a.slashValue k f x (ζ * e ·) := by
  -- The translation `γ` by `2 e` is integral, so `γ ^ i ∈ Γ` for some `i` up to the index.
  obtain ⟨γ, -, eq⟩ := a.exists_mem_congruenceSubgroup_eq_translation 1 (e ·)
  obtain ⟨i, pos, le, mem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero Γ.index_ne_zero γ
  refine ⟨i, ⟨pos, le⟩, fun ζ hζ => ?_⟩
  have shift : (a.translation fun j => (ζ + (2 * i : ℝ)) * e j) =
      (γ ^ i).1.1.map (↑) * a.translation (ζ * e ·) := by
    rw [show (γ ^ i).1.1.map ((↑) : ℤ → ℂ) = γ.1.1.map (↑) ^ i from
      γ.1.1.map_pow (Int.castRingHom ℂ) i, eq, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
    congr 1 with j
    simp
    ring
  -- If `y` has the parameter `ζ`, then `γ ^ i y` has the parameter `ζ + 2 i`. Both `f` and the
  -- `k`-th power of the automorphy factor are multiplied by `J ^ k`.
  obtain ⟨y, hy⟩ := a.exists_isTranslate (ζ * e ·) (fun j => by simpa using by positivity) x hx
  have moved := isTranslate_act (γ ^ i) hy.1
  let J := D.automorphyFactor ((γ ^ i).1.1.map (↑)) y
  have ne : J ≠ 0 := moved.automorphyFactor_ne_zero
  calc _ = J ^ k * f y *
        (D.kernelMetric x / (J * D.automorphyFactor (a.translation (ζ * e ·)) x)) ^ k := by
        rw [slashValue, shift, (hy.trans moved).translate_eq, hf.apply_act mem hy.1,
          hy.automorphyFactor_mul]
    _ = _ := by simp [slashValue, hy.translate_eq, div_pow, mul_pow, field]

/-- **Exponential decay along a ray.** Let `f` be a bounded form (`boundedForms`) of weight `k > 0`
for a group `Γ` of finite index `L = Γ.index`, with Petersson norm at most `M` on the domain. Let
`N = ∑ e_j N_j` combine the nilpotent vectors `N_j` of the cusp with natural numbers `e_j`, not all
zero. For each `x` in the domain and `t > 0`, the Petersson norm of `f` at `exp (i t ad N) x` is at
most `2 ^ (n k) M exp (-t / L)`, where `n` is the dimension of the Lie algebra. -/
theorem peterssonNorm_le_exp (hk : 0 < k) (hf : f ∈ D.boundedForms Γ k) {M : ℝ}
    (bound : ∀ y ∈ D.domain, D.peterssonNorm k f y ≤ M) (hx : x ∈ D.domain) (he : e ≠ 0) {t : ℝ}
    (ht : 0 < t) : D.peterssonNorm k f (D.translate (a.translation (I * t * e ·)) x) ≤
      2 ^ (n * k) * M * Real.exp (-(t / Γ.index)) := by
  -- The ray lies in a polydisc. At the point `exp (ζ ad N) x` the Petersson norm is
  -- `|F ζ| V (Im ζ) ^ k`, for the value `F` along the cusp and the volume
  -- `V s = ∏ (1 + s l_j) ^ a_j`.
  obtain ⟨P, l, eq, hl⟩ := a.exists_polydisc hx (t := (e ·)) (by simp)
  let z (ζ : ℂ) (j) := ζ * e j
  let F (ζ) := a.slashValue k f x (z ζ)
  let V (s : ℝ) := P.volumeFactor (1 + s * l ·)
  have upper {ζ : ℂ} (hζ : 0 ≤ ζ.im) (j) : 0 ≤ (z ζ j).im := by simpa [z] using by positivity
  have pos {s : ℝ} (hs : 0 ≤ s) (j) : 0 < 1 + s * l j := by positivity [hl j]
  have V_pos {s : ℝ} (hs : 0 ≤ s) : 0 < V s ^ k := pow_pos (P.volumeFactor_pos (pos hs)) k
  have norm_eq {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
      D.peterssonNorm k f (D.translate (a.translation (z ζ)) x) = ‖F ζ‖ * V ζ.im ^ k :=
    peterssonNorm_eq_norm_slashValue_mul (t := ζ.im • fun j => (e j : ℝ)) (l := ζ.im • l)
      (by simp [eq]) (pos hζ) (isTranslate_translate hx (upper hζ)) (by simp [z])
  have le_M {ζ : ℂ} (hζ : 0 ≤ ζ.im) : ‖F ζ‖ ≤ M / V ζ.im ^ k :=
    (le_div_iff₀ (V_pos hζ)).2 (norm_eq hζ ▸ bound _ (isTranslate_translate hx (upper hζ)).1)
  -- The volume tends to infinity, so `F` tends to zero.
  have far : Tendsto V atTop atTop :=
    tendsto_volumeFactor_smul eq hl (by simpa [funext_iff] using he)
  have tendsto : Tendsto F (comap im atTop) (𝓝 0) :=
    squeeze_zero_norm' ((tendsto_comap.eventually_ge_atTop 0).mono fun _ => le_M) <|
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk.ne').comp (far.comp tendsto_comap))
  -- From the depth `t / 2` to `t` the volume gains at most the factor `2 ^ n`.
  have hM : 0 ≤ M := peterssonNorm_nonneg.trans (bound x hx)
  have nonneg {ζ : ℂ} (hζ : t / 2 < ζ.im) : 0 ≤ ζ.im := by linarith
  have bounded (ζ : ℂ) (hζ : t / 2 < ζ.im) : ‖F ζ‖ ≤ 2 ^ (n * k) * M / V t ^ k := by
    have doubling : V t ≤ 2 ^ n * V ζ.im := P.volumeFactor_le_pow_mul one_le_two fun j =>
      ⟨pos ht.le j, by nlinarith [hl j]⟩
    have := P.volumeFactor_pos (pos ht.le)
    grw [le_M (nonneg hζ), doubling, mul_pow, pow_mul, mul_div_mul_left _ _ (by positivity)]
  -- Apply Schwarz's lemma on the half plane `Im ζ > t / 2`, where `F` has a period `2 i ≤ 2 L`.
  obtain ⟨i, ⟨i_pos, le⟩, period⟩ := a.exists_slashValue_add_eq e hf.2.1 hx
  have schwarz : ‖F (I * t)‖ ≤
      2 ^ (n * k) * M / V t ^ k * Real.exp (-2 * Real.pi * ((I * t).im - t / 2) / (2 * i)) :=
    norm_le_mul_exp_of_periodic (by positivity)
      (fun ζ hζ => (differentiableAt_slashValue hf.1 hx (upper (nonneg hζ))).comp ζ (by fun_prop))
      (fun ζ hζ => period ζ (nonneg hζ)) bounded tendsto (by simpa)
  have exponent : -2 * Real.pi * ((I * t).im - t / 2) / (2 * i) ≤ -(t / Γ.index) :=
    calc _ = -(Real.pi / 2 * t / i) := by simp [field]; ring
      _ ≤ _ := by grw [← Real.two_le_pi, ← le, div_self two_ne_zero, one_mul]
  have := V_pos ht.le
  calc _ = ‖F (I * t)‖ * V t ^ k := by simpa using norm_eq (ζ := I * t) (by simpa using ht.le)
    _ ≤ _ := by grw [schwarz, exponent, div_mul_eq_mul_div, div_mul_cancel₀ _ this.ne']

end Cusp

end HermitianDatum
