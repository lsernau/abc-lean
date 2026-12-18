import Lib.Complex.Holomorphic.QParam
import Lib.Complex.Uniformization.Surface
import Lib.LaurentSeries.Convergent
import Lib.Modular.Expansions.LaurentSeries
import Lib.Modular.Invariant

/-!
# Holomorphic functions on `ℍ`: orders of vanishing and Laurent expansions

This file lets one compute with modular functions through their `q`-expansions. For `N ≥ 1` put
`q = exp (2 π i τ / N)`. A function `f` on the upper half-plane `ℍ` has the expansion `φ` of level
`N` (`HasQExpansion N f φ`) if the Laurent series `φ` in `q` converges to `f` at every point.

A holomorphic function of period `N` with at most a pole at `∞` has an expansion
(`exists_hasQExpansion`). It is unique (`HasQExpansion.unique`), by Cauchy's inequality on a
horizontal line. The functions with an expansion form an integral domain `QSeriesFunction N`, closed
under `d/dτ` and under holomorphic quotients (`dvd_of_coe_eq_mul`); so a nonzero one divides
another if the orders of vanishing on `ℍ` allow it (`QSeriesFunction.dvd_of_orderAt_le`). The file
also has a maximum principle above a horizontal line and the effect on the expansion of a change
of level and of a translation. The expansions of `E₄`, `E₆`, `Δ` and `j`, and the modular forms and
Hecke operators of `Lib.Modular`, are built on it.
-/

open UpperHalfPlane Function.Periodic Filter Topology Derivative LaurentSeries
open scoped Manifold MatrixGroups Real

namespace Modular

variable {N : ℕ} {f g : ℍ → ℂ} {φ ψ : ℂ⸨X⸩}

/-! ### Orders of vanishing -/

/-- On `ℍ` the order of vanishing is that of the function of a complex variable. -/
theorem orderAt_eq (f : ℍ → ℂ) (τ : ℍ) :
    orderAt f τ = analyticOrderAt (fun z => f (ofComplex z)) τ := rfl

/-- For `γ ∈ SL(2, ℤ)`, the order of `f ∘ γ` at `τ` is the order of `f` at `γ τ`. -/
theorem orderAt_comp_smul (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    orderAt (fun τ => f (γ • τ)) τ = orderAt f (γ • τ) := by
  have det_pos : 0 < (γ : GL (Fin 2) ℝ).det.val := by simp
  simpa [orderAt_eq, Function.comp_def] using
    analyticOrderAt_comp_of_deriv_ne_zero (f := fun z => f (ofComplex z))
      (analyticAt_smul det_pos τ) (deriv_smul_ne_zero det_pos τ)

theorem orderAt_mul (hf : MDiff f) (hg : MDiff g) (τ : ℍ) :
    orderAt (f * g) τ = orderAt f τ + orderAt g τ :=
  (hf.contMDiff τ).orderAt_mul (hg.contMDiff τ)

theorem orderAt_eq_zero_iff (hf : MDiff f) (τ : ℍ) : orderAt f τ = 0 ↔ f τ ≠ 0 :=
  (hf.contMDiff τ).orderAt_eq_zero_iff

/-- A factor that does not vanish at `τ` does not change the order of vanishing there. -/
theorem orderAt_mul_of_ne_zero {τ : ℍ} (hf : MDiff f) (hg : MDiff g) (ne_zero : f τ ≠ 0) :
    orderAt (f * g) τ = orderAt g τ := by
  rw [orderAt_mul hf hg, orderAt_of_ne_zero ne_zero, zero_add]

theorem orderAt_pow (hf : MDiff f) (n : ℕ) (τ : ℍ) : orderAt (f ^ n) τ = n * orderAt f τ := by
  rw [← nsmul_eq_mul]
  exact analyticOrderAt_pow (analyticAt_ofComplex hf τ) n

theorem orderAt_coe_sub (τ z : ℍ) :
    orderAt (fun z : ℍ => (z - τ : ℂ)) z = Set.indicator {τ} 1 z :=
  orderAt_chartAt_sub trivial

theorem mdifferentiable_coe_sub (τ : ℍ) : MDiff fun z : ℍ => (z - τ : ℂ) :=
  mdifferentiable_coe.sub mdifferentiable_const

/-- If `f` vanishes everywhere to at least the order of `g`, then `f` is `g` times a holomorphic
function. -/
theorem exists_eq_mul_of_orderAt_le (hf : MDiff f) (hg : MDiff g)
    (le : ∀ τ, orderAt g τ ≤ orderAt f τ) : ∃ K : ℍ → ℂ, MDiff K ∧ f = g * K := by
  choose K hK eq using exists_forall_eq_mul_of_orderAt_le (K := Set.univ)
    (fun τ _ => hf.contMDiff τ) (fun τ _ => hg.contMDiff τ) fun τ _ => le τ
  exact ⟨K, fun τ => (hK τ trivial).mdifferentiableAt (by simp), funext (eq · trivial)⟩

/-- A holomorphic function with a zero of order at least `μ` at `τ` is `(z - τ) ^ μ` times a
holomorphic function on `ℍ`. -/
theorem exists_eq_sub_pow_mul {μ : ℕ} {τ : ℍ} (hf : MDiff f) (le_order : μ ≤ orderAt f τ) :
    ∃ K : ℍ → ℂ, MDiff K ∧ f = (fun z : ℍ => (z - τ : ℂ)) ^ μ * K := by
  have holo := mdifferentiable_coe_sub τ
  refine exists_eq_mul_of_orderAt_le hf (holo.pow μ) fun z => ?_
  by_cases h : z = τ <;> simp [orderAt_pow holo, orderAt_coe_sub, h, le_order]

/-- The derivative `D f = (2 π i)⁻¹ df/dτ` vanishes at `τ` to one order less than `f - f τ`. -/
theorem orderAt_normalizedDeriv_add_one (hf : MDiff f) (τ : ℍ) :
    orderAt (normalizedDerivOfComplex f) τ + 1 = orderAt (fun z => f z - f τ) τ := by
  -- Near `τ` the function `D f` is a nonzero constant times the complex derivative of `f`.
  have analytic := analyticAt_ofComplex hf τ
  have deriv_eq : (fun z => normalizedDerivOfComplex f (ofComplex z)) =ᶠ[𝓝 (τ : ℂ)]
      (fun _ => (2 * π * Complex.I)⁻¹) * deriv fun z => f (ofComplex z) := by
    filter_upwards [eventuallyEq_coe_comp_ofComplex τ.im_pos] with z (hz : (ofComplex z : ℂ) = z)
    simp [normalizedDerivOfComplex, hz, Function.comp_def]
  simpa [orderAt_eq, analyticOrderAt_congr deriv_eq, analyticOrderAt_const_mul analytic.deriv] using
    analytic.analyticOrderAt_deriv_add_one

/-! ### Expansions -/

/-- The function `f` has the `q`-expansion `φ` of level `N`: at every `τ ∈ ℍ` the Laurent series
`φ`, evaluated at `q = exp (2 π i τ / N)`, converges absolutely to `f τ`. It is meant for `N ≥ 1`:
for `N = 0` we get `q = 1`, so `f` is constant and `φ` is not unique. -/
def HasQExpansion (N : ℕ) (f : ℍ → ℂ) (φ : ℂ⸨X⸩) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℤ => φ.coeff n * qParam N τ ^ n) (f τ)

theorem qParam_mem_puncturedDisc [NeZero N] (τ : ℍ) :
    qParam N τ ∈ Complex.puncturedDisc :=
  ⟨mem_ball_zero_iff.2 (norm_qParam_lt_one N τ), qParam_ne_zero _⟩

theorem tendsto_qParam (N : ℕ) [NeZero N] :
    Tendsto (fun τ : ℍ => qParam N τ) atImInfty (𝓝[≠] 0) :=
  (qParam_tendsto (mod_cast NeZero.pos N)).comp tendsto_coe_atImInfty

/-- The circle about `0` through `q(w)` lies in the image of the horizontal line through `w`. -/
theorem exists_qParam_eq_of_mem_sphere [NeZero N] {w : ℍ} {q : ℂ}
    (hq : q ∈ Metric.sphere 0 ‖qParam N w‖) : ∃ z : ℍ, z.im = w.im ∧ qParam N z = q := by
  obtain ⟨z, rfl⟩ := Complex.exists_qParam_eq (Nat.cast_pos.2 (NeZero.pos N))
    (Metric.sphere_subset_ball (norm_qParam_lt_one N w) hq)
    (Metric.ne_of_mem_sphere hq (by simp [qParam]))
  exact ⟨z, by simpa [norm_qParam, NeZero.ne N] using hq, rfl⟩

theorem hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (qParam h) (qParam h z * (2 * π * Complex.I / h)) z :=
  ((hasDerivAt_const_mul _).div_const _).cexp

/-- For `a ≠ 0` in `ℕ` or `ℤ`, the sum of `u m` over the multiples `m` of `a` is the sum of
`u (a n)` over all `n`. -/
theorem _root_.hasSum_ite_dvd_iff {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α] {a : α}
    [∀ m, Decidable (a ∣ m)] (ha : a ≠ 0) {u : α → ℂ} {s : ℂ} :
    HasSum (fun m => if a ∣ m then u m else 0) s ↔ HasSum (fun n => u (a * n)) s := by
  rw [← (mul_right_injective₀ ha).hasSum_iff]
  · simp [Function.comp_def]
  · exact fun m hm => ite_eq_right fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩

/-! ### Sums and products -/

namespace HasQExpansion

variable (hf : HasQExpansion N f φ)
include hf

theorem add (hg : HasQExpansion N g ψ) : HasQExpansion N (f + g) (φ + ψ) := fun τ => by
  simpa [add_mul] using (hf τ).add (hg τ)

theorem mul (hg : HasQExpansion N g ψ) : HasQExpansion N (f * g) (φ * ψ) :=
  fun τ => hasSum_coeff_mul_mul_zpow (qParam_ne_zero _) (hf τ) (hg τ)

/-- The value `f τ` is the sum of the expansion `φ` at `q`. -/
theorem eval_qParam (τ : ℍ) : φ.eval (qParam N τ) = f τ :=
  (hf τ).tsum_eq

/-- Two functions with the same expansion are equal. -/
theorem eq (hg : HasQExpansion N g φ) : f = g :=
  funext fun τ => (hf τ).unique (hg τ)

end HasQExpansion

theorem hasQExpansion_single (n : ℤ) (c : ℂ) :
    HasQExpansion N (fun τ => c * qParam N τ ^ n) (HahnSeries.single n c) :=
  fun _ => hasSum_coeff_single_mul_zpow n c _

theorem hasQExpansion_const (c : ℂ) : HasQExpansion N (fun _ => c) (HahnSeries.C c) := by
  simpa using hasQExpansion_single (N := N) 0 c

variable (N) in
/-- The subalgebra of the pairs `(f, φ)` of a function on `ℍ` and a Laurent series that is its
`q`-expansion of level `N`. It is the underlying type of `QSeriesFunction N`. -/
def qExpansionPairs : Subalgebra ℂ ((ℍ → ℂ) × ℂ⸨X⸩) where
  carrier := {x | HasQExpansion N x.1 x.2}
  add_mem' := .add
  mul_mem' := .mul
  algebraMap_mem' c := (algebraMap_eq_hahnSeriesC c).symm.subst (hasQExpansion_const c)

noncomputable section

/-- The `ℂ`-algebra of the functions on `ℍ` with a `q`-expansion of level `N`, each together with
its expansion. For `N ≥ 1` these are the holomorphic functions of period `N` that are meromorphic at
`∞`. -/
def QSeriesFunction (N : ℕ) : Type := qExpansionPairs N
deriving CommRing, Algebra ℂ

namespace QSeriesFunction

/-- The underlying function on `ℍ`, as a homomorphism of `ℂ`-algebras. -/
def toFun : QSeriesFunction N →ₐ[ℂ] ℍ → ℂ := (AlgHom.fst ..).comp (qExpansionPairs N).val

instance : CoeFun (QSeriesFunction N) fun _ => ℍ → ℂ := ⟨toFun⟩

/-- Evaluation at the point `τ` of `ℍ`, as a ring homomorphism. -/
def value (τ : ℍ) : QSeriesFunction N →+* ℂ := (Pi.evalRingHom _ τ).comp toFun.toRingHom

/-- The `q`-expansion, as a ring homomorphism to the Laurent series. -/
def series : QSeriesFunction N →+* ℂ⸨X⸩ := (RingHom.snd ..).comp (qExpansionPairs N).val.toRingHom

/-- A function with a given `q`-expansion, as an element of `QSeriesFunction N`. -/
def _root_.Modular.HasQExpansion.toQSeriesFunction (hf : HasQExpansion N f φ) : QSeriesFunction N :=
  ⟨(f, φ), hf⟩

@[simp] theorem coe_toQSeriesFunction (hf : HasQExpansion N f φ) : hf.toQSeriesFunction = f := (rfl)

@[simp] theorem series_toQSeriesFunction (hf : HasQExpansion N f φ) :
    hf.toQSeriesFunction.series = φ := (rfl)

@[simp] theorem series_algebraMap (c : ℂ) : (algebraMap ℂ (QSeriesFunction N) c).series = .C c :=
  algebraMap_eq_hahnSeriesC c

variable (F : QSeriesFunction N)

theorem hasQExpansion : HasQExpansion N F F.series := F.2

@[simp] theorem series_smul (c : ℂ) : (c • F).series = c • F.series :=
  (smul_eq_algebraMap_mul ..).symm

@[simp] theorem aeval_apply (P : Polynomial ℂ) (τ : ℍ) : P.aeval F τ = P.eval (F τ) := by
  simp [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]

theorem series_injective : Function.Injective (series (N := N)) := fun F G eq =>
  Subtype.ext (Prod.ext (F.hasQExpansion.eq (eq ▸ G.hasQExpansion)) eq)

@[simp] theorem series_eq_zero {F : QSeriesFunction N} : F.series = 0 ↔ F = 0 :=
  map_eq_zero_iff _ series_injective

end QSeriesFunction

end

theorem HasQExpansion.pow (hf : HasQExpansion N f φ) (k : ℕ) : HasQExpansion N (f ^ k) (φ ^ k) :=
  (hf.toQSeriesFunction ^ k).hasQExpansion

instance : IsDomain (QSeriesFunction N) := QSeriesFunction.series_injective.isDomain

theorem hasQExpansion_ofPowerSeries_iff {P : PowerSeries ℂ} :
    HasQExpansion N f (HahnSeries.ofPowerSeries ℤ ℂ P) ↔
      ∀ τ : ℍ, HasSum (fun n : ℕ => P.coeff n * qParam N τ ^ n) (f τ) :=
  forall_congr' fun _ => by
    rw [hasSum_coeff_mul_zpow_iff_nat (zero_le_orderTop_coe _)]
    simp

/-! ### Change of level -/

/-- The series `φ (X ^ e)` has the sum `a` at `s` if and only if `φ` has the sum `a` at `s ^ e`. -/
theorem _root_.LaurentSeries.hasSum_substXPow_iff {e : ℕ} [NeZero e] {s a : ℂ} :
    HasSum (fun n : ℤ ↦ (substXPow e φ).coeff n * s ^ n) a ↔
      HasSum (fun n : ℤ ↦ φ.coeff n * (s ^ e) ^ n) a := by
  simp [coeff_substXPow_eq_ite, hasSum_ite_dvd_iff, NeZero.ne e, zpow_mul]

/-- For `M = N n` one has `q_M ^ n = q_N`. -/
theorem qParam_pow_of_mul_eq {n M : ℕ} [NeZero n] (level : N * n = M) (z : ℂ) :
    qParam M z ^ n = qParam N z := by
  simp [← level, qParam, ← Complex.exp_nat_mul, ← mul_div_assoc, mul_comm (N : ℂ),
    mul_div_mul_left, NeZero.ne n]

/-- A function has the expansion `φ` of level `N` if and only if it has the expansion `φ (X ^ n)` of
level `M = N n`. -/
theorem hasQExpansion_substXPow_iff {n M : ℕ} [NeZero n] (level : N * n = M) :
    HasQExpansion M f (substXPow n φ) ↔ HasQExpansion N f φ := by
  simp only [HasQExpansion, hasSum_substXPow_iff, qParam_pow_of_mul_eq level]

/-! ### Cauchy's inequality, uniqueness and derivatives -/

variable [NeZero N]

/-- A series that converges on the punctured unit disc is the expansion of its sum. -/
theorem hasQExpansion_eval (hφ : φ ∈ convergent 1) :
    HasQExpansion N (fun τ => φ.eval (qParam N τ)) φ :=
  fun τ => hasSum_eval hφ (qParam_mem_puncturedDisc τ)

namespace HasQExpansion

variable (hf : HasQExpansion N f φ)
include hf

/-- An expansion converges on the punctured unit disc. -/
theorem mem_convergent : φ ∈ convergent 1 := by
  intro q hq
  obtain ⟨τ, rfl⟩ := Complex.exists_qParam_eq (Nat.cast_pos.2 (NeZero.pos N)) hq.1 hq.2
  exact (hf τ).summable

/-- A function with an expansion of level `N` has period `N`. -/
theorem vadd_eq (τ : ℍ) : f ((N : ℝ) +ᵥ τ) = f τ := by
  simp [← hf.eval_qParam, qParam, mul_add, add_div, Complex.exp_add, NeZero.ne N]

/-- If the expansion of `f` is `c qⁿ + ⋯`, with no terms of lower degree, then `q ^ (-n) f` tends to
`c` as `Im τ → ∞`; `c` may be zero. -/
theorem tendsto_zpow_mul {n : ℤ} {c : ℂ} (start : StartsWith φ n c) :
    Tendsto (fun τ : ℍ => qParam N τ ^ (-n) * f τ) atImInfty (𝓝 c) := by
  simpa [Function.comp_def, hf.eval_qParam] using
    ((hasSumNearZero_eval hf.mem_convergent).tendsto_zpow_mul start).comp (tendsto_qParam N)

/-- If the expansion of `f` has no pole, `f` tends to its constant term as `Im τ → ∞`. -/
theorem tendsto_coeff_zero (regular : 0 ≤ φ.orderTop) : Tendsto f atImInfty (𝓝 (φ.coeff 0)) := by
  simpa using hf.tendsto_zpow_mul ⟨regular, rfl⟩

/-- **Cauchy's inequality.** On a horizontal line each term of the expansion of `f` is bounded by
the supremum of `‖f‖`. -/
theorem norm_coeff_mul_le {w : ℍ} {M : ℝ} (le : ∀ z : ℍ, z.im = w.im → ‖f z‖ ≤ M) (n : ℤ) :
    ‖φ.coeff n * qParam N w ^ n‖ ≤ M := by
  refine LaurentSeries.norm_coeff_mul_le (fun q hq ↦ ?_) n
  obtain ⟨z, im_eq, rfl⟩ := exists_qParam_eq_of_mem_sphere hq
  exact ⟨_, hf z, le z im_eq⟩

/-- A function `f` with the expansion `φ` is zero if and only if `φ` is. -/
theorem eq_zero_iff : f = 0 ↔ φ = 0 := by
  constructor <;> rintro rfl
  · -- By Cauchy's inequality with the bound `0`, every term of the expansion vanishes at `τ = i`.
    ext n
    have term_le : ‖φ.coeff n * qParam N I ^ n‖ ≤ 0 := hf.norm_coeff_mul_le (by simp) n
    simpa [zpow_ne_zero, qParam_ne_zero] using norm_le_zero_iff.1 term_le
  · -- The zero function has the same expansion.
    exact hf.eq fun _ => by simp

/-- **Uniqueness of the expansion.** A function has at most one `q`-expansion of level `N ≥ 1`. -/
theorem unique (hψ : HasQExpansion N f ψ) : φ = ψ :=
  sub_eq_zero.1
    ((hf.toQSeriesFunction - hψ.toQSeriesFunction).hasQExpansion.eq_zero_iff.1 (sub_self f))

/-- If `f` has the expansion `φ`, its derivative at `τ` is `φ' (q) · q · 2 π i / N`. -/
theorem hasDerivAt (τ : ℍ) : HasDerivAt (f ∘ ofComplex)
    ((derivative ℂ φ).eval (qParam N τ) * (qParam N τ * (2 * π * Complex.I / N))) τ := by
  refine ((hasDerivAt_eval hf.mem_convergent (qParam_mem_puncturedDisc τ)).comp (τ : ℂ)
    (hasDerivAt_qParam N τ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  simpa [ofComplex_apply_of_im_pos hz] using (hf.eval_qParam ⟨z, hz⟩).symm

/-- A function with an expansion is holomorphic. -/
theorem mdifferentiable : MDiff f :=
  fun τ => UpperHalfPlane.mdifferentiableAt_iff.2 (hf.hasDerivAt τ).differentiableAt

/-- If `f` has the expansion `φ`, then `(2 π i)⁻¹ df/dτ` has the expansion `(q / N) dφ/dq`. -/
theorem normalizedDeriv :
    HasQExpansion N (normalizedDerivOfComplex f) (.single 1 (N⁻¹ : ℂ) * derivative ℂ φ) := by
  have deriv_eq : normalizedDerivOfComplex f =
      (fun τ : ℍ => (N⁻¹ : ℂ) * qParam N τ ^ (1 : ℤ)) *
        fun τ : ℍ => (derivative ℂ φ).eval (qParam N τ) := by
    ext τ
    simp only [Pi.mul_apply, normalizedDerivOfComplex, (hf.hasDerivAt τ).deriv]
    field_simp
  rw [deriv_eq]
  exact (hasQExpansion_single 1 _).mul
    (hasQExpansion_eval (derivative_mem_convergent hf.mem_convergent))

/-- If `f` has a nonzero expansion, and `g` and `g'` are holomorphic with `g f = g' f`, then
`g = g'`. -/
theorem mul_right_cancel {g' : ℍ → ℂ} (hφ : φ ≠ 0) (hg : MDiff g) (hg' : MDiff g')
    (mul_eq : g * f = g' * f) : g = g' := by
  rw [← sub_eq_zero, ← sub_mul, UpperHalfPlane.mul_eq_zero_iff (hg.sub hg') hf.mdifferentiable,
    hf.eq_zero_iff] at mul_eq
  exact sub_eq_zero.1 (mul_eq.resolve_right hφ)

/-! ### The maximum principle -/

open Metric in
/-- **Maximum principle above a horizontal line.** If `f` has an expansion without pole, then on the
half-plane `Im z ≥ Im c` it is largest at a point `u` of the line `Im u = Im c`. -/
theorem exists_norm_le (regular : 0 ≤ φ.orderTop) (c : ℍ) :
    ∃ u : ℍ, u.im = c.im ∧ ∀ z : ℍ, c.im ≤ z.im → ‖f z‖ ≤ ‖f u‖ := by
  -- The function is the sum of a power series in `q`, and the line is a circle.
  have pos : 0 < ‖qParam N c‖ := norm_pos_iff.2 (qParam_ne_zero _)
  obtain ⟨q, hq, largest⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    (nonempty_ball.2 pos) <| (differentiableOn_eval_of_zero_le_orderTop hf.mem_convergent
      regular).diffContOnCl_ball (closedBall_subset_ball (norm_qParam_lt_one N c))
  obtain ⟨u, im_eq, rfl⟩ := exists_qParam_eq_of_mem_sphere (frontier_ball_subset_sphere hq)
  refine ⟨u, im_eq, fun z hz ↦ ?_⟩
  have inside : qParam N z ∈ closure (ball 0 ‖qParam N c‖) := by
    rw [closure_ball _ pos.ne', mem_closedBall_zero_iff]
    simp only [norm_qParam, coe_im, neg_mul, neg_div]
    gcongr
  simpa [hf.eval_qParam] using largest inside

/-! ### Translation -/

omit [NeZero N] in
/-- If a self-map `v` of `ℍ` multiplies `q` by `ζ`, then `f ∘ v` has the expansion `φ (ζ X)`. -/
theorem comp_of_qParam_eq {v : ℍ → ℍ} {ζ : ℂˣ} (hv : ∀ τ, qParam N (v τ) = ζ * qParam N τ) :
    HasQExpansion N (fun τ => f (v τ)) (rescale ζ φ) := fun τ => by
  simpa [hv, mul_zpow, mul_assoc, mul_left_comm] using hf (v τ)

omit [NeZero N] in
/-- The translate `f (τ + b)` has the expansion `φ (ζ X)` with `ζ = exp (2 π i b / N)`. -/
theorem vadd {b : ℝ} {ζ : ℂˣ} (root : ζ = qParam N b) :
    HasQExpansion N (fun τ => f (b +ᵥ τ)) (rescale ζ φ) :=
  hf.comp_of_qParam_eq (by simp [root, Complex.qParam_add])

/-- Let `f` and `g` have the expansions `φ` and `ψ`. If `g τ = f (τ + b)` for an integer `b`, the
`m`-th coefficient of `ψ` is `exp (2 π i b m / N)` times that of `φ`. -/
theorem coeff_eq_of_T_zpow_smul (hg : HasQExpansion N g ψ) {b : ℤ}
    (eq : ∀ τ, f (ModularGroup.T ^ b • τ) = g τ) (m : ℤ) :
    ψ.coeff m = ZMod.stdAddChar (b * m : ZMod N) * φ.coeff m := by
  -- The translation multiplies `q` by `ζ = exp (2 π i b / N)`, so `ψ = φ (ζ X)` by uniqueness, and
  -- the `m`-th coefficient gains the factor `ζ ^ m`.
  let ζ := (ZMod.stdAddChar.val_isUnit (b : ZMod N)).unit
  have root : ζ = qParam N (b : ℝ) := by simp [ζ, ZMod.stdAddChar_coe, qParam]
  obtain rfl : ψ = rescale ζ φ :=
    hg.unique (by simpa only [← modular_T_zpow_smul, eq] using hf.vadd root)
  simp [ζ, ← AddChar.map_zsmul_eq_zpow, mul_comm]

/-- In the expansion of level `N` of a function of period one, the `m`-th coefficient vanishes
unless `N` divides `m`. -/
theorem coeff_eq_zero_of_not_dvd (periodic : ∀ τ, f (ModularGroup.T • τ) = f τ) {m : ℤ}
    (hm : ¬(N : ℤ) ∣ m) : φ.coeff m = 0 :=
  eq_zero_of_eq_stdAddChar_mul ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.2 hm)
    (by simpa using hf.coeff_eq_of_T_zpow_smul hf (b := 1) periodic m)

end HasQExpansion

/-! ### Existence -/

/-- Let `f` be holomorphic of period `N`, and let `q ^ A f` be bounded at `∞`. Then `f` has a
`q`-expansion of level `N` with a pole of order at most `A`. -/
theorem exists_hasQExpansion (hf : MDiff f) (periodic : ∀ τ, f ((N : ℝ) +ᵥ τ) = f τ) {A : ℤ}
    (bounded : IsBoundedAtImInfty fun τ : ℍ => qParam N τ ^ A * f τ) :
    ∃ φ, HasQExpansion N f φ ∧ (-A : ℤ) ≤ φ.orderTop := by
  have monomial : HasQExpansion N (fun τ => qParam N τ ^ A) (HahnSeries.single A 1) := by
    simpa only [one_mul] using hasQExpansion_single (N := N) A 1
  -- The bounded function `g = q ^ A f` is the sum of a power series.
  let g (τ : ℍ) := qParam N τ ^ A * f τ
  have series : HasQExpansion N g (qExpansion N g) := hasQExpansion_ofPowerSeries_iff.2 <|
    hasSum_qExpansion (mod_cast NeZero.pos N)
      (periodic_comp_ofComplex fun τ => congr($(monomial.vadd_eq τ) * $(periodic τ)))
      (monomial.mdifferentiable.mul hf) bounded
  exact ⟨_, by simpa [g, Pi.mul_def, zpow_ne_zero, qParam_ne_zero] using
    (hasQExpansion_single (-A) 1).mul series,
    ((startsWith_single (-A) 1).mul (startsWith_ofPowerSeries _)).le_orderTop⟩

/-! ### Derivatives and quotients in the ring -/

namespace QSeriesFunction

variable {F G : QSeriesFunction N}

@[ext] theorem ext (eq : ∀ τ, F τ = G τ) : F = G :=
  series_injective (F.hasQExpansion.unique (funext eq ▸ G.hasQExpansion :))

theorem mdifferentiable (F : QSeriesFunction N) : MDiff F :=
  F.hasQExpansion.mdifferentiable

/-- The order of vanishing of a product is the sum of the orders. -/
theorem orderAt_prod {ι : Type*} (s : Finset ι) (F : ι → QSeriesFunction N) (τ : ℍ) :
    orderAt (∏ i ∈ s, F i :) τ = ∑ i ∈ s, orderAt (F i) τ := by
  induction s using Finset.cons_induction with
  | empty => exact orderAt_of_ne_zero one_ne_zero
  | cons i s hi ih => simp [orderAt_mul, mdifferentiable, ih, -map_prod]

/-- The derivative `(2 π i)⁻¹ d/dτ`, as a linear map on the functions with a `q`-expansion. -/
noncomputable def deriv : QSeriesFunction N →ₗ[ℂ] QSeriesFunction N where
  toFun F := F.hasQExpansion.normalizedDeriv.toQSeriesFunction
  map_add' _ _ := series_injective (by simp [mul_add])
  map_smul' _ _ := series_injective (by ext; simp [HahnSeries.coeff_single_mul, mul_left_comm])

@[simp] theorem coe_deriv (F : QSeriesFunction N) : F.deriv = normalizedDerivOfComplex F := (rfl)

/-- The derivative multiplies the coefficient of `qⁿ = exp (2 π i n τ / N)` by `n / N`. -/
@[simp] theorem coeff_series_deriv (F : QSeriesFunction N) (n : ℤ) :
    F.deriv.series.coeff n = n / N * F.series.coeff n := by
  simp [deriv, HahnSeries.coeff_single_mul, field]

/-- **Division.** If `F = h G` with `h` holomorphic and `G ≠ 0`, then `h` has a `q`-expansion, so
`G` divides `F` in `QSeriesFunction N`. -/
theorem dvd_of_coe_eq_mul {h : ℍ → ℂ} (hh : MDiff h) (ne : G.series ≠ 0) (eq : F = h * G) :
    G ∣ F := by
  -- Like `F` and `G`, the function `h` has period `N`.
  have periodic : (fun τ : ℍ => h ((N : ℝ) +ᵥ τ)) = h := by
    have cancel := G.hasQExpansion.mul_right_cancel ne (hh.comp_smul (ModularGroup.T ^ (N : ℤ))) hh
    simp only [modular_T_zpow_smul, Int.cast_natCast] at cancel
    exact cancel (funext fun τ => by
      simpa [eq, G.hasQExpansion.vadd_eq] using F.hasQExpansion.vadd_eq τ)
  -- For `A = order G - order F` the function `q ^ A h` tends to the quotient of the leading
  -- coefficients, since its product with `q ^ (-order G) G` is `q ^ (-order F) F`.
  have leading : G.series.coeff G.series.order ≠ 0 := by simpa using ne
  have limit : Tendsto (fun τ : ℍ => qParam N τ ^ (G.series.order - F.series.order) * h τ)
      atImInfty (𝓝 (F.series.coeff F.series.order / G.series.coeff G.series.order)) := by
    rw [← tendsto_mul_iff_of_ne_zero (G.hasQExpansion.tendsto_zpow_mul (startsWith_order _))
      leading]
    convert F.hasQExpansion.tendsto_zpow_mul (startsWith_order _) using 2 <;>
      simp [eq, zpow_sub₀, qParam_ne_zero, leading, field]
  obtain ⟨χ, hχ, -⟩ := exists_hasQExpansion hh (congrFun periodic) (limit.isBigO_one ℝ)
  exact Dvd.intro_left hχ.toQSeriesFunction (ext (congrFun eq.symm))

/-- In `QSeriesFunction N`, a nonzero `G` divides every `F` that vanishes at each point of `ℍ` to at
least the order of `G`. -/
theorem dvd_of_orderAt_le (ne : G.series ≠ 0) (le_order : ∀ τ, orderAt G τ ≤ orderAt F τ) :
    G ∣ F := by
  obtain ⟨K, hK, eq⟩ := exists_eq_mul_of_orderAt_le F.mdifferentiable G.mdifferentiable le_order
  exact dvd_of_coe_eq_mul hK ne (eq.trans (mul_comm ..))

/-- A function without zeros on `ℍ` is a unit of `QSeriesFunction N`. -/
theorem isUnit_of_ne_zero (ne_zero : ∀ τ, F τ ≠ 0) : IsUnit F := by
  have ne : F.series ≠ 0 := fun zero => ne_zero I (by simp [series_eq_zero.1 zero])
  exact isUnit_of_dvd_one (dvd_of_orderAt_le ne fun τ => by simp [orderAt_of_ne_zero (ne_zero τ)])

end QSeriesFunction

/-- If `f` has no zero on `ℍ`, each integer power of `f` has that power of the expansion. -/
theorem HasQExpansion.zpow (hf : HasQExpansion N f φ) (ne_zero : ∀ τ, f τ ≠ 0) (n : ℤ) :
    HasQExpansion N (f ^ n) (φ ^ n) := by
  let u := (hf.toQSeriesFunction.isUnit_of_ne_zero ne_zero).unit
  have values : ⇑(u ^ n).val = f ^ n := funext fun τ => map_units_zpow (QSeriesFunction.value τ) u n
  simpa [values, map_units_zpow, u] using (u ^ n).val.hasQExpansion

end Modular
