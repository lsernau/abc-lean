import Lib.Complex.Holomorphic.VanishingOrder
import Lib.Complex.Plurisubharmonic.BernsteinWalsh

/-!
# Liouville's theorem for multivalued functions

Let `p : Y → ℂ^σ ∖ {Δ = 0}` be the universal covering, for a polynomial `Δ`, and let `f` be
holomorphic on `Y` with `f = O((1 + ‖p‖) ^ N)`. If `‖f‖ ≤ M` over a polydisc of radius `r`, then
`‖f‖ ≤ M t ^ N` over the polydisc of radius `t r ≥ r` (`bernstein_walsh`; take `log ‖f‖` in
`Lib.Complex.Plurisubharmonic.BernsteinWalsh`). Schwarz's lemma of an order `n > N` gains more than
this loses. So the values on one fibre bound `f`, if `f` is constant to the order `n` at its points
(`exists_norm_le_mul_of_fibre`). In particular `f = 0` if it has the order `N + 1` along one fibre
(`eq_zero_of_vanishesToOrder`). If `f` is invariant under the deck group, subtract a Taylor
polynomial: `f` is a polynomial of degree at most `N` (`exists_eq_eval`). So an invariant function
of *moderate growth*, that is, of polynomial growth in `‖p‖` and `1 / |Δ(p)|`, is a polynomial in
`p` and `1 / Δ` (`exists_mul_pow_eq_eval`), and traces on finite covers are rational
(`Lib.Complex.Multivalued.Galois`).

Reference: Levenberg, Approximation in C^N, 2006, §5, (19) (after Siciak, Zaharjuta).
-/

open Asymptotics Filter Metric MvPolynomial Real Set SeveralVariables Topology

namespace UniversalCover

variable {σ : Type} [Fintype σ] (p : UniversalCover σ)

/-- **Bernstein–Walsh inequality.** Let `f` be a holomorphic map from `Y` to a normed space, with
`f = O((1 + ‖p‖) ^ δ)`. If `‖f‖ ≤ M` over the polydisc of radius `r > 0` about `ξ`, then everywhere
`‖f‖ ≤ M max (1, ‖p - ξ‖ / r) ^ δ`. -/
theorem bernstein_walsh {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : p.Y → F} (hf : p.Holomorphic f) {ξ : σ → ℂ} {M r δ : ℝ}
    (hδ : 0 ≤ δ) (growth : f =O[⊤] fun y ↦ (1 + ‖p y‖) ^ δ)
    (hr : 0 < r) (hM : 0 ≤ M) (near : ∀ y, p y ∈ ball ξ r → ‖f y‖ ≤ M) (y : p.Y) :
    ‖f y‖ ≤ M * max 1 (‖p y - ξ‖ / r) ^ δ := by
  -- Replace `M` by a larger number `exp m`, and take logarithms.
  refine le_mul_of_forall_lt₀ fun M' lt b far ↦ ?_
  obtain ⟨m, rfl : exp m = M'⟩ := range_exp.ge (hM.trans_lt lt)
  let w (x) := ENNReal.log ‖f x‖ₑ
  have hw : p.Plurisubharmonic w := fun x ↦ plurisubharmonicAt_log_enorm (hf x)
  have le_iff {x} {B t : ℝ} (ht : 0 < t) : w x ≤ (B + δ * log t : ℝ) ↔ ‖f x‖ ≤ exp B * t ^ δ := by
    rw [ENNReal.log_enorm_le_coe_iff, exp_add, rpow_def_of_pos ht, mul_comm δ]
  obtain ⟨C, f_le⟩ := isBigO_top.1 growth
  have slow (x) : w x ≤ (log C + δ * log (1 + ‖p x‖) : ℝ) := by
    grw [le_iff (by positivity), f_le, norm_of_nonneg (by positivity), ← le_exp_log]
  have small (x) (hx : p x ∈ ball ξ r) : w x ≤ m :=
    ENNReal.log_enorm_le_coe_iff.2 ((near x hx).trans lt.le)
  grw [← far.le, ← le_iff (by positivity)]
  exact hw.bernstein_walsh hδ slow hr small y

/-- **One fibre bounds a map of polynomial growth.** Let `0 ≤ δ < n` and `o ∈ Y`. There is one
continuous function `h` that serves all holomorphic maps `f` from `Y` to normed spaces with
`f = O((1 + ‖p‖) ^ δ)`: if at each point `γ o` of the fibre the value of `f` has norm at most `M`
and `f - f (γ o)` vanishes to the order `n`, then `‖f‖ ≤ M h`. On `Y = ℂ^σ` this is Liouville's
theorem: `f` is a polynomial of degree below `n`, so a constant. -/
theorem exists_norm_le_mul_of_fibre {δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ) (lt : δ < n) (o : p.Y) :
    ∃ h : C(p.Y, ℝ), ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : p.Y → F} {M : ℝ},
      p.Holomorphic f → (f =O[⊤] fun y ↦ (1 + ‖p y‖) ^ δ) → (∀ γ : deck p, ‖f (γ • o)‖ ≤ M) →
      (∀ γ : deck p, VanishesToOrder (fun η ↦ f (γ • p.sheet o η) - f (γ • o)) (p o) n) →
      ∀ y, ‖f y‖ ≤ M * h y := by
  -- Between two balls with the ratio of radii `t`, the Bernstein–Walsh inequality loses `t ^ δ` and
  -- Schwarz's lemma gains `t ^ n`. Take `t` large, and a section `s` through `o` over the large
  -- ball.
  obtain ⟨t, ht, gain⟩ : ∃ t : ℝ, 1 < t ∧ 4 ≤ t ^ (n - δ) :=
    ((eventually_gt_atTop 1).and ((tendsto_rpow_atTop (sub_pos.2 lt)).eventually_ge_atTop 4)).exists
  let ξ := p o
  let s := p.sheet o
  obtain ⟨R, hR, subset⟩ := Metric.mem_nhds_iff.1 (p.sheet_source_mem_nhds o)
  have hs : p.IsSectionOn s (ball ξ R) := (p.isSectionOn_sheet o).mono subset
  let r := R / t
  have hr : 0 < r := by positivity
  have := p.continuous
  refine ⟨⟨fun y ↦ 2 * max 1 (‖p y - ξ‖ / r) ^ δ, by fun_prop (disch := assumption)⟩,
    fun {F _ _ f M} hf growth centre order y ↦ ?_⟩
  -- It is enough to show `‖f‖ ≤ 2 M` over the small ball, where `f` is bounded. For this, improve
  -- each bound `μ` there to `M + μ / 2`.
  have nonneg : 0 ≤ M * 2 := by positivity [(norm_nonneg _).trans (centre 1)]
  suffices near : ∀ x ∈ p ⁻¹' ball ξ r, ‖f x‖ ≤ M * 2 from
    (p.bernstein_walsh hf hδ growth hr nonneg near y).trans_eq (mul_assoc ..)
  obtain ⟨C, hC, f_le⟩ := growth.exists_nonneg
  have bounded (x) (hx : p x ∈ ball ξ r) : ‖f x‖ ≤ C * (1 + (‖ξ‖ + r)) ^ δ := by
    grw [isBigOWith_top.1 f_le, norm_of_nonneg (by positivity), norm_lt_of_mem_ball hx]
  refine le_of_forall_le_half ⟨_, bounded⟩ fun μ le le_μ x (hx : p x ∈ ball ξ r) ↦ ?_
  replace nonneg : 0 ≤ μ := nonneg.trans le
  -- Over the large ball `‖f‖ ≤ μ t ^ δ`. By Schwarz's lemma `f` changes by at most `μ / 2` along
  -- the translate of `s` through `x`.
  have large (x) (hx : p x ∈ ball ξ R) : ‖f x‖ ≤ μ * t ^ δ := by
    grw [p.bernstein_walsh hf hδ growth hr nonneg le_μ, mem_ball_iff_norm.1 hx,
      div_div_cancel₀ hR.ne', max_eq_right ht.le]
  have mem : p x ∈ ball ξ R := ball_subset_ball (div_lt_self hR ht).le hx
  obtain ⟨γ, through : γ • s (p x) = x⟩ := p.exists_smul_eq (hs.apply_eq _ mem).symm
  have analytic := (p.holomorphic_comp_smul hf γ).analyticOnNhd_comp_section hs isOpen_ball
  have change (η) (hη : η ∈ ball ξ R) : ‖f (γ • s η) - f (γ • o)‖ ≤ μ * t ^ δ + μ * t ^ δ :=
    norm_sub_le_of_le (large _ (by simpa [hs.apply_eq η hη])) (large _ (by simpa [ξ]))
  have schwarz : ‖f (γ • s (p x)) - f (γ • o)‖ ≤ (μ * t ^ δ + μ * t ^ δ) * (‖p x - ξ‖ / R) ^ n :=
    (order γ).norm_le (analytic.differentiableOn.sub_const _) change mem
  calc ‖f x‖ ≤ ‖f (γ • o)‖ + ‖f (γ • s (p x)) - f (γ • o)‖ := through.symm ▸ norm_le_insert' ..
    _ ≤ M + (μ * t ^ δ + μ * t ^ δ) * (r / R) ^ n := by
        grw [centre, schwarz, mem_ball_iff_norm.1 hx]
    _ = M + 2 * μ / t ^ (n - δ) := by
        rw [rpow_sub (by positivity), rpow_natCast, div_div_cancel_left₀ hR.ne', inv_pow]
        field
    _ ≤ (M * 2 + μ) / 2 := by
        grw [← gain]
        linarith

variable {f : p.Y → ℂ} {N : ℕ}

/-- **Schwarz's lemma**, in the form that generalises the fact that a polynomial of degree `N` with
a zero of order `N + 1` is zero. Let `f` be holomorphic and `O((1 + ‖p‖) ^ N)`. If all its
translates have the order `N + 1` at one point `o`, it is zero. -/
theorem eq_zero_of_vanishesToOrder (hf : p.Holomorphic f)
    (growth : f =O[⊤] fun y ↦ (1 + ‖p y‖) ^ N) {o}
    (order : ∀ γ : deck p, VanishesToOrder (f <| γ • p.sheet o ·) (p o) (N + 1)) : f = 0 := by
  -- The function is zero on the fibre. Apply the bound by one fibre with `M = 0`.
  obtain ⟨h, bound⟩ := p.exists_norm_le_mul_of_fibre (n := N + 1) N.cast_nonneg (by simp) o
  have zero (γ : deck p) : f (γ • o) = 0 := by
    simpa using IsBigO.eq_zero_of_norm_pow (order γ) N.succ_ne_zero
  have le : ∀ y, ‖f y‖ ≤ 0 * h y :=
    bound hf (mod_cast growth) (by simp [zero]) (by simpa only [zero, sub_zero])
  exact funext (by simpa using le)

/-- **Liouville's theorem.** A single valued holomorphic function that is `O((1 + ‖p‖) ^ N)` is a
polynomial of total degree at most `N`. -/
theorem exists_eq_eval (hf : p.Holomorphic f) (growth : f =O[⊤] fun y ↦ (1 + ‖p y‖) ^ N)
    (invariant : ∀ (γ : deck p) y, f (γ • y) = f y) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ N ∧ ∀ y, f y = eval (p y) P := by
  -- The difference `r` of `f` and its Taylor polynomial at a point `o` has order `N + 1` and growth
  -- `N`.
  obtain ⟨o⟩ : Nonempty p.Y := inferInstance
  obtain ⟨P, degree, taylor⟩ := (hf o).exists_vanishesToOrder_sub_eval N
  let r (y) := f y - eval (p y) P
  have order (γ : deck p) : VanishesToOrder (r <| γ • p.sheet o ·) (p o) (N + 1) :=
    taylor.congr' ((p.eventually_apply_sheet o).mono (by simp +contextual [r, invariant])) .rfl
  have zero : r = 0 := p.eq_zero_of_vanishesToOrder (hf.sub (p.holomorphic_aeval P))
    (growth.sub (isBigO_eval degree p)) order
  exact ⟨P, degree, fun y ↦ sub_eq_zero.1 (congrFun zero y)⟩

/-- A function of moderate growth that is invariant under the monodromy group is a polynomial in
`ξ = p y` divided by a power of `Δ(ξ)`. -/
theorem exists_mul_pow_eq_eval (hf : f ∈ p.moderateGrowth)
    (invariant : ∀ (γ : deck p) y, f (γ • y) = f y) :
    ∃ (N : ℕ) (P : MvPolynomial σ ℂ), ∀ y, f y * eval (p y) p.discr ^ N = eval (p y) P := by
  -- A power of `Δ` clears the poles of `f`. Apply Liouville's theorem to the product.
  obtain ⟨N, m, growth⟩ := p.discr.exists_isPolyBounded_mul_pow hf.2
  obtain ⟨P, -, eq⟩ := p.exists_eq_eval (f := fun y ↦ f y * eval (p y) p.discr ^ N)
    (mul_mem hf (pow_mem (p.eval_mem_moderateGrowth _) N)).1 (.of_norm_left (by simpa using growth))
    (by simp [invariant])
  exact ⟨N, P, eq⟩

end UniversalCover
