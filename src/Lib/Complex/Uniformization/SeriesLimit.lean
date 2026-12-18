import Lib.Analysis.Integral.Semicontinuous
import Lib.Complex.Germ.Basic
import Lib.Complex.Uniformization.HalfPlane

/-!
# Limits of convergent Laurent series

This file proves the theorems of Weierstrass and Montel for Laurent series with poles of bounded
order. Let `φ i` be complex Laurent series that converge on the punctured unit disc `𝔻*`, with `i`
running along a filter. If their sums converge locally uniformly near zero to the sum of a series,
then each coefficient converges, by Cauchy's inequality (`HasSumNearZero.tendsto_coeff`). If the
sums times a fixed power of `s` are uniformly bounded on each smaller disc, then a limit series
exists along each ultrafilter, by Montel's theorem (`exists_tendstoOnDisc`).

Points of `𝔻*` are written as `z.nome = exp (2 π i z)` with `z ∈ ℍ`. `Uniformization.Kernel` and
`Uniformization.Radius` apply the results to the expansions of functions on a family of curves.
-/

open Filter Function.Periodic Metric Modular Set Topology
open UpperHalfPlane hiding I
open scoped ContDiff LaurentSeries Manifold Real

namespace LaurentSeries

variable {ι : Type} {l : Filter ι} {φ : ι → ℂ⸨X⸩} {φ₀ : ℂ⸨X⸩}

/-- A property of all small `w ≠ 0` holds on some circle about zero. -/
theorem _root_.Complex.exists_forall_mem_sphere {p : ℂ → Prop} (h : ∀ᶠ w in 𝓝[≠] 0, p w) :
    ∃ s ≠ (0 : ℂ), ∀ w ∈ sphere 0 ‖s‖, p w := by
  obtain ⟨r, pos, small : ball 0 r ∩ {0}ᶜ ⊆ {w | p w}⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨(r / 2 : ℝ), by simp [pos.ne'], fun w hw ↦ small ?_⟩
  have norm : ‖w‖ = r / 2 := by simpa [abs_of_pos pos] using hw
  simpa [← norm_pos_iff, norm] using pos

/-- Let the series `φ i` converge on the punctured unit disc. Let `f` be the sum of `φ₀` near zero.
For all small `s ≠ 0` let the sum of `φ i` at `w` tend to `f s` as `i` runs along `l` and `w → s`.
Then the coefficients of the `φ i` tend to those of `φ₀`. -/
theorem HasSumNearZero.tendsto_coeff {f} (h : HasSumNearZero φ₀ f) (mem : ∀ i, φ i ∈ convergent 1)
    (lim : ∀ᶠ s in 𝓝[≠] 0, Tendsto ↿(fun i ↦ (φ i).eval) (l ×ˢ 𝓝 s) (𝓝 (f s))) (n : ℤ) :
    Tendsto (fun i ↦ (φ i).coeff n) l (𝓝 (φ₀.coeff n)) := by
  -- On a small circle through `s` the hypotheses hold, `f` is analytic and the convergence is
  -- uniform. Apply Cauchy's inequality.
  obtain ⟨s, ne, circle⟩ := Complex.exists_forall_mem_sphere <| h.and <| lim.and <|
    h.meromorphicAt.eventually_analyticAt.and Complex.puncturedDisc_mem_nhdsNE
  choose sum lim analytic inside using circle
  suffices Tendsto (fun i ↦ (φ i - φ₀).coeff n * s ^ n) l (𝓝 0) by
    simpa [zpow_ne_zero, ne, tendsto_sub_nhds_zero_iff] using this.div_const (s ^ n)
  refine nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos ↦ ?_
  have locally (v) (hv : v ∈ sphere 0 ‖s‖) :
      Tendsto ↿(fun i w ↦ ‖(φ i).eval w - f w‖) (l ×ˢ 𝓝 v) (𝓝 ‖f v - f v‖) :=
    ((lim v hv).sub ((analytic v hv).continuousAt.tendsto.comp tendsto_snd)).norm
  have close : ∀ᶠ i in l, ∀ w ∈ sphere 0 ‖s‖, ‖(φ i).eval w - f w‖ ≤ ε :=
    (isCompact_sphere ..).eventually_forall_mem fun v hv ↦
      (locally v hv).eventually_le_const (by simpa)
  have difference (i w) (hw : w ∈ sphere 0 ‖s‖) :
      HasSum (fun n : ℤ ↦ (φ i - φ₀).coeff n * w ^ n) ((φ i).eval w - f w) := by
    simpa [sub_mul] using! (hasSum_eval (mem i) (inside w hw)).sub (sum w hw)
  filter_upwards [close] with i le using mem_closedBall_zero_iff.2
    (norm_coeff_mul_le (fun w hw ↦ ⟨_, difference i w hw, le w hw⟩) n)

variable (φ l φ₀) in
/-- The series `φ i` and `φ₀` converge on the punctured unit disc, and there the sums of the `φ i`
converge locally uniformly to that of `φ₀`. -/
structure TendstoOnDisc : Prop where
  /-- Each series of the family converges on the punctured unit disc. -/
  mem (i) : φ i ∈ convergent 1
  /-- The limit series converges on the punctured unit disc. -/
  limit_mem : φ₀ ∈ convergent 1
  /-- The sums converge locally uniformly to the sum of the limit series. -/
  tendsto_eval : TendstoLocallyUniformlyOn (fun i ↦ (φ i).eval) φ₀.eval l 𝔻*

/-- If series converge to `φ₀` on the punctured unit disc, then the sum of `φ i` at `w` tends to
that of `φ₀` at `s` as `i` runs along the filter and `w → s`. -/
theorem TendstoOnDisc.tendsto_prod (h : TendstoOnDisc l φ φ₀) :
    ∀ s ∈ 𝔻*, Tendsto ↿(fun i ↦ (φ i).eval) (l ×ˢ 𝓝 s) (𝓝 (φ₀.eval s)) := fun s hs ↦
  -- The sum of `φ i` at `w` is close to that of `φ₀` at `w`, which tends to that at `s`.
  have close := Complex.isOpen_puncturedDisc.tendstoLocallyUniformlyOn_iff_forall_tendsto.1
    h.tendsto_eval s hs
  ((analyticOnNhd_eval h.limit_mem s hs).continuousAt.tendsto.comp tendsto_snd).congr_uniformity
    close

/-- If series converge to `φ₀` on the punctured unit disc, then each coefficient tends to that of
`φ₀`. -/
theorem TendstoOnDisc.tendsto_coeff (h : TendstoOnDisc l φ φ₀) (n : ℤ) :
    Tendsto (fun i ↦ (φ i).coeff n) l (𝓝 (φ₀.coeff n)) :=
  (hasSumNearZero_eval h.limit_mem).tendsto_coeff h.mem
    (eventually_of_mem Complex.puncturedDisc_mem_nhdsNE h.tendsto_prod) n

/-- A limit of series without terms of degree below `n` has no such terms. -/
theorem TendstoOnDisc.le_orderTop [l.NeBot] (h : TendstoOnDisc l φ φ₀) {n : ℤ}
    (le : ∀ i, n ≤ (φ i).orderTop) : n ≤ φ₀.orderTop :=
  le_orderTop_iff.2 fun m hm ↦ by
    simpa [le_orderTop_iff.1 (le _) m hm, eq_comm] using h.tendsto_coeff m

/-- A limit of series `c i X ^ n + ⋯` is `c₀ X ^ n + ⋯`, where `c₀` is the limit of the `c i`. -/
theorem TendstoOnDisc.startsWith [l.NeBot] (h : TendstoOnDisc l φ φ₀) {n : ℤ} {c : ι → ℂ} {c₀ : ℂ}
    (start : ∀ i, (φ i).StartsWith n (c i)) (lim : Tendsto c l (𝓝 c₀)) : φ₀.StartsWith n c₀ where
  le := h.le_orderTop (start · |>.le)
  coeff_eq := tendsto_nhds_unique (by simpa only [(start _).coeff_eq] using h.tendsto_coeff n) lim

/-- If series converge to `φ₀` on the punctured unit disc, then their derivatives converge there to
the derivative of `φ₀`. -/
theorem TendstoOnDisc.derivative (h : TendstoOnDisc l φ φ₀) :
    TendstoOnDisc l (derivative ℂ <| φ ·) (derivative ℂ φ₀) := by
  have lim : TendstoLocallyUniformlyOn (deriv ∘ fun i ↦ (φ i).eval) (deriv φ₀.eval) l 𝔻* :=
    h.tendsto_eval.deriv (.of_forall fun i ↦ (analyticOnNhd_eval (h.mem i)).differentiableOn)
      Complex.isOpen_puncturedDisc
  exact ⟨(derivative_mem_convergent <| h.mem ·), derivative_mem_convergent h.limit_mem,
    (lim.congr fun i _ hs ↦ (hasDerivAt_eval (h.mem i) hs).deriv).congr_right
      fun _ hs ↦ (hasDerivAt_eval h.limit_mem hs).deriv⟩

/-- **Montel's theorem for Laurent series.** Let the `φ i` converge on the punctured unit disc. On
each smaller disc of points `s = exp (2 π i z)`, `im z ≥ η`, let their sums times `s ^ d` have a
common bound for almost all `i` along the ultrafilter `𝒰`. Then along `𝒰` they converge on the
punctured unit disc to some series. -/
theorem exists_tendstoOnDisc {𝒰 : Ultrafilter ι} {d : ℕ} (mem : ∀ i, φ i ∈ convergent 1)
    (bounded : ∀ η > 0, ∃ M, ∀ᶠ i in 𝒰,
      ∀ z : ℍ, η ≤ z.im → ‖(φ i).eval z.nome‖ ≤ M / ‖z.nome‖ ^ d) : ∃ φ₀, TendstoOnDisc 𝒰 φ φ₀ := by
  -- The sums are bounded near each point, so they have a holomorphic limit `g`.
  have family : ∀ s ∈ 𝔻*, SeveralVariables.IsLocallyBoundedFamily (fun i ↦ (φ i).eval) 𝒰 s := by
    refine range_nome ▸ forall_mem_range.2 fun w ↦ ?_
    obtain ⟨M, le⟩ := bounded _ (half_pos w.im_pos)
    have near : nome '' {z | w.im / 2 ≤ z.im} ∈ 𝓝 w.nome := isOpenMap_nome.image_mem_nhds
      (continuous_im.continuousAt.eventually_const_le (half_lt_self w.im_pos))
    have continuous : ContinuousAt (M / ‖·‖ ^ d) w.nome := by fun_prop (disch := simp)
    refine .of_norm_le near continuous.isBoundedUnder_le
      (le.mono fun i le ↦ ⟨?_, forall_mem_image.2 le⟩)
    exact (analyticOnNhd_eval (mem i)).differentiableOn.mono
      (image_subset_iff.2 fun z _ ↦ z.nome_mem_puncturedDisc)
  obtain ⟨g, hg, lim⟩ := SeveralVariables.exists_analyticOnNhd_tendstoLocallyUniformlyOn family
  -- As `s ^ d g s` is bounded near zero, `g` is the sum of a series `φ₀`.
  obtain ⟨M, le⟩ := bounded 1 one_pos
  have growth (z : ℍ) (high : 1 ≤ z.im) : ‖z.nome ^ (d : ℤ) * g z.nome‖ ≤ M := by
    simpa [le_div_iff₀'] using
      le_of_tendsto (lim.tendsto_at z.nome_mem_puncturedDisc).norm (le.mono fun i le ↦ le z high)
  have holomorphic : CMDiff ω (g ∘ nome) := fun z ↦
    (hg _ z.nome_mem_puncturedDisc).contDiffAt.comp_contMDiffAt (contMDiff_nome z)
  obtain ⟨φ₀, hφ₀, -⟩ := exists_hasQExpansion (N := 1) (holomorphic.mdifferentiable (by simp))
    (by simp) (isBoundedAtImInfty_iff.2 ⟨M, 1, growth⟩)
  have eq : EqOn φ₀.eval g 𝔻* := range_nome ▸ forall_mem_range.2 hφ₀.eval_qParam
  exact ⟨φ₀, mem, hφ₀.mem_convergent, lim.congr_right eq.symm⟩

end LaurentSeries
