import Lib.Khovanskii.Curve
import Lib.Khovanskii.FewZeros

/-!
# Khovanskii's Rolle argument

This file replaces an equation `f = t` of a real system by polynomial ones, without losing regular
solutions on average and in the limit; a solution is regular if the derivative there is invertible.
Polynomials are taken in a Noetherian chain `𝒢` on a real vector space `E`, a family of functions
whose derivatives are polynomials in the family and the coordinates. Only the derivative of `f` need
be polynomial, as for a logarithm. The other equations `Φ = y` are one fewer than the unknowns; `Φ`
is `C¹`, and the kernel of `dΦ` is that of a linear map whose entries are polynomials
(`HasPolyFibers`).

The idea is to follow each solution of `Φ = y`, `f = t` along its curve `Φ = y`, until the
derivative of `f` along the curve is small or the point is far away.
Distinct solutions end at distinct points, and these solve `Φ = y` and a polynomial equation
`h k = η`. So the count for `f = t` is at most the lower limit in `k` of the mean over `0 < η < 1`
of the counts for `h k = η` (`HasPolyFibers.exists_encard_regularFiber_le_liminf`). The results are
used for the point counting in `New.Shimura.ZilberPink.Counting`.

Reference: Khovanskii 1980, Thms 1, 2; Lotz, Natarajan, arXiv 2607.29267, §§3-4; Sottile,
math/0609829, Thm 4.2.
-/

open Set Function Module Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff ENNReal

namespace Khovanskii

/-! ### Rolle's argument along curves -/

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {Φ : E → W}

/-- **Rolle's argument.** Let `v` be a `C¹` vector field that spans, where it is not zero, the
tangent line of the regular curve `Φ = const`, for a differentiable `Φ`. Let `f` and `h` be `C¹`,
let the region `h > 0` be bounded, and let `f` have a
positive derivative along `v` there. If `P` is a finite set of solutions of `Φ = y`, `f = t` at
which `h > 1`, then for almost every `η` in `(0, 1)` the system `Φ = y`, `h = η` has at least `#P`
regular solutions. -/
theorem IsTangentField.rolle_ae_le_encard_regularFiber {v : E → E} {f h : E → ℝ} {y : W} {t : ℝ}
    {P : Set E} (hv : IsTangentField Φ v) (smooth : ContDiff ℝ 1 v) (hΦ : Differentiable ℝ Φ)
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) (bounded : IsBounded {x | 0 < h x})
    (pos : ∀ x, 0 < h x → 0 < fderiv ℝ f x (v x))
    (finite : P.Finite) (solves : ∀ p ∈ P, Φ p = y ∧ f p = t) (large : ∀ p ∈ P, 1 < h p) :
    ∀ᵐ η, η ∈ Ioo 0 1 → P.encard ≤ (regularFiber (fun x => (Φ x, h x)) (y, η)).encard := by
  -- Slow the field down to a bounded field `w` that vanishes off the region.
  let w (x) := expNegInvGlue (h x) • v x
  have hw : ContDiff ℝ 1 w := ((expNegInvGlue.contDiff (n := 1)).comp hh).smul smooth
  have rests (x) (hx : ¬0 < h x) : w x = 0 := by simp [w, not_lt.1 hx]
  have moves (x) (hx : 0 < h x) : 0 < fderiv ℝ f x (w x) := by
    simp [w, expNegInvGlue.pos_of_pos hx, pos x hx]
  obtain ⟨M, bound⟩ := hw.continuous.bounded_above_of_compact_support
    (.intro bounded.isCompact_closure fun x hx => rests x (hx <| subset_closure ·))
  choose γ start curve using hw.exists_isIntegralCurve bound
  -- A curve that meets a zero of `w` is constant, so the curves stay in the region.
  have stays (p) (hp : p ∈ P) (s) : 0 < h (γ p s) := by_contra fun outside => by
    have fixed : p = γ p s := by
      simpa [start] using (curve p).add_eq_add (isIntegralCurve_const fun _ => rests _ outside) hw
        (b := 0) rfl (-s)
    exact outside (by linarith [large p hp, congrArg h fixed])
  -- Follow each solution `p` to a time `b p` at which its curve crosses `h = η`. For almost every
  -- `η` it ends at a regular solution.
  filter_upwards [finite.eventually_all.2 fun p _ =>
    (hv.smul _).ae_forall_mem_regularFiber (curve p) hΦ hh.differentiable_one] with η regular hη
  have reaches (p) (hp : p ∈ P) : ∃ b, h (γ p b) = η := by
    have inside : {x | η ≤ h x} ⊆ {x | 0 < h x} := fun x hx => hη.1.trans_le hx
    have compact : IsCompact {x | η ≤ h x} := Metric.isCompact_of_isClosed_isBounded
      (isClosed_le continuous_const hh.continuous) (bounded.subset inside)
    obtain ⟨b, below⟩ :=
      (curve p).exists_notMem_of_isCompact hw.continuous hf compact fun x hx => moves x (inside hx)
    exact mem_range_of_exists_le_of_exists_ge (hh.continuous.comp (curve p).continuous)
      ⟨b, le_of_not_ge below⟩ ⟨0, by simpa [start] using (hη.2.trans (large p hp)).le⟩
  choose! b level using reaches
  -- Two solutions with the same end point lie on one curve, along which `f` increases.
  have injective : InjOn (fun p => γ p (b p)) P := by
    intro p hp p' hp' eq
    have on_curve : γ p (-b p' + b p) = p' := by
      simpa [start] using (curve p).add_eq_add (curve p') hw eq (-b p')
    have increasing : StrictMono fun s => f (γ p s) := strictMono_of_hasDerivAt_pos
      ((curve p).hasDerivAt_comp hf.differentiable_one) fun s => moves _ (stays p hp s)
    have same_time : -b p' + b p = 0 :=
      increasing.injective (by simp only [on_curve, start, solves p hp, solves p' hp'])
    rw [← on_curve, same_time, start]
  refine encard_le_encard_of_injOn (fun p hp => ?_) injective
  simpa only [start, solves p hp] using regular p hp _ (level p hp)

/-! ### Replacing an equation by a polynomial one -/

variable [FiniteDimensional ℝ W] {𝒢 : FunctionFamily E} {d : ℕ}

/-- **Replacing an equation by a polynomial one, on average.** Let `𝒢` be a Noetherian chain of
degree `d` in dimension `n`, and let `Φ` be `C¹` with `n - 1` components. Let the kernel of `dΦ` be
that of a polynomial of degree at most `d` in `𝒢` (`HasPolyFibers`), and let `df` be such a
polynomial.
Then there are polynomials `h k` of degree at most `2 (d + n d) + 2` such that the number of regular
solutions of `Φ = y`, `f = t` is at most the lower limit, as `k → ∞`, of the mean over `0 < η < 1`
of that number for `Φ = y`, `h k = η`. -/
theorem HasPolyFibers.exists_encard_regularFiber_le_liminf {f : E → ℝ} (hΦ : HasPolyFibers 𝒢 d Φ)
    (h𝒢 : IsNoetherianChain 𝒢 d) (dim : finrank ℝ E = finrank ℝ W + 1) (hf : HasPolyDeriv 𝒢 d f) :
    ∃ h : ℕ → E → ℝ, (∀ k, IsPoly 𝒢 (2 * (d + finrank ℝ E * d) + 2) (h k)) ∧
      ∀ y t, (regularFiber (fun x => (Φ x, f x)) (y, t)).encard ≤ liminf (fun k =>
        ∫⁻ η in Ioo 0 1, (regularFiber (fun x => (Φ x, h k x)) (y, η)).encard) atTop := by
  -- Take a polynomial field `v` tangent to the curves, and a proper polynomial `q`. Put
  -- `h k = J ^ 2 (k - q)`, where `J = df v`.
  obtain ⟨v, hv, tangent, regular⟩ := hΦ.exists_isTangentField dim
  obtain ⟨q, hq, -, proper⟩ := exists_isPoly_two_isCompact_sublevel 𝒢
  let J (x : E) : ℝ := fderiv ℝ f x (v x)
  have hJ : IsPoly 𝒢 (d + finrank ℝ E * d) J := hf.2.clm_apply hv
  let h (k : ℕ) (x : E) : ℝ := J x ^ 2 * (k - q x)
  have poly (k) : IsPoly 𝒢 _ (h k) := (hJ.pow 2).mul ((IsPolyIn.const _).sub hq)
  have bounded (k) : IsBounded {x | 0 < h k x} :=
    (proper 0 k).isBounded.subset fun x (hx : 0 < h k x) => by
      simpa using (pos_of_mul_pos_right hx (sq_nonneg _)).le
  -- The regions `h k > 1` exhaust the regular points, where `J ≠ 0`.
  have exhaust (x : E) (hx : Bijective (fderiv ℝ (fun x => (Φ x, f x)) x)) :
      ∀ᶠ k in atTop, 1 < h k x := by
    rw [(hΦ.differentiable x).fderiv_prodMk (hf.1 x)] at hx
    exact ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
      (sq_pos_of_ne_zero (regular x _ hx))).eventually_gt_atTop 1
  -- Apply Rolle's argument to the field `J v`, along which `f` has the derivative `J ^ 2`.
  have pos (k x) (hx : 0 < h k x) : 0 < fderiv ℝ f x (J x • v x) := by
    simpa [J] using left_ne_zero_of_mul hx.ne'
  refine ⟨h, poly, fun y t => le_of_forall_lt fun c lt => ?_⟩
  obtain ⟨Z, subset, finite, lt⟩ := exists_finite_subset_lt_encard lt
  refine lt.trans_le (le_liminf_of_le (h := ?_))
  filter_upwards [finite.eventually_all.2 fun x hx => exhaust x (subset hx).2] with k large
  have traded : ∀ᵐ η, η ∈ Ioo 0 1 →
      (Z.encard : ENNReal) ≤ (regularFiber (fun x => (Φ x, h k x)) (y, η)).encard :=
    mod_cast (tangent.smul _).rolle_ae_le_encard_regularFiber
      (h𝒢.contDiff (hJ.smul hv)) hΦ.differentiable (hf.contDiff h𝒢)
      (h𝒢.contDiff (poly k)) (bounded k) (pos k) finite
      (solves := fun x hx => Prod.mk.inj (subset hx).1) large
  simpa using setLIntegral_mono_ae' measurableSet_Ioo traded

end Khovanskii
