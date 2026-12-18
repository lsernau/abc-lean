import Lib.Analysis.Calculus.Matrix
import Lib.Complex.Holomorphic.Osgood
import Lib.Polynomial.Homogeneous.Direction

/-!
# Zero sets of analytic functions

This file shows that the zero set of an analytic function `g` on a real or complex normed space is
small, unless `g` vanishes identically.

A nonzero germ vanishes on no open set close to its centre
(`AnalyticAt.eventuallyEq_of_frequently_eventuallyEq`), and by Taylor's theorem its value or some
iterated partial derivative is not zero at the centre (`eventuallyEq_zero_of_stable_fderiv`).
In `ℝ^n` the zero set has measure zero (`ae_eq_zero_of_apply_eq_zero`), since by Sard's lemma the
derivatives of all orders vanish at almost every zero. The complement of the zeros of a nonzero
complex polynomial is dense and connected (`MvPolynomial.isPreconnected_eval_ne_zero`). These facts
are used for Riemann's extension theorem, for finite covers and for generic points.

Reference: Demailly, Complex analytic and differential geometry, 2012, I 3.10, II §2.A.
-/

open Filter MeasureTheory Metric Set Topology

/-- **The identity theorem for germs.** Two real or complex analytic germs at `c` are equal if they
agree near points arbitrarily close to `c`. -/
theorem AnalyticAt.eventuallyEq_of_frequently_eventuallyEq {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [CompleteSpace F] {f g : E → F} {c : E} (hf : AnalyticAt 𝕜 f c)
    (hg : AnalyticAt 𝕜 g c) (eq : ∃ᶠ x in 𝓝 c, f =ᶠ[𝓝 x] g) : f =ᶠ[𝓝 c] g := by
  obtain ⟨r, pos, analytic⟩ := (hf.sub hg).exists_ball_analyticOnNhd
  obtain ⟨x, eq, mem⟩ := (eq.and_eventually (ball_mem_nhds c pos)).exists
  exact eventuallyEq_iff_sub.2 <| (analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_ball mem eq.sub_eq).eventuallyEq_of_mem (ball_mem_nhds c pos)

namespace SeveralVariables

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {U : Set E}

/-- **Taylor's theorem**: an analytic germ that vanishes with all its partial derivatives is zero.
Let the functions `g a` be analytic at `c` and vanish there. If the family is stable near `c` under
the derivatives along a basis `b`, then each member is zero near `c`. -/
theorem eventuallyEq_zero_of_stable_fderiv {α ι : Type*} (b : Module.Basis ι 𝕜 E) {g : α → E → ℂ}
    {c : E} (analytic : ∀ a, AnalyticAt 𝕜 (g a) c) (zero : ∀ a, g a c = 0)
    (stable : ∀ a i, ∃ a', (fderiv 𝕜 (g a) · (b i)) =ᶠ[𝓝 c] g a') (a : α) : g a =ᶠ[𝓝 c] 0 := by
  -- By induction on the order, all terms of the Taylor series are zero.
  have terms (n) : iteratedFDeriv 𝕜 n (g a) c = 0 := by
    induction n generalizing a with
    | zero => ext; simp [zero]
    | succ n ih =>
      have partials (v i) : iteratedFDeriv 𝕜 n (fderiv 𝕜 (g a)) c v (b i) = 0 := by
        obtain ⟨a', eq⟩ := stable a i
        calc _ = iteratedFDeriv 𝕜 n (fderiv 𝕜 (g a) · (b i)) c v :=
              congr($((ContinuousLinearMap.apply 𝕜 ℂ (b i)).iteratedFDeriv_comp_left
                (analytic a).fderiv.contDiffAt le_top) v).symm
          _ = 0 := by simp [(eq.iteratedFDeriv 𝕜 n).eq_of_nhds, ih a']
      ext v
      rw [iteratedFDeriv_succ_apply_right]
      exact congr($(b.ext (f₂ := 0) (partials (Fin.init v))) _)
  obtain ⟨_, r, series⟩ := analytic a
  filter_upwards [eball_mem_nhds c series.r_pos] with z hz
  have taylor := series.hasSum_iteratedFDeriv (y := z - c) (by simpa [eDist_eq_eNorm_sub] using hz)
  simpa [terms] using taylor.tsum_eq.symm

/-- Let `l` be a filter on a finite-dimensional space, closed under countable intersections, such as
that of the sets of full measure. If almost all zeros of each analytic function are critical points,
then each is identically zero near almost all of its zeros. Here "almost all" refers to `l`. -/
theorem eventually_eventuallyEq_zero [FiniteDimensional 𝕜 E] {l : Filter E} [CountableInterFilter l]
    (flat : ∀ g : E → ℂ, ∀ᶠ z in l, AnalyticAt 𝕜 g z → g z = 0 → fderiv 𝕜 g z = 0) (g : E → ℂ) :
    ∀ᶠ z in l, AnalyticAt 𝕜 g z → g z = 0 → g =ᶠ[𝓝 z] 0 := by
  -- Apply the hypothesis to the countably many iterated partial derivatives `D w` of `g`. They all
  -- vanish at such a zero.
  let b := Module.finBasis 𝕜 E
  let D (w : List _) := w.foldr (fun i f ↦ (fderiv 𝕜 f · (b i))) g
  filter_upwards [eventually_countable_forall.2 fun w ↦ flat (D w)] with z flat hg zero
  have all (w) : AnalyticAt 𝕜 (D w) z ∧ D w z = 0 := by
    induction w with
    | nil => exact ⟨hg, zero⟩
    | cons i w ih => exact ⟨ih.1.fderiv_apply (b i), congr($(flat w ih.1 ih.2) (b i))⟩
  choose analytic zeros using all
  exact eventuallyEq_zero_of_stable_fderiv b analytic zeros (fun w i ↦ ⟨i :: w, .rfl⟩) []

/-- If the product of two analytic functions vanishes identically on a connected open set, then so
does one of the factors. -/
theorem eqOn_zero_or_eqOn_zero_of_mul_eqOn_zero {f g : E → ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U)
    (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U) (zero : EqOn (f * g) 0 U) :
    EqOn f 0 U ∨ EqOn g 0 U := by
  refine or_iff_not_imp_left.2 fun nonzero ↦ ?_
  obtain ⟨c, hc, ne⟩ : ∃ c ∈ U, f c ≠ 0 := by simpa [EqOn] using nonzero
  refine hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU' hc ?_
  filter_upwards [hU.mem_nhds hc, (hf c hc).continuousAt.eventually_ne ne] with z hz hfz
  exact (mul_eq_zero.1 (zero hz)).resolve_left hfz

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- For a function `g` on a real vector space of finite dimension and almost every `z`: if `g` is
real analytic at `z` and `g z = 0`, then the derivative of `g` at `z` is zero. -/
theorem ae_fderiv_eq_zero_of_eq_zero (g : E → ℂ) :
    ∀ᵐ z, AnalyticAt ℝ g z → g z = 0 → fderiv ℝ g z = 0 := by
  -- At each point `z` of the set `Z` of exceptions the identity of `Z` has a singular derivative.
  let Z := {z | AnalyticAt ℝ g z ∧ g z = 0 ∧ fderiv ℝ g z ≠ 0}
  have critical : ∀ z ∈ Z, ∃ A : E →L[ℝ] E, HasFDerivWithinAt id A Z z ∧ A.det = 0 := by
    -- Let `ℓ ∘ g` have the derivative one along `w`, for a real linear form `ℓ`. On `Z` the
    -- identity is `y ↦ y - ℓ (g y) • w`, and the derivative `A` of this map kills `w`.
    intro z hz
    obtain ⟨w, ℓ, hw⟩ : ∃ w, ∃ ℓ : StrongDual ℝ ℂ, ℓ (fderiv ℝ g z w) = 1 :=
      (DFunLike.ne_iff.1 hz.2.2).imp fun _ ↦ SeparatingDual.exists_eq_one
    let A := 1 - (ℓ ∘L fderiv ℝ g z).smulRight w
    have moved : HasFDerivAt (fun y ↦ y - ℓ (g y) • w) A z := (hasFDerivAt_id z).sub
      ((ℓ.hasFDerivAt.comp z hz.1.differentiableAt.hasFDerivAt).smul_const _)
    have singular : A.det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.2 <|
      (Submodule.ne_bot_iff _).2 ⟨w, by simp [A, hw], fun zero ↦ by simp [zero] at hw⟩
    exact ⟨A, moved.hasFDerivWithinAt.congr' (fun y ⟨_, zero, _⟩ ↦ by simp [zero]) hz, singular⟩
  choose! A derivative singular using critical
  -- So `Z` is a null set, by Sard's lemma for the identity.
  have null : volume (id '' Z) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume derivative singular
  simpa [ae_iff, Z] using null

/-- The zeros of a nonzero real analytic function on a real vector space of finite dimension form a
null set: for almost every `z`, if `g z = 0` then `g = 0`. -/
theorem ae_eq_zero_of_apply_eq_zero {g : E → ℂ} (analytic : ∀ z, AnalyticAt ℝ g z) :
    ∀ᵐ z, g z = 0 → g = 0 := by
  -- Almost all zeros of analytic functions are critical points, so they have infinite order.
  have germ : ∀ᵐ z, AnalyticAt ℝ g z → g z = 0 → g =ᶠ[𝓝 z] 0 :=
    eventually_eventuallyEq_zero ae_fderiv_eq_zero_of_eq_zero g
  filter_upwards [germ] with z near zero
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ analytic z) analyticOnNhd_const
    (near (analytic z) zero)

end SeveralVariables

namespace MvPolynomial

variable {σ : Type*}

/-- The points at which a nonzero real or complex polynomial does not vanish are dense. -/
theorem dense_eval_ne_zero [Fintype σ] {𝕜 : Type*} [RCLike 𝕜] {P : MvPolynomial σ 𝕜}
    (hP : P ≠ 0) : Dense {z | eval z P ≠ 0} := by
  -- By the identity theorem, a polynomial that vanishes near a point is zero.
  refine fun c ↦ mem_closure_iff_frequently.2 (not_eventually.1 fun near ↦ hP ?_)
  exact MvPolynomial.funext <| congrFun <|
    (AnalyticOnNhd.eval_mvPolynomial P).eq_of_eventuallyEq analyticOnNhd_const near

/-- The complement of a complex hypersurface is connected or empty: the line through two of its
points meets the hypersurface in a finite set. -/
theorem isPreconnected_eval_ne_zero (Δ : MvPolynomial σ ℂ) :
    IsPreconnected {ξ | eval ξ Δ ≠ 0} := by
  refine isPreconnected_of_forall_pair fun a ha b hb ↦ ?_
  let line (t : ℂ) := a + t • (b - a)
  let Z := {t | eval (line t) Δ = 0}
  have ne : onLine a (b - a) Δ ≠ 0 := fun zero ↦
    ha (by simpa [zero] using (eval_onLine a (b - a) Δ 0).symm)
  have finite : Z.Finite := by
    simpa [Z, line, eval_onLine] using Polynomial.finite_setOfPred_isRoot ne
  have connected : IsConnected Zᶜ := finite.countable.isConnected_compl_of_one_lt_rank (by simp)
  exact ⟨line '' Zᶜ, image_subset_iff.2 subset_rfl, ⟨0, by simpa [Z, line], by simp [line]⟩,
    ⟨1, by simpa [Z, line], by simp [line]⟩, connected.isPreconnected.image _ (by fun_prop)⟩

end MvPolynomial
