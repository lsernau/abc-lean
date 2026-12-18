import Lib.Analysis.Fourier.Smooth
import Lib.Complex.HermitianNorm
import Lib.LinearAlgebra.BaseChange.ClosedSubgroup
import Lib.Theta.LineBundle.Family
import Lib.Topology.Monodromy

/-!
# The theorem of Appell and Humbert

This file shows that a holomorphic map from a complex torus `ℂ^ι / Λ` to projective space is given
by theta functions, if it sends no real line through the origin to one point
(`ComplexTorus.exists_isAmpleFamily`). We use real coordinates `e : ℝ^κ → ℂ^ι` with `Λ = e ℤ^κ`; in
them multiplication by `i` is a matrix `j`. The theta functions are sections of one line bundle
`L(E, χ)`: its Chern class `E`, called the type, is an alternating integer matrix, and `χ` is its
semicharacter.

For a local lift `q` of the map, the Levi form of `log ‖q‖` does not depend on `q`, and so is
periodic. Division of Fourier coefficients shows that it is the Levi form of the sum `φ` of a
Hermitian form and a periodic function (`SeveralVariables.exists_leviFormDiag_eq`). The local lifts
with `log ‖q‖ = φ` differ by constants, so they glue to an entire lift, whose factors of automorphy
are exponentials of affine functions. `Lib.Abelian.Theta.Chart` applies the theorem to abelian
varieties.

Reference: Weil, *Introduction à l'étude des variétés kählériennes*, 1958, ch. VI; Mumford,
*Abelian Varieties*, 1970, ch. I.
-/

open Complex Filter Function Heisenberg Matrix Metric SeveralVariables Topology TorusFourier
open scoped ComplexConjugate ContDiff Real

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {z : ι → ℂ} {φ : (ι → ℂ) → ℝ}

namespace SeveralVariables

/-! ### Periodic Levi forms -/

variable (e : (κ → ℝ) ≃L[ℝ] ι → ℂ)

/-- Write `Δ_v F` for the Levi form of `F` on `v`. This is the number `(π n(v))² + (π n(i v))²`,
where `n(v)` is the product of `n` with the coordinates of `v`. The character of index `n` is an
eigenfunction of `-Δ_v` with this eigenvalue. -/
noncomputable def leviEigenvalue (n : κ → ℤ) (v : ι → ℂ) : ℝ :=
  (π * ∑ i, n i * e.symm v i) ^ 2 + (π * ∑ i, n i * e.symm (I • v) i) ^ 2

variable {e}

/-- For a smooth periodic function `F` the function `Δ_v F` is continuous and periodic, and its
coefficients are those of `F` times minus these eigenvalues. -/
theorem coeff_leviFormDiag {F : _ → ℂ} (hF : ContDiff ℝ ∞ F) (periodic : IsPeriodic (F ∘ e)) (v) :
    letI G := (leviFormDiag F · v) ∘ e
    Continuous G ∧ IsPeriodic G ∧ ∀ n, coeff G n = -leviEigenvalue e n v * coeff (F ∘ e) n := by
  -- Differentiate twice along `v` and twice along `i v`.
  let D (v) := (fderiv ℝ (fderiv ℝ F · v) · v) ∘ e
  have split : (leviFormDiag F · v) ∘ e = (4⁻¹ : ℂ) • (D v + D (I • v)) := by
    simp [funext_iff, D, leviFormDiag_apply,
      (hF.of_le (m := 2) (by simp)).contDiffAt.fderiv_directional]
  have twice (v n) :
      coeff (D v) n = (2 * π * I * (∑ i, n i * e.symm v i :)) ^ 2 * coeff (F ∘ e) n := by
    rw [(periodic.fderiv_apply v).coeff_fderiv (by fun_prop (disch := simp)),
      periodic.coeff_fderiv (hF.of_le (by simp)), ← mul_assoc, sq]
  have continuous (v) : Continuous (D v) := by fun_prop (disch := simp)
  have periods (v) : IsPeriodic (D v) := (periodic.fderiv_apply v).fderiv_apply v
  refine split ▸ ⟨by fun_prop, fun n ↦ ((periods _ n).add (periods _ n)).smul _, fun n ↦ ?_⟩
  rw [coeff_smul, coeff_add (continuous _) (continuous _), twice, twice]
  simp [leviEigenvalue, mul_pow]
  ring

/-- **Division of Fourier coefficients.** Let `R v` be smooth periodic functions with
`Δ_u (R v) = Δ_v (R u)`. Then all `R v + Δ_v W` are constant for some smooth periodic `W`. -/
theorem exists_add_leviFormDiag_eq {R : (ι → ℂ) → (ι → ℂ) → ℂ} (smooth : ∀ v, ContDiff ℝ ∞ (R v))
    (periodic : ∀ v, IsPeriodic (R v ∘ e))
    (comm : ∀ u v, (leviFormDiag (R v) · u) = (leviFormDiag (R u) · v)) :
    ∃ W, ContDiff ℝ ∞ W ∧ IsPeriodic (W ∘ e) ∧
      ∀ v z, R v z + leviFormDiag W z v = R v 0 + leviFormDiag W 0 v := by
  -- The coefficients `r v n` of `R v` are proportional to the eigenvalues `σ n v`. For `n ≠ 0`
  -- divide by `σ n (u i) ≥ 1`, where `u i` is a vector of the basis with `n i ≠ 0`.
  classical
  let r (v) := coeff (R v ∘ e)
  let σ := leviEigenvalue e
  let u (i) := e (Pi.single i 1)
  have divide (n) (ne : n ≠ 0) : ∃ c, (∀ v, r v n = σ n v * c) ∧ ‖c‖ ≤ ∑ i, ‖r (u i) n‖ := by
    obtain ⟨i, hi⟩ := ne_iff.1 ne
    have large : 1 ≤ σ n (u i) := by
      have one_le : (1 : ℝ) ≤ |(n i : ℝ)| := mod_cast Int.one_le_abs hi
      refine le_add_of_le_of_nonneg ((one_le_sq_iff_one_le_abs _).2 ?_) (sq_nonneg _)
      simp [u, Pi.single_apply, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    refine ⟨r (u i) n / σ n (u i), fun v ↦ ?_, ?_⟩
    · have swap := comm (u i) v
      rw [← mul_div_assoc, eq_div_iff (mod_cast (one_pos.trans_le large).ne'), mul_comm]
      simpa [coeff_leviFormDiag (smooth _) (periodic _)] using congr(coeff ($swap ∘ e) n)
    · grw [norm_div, norm_real, Real.norm_eq_abs, ← le_abs_self, ← large, div_one]
      exact Finset.single_le_sum (f := fun i ↦ ‖r (u i) n‖) (by simp) (by simp)
  -- The quotients decay fast, so they are the coefficients of a smooth function `W`.
  choose! c c_eq c_le using divide
  have decay (k : ℕ) : Summable fun n ↦ ‖n‖ ^ k * ‖c n‖ := by
    refine (summable_sum (s := .univ) fun i _ ↦
      (periodic (u i)).summable_pow_mul_coeff (smooth _) k).of_norm_bounded_eventually ?_
    filter_upwards [eventually_cofinite_ne 0] with n ne
    grw [Real.norm_of_nonneg (by positivity), c_le n ne, Finset.mul_sum]
  obtain ⟨W, hW, invariant, rfl⟩ := exists_contDiff_coeff_eq e decay
  -- The coefficients of `G = R v + Δ_v W` vanish for `n ≠ 0`.
  refine ⟨W, hW, invariant, fun v z ↦ ?_⟩
  obtain ⟨continuous, periods, coeff_eq⟩ := coeff_leviFormDiag hW invariant v
  let G := R v ∘ e + (leviFormDiag W · v) ∘ e
  have zero (n) (ne : n ≠ 0) : coeff G n = 0 := by
    rw [coeff_add (by fun_prop) continuous, coeff_eq, neg_mul, add_neg_eq_zero]
    exact c_eq n ne v
  have constant : ∀ x, G x = coeff G 0 := IsPeriodic.eq_coeff_zero
    (fun n ↦ (periodic v n).add (periods n)) (.add (by fun_prop) continuous) zero
  simpa [G] using (constant (e.symm z)).trans (constant 0).symm

/-- A real quadratic form that is invariant under `i` is its own Levi form, at every point. -/
theorem leviFormDiag_quadraticForm {Q : QuadraticForm ℝ (ι → ℂ)} (hQ : ∀ v, Q (I • v) = Q v) :
    ContDiff ℝ 2 Q ∧ ∀ x, leviFormDiag Q x = Q := by
  -- We have `Q y = S y y / 2` for the polar form `S`.
  let S := Q.polarBilin.toContinuousBilinearMap
  refine ⟨by simpa [S] using show ContDiff ℝ 2 fun y ↦ S y y / 2 by fun_prop,
    fun x ↦ QuadraticMap.ext fun v ↦ ?_⟩
  simpa [S, hQ, ← add_mul, ← two_add_two_eq_four] using leviFormDiag_quadratic 0 0 S 0 x v

/-- **The `∂∂̄`-lemma on a torus.** Let the periodic form `ρ` be locally the Levi form of an
analytic function. Then it is the Levi form of `Q - w`, for a periodic function `w` and a real
quadratic form `Q` that is invariant under `i`. -/
theorem exists_leviFormDiag_eq {ρ : (ι → ℂ) → QuadraticForm ℝ (ι → ℂ)}
    (periodic : IsPeriodic (ρ ∘ e))
    (potential : ∀ z, ∃ φ, ContDiffAt ℝ ω φ z ∧ ρ =ᶠ[𝓝 z] leviFormDiag φ) :
    ∃ (Q : QuadraticForm ℝ (ι → ℂ)) (w : _), (∀ v, Q (I • v) = Q v) ∧ IsPeriodic (w ∘ e) ∧
      ContDiff ℝ 2 (⇑Q - w) ∧ leviFormDiag (⇑Q - w) = ρ := by
  -- Divide the coefficients of the functions `R v = ρ(v)`, which are locally `Δ_v φ`.
  choose φ hφ eq using potential
  have near (v z) : (ρ · v) =ᶠ[𝓝 z] (leviFormDiag (φ z) · v) := (eq z).fun_comp (· v)
  have analytic (v) : ContDiff ℝ ω (ρ · v) := contDiff_iff_contDiffAt.2 fun z ↦
    (contDiffAt_leviFormDiag (hφ z) v).congr_of_eventuallyEq (near v z)
  let R (v) := ofRealCLM ∘ (ρ · v)
  have comm (u v) : (leviFormDiag (R v) · u) = (leviFormDiag (R u) · v) := by
    simp only [R, leviFormDiag_clm_comp _ ((analytic _).of_le le_top).contDiffAt,
      leviFormDiag_congr (near ..), leviFormDiag_comm (hφ _) u v]
  obtain ⟨W, hW, invariant, constant⟩ := exists_add_leviFormDiag_eq
    (fun v ↦ ofRealCLM.contDiff.comp ((analytic v).of_le le_top))
    (fun v n ↦ (periodic n).comp fun r ↦ ofReal (r v)) comm
  -- For the real part `w` of `W`, the sum of `ρ` and the Levi form of `w` is a constant form `Q`.
  replace hW : ContDiff ℝ 2 W := hW.of_le (by simp)
  let w := reCLM ∘ W
  have hw := reCLM.contDiff.comp hW
  let Q := ρ 0 + leviFormDiag w 0
  have same (z v) : ρ z v + leviFormDiag w z v = Q v := by
    simpa [Q, R, w, leviFormDiag_clm_comp _ hW.contDiffAt, -reCLM_coe] using
      congrArg re (constant v z)
  have hQ (v) : Q (I • v) = Q v := by simp [Q, (eq 0).eq_of_nhds, leviFormDiag_smul_right]
  obtain ⟨smooth, levi⟩ := leviFormDiag_quadraticForm hQ
  refine ⟨Q, w, hQ, fun n ↦ (invariant n).comp re, smooth.sub hw, ?_⟩
  ext z v
  rw [Pi.sub_def, leviFormDiag_sub smooth.contDiffAt hw.contDiffAt, levi, ← same z,
    add_sub_cancel_right]

/-! ### Lifts with a given norm -/

/-- A function `φ` whose Levi form vanishes is locally the real part of a holomorphic function. -/
theorem exists_analyticAt_re_eq (hφ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 φ y ∧ leviFormDiag φ y = 0) :
    ∃ h : _ → ℂ, AnalyticAt ℂ h z ∧ ∀ y, (h y).re = φ y := by
  -- The form `θ v = dφ (i v)` is closed on a ball, so it is `dψ`.
  obtain ⟨r, pos, near⟩ := nhds_basis_ball.eventually_iff.1 hφ
  choose smooth zero using near
  let θ (y) := fderiv ℝ φ y ∘L (I • .id ℝ _)
  have slope (y) (hy : y ∈ ball z r) : HasFDerivAt θ _ y :=
    (smooth hy).differentiableAt_fderiv.hasFDerivAt.clm_comp (hasFDerivAt_const ..)
  have closed (y) (hy : y ∈ ball z r) (v w) : fderiv ℝ θ y v w = fderiv ℝ θ y w v := by
    -- The Hessian is symmetric, so `dθ (v, w)` is twice the polar of the Levi form at `(v, i w)`.
    have symm := ((smooth hy).isSymmSndFDerivAt (by simp)).eq
    have polar : fderiv ℝ θ y v w - fderiv ℝ θ y w v =
        2 * QuadraticMap.polar (leviFormDiag φ y) v (I • w) := by
      simp [QuadraticMap.polar, leviFormDiag_apply, (slope y hy).fderiv, smul_smul,
        symm (I • w) v, symm (I • v) w]
      ring
    simpa [zero hy, QuadraticMap.polar, sub_eq_zero] using polar
  obtain ⟨ψ, primitive : ∀ y ∈ ball z r, HasFDerivAt ψ (θ y) y⟩ :=
    (convex_ball ..).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
      (slope · · |>.differentiableAt.differentiableWithinAt) closed
  -- So `ψ` is conjugate to `φ`, and `φ - i ψ` is holomorphic.
  refine ⟨fun y ↦ φ y - I * ψ y, analyticAt_iff_eventually_differentiableAt.2 ?_, by simp⟩
  filter_upwards [ball_mem_nhds z pos] with y hy
  exact ((smooth hy).differentiableAt two_ne_zero).hasFDerivAt.differentiableAt_sub_I_mul
    (primitive y hy) fun _ ↦ rfl

variable {f q q' : (ι → ℂ) → α → ℂ} {u : (ι → ℂ) → ℂ}

variable (f q) in
/-- The map `q` is holomorphic and not zero at `z`, and `q y` is the point `f y` of projective space
for all `y` near `z`. -/
structure IsLiftAt (z : ι → ℂ) : Prop where
  analyticAt : AnalyticAt ℂ q z
  ne : q z ≠ 0
  proportional : ∀ᶠ y in 𝓝 z, Proportional (f y) (q y)

namespace IsLiftAt

variable (hq : IsLiftAt f q z)
include hq

theorem eventually : ∀ᶠ y in 𝓝 z, IsLiftAt f q y := by
  filter_upwards [hq.analyticAt.eventually_analyticAt,
    hq.analyticAt.continuousAt.eventually_ne hq.ne, hq.proportional.eventually_nhds]
  exact fun _ ↦ .mk

theorem contDiffAt_logNorm {n} : ContDiffAt ℝ n (logNorm <| q ·) z :=
  (SeveralVariables.contDiffAt_logNorm hq.ne).comp z (hq.analyticAt.contDiffAt.restrict_scalars ℝ)

/-- A holomorphic factor `u` with `u z ≠ 0` gives another lift, and adds `log |u|` to the logarithm
of the norm near `z`. -/
theorem smul (hu : AnalyticAt ℂ u z) (ne : u z ≠ 0) (eq : q' =ᶠ[𝓝 z] u • q) :
    IsLiftAt f q' z ∧ (logNorm <| q' ·) =ᶠ[𝓝 z] fun y ↦ Real.log ‖u y‖ + logNorm (q y) := by
  have unit := hu.continuousAt.eventually_ne ne
  refine ⟨⟨(hu.smul hq.analyticAt).congr eq.symm, by simp [eq.eq_of_nhds, ne, hq.ne], ?_⟩, ?_⟩
  · filter_upwards [hq.proportional, unit, eq] with y same ne eq using eq ▸ same.smul ne
  · filter_upwards [hq.eventually, unit, eq] with y hq ne eq
    simp [eq, logNorm_smul ne hq.ne]

variable (hq' : IsLiftAt f q' z)
include hq'

/-- Two lifts of `f` differ near `z` by a holomorphic factor without zero. -/
theorem exists_eventuallyEq_smul : ∃ u : _ → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧ q' =ᶠ[𝓝 z] u • q := by
  -- It is the ratio of the `i`-th coordinates, where `q z i ≠ 0`.
  obtain ⟨i, hi : q z i ≠ 0⟩ := Function.ne_iff.1 hq.ne
  have entry := analyticAt_pi_iff.1 hq.analyticAt i
  let u (y) := q' y i / q y i
  have eq : ∀ᶠ y in 𝓝 z, u y ≠ 0 ∧ q' y = u y • q y := by
    filter_upwards [entry.continuousAt.eventually_ne hi, hq.proportional, hq'.proportional]
      with y ne same same'
    obtain ⟨s, hs, eq⟩ := same.symm.trans same'
    simp [u, eq, ne, hs]
  exact ⟨u, (analyticAt_pi_iff.1 hq'.analyticAt i).div entry hi, eq.self_of_nhds.1,
    eq.mono fun _ ↦ And.right⟩

/-- The Levi form of the logarithm of the norm does not depend on the lift. -/
theorem leviFormDiag_logNorm_eq :
    leviFormDiag (logNorm <| q' ·) z = leviFormDiag (logNorm <| q ·) z := by
  obtain ⟨u, hu, ne, eq⟩ := hq.exists_eventuallyEq_smul hq'
  ext v
  rw [leviFormDiag_congr (hq.smul hu ne eq).2, leviFormDiag_add (hu.contDiffAt_log_norm ne)
    hq.contDiffAt_logNorm, leviFormDiag_log_norm hu ne, zero_add]

/-- Two lifts with the same norm differ by a constant of absolute value one. -/
theorem exists_eventuallyEq_circle_smul (norms : (logNorm <| q' ·) =ᶠ[𝓝 z] (logNorm <| q ·)) :
    ∃ c : Circle, q' =ᶠ[𝓝 z] c • q := by
  -- The factor `u` has absolute value one, so it is constant by the maximum principle.
  obtain ⟨u, hu, ne, eq⟩ := hq.exists_eventuallyEq_smul hq'
  have one : ∀ᶠ y in 𝓝 z, ‖u y‖ = 1 := by
    filter_upwards [hu.continuousAt.eventually_ne ne, (hq.smul hu ne eq).2, norms]
      with y ne sum same
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 ne) (by linarith)
  have constant : ∀ᶠ y in 𝓝 z, u y = u z := eventually_eq_of_isLocalMax_norm
    (analyticAt_iff_eventually_differentiableAt.1 hu)
    (one.mono fun _ eq ↦ (eq.trans one.self_of_nhds.symm).le)
  use ⟨u z, mem_sphere_zero_iff_norm.2 one.self_of_nhds⟩
  filter_upwards [eq, constant] with y eq same
  rwa [Pi.smul_apply', same] at eq

end IsLiftAt

/-- Let the map `f` to projective space have a holomorphic lift near each point, and let the `C²`
function `φ` have the same Levi form at `z` as `log ‖q‖`, for each lift `q` at a point `z`. Then `f`
has an entire lift `F` with `log ‖F‖ = φ`. -/
theorem exists_logNorm_eq (lifts : ∀ z, ∃ q, IsLiftAt f q z) (hφ : ContDiff ℝ 2 φ)
    (levi : ∀ {q z}, IsLiftAt f q z → leviFormDiag φ z = leviFormDiag (logNorm <| q ·) z) :
    ∃ F, ∀ z, IsLiftAt f F z ∧ logNorm (F z) = φ z := by
  -- For a lift `q` at `z`, the difference `δ` is the real part of a holomorphic function `h` near
  -- `z`. Multiply `q` by `exp h`.
  have adjusted (z) : ∃ r, IsLiftAt f r z ∧ (logNorm <| r ·) =ᶠ[𝓝 z] φ := by
    obtain ⟨q, hq⟩ := lifts z
    let δ (y) := φ y - logNorm (q y)
    have flat : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 δ y ∧ leviFormDiag δ y = 0 := by
      filter_upwards [hq.eventually] with y lift
      refine ⟨hφ.contDiffAt.sub lift.contDiffAt_logNorm, QuadraticMap.ext fun v ↦ ?_⟩
      rw [leviFormDiag_sub hφ.contDiffAt lift.contDiffAt_logNorm, levi lift]
      exact sub_self _
    obtain ⟨h, analytic, re_eq⟩ := exists_analyticAt_re_eq flat
    use exp ∘ h • q
    simpa [δ, norm_exp, re_eq] using! hq.smul analytic.cexp (exp_ne_zero _) .rfl
  -- These lifts differ locally by constants, so they glue by the monodromy theorem.
  choose r lift norm_eq using adjusted
  have agree (z) : ∀ᶠ y in 𝓝 z, ∃ c : Circle, r z =ᶠ[𝓝 y] c • r y := by
    filter_upwards [(lift z).eventually, (norm_eq z).eventuallyEq_nhds] with y near same
    exact (lift y).exists_eventuallyEq_circle_smul near (same.trans (norm_eq y).symm)
  have free (z) (c : Circle) (fixed : c • r z =ᶠ[𝓝 z] r z) : c = 1 :=
    Circle.ext (smul_left_injective ℂ (lift z).ne (fixed.eq_of_nhds.trans (one_smul ..).symm))
  choose F c glued using exists_forall_eventuallyEq_smul free agree
  refine ⟨F, fun z ↦ ?_⟩
  obtain ⟨hF, sum⟩ := (lift z).smul analyticAt_const (c z).coe_ne_zero (glued z)
  exact ⟨hF, by simp [sum.eq_of_nhds, (norm_eq z).eq_of_nhds]⟩

end SeveralVariables

namespace ComplexTorus

variable {e : (κ → ℝ) ≃L[ℝ] ι → ℂ}

/-- A holomorphic map from the torus to projective space has an entire lift `F` with
`F (z + a) = χ(a) exp (2 H(a, z) + H(a, a)) F z` for the periods `a`, where `H` is a Hermitian form,
complex linear in its second argument, and `|χ(a)| = 1`. -/
theorem exists_apply_add_eq_exp_smul {f : (ι → ℂ) → α → ℂ} (lifts : ∀ z, ∃ q, IsLiftAt f q z)
    (periodic : IsPeriodic (f ∘ e)) :
    ∃ (F : _) (H : (ι → ℂ) →L[ℝ] _ →L[ℂ] ℂ), (∀ u v, H u v = conj (H v u)) ∧ (∀ z, IsLiftAt f F z) ∧
      ∀ l : κ → ℤ, letI a := e ((↑) ∘ l)
        ∃ χ : Circle, ∀ z, F (z + a) = (χ : ℂ) • exp (2 * H a z + H a a) • F z := by
  -- The Levi form `ρ` of `log ‖q‖` is the same for all lifts `q`. A translate of a lift is a lift,
  -- so `ρ` is periodic.
  let a (l : κ → ℤ) := e ((↑) ∘ l)
  have shift {q l z} (hq : IsLiftAt f q (z + a l)) : IsLiftAt f (q <| · + a l) z := by
    refine ⟨hq.analyticAt.comp (f := (· + a l)) (by fun_prop), hq.ne, ?_⟩
    simpa [a, isPeriodic_comp_iff.1 periodic] using
      (continuous_add_const _).continuousAt.eventually hq.proportional
  choose q hq using id lifts
  let ρ (z) := leviFormDiag (logNorm <| q z ·) z
  have ρ_eq {r z} (hr : IsLiftAt f r z) : ρ z = leviFormDiag (logNorm <| r ·) z :=
    hr.leviFormDiag_logNorm_eq (hq z)
  have periods (l z) : ρ (z + a l) = ρ z := by
    rw [ρ_eq (shift (hq (z + a l))), leviFormDiag_comp_add_right (logNorm <| q _ ·)]
  -- It is the Levi form of `Q - w`, with `w` periodic and `Q z = H(z, z)`. Take the lift `F` with
  -- this logarithm of the norm.
  obtain ⟨Q, w, hQ, invariant, smooth, levi⟩ := exists_leviFormDiag_eq
    (isPeriodic_comp_iff.2 periods)
    fun z ↦ ⟨_, (hq z).contDiffAt_logNorm, (hq z).eventually.mono fun _ ↦ ρ_eq⟩
  obtain ⟨H, hermitian, diag⟩ := Q.exists_hermitian hQ
  choose F hF (norm_eq : ∀ z, logNorm (F z) = Q z - w z) using
    exists_logNorm_eq lifts smooth fun lift ↦ (congrFun levi _).trans (ρ_eq lift)
  -- The lifts `F (z + a)` and `G z = exp (g z) F z` have the same norm.
  refine ⟨F, H, hermitian, hF, fun l ↦ ?_⟩
  let a := a l
  let g (z) := 2 * H a z + H a a
  have hg (z) : AnalyticAt ℂ g z := (analyticAt_const.mul ((H a).analyticAt z)).add analyticAt_const
  let G := exp ∘ g • F
  have moved (z) : IsLiftAt f (F <| · + a) z := shift (hF _)
  choose hG G_norm using fun z ↦ (hF z).smul (q' := G) (hg z).cexp (exp_ne_zero _) .rfl
  have norms (z) : logNorm (F (z + a)) = logNorm (G z) := by
    have symm : (H z a).re = (H a z).re := by rw [hermitian, conj_re]
    rw [(G_norm z).eq_of_nhds, norm_eq, norm_eq, isPeriodic_comp_iff.1 invariant]
    simp [← diag, norm_exp, g, symm]
    ring
  -- So they differ by a constant near `0`, hence everywhere.
  obtain ⟨χ, near⟩ := (hG 0).exists_eventuallyEq_circle_smul (moved 0) (.of_forall norms)
  have eq : (F <| · + a) = (χ : ℂ) • G := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ ↦ (moved z).analyticAt) (fun z _ ↦ (hG z).analyticAt.const_smul) near
  exact ⟨χ, congrFun eq⟩

variable [DecidableEq κ]

omit [Fintype ι] in
/-- Let `H` be a Hermitian form such that `H(b, a) - H(a, b)` lies in `π i ℤ` for all periods `a`,
`b`. In real coordinates this difference is `π i E(x, y)` for an alternating integer matrix `E`, and
`E(j x, y)` is symmetric, where `j` is multiplication by `i`. -/
theorem exists_bilinForm_eq {H : (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℂ] ℂ}
    (hermitian : ∀ u v, H u v = conj (H v u)) (integral : ∀ x ∈ intVectors κ, ∀ y ∈ intVectors κ,
      ∃ n : ℤ, H (e y) (e x) - H (e x) (e y) = π * I * n) :
    ∃ E, Eᵀ = -E ∧ (∀ x y, π * I * bilinForm E x y = H (e y) (e x) - H (e x) (e y)) ∧
      ∀ x y, bilinForm E (e.complexStructure *ᵥ x) y = bilinForm E (e.complexStructure *ᵥ y) x := by
  -- Take the values on the standard basis. Both sides of the identity are bilinear.
  have mem (s) : Pi.single s 1 ∈ intVectors κ := ⟨Pi.single s 1, funext (by simp [Pi.single_apply])⟩
  choose E hE using fun s t ↦ integral _ (mem s) _ (mem t)
  let B := LinearMap.mk₂ ℝ (fun x y ↦ H (e x) (e y)) (by simp) (by simp) (by simp) (by simp)
  have maps_eq : (π * I) • (bilinForm (of E)).compr₂ ofRealAm.toLinearMap = B.flip - B := by
    ext s t
    simp [B, bilinForm_apply, hE]
  have form_eq (x y) : π * I * bilinForm (of E) x y = H (e y) (e x) - H (e x) (e y) :=
    congr($maps_eq x y)
  have cancel {r s : ℝ} (eq : π * I * r = π * I * s) : r = s := by simpa using eq
  refine ⟨of E, Matrix.ext fun s t ↦ ?skew, form_eq, fun x y ↦ cancel ?symmetric⟩
  case skew => exact Int.cast_injective (cancel (by simp [← hE]))
  case symmetric =>
    -- It is a multiple of `H(x, y) + H(y, x)`.
    have j_eq (x) : e (e.complexStructure *ᵥ x) = I • e x := e.apply_complexStructure_mulVec x
    simp [form_eq, j_eq, hermitian (I • _), ← hermitian (e _)]
    ring

/-- **The theorem of Appell and Humbert**, for maps to projective space. Let the periodic function
`q` have a holomorphic lift near each point, and let it map no real line through the origin to one
point. Then `q` is everywhere proportional to a system `f` of sections of one line bundle `L(E, χ)`
on the torus, without common zero, and `E` is a Riemann form. -/
theorem exists_isAmpleFamily {q : (ι → ℂ) → α → ℂ} (lifts : ∀ z, ∃ r, IsLiftAt q r z)
    (periodic : IsPeriodic (q ∘ e))
    (moves : ∀ w, (∀ t : ℝ, Proportional (q (e 0)) (q (e (t • w)))) → w = 0) :
    ∃ E χ f, IsAmpleFamily e.complexStructure E f χ ∧ ∀ x, Proportional (q (e x)) (f x) := by
  choose F H hermitian hF χ F_add using exists_apply_add_eq_exp_smul lifts periodic
  -- Multiply by `exp (-H(z, z))`. Then a period `l` acts by the phase `exp D(l, x)`.
  let f (x) := exp (-H (e x) (e x)) • F (e x)
  let D (x y) := H (e y) (e x) - H (e x) (e y)
  have ne (x) : f x ≠ 0 := by simp [f, (hF _).ne]
  have law (l x) : exp (D ((↑) ∘ l) x) • f (x + (↑) ∘ l) = (χ l : ℂ) • f x := by
    have exponent (a z) : H z a - H a z + (-H (z + a) (z + a) + (2 * H a z + H a a)) = -H z z := by
      simp
      ring
    simp only [f, D, map_add e, F_add, smul_comm (χ l : ℂ), ← mul_smul (exp _) (exp _), ← exp_add,
      exponent]
  -- Translate from the origin by `m`, then by `l`. Translations commute, which gives the type `E`.
  have twice (l m) : exp (D ((↑) ∘ l) ((↑) ∘ m)) • f ((↑) ∘ m + (↑) ∘ l) =
      (χ l * χ m : ℂ) • f 0 := by
    rw [law, mul_smul, ← law m 0]
    simp [D]
  have commute (l m : κ → ℤ) : exp (D ((↑) ∘ l) ((↑) ∘ m)) = exp (D ((↑) ∘ m) ((↑) ∘ l)) := by
    refine smul_left_injective ℂ (ne _) ((twice l m).trans ?_)
    rw [mul_comm, ← twice, add_comm]
  have integral (l m : κ → ℤ) : ∃ n : ℤ, D ((↑) ∘ l) ((↑) ∘ m) = π * I * n :=
    (exp_eq_exp_iff_exists_int.1 (commute l m)).imp fun n eq ↦ by linear_combination eq / 2
  obtain ⟨E, skew, form_eq, symm⟩ := exists_bilinForm_eq hermitian
    (Set.forall_mem_range.2 fun l ↦ Set.forall_mem_range.2 (integral l))
  have isSection (i) : IsHolomorphicSection e.complexStructure E (f · i) :=
    e.isHolomorphicSection (B := -H.toLinearMap ∘ₗ e.toLinearMap)
      (by simp [form_eq, neg_add_eq_sub]) (F := (F · i))
      (differentiable_pi.1 (hF · |>.analyticAt.differentiableAt) i)
  have mem (i) : (f · i) ∈ thetaFunctions e.complexStructure E χ := by
    refine ⟨isSection i, fun l ↦ funext fun x ↦ ?_⟩
    simpa [twistedTranslation_apply, form_eq] using congrFun (law l x) i
  have same (x) : Proportional (q (e x)) (f x) :=
    (hF _).proportional.self_of_nhds.smul (exp_ne_zero _)
  refine ⟨E, χ, f, ⟨?_, mem, ne⟩, same⟩
  refine isRiemannForm_of_mem_thetaFunctions mem skew e.complexStructure_mul_self symm ?_
  -- If `f` is constant on the line through `w`, then `q` maps this line to one point.
  refine fun w constant ↦ moves w fun t ↦ (same 0).trans ?_
  simpa only [constant] using (same (t • w)).symm

end ComplexTorus
