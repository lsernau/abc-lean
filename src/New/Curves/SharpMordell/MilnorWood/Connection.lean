import Lib.Analysis.Sequence.ProbabilityDistribution
import New.Curves.SharpMordell.MilnorWood.CumulativeMass

/-!
# The connection form of a holomorphic curve in `ℓ²(G)`

This file builds the real 1-form to which `MilnorWood.Curve` applies Stokes' theorem, to prove the
`L²` Milnor–Wood inequality. It imitates the connection of a flat circle bundle, averaged by a
measure on the fibres and corrected to have nonnegative curvature. Let `G` be a group with an *orbit
on the line* `L` (`CircleLiftOrbit`): points `L g ∈ ℝ` like the orbit of `0` under lifted circle
homeomorphisms. The measure comes from a holomorphic map `f` from a plane domain to `ℓ²(G) ∖ 0`, as
the probability `P i = |n i|²` on `G`, where `n = f / ‖f‖`. With the mass `P j` at the points of
`L j + ℤ`, let `s i` be the mass between `0` and `L i`, and `u` a smooth mean of the `s i`
(`MilnorWood.CumulativeMass`). The form is `∑ P i d(u - s i) + π⁻¹ im ⟪n, dn⟫` (`connectionForm`).
It is `G`-invariant, since `G` permutes the `P i` and the `u - s i` alike.

There are two results. First, the curl is nonnegative (`curl_connectionForm_nonneg`); the constant
`π⁻¹` comes from the isoperimetric inequality. Second, let the turn `ζ ↦ ζ + 2π I`, `I = √-1`, act
on `f` by `g` with the translation number `r`, that is, `L (gⁿ) ≈ n r`. If `df / dζ ≈ -β f`, the
integral of the form over one turn is at least about `r - 2β`
(`eventually_le_lineIntegral_connectionForm`): `P` is nearly constant, so the first term is near
`d(u - s k)` for every `k`; the gains of the `u - s k` in one turn bound `r`; and the last term
contributes `π⁻¹ (-2π β) = -2β`. This factor `2` gives the constant of the classical Milnor–Wood
bound (see `MilnorWood.Curve`), so nothing may be lost in `π⁻¹`.
-/

open Complex Filter Set Topology
open scoped Real lp

variable {G : Type*} [Group G] (L : CircleLiftOrbit G) {f f' : ℂ → ℓ²(G, ℂ)} {ξ : ℂ}

/-! ### The form and its curl -/

/-- The *connection form* of `f` at `ξ`, for an orbit on the line `L`: the real 1-form
`du - B (P, dP) + π⁻¹ im ⟪n, dn⟫`. Its first two terms imitate the connection form of a flat
circle bundle, averaged by a measure on the fibres. Its periods bound translation numbers. Here
`P i = |f i|² / ‖f‖²` (`lp.density`), and `u` is the mean of the cumulative masses `s i` of `P`
(`meanCumulativeMass`). The bilinear form `B (a, b)` is the sum of the `a i * b j` over the pairs
with `fract (L j) < fract (L i)` (`lp.orderForm`), so that `B (P, dP) = ∑ P i d(s i)`. In the last
term `im ⟪n, dn⟫` is the rate at which the unit vector `n = f / ‖f‖` rotates (`rotationForm`). -/
noncomputable def CircleLiftOrbit.connectionForm (f : ℂ → ℓ²(G, ℂ)) (ξ : ℂ) : ℂ →L[ℝ] ℝ :=
  fderiv ℝ (L.meanCumulativeMass ∘ lp.density ∘ f) ξ -
    pullbackForm (lp.orderForm (Int.fract ∘ L)) (lp.density ∘ f) ξ + π⁻¹ • rotationForm f ξ

/-- The function `u - s i` of `ξ`, in the notation of `connectionForm`: the signed distance from the
cumulative mass `s i` of the probability `|f ξ j|² / ‖f ξ‖²` to the mean `u` of these masses. The
group permutes these functions. -/
noncomputable abbrev CircleLiftOrbit.distanceToMean (f : ℂ → ℓ²(G, ℂ)) (i : G) : ℂ → ℝ :=
  (L.meanCumulativeMass - L.cumulativeMass i) ∘ lp.density ∘ f

namespace IsNonzeroAnalyticAt

open CircleLiftOrbit lp

variable (h : IsNonzeroAnalyticAt f ξ)
include h

theorem contDiffAt_meanCumulativeMass : ContDiffAt ℝ 2 (L.meanCumulativeMass ∘ lp.density ∘ f) ξ :=
  (L.contDiffAt_meanCumulativeMass h.isProbability_density).comp ξ h.contDiffAt_density

theorem hasFDerivAt_distanceToMean (i : G) : HasFDerivAt (L.distanceToMean f i)
    (fderiv ℝ (L.meanCumulativeMass ∘ density ∘ f) ξ -
      massBelow (Int.fract ∘ L) i ∘L fderiv ℝ (density ∘ f) ξ) ξ :=
  ((h.contDiffAt_meanCumulativeMass L).differentiableAt two_ne_zero).hasFDerivAt.sub <|
    .const_add _ <| (massBelow _ i).hasFDerivAt.comp ξ
      (h.contDiffAt_density.differentiableAt two_ne_zero).hasFDerivAt

/-- **The connection form as a mean.** Let `n = f / ‖f‖`, let `P i = |n i|²` be the density of `f`,
and `u - s i` the distance from its cumulative mass at `i` to their mean (`distanceToMean`). The
connection form is the mean, with the weights `P i`, of the forms `d(u - s i) + π⁻¹ im ⟪n, dn⟫`. -/
theorem hasSum_connectionForm (v : ℂ) : HasSum (fun i ↦ density (f ξ) i *
    (fderiv ℝ (L.distanceToMean f i) ξ v + π⁻¹ * rotationForm f ξ v)) (L.connectionForm f ξ v) := by
  let P := density (f ξ)
  let dP := fderiv ℝ (density ∘ f) ξ v
  let du := fderiv ℝ (L.meanCumulativeMass ∘ density ∘ f) ξ v
  have one : HasSum P 1 := h.isProbability_density.hasSum_one
  have distances : HasSum (fun i ↦ P i * fderiv ℝ (L.distanceToMean f i) ξ v)
      (du - orderForm (Int.fract ∘ L) P dP) := by
    simpa [(h.hasFDerivAt_distanceToMean L _).fderiv, mul_sub] using
      (one.mul_right du).sub (hasSum_orderForm (Int.fract ∘ L) P dP)
  simpa [connectionForm, mul_add] using distances.add (one.mul_right (π⁻¹ * rotationForm f ξ v))

omit h in
/-- The form is invariant under `G` and under changes of the variable. Let `f'` be a
second map (not a derivative). If near `ζ` the map `f ∘ ψ` is the left translate of `f'` by `g`, the
form of `f'` at `ζ` is the pull-back along `ψ` of the form of `f`. -/
theorem connectionForm_eq_pullbackForm {ψ : ℂ → ℂ} {ζ : ℂ} (h : IsNonzeroAnalyticAt f (ψ ζ))
    (hψ : DifferentiableAt ℝ ψ ζ) (h' : IsNonzeroAnalyticAt f' ζ) {g : G}
    (hf : ∀ᶠ η in 𝓝 ζ, ∀ i, f (ψ η) (g * i) = f' η i) :
    L.connectionForm f' ζ = pullbackForm (L.connectionForm f) ψ ζ := by
  -- The translation permutes the `P i` and the `u - s i` alike.
  have translates : ∀ᶠ η in 𝓝 ζ, ∀ i, density (f (ψ η)) (g * i) = density (f' η) i :=
    hf.mono fun _ ↦ density_mul
  have invariant (i) : L.distanceToMean f' i =ᶠ[𝓝 ζ] L.distanceToMean f (g * i) ∘ ψ := by
    filter_upwards [h'.eventually, translates] with η h' translates
    exact (L.meanCumulativeMass_sub_mul h'.isProbability_density translates i).symm
  -- By the chain rule the two means have the same terms.
  have distance (i) : fderiv ℝ (L.distanceToMean f' i) ζ =
      fderiv ℝ (L.distanceToMean f (g * i)) (ψ ζ) ∘L fderiv ℝ ψ ζ :=
    (invariant i).fderiv_eq.trans
      (fderiv_comp ζ (h.hasFDerivAt_distanceToMean L _).differentiableAt hψ)
  ext v
  rw [ContinuousLinearMap.comp_apply, ← (h.hasSum_connectionForm L _).tsum_eq,
    ← (Equiv.mulLeft g).tsum_eq, ← (h'.hasSum_connectionForm L v).tsum_eq]
  simp [distance, h.rotationForm_eq_pullbackForm hψ h' hf, translates.self_of_nhds]

/-- **The connection form has nonnegative curl.** Where `f` is analytic and nonzero, the form is
continuously differentiable and its curl is nonnegative. The curl of `a dx + b dy` is `b_x - a_y`,
the density of its exterior derivative with respect to area.

The term `du` is closed. The gradients of the `P i` at `ξ` are plane vectors with sum zero; ordered
by decreasing `fract (L i)`, they are the edges of a closed polygon. The curl of `B (P, dP)` is
twice its signed area `A`. Let `w` be the part of `(df / dξ) / ‖f‖` orthogonal to `f`.
By Cauchy–Schwarz
the polygon has length at most `2 ‖w‖`, and the curl of `im ⟪n, dn⟫` is `2 ‖w‖²`. So `4 π A ≤` the
square of the length gives `2 A ≤ π⁻¹ 2 ‖w‖²` (`pi_mul_curl_le_curl_rotationForm`). -/
theorem curl_connectionForm_nonneg :
    ContDiffAt ℝ 1 (L.connectionForm f) ξ ∧ 0 ≤ curl (L.connectionForm f) ξ := by
  -- Write the form as `α - β + π⁻¹ γ`, where `α = du` is closed, `β = B (P, dP)`, and `γ` is the
  -- rotation form.
  have hu := h.contDiffAt_meanCumulativeMass L
  let α := fderiv ℝ (L.meanCumulativeMass ∘ density ∘ f)
  have hα : ContDiffAt ℝ 1 α ξ := hu.fderiv_right le_rfl
  have curl_α : curl α ξ = 0 := sub_eq_zero.2 (hu.isSymmSndFDerivAt (by simp) 1 I)
  let B := orderForm (Int.fract ∘ L)
  have hβ := (curl_pullbackForm B h.contDiffAt_density).1
  have hγ := h.contDiffAt_rotationForm
  set β := pullbackForm B (density ∘ f)
  set γ := rotationForm f
  refine ⟨(hα.sub hβ).add (hγ.const_smul π⁻¹), ?_⟩
  have isoperimetric : curl β ξ ≤ π⁻¹ * curl γ ξ :=
    (le_inv_mul_iff₀ Real.pi_pos).2 (h.pi_mul_curl_le_curl_rotationForm _)
  calc 0 ≤ curl α ξ - curl β ξ + π⁻¹ * curl γ ξ := by linarith
    _ = curl (α - β + π⁻¹ • γ) ξ := by
      simp (disch := fun_prop (disch := simp)) [curl, fderiv_add, fderiv_sub, fderiv_const_smul]
      ring

/-- **Where `f` is close to a multiple of `exp (-β ζ)`, the form is nearly bounded below by an exact
form in the vertical direction.** Let `‖df / dζ + β f‖ ≤ ε ‖f‖` at `ξ`, let `s k` be any cumulative
mass of the density of `f`, and `u` the mean of these. Then the value of the form on the vertical
vector `I` is at least `d(u - s k) (I) - 4ε - (β + ε) / π`. Of the error, `4ε` comes from the motion
of the density and `ε / π` from the rotation. -/
theorem le_connectionForm_of_norm_deriv_add_le {β ε : ℝ}
    (near : ‖deriv f ξ + (β : ℂ) • f ξ‖ ≤ ε * ‖f ξ‖) (k : G) :
    fderiv ℝ (L.distanceToMean f k) ξ I ≤ L.connectionForm f ξ I + (4 * ε + π⁻¹ * (β + ε)) := by
  -- The density moves slowly, so all `u - s i` move at nearly the same rate.
  obtain ⟨speed, rate⟩ := h.norm_fderiv_density_le_and_le_rotationForm near
  have slow (i) : |massBelow (Int.fract ∘ L) i (fderiv ℝ (density ∘ f) ξ I)| ≤ 1 * (2 * ε) :=
    (massBelow _ i).le_of_opNorm_le_of_le (norm_massBelow_le _ i) speed
  have close (i) :
      fderiv ℝ (L.distanceToMean f k) ξ I ≤ fderiv ℝ (L.distanceToMean f i) ξ I + 4 * ε := by
    simp only [(h.hasFDerivAt_distanceToMean L _).fderiv, sub_apply, ContinuousLinearMap.comp_apply]
    linarith [le_of_abs_le (slow i), neg_le_of_abs_le (slow k)]
  -- Hence the bound holds for each of the forms of which the connection form is the mean.
  have each (i) : fderiv ℝ (L.distanceToMean f k) ξ I - (4 * ε + π⁻¹ * (β + ε)) ≤
      fderiv ℝ (L.distanceToMean f i) ξ I + π⁻¹ * rotationForm f ξ I := by
    linear_combination close i + π⁻¹ * rate
  have hP := h.isProbability_density
  simpa using hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left (each i) (hP.nonneg i))
    (hP.hasSum_one.mul_right _) (h.hasSum_connectionForm L I)

end IsNonzeroAnalyticAt

namespace CircleLiftOrbit

/-- **The period of the connection form bounds the translation number.** Let `g` have the
translation number `r`, and let `f (ζ + 2π I)` be the left translate of `f ζ` by `g`. As
`re ζ → -∞`, let `f` be analytic and nonzero, with `df / dζ + β f = o(f)`. Then the integral of the
form along the segment from `x` to `x + 2π I` has a lower limit of at least `r - 2β` as `x → -∞`. -/
theorem HasTranslationNumber.eventually_le_lineIntegral_connectionForm {L : CircleLiftOrbit G}
    {g : G} {r β a : ℝ} (hg : L.HasTranslationNumber g r)
    (turn : ∀ ζ i, f (ζ + 2 * π * I) (g * i) = f ζ i)
    (regular : ∀ᶠ ζ in atBot.comap re, IsNonzeroAnalyticAt f ζ)
    (order : (deriv f + (β : ℂ) • f) =o[atBot.comap re] f) (lt : a < r - 2 * β) :
    ∀ᶠ x : ℝ in atBot, a ≤ lineIntegral (L.connectionForm f) x := by
  -- Far to the left `‖df / dζ + β f‖ ≤ ε ‖f‖`, and this costs an error of `(8π + 2) ε`.
  obtain ⟨ε, pos, small : (8 * π + 2) * ε < r - 2 * β - a⟩ :=
    exists_pos_mul_lt (sub_pos.2 lt) (8 * π + 2)
  filter_upwards [eventually_comap.1 regular, eventually_comap.1 (order.bound pos)] with x h near
  suffices r ≤ lineIntegral (L.connectionForm f) x + (2 * β + (8 * π + 2) * ε) by linarith
  -- It is enough to bound the displacements `s (g k) - s k` of the cumulative masses at `x`.
  have hP := (h x rfl).isProbability_density
  refine hg.le_of_sub_le (L.sub_le_cumulativeMass hP) fun k ↦ ?_
  -- By invariance this is the increase of `v = u - s (g k)` in one turn, and the form bounds `dv`.
  let v := L.distanceToMean f (g * k)
  have invariant : v (x + 2 * π * I) = L.distanceToMean f k x :=
    L.meanCumulativeMass_sub_mul hP (lp.density_mul (turn x)) k
  have slow (ζ : ℂ) (hζ : ζ.re = x) :
      fderiv ℝ v ζ I ≤ L.connectionForm f ζ I + (4 * ε + π⁻¹ * (β + ε)) :=
    (h ζ hζ).le_connectionForm_of_norm_deriv_add_le L (near ζ hζ) (g * k)
  calc L.cumulativeMass (g * k) (lp.density (f x)) - L.cumulativeMass k (lp.density (f x))
      = v (x + 2 * π * I) - v x := by
        rw [invariant]
        simp [v]
    _ ≤ lineIntegral (L.connectionForm f) x + 2 * π * (4 * ε + π⁻¹ * (β + ε)) :=
        sub_le_lineIntegral_add (fun ζ hζ ↦ ((h ζ hζ).curl_connectionForm_nonneg L).1.continuousAt)
          (fun ζ hζ ↦ ((h ζ hζ).hasFDerivAt_distanceToMean L _).differentiableAt) slow
    _ = lineIntegral (L.connectionForm f) x + (2 * β + (8 * π + 2) * ε) := by field

end CircleLiftOrbit
