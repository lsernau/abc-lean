import Lib.Analysis.Sequence.Isoperimetric
import Lib.Complex.RiemannDomain.Stokes

/-!
# The probability distribution attached to a square summable family

A vector `φ ≠ 0` of `ℓ²(ι, ℂ)` defines the unit vector `n = φ / ‖φ‖` (`ray φ`) and the probability
distribution `|n i|²` on `ι`, its density (`lp.density`). This file follows both along a holomorphic
curve `f` in `ℓ²`. Write `f' / ‖f‖ = w + c n` with `w` orthogonal to `n`. Then `n` moves in the
complex direction `w` and rotates at a rate given by `c` (`rotationForm`), and the density does not
see the rotation. The curl of the rotation form, `2 ‖w‖²`, bounds the motion of the density, by the
isoperimetric inequality (`pi_mul_curl_le_curl_rotationForm`). Where `f'` is close to `-β f`, with
`β` real, the density is nearly constant in the vertical direction, and in this direction `n` turns
at a rate of at least about `-β` (`norm_fderiv_density_le_and_le_rotationForm`). This is used
for curves in `ℓ²(G)`, with `G` a group, in `New.Curves.SharpMordell.MilnorWood.Connection`.
-/

open Complex Topology
open NormedSpace (norm_normalize)
open NormedSpace renaming normalize → ray
open scoped Real lp

variable {ι : Type*} {φ ψ : ℓ²(ι, ℂ)} {f : ℂ → ℓ²(ι, ℂ)} {z : ℂ}

/-- The derivative of the map `x ↦ n = x / ‖x‖` sends `v` to the part of `v / ‖x‖` that is
orthogonal to `n`. -/
theorem NormedSpace.hasFDerivAt_normalize {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x : F} (ne : x ≠ 0) :
    HasFDerivAt ray (‖x‖⁻¹ • (.id ℝ F - (innerSL ℝ (ray x)).smulRight (ray x))) x := by
  -- Differentiate `‖x‖` as the square root of `‖x‖²`, and apply the product rule to `‖x‖⁻¹ • x`.
  have norm : HasFDerivAt (‖·‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    simpa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] using (hasFDerivAt_id x).norm_sq.sqrt (by simpa)
  have product : HasFDerivAt ray _ x :=
    ((hasDerivAt_inv (norm_ne_zero_iff.2 ne)).comp_hasFDerivAt x norm).smul (hasFDerivAt_id x)
  refine product.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [ray]
  match_scalars <;> field

namespace lp

/-- The real inner products `re (conj (φ i) ψ i)` of the coordinates of two square summable
families, as a summable family. -/
noncomputable def innerTerms : ℓ²(ι, ℂ) →L[ℝ] ℓ²(ι, ℂ) →L[ℝ] ℓ¹(ι, ℝ) :=
  holderL 1 (fun _ ↦ innerSL ℝ) (K := 1) fun _ ↦ norm_innerSL_le ℝ

theorem innerTerms_apply (i : ι) : innerTerms φ ψ i = inner ℝ (φ i) (ψ i) := rfl

theorem real_inner_eq_re : inner ℝ φ ψ = (inner ℂ φ ψ).re :=
  (hasSum_inner φ ψ).unique (hasSum_re (hasSum_inner φ ψ))

/-- The imaginary part of the inner product, as a real bilinear form. -/
noncomputable def imInner : ℓ²(ι, ℂ) →L[ℝ] ℓ²(ι, ℂ) →L[ℝ] ℝ :=
  (innerSL ℝ : _ →L[ℝ] _ →L[ℝ] ℝ) ∘L (I • .id ℝ _)

@[simp] theorem imInner_apply : imInner φ ψ = (inner ℂ φ ψ).im :=
  (real_inner_eq_re (φ := I • φ)).trans (by simp)

/-- The density of `φ`: the family `|φ i|² / ‖φ‖²`, as an element of `ℓ¹`. For `φ ≠ 0` it is a
probability distribution on `ι`, and for `φ = 0` it is zero. -/
noncomputable def density (φ : ℓ²(ι, ℂ)) : ℓ¹(ι, ℝ) :=
  innerTerms (ray φ) (ray φ)

variable {G : Type*} [Group G] {g : G} {φ ψ φ' ψ' : ℓ²(G, ℂ)} (hφ : ∀ i, φ' (g * i) = φ i)
include hφ

/-- Left translation preserves the inner product. -/
theorem inner_eq_of_apply_mul (hψ : ∀ i, ψ' (g * i) = ψ i) : inner ℂ φ' ψ' = inner ℂ φ ψ := by
  rw [inner_eq_tsum, inner_eq_tsum, ← (Equiv.mulLeft g).tsum_eq]
  simp [hφ, hψ]

theorem norm_eq_of_apply_mul : ‖φ'‖ = ‖φ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_eq_of_apply_mul hφ hφ, ← norm_eq_sqrt_re_inner]

theorem normalize_mul (i) : ray φ' (g * i) = ray φ i := by
  simp [ray, hφ, norm_eq_of_apply_mul hφ]

/-- The density of the left translate of `φ` by `g` is the left translate of the density of `φ`. -/
theorem density_mul (i) : density φ' (g * i) = density φ i := by
  rw [density, innerTerms_apply, normalize_mul hφ]
  rfl

end lp

/-! ### The density along a holomorphic curve -/

/-- The map `f` to `ℓ²` is analytic at `z` and `f z ≠ 0`: the condition under which the density of
`f` is smooth at `z`. -/
structure IsNonzeroAnalyticAt (f : ℂ → ℓ²(ι, ℂ)) (z : ℂ) : Prop where
  analyticAt : AnalyticAt ℂ f z
  ne_zero : f z ≠ 0

/-- The *rotation form* of `f`: the real 1-form `im ⟪n, dn⟫`, the rate at which the unit vector
`n = f / ‖f‖` rotates. It is the pull-back of the connection of the Hopf fibration; for a function
`f` with one coordinate it is `d arg f`. -/
noncomputable def rotationForm (f : ℂ → ℓ²(ι, ℂ)) : ℂ → ℂ →L[ℝ] ℝ :=
  pullbackForm lp.imInner (ray ∘ f)

namespace IsNonzeroAnalyticAt

open lp

variable (h : IsNonzeroAnalyticAt f z)
include h

theorem eventually : ∀ᶠ y in 𝓝 z, IsNonzeroAnalyticAt f y :=
  (h.analyticAt.eventually_analyticAt.and (h.analyticAt.continuousAt.eventually_ne h.ne_zero)).mono
    fun _ ↦ And.elim mk

/-- The density of the nonzero vector `f z` is nonnegative and has sum one. -/
theorem isProbability_density : IsProbability (density (f z)) where
  nonneg i := real_inner_self_nonneg (x := ray (f z) i)
  hasSum_one := by
    simpa only [inner_self_eq_one_of_norm_eq_one (norm_normalize h.ne_zero)] using!
      hasSum_inner (𝕜 := ℝ) (ray (f z)) (ray (f z))

theorem contDiffAt_normalize : ContDiffAt ℝ 2 (ray ∘ f) z :=
  have smooth : ContDiffAt ℝ 2 f z := h.analyticAt.contDiffAt.restrict_scalars ℝ
  ((smooth.norm ℝ h.ne_zero).inv (by simp [h.ne_zero])).smul smooth

theorem hasFDerivAt_normalize : HasFDerivAt (ray ∘ f) (fderiv ℝ (ray ∘ f) z) z :=
  (h.contDiffAt_normalize.differentiableAt two_ne_zero).hasFDerivAt

theorem contDiffAt_density : ContDiffAt ℝ 2 (density ∘ f) z :=
  (contDiffAt_const.clm_apply h.contDiffAt_normalize).clm_apply h.contDiffAt_normalize

/-- The vector `f' / ‖f‖` is the sum of a vector `w` orthogonal to `n = f / ‖f‖` and a multiple of
`n`. -/
theorem exists_deriv_eq :
    ∃ w, ∃ c : ℂ, inner ℂ (ray (f z)) w = 0 ∧ ‖f z‖⁻¹ • deriv f z = w + c • ray (f z) :=
  let c := inner ℂ (ray (f z)) (‖f z‖⁻¹ • deriv f z)
  ⟨‖f z‖⁻¹ • deriv f z - c • ray (f z), c,
    by simp [c, norm_normalize h.ne_zero], (sub_add_cancel ..).symm⟩

section Motion

variable {w : ℓ²(ι, ℂ)} {c : ℂ} (orthogonal : inner ℂ (ray (f z)) w = 0)
  (eq : ‖f z‖⁻¹ • deriv f z = w + c • ray (f z)) (v : ℂ)
include orthogonal eq

/-- **The motion of the unit vector.** Let `n = f / ‖f‖` and `f' / ‖f‖ = w + c n`, with `w`
orthogonal to `n`. The derivative of `n` in the direction `v` is `v w` plus a rotation at the rate
`im (v c)`. -/
theorem fderiv_normalize : fderiv ℝ (ray ∘ f) z v = v • w + (v * c).im • I • ray (f z) := by
  -- By the chain rule it is the part of `v (w + c n)` that is orthogonal to `n` over the reals.
  have hf := h.analyticAt.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have chain := (NormedSpace.hasFDerivAt_normalize h.ne_zero).comp z hf
  set n := ray (f z)
  have radial : inner ℝ n (v • (w + c • n)) = (v * c).re := by
    simp [real_inner_eq_re, orthogonal, n, norm_normalize h.ne_zero, -mul_re]
  calc _ = v • (w + c • n) - inner ℝ n (v • (w + c • n)) • n := by
        simp [chain.fderiv, ← eq, smul_comm v, smul_sub, inner_smul_right, smul_smul, n]
    _ = _ := by
        rw [radial]
        match_scalars <;> simp [Complex.ext_iff]

/-- **The motion of the density.** The derivative of `|n i|²` in the direction `v` is
`2 re (conj (n i) v w i)`: the rotation drops out. -/
theorem fderiv_density : fderiv ℝ (density ∘ f) z v = innerTerms (ray (f z)) ((2 * v) • w) := by
  -- Let `n` and `X` be the coordinates of the unit vector and its derivative. By the product rule
  -- `|n|²` has the derivative `2 re (conj n X)`, and `re (conj n · i n) = 0`.
  have hn := h.hasFDerivAt_normalize
  have product : HasFDerivAt (density ∘ f) _ z := (innerTerms.hasFDerivAt.comp z hn).clm_apply hn
  ext i
  let n := ray (f z) i
  let X := fderiv ℝ (ray ∘ f) z v i
  have X_eq : X = v * w i + (v * c).im * (I * n) := congr($(h.fderiv_normalize orthogonal eq v) i)
  calc fderiv ℝ (density ∘ f) z v i = inner ℝ n X + inner ℝ X n := congr($product.fderiv v i)
    _ = inner ℝ n (2 * v * w i) := by
        simp [X_eq]
        ring

end Motion

theorem contDiffAt_rotationForm : ContDiffAt ℝ 1 (rotationForm f) z :=
  (curl_pullbackForm imInner h.contDiffAt_normalize).1

/-- **The curl of the rotation form bounds the motion of the density.** Let `f` be analytic and
nonzero at `z`, and let `P i = |f i|² / ‖f‖²` be its density. Let `B (x, y)` be the sum of the
`x i * y j` with `a j < a i`, for given real numbers `a i` (`lp.orderForm`). Then `π` times the curl
of the 1-form `B (P, dP)` is at most the curl of the rotation form of `f`. -/
theorem pi_mul_curl_le_curl_rotationForm (a : ι → ℝ) :
    π * curl (pullbackForm (orderForm a) (density ∘ f)) z ≤ curl (rotationForm f) z := by
  -- The gradients `v i = 2 conj (w i) n i` of the `P i` are the edges of a closed polygon. The
  -- first curl is twice its area, the second is `2 ‖w‖²`, and the perimeter is at most `2 ‖w‖`.
  obtain ⟨w, c, orthogonal, eq⟩ := h.exists_deriv_eq
  let dP := fderiv ℝ (density ∘ f) z
  let v (i) : ℂ := 2 * inner ℂ (w i) (ray (f z) i)
  have gradient (i) : dP 1 i + dP I i * I = v i := by
    apply Complex.ext <;> simp [dP, v, h.fderiv_density orthogonal eq, innerTerms_apply] <;> ring
  have closed : HasSum v 0 := by
    simpa [v, inner_eq_zero_symm.1 orthogonal] using
      (hasSum_inner (𝕜 := ℂ) w (ray (f z))).mul_left 2
  have perimeter : ∑' i, ‖v i‖ ≤ 2 * ‖w‖ :=
    calc _ = 2 * ∑' i, ‖ray (f z) i‖ * ‖w i‖ := by simp [v, tsum_mul_left]
      -- Cauchy–Schwarz.
      _ ≤ _ := by grw [lp.tsum_mul_le_mul_norm' (by simpa using Real.HolderConjugate.two_two),
          norm_normalize h.ne_zero, one_mul]
  have speed : curl (rotationForm f) z = 2 * ‖w‖ ^ 2 := by
    refine (curl_pullbackForm imInner h.contDiffAt_normalize).2.trans ?_
    simp [h.fderiv_normalize orthogonal eq, inner_smul_right_eq_smul, inner_smul_left,
      orthogonal, inner_eq_zero_symm.1 orthogonal, ← ofReal_pow, two_mul]
  have isoperimetric : 2 * π * (orderForm a (dP 1) (dP I) - orderForm a (dP I) (dP 1)) ≤
      (2 * ‖w‖) ^ 2 := by
    grw [isoperimetric_inequality a gradient closed, perimeter]
  rw [speed, (curl_pullbackForm (orderForm a) h.contDiffAt_density).2]
  linarith

/-- **Near an exponential the density is nearly constant.** Let `‖f' + β f‖ ≤ ε ‖f‖` at `z`, with
`β` real; for `ε = 0` this is the equation of `exp (-β z)`. Then in the vertical direction `I` the
density `|f i|² / ‖f‖²` has speed at most `2 ε`, and the unit vector `f / ‖f‖` rotates at a rate
(`rotationForm`) of at least `-β - ε`. -/
theorem norm_fderiv_density_le_and_le_rotationForm {β ε : ℝ}
    (near : ‖deriv f z + (β : ℂ) • f z‖ ≤ ε * ‖f z‖) :
    ‖fderiv ℝ (density ∘ f) z I‖ ≤ 2 * ε ∧ -ε ≤ rotationForm f z I + β := by
  -- Write `f' / ‖f‖ = w + c n`. The vector `w + (c + β) n` is small, so both parts are.
  obtain ⟨w, c, orthogonal, eq⟩ := h.exists_deriv_eq
  have one := norm_normalize h.ne_zero
  set n := ray (f z)
  have small : ‖w + (c + β) • n‖ ≤ ε :=
    calc _ = ‖‖f z‖⁻¹ • (deriv f z + (β : ℂ) • f z)‖ := by
          rw [smul_add, eq, add_smul, add_assoc, smul_comm _ (β : ℂ)]
          rfl
      _ ≤ ε := by simpa [norm_smul, inv_mul_le_iff₀', h.ne_zero, -smul_add] using near
  have pythagoras : ‖w + (c + β) • n‖ ^ 2 = ‖w‖ ^ 2 + ‖c + β‖ ^ 2 := by
    simp [norm_add_sq (𝕜 := ℂ) w, inner_smul_right, inner_eq_zero_symm.1 orthogonal, norm_smul, one]
  have w_le : ‖w‖ ≤ ε := (le_of_sq_le_sq (by simp [pythagoras]) (norm_nonneg _)).trans small
  have c_le : ‖c + β‖ ≤ ε := (le_of_sq_le_sq (by simp [pythagoras]) (norm_nonneg _)).trans small
  have rotation : rotationForm f z I = c.re := by
    simp [rotationForm, h.fderiv_normalize orthogonal eq, n, one, inner_smul_right_eq_smul,
      orthogonal]
  refine ⟨?_, by simpa [rotation] using neg_le_of_abs_le ((abs_re_le_norm _).trans c_le)⟩
  calc _ = ‖innerTerms n ((2 * I) • w)‖ := by rw [← h.fderiv_density orthogonal eq]
    _ ≤ 1 * ‖n‖ * ‖(2 * I) • w‖ :=
      innerTerms.le_of_opNorm₂_le_of_le (norm_holderL_le ..) le_rfl le_rfl
    _ ≤ 2 * ε := by simpa [one, norm_smul]

end IsNonzeroAnalyticAt

open lp

variable {G : Type*} [Group G] {g : G} {f f' : ℂ → ℓ²(G, ℂ)} {ψ : ℂ → ℂ} {ζ : ℂ}

/-- The rotation form is invariant under translations and under changes of the variable. If near `ζ`
the map `f ∘ ψ` is the left translate by `g` of a second map `f'`, the rotation form of `f'` at `ζ`
is the pull-back along `ψ` of that of `f`. -/
theorem IsNonzeroAnalyticAt.rotationForm_eq_pullbackForm
    (h : IsNonzeroAnalyticAt f (ψ ζ)) (hψ : DifferentiableAt ℝ ψ ζ) (h' : IsNonzeroAnalyticAt f' ζ)
    (hf : ∀ᶠ η in 𝓝 ζ, ∀ i, f (ψ η) (g * i) = f' η i) :
    rotationForm f' ζ = pullbackForm (rotationForm f) ψ ζ := by
  -- Both are derivatives of `η ↦ im ⟪n ζ, n η⟫`, since the translation keeps inner products.
  have phase : imInner (ray (f' ζ)) ∘ ray ∘ f' =ᶠ[𝓝 ζ] (imInner (ray (f (ψ ζ))) ∘ ray ∘ f) ∘ ψ :=
    hf.mono fun η hη ↦ by
      simp [inner_eq_of_apply_mul (normalize_mul hf.self_of_nhds) (normalize_mul hη)]
  have dn := (imInner (ray (f (ψ ζ)))).hasFDerivAt.comp _ h.hasFDerivAt_normalize
  have dn' := (imInner (ray (f' ζ))).hasFDerivAt.comp _ h'.hasFDerivAt_normalize
  exact dn'.unique ((dn.comp ζ hψ.hasFDerivAt).congr_of_eventuallyEq phase)
