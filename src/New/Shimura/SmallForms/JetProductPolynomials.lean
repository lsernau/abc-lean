import Lib.Elimination.Specialization.Reduction
import New.Shimura.SmallForms.Model.Existence
import New.Shimura.SmallForms.SmallBase
import New.Shimura.SmallForms.JetProducts

/-!
# Killing products of jets are small polynomials in ratios of forms

This file writes the coefficients of the uniformising differential equation in ratios of forms,
with bounds. `Period.Display.DeRhamPrime` reduces them modulo large primes, to find bases of the de
Rham bundle for the period bound. The forms `θ_i` of weight `k` are the coordinates of a small model
`P` of `Γ \ X` (`Model.IsSmall`), and *small* means of degree and logarithmic height at most a fixed
later term `σ (s + c)` of a fast growing sequence (`GrowthScale`). Take a chart `J`
(`Model.WronskianChart`), and let `t_i = θ_{J i} / θ_{J 0}`. The Killing form `B` identifies `dt_i`
with a vector `ξ_i` of `𝔤_ℂ`. The *jets* are the `ξ_i`, `∂_k ξ_i` and `∂_k H`, with `∂_k = ∂/∂t_k`
and `H = 2 ∑ ∂_i ξ_i`. Their *products* are the `Γ`-invariant functions `B(v, v')`,
`B(v, [v', v''])` and `B(∂_k v, v')` (`jetProducts`); for `t = j` they express the Schwarzian
derivative of `τ` in `j`.

Main result (`Model.IsSmall.jetProducts_subset_image`), for `𝔤` without compact rational factors and
`σ r ≤ σ.dim (r + 1)` for all `r`: the products of jets are small polynomials in the ratios
`θ_i / θ_{J 0}`. Their poles lie along `θ_{J 0}` and the Wronskian, which divides a power of
`θ_{J 0}`; so such a power turns them into forms. Hence they are combinations of few monomials in
the ratios, and by `JetProducts` they and so the coefficients are small.
-/

open Derivation Matrix MvPolynomial Size

namespace HermitianDatum.Model

open HermitianDatum.Meromorphic

variable {n m k s : ℕ} {D : HermitianDatum n} {P : D.Model} {σ : GrowthScale}
  {ω : ℂ} {J : P.WronskianChart k ω} {y : D.domain}

/-- The form `θ_i` as a meromorphic function. -/
local notation "Θ[" i "]" => meromorphicOfFun D (Model.θ P · i)
/-- The ratios `θ_(J l) / θ_(J 0)`. -/
local notation "𝓉" => affineCoord D (Model.θ P · ∘ J)
/-- All ratios `θ_i / θ_(J 0)`. -/
local notation "𝓍" => fun i ↦ Θ[i] / Θ[J 0]
/-- The roots of nonzero polynomials of size `σ u` over the ratios. -/
local notation "𝒮" u:max => smallPolyRoots (GrowthScale.size σ u) (Set.range 𝓉)

/-- If `θ_i(y) ≠ 0`, a polynomial in the ratios `θ_j / θ_i` can be evaluated at `y` term by term. -/
theorem value_aeval_div {i} (ne : P.θ y i ≠ 0) (N : MvPolynomial P.κ ℂ) :
    (aeval (Θ[·] / Θ[i]) N).value y = aeval (P.θ y · / P.θ y i) N := by
  have value (j) := value_div_meromorphicOfFun (P.isHolomorphic j) (P.isHolomorphic i) ne
  simpa only [value] using (RiemannDomain.Meromorphic.isAlgHomOn_value y).map_aeval (value · |>.1) N

/-! ### Small models

Derivatives are taken in `fixedChart`, a chart of the domain that is chosen once and for all. The
coordinate `θ_{J 0}` is a *boundary form* (`IsBoundaryForm`): it decays faster than the vector `θ`
at the cusps, and its powers turn all forms of the weights `k j` into polynomials in `θ`.
-/

namespace IsSmall

variable (hP : P.IsSmall k σ s) (J)
include hP

/-- The group of the model fixes the ratios. -/
theorem compAut_div_eq {γ} (hγ : γ ∈ P.Γ) (i) : compAut D (γ.1.1.map (↑)) (𝓍 i) = 𝓍 i :=
  (compAut_div k (isRealAut_coe γ) (P.isHolomorphic _) (P.isHolomorphic _)).trans <| by
    simp only [fun i ↦ meromorphicOfFun_congr ((hP.mem_automorphicForms i).2 γ hγ)]

/-- **A power of the first coordinate clears the poles.** Let the `θ_i` be the coordinates of a
model whose data have size at most `σ s`, and `J` a chart. Let `x` run over the products `B(v, v')`,
`B(v, [v', v''])`, `B(∂_k v, v')` (`jetProducts`) of the jets of the ratios
`t_i = θ_{J i} / θ_{J 0}` for the Killing form `B`; they are meromorphic functions on the domain.
For one `d ≤ σ (s + 20)`, each `θ_{J 0} ^ d x` is moderate: holomorphic, of polynomial growth. The
exponent is a polynomial in the weight and the dimension, which `20` steps of the scale absorb. -/
theorem exists_pow_mul_jetProducts_mem_range : ∃ d ≤ σ (s + 20), ∀ x ∈ D.fixedChart.jetProducts 𝓉,
    Θ[J 0] ^ d * x ∈ D.moderateGrowthToMeromorphic.range := by
  -- The ring `R` of moderate functions contains the `θ_i` and the Wronskian `W` of the chart, which
  -- is `θ_{J 0} ^ (dim + 1) Δ` for the Jacobian determinant `Δ` of the ratios.
  set c := D.fixedChart
  let R := D.moderateGrowthToMeromorphic.range
  have moderate (i) : Θ[i] ∈ R :=
    ⟨⟨_, P.mem_moderateGrowth i⟩, (meromorphicOfFun_eq fun _ ↦ rfl).symm⟩
  have del_mem (x) (hx : x ∈ R) (p) : c.del p x ∈ R :=
    c.del_mem_range_moderateGrowthToMeromorphic hx p
  have first_ne : Θ[J 0] ≠ 0 := hP.meromorphicOfFun_ne_zero _
  let Δ := (jacobian c.del 𝓉).det
  let W := wronskian c.del (Θ[J ·])
  have W_mem : W ∈ R := wronskian_mem (moderate <| J ·) fun p l ↦ del_mem _ (moderate _) p
  have W_eq : W = Θ[J 0] ^ (D.dim + 1) * Δ := wronskian_eq_pow_mul_det _ first_ne
  -- As `ω W ^ k` is a product of divisors of `θ_{J 0} ^ 2`, a power `θ_{J 0} ^ e` is a multiple of
  -- `W`.
  choose i product using J.exists_meromorphicOfFun_mul_eq
  let e := 2 * D.wronskianDegree k
  let a := (∏ l, Θ[i l]) * ω • W ^ (k - 1)
  have power_eq : Θ[J 0] ^ e = a * W := by
    rw [mul_assoc, smul_mul_assoc, pow_sub_one_mul hP.pos.ne', J.smul_wronskian_pow, mul_comm]
    simp [e, ← Finset.prod_mul_distrib, product, pow_mul]
  -- So `u = θ_{J 0} ^ (e + 1)` clears the poles of `1 / Δ`, and also those of the ratios.
  have div_eq : Θ[J 0] ^ (e + 1) * Δ⁻¹ = a * Θ[J 0] ^ (D.dim + 2) := by
    rw [mul_inv_eq_iff_eq_mul₀ (hP.det_jacobian_ne_zero J), pow_succ, power_eq, W_eq]
    ring
  have clears_det : Θ[J 0] ^ (e + 1) * Δ⁻¹ ∈ R := by
    rw [div_eq]
    exact mul_mem (mul_mem (prod_mem fun l _ ↦ moderate _) (R.smul_mem (pow_mem W_mem _) ω))
      (pow_mem (moderate _) _)
  have clears (l) : Θ[J 0] ^ (e + 1) * 𝓉 l ∈ R := by
    simpa [affineCoord, pow_succ, mul_assoc, mul_div_cancel₀, first_ne] using
      mul_mem (pow_mem (moderate (J 0)) e) (moderate (J l.succ))
  -- So `u ^ (3 dim)` clears the poles of the Jacobian matrix and its inverse, and the 21st power of
  -- that those of the products.
  have u_mem := pow_mem (moderate (J 0)) (e + 1)
  have d_le : (2 * ((D.dim + 1) * k + 1) + 1) * (3 * D.dim) * 21 ≤ σ (s + 20) := by
    small [hP.dim_domain_le, hP.weight_le]
  refine ⟨(e + 1) * (3 * D.dim) * 21, d_le, fun x hx ↦ ?_⟩
  rw [pow_mul, pow_mul]
  exact Chart.pow_mul_mem_of_mem_jetProducts
    c.coordFun_mem_range_moderateGrowthToMeromorphic del_mem
    (pow_mem u_mem _) (Chart.pow_mul_jacobian_mem del_mem u_mem clears clears_det) hx

/-- **Invariant functions with poles along `θ_{J 0}` are polynomials in the ratios.** Let the group
of the model fix the meromorphic function `x`, and let `θ_{J 0} ^ d x` be moderate. Then `x` is a
complex combination of the monomials of degree `2 d + 1` in the `θ_i / θ_{J 0}`. -/
theorem mem_span_of_pow_mul_mem_range {d x} (fixed : ∀ γ ∈ P.Γ, compAut D (γ.1.1.map (↑)) x = x)
    (mem : Θ[J 0] ^ d * x ∈ D.moderateGrowthToMeromorphic.range) :
    x ∈ Submodule.span ℂ (.range fun μ : Fin (2 * d + 1) → P.κ ↦ ∏ l, 𝓍 (μ l)) := by
  -- The function `F = θ_{J 0} ^ d x` is a form, of the weight of `θ_{J 0} ^ d`.
  obtain ⟨f, eq⟩ := mem
  let F := D.moderateGrowthToHolomorphic f
  replace eq : Θ[J 0] ^ d * x = toMeromorphic F := eq.symm
  have ne := hP.meromorphicOfFun_ne_zero (J 0)
  have form : F ∈ D.formSpace P.Γ (k * d) :=
    (mem_formSpace_iff_compAut_eq (hP.mem_formSpace _) eq ne).2 ⟨⟨f, rfl⟩, fixed⟩
  -- As `θ_{J 0}` is a boundary form, `x` is a homogeneous polynomial of degree `2 d + 1`.
  exact (Submodule.span_range_pow 𝓍 _).le <| Submodule.mem_span_range_pow_iff.2 <|
    hP.exists_aeval_div_eq J.isBoundaryForm ne form eq

/-- **The jet products are small polynomials in the `θ_i / θ_{J 0}`.** Let `σ s` bound the data of
the model (`hP`), let `σ r ≤ σ.dim (r + 1)` for all `r` (`hσ`), and let no nonzero rational element
of `𝔤` act trivially on the domain (`IsFaithful`). Let `t_i = θ_{J i} / θ_{J 0}` be the étale
coordinates `𝓉` of a chart `J` of the model. Each Killing product of their jets (`jetProducts`) is
the value at all the ratios `θ_i / θ_{J 0}` (`𝓍`) of a polynomial that arises from an integer
polynomial of size `σ (s + 4200)` (degree and logarithmic `ℓ¹`-norm) by substituting variables and
algebraic numbers of this size (`smallPolys`). -/
theorem jetProducts_subset_image (hσ : σ.Absorbs id) (faithful : D.IsFaithful) :
    D.fixedChart.jetProducts 𝓉 ⊆ aeval 𝓍 '' smallPolys (R := ℂ) (σ (s + 4200)) P.κ :=
  fun x hx ↦ by
  -- The products lie in the span of few small invariant functions `g μ`, the monomials in the
  -- ratios. By `JetProducts` they are small, so the coefficients can be taken small.
  obtain ⟨d, d_le, poles⟩ := hP.exists_pow_mul_jetProducts_mem_range J
  obtain ⟨first_ne, free⟩ :=
    hP.meromorphicOfFun_ne_zero (J 0), hP.algebraicIndependent_affineCoord J
  have ratio (i) : 𝓍 i ∈ 𝒮 (s + 3400) := hP.div_mem_smallPolyRoots (by small) free i
  let g (μ : Fin (2 * d + 1) → P.κ) := ∏ l, 𝓍 (μ l)
  have fixes_t (γ) (hγ : γ ∈ P.Γ) : compAut D (γ.1.1.map (↑)) ∘ 𝓉 = 𝓉 :=
    funext fun l ↦ hP.compAut_div_eq J hγ (J l.succ)
  have fixes_g (γ) (hγ : γ ∈ P.Γ) (μ) : compAut D (γ.1.1.map (↑)) (g μ) = g μ := by
    simp only [g, map_prod, hP.compAut_div_eq J hγ]
  have spans (x) (hx : x ∈ D.fixedChart.jetProducts 𝓉) : x ∈ Submodule.span ℂ (.range g) :=
    hP.mem_span_of_pow_mul_mem_range J (fun γ hγ ↦ Chart.compAut_eq_of_mem_jetProducts
      (isRealAut_coe γ) (fixes_t γ hγ) hx) (poles x hx)
  have few : Fintype.card (Fin (2 * d + 1) → P.κ) ≤ σ (s + 3450) := by small [hP.card_le]
  have g_small (μ) : g μ ∈ 𝒮 (s + 3450) := by small
  -- The criterion also asks for small equations for the translates of `t` by a rotation `δ`.
  obtain ⟨δ, hδ, rotations⟩ := hP.exists_generatesRotations hP.dimAbsorbs
  have pull (i) : D.ratPull δ (𝓉 i) ∈ 𝒮 (s + 3450) := by
    let f (j) := D.meromorphicOfFun (D.slash k (δ.1.map (↑)) (P.θ · j)) / Θ[J 0]
    have f_small (j) : f j ∈ 𝒮 (s + 3440) :=
      (hP.mono le_self_add).slash_div_mem_smallPolyRoots (by small) free hδ j
    have pull_eq : D.ratPull δ (𝓉 i) = f (J i.succ) / f (J 0) := by
      rw [div_div_div_cancel_right₀ first_ne]
      exact compAut_div k hδ.1 (P.isHolomorphic _) (P.isHolomorphic _)
    exact pull_eq ▸ Size.div_mem_smallPolyRoots (f_small _) (f_small _)
  have dim_le := hP.dim_domain_le
  have x_small : x ∈ 𝒮 (s + 4050) :=
    D.fixedChart.jetProducts_subset_smallPolyRoots (hP.det_jacobian_ne_zero J)
      (by small) hσ faithful
      rotations pull few g_small spans fixes_t fixes_g hx
  -- A small combination of the small `g μ` is one with small coefficients.
  obtain ⟨_, x_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (spans x hx)
  obtain ⟨a, ha : ∀ μ, a μ ∈ smallPolyRoots (σ (s + 4113)) ∅, value : Unit → ∑ μ, a μ • g μ = x⟩ :=
    exists_sum_smul_eq_of_sum_smul_eq free (few := by small) hσ (card := by small)
      (small := by small) (fun _ ↦ x_small) fun _ ↦ x_eq
  -- Read the combination as a polynomial `N`.
  let N := ∑ μ, C (a μ) * ∏ l, X (μ l)
  have N_small : N ∈ smallPolysOver (σ (s + 4200)) (smallPolyRoots (σ (s + 4113)) ∅) P.κ := by
    small [hP.card_le]
  exact ⟨N, smallPolysOver_mono le_rfl (by small) N_small,
    by simpa [N, g, Algebra.smul_def] using value⟩

end IsSmall

end HermitianDatum.Model
