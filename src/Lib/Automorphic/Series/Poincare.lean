import Lib.Analysis.SumBounds
import Lib.Automorphic.Form
import Lib.Hermitian.Datum.Product
import Lib.Polynomial.Norm.RootBound

/-!
# Convergence of Poincaré series

This file proves that the Poincaré series of a holomorphic function of polynomial growth converges
in large weight. Here `D` is a Lie algebra on `ℤⁿ`, whose hermitian symmetric domain is a set of
points `y ∈ ℝⁿ`, and `Γ` is a group of its integral automorphisms. The Poincaré series of `f` in
weight `k` is `∑ f(γ y) / j(γ, y) ^ k`. The Petersson norm of a function of weight `k` is its
absolute value in the invariant metric. Explicit bounds have the form `σ s`, the term `s` of a fast
growing sequence (`GrowthScale`).

If `f` grows at most like `‖y‖ ^ q` and `k ≥ q + 4 n²`, its series converges normally to a
form of bounded Petersson norm (`poincareSeries_mem_boundedForms`). Everything follows from one
estimate (`sum_peterssonNorm_le_of_norm_le`). The term of `γ` has the Petersson norm of `f` at
`γ y`, which is `O(‖γ y‖ ^ (-4 n²))`, and an integral matrix is bounded in terms of how far it
moves a point. So the series is dominated by a sum over all integral matrices. The cusp forms and
the division of forms in `Lib.Automorphic.Wronskian` are built from these series.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, Theorem 5.4 (after Harish-Chandra); cf. Borel, Introduction to automorphic forms, 1966.
-/

open Matrix Filter Topology

noncomputable section

variable {n : ℕ}

namespace HermitianDatum

variable {D : HermitianDatum n} {Γ : Subgroup D.aut} {p y : Fin n → ℝ} {k q r : ℕ}
  {f h : (Fin n → ℝ) → ℂ} {ι : Type*} {F : ι → (Fin n → ℝ) → ℂ} {σ : GrowthScale} {s : ℕ}
  {G : (Fin (n + n) → ℝ) → ℂ}

/-! ### Exponents of growth -/

/-- If the absolute values of the terms of a series of holomorphic functions have a sum of growth
`q`, then the sum of the series is holomorphic and of growth `q`. -/
theorem tsum_mem_growthLE (hF : ∀ i, D.IsHolomorphic (F i)) {C : ℝ}
    (le : ∀ y ∈ D.domain, ∀ S : Finset ι, ∑ i ∈ S, ‖F i y‖ ≤ C * (1 + ‖y‖) ^ q) :
    (fun y => ∑' i, F i y) ∈ D.growthLE q :=
  mem_growthLE_of_le (ChartedSet.isHolomorphic_tsum hF (by fun_prop) le).1 C fun y hy => by
    simpa using norm_tsum_sub_sum_le ∅ fun S _ => le y hy S

/-! ### Series over a group of integral automorphisms -/

/-- A sum over a group `Γ` of integral automorphisms converges if its terms decay fast enough with
the distance from `p` to `γ y`. Bounds are terms of two fast growing sequences `σ.dim ≤ σ`. Let the
rank `n` be at most `σ.dim s`, and let the Hodge form at `p` be the standard form up to the factor
`σ s` in the lattice basis `P`. Suppose that for each `γ ∈ Γ` the Hodge norms at `p` and `γ y` agree
up to the factor `σ s * w γ`. Then every finite sum of the `w γ ^ (-4 n²)` is at most
`σ (s + 12)`. -/
theorem IsShortBasis.sum_inv_pow_le {P} (hP : D.IsShortBasis P p (σ s)) (dim_le : n ≤ σ.dim s)
    {w : Γ → ℝ} (near : ∀ γ, D.HodgeNormsComparable (σ s * w γ) p (γ.1 • y))
    (S : Finset Γ) :
    ∑ γ ∈ S, (w γ)⁻¹ ^ (4 * n ^ 2) ≤ σ (s + 12) := by
  -- Choose `δ` with `w δ ≤ w γ` on `S`. The integral matrix `γ δ⁻¹` moves `p` by `O(w γ ^ 2)`, so
  -- its entries in the basis are `O(w γ ^ 2)`. Compare the sum with one over all integral matrices.
  obtain ⟨δ, least⟩ : ∃ δ, ∀ γ ∈ S, w δ ≤ w γ := Set.exists_lower_bound_image _ w S.finite_toSet
  let v (γ : Γ) (i : Fin n × Fin n) := (P⁻¹ * (γ * δ⁻¹).1 * P).1 i.1 i.2
  have injective : v.Injective := fun γ γ' eq => by
    simpa using Units.ext (Matrix.ext fun i j => congrFun eq (i, j))
  have entries_le (γ) (hγ : γ ∈ S) : ‖v γ‖ ≤ σ s * (σ s * w γ) ^ 2 := by
    have moved : D.HodgeNormsComparable ((σ s * w γ) ^ 2) p ((γ.1 * δ.1⁻¹) • p) :=
      (near γ).mul_inv_smul ((near δ).mono (by grw [least γ hγ]))
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun (i, j) =>
      hP.abs_apply_le_of_hodgeNormsComparable _ moved i j
  set C : ℝ := (1 + σ s) * σ s ^ 2 with hC
  have size_le (γ) (hγ : γ ∈ S) : 1 + ‖v γ‖ ≤ w γ ^ 2 * C := by
    nlinarith [entries_le γ hγ, (near γ).one_le]
  -- So up to a power of `C` the sum is at most a convergent sum over the lattice `ℤ ^ (n * n)`.
  calc _ ≤ ∑ γ ∈ S, (C * (1 + ‖v γ‖)⁻¹) ^ (2 * (n * n)) := by
        simp only [show 4 * n ^ 2 = 2 * (2 * (n * n)) by ring, pow_mul _ 2 (2 * _)]
        gcongr with γ hγ
        rw [le_mul_inv_iff₀ (by positivity), inv_pow]
        exact inv_mul_le_of_le_mul₀ (by positivity) (by positivity) (size_le γ hγ)
    _ ≤ C ^ (2 * (n * n)) * 3 ^ (n * n) := by
        simp only [mul_pow, ← Finset.mul_sum]
        gcongr
        simpa using sum_inv_one_add_norm_pow_le (S.map ⟨v, injective⟩)
    _ ≤ _ := by
        simp only [hC, pow_mul]
        small

/-- If the rank, the structure constants and the base point are bounded at level `s` of the scale,
every finite sum of the `(1 + ‖γ y‖) ^ (-4 n²)` over `γ ∈ Γ` is at most `σ (s + 26)`. -/
theorem sum_inv_pow_le (size : D.toLieLattice.SizeIn σ s) (base : ‖D.base‖ ≤ σ s)
    (hy : y ∈ D.domain) (S : Finset Γ) :
    ∑ γ ∈ S, (1 + ‖γ.1 • y‖)⁻¹ ^ (4 * n ^ 2) ≤ σ (s + 26) :=
  ((isShortBasis_one size base_mem_domain).mono (by small)).sum_inv_pow_le
    (by small [size.rank_le])
    (fun γ => hodgeNormsComparable_base size base (act_mem_domain γ.1 hy)) S

/-- The finite sums of `(1 + ‖γ y‖) ^ (-4 n²)` over `γ ∈ Γ` are bounded, uniformly in the point
`y` of the domain. -/
theorem exists_sum_inv_pow_le (Γ : Subgroup D.aut) : ∃ B : ℝ, ∀ y ∈ D.domain, ∀ S : Finset Γ,
    ∑ γ ∈ S, (1 + ‖γ.1 • y‖)⁻¹ ^ (4 * n ^ 2) ≤ B :=
  have ⟨_, _, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  ⟨_, fun _ => sum_inv_pow_le size base⟩

/-- **The convergence estimate.** Let the term `σ s` of a growth scale bound the structure constants
and the base point, and let its bound `σ.dim s` for exponents be at least the rank `n` (`SizeIn`).
Let `‖f x‖ ≤ C (1 + ‖x‖) ^ q` on the domain, and `k ≥ q + 4 n²`. Then for `y` in the domain the
finite sums of the Petersson norms of `f` in weight `k` at the points `γ y`, `γ ∈ Γ`, are at most
`C σ (s + 20) ^ k σ (s + 26)`. -/
theorem sum_peterssonNorm_le_of_norm_le {E : Type} [NormedAddCommGroup E] {f : _ → E} {C : ℝ}
    (size : D.toLieLattice.SizeIn σ s) (base : ‖D.base‖ ≤ σ s) (hk : q + 4 * n ^ 2 ≤ k)
    (growth : ∀ x ∈ D.domain, ‖f x‖ ≤ C * (1 + ‖x‖) ^ q) (hy : y ∈ D.domain) (S : Finset Γ) :
    ∑ γ ∈ S, D.peterssonNorm k f (γ.1 • y) ≤ C * σ (s + 20) ^ k * σ (s + 26) := by
  -- With `w = 1 + ‖x‖` the product `√K w` is bounded, so the norm at `x` is `O(w ^ (-4 n²))`.
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (growth y hy)) (by positivity)
  have term {x} (hx : x ∈ D.domain) :
      D.peterssonNorm k f x ≤ C * σ (s + 20) ^ k * (1 + ‖x‖)⁻¹ ^ (4 * n ^ 2) := by
    grw [peterssonNorm, growth x hx, ← kernelMetric_mul_le size base hx, inv_pow, mul_pow,
      ← pow_le_pow_right₀ (a := 1 + _) (by simp) hk, pow_add]
    exact le_of_eq (by field)
  grw [← sum_inv_pow_le size base hy S, Finset.mul_sum]
  exact Finset.sum_le_sum fun γ _ => term (act_mem_domain γ.1 hy)

/-! ### Poincaré series -/

/-- A function that grows at most like `‖y‖ ^ q` has bounded Petersson norm in the weight `q`,
on each part `S` of the domain. -/
theorem growthLE_le_bounded {S} (subset : S ⊆ D.domain) :
    D.growthLE q ≤ ChartedSet.bounded S D.harishChandraCoord D.kernelMetric q := fun f hf => by
  obtain ⟨C, hC, growth⟩ := exists_nonneg_norm_le_of_mem_growthLE hf
  obtain ⟨b, kernel⟩ := D.exists_kernelMetric_mul_le
  have bound {y} (hy : y ∈ D.domain) : D.peterssonNorm q f y ≤ C * b ^ q := by
    grw [peterssonNorm, growth y hy, ← kernel y hy, mul_assoc, ← mul_pow, mul_comm (1 + _)]
  exact ⟨hf.1.mono subset, _, fun y hy => bound (subset hy)⟩

variable (D) in
/-- The Poincaré series of `f` for `Γ` in weight `k`: the sum of the slashes
`(f ∣ γ)(y) = f(γ y) / j(γ, y) ^ k` over `γ ∈ Γ`. -/
def poincareSeries (Γ : Subgroup D.aut) (k : ℕ) (f : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) :
    ℂ :=
  ∑' γ : Γ, D.slash k (D.realMatrix γ) f y

/-- A Poincaré series transforms under `Γ` with weight `k`. No convergence is needed, as a divergent
sum is zero by convention. -/
theorem hasWeight_poincareSeries : D.HasWeight Γ k (D.poincareSeries Γ k f) := by
  refine fun δ hδ y hy => .trans ?_ ((Equiv.mulRight ⟨δ, hδ⟩).tsum_eq _)
  -- The slash by `δ` permutes the terms, as `(f ∣ γ) ∣ δ = f ∣ (γ δ)`.
  refine tsum_div_const.symm.trans (tsum_congr fun γ => (slash_slash (isRealAut_coe δ) hy).trans ?_)
  simp [realMatrix, Matrix.map_mul_intCast]

/-- A function `f` of weight `r` for `Γ` comes out of a Poincaré series as a factor, since it comes
out of each term. -/
theorem HasWeight.poincareSeries_mul (hf : D.HasWeight Γ r f) (hy : y ∈ D.domain) :
    D.poincareSeries Γ (k + r) (h * f) y = D.poincareSeries Γ k h y * f y := by
  simp [poincareSeries, slash_mul_slash, hf _ (Subtype.prop _) hy, tsum_mul_right]

/-- The term of `γ` in the Poincaré series has at `y` the Petersson norm of `f` at `γ y`. So if
these norms add up to at most `C`, the absolute values of the terms add up to at most
`C / K(y) ^ (k / 2)`. -/
theorem sum_norm_slash_le (hy : y ∈ D.domain) {S : Finset Γ} {C : ℝ}
    (sum_le : ∑ γ ∈ S, D.peterssonNorm k f (γ.1 • y) ≤ C) :
    ∑ γ ∈ S, ‖D.slash k (D.realMatrix γ) f y‖ ≤ C / D.kernelMetric y ^ k := by
  grw [le_div_iff₀ (by positivity [kernelMetric_pos hy]), Finset.sum_mul, ← sum_le]
  exact Finset.sum_le_sum fun γ _ => (peterssonNorm_slash (isRealAut_coe γ.1) hy).le

/-- If the finite sums of the Petersson norms of `f` at the points `γ y` with `γ ∉ A` are at most
`C`, then the Poincaré series minus its terms with `γ ∈ A` has Petersson norm at most `C` at `y`. -/
theorem peterssonNorm_poincareSeries_sub_sum_le (hy : y ∈ D.domain) (A : Finset Γ) {C : ℝ}
    (sum_le : ∀ S : Finset Γ, (∀ γ ∈ S, γ ∉ A) → ∑ γ ∈ S, D.peterssonNorm k f (γ.1 • y) ≤ C) :
    D.peterssonNorm k (D.poincareSeries Γ k f - ∑ δ ∈ A, D.slash k (D.realMatrix δ) f) y ≤ C := by
  refine (le_div_iff₀ (by positivity [kernelMetric_pos hy])).1 ?_
  simpa [poincareSeries] using
    norm_tsum_sub_sum_le A fun S hS => sum_norm_slash_le hy (sum_le S hS)

variable (hk : q + 4 * n ^ 2 ≤ k)
include hk

/-- **Normal convergence.** Let `k ≥ q + 4 n²`. The Petersson norms of a function of growth `q` have
bounded sums over the orbits of `Γ`. -/
theorem exists_sum_peterssonNorm_le (hf : f ∈ D.growthLE q) :
    ∃ C : ℝ, ∀ y ∈ D.domain, ∀ S : Finset Γ, ∑ γ ∈ S, D.peterssonNorm k f (γ.1 • y) ≤ C :=
  have ⟨_, _, growth⟩ := exists_nonneg_norm_le_of_mem_growthLE hf
  have ⟨_, _, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  ⟨_, fun _ => sum_peterssonNorm_le_of_norm_le size base hk growth⟩

/-- The Poincaré series of a holomorphic function of growth `q` in a weight `k ≥ q + 4 n²` is
holomorphic, and its partial derivatives are the sums of those of the terms. -/
theorem isHolomorphic_poincareSeries (hf : f ∈ D.growthLE q) :
    D.IsHolomorphic (D.poincareSeries Γ k f) ∧ ∀ (c : D.Chart) p, ∀ y ∈ D.domain,
      HasSum (fun γ : Γ => c.partialDeriv p (D.slash k (D.realMatrix γ) f) y)
        (c.partialDeriv p (D.poincareSeries Γ k f) y) := by
  obtain ⟨C, sum_le⟩ := exists_sum_peterssonNorm_le hk hf
  have continuous : ContinuousOn (fun y => C / D.kernelMetric y ^ k) D.domain :=
    continuousOn_const.div (continuousOn_kernelMetric.pow k) fun _ hy =>
      pow_ne_zero k (NNReal.coe_pos.2 (kernelMetric_pos hy)).ne'
  obtain ⟨holomorphic, termwise⟩ := ChartedSet.isHolomorphic_tsum
    (fun γ : Γ => hf.1.slash (isRealAut_coe γ.1)) continuous fun y hy S =>
      sum_norm_slash_le hy (sum_le y hy S)
  exact ⟨holomorphic, fun c p y hy => termwise c.toChart _ (c.coord_mem hy) _⟩

/-- **Convergence of Poincaré series.** The Poincaré series of a holomorphic function of growth `q`
in a weight `k ≥ q + 4 n²` is a holomorphic form for `Γ` whose Petersson norm is bounded. -/
theorem poincareSeries_mem_boundedForms (hf : f ∈ D.growthLE q) :
    D.poincareSeries Γ k f ∈ D.boundedForms Γ k := by
  obtain ⟨C, sum_le⟩ := exists_sum_peterssonNorm_le hk hf
  refine ⟨(isHolomorphic_poincareSeries hk hf).1, hasWeight_poincareSeries, C, fun y hy => ?_⟩
  simpa using peterssonNorm_poincareSeries_sub_sum_le hy ∅ fun S _ => sum_le y hy S

/-- Let `G` be holomorphic and of growth `q` on the product of the domain with itself, and let
`k ≥ q + 4 n²`. The value at a fixed point `p` of the Poincaré series of `G(y, ·)` is holomorphic in
`y` and grows at most like `‖y‖ ^ q`. -/
theorem poincareSeries_apply_mem_growthLE (hG : G ∈ (D.prod D).growthLE q) (hp : p ∈ D.domain) :
    (fun y => D.poincareSeries Γ k (G ∘ Fin.append y) p) ∈ D.growthLE q := by
  -- Each term is holomorphic in `y`, and `G(y, x) = O((1 + ‖x‖) ^ q)` with the constant
  -- `C (1 + ‖y‖) ^ q`. The bound for the sum of the terms is proportional to that constant.
  obtain ⟨C, growth⟩ := exists_norm_comp_append_le hG
  obtain ⟨σ, s, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  have holomorphic {x} (hx : x ∈ D.domain) : D.IsHolomorphic fun y => G (Fin.append y x) :=
    ⟨fun hβ => hG.1.analyticOnNhd_comp (.append hβ (isHolomorphicMap_const hx))⟩
  refine tsum_mem_growthLE (C := C * σ (s + 20) ^ k * σ (s + 26) / D.kernelMetric p ^ k)
    (fun γ => ?_) fun y hy S => ?_
  · exact (holomorphic (act_mem_domain γ.1 hp)).mul (ChartedSet.isHolomorphic_const _)
  · have sum_le := sum_peterssonNorm_le_of_norm_le size base hk (growth y hy) hp S
    exact (sum_norm_slash_le hp sum_le).trans_eq (by ring)

/-- **Poincaré series are linear over forms.** Let `h = ∑ F_i t_i` on the domain, where the `t_i`
have the weight `r` and the `F_i` have growth `q`. If `k ≥ q + 4 n²`, this identity holds with `h`
and the `F_i` replaced by their series of the weights `k + r` and `k`. -/
theorem poincareSeries_eq_sum [Fintype ι] {t : ι → (Fin n → ℝ) → ℂ}
    (ht : ∀ i, D.HasWeight Γ r (t i)) (hF : ∀ i, F i ∈ D.growthLE q)
    (eq : ∀ y ∈ D.domain, h y = ∑ i, F i y * t i y) (hy : y ∈ D.domain) :
    D.poincareSeries Γ (k + r) h y = ∑ i, D.poincareSeries Γ k (F i) y * t i y := by
  -- Slash the identity by `γ`, use the invariance of the `t_i`, and add.
  have term (γ : Γ) := calc D.slash (k + r) (D.realMatrix γ) h y
    _ = ∑ i, D.slash (k + r) (D.realMatrix γ) (F i * t i) y := by
        simpa [slash, ← Finset.sum_div] using! congr($(eq _ (act_mem_domain γ.1 hy)) / _)
    _ = ∑ i, D.slash k (D.realMatrix γ) (F i) y * t i y := by simp [slash_mul_slash, ht _ γ γ.2 hy]
  simp only [poincareSeries, ← tsum_mul_right, term]
  refine Summable.tsum_finsetSum fun i _ => .mul_right _ (.of_norm ?_)
  obtain ⟨_, sum_le⟩ := exists_sum_peterssonNorm_le hk (hF i)
  exact summable_of_sum_le (fun _ => norm_nonneg _) fun S => sum_norm_slash_le hy (sum_le y hy S)

/-- Poincaré series of functions of growth `q` are linear, in a weight `k ≥ q + 4 n²`: constants
are forms of weight zero. -/
theorem poincareSeries_sum_smul [Fintype ι] (hF : ∀ i, F i ∈ D.growthLE q) (b : ι → ℂ)
    (hy : y ∈ D.domain) :
    D.poincareSeries Γ k (∑ i, b i • F i) y = ∑ i, b i * D.poincareSeries Γ k (F i) y := by
  simpa [mul_comm] using poincareSeries_eq_sum hk (one_mem_automorphicForms.2.smul <| b ·) hF
    (h := ∑ i, b i • F i) (by simp [mul_comm]) hy

end HermitianDatum
