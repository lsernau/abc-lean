import Lib.Automorphic.Model
import Lib.Automorphic.Series.Petersson
import Lib.Automorphic.Series.Separation

/-!
# Cusp forms of large weight `k` locally generate the forms of weight `k j`

This file gives the bound for the weight in the Baily–Borel embedding theorem. Let `X` be a
hermitian symmetric domain of dimension `N` in a Lie algebra with a lattice of rank `n`, and `Γ` an
arithmetic group inside the principal congruence subgroup of level three. *Cusp form* means a
holomorphic form of bounded Petersson norm (`boundedForms`); let `z` span those of weight `k`.
A *boundary form* (`IsBoundaryForm`) is a cusp form `β` of weight `k` and level three that decays
like `|z| ^ 2` and serves as a denominator: forms of weight `k j` of any level are polynomials in
cusp forms of weight `k` over a power of `β`.

Main result (`IsLargeWeight.of_discrLE`): if `k` exceeds a bound in `n` and the discriminant of
the Killing form, then the boundary forms have no common zero. So `z` embeds `Γ \ X` in projective
space (`BailyBorel.Embedding`). Idea: let `W` be the Wronskian (the determinant of values and
first derivatives) of `N + 1` forms of small weight. A Poincaré series writes `W = ∑ v_i z_i` with
holomorphic `v_i` of slow growth. Every cusp form is a Poincaré series `P h` (`Series.Petersson`),
and `W P h = ∑ P (h v_i) z_i` with series of lower weight. By induction the products of `W ^ 2` with
cusp forms are boundary forms (`isBoundaryForm_wronskian_sq_mul`). Used in
`Lib.Automorphic.BailyBorel.Embedding`.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10 (as in Milne, Shimura varieties and moduli, 2011, Thm 4.2).
-/

open Matrix Set

namespace HermitianDatum

variable {n k w q : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {κ : Type}
  [Fintype κ] {z : (Fin n → ℝ) → κ → ℂ} {y : Fin n → ℝ} {t : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ}
  {W : (Fin n → ℝ) → ℂ}

/-- Let `t` be forms for a group of level three, and `G(y, x)` their Bezoutian, a divided difference
that is the Wronskian at `x = y` and zero at the other points of the orbit of `y`. At `y` the
Poincaré series of `G(y, ·)` equals the Wronskian. -/
theorem Chart.poincareSeries_bezoutian (c : D.Chart) (three : Γ ≤ D.congruenceSubgroup 3)
    (ht : ∀ i, t i ∈ D.automorphicForms Γ w) (hy : y ∈ D.domain) :
    D.poincareSeries Γ k (c.bezoutian t y) y = c.wronskian t y := by
  refine (poincareSeries_eq_of_forall_eq_zero (fun γ ne => ?_) hy).trans c.bezoutian_self
  exact c.bezoutian_eq_zero (ht · |>.1.1) hy (act_mem_domain γ.1 hy) (act_ne_of_ne_one three hy ne)
    fun i => (ht i).2.apply_act γ.2 hy

section

variable [Γ.FiniteIndex] (hz : ∀ i, (z · i) ∈ D.boundedForms Γ k) (hW : D.HasWeight Γ w W)
  {v : κ → D.growthLE q} (eq : ∀ y ∈ D.domain, W y = ∑ i, (v i).1 y * z y i)
include hz hW eq

/-- **Generation.** Let `W = ∑ v_i z_i` have the weight `w = k - d`, with cusp forms `z_i` of weight
`k` and holomorphic `v_i = O((1 + ‖y‖) ^ q)`, where `k ≥ q + 4 n² + 2` so that the Poincaré series
converge. If `φ` is a cusp form of weight `k + r d`, then `W ^ r φ` is a homogeneous polynomial of
degree `r + 1` in cusp forms of weight `k`. -/
theorem restrict_pow_mul_mem_pow (hk : q + 4 * n ^ 2 + 2 ≤ k) {d}
    (weight : w + d = k) (r : ℕ)
    {φ} (hφ : φ ∈ D.boundedForms Γ (k + r * d)) :
    D.restrict (W ^ r * φ) ∈ D.cuspFormSpace Γ k ^ (r + 1) := by
  induction r generalizing φ with
  | zero => simpa using! Submodule.mem_map_of_mem hφ
  | succ r ih =>
    -- Write `φ` as the series of `h`. Then `W φ = ∑ φ_i z_i` with the series `φ_i` of the `h v_i`,
    -- whose weight is lower by `d`.
    obtain ⟨h, hh, φ_eq⟩ := exists_eqOn_poincareSeries (by omega) hφ
    have mem (i) := SetLike.mul_mem_graded hh (v i).2
    have large : 0 + q + 4 * n ^ 2 ≤ k + r * d := by omega
    have division : D.restrict (W * φ) =
        ∑ i, D.restrict (D.poincareSeries Γ (k + r * d) (h * v i)) * D.restrict (z · i) := by
      ext ⟨y, hy⟩
      calc W y * φ y = D.poincareSeries Γ (k + r * d + k) (h * W) y := by
            rw [φ_eq hy, mul_comm, ← hW.poincareSeries_mul hy]
            congr 1
            lia
        _ = _ := by
            simpa [restrict] using poincareSeries_eq_sum large (hz · |>.2.1) mem
              (fun x hx => by simp [eq x hx, Finset.mul_sum, mul_assoc]) hy
    rw [pow_succ W, mul_assoc, map_mul, division, Finset.mul_sum, pow_succ]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← map_mul]
    exact Submodule.mul_mem_mul (ih (poincareSeries_mem_boundedForms large (mem i)))
      ⟨_, hz i, rfl⟩

/-- **Fast decay.** Let the function `W` of weight `w` be `∑ v_i z_i`, with cusp forms `z_i` of
weight `k` and coefficients `v_i` of polynomial growth. Let `ρ` be a cusp form of positive weight;
its decay outweighs the growth of the `v_i`. Then the Petersson norm of `W ^ 2 ρ` is at most a
constant times the square of the largest Petersson norm of the `z_i`. -/
theorem isBigO_sq_mul {l ρ} (hρ : ρ ∈ D.boundedForms Γ l) (pos : 0 < l) :
    D.peterssonNorm (w * 2 + l) (W ^ 2 * ρ) =O[.principal D.domain]
      (D.peterssonNorm k z · ^ 2) := by
  -- The invariant ratio `|W| / |z|` is at most `u(γ y)`, where `u` has polynomial growth. For some
  -- `γ` the decay of the cusp form `ρ` outweighs this growth.
  obtain ⟨A, A_pos, kernel⟩ := D.exists_one_le_mul_kernelMetric
  let u (x) := (∑ i, ‖(v i).1 x‖) * (A * (1 + ‖x‖) ^ n) ^ k
  have growth : IsPolyBounded (.principal D.domain) (u · ^ 2) id := by
    have moderate (i) := (mem_moderateGrowth_of_mem_growthLE (v i).2).2
    have norm : IsPolyBounded (.principal D.domain) (‖·‖) id := isPolyBounded_self.norm
    fun_prop
  obtain ⟨B, bound⟩ : ∃ B, ∀ y ∈ D.domain, ∃ γ ∈ Γ, D.peterssonNorm l ρ y * ‖u (γ • y) ^ 2‖ ≤ B :=
    exists_peterssonNorm_mul_le hρ pos growth
  refine .of_bound B fun y hy => ?_
  obtain ⟨γ, hγ, le_B⟩ := bound y hy
  have hx := act_mem_domain γ hy
  set x := γ • y
  set Z := D.peterssonNorm k z y
  have z_le (i) : ‖z x i‖ ≤ (A * (1 + ‖x‖) ^ n) ^ k * Z := by
    grw [norm_le_pow_mul_peterssonNorm (f := (z · i)) (kernel x hx),
      (hz i).2.1.peterssonNorm_act hγ hy, peterssonNorm, norm_le_pi_norm (z y) i,
      ← peterssonNorm]
  have W_le : D.peterssonNorm w W y ≤ u x * Z := by
    grw [← hW.peterssonNorm_act hγ hy, peterssonNorm_le_norm hx, eq x hx, norm_sum_le]
    simp only [u, Finset.sum_mul, norm_mul, mul_assoc]
    gcongr with i
    exact z_le i
  calc _ = D.peterssonNorm w W y ^ 2 * D.peterssonNorm l ρ y := by
        rw [Real.norm_of_nonneg peterssonNorm_nonneg, peterssonNorm_mul, peterssonNorm_pow]
    _ ≤ (u x * Z) ^ 2 * D.peterssonNorm l ρ y := by gcongr <;> exact peterssonNorm_nonneg
    _ = D.peterssonNorm l ρ y * ‖u x ^ 2‖ * ‖Z ^ 2‖ := by
        simp only [Real.norm_of_nonneg (sq_nonneg _)]
        ring
    _ ≤ _ := by grw [le_B]

end

/-- **Division.** Let `W` be the Wronskian of `N + 1` forms of weight `w` for a group `Γ` of level
three, with `N` the dimension of the domain. Let `k ≥ q + 4 n²`, where `q = (N + 1) (3 n w + 1)` is
the exponent of growth of the Bezoutian. Then `W = ∑ v_i z_i` with cusp forms `z_i` of weight `k`
for `Γ` and holomorphic `v_i = O((1 + ‖y‖) ^ q)`. -/
theorem exists_wronskian_eq_sum [Γ.FiniteIndex] (three : Γ ≤ D.congruenceSubgroup 3)
    (hk : (D.dim + 1) * (3 * n * w + 1) + 4 * n ^ 2 ≤ k) (ht : ∀ i, t i ∈ D.automorphicForms Γ w) :
    ∃ r, ∃ z : _ → Fin r → ℂ, (∀ i, (z · i) ∈ D.boundedForms Γ k) ∧
      ∃ v : Fin r → D.growthLE ((D.dim + 1) * (3 * n * w + 1)), ∀ y ∈ D.domain,
        D.fixedChart.wronskian t y = ∑ i, (v i).1 y * z y i := by
  -- For each `y` the series of the Bezoutian `G(y, ·)` is a cusp form with the value `W(y)` at `y`.
  -- Its coordinates in a Lagrange basis `ℓ` are its scaled values at the nodes, and each value is
  -- holomorphic in `y` and has the right growth.
  let G (p) := D.fixedChart.bezoutian t (p ∘ Fin.castAdd n) (p ∘ Fin.natAdd n)
  have growth (i) := automorphicForms_le_growthLE w (ht i)
  have hG : G ∈ (D.prod D).growthLE _ := D.fixedChart.bezoutian_mem growth
  obtain ⟨r, p, ℓ, nodes⟩ := exists_isLagrangeBasis Γ k
  let value (j) : D.growthLE _ :=
    ⟨_, poincareSeries_apply_mem_growthLE (Γ := Γ) hk hG (nodes.mem_domain j)⟩
  refine ⟨r, _, nodes.mem_boundedForms, fun j ↦ (D.kernelMetric (p j) ^ k : ℂ) • value j,
    fun y hy ↦ ?_⟩
  have cusp : D.poincareSeries Γ k (D.fixedChart.bezoutian t y) ∈ D.boundedForms Γ k :=
    poincareSeries_mem_boundedForms hk (D.fixedChart.bezoutian_apply_mem growth hy)
  rw [← D.fixedChart.poincareSeries_bezoutian three ht hy, nodes.eq_sum cusp hy]
  simp [value, G, Function.comp_def, -Fin.natAdd_eq_addNat, mul_comm]

/-- **Boundary forms.** Let `W` be the Wronskian of `N + 1` cusp forms of level three and weight
`w`, with `N` the dimension of the domain, and let `ρ` be a cusp form of level three and positive
weight such that `β = W ^ 2 ρ` has a weight `k ≥ (N + 1) (3 n w + 1) + 4 n² + 2`. Then `β` is a
boundary form. So `|β| ≤ C |z| ^ 2` in the Petersson norms for some cusp forms `z` of weight `k`,
and for each form `f` of weight `k j` for an arithmetic group of level three the product
`β ^ (j + 1) f` is a polynomial in cusp forms of weight `k`. -/
theorem isBoundaryForm_wronskian_sq_mul (hk : (D.dim + 1) * (3 * n * w + 1) + 4 * n ^ 2 + 2 ≤ k)
    (ht : ∀ i, t i ∈ D.boundedForms (D.congruenceSubgroup 3) w) {l ρ}
    (hρ : ρ ∈ D.boundedForms (D.congruenceSubgroup 3) l) (pos : 0 < l)
    (weight : D.wronskianDegree w * 2 + l = k) :
    D.IsBoundaryForm k (D.fixedChart.wronskian t ^ 2 * ρ) := by
  have hW := wronskian_mem_boundedForms ht
  set e := D.wronskianDegree w
  subst weight
  have square := pow_mem_boundedForms hW 2
  -- Divide `W` by cusp forms `z`. The decay of `ρ` outweighs the growth of the coefficients.
  obtain ⟨_, z, hz, v, eq⟩ :=
    exists_wronskian_eq_sum le_rfl (le_self_add.trans hk) (boundedForms_le_automorphicForms <| ht ·)
  refine ⟨mul_mem_boundedForms square hρ, ⟨_, z, hz, isBigO_sq_mul hz hW.2.1 eq hρ pos⟩,
    fun Λ le _ j f hf => ?_⟩
  -- The `z_i` are cusp forms for `Λ` too. The product is `W ^ (2 j)` times the cusp form `φ`.
  set W := D.fixedChart.wronskian t
  let φ := f * (W ^ 2 * ρ ^ (j + 1))
  have cusp : φ ∈ D.boundedForms Λ (e * 2 + l + 2 * j * (e + l)) := by
    convert mul_mem_boundedForms_of_mem_automorphicForms hf (boundedForms_anti le <|
      mul_mem_boundedForms square (pow_mem_boundedForms hρ (j + 1))) (by positivity) using 2
    ring
  rw [show (W ^ 2 * ρ) ^ (j + 1) * f = W ^ (2 * j) * φ by ring]
  exact restrict_pow_mul_mem_pow (boundedForms_anti le <| hz ·) (boundedForms_anti le hW).2.1 eq hk
    (by ring) _ cusp

/-- **An effective bound for large weights.** Above a bound for the weight `k`, at each point some
boundary form is not zero: a cusp form whose powers turn the forms of each weight `k j` into
polynomials in cusp forms of weight `k` (`IsBoundaryForm`). The bound is `k ≥ τ (s + 300)`, where
the term `τ s` of a fast growing sequence bounds the determinant of the Killing form, and the term
`τ.dim s` of a slower one bounds `3 ^ n`, `n` the rank. The number `300` is crude: it leaves room
above the weight `τ (s + 200)` of the forms in the Wronskian. -/
theorem IsLargeWeight.of_discrLE {τ : GrowthScale} {s : ℕ} (disc : D.DiscrLE τ s)
    (large : τ (s + 300) ≤ k) : D.IsLargeWeight k where
  le_weight := large.trans' (by small [disc.dim_le])
  exists_isBoundaryForm y hy := by
    -- Take a Wronskian `W` of forms of weight `w` and a cusp form `ρ` of the weight `w + l` that is
    -- left, of level three and nonzero at `y`. Then `W ^ 2 ρ` serves.
    have n_le := disc.dim_le
    have dim_le := D.dim_le_rank.trans n_le
    obtain ⟨t, ht, W_ne⟩ := D.fixedChart.exists_wronskian_ne_zero disc le_rfl le_rfl hy
    set w := τ (s + 200) with hw
    obtain ⟨l, rfl⟩ : ∃ l, k = D.wronskianDegree w * 2 + w + l :=
      exists_add_of_le (large.trans' (by small))
    obtain ⟨ρ, hρ, ρ_ne, -⟩ := exists_mem_boundedForms_ne_zero disc le_rfl (w.le_add_right l) hy hy
    have pos : 0 < w + l := (τ.one_le _).trans le_self_add
    exact ⟨_, isBoundaryForm_wronskian_sq_mul (large.trans' (by small)) ht hρ pos
      (add_assoc ..).symm, mul_ne_zero (pow_ne_zero 2 W_ne) ρ_ne⟩

end HermitianDatum

