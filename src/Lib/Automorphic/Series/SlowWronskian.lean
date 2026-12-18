import Lib.Automorphic.Cusp.DecayRate
import Lib.Automorphic.Degree.Basis
import Lib.Automorphic.Degree.Peak
import Lib.Automorphic.Wronskian.Cauchy

/-!
# Wronskians of cusp forms that decay slowly

This file shows that at a high level some Wronskians of cusp forms decay slowly at the cusps. Let
`D` be a Lie algebra on `ℤⁿ` with a hermitian symmetric domain of dimension `N` (`HermitianDatum`).
The *Wronskian* of `N + 1` forms is the determinant of their values and first derivatives, and `|f|`
is the pointwise Petersson norm. Sizes are bounded by the terms `τ s` of a fast growing sequence,
and exponents by those of a slower one, `τ.dim s` (`GrowthScale`).

Main result (`isBelowWronskians`): for a cusp form `g` of weight `k ≥ 8 n² + 8` and each level `M`
above a bound in `n`, `k`, the discriminant and the index of the group of `g`, one has
`|g| ≤ C max |W| ^ (2 k)`, where `W` runs over the Wronskians of a family that contains `g` and
spans the cusp forms of level `M` and weight `k`. Idea: the Poincaré series of `1, z_1, …, z_N`, for
coordinates `z` centred at a point `p` away from the cusps, are bounded and have a Wronskian near
`1` at `p`. A holomorphic function whose norm at `p` is comparable with its supremum cannot decay
fast (`CuspPosition.cartwright`). Used in `Lib.Automorphic.Series.Separation` and
`New.Shimura.SmallForms.WronskianPowers`.

Reference: Tai, in Ash, Mumford, Rapoport, Tai, 1975; Mumford, Hirzebruch's proportionality theorem
in the non-compact case, 1977; as cited in Brunebarbe, arXiv 1606.03972, Remark 1.4(2).
-/

open Matrix Complex Set Filter Metric

namespace HermitianDatum

variable {n k M s : ℕ} {κ : Type} [Fintype κ] {D : HermitianDatum n} {θ : (Fin n → ℝ) → κ → ℂ}
  {Γ Λ : Subgroup D.aut} {τ : GrowthScale} {p y : Fin n → ℝ} (disc : D.DiscrLE τ s)

local notation "𝒲" => Chart.wronskian (fixedChart D)
local notation "N" => dim D

variable (hk : 8 * (n ^ 2 + 1) ≤ k)
include disc hk

section Peak

variable (hM : τ (s + 30) ≤ M)
include hM

/-- **Approximation of bounded functions by cusp forms.** Let the involution `g` take the base point
to a *thick* point, one at which nonzero integral vectors have squared Hodge norm at least
`1 / τ s`, and let `h` be holomorphic with `‖h‖ ≤ 1`. Then some cusp form `f` of weight `k` and
level `M`, of Petersson norm at most `2`, has `‖f ∣ g - h‖ ≤ 1 / τ (s + 10)` at the points whose
Hodge norms agree with that of the base point up to the factor `2`. Here `τ s` also bounds the
discriminant of the Killing form, and `3 ^ n ≤ τ.dim s`; the weight `k ≥ 8 n² + 8` makes the far
terms of the series of `h ∣ g` small, and the level `M ≥ τ (s + 30)` is far above the other
bounds. -/
theorem IsThick.exists_norm_slash_sub_le {g h} (hp : D.IsThick (τ s) (g *ᵥ D.base))
    (hg : D.IsRealAut g) (sq : g * g = 1) (hh : D.IsHolomorphic h)
    (le_one : ∀ x ∈ D.domain, ‖h x‖ ≤ 1) :
    ∃ f ∈ D.boundedForms (D.congruenceSubgroup M) k, (∀ x ∈ D.domain, D.peterssonNorm k f x ≤ 2) ∧
      ∀ x, D.HodgeNormsComparable 2 D.base x → ‖D.slash k g f x - h x‖ ≤ (τ (s + 10) : ℝ)⁻¹ := by
  -- Near the base point absolute values are at most `2 ^ (n k)` times Petersson norms. So take the
  -- radius `r` of the peak so large that the error is at most `δ = ε / 2 ^ (n k)`.
  have n_le := disc.dim_le
  set ε := (τ (s + 10) : ℝ)⁻¹
  let δ := ε / 2 ^ (n * k)
  set r := 2 * (2 ^ n * τ (s + 22) : ℝ) with hr
  have error := calc τ (s + 20) * (1 * (2 / r) ^ k)
    _ = τ (s + 20) * (τ (s + 22) : ℝ)⁻¹ ^ k / 2 ^ (n * k) := by
        simp [hr, pow_mul, mul_pow, div_pow, field]
    _ ≤ δ := by
        grw [pow_le_of_le_one (by positivity) (τ.inv_le_one _) (by omega),
          τ.mul_inv_le_inv (s := s + 10) (by small)]
  have δ_le : δ ≤ 1 := (div_le_self (by positivity) (by bound)).trans (τ.inv_le_one _)
  -- Within `r²` of the peak some cusp form `f` differs from `φ = h ∣ g` by at most `δ`, and
  -- everywhere it is at most `1 + δ`.
  set φ := D.slash k g h
  have two_le : 2 ≤ r := by bound [τ.one_le_cast (s + 22)]
  obtain ⟨f, hf, close : ∀ x, D.HodgeNormsComparable (r ^ 2) (g *ᵥ D.base) x →
      D.peterssonNorm k (f - φ) x ≤ δ, le⟩ := hp.exists_peak disc hg (by simp [sq]) le_one
    (by omega) (by positivity) error hh (M := M) le_rfl (by grw [← hM]; small)
  replace le (x) (hx : x ∈ D.domain) : D.peterssonNorm k f x ≤ 1 + δ :=
    le x hx 1 zero_le_one fun γ _ near ↦ le_one _ (hg.mapsTo near.mem_right)
  refine ⟨f, hf, fun x hx ↦ by linarith [le x hx], fun x near ↦ ?_⟩
  calc _ = ‖D.slash k g (f - φ) x‖ := by rw [slash_sub, slash_slash_self hg sq near.mem_right]
    _ ≤ 2 ^ (n * k) * D.peterssonNorm k (f - φ) (g *ᵥ x) := hg.norm_slash_le near _
    _ ≤ 2 ^ (n * k) * δ := by grw [close _ ((near.mulVec hg).mono (by nlinarith))]
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- **A Wronskian that is large at a given point.** Let `τ s` bound the discriminant of the Killing
form, let `3 ^ n ≤ τ.dim s`, `k ≥ 8 n² + 8` and `M ≥ τ (s + 30)`. Let `p` be *thick*: nonzero
integral vectors have squared Hodge norm at least `1 / τ s` at `p`. Then some `N + 1` cusp forms of
weight `k` for the principal congruence subgroup of level `M`, of Petersson norm at most `2`, have a
Wronskian of Petersson norm at least `1 / 2` at `p`. -/
theorem IsThick.exists_wronskian_peak (hp : D.IsThick (τ s) p) :
    ∃ f : Fin (N + 1) → _, (∀ i, f i ∈ D.boundedForms (D.congruenceSubgroup M) k) ∧
      (∀ i, ∀ y ∈ D.domain, D.peterssonNorm k (f i) y ≤ 2) ∧
        2⁻¹ ≤ D.peterssonNorm (D.wronskianDegree k) (𝒲 f) p := by
  -- Let the involution `g` exchange `p` and the base point. Approximate the functions `h = (1, z)`,
  -- which are at most `1`, by translates `f i ∣ g` of cusp forms.
  obtain ⟨g, hg, sq, rfl⟩ := exists_isRealAut_mulVec_eq base_mem_domain hp.mem
  set c := D.fixedChart
  let h := c.homogeneousCoord
  have holomorphic (i) : D.IsHolomorphic (h i) := (c.homogeneousCoord_mem_growthLE i).1
  have le_one : ∀ i, ∀ x ∈ D.domain, ‖h i x‖ ≤ 1 :=
    Fin.cases (fun _ _ ↦ norm_one.le)
      fun q x hx ↦ (norm_le_pi_norm _ q).trans (norm_fixedChart_coord_le hx)
  -- Near the base point `f i ∣ g` differs from `h i` by at most `1 / τ (s + 10)` (`close`).
  choose f hf le_two close using fun i ↦
    hp.exists_norm_slash_sub_le disc hk hM hg sq (holomorphic i) (le_one i)
  refine ⟨f, hf, le_two, ?_⟩
  -- By Cauchy's estimate on a ball in the chart, their Wronskian `W` is near that of `h`, which is
  -- `1`.
  rw [hg.peterssonNorm_wronskian c (hf · |>.1)]
  set W := wronskianAt (fun i ↦ D.slash k g (f i) ∘ c.point) 0
  suffices ‖W - 1‖ ≤ 2⁻¹ by linarith [norm_one (α := ℂ), norm_le_insert W 1]
  let d := (3 * N + 1 : ℝ)⁻¹
  -- On the ball of radius `d` the `h i` are at most `1`, so the `f i ∣ g` are at most `2`.
  have near {v} (hv : v ∈ ball 0 d) := (hodgeNormsComparable_point_of_mem_ball hv).2
  have h_le (i v) (hv : v ∈ ball 0 d) : ‖h i (c.point v)‖ ≤ 1 := le_one i _ (near hv).mem_right
  have f_le (i v) (hv : v ∈ ball 0 d) : ‖D.slash k g (f i) (c.point v)‖ ≤ 2 := by
    grw [norm_le_insert' _ (h i _), h_le i v hv, close i _ (near hv), Nat.cast_inv_le_one,
      one_add_one_eq_two]
  calc _ = ‖W - wronskianAt (h · ∘ c.point) 0‖ := by
        rw [← c.coord_base, ← c.wronskian_eq_wronskianAt base_mem_domain,
          c.wronskian_homogeneousCoord base_mem_domain]
    _ ≤ (N + 1).factorial * (N + 1) * (2 * (1 + d⁻¹)) ^ N * ((τ (s + 10) : ℝ)⁻¹ * (1 + d⁻¹)) :=
        norm_wronskianAt_sub_le (by positivity) (fun i ↦ ((hf i).1.slash hg).differentiableOn_ball)
          (fun i ↦ (holomorphic i).differentiableOn_ball) f_le
          (fun i v hv ↦ (h_le i v hv).trans one_le_two) fun i v hv ↦ close i _ (near hv)
    _ ≤ 2⁻¹ := by
        -- The other factors depend on the dimension only, so they are far below `τ (s + 10)`.
        rw [inv_inv, add_left_comm, mul_left_comm, inv_mul_le_iff₀ (τ.cast_pos _),
          le_mul_inv_iff₀ two_pos]
        norm_cast
        grw [Nat.factorial_le_pow]
        small [D.dim_le_rank.trans disc.dim_le]

end Peak

variable (hM : τ (s + 80) ≤ M) (k_le : k ≤ τ s)
include hM k_le

/-- **A Wronskian that decays slowly.** Some `N + 1` cusp forms of weight `k` and level
`M ≥ τ (s + 80)` have a Wronskian `W` that is *large* at `y`: `|W|(z) < a.loss |W|(y)` for all
`z` in the domain, in Petersson norms. Here `τ s` bounds the discriminant of the Killing form and
the weight `k ≥ 8 n² + 8`, and `3 ^ n ≤ τ.dim s`. The *cusp position* `a` writes
`y = exp (i ∑ t_j ad N_j) x`, with depths `t_j ≥ 0`, nilpotent `N_j`, and a point `x` at which
nonzero integral vectors have squared Hodge norm at least `1 / X`, `X = τ (s + 30)`; it imitates
`y = x + i t` on the upper half plane. The factor `a.loss = exp (X² + ‖t‖ / X)` is the one lost in
`CuspPosition.cartwright`; it grows slowly in the depths. -/
theorem CuspPosition.exists_isLargeAt_wronskian (a : D.CuspPosition y (τ (s + 30))) :
    ∃ f : Fin (N + 1) → _, (∀ i, f i ∈ D.boundedForms (D.congruenceSubgroup M) k) ∧
      D.IsLargeAt (D.wronskianDegree k) (𝒲 f) y a.loss := by
  -- Some cusp forms `f` have a Wronskian with a peak at the point `p` of Cartwright's theorem.
  have n_le := disc.dim_le
  have dim_le := D.dim_le_rank.trans n_le
  have hy := a.isTranslate.1
  obtain ⟨p, thick, cartwright⟩ := a.cartwright disc
  obtain ⟨f, hf, le_two, peak⟩ := thick.exists_wronskian_peak (disc.mono le_self_add) hk hM
  set w := D.wronskianDegree k with hw
  -- By Cauchy's inequality it is bounded, so it is large at `p`.
  have large : D.IsLargeAt w (𝒲 f) p (2 ^ τ (s + 22)) := fun x hx ↦ by
    grw [← peak, lt_mul_inv_iff₀ two_pos, peterssonNorm_wronskian_le (hf · |>.1) le_two hx]
    norm_cast
    grw [Nat.factorial_le_pow]
    exact Nat.lt_of_add_one_le (by small)
  -- So it is large at some `γ y`. Translate the forms by `γ`.
  obtain ⟨γ, slow : D.IsLargeAt w (𝒲 f) (γ • y) a.loss⟩ :=
    cartwright (wronskian_mem_boundedForms hf).1 (by small) large
  have real := isRealAut_coe γ
  have moved : D.IsLargeAt w (D.slash w (D.realMatrix γ) (𝒲 f)) y _ :=
    (real.isLargeAt_slash_iff hy).2 slow
  refine ⟨_, fun i ↦ slash_mem_boundedForms (hf i) γ, ?_⟩
  -- On the domain, the Wronskian of the translates is the translate of the Wronskian.
  exact moved.congr hy fun _ hx ↦ (D.fixedChart.wronskian_slash (hf · |>.1) real hx).symm

variable (D k θ) in
/-- The member `θ_b` of a family `θ` of forms of weight `k` *decays faster than the Wronskians* `W`
of `N + 1` members of the family, `N` the dimension: there is a `C` with `|θ_b| ≤ C max |W| ^ (2 k)`
on the domain, in pointwise Petersson norms. So if `k > 0`, then where `θ_b ≠ 0` some `N` ratios of
the `θ_i` are local coordinates. On a modular curve it compares orders of vanishing, at the cusps
and at the common zeros of the `W`. It is the hypothesis under which `θ_b` times a power of a cusp
form is integral over the powers `W ^ k` (`IsBelowWronskians.isIntegral`). -/
def IsBelowWronskians (b : κ) : Prop :=
  D.peterssonNorm k (θ · b) =O[𝓟 D.domain]
    (D.peterssonNorm (D.wronskianDegree k) (D.wronskians θ) · ^ (k * 2))

/-- **At a high level the Wronskians bound the cusp forms of low level.** Let the `θ_j` span the
cusp forms of weight `k` for a group `Λ` of level `M`, and let `θ_b` be a cusp form of weight `k`
for a group `Γ`. Then `|θ_b| ≤ C max |W| ^ (2 k)` on the domain, in the Petersson norms, where `W`
runs over the Wronskians of the `θ_j`. The bounds are terms of a fast growing sequence `τ`: the term
`τ s` bounds the discriminant of the Killing form, the weight `k ≥ 8 n² + 8` and the index of `Γ`,
while `M ≥ τ (s + 80)` is far larger. The rank `n` has `3 ^ n ≤ τ.dim s`. -/
theorem isBelowWronskians (deep : Λ ≤ D.congruenceSubgroup M)
    (hθ : D.SpansCuspForms Λ k θ) [Γ.FiniteIndex] (hΓ : Γ.index ≤ τ s) {b : κ}
    (shallow : (θ · b) ∈ D.boundedForms Γ k) :
    D.IsBelowWronskians k θ b := by
  -- It is enough that at each point in a cusp position `c` some combination of the Wronskians of
  -- the `θ_j` is large.
  refine peterssonNorm_isBigO_pow hΓ disc (by omega) shallow (by small) fun c ↦ ?_
  -- The Wronskian of some cusp forms `f` is large there. Expand it in the `θ_j`.
  obtain ⟨f, hf, large⟩ := c.exists_isLargeAt_wronskian disc hk hM k_le
  choose a eq using fun l ↦ hθ.exists_eq_sum (boundedForms_anti deep (hf l))
  have expansion : D.domain.EqOn (𝒲 f) fun x ↦ ∑ J, (∏ l, a l (J l)) * D.wronskians θ x J :=
    fun _ ↦ D.fixedChart.wronskian_eq_sum (hθ.mem_boundedForms · |>.1) eq
  exact ⟨_, large.congr c.isTranslate.1 expansion⟩

end HermitianDatum
