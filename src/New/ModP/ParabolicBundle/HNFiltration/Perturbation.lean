import New.ModP.ParabolicBundle.HNFiltration.Basic

/-!
# Perturbing one parabolic weight

This file compares the inner product of two limit bundle filtrations `ζ`, `ω` on `ℙ¹` with that of
two of their fibres. The two can differ, as `⟪ζ, ω⟫` is read at the generic point: the jumps `1` on
distinct line subbundles of `O²` have the product `0`, even if the lines meet.
`New.Zeta.FixedPrime.Swap` takes for `ζ`, `ω` Frobenius pull-backs of filtrations that interpolate
digit points mod `p`, and places `⟪ζ, ω⟫` between two products of points; this leads to the local
terms of step 7 of the overview.

`K` is an infinite field. Let a weight `y` at `s` lie below the orders of tangency of `ω`, so that
adding `ε` times the fibre `ω(s)` raises the parabolic degree of `ω` by `ε ‖ω‖²`, the most possible
(`HasFullContactBeside`). Then this step gains at least `ε ⟪ω, ζ⟫` on every `ζ`. So for `ζ` of
finite degree the old parabolic degree plus `ε ⟪ω, ζ⟫` is at most the product of `ζ` with the new
Harder–Narasimhan filtration (`exists_add_le_inner`). Main results:

* If the weights cancel before the step, and `ω` has finite degree and parabolic degree zero, the
  Harder–Narasimhan filtration becomes `ε ω`. It is a Lipschitz function of the weights, so
  `⟪ω(s), ζ(s)⟫ ≤ ⟪ω, ζ⟫` if `ζ` satisfies the same hypotheses as `ω` (`inner_fibre_le_inner`).
* Let the weights be multiples `τ v • y` of one point, let `ζ` have finite degree and parabolic
  degree at least `(∑ τ v) ⟪ζ(s'), y⟫`, and let the product with `ζ(s')` be additive on `ω(s)` and
  `y`. Then the step gains at most `ε ⟪ζ(s'), ω(s)⟫` on `ζ`; so `⟪ζ, ω⟫ ≤ ⟪ζ(s'), ω(s)⟫`
  (`inner_le_inner_fibre`).
-/

open RankModule CatZeroCone Function
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle.LimitBundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {ω ζ : LimitBundleFiltration X} {s s' : OnePoint K} {y : X}
  {ι : Type} [Fintype ι] {z : ι → X}

variable (ω s y) in
/-- The filtration `ω` has *full contact at `s` beside the weight `y`*: adding a small multiple
`ε u` of the fibre `u = ω(s)` to `y` gives the local parabolic degree `⟪u, y⟫ + ε ‖ω‖²`, the most
that Cauchy–Schwarz allows. Example: in `O²` let `ω` be the limit of the jumps `1` on the line
subbundles spanned by `e₁ + T ^ m_k e₂`, where `m_k / q_k → μ > 0` for the scales `q_k` of `X`, and
let `y` be the jump `τ` on the line of `e₁`, the fibre at `0`. The weight `τ + ε` at `0` gains
`min (τ + ε) μ / 2`, so the property holds if `τ` is below the order of tangency `μ`. -/
def HasFullContactBeside : Prop := ∃ ε : ℝ≥0, 0 < ε ∧
  ⟪ω.fibre s, y⟫ + ε * ‖ω‖ ^ 2 ≤ localParabolicDegree s (ε • ω.fibre s ∔ y) ω

/-! ### Pull-back by Frobenius -/

section Frobenius

open RationalMap

variable {p j : ℕ} [Fact p.Prime] [CharP K p]

local notation "φ" => RationalMap.pow K (p ^ j)
local notation "q" => (p : ℝ≥0) ^ j

/-- Pull back by `s ↦ s ^ q`, `q = p ^ j`, and put the weights `q z` at the preimages of the marked
points. This map is totally ramified, so for `ω` of finite degree the parabolic degree is at least
`q` times that of `ω`. -/
theorem HasFiniteDegree.mul_parabolicDegree_le_pullback_pow (finite : ω.HasFiniteDegree)
    {ν ν' : ι ↪ OnePoint K} (root : ∀ v, (ν' v).map (· ^ p ^ j) = ν v) :
    q * parabolicDegree ν z ω ≤ parabolicDegree ν' (q • z ·) (ω.pullback φ) := by
  convert finite.sum_sub_le_parabolicDegree_pullback z
    (le_multiplicity_pow_char <| root ·) <;> simp [parabolicDegree, mul_sub, Finset.mul_sum]

/-- Let `q = p ^ j`, with `p` the characteristic of `K`, and let `φ` be the map `s ↦ s ^ q` of `ℙ¹`.
If `ω` has full contact at `s` beside `y`, its pull-back by `φ` has full contact at the `q`-th root
`s'` of `s` beside `q y`, as this pull-back multiplies orders of tangency by `q`. -/
theorem HasFullContactBeside.pullback_pow (h : ω.HasFullContactBeside s y)
    (root : s'.map (· ^ p ^ j) = s) : (ω.pullback φ).HasFullContactBeside s' (q • y) := by
  -- The fibre and the norm do not change; multiply the inequality by `q`.
  obtain ⟨ε, pos, full⟩ := h
  refine ⟨q * ε, by positivity [(Fact.out : p.Prime).pos], ?_⟩
  rw [fibre_pullback, RationalMap.pow_apply, root, norm_pullback, mul_smul, ← smul_coneAdd]
  calc _ = q * (⟪ω.fibre s, y⟫ + ε * ‖ω‖ ^ 2) := by
        simp [CatZeroCone.inner_smul_right, mul_add, mul_assoc]
    _ ≤ q * localParabolicDegree s (ε • ω.fibre s ∔ y) ω := by grw [full]
    _ ≤ _ := mod_cast mul_localParabolicDegree_le_pullback _ _ ω (le_multiplicity_pow_char root)

end Frobenius

/-! ### Perturbing one weight

Put weights `z v` at points `ν v`, add `x` to the weight `z i`, and let `H x` be the
Harder–Narasimhan filtration. -/

namespace HasFullContactBeside

variable [DecidableEq ι] {ν : ι ↪ OnePoint K} {i : ι}

local notation "H" x:max => hnFiltration ν (update z i (x ∔ z i))

/-- **The gain of one step**, from which both bounds below follow. Let `ω` have full contact at
`ν i` beside `z i` (`HasFullContactBeside`), with the fibre `u`. For some `ε > 0` and every `ζ` of
finite degree, the parabolic degree of `ζ` for the weights `z` plus `ε ⟪ω, ζ⟫` is at most the
product of `ζ` with `H (ε u)`, the Harder–Narasimhan filtration after `ε u` is added to `z i`. -/
theorem exists_add_le_inner (h : ω.HasFullContactBeside (ν i) (z i)) : ∃ ε : ℝ≥0, 0 < ε ∧
    ∀ {ζ : LimitBundleFiltration X}, ζ.HasFiniteDegree →
      parabolicDegree ν z ζ + ε * ⟪ω, ζ⟫ ≤ ⟪ζ, H (ε • ω.fibre (ν i))⟫ := by
  -- The step from `z i` to `w` gains on `ω` the most that a step of its length allows.
  obtain ⟨ε, pos, full⟩ := h
  set w := ε • ω.fibre (ν i) ∔ z i
  have near := calc ∑ v, dist (update z i w v) (z v)
    _ = dist w (z i) := by rw [Fintype.sum_eq_single i] <;> simp +contextual
    _ ≤ ε * ‖ω‖ := by grw [dist_coneAdd_self, CatZeroCone.norm_smul, norm_fibre_le]
  have rises := calc ε * ‖ω‖ ^ 2
    _ ≤ localParabolicDegree (ν i) w ω - localParabolicDegree (ν i) (z i) ω := by
        grw [← full, localParabolicDegree_le_inner_fibre, add_sub_cancel_left]
    _ = parabolicDegree ν (update z i w) ω - parabolicDegree ν z ω := by
        rw [parabolicDegree, parabolicDegree, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
          Fintype.sum_eq_single i] <;> simp +contextual
  exact ⟨ε, pos, parabolicDegree_add_mul_inner_le near rises⟩

/-- **Lower bound for the product.** Let the Harder–Narasimhan filtration of the weights `z` be zero
(semistable of slope zero). Let `ω` and `ζ` have finite degree, parabolic degree at least zero, the
most possible, and full contact at `ν i` beside `z i`. Then the product of their fibres at `ν i` is
at most `⟪ω, ζ⟫`: subbundles of the largest slope do not meet more at `ν i` than at the generic
point. -/
theorem inner_fibre_le_inner (h : ω.HasFullContactBeside (ν i) (z i))
    (h' : ζ.HasFullContactBeside (ν i) (z i)) (balanced : hnFiltration ν z = 0)
    (finite : ω.HasFiniteDegree) (finite' : ζ.HasFiniteDegree) (tight : 0 ≤ parabolicDegree ν z ω)
    (tight' : 0 ≤ parabolicDegree ν z ζ) : ⟪ω.fibre (ν i), ζ.fibre (ν i)⟫ ≤ ⟪ω, ζ⟫ := by
  -- The map `H` is `1`-Lipschitz and fixes `0`.
  have lipschitz (x x') : dist (H x) (H x') ≤ dist x x' := by
    grw [dist_hnFiltration_le, ← dist_coneAdd_right_le x x' (z i), Fintype.sum_eq_single i] <;>
      simp +contextual
  -- It takes the fibre of a multiple of `ω` to this multiple, being no longer and pairing fully.
  have recovers {ξ : LimitBundleFiltration X} (full : ξ.HasFullContactBeside (ν i) (z i))
      (finite : ξ.HasFiniteDegree) (tight : 0 ≤ parabolicDegree ν z ξ) :
      ∃ ε : ℝ≥0, 0 < ε ∧ H (ε • ξ.fibre (ν i)) = ε • ξ := by
    obtain ⟨ε, pos, gain⟩ := full.exists_add_le_inner
    have short : dist (H (ε • ξ.fibre (ν i))) 0 ≤ ε * ‖ξ‖ := by
      grw [← norm_fibre_le ξ (ν i), ← CatZeroCone.norm_smul]
      simpa [balanced, norm_def] using lipschitz _ 0
    have pairs : ⟪ξ, 0⟫ + ε * ‖ξ‖ ^ 2 ≤ ⟪ξ, H (ε • ξ.fibre (ν i))⟫ := by
      grw [← gain finite, ← tight, inner_self, CatZeroCone.inner_zero_right]
    exact ⟨ε, pos, (eq_coneAdd_smul_of_dist_le short pairs).trans (zero_coneAdd _)⟩
  obtain ⟨ε, pos, eq⟩ := recovers h finite tight
  obtain ⟨ε', pos', eq'⟩ := recovers h' finite' tight'
  -- So the multiples are no farther apart than their fibres, and they are no shorter.
  have closer : dist (ε • ω) (ε' • ζ) ≤ dist (ε • ω.fibre (ν i)) (ε' • ζ.fibre (ν i)) := by
    grw [← eq, ← eq', lipschitz]
  have products : ⟪ε • ω.fibre (ν i), ε' • ζ.fibre (ν i)⟫ ≤ ⟪ε • ω, ε' • ζ⟫ := by
    grw [inner_def, ← closer, ← fibre_smul, ← fibre_smul, norm_fibre_le, norm_fibre_le, inner_def]
    all_goals exact CatZeroCone.norm_nonneg _
  simpa [inner_smul_smul, pos, pos'] using products

/-- **Upper bound for the product.** Let the weights be multiples `τ v • y` of one point. Let `ω`
have full contact at `ν i` beside `τ i • y`, with the fibre `u`. Let `u'` be a fibre of `ζ` with
`⟪u', u ∔ y⟫ = ⟪u', u⟫ + ⟪u', y⟫` (`Splits`), and let `ζ` have finite degree and parabolic degree at
least `(∑ τ v) ⟪u', y⟫`, the most possible. Then `⟪ζ, ω⟫ ≤ ⟪u', u⟫`. In use `τ i` lies below the
orders of tangency of `ω` to `y` at `ν i`, and each `τ v` at or above those of `ζ` at `ν v`, which
add up to the degree of `ζ`. -/
theorem inner_le_inner_fibre {τ : ι → ℝ≥0} (h : ω.HasFullContactBeside (ν i) (τ i • y))
    (finite : ζ.HasFiniteDegree)
    (tight : (∑ v, τ v) * ⟪ζ.fibre s, y⟫ ≤ parabolicDegree ν (τ · • y) ζ)
    (splits : Splits (ω.fibre (ν i)) y (ζ.fibre s)) : ⟪ζ, ω⟫ ≤ ⟪ζ.fibre s, ω.fibre (ν i)⟫ := by
  -- After `ε u` is added the weights are combinations of `u` and `y`, so their filtration is
  -- constant.
  obtain ⟨ε, pos, gain⟩ := h.exists_add_le_inner (z := (τ · • y))
  set u := ω.fibre (ν i)
  set T := ∑ v, τ v
  have constant : hnFiltration ν (update (τ · • y) i (ε • u ∔ τ i • y)) =
      const (ε • u ∔ T • y) := by
    convert hnFiltration_smul_coneAdd_smul ν (Pi.single i ε) τ u y with v
    · obtain rfl | ne := eq_or_ne v i <;> simp [*]
    · simp
  -- Bound the product of `ζ` with this constant from below by `gain`, and from above on the fibre.
  have scaled := calc T * ⟪ζ.fibre s, y⟫ + ε * ⟪ω, ζ⟫
    _ ≤ parabolicDegree ν (τ · • y) ζ + ε * ⟪ω, ζ⟫ := by grw [tight]
    _ ≤ ⟪ζ, const (ε • u ∔ T • y)⟫ := constant ▸ gain finite
    _ ≤ ⟪ζ.fibre s, ε • u ∔ T • y⟫ := inner_const_le_inner_fibre ..
    _ = ⟪ζ.fibre s, ε • u⟫ + ⟪ζ.fibre s, T • y⟫ := splits.smul_pair ε T
  -- Cancel the terms with `T`, and divide by `ε`.
  simpa [CatZeroCone.inner_smul_right, inner_comm _ ζ, add_comm, pos] using scaled

end HasFullContactBeside

end ParabolicBundle.LimitBundleFiltration
