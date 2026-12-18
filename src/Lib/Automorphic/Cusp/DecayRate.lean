import Lib.Automorphic.Degree.Basis
import Lib.Complex.Holomorphic.Cartwright
import Lib.Hermitian.Datum.Faithful

/-!
# Rates of decay at a cusp

This file bounds from above and from below the rate of decay at a cusp of a hermitian symmetric
domain. Let `D` be a Lie algebra on `ℤⁿ` with such a domain (`HermitianDatum`), and `|f|` the
pointwise Petersson norm of a holomorphic function of weight `k`. A *cusp position* writes a point
as `y = exp (i ∑ t_j ad N_j) x`, with commuting nilpotent integral vectors `N_j`, *depths* `t_j ≥ 0`
and `x` *thick*: no nonzero integral vector is short at `x`, so `x` is far from the cusps. The `N_j`
have Hodge norm at most one at `x`. On the
upper half plane `y = x + i t`. Effective bounds are terms `τ s` of a rapidly increasing sequence
(`GrowthScale`), and `X = τ (s + 30)` bounds the thickness of `x` if `τ s` bounds the data.

Main result (`CuspPosition.cartwright`): for each `y` there is a thick point `p` such that, if
`|f|(p)` is comparable with `sup |f|` and `k` is far below `X`, then
`sup |f| ≤ exp (X² + ‖t‖ / X) |f|(γ y)` for some integral automorphism `γ`. Take for `p` the point
of depths `min (t_j, X³)`, and apply Cartwright's theorem on a product of half planes: a bounded
holomorphic function that is `O(exp (-T / X))` on translates of `2ℤ` at heights up to `T` is
`O(exp (-h / X))` when these heights are cut off at `h`, for `X ≤ h ≤ T`.
A cusp form for a group of index far below `X` decays much faster than `exp (-‖t‖ / X)`. So it
is bounded by high powers of any family that decays more slowly
(`peterssonNorm_isBigO_pow`), and it comes near its supremum only at small depths
(`IsLargeAt.norm_depth_le`). Used in `Series.SlowWronskian` and `Degree.HeckeContraction`.

Reference: Cartwright, 1936, as Theorem 1 of Blank, Ulanovskii, On Cartwright's theorem, 2016; for
the decay of cusp forms, Borel, Automorphic forms on reductive groups, 2007, Theorem 7.9 of the
preprint.
-/

open Matrix Complex Set Filter Asymptotics

namespace HermitianDatum

variable {n b k s : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {τ : GrowthScale}
  {f : (Fin n → ℝ) → ℂ} {y : Fin n → ℝ}

/-- The factor `exp (b² + ‖t‖ / b)` that is lost in Cartwright's theorem at a point
`y = exp (i ∑ t_j ad N_j) x`, where the depths `t_j` measure how far `y` lies towards the cusp and
`b` is the bound for the thickness of `x`. In `CuspPosition.cartwright` it bounds the ratio of the
supremum of `|f|` to its value at an integral translate of `y`. For large `b` it grows slowly in the
depths. -/
noncomputable abbrev CuspPosition.loss (c : D.CuspPosition y b) : ℝ :=
  Real.exp (b ^ 2 + ‖c.depth‖ / b)

/-- **Cartwright's theorem at a cusp.** If a function comes near its supremum at a suitable point
far from the cusps, then at some integral translate of a point of depth `t` it is still at least
`exp (-X² - ‖t‖ / X)` times its supremum. Precisely, let the rank and the discriminant of `D` be
small at level `s` (`DiscrLE`) of a rapidly increasing sequence `τ` of bounds. Let `c` write `y =
exp (i ∑ t_j ad N_j) x`, where nonzero integral vectors have squared Hodge norm at least `1 / X` at
`x`, with `X = τ (s + 30)`, and the `N_j` are bounded at `x` (`CuspPosition`).
There is a point `p`, where this norm is at least `1 / τ (s + 50)`, with
the following property. Let `f` be holomorphic, and let `l = τ (s + 22)` bound its weight `k`. If
its Petersson norm has `|f| < 2 ^ l |f|(p)` on the domain, then `|f| < exp (X² + ‖t‖ / X) |f|(γ y)`
for some integral automorphism `γ`. The offsets leave room for the estimates and are not optimised.
-/
theorem CuspPosition.cartwright (disc : D.DiscrLE τ s) (c : D.CuspPosition y (τ (s + 30))) :
    ∃ p, D.IsThick (τ (s + 50)) p ∧ ∀ {k f}, D.IsHolomorphic f → k ≤ τ (s + 22) →
      D.IsLargeAt k f p (2 ^ τ (s + 22)) → ∃ γ : D.aut, D.IsLargeAt k f (γ • y) c.loss := by
  -- Take for `p` the point with the depths `d_j = min (t_j, X³)`, and let `c'` be its position. If
  -- `f` were tiny at all `γ y`, Cartwright's theorem in the chart of the cusp would make it so
  -- small at `p` that `|f|(p) < |f|(p)`.
  have hx := c.isThick.mem
  set X := (τ (s + 30) : ℝ) with hX
  have large : 12 ≤ X := by small
  let d (j) := min (X ^ 3) (c.depth j)
  have nonneg (j) : 0 ≤ d j := le_min (by positivity) (c.depth_nonneg j)
  have d_le : ‖d‖ ≤ X ^ 3 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    (abs_of_nonneg (nonneg j)).trans_le (min_le_left ..)
  obtain ⟨p, hp⟩ := c.exists_isTranslate (fun j => I * d j) (by simpa using nonneg) c.x hx
  let c' : D.CuspPosition p _ := { c with
    depth := d, depth_nonneg := nonneg, isTranslate := hp }
  have le_cube : X ≤ X ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have near : D.HodgeNormsComparable (X ^ 3) c.x p := c'.hodgeNormsComparable.mono (by linarith)
  refine ⟨p, c.isThick.of_hodgeNormsComparable near (by small), fun {k f} hf hk peak => ?_⟩
  set l := τ (s + 22) with hl
  -- Let `F` be the value of `f` along the cusp. It is at most `B` on the product of half planes.
  let F := c.slashValue k f c.x
  have P_pos := peak.pos
  set P := D.peterssonNorm k f p
  let B := 2 ^ l * P
  have bounded (v) (hv : ∀ j, 0 ≤ (v j).im) : ‖F v‖ ≤ B :=
    have translate := Cusp.isTranslate_translate hx hv
    (Cusp.norm_slashValue_le_peterssonNorm hv translate).trans (peak _ translate.1).le
  -- Suppose that `f` is tiny at all `γ y`. Then `F` is tiny at the even translates of `i t`.
  by_contra! nowhere
  have values (v : Fin c.m → ℤ) :
      ‖F fun j => 2 * v j + I * c.depth j‖ ≤ B * Real.exp (-(X ^ 3 + ‖c.depth‖) / X) := by
    obtain ⟨γ, move⟩ := c.exists_isTranslate_act v
    calc _ ≤ D.peterssonNorm k f (γ • y) := Cusp.norm_slashValue_le_peterssonNorm
          (by simpa using c.depth_nonneg) (move c.isTranslate)
      _ ≤ B / Real.exp (X ^ 2 + ‖c.depth‖ / X) :=
          (le_div_iff₀' (Real.exp_pos _)).2 (le_of_not_ge fun ge => nowhere γ (peak.of_le ge))
      _ = _ := by
          rw [div_eq_mul_inv B, ← Real.exp_neg]
          field_simp
  -- Cartwright's theorem turns the gain `exp (-T / X)` at depths up to `T = X³ + ‖t‖` into the gain
  -- `exp (-X³ / X)` at the depths cut off at `X³`, at the cost of a factor `2` in each variable.
  have depth_mem (j) : c.depth j ∈ Icc 0 (X ^ 3 + ‖c.depth‖) := ⟨c.depth_nonneg j,
    le_add_of_nonneg_of_le (by positivity) ((Real.le_norm_self _).trans (norm_le_pi_norm _ j))⟩
  have cartwright : ‖F fun j => I * d j‖ ≤ 2 ^ c.m * B * Real.exp (-X ^ 3 / X) := by
    simpa using cartwright_pi_halfPlane (fun v => Cusp.differentiableAt_slashValue hf hx) bounded
      depth_mem ⟨large, le_cube⟩ (by simp) values 0
  -- This gain outweighs the powers of `2` and the growth of the metric up to `p`, which together
  -- are at most `exp (N X)` with `N < X`.
  let N := n + l + 3 * (n * k)
  have exponent_lt : (N : ℝ) + 1 ≤ X := by small [N, disc.dim_le]
  refine lt_irrefl P ?_
  let E := Real.exp X
  calc P ≤ (X ^ 3) ^ (n * k) * ‖F fun j => I * d j‖ := c'.peterssonNorm_le_norm_slashValue near k f
    _ ≤ (X ^ 3) ^ (n * k) * (2 ^ n * (2 ^ l * P) * Real.exp (-X ^ 3 / X)) := by
        grw [cartwright, pow_le_pow_right₀ one_le_two c.card_le]
    _ ≤ (E ^ 3) ^ (n * k) * (E ^ n * (E ^ l * P) * Real.exp (-X ^ 3 / X)) := by
        gcongr <;> linarith [Real.add_one_le_exp X]
    _ = P * Real.exp (N * X + -X ^ 2) := by
        rw [Real.exp_add, Real.exp_nat_mul]
        unfold N E
        field_simp
        ring
    _ < P := mul_lt_of_lt_one_right P_pos (Real.exp_lt_one_iff.2 (by nlinarith [exponent_lt]))

/-- **Cusp forms are bounded by powers of slowly decaying families.** Let the rank of `D` be small
(`DiscrLE`), let `τ s` bound its discriminant and the index of `Γ`, and put `X = τ (s + 30)`. Let
the functions `z_j` decay slowly in weight `w`: whenever `y = exp (i ∑ t_j ad N_j) x` is a cusp
position as in `CuspPosition.cartwright`, some linear combination `g` of them has
`|g| < exp (X² + ‖t‖ / X) |g|(y)` on the domain. Then a cusp form `f` of positive weight for `Γ` has
`|f| = O(|z| ^ r)` on the domain, for each `r ≤ τ (s + 22)`. -/
theorem peterssonNorm_isBigO_pow [Γ.FiniteIndex] (hΓ : Γ.index ≤ τ s)
    (disc : D.DiscrLE τ s) (pos : 0 < k) (hf : f ∈ D.boundedForms Γ k) {r} (hr : r ≤ τ (s + 22))
    {κ : Type} [Fintype κ] {z : _ → κ → ℂ} {w}
    (slow : ∀ {y} (c : D.CuspPosition y (τ (s + 30))),
      ∃ a : κ → ℂ, D.IsLargeAt w (fun x ↦ ∑ j, a j * z x j) y c.loss) :
    D.peterssonNorm k f =O[𝓟 D.domain] (D.peterssonNorm w z · ^ r) := by
  -- At a point of depths `t` the form is at most `C exp (-‖t‖ / L)`, for the index `L` of `Γ`, and
  -- the family is at least `exp (-‖t‖ / X) / C`. Now `r L ≤ X`.
  obtain ⟨C, hC, decay⟩ := exists_peterssonNorm_le_exp pos hf
  obtain ⟨B, bound⟩ := exists_one_le_mul_of_isLargeAt D w z
  set X := (τ (s + 30) : ℝ) with hX
  refine isBigO_principal.2 ⟨C * (Real.exp (X ^ 2) * B) ^ r, fun y hy => ?_⟩
  obtain ⟨c, -⟩ := exists_cuspPosition disc hy
  obtain ⟨a, large⟩ := slow c
  set N := D.peterssonNorm w z y
  have lower : Real.exp (-(‖c.depth‖ / X)) ≤ Real.exp (X ^ 2) * B * N := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact (bound hy large).trans_eq (by rw [CuspPosition.loss, Real.exp_add]; ring)
  have rate : r * (‖c.depth‖ / X) ≤ ‖c.depth‖ / Γ.index := by
    rw [mul_div_assoc', div_le_div_iff₀ (τ.cast_pos _) (mod_cast Γ.index_pos), mul_right_comm,
      mul_comm]
    gcongr
    small
  calc _ ≤ C * Real.exp (-(‖c.depth‖ / Γ.index)) :=
        (Real.norm_of_nonneg peterssonNorm_nonneg).trans_le (decay c)
    _ ≤ C * Real.exp (-(‖c.depth‖ / X)) ^ r := by
        grw [← Real.exp_nat_mul, mul_neg, rate]
    _ ≤ C * (Real.exp (X ^ 2) * B * N) ^ r := by grw [lower]
    _ = _ := by
        rw [Real.norm_of_nonneg (pow_nonneg peterssonNorm_nonneg r), mul_pow _ N, ← mul_assoc]

/-- **A cusp form is near its supremum only at small depths.** Let `f` be a cusp form of weight
`k > 0` for a group of finite index `L`, and let `c` write `y = exp (i ∑ t_j ad N_j) x`. If
`|f| < exp A · |f|(y)` on the domain, then `‖t‖ ≤ L (n k + A)`. -/
theorem IsLargeAt.norm_depth_le {A} (large : D.IsLargeAt k f y (Real.exp A))
    (c : D.CuspPosition y b) (pos : 0 < k) (hf : f ∈ D.boundedForms Γ k) [Γ.FiniteIndex] :
    ‖c.depth‖ ≤ Γ.index * (n * k + A) := by
  -- Apply the exponential decay with the bound `exp A · P` for `|f|`, and cancel `P = |f|(y)`.
  set P := D.peterssonNorm k f y
  have decay : P * Real.exp (‖c.depth‖ / Γ.index) ≤ 2 ^ (n * k) * (Real.exp A * P) := by
    rw [← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg]
    exact c.peterssonNorm_le_exp pos hf (large · · |>.le)
  have growth := calc Real.exp (‖c.depth‖ / Γ.index)
    _ ≤ 2 ^ (n * k) * Real.exp A := le_of_mul_le_mul_left (decay.trans_eq (by ring)) large.pos
    _ ≤ Real.exp (n * k + A) := by
      grw [Real.exp_one_gt_two.le, Real.exp_one_pow, Real.exp_add, Nat.cast_mul]
  exact (div_le_iff₀' (mod_cast Γ.index_pos)).1 (Real.exp_le_exp.1 growth)

end HermitianDatum
