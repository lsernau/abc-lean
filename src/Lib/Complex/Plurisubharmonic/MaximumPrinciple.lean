import Lib.Complex.Plurisubharmonic.Basic

/-!
# The maximum principle

This file proves the maximum principle for subharmonic functions in the plane. Let `w` be
subharmonic and `h` a `C²` superharmonic function (`SuperharmonicAt`) on a compact set `K ⊆ ℂ`. If
`w < h` on the boundary, then `w < h` on `K` (`PlurisubharmonicOn.lt_of_lt_on_frontier`): otherwise
some `h + b |t|² + a` with `b < 0` would touch `w` from above inside `K`
(`IsCompact.exists_touchesFromAbove`). So a subharmonic function obeys the principle on holomorphic
discs (`PlurisubharmonicOn.isSubharmonicUpTo`). Conversely, a function that obeys it on all small
discs about a point has a nonnegative Laplacian there (`laplacianGE_of_disc_comparison`).

Without semicontinuity, let `u` obey the principle on the discs in `U ⊆ ℂ` up to an error `ε`
(`IsSubharmonicUpTo`), and let `h` be harmonic with `u - h` bounded above. If the distance from
the complement of `U` lies between positive bounds where `u > h`, then `u ≤ h + C ε`
(`Complex.le_add_of_disc_comparison`). The barrier is the square of the logarithm of this
distance. On a disc, and for `ε = 0`, finitely many points may be
excepted (`Complex.le_of_disc_comparison`). The sub-mean value property, Kiselman's minimum
principle, the Bernstein–Walsh inequality and an inequality of Harnack type are deduced from these
results.

Reference: Hörmander, *Notions of Convexity*, 1994, §3.2.
-/

open Filter Topology Set Metric InnerProductSpace

namespace SeveralVariables

/-- On a compact set `K` let `w < ∞` be upper semicontinuous and `φ` of class `C²`. If `w < φ` on
the boundary of `K` but not everywhere, then some `φ + a` touches `w` from above at a point of
`K`. -/
theorem _root_.IsCompact.exists_touchesFromAbove {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {w : E → EReal} {φ : E → ℝ} {K : Set E} {z : E} (hK : IsCompact K)
    (hw : ∀ y ∈ K, UpperSemicontinuousAt w y ∧ w y ≠ ⊤) (hφ : ∀ y ∈ K, ContDiffAt ℝ 2 φ y)
    (lt : ∀ y ∈ frontier K, w y < φ y) (hz : z ∈ K) (le : φ z ≤ w z) :
    ∃ y ∈ K, ∃ a, TouchesFromAbove (φ · + a) w y := by
  -- Lower `a + φ` until it meets `w`. Then `a ≥ 0`, so the point of contact is interior.
  obtain ⟨y, hy, a, meets, above⟩ := hK.exists_forall_le_add hw (hφ · · |>.continuousAt) hz
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) le)
  have nonneg : 0 ≤ a := by simpa [-EReal.coe_add] using le.trans (above z hz)
  have interior : K ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 <| (mem_interior_iff_notMem_frontier hy).2
    fun mem ↦ nonneg.not_gt (by simpa [meets, -EReal.coe_add] using lt y mem)
  simp only [add_comm a] at meets above
  exact ⟨y, hy, a, (hφ y hy).add contDiffAt_const, eventually_of_mem interior above, meets⟩

/-- The function `h` on the plane is `C²` at `z` and its Laplacian there is not positive. These are
the functions with which subharmonic functions are compared. An example is `-|t|²`. -/
def SuperharmonicAt (h : ℂ → ℝ) (z : ℂ) : Prop := ContDiffAt ℝ 2 h z ∧ leviFormDiag h z 1 ≤ 0

variable {w : ℂ → EReal} {h k : ℂ → ℝ} {K : Set ℂ} {z : ℂ}

theorem _root_.InnerProductSpace.HarmonicAt.superharmonicAt (hh : HarmonicAt h z) :
    SuperharmonicAt h z :=
  ⟨hh.1, (hh.leviFormDiag_eq_zero 1).le⟩

theorem SuperharmonicAt.add (hh : SuperharmonicAt h z) (hk : SuperharmonicAt k z) :
    SuperharmonicAt (fun t ↦ h t + k t) z :=
  ⟨hh.1.add hk.1, (leviFormDiag_add hh.1 hk.1 1).trans_le (add_nonpos hh.2 hk.2)⟩

/-- A superharmonic function of a holomorphic function is superharmonic. -/
theorem SuperharmonicAt.comp {g : ℂ → ℂ} (hh : SuperharmonicAt h (g z)) (hg : AnalyticAt ℂ g z) :
    SuperharmonicAt (h ∘ g) z := by
  refine ⟨hh.1.comp z (hg.contDiffAt.restrict_scalars ℝ), ?_⟩
  simpa [leviFormDiag_comp_right hh.1 hg] using (leviFormDiag_smul_right h _ (deriv g z) 1).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh.2)

namespace PlurisubharmonicOn

/-- **Maximum principle.** On a compact set `K ⊆ ℂ` let `w` be subharmonic and `h` superharmonic. If
`w < h` on the boundary of `K`, then `w < h` on `K`. -/
theorem lt_of_lt_on_frontier (hw : PlurisubharmonicOn w K) (hK : IsCompact K)
    (hh : ∀ y ∈ K, SuperharmonicAt h y) (hlt : ∀ y ∈ frontier K, w y < h y) (hz : z ∈ K) :
    w z < h z := by
  -- For `b < 0` near `0` the function `h + b |y|²` is still larger on the boundary.
  let φ (b y) := h y + b * ‖y‖ ^ 2
  have subset := hK.isClosed.frontier_subset
  have near : ∀ᶠ b in 𝓝 0, ∀ y ∈ frontier K, w y < φ b y :=
    (hK.of_isClosed_subset isClosed_frontier subset).eventually_forall_of_forall_eventually
      fun y hy ↦ ((hw y (subset hy)).1.comp continuousAt_snd).eventually_lt_coe
        ((hh y (subset hy)).1.continuousAt.snd'.add (by fun_prop)) (by simpa [φ] using hlt y hy)
  obtain ⟨b, neg, lt⟩ := near.exists_lt
  -- If it is not larger at `z`, then after adding a constant it touches `w` at an interior point.
  by_contra! le
  replace le : φ b z ≤ w z := by
    unfold φ
    grw [← le, neg, zero_mul, add_zero]
  choose smooth levi using fun y hy ↦ (hh y hy).1.add_mul_norm_sq b
  obtain ⟨y, hy, a, touches : TouchesFromAbove (φ b · + a) w y⟩ :=
    hK.exists_touchesFromAbove (fun y hy ↦ ⟨(hw y hy).1, (hw y hy).2⟩) smooth lt hz le
  apply lt_irrefl (0 : ℝ)
  calc 0 ≤ leviFormDiag (φ b · + a) y 1 := (hw y hy).leviFormDiag_nonneg touches 1
    _ = leviFormDiag h y 1 + b := by simpa using levi y hy
    _ < 0 := add_neg_of_nonpos_of_neg (hh y hy).2 neg

end PlurisubharmonicOn

/-! ### The maximum principle on holomorphic discs -/

/-- The function `u` obeys the maximum principle on the holomorphic discs in `U ⊆ ℂ`, up to the
error `ε`. Let `g` map the unit disc holomorphically to `U`, and let the superharmonic function `k`
exceed `u ∘ g` on the circle of radius `1 / 2`; then `u ∘ g ≤ k + ε` at the centre. This imitates
the classical definition of subharmonic functions, without semicontinuity; so it passes to all
suprema. The constant `⊤` has the property, since no `k` exceeds it. -/
def IsSubharmonicUpTo (ε : ℝ) (u : ℂ → EReal) (U : Set ℂ) : Prop :=
  ∀ g, AnalyticOnNhd ℂ g (ball 0 1) → MapsTo g (ball 0 1) U →
    ∀ k, (∀ z ∈ closedBall 0 2⁻¹, SuperharmonicAt k z) → (∀ z ∈ sphere 0 2⁻¹, u (g z) < k z) →
      u (g 0) ≤ (k 0 + ε : ℝ)

/-- A subharmonic function obeys the maximum principle on holomorphic discs. -/
theorem PlurisubharmonicOn.isSubharmonicUpTo (hw : PlurisubharmonicOn w K) :
    IsSubharmonicUpTo 0 w K := by
  intro g hg maps k hk lt
  have subharmonic : PlurisubharmonicOn (w ∘ g) (closedBall 0 2⁻¹) := fun z hz ↦
    have hz := closedBall_subset_ball two_inv_lt_one hz
    (hw _ (maps hz)).comp (hg z hz)
  rw [add_zero]
  exact le_of_lt <| subharmonic.lt_of_lt_on_frontier (isCompact_closedBall ..) hk
    (fun z hz ↦ lt z (frontier_closedBall_subset_sphere hz)) (by simp)

/-- The converse, in one variable. If `u` obeys the maximum principle at the centre of all small
discs about `0`, then its Laplacian at `0` is nonnegative. -/
theorem laplacianGE_of_disc_comparison {u : ℂ → EReal}
    (compare : ∀ᶠ r in 𝓝[>] 0, ∀ k, (∀ z ∈ closedBall 0 r, SuperharmonicAt k z) →
      (∀ z ∈ sphere 0 r, u z < k z) → u 0 ≤ k 0) : LaplacianGE u 0 := by
  -- Otherwise take a strict test function `ψ ≥ u + c |t|²` on a disc of a small radius `r`.
  by_contra not
  obtain ⟨ψ, meets, c, hc, near⟩ := exists_le_sub_mul_norm_sq_of_not_laplacianGE not
  obtain ⟨r, ⟨compare, disc⟩, hr : 0 < r⟩ := ((compare.and
    (nhdsWithin_le_nhds (eventually_closedBall_subset near))).and self_mem_nhdsWithin).exists
  choose smooth levi le using fun z (hz : z ∈ closedBall 0 r) ↦ disc hz
  -- Lowered by a number `a < c r²` it still exceeds `u` on the circle, but not at the centre.
  obtain ⟨a, ha, lt⟩ := exists_between (show 0 < c * r ^ 2 by positivity)
  have centre : u 0 ≤ (ψ 0 + -a : ℝ) := compare (ψ · + -a)
    (fun z hz ↦ ⟨(smooth z hz).add contDiffAt_const, by simpa using (levi z hz).le⟩)
    fun z hz ↦ (le z hz.le).trans_lt (by grw [mem_sphere_zero_iff_norm.1 hz, ← lt, sub_eq_add_neg])
  exact ha.not_ge (by simpa [meets, -EReal.coe_add] using centre)

end SeveralVariables

/-! ### Functions that need not be semicontinuous -/

/-- The harmonic function with the values `(x - Re z / 2)²` on the circle `|z| = 1 / 2` exceeds `x²`
at the centre by `1 / 32`. -/
theorem Complex.exists_harmonic_eq_sub_re_sq (x : ℝ) : ∃ q : ℂ → ℝ, (∀ z, HarmonicAt q z) ∧
    q 0 = x ^ 2 + 32⁻¹ ∧ ∀ z ∈ sphere 0 2⁻¹, q z = (x - z.re / 2) ^ 2 := by
  refine ⟨fun z ↦ (x ^ 2 + 32⁻¹ - x * z + z ^ 2 / 8).re,
    fun z ↦ AnalyticAt.harmonicAt_re (by fun_prop), by simp [sq], fun z hz ↦ ?_⟩
  have norm_eq : z.re * z.re + z.im * z.im = 2⁻¹ ^ 2 := by
    rw [← normSq_apply, normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz]
  simp [sq]
  linear_combination -norm_eq / 8

/-- Let `w` be at a positive distance from the complement of `U ⊆ ℂ`. Some entire function `g` with
`g 0 = w` maps the unit disc into `U`, and for `z` in the disc the logarithm of the distance grows
from `w` to `g z` by at most the harmonic function `Re z / 2`. -/
theorem Complex.exists_disc_log_infDist_compl_le {U : Set ℂ} {w : ℂ} (pos : 0 < infDist w Uᶜ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ g 0 = w ∧ MapsTo g (ball 0 1) U ∧
      ∀ z ∈ ball 0 1, (infDist (g z) Uᶜ).log ≤ (infDist w Uᶜ).log + z.re / 2 := by
  -- Take `g z = e + (w - e) exp (z / 2)` for a nearest boundary point `e`.
  obtain ⟨e, he, nearest⟩ := exists_mem_closure_infDist_eq_dist (s := Uᶜ)
    (nonempty_iff_ne_empty.2 fun empty ↦ by simp [empty] at pos) w
  let g (z) := e + (w - e) * exp (z / 2)
  have near (z) (hz : z ∈ ball 0 1) : dist w (g z) < infDist w Uᶜ := by
    have z_lt : 2 * ‖z / 2‖ < 1 := by simpa [field] using hz
    calc dist w (g z) = infDist w Uᶜ * ‖exp (z / 2) - 1‖ := by
          rw [nearest, dist_eq_norm', dist_eq_norm, ← norm_mul]
          exact congrArg norm (by ring)
      _ < _ := mul_lt_of_lt_one_right pos ((norm_exp_sub_one_le (by linarith)).trans_lt z_lt)
  refine ⟨g, by fun_prop, by simp [g],
    fun z hz ↦ ball_infDist_compl_subset (mem_ball'.2 (near z hz)), fun z hz ↦ ?_⟩
  have inside : 0 < infDist (g z) Uᶜ := by
    linarith [near z hz, infDist_le_infDist_add_dist (x := w) (y := g z) (s := Uᶜ)]
  grw [Real.log_le_iff_le_exp inside, Real.exp_add, Real.exp_log pos, ← infDist_closure,
    infDist_le_dist_of_mem he, nearest]
  simp [g, norm_exp, dist_eq_norm]

open Real SeveralVariables in
/-- **A maximum principle with an error.** On `U ⊆ ℂ` let `u` obey the maximum principle on discs
up to the error `ε > 0` (`IsSubharmonicUpTo`), let `h` be harmonic and `u - h` bounded above. At the
points with `u > h` let the distance from the complement of `U` lie between `ρ > 0` and `R`. Then
`u ≤ h + 64 ε (log (R / ρ) + 2)²` on `U`. The numerals come from the size of the discs used. -/
theorem Complex.le_add_of_disc_comparison {U : Set ℂ} {u : ℂ → EReal} {h : ℂ → ℝ} {B ε ρ R : ℝ}
    (pos : 0 < ε) (hu : IsSubharmonicUpTo ε u U) (hh : HarmonicOnNhd h U)
    (bounded : ∀ w ∈ U, u w ≤ (h w + B : ℝ)) (hρ : 0 < ρ)
    (inside : ∀ w ∈ U, h w < u w → infDist w Uᶜ ∈ Icc ρ R) {w : ℂ} (hw : w ∈ U) :
    u w ≤ (h w + ε * (64 * ((R / ρ).log + 2) ^ 2) : ℝ) := by
  -- Let `x = 1 + log (R / d)`, for the distance `d` from `Uᶜ`.
  set L := (R / ρ).log
  let x (w) := 1 + R.log - (infDist w Uᶜ).log
  -- For a large `n` we have `u ≤ h + ε (64 ((L + 2)² - x²)⁺ + n / 2)`. As `x²` is strictly
  -- subharmonic where `u > h`, this bound passes from `n + 1` to `n`.
  let Bound (n : ℕ) := ∀ w ∈ U, u w ≤ (h w + ε * (64 * max ((L + 2) ^ 2 - x w ^ 2) 0 + n / 2) : ℝ)
  obtain ⟨N, large⟩ := exists_nat_ge (2 * (B / ε))
  have start : Bound N := fun w hw ↦ by
    grw [bounded w hw, ← le_max_right, ← large]
    exact EReal.coe_le_coe (le_of_eq (by field))
  suffices step : ∀ n, Bound (n + 1) → Bound n by
    grw [antitone_nat_of_succ_le (f := Bound) step N.zero_le start w hw,
      max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)]
    simp
  intro n bound w hw
  obtain le | lt := le_or_gt (u w) (h w)
  · exact le.trans (EReal.coe_le_coe (le_add_of_nonneg_right (by positivity)))
  -- Here `x` lies between `1` and `L + 1`.
  obtain ⟨le_dist, dist_le⟩ := inside w hw lt
  have dist_pos : 0 < infDist w Uᶜ := hρ.trans_le le_dist
  have one_le : 1 ≤ x w := by linarith [log_le_log dist_pos dist_le]
  have x_le : x w ≤ L + 1 := by
    linarith [log_le_log hρ le_dist, log_div (dist_pos.trans_le dist_le).ne' hρ.ne']
  -- Along a disc `g` through `w` we have `x ≥ x w - Re z / 2`. So on the circle `x²` is at least a
  -- harmonic function `q`. Compare with the bound for `n + 2`, with `q` for `x²`. At the centre
  -- `64 ε q` gains `2 ε`: the error `ε` and two steps `ε / 2`.
  obtain ⟨g, hg, g_zero, maps, log_le⟩ := exists_disc_log_infDist_compl_le dist_pos
  obtain ⟨q, hq, q_zero, q_eq⟩ := exists_harmonic_eq_sub_re_sq (x w)
  have subset : closedBall (0 : ℂ) 2⁻¹ ⊆ ball 0 1 := closedBall_subset_ball two_inv_lt_one
  let k (z) := h (g z) + ε * (64 * ((L + 2) ^ 2 - q z) + (n + 2) / 2)
  have hk (z) (hz : z ∈ closedBall 0 2⁻¹) : SuperharmonicAt k z :=
    ((hh _ (maps (subset hz))).superharmonicAt.comp (hg z)).add
      (((harmonicAt_const _).sub (hq z)).const_smul.add
        (harmonicAt_const _)).const_smul.superharmonicAt
  have on_circle (z) (hz : z ∈ sphere 0 2⁻¹) : u (g z) < k z := by
    obtain ⟨le_re, re_le⟩ := abs_le.1 ((abs_re_le_norm z).trans_eq (mem_sphere_zero_iff_norm.1 hz))
    have nonneg : 0 ≤ x w - z.re / 2 := by linarith
    have le_x : x w - z.re / 2 ≤ x (g z) := by linarith [log_le z (subset hz.le)]
    have le_L : x w - z.re / 2 ≤ L + 2 := by linarith
    have barrier : max ((L + 2) ^ 2 - x (g z) ^ 2) 0 ≤ (L + 2) ^ 2 - q z := by
      rw [q_eq z hz]
      exact max_le (by grw [le_x]) (by grw [le_L, sub_self])
    -- The bound for `n + 1` is smaller than that for `n + 2`.
    grw [bound _ (maps (subset hz.le)), barrier]
    unfold k
    gcongr
    exact_mod_cast lt_add_one (n + 1)
  calc u w = u (g 0) := by rw [g_zero]
    _ ≤ (k 0 + ε : ℝ) := hu g (fun z _ ↦ hg z) maps k hk on_circle
    _ = (h w + ε * (64 * ((L + 2) ^ 2 - x w ^ 2) + n / 2) : ℝ) := by
        simp only [k, g_zero, q_zero]
        ring_nf
    _ ≤ _ := by grw [← le_max_left]

open Real SeveralVariables in
/-- **Extended maximum principle** (Lindelöf), for a function `u` that need not be semicontinuous.
Let `U` be the open disc of radius `R` without a finite set `E`, and let `u` be bounded above on `U`
and obey the maximum principle on discs. If `u ≤ M` near the boundary circle, then `u ≤ M` on
`U`. -/
theorem Complex.le_of_disc_comparison {E U : Set ℂ} {u : ℂ → EReal} {B M r R : ℝ}
    (finite : E.Finite) (hU : U = ball 0 R \ E)
    (hu : IsSubharmonicUpTo 0 u U) (bounded : ∀ t ∈ U, u t ≤ B) (lt : r < R)
    (le : ∀ t ∈ U, r < ‖t‖ → u t ≤ M) {w : ℂ} (hw : w ∈ U) : u w ≤ M := by
  -- Let the polynomial `f` have the zeros `E`, and let `|f| ≤ A` on the disc. Compare `u` with
  -- `h = M + ε (A - log |f|) ≥ M`.
  obtain ⟨f, hf, rfl⟩ : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ E = {t | f t = 0} :=
    ⟨(∏ e ∈ finite.toFinset, (· - e)), by fun_prop, by simp [Finset.prod_eq_zero_iff, sub_eq_zero]⟩
  subst hU
  set U := ball 0 R \ {t | f t = 0}
  have continuous := hf.continuous
  obtain ⟨A, f_le⟩ :=
    (isCompact_closedBall 0 R).exists_bound_of_continuousOn continuous.continuousOn
  refine EReal.le_coe_of_forall_pos_le_add_mul (A - ‖f w‖.log) fun ε hε ↦ ?_
  let h (t) := M + ε * (A - ‖f t‖.log)
  have harmonic : HarmonicOnNhd h U := fun t ht ↦ (harmonicAt_const M).add
    ((harmonicAt_const A).sub ((hf.analyticAt t).harmonicAt_log_norm ht.2)).const_smul
  have le_h {t} (ht : t ∈ U) : M ≤ h t := by
    unfold h
    grw [log_le_self (norm_nonneg _), f_le t (ball_subset_closedBall ht.1), sub_self, mul_zero,
      add_zero]
  -- The points with `u > h` lie in a compact set `K ⊆ U`, on which the distance from `Uᶜ` lies
  -- between positive bounds.
  let K := closedBall 0 r ∩ {t | (A - (B - M) / ε).exp ≤ ‖f t‖}
  have mem {t} (ht : t ∈ U) (lt : h t < u t) : t ∈ K := by
    have barrier : ε * (A - ‖f t‖.log) < B - M :=
      lt_sub_iff_add_lt'.2 (mod_cast lt.trans_le (bounded t ht))
    refine ⟨mem_closedBall_zero_iff.2 (le_of_not_gt fun far ↦ lt.not_ge ?_),
      (le_log_iff_exp_le (norm_pos_iff.2 ht.2)).1 ?_⟩
    · grw [le t ht far, le_h ht]
    · linarith [(lt_div_iff₀' hε).2 barrier]
  have compact : IsCompact K :=
    (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous.norm)
  have subset : K ⊆ U :=
    fun t ↦ .imp (closedBall_subset_ball lt ·) (norm_pos_iff.1 ∘ (exp_pos _).trans_le)
  have closed : IsClosed Uᶜ := (isOpen_ball.sdiff finite.isClosed).isClosed_compl
  have outside : Uᶜ.Nonempty := ⟨R, by simp [U, le_abs_self, ← not_le]⟩
  have distance : ContinuousOn (infDist · Uᶜ) K := by fun_prop
  obtain ⟨ρ, hρ : 0 < ρ, le_dist⟩ := compact.exists_forall_le' distance
    fun t ht ↦ (closed.notMem_iff_infDist_pos outside).1 (not_not_intro (subset ht))
  obtain ⟨D, dist_le⟩ := compact.bddAbove_image distance
  have inside (t) (ht : t ∈ K) : infDist t Uᶜ ∈ Icc ρ D := ⟨le_dist t ht, dist_le ⟨t, ht, rfl⟩⟩
  -- Apply the maximum principle with an error `a` that tends to `0`.
  exact EReal.le_coe_of_forall_pos_le_add_mul _ fun a ha ↦ le_add_of_disc_comparison ha (B := B - M)
    (fun g hg maps k hk le ↦ by grw [hu g hg maps k hk le, ha.le]) harmonic
    (fun t ht ↦ by grw [bounded t ht, ← le_h ht, add_sub_cancel]) hρ (inside · <| mem · ·) hw
