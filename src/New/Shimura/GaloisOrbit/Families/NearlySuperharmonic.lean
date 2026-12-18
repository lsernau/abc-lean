import Lib.Complex.Multivalued.Basic
import Lib.Complex.Plurisubharmonic.Harnack
import Lib.Elimination.ComplexPoints.SmallBall

/-!
# A bound of Liouville type for nearly superharmonic functions on a cover with few sheets

This file is the analytic input of the bound for monodromy (`ShortSpan`, `SmallMonodromy`): an
effective form of Liouville's theorem that a bounded superharmonic function on `ℂ` is constant. Let
`Y` be the universal covering of the complement of `Δ = 0` in `ℂⁿ`, and `Y / G` a finite cover with
few sheets (`UniversalCover`); `Δ = p.discr` is an integer polynomial. Bounds are values `σ s`
of a `GrowthScale`: one step of `s` allows a power. Let `σ s` bound the number of sheets and the
degree and logarithmic height of `Δ`, and let `n ≤ σ.dim s`. A point is *low* if the exhaustion
`2 + ‖ξ‖ + |Δ(ξ)|⁻¹` below it is at most such a bound `2 ^ σ s`; larger indices give larger regions.
A function `g` on a disc is *nearly superharmonic*, with error `η`, if near the centre some
superharmonic function lies between `g u` and `(1 + |u| + η) g 0` (`IsNearlySuperharmonic`).

Main result, `UniversalCover.inv_le_of_isNearlySuperharmonic`: let `g ≥ 0` on `Y` be continuous and
nearly superharmonic, and let any two of its translates under `G` that are both not tiny at some low
point be equal as functions. If `g` is large at one low point, it cannot be tiny at another.
For the supremum `F` of the translates is invariant, and the sums of `min F m` over fibres are
nearly constant (`UniversalCover.harnack_of_mem_sublevelSet`). So each value of `F` in `[25, σ s]`
at a low point is within `25` of one of the few values on a fixed fibre
(`UniversalCover.exists_abs_sub_translate_lt`), while low points are joined by low paths, on which
`g` takes all intermediate values.
-/

open InnerProductSpace MeasureTheory Metric MvPolynomial Real Set SeveralVariables

variable {ι : Type} [Fintype ι] {σ : GrowthScale} {s t : ℕ}

/-! ### Low points and discs -/

namespace UniversalCover

variable {p : UniversalCover ι} {G : Subgroup (deck p)} {x y : p.Y} {a b : ι → ℂ}

theorem sublevelSet_mono (le : s ≤ t) : p.sublevelSet (σ s) ⊆ p.sublevelSet (σ t) := fun _ ↦
  .imp_right (·.trans (pow_le_pow_right₀ one_le_two (σ.mono le)))

variable (p) in
/-- A holomorphic map from the unit disc to the cover whose image in the base lies where the
exhaustion is at most `2 ^ T`. -/
structure IsDiscBelow (T : ℕ) (c : ℂ → p.Y) : Prop where
  isHolomorphicAt : ∀ u ∈ ball 0 1, p.IsHolomorphicAt c u
  mapsTo : MapsTo (p ∘ c) (ball 0 1) (p.sublevelSet T)

/-- The translate of a disc by a deck transformation lies over the same region. -/
theorem IsDiscBelow.smul {T : ℕ} {c : ℂ → p.Y} (hc : p.IsDiscBelow T c) (γ : deck p) :
    p.IsDiscBelow T (γ • c ·) :=
  have same : p ∘ (γ • c ·) = p ∘ c := funext fun _ ↦ deck.proj_smul ..
  { isHolomorphicAt u hu := ⟨(hc.isHolomorphicAt u hu).continuousAt.const_smul γ,
      same ▸ (hc.isHolomorphicAt u hu).analyticAt⟩
    mapsTo := same ▸ hc.mapsTo }

/-- A point of the region is a constant disc. -/
theorem IsDiscBelow.const {T : ℕ} (hx : p x ∈ p.sublevelSet T) : p.IsDiscBelow T fun _ ↦ x :=
  ⟨fun _ _ ↦ ⟨continuousAt_const, analyticAt_const⟩, fun _ _ ↦ hx⟩

variable (p) in
/-- The function `f` on the cover is nearly superharmonic, with the error `1 / T`, on each
holomorphic disc over the region where the exhaustion is at most `2 ^ T`. For `f ≥ 0` the condition
gets stronger as `T` grows. -/
def IsNearlySuperharmonicBelow (T : ℕ) (f : p.Y → ℝ) : Prop :=
  ∀ c, p.IsDiscBelow T c → IsNearlySuperharmonic (T : ℝ)⁻¹ (f ∘ c)

/-! ### Harnack's inequality off a hypersurface -/

variable (bounded : p.discr ∈ Size.smallPolysOver (σ s) ∅ ι)
include bounded

/-- Let `p` be a cover of the complement of `Δ = 0`, where `Δ` (`p.discr`) is an integer polynomial
of degree at most `σ s` and `ℓ¹`-norm at most `2 ^ σ s`. Let `2 + ‖ξ‖ + |Δ(ξ)|⁻¹` be at most
`2 ^ σ s` at `a`. Then the ball of radius `2 ^ (-σ (s + 4))` about `a` misses `Δ = 0`, and on it
this function is at most `2 ^ σ t` for `t ≥ s + 2`. -/
theorem ball_subset_sublevelSet (ha : a ∈ p.sublevelSet (σ s)) (ht : s + 2 ≤ t) :
    ball a (2 ^ σ (s + 4))⁻¹ ⊆ p.sublevelSet (σ t) := fun ξ hξ ↦ by
  -- On so small a ball `Δ` has no zero, and the bound for the exhaustion at most doubles.
  obtain ⟨off, doubles : p.discr.exhaustion ξ ≤ 2 * 2 ^ σ s⟩ :=
    Size.exhaustion_le_of_mem_closedBall bounded ha.1 ha.2 (ball_subset_closedBall hξ)
  refine sublevelSet_mono ht ⟨off, doubles.trans ?_⟩
  exact_mod_cast (by small : 2 * 2 ^ σ s ≤ 2 ^ σ (s + 2))

/-- Let `σ s` bound the degree and logarithmic height of `Δ`, and let `r` be at least `2 ^ σ s` and
`‖a‖`. Then `r ^ (σ s + 3) / |Δ(a)|` bounds the sum of `r` and the exhaustion
`2 + ‖a‖ + |Δ(a)|⁻¹`. -/
theorem add_exhaustion_le_pow_div (off : aeval a p.discr ≠ 0) {r} (le : 2 ^ σ s ≤ r)
    (norm_le : ‖a‖ ≤ r) : r + p.discr.exhaustion a ≤ r ^ (σ s + 3) / ‖aeval a p.discr‖ := by
  -- As `|Δ(a)| ≤ r ^ (σ s + 1)`, each of the four terms is at most `q`, and `4 ≤ r`.
  let q := r ^ (σ s + 2) / ‖aeval a p.discr‖
  have four_le : 2 ^ 2 ≤ r := le.trans' (pow_le_pow_right₀ one_le_two (σ.two_le s))
  have Δ_le : ‖aeval a p.discr‖ ≤ r ^ (σ s + 1) := by
    grw [bounded.norm_aeval_le (by linarith) norm_le, pow_succ', ← le]
    simp
  have r_le : r ≤ q := by grw [le_div_iff₀ (norm_pos_iff.2 off), Δ_le, ← pow_succ']
  have inv_le : ‖aeval a p.discr‖⁻¹ ≤ q := by
    unfold q
    grw [← one_le_pow₀ (show 1 ≤ r by linarith), one_div]
  calc r + (2 + ‖a‖ + ‖aeval a p.discr‖⁻¹) ≤ 2 ^ 2 * q := by linarith
    _ ≤ r * q := by gcongr
    _ = _ := by ring

/-- **Harnack's inequality with an error.** A bounded nearly superharmonic function off `Δ = 0` is
nearly constant away from infinity and `Δ = 0`. Bounds are members of the fast growing sequence `σ`.
Let `σ s` bound the degree and logarithmic height of `Δ`, and put `E = 2 + ‖ξ‖ + |Δ(ξ)|⁻¹`. Let
`0 ≤ h ≤ σ s` have superharmonic majorants that are at most `1 + |u| + 1 / σ (s + 30)` times its
value at the centre, for `|u| ≤ 1 / 2` (`IsNearlySuperharmonic`), along the holomorphic discs in the
larger region `E ≤ 2 ^ σ (s + 30)`; the room of `30` steps makes the sum of the errors at most `1`.
If `E ≤ 2 ^ σ s` at `a` and `b`, then `h a ≤ h b + 3`. -/
theorem harnack_of_mem_sublevelSet {h : (ι → ℂ) → ℝ} (mem : ∀ ξ, h ξ ∈ Icc 0 (σ s : ℝ))
    (along : ∀ g, AnalyticOnNhd ℂ g (ball 0 1) → MapsTo g (ball 0 1) (p.sublevelSet (σ (s + 30))) →
      IsNearlySuperharmonic (σ (s + 30) : ℝ)⁻¹ (h ∘ g))
    (ha : a ∈ p.sublevelSet (σ s)) (hb : b ∈ p.sublevelSet (σ s)) : h a ≤ h b + 3 := by
  -- Run slowly through the line `ℓ` from `a = ℓ 0` to `b = ℓ w`. Its low part `U` contains a large
  -- disc about `0`.
  let w : ℂ := 2 ^ σ (s + 12)
  let ℓ (v : ℂ) := a + v • w⁻¹ • (b - a)
  obtain ⟨ℓ_zero, ℓ_eq⟩ : ℓ 0 = a ∧ ℓ w = b := by simp [ℓ, w]
  have line (v) : AnalyticAt ℂ ℓ v := by fun_prop
  have norm_w : ‖w‖ = 2 ^ σ (s + 12) := by simp [w]
  have a_le : 1 + ‖a‖ ≤ 2 ^ σ s := (p.discr.one_add_norm_le_exhaustion a).trans ha.2
  have b_le : 1 + ‖b‖ ≤ 2 ^ σ s := (p.discr.one_add_norm_le_exhaustion b).trans hb.2
  have speed : ‖w⁻¹ • (b - a)‖ ≤ (2 ^ σ (s + 10))⁻¹ := by
    grw [norm_smul, norm_inv, norm_w, show ‖b - a‖ ≤ 2 * 2 ^ σ s by linarith [norm_sub_le b a]]
    field_simp
    exact_mod_cast (by small)
  have slow (v e) : dist (ℓ v) (ℓ e) ≤ dist v e * (2 ^ σ (s + 10))⁻¹ := by
    grw [← speed, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
  have dist_le (v e) : dist (ℓ v) (ℓ e) ≤ dist v e :=
    (slow v e).trans (mul_le_of_le_one_right dist_nonneg (by bound))
  let U := ℓ ⁻¹' p.sublevelSet (σ (s + 30))
  have centre : ball 0 (3 * σ s) ⊆ U := fun v hv ↦ by
    refine ball_subset_sublevelSet bounded ha (by omega) (mem_ball.2 ?_)
    grw [← ℓ_zero, slow, mem_ball.1 hv]
    field_simp
    exact_mod_cast (by small)
  -- For `|v| ≥ 1` the number `r = 2 ^ σ s * |v|` is at least `‖ℓ v‖`. So `|G|` bounds `|v|` and
  -- `E`, which varies slowly.
  let G (v) := (2 ^ σ s * v) ^ (σ s + 3) / aeval (ℓ v) p.discr
  have hG : AnalyticOnNhd ℂ G U := fun v hv ↦
    .div (by fun_prop) ((AnalyticOnNhd.eval_mvPolynomial _ _ trivial).comp (line v)) hv.1
  have large (v) (hv : v ∈ U \ ball 0 1) :
      ‖v‖ ≤ ‖G v‖ ∧ (‖G v‖ ≤ 2 ^ σ (s + 20) → ball v (2 ^ σ (s + 24))⁻¹ ⊆ U) := by
    have far : 1 ≤ ‖v‖ := by simpa using hv.2
    have norm_le : ‖ℓ v‖ ≤ ‖a‖ + ‖v‖ :=
      norm_le_norm_add_const_of_dist_le (by simpa [ℓ_zero] using dist_le v 0)
    have le_r : ‖a‖ + ‖v‖ ≤ 2 ^ σ s * ‖v‖ := by linear_combination ‖a‖ * far + a_le * ‖v‖
    have le_G : 2 ^ σ s * ‖v‖ + p.discr.exhaustion (ℓ v) ≤ ‖G v‖ := by
      simpa [G] using add_exhaustion_le_pow_div bounded hv.1.1 (by simpa) (norm_le.trans le_r)
    have := norm_nonneg a
    refine ⟨by linarith [p.discr.exhaustion_pos (ℓ v)], fun G_le e he ↦ ?_⟩
    have low : ℓ v ∈ p.sublevelSet (σ (s + 20)) := ⟨hv.1.1, by linarith⟩
    exact ball_subset_sublevelSet (by small) low (by omega) ((dist_le e v).trans_lt he)
  -- At `w` the function `G` is small, and so is the error. Apply Harnack's inequality in the plane.
  have small : ‖G w‖ ^ σ s ≤ 2 ^ σ (s + 20) := by
    grw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_two, norm_w, ℓ_eq, div_eq_mul_inv,
      (p.discr.inv_norm_aeval_le_exhaustion b).trans hb.2]
    exact_mod_cast (by small)
  have error : (σ (s + 30) : ℝ)⁻¹ * σ s *
      (64 * (log (2 ^ σ (s + 20) / (2 ^ σ (s + 24))⁻¹) + 2) ^ 2 + 1) ≤ 1 := by
    grw [div_inv_eq_mul, ← pow_add, log_pow, log_two_le_one, mul_one, mul_assoc]
    exact inv_mul_le_one_of_le₀ (σ.le_cast_size_of_level_le (by small) le_rfl) (by positivity)
  have w_mem : w ∈ U \ ball 0 1 :=
    ⟨sublevelSet_mono le_self_add (ℓ_eq ▸ hb), by simpa [norm_w] using by bound⟩
  simpa [ℓ_zero, ℓ_eq] using IsNearlySuperharmonic.harnack (F := h ∘ ℓ) (U := U)
    (fun g hg ↦ along _ fun z hz ↦ (line _).comp (hg z hz)) (σ.two_le s)
    (inv_pos.2 (σ.cast_pos _)) (fun _ ↦ mem _) centre hG
    (one_lt_pow₀ one_lt_two (Nat.ne_zero_of_lt (σ.two_le _))) ⟨by positivity, by bound⟩
    large error w_mem small

/-- **Harnack's inequality on the cover.** Let the bound `σ s` of the `GrowthScale` be at least the
degree and logarithmic height of `Δ`, and put `E = 2 + ‖ξ‖ + |Δ(ξ)|⁻¹`. On the universal covering
`Y` let `0 ≤ f ≤ σ s` be invariant under all deck transformations, and nearly superharmonic on the
discs over the region `E ≤ 2 ^ σ (s + 30)`. Then `f x ≤ f y + 3` for `x`, `y` over the region
`E ≤ 2 ^ σ s`. -/
theorem harnack_of_invariant {f : p.Y → ℝ} (invariant : ∀ (γ : deck p) y, f (γ • y) = f y)
    (mem : ∀ y, f y ∈ Icc 0 (σ s : ℝ))
    (superharmonic : p.IsNearlySuperharmonicBelow (σ (s + 30)) f)
    (hx : p x ∈ p.sublevelSet (σ s)) (hy : p y ∈ p.sublevelSet (σ s)) : f x ≤ f y + 3 := by
  -- Let `h` be the function on the base that `f` induces.
  have := Nonempty.intro x
  let h := f ∘ p.toFun.invFun
  have h_eq (y) : h (p y) = f y := by
    obtain ⟨γ, moves⟩ := p.exists_smul_eq (Function.invFun_eq ⟨y, rfl⟩)
    exact (congrArg f moves).symm.trans (invariant γ y)
  rw [← h_eq, ← h_eq]
  refine harnack_of_mem_sublevelSet bounded (fun _ ↦ mem _) (fun β hβ low ↦ ?_) hx hy
  -- A disc `β` in the base has a lift `c`, and `h ∘ β` agrees with `f ∘ c` on it.
  have centre : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨z, hz⟩ := p.range_eq.ge (low centre).1
  obtain ⟨c, hc, above, -⟩ :=
    exists_lift isOpen_ball (convex_ball 0 1) hβ (fun u hu ↦ (low hu).1) centre hz
  have lifts {u} (hu : u ∈ closedBall 0 2⁻¹) : h (β u) = f (c u) :=
    above (closedBall_subset_ball (by norm_num) hu) ▸ h_eq _
  exact (superharmonic c ⟨hc, low.congr above.symm⟩).of_le_add (by positivity) le_rfl
    (fun u hu ↦ by simp [lifts hu]) (by simp [lifts])

/-! ### Sums over the sheets -/

/-- The set of the sheets of the finite cover `Y / G`. -/
local notation "Sheets" => deck p ⧸ G

/-- **Low points are joined by low paths.** Let `p : Y → ℂⁿ` be the universal covering of the
complement of `Δ = 0`, where `Δ` is an integer polynomial of degree at most `σ s` and `ℓ¹`-norm at
most `2 ^ σ s`, and let `n` be at most the bound `σ.dim s` that the scale sets for dimensions. Two
points of `Y` over points `ξ` with `2 + ‖ξ‖ + |Δ(ξ)|⁻¹ ≤ 2 ^ σ s` are joined by a path in `Y` over
points where this function is at most `2 ^ σ (s + 28)`. Of the `28` steps, `22` bound the critical
values of a smooth exhaustion; the others leave room to compare the two functions. -/
theorem joinedIn_sublevelSet (card : Fintype.card ι ≤ σ.dim s)
    (hx : p x ∈ p.sublevelSet (σ s)) (hy : p y ∈ p.sublevelSet (σ s)) :
    JoinedIn (p ⁻¹' p.sublevelSet (σ (s + 28))) x y := by
  -- The space `Y` covers the base, on which the smooth exhaustion is proper with small critical
  -- values, so the mountain pass lemma applies.
  have low {ξ} (hξ : ξ ∈ p.sublevelSet (σ s)) :
      p.discr.smoothExhaustion ξ ≤ 2 ^ σ (s + 22) := by
    grw [smoothExhaustion_le, hξ.2]
    · exact_mod_cast (by small)
    · exact (exhaustion_pos ..).le
  have joined : JoinedIn {z | p.discr.smoothExhaustion (p z) ≤ 2 ^ σ (s + 22)} x y :=
    p.isQuotientCoveringMap.isCoveringMap.joinedIn_sublevel
      (smooth := p.discr.contDiffOn_smoothExhaustion) (isOpen := p.discr.isOpen_eval_ne_zero)
      (critical := fun _ ↦ Size.smoothExhaustion_lt_of_critical bounded card)
      (proper := p.discr.isCompact_smoothExhaustion_le) (low hx) (low hy)
  refine joined.mono fun z hz ↦ ⟨p.eval_discr_ne_zero z, ?_⟩
  obtain ⟨inv_le, norm_le⟩ := norm_le_of_smoothExhaustion_le (by bound) hz
  show 2 + ‖p z‖ + ‖eval (p z) p.discr‖⁻¹ ≤ _
  grw [inv_le, norm_le]
  exact_mod_cast (by small)

/-- **A nearly superharmonic function has nearly the same values on any two fibres.** Let `Y` be the
universal covering of the complement of `Δ = 0` in `ℂⁿ`, and put `E(ξ) = 2 + ‖ξ‖ + |Δ(ξ)|⁻¹`. Let
the term `σ s` of a fast growing sequence bound the degree and logarithmic height of `Δ` and the
index of the group `G` of deck transformations. Let `F ≥ 0` on `Y` be `G`-invariant, so a function
on the finite cover `Y / G`. Let it have superharmonic majorants that are at most
`1 + |u| + 1 / σ (s + 40)` times its value at the centre, for `|u| ≤ 1 / 2`, on the discs in the
region `E ≤ 2 ^ σ (s + 40)` (`IsNearlySuperharmonicBelow`). Let `x` and `y` lie over the smaller
region `E ≤ 2 ^ σ s`, and let `25 ≤ F y ≤ σ s`. Then `F y` is within `25` of a value of `F` on the
fibre through `x`. These values are the `translate F z x = F (γ⁻¹ x)`, for the cosets `z = γ G` in
the deck group (`Sheets`). The number `25` exceeds four times the loss `3` in Harnack's
inequality. -/
theorem exists_abs_sub_translate_lt [G.FiniteIndex] (degree_le : G.index ≤ σ s)
    {F : p.Y → ℝ} (nonneg : ∀ y, 0 ≤ F y) (invariant : ∀ (γ : G) y, F (γ • y) = F y)
    (superharmonic : p.IsNearlySuperharmonicBelow (σ (s + 40)) F)
    (hx : p x ∈ p.sublevelSet (σ s)) (hy : p y ∈ p.sublevelSet (σ s))
    (range : F y ∈ Icc 25 (σ s : ℝ)) : ∃ z : Sheets, |F y - translate F z x| < 25 := by
  -- The sums `h m` over the fibres of the values cut off at `m` are invariant, bounded and nearly
  -- superharmonic, so by Harnack's inequality they are nearly constant.
  have := Fintype.ofFinite Sheets
  set a := F y
  let h (m : ℝ) (y) := ∑ z : Sheets, min (translate F z y) m
  have close (m) (hm : |m - a| ≤ 25) {u v} (hu : p u ∈ p.sublevelSet (σ s))
      (hv : p v ∈ p.sublevelSet (σ s)) : h m u ≤ h m v + 3 := by
    obtain ⟨m_nonneg, m_le⟩ : 0 ≤ m ∧ m ≤ σ s + 25 := by grind
    have permutes (γ : deck p) (y) : h m (γ • y) = h m y :=
      (Fintype.sum_equiv (MulAction.toPerm γ) _ _ (by simp [translate_smul invariant])).symm
    have mem (y) : h m y ∈ Icc 0 (σ (s + 10) : ℝ) := by
      refine ⟨Finset.sum_nonneg fun _ _ ↦ le_min (nonneg _) m_nonneg, ?_⟩
      calc h m y ≤ ∑ _z : Sheets, m := Finset.sum_le_sum fun _ _ ↦ min_le_right ..
        _ = G.index * m := by simp [Subgroup.index_eq_card]
        _ ≤ σ s * (σ s + 25) := by gcongr
        _ ≤ σ (s + 10) := by small
    have along : p.IsNearlySuperharmonicBelow (σ (s + 40)) (h m) := fun c hc ↦
      .sum fun z _ ↦ (superharmonic _ (hc.smul _)).min_const (by positivity) m_nonneg
    exact harnack_of_invariant (by small) permutes mem along
      (sublevelSet_mono le_self_add hu) (sublevelSet_mono le_self_add hv)
  -- So is their second difference `S`, the sum of a tent function with its peak `25` at `a`. But
  -- `S y ≥ 25`, and `S x = 0` if all values over `x` are far from `a`.
  let tent (v : ℝ) := 2 * min v a - min v (a - 25) - min v (a + 25)
  have tent_eq (v) : tent v = max 0 (25 - |a - v|) := by grind
  let S (y) := ∑ z : Sheets, tent (translate F z y)
  have sum_eq (u) : S u = 2 * h a u - h (a - 25) u - h (a + 25) u := by
    simp [S, tent, h, Finset.mul_sum]
  have peak : 25 ≤ S y := calc
    25 = tent (translate F ((1 : deck p) : Sheets) y) := by
      simp [tent_eq, translate_mk invariant, a]
    _ ≤ S y := Finset.single_le_sum (f := fun z ↦ tent (translate F z y))
      (fun _ _ ↦ by simp [tent_eq]) (Finset.mem_univ _)
  by_contra! far
  have zero : S x = 0 := by simp [S, tent_eq, far]
  linarith [sum_eq x, sum_eq y, close a (by simp) hy hx, close (a - 25) (by simp) hx hy,
    close (a + 25) (by simp) hx hy]

/-- **A theorem of Liouville type on a cover with few sheets.** A continuous, nearly superharmonic
function `g ≥ 0` on `Y` that is large at one point cannot be tiny at another, if any two of
its translates under `G` that are both not tiny at some point are equal as functions. Let `σ s`
bound the size of `Δ` and the number of sheets of `Y / G`, let the dimension be at most `σ.dim s`,
and put `E = 2 + ‖ξ‖ + |Δ(ξ)|⁻¹`. The two points lie in the region `E ≤ 2 ^ σ s`. The hypotheses on
`g` concern a larger region `E ≤ 2 ^ T`, where `T = σ (s + 68)`; large means at least `T`,
and tiny less than `1 / T`. In `ShortSpan` the function `g` is a negative power of the covolume of a
sublattice. -/
theorem inv_le_of_isNearlySuperharmonic [G.FiniteIndex] (card : Fintype.card ι ≤ σ.dim s)
    (degree_le : G.index ≤ σ s) {g : p.Y → ℝ} (nonneg : ∀ y, 0 ≤ g y)
    (continuous : Continuous g) (superharmonic : p.IsNearlySuperharmonicBelow (σ (s + 68)) g)
    (preserves : ∀ (γ : G) y, p y ∈ p.sublevelSet (σ (s + 68)) →
      (σ (s + 68) : ℝ)⁻¹ ≤ g y → (σ (s + 68) : ℝ)⁻¹ ≤ g (γ • y) → ∀ z, g (γ • z) = g z)
    (hx : p x ∈ p.sublevelSet (σ s)) (hy : p y ∈ p.sublevelSet (σ s)) (large : σ (s + 68) ≤ g x) :
    (σ (s + 68) : ℝ)⁻¹ ≤ g y := by
  -- The supremum `F` of the translates, raised by a constant, is invariant and nearly
  -- superharmonic.
  let F (y) := (⨆ γ : G, g (γ • y)) + 3
  have η_le : (σ (s + 68) : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  have F_nonneg (y) : 0 ≤ F y := add_nonneg (iSup_nonneg fun _ ↦ nonneg _) zero_le_three
  have invariant (γ : G) (y) : F (γ • y) = F y := by
    simpa [F, mul_smul] using (mul_right_surjective γ).iSup_comp fun δ ↦ g (δ • y)
  have along : p.IsNearlySuperharmonicBelow (σ (s + 68)) F := fun c hc ↦ by
    refine .iSup_add_three (fun γ : G ↦ superharmonic _ (hc.smul γ)) ⟨by positivity, η_le⟩
      (fun _ _ ↦ nonneg _) fun γ δ le le' u ↦ ?_
    -- If `g (γ ·)` and `g (δ ·)` are not tiny at the centre, then `γ δ⁻¹` preserves `g`.
    have moves (y : p.Y) : (γ * δ⁻¹) • δ • y = γ • y := by simp [mul_smul]
    have equal : g ((γ * δ⁻¹) • δ • c u) = g (δ • c u) :=
      preserves _ (δ • c 0) ((hc.smul δ).mapsTo (by simp)) le' (by rwa [moves]) _
    rwa [moves] at equal
  -- Where `g` is not tiny it attains the supremum: a larger translate is not tiny, so equal.
  have attains (y) (low : p y ∈ p.sublevelSet (σ (s + 28))) (le : (σ (s + 68) : ℝ)⁻¹ ≤ g y) :
      F y = g y + 3 := by
    have greatest (γ : G) : g (γ • y) ≤ g y := le_of_not_gt fun lt ↦ lt.ne' <|
      preserves γ y (sublevelSet_mono (by omega) low) le (le.trans lt.le) y
    exact congrArg (· + 3) (IsGreatest.csSup_eq ⟨⟨1, by simp⟩, forall_mem_range.2 greatest⟩)
  -- If `g y` is tiny, then on a low path `F = g + 3` takes every value `a` in a long interval. Each
  -- is within `25` of a value over `x`.
  by_contra! lt
  obtain ⟨β, low⟩ := joinedIn_sublevelSet bounded card hy hx
  have le_g : σ (s + 28) ≤ g x := le_trans (by small) large
  have covers : Icc (25 : ℝ) (σ (s + 28)) ⊆ ⋃ z : Sheets, ball (translate F z x) 25 := by
    intro a ⟨le_a, a_le⟩
    obtain ⟨v, value⟩ : ∃ v, g (β v) = a - 3 :=
      intermediate_value_univ 0 1 (continuous.comp β.continuous)
        ⟨by simpa using by linarith, by simpa using by linarith⟩
    obtain rfl : F (β v) = a := by linarith [attains _ (low v) (by linarith)]
    exact mem_iUnion.2 <| exists_abs_sub_translate_lt (bounded := by small) (degree_le := by small)
      F_nonneg invariant along (sublevelSet_mono le_self_add hx) (low v) ⟨le_a, a_le⟩
  -- But `σ s` intervals of length `50` do not cover it.
  have := Fintype.ofFinite Sheets
  have length := calc ENNReal.ofReal (σ (s + 28) - 25)
    _ ≤ ∑ z : Sheets, volume (ball (translate F z x) 25) := by
      grw [← volume_Icc, covers, measure_iUnion_fintype_le]
    _ = .ofReal (G.index * (2 * 25)) := by simp [G.index_eq_card, ENNReal.ofReal_mul]
  have long : G.index * (2 * 25 : ℝ) + 26 ≤ σ (s + 28) := by small
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 length]

end UniversalCover
