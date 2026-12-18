import Lib.Analysis.TensorPowerTrick

/-!
# Upper semicontinuous functions with values in `[-∞, ∞)`

This file collects the facts on upper semicontinuous functions `u` from a topological space to the
extended reals that the theory of plurisubharmonic functions needs. The first example is
`ENNReal.log ‖f‖ₑ` for a continuous `f`, which is `log ‖f‖` with the value `-∞` at the zeros of `f`.
Upper semicontinuity is preserved by adding a continuous real function.

The main results concern a compact set `K` on which `u < +∞`, and continuous real functions `φ` and
`q ≥ 0`. If `u ≠ -∞` somewhere on `K`, one can lower `b + φ` until it meets `u`
(`IsCompact.exists_forall_le_add`). If `u < φ` at the zeros of `q` in `K`, then `u < φ + A q` on `K`
for all large `A` (`IsCompact.eventually_lt_add_mul_of_lt_on_zeroSet`): a factor `A` that serves at
one point serves nearby, and compactness gives a common one. In `Lib.Complex.Plurisubharmonic` the
first result serves for the maximum principle and the second for the restriction theorem.
-/

open Filter Topology Set

theorem ENNReal.log_enorm_of_ne_zero {F : Type*} [NormedAddCommGroup F] {a : F}
    (ha : a ≠ 0) : ENNReal.log ‖a‖ₑ = Real.log ‖a‖ := by
  rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr ha)]

theorem ENNReal.log_enorm_le_coe_iff {F : Type*} [NormedAddCommGroup F] {a : F} {t : ℝ} :
    ENNReal.log ‖a‖ₑ ≤ t ↔ ‖a‖ ≤ t.exp := by
  rw [← EReal.exp_le_exp_iff, ENNReal.exp_log, EReal.exp_coe, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff t.exp_nonneg]

/-- An extended real number that is at most `a + ε C` for every `ε > 0` is at most `a`. -/
theorem EReal.le_coe_of_forall_pos_le_add_mul {x : EReal} {a : ℝ} (C : ℝ)
    (h : ∀ ε > 0, x ≤ (a + ε * C : ℝ)) : x ≤ a := by
  simpa using le_apply_zero h (continuous_coe_real_ereal.comp (by fun_prop))

variable {X : Type*} [TopologicalSpace X] {u : X → EReal} {φ q : X → ℝ} {K : Set X} {x : X}

/-- Adding a real function that is continuous at `x` preserves upper semicontinuity at `x`. -/
theorem UpperSemicontinuousAt.add_coe (hu : UpperSemicontinuousAt u x) (hφ : ContinuousAt φ x) :
    UpperSemicontinuousAt (fun y ↦ u y + φ y) x :=
  hu.add' (continuous_coe_real_ereal.continuousAt.comp hφ).upperSemicontinuousAt
    (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))

/-- If `u` is upper semicontinuous at `x`, `φ` is continuous at `x` and `u x < φ x`, then `u < φ`
near `x`. -/
theorem UpperSemicontinuousAt.eventually_lt_coe (hu : UpperSemicontinuousAt u x)
    (hφ : ContinuousAt φ x)
    (lt : u x < φ x) : ∀ᶠ y in 𝓝 x, u y < φ y := by
  obtain ⟨b, lt_b, b_lt⟩ := exists_between lt
  filter_upwards
    [hu b lt_b, (EReal.tendsto_coe.2 hφ).eventually_const_lt b_lt] with y using lt_trans

/-- Let `K` be compact. Suppose that for each `y ∈ K` the property `P a z` holds for all `z` near
`y` and all `a` far enough along the filter `l`. Then `P a` holds on all of `K` for all `a` far
enough along `l`. -/
theorem IsCompact.eventually_forall_mem {α : Type*} (hK : IsCompact K) {l : Filter α}
    {P : α → X → Prop}
    (locally : ∀ y ∈ K, ∀ᶠ p in l ×ˢ 𝓝 y, P p.1 p.2) : ∀ᶠ a in l, ∀ y ∈ K, P a y :=
  (hK.mem_prod_nhdsSet_of_forall locally |> Eventually.curry).mono fun _ ↦
    Eventually.self_of_nhdsSet

variable (hK : IsCompact K) (hu : ∀ x ∈ K, UpperSemicontinuousAt u x ∧ u x ≠ ⊤)
  (hφ : ∀ x ∈ K, ContinuousAt φ x)
include hK hu hφ

/-- A continuous function can be lowered from `+∞` until it meets an upper semicontinuous one. At
the points of a compact set `K` let `u < +∞` be upper semicontinuous and `φ` continuous, with
`u ≠ -∞` somewhere. Then some `b + φ` lies above `u` on `K` and meets it at a point `y`. -/
theorem IsCompact.exists_forall_le_add (hx : x ∈ K) (ne : u x ≠ ⊥) :
    ∃ y ∈ K, ∃ b, u y = (b + φ y : ℝ) ∧ ∀ z ∈ K, u z ≤ (b + φ z : ℝ) := by
  -- The maximum of `u - φ` is attained, and it is finite.
  have usc : UpperSemicontinuousOn (fun y ↦ u y - φ y) K :=
    fun y hy ↦ ((hu y hy).1.add_coe (hφ y hy).neg).upperSemicontinuousWithinAt K
  obtain ⟨y, hy, max⟩ := usc.exists_isMaxOn ⟨x, hx⟩ hK
  have ne_bot : u y ≠ ⊥ := fun bot ↦ ne (by simpa [bot, sub_eq_add_neg] using max hx)
  lift u y to ℝ using ⟨(hu y hy).2, ne_bot⟩ with a eq
  have above (z) (hz : z ∈ K) : u z ≤ (a - φ y + φ z : ℝ) := by
    simpa [EReal.sub_le_iff_le_add, eq] using max hz
  exact ⟨y, hy, a - φ y, by simp [eq], above⟩

/-- **Penalty lemma.** At the points of a compact set `K` let `u` be upper semicontinuous and not
`+∞`, and let `φ` and `q` be continuous, where `q ≥ 0` everywhere. If `u < φ` at the zeros of `q`
in `K`, then `u < φ + A q` on all of `K` for all large `A`. -/
theorem IsCompact.eventually_lt_add_mul_of_lt_on_zeroSet (hq : ∀ x ∈ K, ContinuousAt q x)
    (hq₀ : ∀ x, 0 ≤ q x) (hlt : ∀ x ∈ K, q x = 0 → u x < φ x) :
    ∀ᶠ A : ℝ in atTop, ∀ x ∈ K, u x < (φ x + A * q x : ℝ) := by
  -- A factor `A₀` that serves `x` serves the points near `x`, and so do larger factors.
  refine hK.eventually_forall_mem fun x hx ↦ ?_
  obtain ⟨A₀, lt⟩ : ∃ A₀ : ℝ, u x < (φ x + A₀ * q x : ℝ) := by
    obtain zero | ne_zero := eq_or_ne (q x) 0
    · exact ⟨0, by simpa using hlt x hx zero⟩
    obtain ⟨c, hc, -⟩ := EReal.exists_between_coe_real (hu x hx).2.lt_top
    exact ⟨(c - φ x) / q x, by simpa [ne_zero, -EReal.coe_add] using hc⟩
  have near : ∀ᶠ y in 𝓝 x, u y < (φ y + A₀ * q y : ℝ) :=
    (hu x hx).1.eventually_lt_coe ((hφ x hx).add ((hq x hx).const_mul A₀)) lt
  filter_upwards [(eventually_ge_atTop A₀).prod_mk near] with (A, y) ⟨le, lt⟩
  grw [lt, le]
  exact hq₀ y
