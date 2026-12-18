import Mathlib

/-!
# The mountain pass lemma on a covering space

This file deforms paths in an open set `U` of a finite-dimensional real vector space into a sublevel
set of a function. Let `φ` be a `C¹` function on `U` with compact sublevel sets, all of whose
critical values are less than `c`.

A map from a compact space to `U` can be deformed into `{φ ≤ c}` so that the points in `{φ ≤ c}`
do not move (`ContDiffOn.exists_homotopicRel_sublevel`). The deformation consists of finitely
many short straight steps against the gradient. Hence each component of `U` meets `{φ ≤ c}`
(`ContDiffOn.exists_mem_connectedComponentIn`), which is used to find balls in the complement of a
real hypersurface. Also, in a path connected covering space of `U`, two points over
`{φ ≤ c}` are joined by a path over `{φ ≤ c}` (`IsCoveringMap.joinedIn_sublevel`).

Reference: Ambrosetti, Rabinowitz, Dual variational methods in critical point theory, 1973; Courant,
1950; Milnor, Morse Theory, 1963 (the deformation lemma).
-/

open Filter Metric Set Topology unitInterval NNReal

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E}
  {φ : E → ℝ} {c : ℝ} (smooth : ContDiffOn ℝ 1 φ U) (isOpen : IsOpen U)
include smooth isOpen

/-- Let `φ` be `C¹` on the open set `U`. There is a continuous vector field on `U` along which `φ`
has a positive derivative at all points that are not critical. -/
theorem ContDiffOn.exists_uphill_field :
    ∃ V : C(U, E), ∀ z : U, fderiv ℝ φ z ≠ 0 → 0 < fderiv ℝ φ z (V z) := by
  -- Take the gradient in a basis `b`. The derivative along it is a sum of squares.
  let b := Module.finBasis ℝ E
  have : Continuous fun z : U ↦ fderiv ℝ φ z :=
    (smooth.continuousOn_fderiv_of_isOpen isOpen le_rfl).domRestrict
  refine ⟨⟨fun z ↦ ∑ i, fderiv ℝ φ z (b i) • b i, by fun_prop⟩, fun z regular ↦ ?_⟩
  have ne : ¬∀ i, fderiv ℝ φ z (b i) = 0 :=
    fun zero ↦ regular (ContinuousLinearMap.coe_injective (b.ext zero))
  simpa [Finset.sum_pos_iff_of_nonneg, mul_self_nonneg] using ne

variable (critical : ∀ z ∈ U, HasFDerivAt φ (0 : E →L[ℝ] ℝ) z → φ z < c)
include critical

/-- Let `φ` be `C¹` on the open set `U` with critical values less than `c`, and let `K ⊆ U` be
compact. There is a continuous vector field `V` on `U` such that for all small `d ≥ 0` and all `z`
in `K` the point `z - √d V z` lies in `U`, and `φ` is at most `max c (φ z - d)` there. -/
theorem ContDiffOn.exists_descent {K : Set U} (compact : IsCompact K) : ∃ V : C(U, E),
    ∀ᶠ d : ℝ≥0 in 𝓝 0, ∀ z ∈ K, z - √d • V z ∈ U ∧ φ (z - √d • V z) ≤ max c (φ z - d) := by
  obtain ⟨V, uphill⟩ := smooth.exists_uphill_field isOpen
  -- By compactness it is enough to treat the pairs `(d, y)` near `(0, z)`, for one `z` in `K`.
  refine ⟨V, compact.eventually_forall_of_forall_eventually fun z _ ↦ ?_⟩
  have smooth_at : ContDiffAt ℝ 1 φ z := smooth.contDiffAt (isOpen.mem_nhds z.2)
  let step (q : ℝ≥0 × U) : E := q.2 - √q.1 • V q.2
  have tendsto : Tendsto step (𝓝 (0, z)) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [step])
  have stays : ∀ᶠ q in 𝓝 (0, z), step q ∈ U := tendsto.eventually (isOpen.mem_nhds z.2)
  obtain below | above := lt_or_ge (φ z) c
  · filter_upwards [stays, tendsto.eventually (smooth_at.continuousAt.eventually_lt_const below)]
      with q mem (lt : φ (step q) < c)
    exact ⟨mem, le_max_of_le_left lt.le⟩
  -- At a high point the increment is `-√d (dφ (V y) + o (1))`, and `dφ (V z) > 0`.
  have derivative := smooth_at.hasStrictFDerivAt_fderiv one_ne_zero
  have regular : fderiv ℝ φ z ≠ 0 := fun zero ↦
    above.not_gt (critical z z.2 (derivative.hasFDerivAt.congr_fderiv zero))
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (uphill z regular) ‖V z‖
  have slope : ∀ᶠ q : ℝ≥0 × U in 𝓝 (0, z), ‖V q.2‖ * ε < fderiv ℝ φ z (V q.2) - √q.1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using small)
  have taylor : ∀ᶠ q in 𝓝 (0, z),
      ‖φ (step q) - φ q.2 - fderiv ℝ φ z (step q - q.2)‖ ≤ ε * ‖step q - q.2‖ :=
    (tendsto.prodMk_nhds continuous_snd.subtype_val.continuousAt).eventually
      (derivative.isLittleO.def pos)
  filter_upwards [stays, slope, taylor] with ⟨d, y⟩ mem slope taylor
  have increment : φ (y - √d • V y) - φ y + √d * fderiv ℝ φ z (V y) ≤ ε * (√d * ‖V y‖) := by
    simpa [step, norm_smul, abs_of_nonneg] using (le_abs_self _).trans taylor
  exact ⟨mem, le_max_of_le_right
    (by linear_combination increment + √d * slope.le - Real.mul_self_sqrt d.coe_nonneg)⟩

variable (proper : ∀ t, IsCompact {z ∈ U | φ z ≤ t})
include proper

/-- **The deformation lemma.** In finite dimension, let `φ` be `C¹` on the open set `U`, with
compact sublevel sets and no critical value `≥ c`. A continuous map `f` from a compact space to `U`
is homotopic to a map `g` into `{φ ≤ c}`, by a homotopy that does not move the points in
`{φ ≤ c}`. -/
theorem ContDiffOn.exists_homotopicRel_sublevel {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (f : C(A, U)) : ∃ g : C(A, U), (∀ a, φ (g a) ≤ c) ∧ f.HomotopicRel g {a | φ (f a) ≤ c} := by
  -- The map lies below a level `t`, where a step against `V` can lower the level by any `d ≤ η`.
  let level : C(U, ℝ) := ⟨_, smooth.continuousOn.domRestrict⟩
  obtain ⟨t, ht⟩ : ∃ t, ∀ a, φ (f a) ≤ t := by
    simpa [bddAbove_def] using! (isCompact_range (level.comp f).continuous).bddAbove
  obtain ⟨V, descent⟩ := smooth.exists_descent isOpen critical
    (IsInducing.subtypeVal.isCompact_preimage' (proper (max c t)) (by simp))
  obtain ⟨η, pos : (0 : ℝ) < η, short⟩ := nhds_bot_basis_Iic.eventually_iff.1 descent
  -- It is enough to lower the level by `η` any number `k` of times.
  suffices ∀ k : ℕ, ∃ g : C(A, U), (∀ a, φ (g a) ≤ max c (t - k * η)) ∧
      f.HomotopicRel g {a | φ (f a) ≤ c} by
    obtain ⟨n, large⟩ := exists_lt_nsmul pos (t - c)
    simpa only [max_eq_left (sub_lt_comm.1 large).le, ← nsmul_eq_mul] using this n
  intro k
  induction k with
  | zero => exact ⟨f, by simp [ht], .refl f⟩
  | succ k ih =>
  -- At the time `s` take a step with `d = min (s η) h` from a point at the height `h` above `c`.
  obtain ⟨g, le, homotopic⟩ := ih
  let h : C(A, ℝ) := level.comp g - .const A c
  let d : C(I × A, ℝ≥0) := ⟨fun q ↦ (min (q.1 * η : ℝ) (h q.2)).toNNReal, by fun_prop⟩
  have d_le (q) : d q ≤ η :=
    Real.toNNReal_le_iff_le_coe.2 (by grw [min_le_left, le_one q.1, one_mul])
  have below (a) : φ (g a) ≤ max c t := by grw [le, sub_le_self t (by positivity)]
  choose mem lower using fun q ↦ short (d_le q) (g q.2) ⟨(g q.2).2, below q.2⟩
  let H : C(I × A, U) := ⟨fun q ↦ ⟨g q.2 - √(d q) • V (g q.2), mem q⟩, by fun_prop⟩
  -- At the time `1` each point has gone down by `η` or reached `c`.
  have low (a) := calc φ (H (1, a))
    _ ≤ max c (φ (g a) - d (1, a)) := lower (1, a)
    _ ≤ max c (φ (g a) - min ↑η (φ (g a) - c)) := by
      gcongr
      simp [d, h, level]
    _ ≤ max c (t - ↑(k + 1) * η) := by grind [le a]
  -- At the time `0`, and where `h ≤ 0`, nothing moves.
  have start (a) : H (0, a) = g a := by simp [H, d]
  have fixed (s a) (low : φ (f a) ≤ c) : H (s, a) = g a := by
    simp [H, d, h, level, ← homotopic.fst_eq_snd low, low]
  exact ⟨H.curry 1, low, homotopic.trans ⟨⟨H, start, fun _ ↦ rfl⟩, fixed⟩⟩

/-- If `φ` is `C¹` on the open set `U`, with compact sublevel sets and no critical value `≥ c`, then
every connected component of `U` has a point with `φ ≤ c`. -/
theorem ContDiffOn.exists_mem_connectedComponentIn {z : E} (hz : z ∈ U) :
    ∃ x ∈ connectedComponentIn U z, φ x ≤ c := by
  obtain ⟨g, low, ⟨H⟩⟩ :=
    smooth.exists_homotopicRel_sublevel isOpen critical proper (.const Unit ⟨z, hz⟩)
  have joined : g () ∈ connectedComponent ⟨z, hz⟩ := pathComponent_subset_component _ ⟨H.evalAt ()⟩
  exact ⟨g (), connectedComponentIn_eq_image hz ▸ mem_image_of_mem _ joined, low ()⟩

/-- **The mountain pass lemma.** In finite dimension, let `φ` be `C¹` on the open set `U`, with
compact sublevel sets and no critical value `≥ c`. In a path connected covering space of `U`, two
points over `{φ ≤ c}` are joined by a path over `{φ ≤ c}`. -/
theorem IsCoveringMap.joinedIn_sublevel [TopologicalSpace Y] [PathConnectedSpace Y] {p : Y → U}
    (hp : IsCoveringMap p) {x x' : Y} (hx : φ (p x) ≤ c) (hx' : φ (p x') ≤ c) :
    JoinedIn {y | φ (p y) ≤ c} x x' := by
  -- Lower the projection of a path `γ` to a path `g`, by a homotopy `H` that fixes the ends.
  obtain ⟨γ⟩ := PathConnectedSpace.joined x x'
  obtain ⟨g, low, ⟨H⟩⟩ := smooth.exists_homotopicRel_sublevel isOpen critical proper
    (.comp ⟨p, hp.continuous⟩ γ.1)
  -- Lift `g` to a path `Γ` from `x`. The lift of `H` fixes the ends too, so `Γ` ends at `x'`.
  obtain ⟨Γ, lifts, source⟩ : ∃ Γ : C(I, Y), p ∘ Γ = g ∧ Γ 0 = x :=
    hp.exists_path_lifts g x (by simp [← H.fst_eq_snd, hx])
  have target : γ 1 = Γ 1 :=
    (hp.liftHomotopyRel H ⟨0, by simpa, by simp [source]⟩ rfl lifts).fst_eq_snd (by simpa)
  exact ⟨⟨Γ, source, by simp [← target]⟩, fun s ↦ congr(φ ($lifts s)).trans_le (low s)⟩
