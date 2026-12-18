import Lib.Topology.ProperCovering

/-!
# Moving points in the plane, and lifts of homotopic paths

This file is the topological step that takes Riemann's existence theorem from one variable to
several (`Lib.Complex.Multivalued.RiemannExistence`). If finitely many points of `ℂ` move
continuously and stay distinct, a continuous family of injective maps of the plane follows them
(`Complex.exists_isotopy_extension`, a weak form of isotopy extension). It carries along a path that
joins two of the points and avoids the others (`Complex.exists_moving_path`). In a family of curves
that all pass through one point at the end of the path, the moving path sweeps out a homotopy, which
pushes a loop into one curve (`Continuous.exists_homotopicRel_of_family`). In a covering space,
lifts of homotopic paths that start at the same point end at the same point
(`IsCoveringMapOn.eq_of_homotopicRel`).

Reference: isotopy extension and braid monodromy as in Zariski–van Kampen; cf. Grothendieck,
Raynaud, Revêtements étales et groupe fondamental (SGA 1), 1971.
-/

open Filter Function Metric Set Topology

variable {X V ι : Type*} [TopologicalSpace X] [TopologicalSpace V]

local notation "I" => unitInterval

/-! ### Motions of the plane -/

/-- For `ρ > 0` there is a map `h (b, c, t)`, jointly continuous in two finite families `b`, `c` of
points of `ℂ` and in `t ∈ ℂ`, with the following property. If the `b i` are more than `ρ` apart and
`∑ |b j - c j| < ρ`, then `h (b, c, ·)` is injective and sends each `b i` to `c i`. -/
theorem Complex.exists_injective_extension_of_sum_dist_lt [Fintype ι] {ρ : ℝ} (pos : 0 < ρ) : ∃ h :
    C((ι → ℂ) × (ι → ℂ) × ℂ, ℂ), ∀ b c,
    (∀ i j, i ≠ j → ρ < dist (b i) (b j)) → ∑ j, dist (b j) (c j) < ρ →
      Injective (h ⟨b, c, ·⟩) ∧ ∀ i, h (b, c, b i) = c i := by
  -- Add the displacements `ρ d` times tents `φ / ρ` of radius `ρ` about the points of `b`.
  let φ (b : ι → ℂ) (j t) := max (ρ - dist t (b j)) 0
  let d (b c : ι → ℂ) (j) := (c j - b j) / ρ
  let δ (b c t) := ∑ j, φ b j t • d b c j
  refine ⟨⟨fun (b, c, t) ↦ t + δ b c t, by fun_prop⟩, fun b c apart small ↦ ?_⟩
  -- At `b i` only one tent is not zero.
  have value (i) : δ b c (b i) = c i - b i :=
    calc δ b c (b i) = φ b i (b i) • d b c i :=
          Fintype.sum_eq_single i fun j ne ↦ by simp [φ, (apart i j ne.symm).le]
      _ = c i - b i := by simp [φ, d, pos.le, pos.ne', mul_div_cancel₀]
  -- The `φ` have slope one, so the added term is a contraction.
  have slope (j) : LipschitzWith 1 (φ b j) := by
    simpa using ((LipschitzWith.const ρ).sub (.dist_left (b j))).max_const 0
  have lipschitz : LipschitzWith (∑ j, ‖d b c j‖₊) (δ b c) := .of_dist_le_mul fun s t ↦ by
    grw [dist_sum_sum_le, dist_pair_smul, (slope _).dist_le_mul]
    simp [Finset.mul_sum, mul_comm]
  have lt_one : ∑ j, ‖d b c j‖₊ < 1⁻¹ := by
    simpa [d, ← NNReal.coe_lt_coe, ← Finset.sum_div, div_lt_one, abs_of_pos, pos, ← dist_eq_norm']
  exact ⟨(AntilipschitzWith.id.add_lipschitzWith lipschitz lt_one).injective, by simp [value]⟩

/-- **A weak form of isotopy extension.** If finitely many points `b τ i` of `ℂ` move continuously
and stay distinct, then there is a continuous family of injective maps `h (τ, ·)` of `ℂ` that send
`b 0 i` to `b τ i`. They are not claimed to be onto, nor `h (0, ·)` to be the identity. -/
theorem Complex.exists_isotopy_extension [Finite ι] {b : I → ι → ℂ} (hb : Continuous b)
    (injective : ∀ τ, Injective (b τ)) :
    ∃ h : C(I × ℂ, ℂ), ∀ τ, Injective (h ⟨τ, ·⟩) ∧ ∀ i, h (τ, b 0 i) = b τ i := by
  -- By compactness the points stay more than some `ρ > 0` apart.
  have := Fintype.ofFinite ι
  have apart : ∀ᶠ ρ in 𝓝 0, ∀ i j, i ≠ j → ∀ τ ∈ univ, ρ < dist (b τ i) (b τ j) := by
    simp only [eventually_all]
    exact fun i j ne ↦ isCompact_univ.eventually_forall_of_forall_eventually fun τ _ ↦
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (dist_pos.2 ((injective τ).ne ne))
  obtain ⟨ρ, pos, apart⟩ := apart.exists_gt
  obtain ⟨g, hg⟩ := exists_injective_extension_of_sum_dist_lt (ι := ι) pos
  -- If the motion up to the time `S` extends, so does the motion up to a time `T` near `S`.
  let Extends (T) := ∃ h : C(I × ℂ, ℂ), ∀ τ, Injective (h ⟨τ, ·⟩) ∧ ∀ i, h (τ, b 0 i) = b (T * τ) i
  have step (S T) (small : ∀ τ ∈ univ, ∑ j, dist (b (S * τ) j) (b (T * τ) j) < ρ) : Extends S →
      Extends T := by
    rintro ⟨h, hh⟩
    refine ⟨⟨fun z ↦ g (b (S * z.1), b (T * z.1), h z), by fun_prop⟩, fun τ ↦ ?_⟩
    obtain ⟨injective, follows⟩ := hg _ _ (apart · · · _ trivial) (small τ trivial)
    exact ⟨injective.comp (hh τ).1, by simp [hh, follows]⟩
  have near (S) : ∀ᶠ T in 𝓝 S, ∀ τ ∈ univ, ∑ j, dist (b (S * τ) j) (b (T * τ) j) < ρ :=
    isCompact_univ.eventually_forall_of_forall_eventually fun τ _ ↦
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  -- So `Extends` is locally constant on the connected interval. Up to the time `0` nothing moves.
  have constant : IsLocallyConstant Extends := (IsLocallyConstant.iff_eventually_eq _).2 fun S ↦
    (near S).mono fun T small ↦
      propext ⟨step T S (by simpa only [dist_comm] using small), step S T small⟩
  simpa only [Extends, one_mul] using (constant.apply_eq_of_preconnectedSpace 0 1).mp
    ⟨.snd, fun τ ↦ ⟨injective_id, by simp⟩⟩

/-- **A path can be carried along.** Let finitely many points `b τ i` move continuously in the plane
and stay apart. Two of them are joined at each time `τ` by a path `t (τ, ·)` that moves continuously
and avoids the others, those with `i ∈ J`. -/
theorem Complex.exists_moving_path [Finite ι] {b : I → ι → ℂ} (hb : Continuous b)
    (apart : ∀ τ, Injective (b τ)) {J : Set ι} {i₀ i₁ : ι} (h₀ : i₀ ∉ J) (h₁ : i₁ ∉ J) :
    ∃ t : C(I × I, ℂ), (∀ τ, t (τ, 0) = b τ i₀) ∧ (∀ τ, t (τ, 1) = b τ i₁) ∧
      ∀ η, t η ∉ b η.1 '' J := by
  -- Take such a path `γ` at the start, and an isotopy `h` that follows all points.
  have connected : IsPathConnected (b 0 '' J)ᶜ :=
    (toFinite _).countable.isPathConnected_compl_of_one_lt_rank (by simp)
  obtain ⟨γ, avoids⟩ := connected.joinedIn _ (mt (apart 0).mem_set_image.1 h₀) _
    (mt (apart 0).mem_set_image.1 h₁)
  choose h injective follows using exists_isotopy_extension hb apart
  refine ⟨⟨fun (τ, r) ↦ h (τ, γ r), by fun_prop⟩, fun τ ↦ by simpa using follows τ i₀,
    fun τ ↦ by simpa using follows τ i₁, fun η ⟨i, hi, eq⟩ ↦ ?_⟩
  exact avoids η.2 ⟨i, hi, injective η.1 ((follows η.1 i).trans eq)⟩

/-! ### Loops -/

/-- **A loop can be pushed into one curve of a family** (Zariski, Lefschetz). Let the curves
`t ↦ Φ (m, t)` in `V` all pass through one point `c` at `t = 1`, and let `μ` be a loop of parameters
`m`. Let a path `t (τ, ·)` from `0` to `1` move continuously, such that the curves of `μ τ` stay in
a set `U` along it. Then the loop `f = Φ (μ ·, 0)` is homotopic in `U` to a loop `g` on the first
curve, the image of a loop `s` in `ℂ`. -/
theorem Continuous.exists_homotopicRel_of_family {Φ : X × ℂ → V} (hΦ : Continuous Φ) {c : V}
    (through : ∀ m, Φ (m, 1) = c) {m : X} (μ : Path m m) {t : C(I × I, ℂ)}
    (start : ∀ τ, t (τ, 0) = 0) (finish : ∀ τ, t (τ, 1) = 1) {U : Set V}
    (mem : ∀ η, Φ (μ η.1, t η) ∈ U) :
    ∃ (s : Path (0 : ℂ) 0) (f g : C(I, U)), f.HomotopicRel g {0, 1} ∧
      ∀ r, f r = Φ (μ r, 0) ∧ g r = Φ (m, s r) := by
  -- The values of `Φ` along these paths form a square `F` in `U`. Its side `t = 0` is homotopic to
  -- the path `α` along the other sides, which lie on the first curve.
  let F : C(I × I, U) := ⟨fun η ↦ ⟨Φ (μ η.1, t η), mem η⟩, by fun_prop⟩
  let across (τ : I) := (Path.refl τ).prod .id
  let along (r : I) := Path.id.prod (.refl r)
  let α := (across 0).trans ((along 1).trans (across 1).symm)
  have : ContractibleSpace I := (convex_Icc 0 1).contractibleSpace (by simp)
  have homotopic : (along 0).1.HomotopicRel α.1 {0, 1} := SimplyConnectedSpace.paths_homotopic ..
  have others (η) (mem : η ∈ range α) : Φ (μ η.1, t η) = Φ (m, t η) := by
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at mem
    obtain ⟨r, rfl⟩ | ⟨τ, rfl⟩ | ⟨r, rfl⟩ := mem
    · simp [across]
    · simp [along, finish, through]
    · simp [across]
  let s : Path (0 : ℂ) 0 := (α.map t.continuous).cast (start 0).symm (start 1).symm
  exact ⟨s, F.comp (along 0).1, F.comp α.1, homotopic.comp_continuousMap F,
    fun r ↦ ⟨congr(Φ (μ r, $(start r))), others _ ⟨r, rfl⟩⟩⟩

/-- Let `p` be a covering map over `T`, and let `π` map `U` to `T`. If two paths `f`, `g` are
homotopic in `U` with fixed ends, then lifts of `π ∘ f` and `π ∘ g` that start at the same point end
at the same point. -/
theorem IsCoveringMapOn.eq_of_homotopicRel {p : X → V} {T : Set V} (hp : IsCoveringMapOn p T)
    {A : Type*} [TopologicalSpace A] {U : Set A} {f g : C(I, U)}
    (homotopic : f.HomotopicRel g {0, 1}) {π : A → V} (hπ : Continuous π) (mem : MapsTo π U T)
    {a x x' : X} (u : Path a x) (u' : Path a x')
    (hu : ∀ s, p (u s) = π (f s)) (hu' : ∀ s, p (u' s) = π (g s)) : x = x' := by
  -- The lifts lie over `T`, where `p` is a covering. So they are homotopic with fixed ends.
  let v : C(I, p ⁻¹' T) := ⟨fun s ↦ ⟨u s, show p _ ∈ T from hu s ▸ mem (f s).2⟩, by fun_prop⟩
  let v' : C(I, p ⁻¹' T) := ⟨fun s ↦ ⟨u' s, show p _ ∈ T from hu' s ▸ mem (g s).2⟩, by fun_prop⟩
  have lifted : v.HomotopicRel v' {0, 1} := by
    rw [hp.isCoveringMap_restrictPreimage.homotopicRel_iff_comp ⟨0, by simp, by simp [v, v']⟩]
    convert homotopic.comp_continuousMap ⟨_, hπ.restrict mem⟩ <;> ext s
    exacts [hu s, hu' s]
  simpa [v, v'] using lifted.fst_eq_snd (x := 1) (by simp)
