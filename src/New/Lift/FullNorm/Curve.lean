import New.Lift.FullNorm.Rules

/-!
# The curve through the digit points of jets

This file joins the digit points of a pencil of random vectors over a number field `F` into one
family over `ℙ¹`. Points of the cone `A` (`FiltrationCone`) are limits of weighted flags over `F`. A
*limit bundle filtration* is a limit of filtrations of a trivial bundle on `ℙ¹` by subbundles, with
fibres in `A`. Let `X`, `Y` be random vectors over `𝓞 F`; the *jets* (Taylor coefficients) of
`W = X + Y T` are `(X + u Y, Y)` at an integer `u` and `(Y, X)` at `∞`. The *digit point* `x_u ∈ A`
(`digitPoint`) gives the `i`-th base-`P` digits of `X + u Y` and `Y`, for large primes `P`, weights
`aᵢ(μ)`, `cᵢ(μ)`, functions of `μ > 0` with `a₀ ≥ c₀ ≥ a₁ ≥ ⋯` (*interlaced*). At *full norm*
(`HasFullNorm`) the jets act like uniform residues, and `‖x_u‖` is the `L²` norm `ρ` of `(a, c)`. A
point `y ∈ A`, put at `s` as a parabolic weight, is a *condition* of value `b` if a criterion on
digit weights predicts that it raises the parabolic degree by at least `b`
(`IsLocalDegreeCondition`).

Main result (`exists_isJetCurve`): let `W` have full norm for one weight `θ` on all coordinates, and
let `a` vanish where `θ` is not one. Then all jets have full norm, some limit bundle filtration has
the fibres `x_u`, and for conditions at distinct points its parabolic degree is at least `∑ b - Δ`,
with `Δ = ∑ ∫ (a - c) dμ`. Idea: for small `t` the `t x_u` are conditions of the largest possible
value `t ρ²`. So the Harder–Narasimhan filtrations of the `t x_i` at `i = n, …, 2 n`, divided by
`(n + 1) t`, have norm nearly `ρ` (`HasFullNorm.le_inner_fibre_hnFiltration`) and form a Cauchy
sequence. If `a - c ≤ μ` and the curve has degree at least `Δ` modulo a prime, fibres at congruent
integers have the same local pairing (`IsJetCurve.samePairing_fibre`). Used in `Shear` and
`Zeta.HeightUpperBound.Tree.FourLines`.
-/

open ParabolicBundle LimitBundleFiltration CatZeroCone NumberField Filter Finset ModP
  DigitProfile Discrete
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

/-- A sequence `u` is Cauchy if `b k → 0` and, for each `k`, `dist (u n) (u k) ^ 2 ≤ b k` for all
large `n`. -/
theorem cauchySeq_of_eventually_dist_sq_le {X : Type*} [PseudoMetricSpace X] {u : ℕ → X} {b : ℕ → ℝ}
    (near : ∀ k, ∀ᶠ n in atTop, dist (u n) (u k) ^ 2 ≤ b k) (limit : Tendsto b atTop (𝓝 0)) :
    CauchySeq u := by
  refine Metric.cauchySeq_iff.2 fun ε pos => ?_
  obtain ⟨k, small⟩ := (limit.eventually_lt_const (pow_pos (half_pos pos) 2)).exists
  obtain ⟨N, late⟩ := eventually_atTop.1 <| (near k).mono fun n le =>
    lt_of_pow_lt_pow_left₀ 2 (half_pos pos).le (le.trans_lt small)
  exact ⟨N, fun m hm n hn => by
    grw [dist_triangle_right _ _ (u k), late m hm, late n hn, add_halves]⟩

namespace FiltrationCone

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {a c : κ → DigitProfile} {W : SampleSpace → κ ⊕ κ → 𝓞 F} {Ω : LimitBundleFiltration A}

-- The digit point of `(X + u Y, Y)`, the norm and the degree bound, the conditions `(s, y, b)`.
local notation "x" u:max =>
  digitPoint (A := A) (Sum.elim a c) (taylorCoordsAt (OnePoint.some u) ∘ W)
local notation "ρ" => profileNorm (Sum.elim a c)
local notation "Δ" =>
  SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords κ)
local notation "IsCondition" s:max y:max b:max =>
  IsLocalDegreeCondition (A := A) (linearPolynomialCoords κ) (Sum.elim a c) W s b y

variable (a c W Ω) in
/-- The limit bundle filtration `Ω` over `F` is a *curve of jets* of the random linear polynomials
`W = X + Y T` for the interlaced, compactly supported weights `a`, `c` (`IsPencilProfile`). The
Taylor coefficients `(X + u Y, Y)` have full norm, and the fibres of `Ω` are their digit points
`x_u` (`digitPoint`). Like a mean of the `x_u`, it satisfies their common lower bounds for inner
products with constants. It has finite degree, and for conditions `(s, y, b)` at distinct
points (`IsLocalDegreeCondition`) its parabolic degree is at least `∑ b - Δ` (`MeetsConditions`),
where `Δ = ∑ ∫ (a - c) dμ`. It replaces over `F` the osculating curve of uniform polynomials modulo
a prime (`SpectralMeasure.OsculatingCurve`). Picture, without a limit: put the weight `1` on the
line subbundle `𝒪(-1) ⊆ 𝒪²` spanned by `(1, T)`. The fibre at `u` is the line of `(1, u)`, the
degree is `1 / 2`, and `t` times the fibre has the local parabolic degree `(min t 1) / 2`, since
dimensions are divided by `2`. -/
structure IsJetCurve : Prop extends IsPencilProfile a c,
    Ω.MeetsConditions (fun s y b => IsCondition s y b) Δ where
  /-- The Taylor coefficients at all integers and at infinity have full norm for `(a, c)`. -/
  full s : A.HasFullNorm (Sum.elim a c) (taylorCoordsAt s ∘ W)
  /-- The fibre at an integer `u` is the digit point `x_u` of `(X + u Y, Y)`. -/
  fibre_eq (u : 𝓞 F) : Ω.fibre (u : F) = x u
  /-- If `b ≤ ⟪x_u, o⟫` for all integers `u`, then `b ≤ ⟪Ω, const o⟫`, where `const o` is the
  filtration by constant subbundles given by `o`. -/
  le_inner {o b} : (∀ u : 𝓞 F, b ≤ ⟪x u, o⟫) → b ≤ ⟪Ω, const o⟫

/-- A curve of jets has the norm `ρ` of the weights, which is the norm of its fibres `x_u`. -/
theorem IsJetCurve.norm_eq (h : IsJetCurve a c W Ω) : ‖Ω‖ = ρ := by
  rw [← Ω.norm_fibre (0 : 𝓞 F), h.fibre_eq, (h.full _).norm_eq]

/-- For large `n`, no natural number `k ≥ n` equals a given point `s` of `𝓞 F ∪ {∞}`. -/
theorem eventually_natCast_ne (s : OnePoint (𝓞 F)) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≥ n, ((k : 𝓞 F) : OnePoint (𝓞 F)) ≠ s := by
  rw [eventually_forall_ge_atTop, ← Nat.cofinite_eq_atTop]
  exact natCast_injective.tendsto_cofinite.eventually (eventually_cofinite_ne s)

/-- **At full norm a curve passes through the digit points.** Let `W` have full norm for one
profile `θ` on all coordinates, and let the weights `a`, `c` be interlaced, with `a` under `θ`
(`IsSupportedIn`). Then there is a limit bundle filtration `Ω` over `F` whose fibre at each integer
`u` is the digit point `x_u`, with the bounds for inner products and parabolic degree of
`IsJetCurve`. -/
theorem exists_isJetCurve {θ : DigitProfile} (constant : A.HasFullNorm (fun _ => θ) W)
    (ha : ∀ k, (a k).IsSupportedIn θ) (interlaced : ∀ k, Interlaced (a k) (c k)) :
    ∃ Ω, IsJetCurve (A := A) a c W Ω := by
  -- As `c ≤ a`, both weights lie under `θ`, so all Taylor coefficients have full norm for them.
  have inside : ∀ k, (Sum.elim a c k).IsSupportedIn θ :=
    Sum.rec ha fun k => (ha k).of_le (interlaced k).le
  have full (s) : A.HasFullNorm (Sum.elim a c) (taylorCoordsAt s ∘ W) :=
    (constant.chart_comp s).of_isSupportedIn inside
  -- For small `t > 0` the points `t x_u` are conditions of the largest possible value `t ρ²`.
  obtain ⟨t, pos, small⟩ :=
    (linearPolynomialCoords κ).exists_hasSmallGaps (full .infty).isCompactlySupported
  have contact (u : 𝓞 F) : IsCondition u (t • x u) (t * ρ ^ 2) := by
    rw [← digitPoint_smul, profileNorm_sq, ← profileInner_smul_right]
    exact ((full u).of_le_smul fun _ => le_rfl).isLocalDegreeCondition_digitPoint small
  have norm_eq (u : 𝓞 F) : ‖x u‖ = ρ := (full u).norm_eq
  -- Let `ζ n` be the mean of the `x_i` at the nodes `n, …, 2 n`, of total weight `M n → ∞`.
  let node (n : ℕ) (i : Fin (n + 1)) : 𝓞 F := (n + i : ℕ)
  have nodes (n : ℕ) : Function.Injective fun i => (node n i : OnePoint (𝓞 F)) :=
    natCast_injective.comp ((add_right_injective n).comp Fin.val_injective)
  let ζ (n : ℕ) := meanHNFiltration (fun i => x (node n i)) (markedPointEmbedding (nodes n)) t
  let M (n : ℕ) : ℝ := Fintype.card (Fin (n + 1)) * t
  have vanishes (b : ℝ) : Tendsto (b / M ·) atTop (𝓝 0) := by
    simpa [M, div_mul_eq_div_div_swap, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (b / t)).comp (tendsto_add_atTop_nat 1)
  have finite (n) : (ζ n).HasFiniteDegree :=
    ⟨_, (isGradientOn_hnFiltration ..).mem.degreeLE.smul _⟩
  have short (n) : ‖ζ n‖ ≤ ρ := norm_meanHNFiltration_le pos.ne' _ fun _ => (norm_eq _).le
  -- Late means nearly meet given conditions: apply the degree bound at a further integer `u`.
  have meets {C : Type} [Fintype C] {s z b : C → _}
      (tests : ∀ w, IsCondition (s w) (z w) (b w)) (apart : s.Injective) :
      ∀ᶠ n in atTop, ∑ w, b w - Δ - (∑ w, ‖z w‖) ^ 2 / M n ≤
        parabolicDegree (markedPointEmbedding apart) z (ζ n) := by
    filter_upwards [eventually_all.2 fun w => eventually_natCast_ne (s w)] with n far
    -- Join the tests to the conditions `t x_i` at the nodes. The filtration `h` of all is long.
    let σ := Sum.elim (fun i => (node n i : OnePoint (𝓞 F))) s
    let y := Sum.elim (fun i => t • x (node n i)) z
    let β := Sum.elim (fun _ : Fin (n + 1) => t * ρ ^ 2) b
    have conditions : ∀ v, IsCondition (σ v) (y v) (β v) :=
      Sum.forall.2 ⟨fun _ => contact _, tests⟩
    have all : σ.Injective := (nodes n).sumElim apart fun i w => far w _ le_self_add
    -- The finitely many points `σ v` miss some integer `u`.
    obtain ⟨u, off⟩ : ∃ u : 𝓞 F, ∀ v, σ v ≠ u := by
      simpa using ((Set.finite_range σ).preimage OnePoint.coe_injective.injOn).exists_notMem
    let h := hnFiltration (markedPointEmbedding all) y
    refine le_parabolicDegree_meanHNFiltration (ν := markedPointEmbedding all) pos.ne'
      (fun _ => (norm_eq _).ge) ?_
    calc ∑ i, t * ‖x (node n i)‖ ^ 2 + (∑ w, b w - Δ)
      _ = ∑ v, β v - Δ := by simp [β, norm_eq, add_sub_assoc]
      _ ≤ ⟪x u, h.fibre (u : F)⟫ := (full u).le_inner_fibre_hnFiltration (fun _ => rfl)
        (notMem_range_markedPointEmbedding all off) (.linear interlaced) conditions
      _ ≤ ρ * ‖h‖ := by grw [inner_le_norm_mul_norm, norm_fibre, norm_eq]
  -- So a late mean is near `ζ k`, whose weights are conditions, and the means converge.
  have near (k : ℕ) : ∀ᶠ n in atTop, dist (ζ n) (ζ k) ^ 2 ≤ 2 * (Δ + 1) / M k := by
    filter_upwards [meets (fun _ => contact _) (nodes k),
      (vanishes _).eventually_le_const one_pos] with n degree error
    refine dist_meanHNFiltration_sq_le pos.ne' (finite n) (short n) (fun _ => (norm_eq _).le)
      (le_trans ?_ degree)
    grw [error, sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by push_cast; ring)
  obtain ⟨Ω, limit : Tendsto ζ atTop (𝓝 Ω)⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_eventually_dist_sq_le near (vanishes _))
  -- Lower bounds for the parabolic degree, together with finite degree, pass to the limit.
  have closed {C : Type} [Fintype C] {s z b : C → _}
      (tests : ∀ w, IsCondition (s w) (z w) (b w)) (apart : s.Injective) :
      Ω.HasFiniteDegree ∧ ∑ w, b w - Δ - 0 ≤ parabolicDegree (markedPointEmbedding apart) z Ω :=
    (isClosed_le_parabolicDegree ..).mem_of_tendsto
      (limit.prodMk_nhds ((vanishes _).const_sub _))
      ((meets tests apart).mono fun n le => ⟨finite n, le⟩)
  refine ⟨Ω, {
    interlaced, full
    compact := (full .infty).isCompactlySupported.comp .inl
    finite := (closed (s := Empty.elim) (z := nofun) (b := nofun) nofun nofun).1
    sum_sub_le _ _ _ _ _ tests apart := by simpa using (closed tests apart).2
    le_inner le := ge_of_tendsto' (limit.coneInner tendsto_const_nhds) fun _ =>
      le_inner_meanHNFiltration pos.ne' fun _ => le _
    fibre_eq u := ?_ }⟩
  -- The degree bound at `u` for the weights of `ζ n` says that its fibre is near `x_u`.
  have through : ∀ᶠ n in atTop, dist (x u) ((ζ n).fibre (u : F)) ^ 2 ≤ 2 * Δ / M n := by
    filter_upwards [eventually_natCast_ne (u : OnePoint (𝓞 F))] with n far
    have fibre_le := ((ζ n).norm_fibre u).trans_le (short n)
    let h := hnFiltration (markedPointEmbedding (nodes n)) fun i => t • x (node n i)
    have long : M n * ρ ^ 2 - Δ ≤ ⟪x u, h.fibre (u : F)⟫ := by
      have off := notMem_range_markedPointEmbedding (nodes n) fun i => far _ le_self_add
      simpa [M, mul_assoc] using (full u).le_inner_fibre_hnFiltration (fun _ => rfl) off
        (.linear interlaced) fun _ => contact _
    -- The mean `ζ n` is `h` divided by `M n`.
    simp only [ζ, meanHNFiltration, fibre_smul] at fibre_le ⊢
    exact dist_inv_smul_sq_le (by positivity) (norm_eq _).le fibre_le long
  have fibres : Tendsto (fun n => (ζ n).fibre (u : F)) atTop (𝓝 (Ω.fibre u)) :=
    ((continuous_fibre _).tendsto _).comp limit
  have zero : dist (x u) (Ω.fibre u) ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.dist fibres).pow 2) (vanishes _) through
  simpa [eq_comm] using zero

/-- **Fibres at congruent points have the same local pairing.** Let `Ω` be a curve of jets for
weights with small gaps (`HasSmallGaps`: `a - c ≤ μ`), and let its reduction at the prime `v` have
degree at least `Δ`. Let `β = v.pairing` be the local pairing at `v`, the inner product refined by
the `v`-adic closeness of flags: `⟪η, y⟫ ≤ β(η, y) ≤ ⟪η̄, ȳ⟫`, a bar denoting reduction. Then
`β(η, Ω(s)) = β(η, Ω(s'))` for all `η` and all integers `s ≡ s'` modulo `v`. -/
theorem IsJetCurve.samePairing_fibre (h : IsJetCurve a c W Ω)
    (small : (linearPolynomialCoords κ).HasSmallGaps (Sum.elim a c))
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (good : Δ ≤ (v.redBundleFiltration Ω).degree)
    {s s' : 𝓞 F} (congr : v.toResidue s = v.toResidue s') :
    v.pairing.SamePairing (Ω.fibre (s : F)) (Ω.fibre (s' : F)) := by
  -- Both pairings with `η` are the pairing of the constant `η` with `Ω` at the common residue disc.
  intro η
  suffices disc : ∀ s : 𝓞 F,
      v.pairing.pair η (Ω.fibre (s : F)) = (v.discPairing s).pair (const η) Ω by
    rw [disc, disc, v.discPairing_congr congr]
  intro s
  -- As the gaps are small, the fibre `y` is a condition of the largest possible value `ρ²`.
  have full : IsCondition s (Ω.fibre (s : F)) (ρ ^ 2) := by
    rw [h.fibre_eq, profileNorm_sq]
    exact (h.full s).isLocalDegreeCondition_digitPoint small
  -- No degree is lost, so the pairing of the fibre with `Ω` is at least `ρ²`.
  set y := Ω.fibre (s : F)
  let B := v.discPairing (G := A) s
  have tested : ρ ^ 2 - Δ ≤ localParabolicDegree (s : F) y Ω - Ω.degree := h.sub_le full
  have reduced : localParabolicDegree (s : F) y Ω + (v.redBundleFiltration Ω).degree ≤
      B.pair Ω (const y) + Ω.degree :=
    v.localParabolicDegree_add_degree_le h.finite
  -- Both have norm `ρ`, so they have the same pairings.
  have same : B.SamePairing Ω (const y) := B.samePairing_of_norm_sq_add_le <| by
    rw [norm_const, norm_fibre, h.norm_eq]
    linarith
  rw [← v.discPairing_const, same]

end FiltrationCone

