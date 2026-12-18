import Lib.Complex.Holomorphic.Lift
import Lib.Complex.Holomorphic.Montel
import Definitions.Variety.Hyperbolic

/-!
# Brody's theorem

This file proves that the holomorphic discs in a closed subset of projective space without
nonconstant entire curves are uniformly Lipschitz at their centre, in the sense that for each linear
form `φ` the function `‖φ x‖ / ‖x‖` grows by at most `C ‖a‖` from `0` to `a` on every disc
(`exists_norm_div_norm_le`). The subset is given by its closed cone `T` in `ℂ^N`, and a disc is a
holomorphic map from the unit disc to `T ∖ {0}`. Call `y` *far* from `x` if some coordinate is
largest for `x`, but has at most half the largest size for `y` (`IsFar`). A holomorphic map with no
value far from a given one lies in an affine chart, so it has a holomorphic multiple of norm between
`1` and `2`.

For all small `a`, the value of a disc at `a` is never far from that at `0` (`brody`). If this
fails, rescaling gives discs of growing radius whose value at `2` is far from that at `0`, while
this never happens for points less than `1` apart. By Montel's theorem they have a limit, which is a
nonconstant entire curve. Schwarz's lemma then gives the Lipschitz bound, from which
`Lib.Complex.Holomorphic.Kobayashi` derives Kobayashi hyperbolicity.

Reference: Brody, Compact manifolds and hyperbolicity, 1978, main theorem; Duval, Around Brody
lemma, arXiv 1703.01850, §1 (both for compact manifolds).
-/

open Filter Metric Set Topology

namespace SeveralVariables

variable {ι : Type} [Fintype ι] {x y : ι → ℂ}

/-! ### Points far apart in projective space -/

/-- The vector `y` is far from `x`, as a point of projective space: some coordinate is largest for
`x`, but has at most half the largest size for `y`. This replaces a lower bound for the
Fubini–Study distance. For example `(0, 1)` is far from `(1, 0)`. -/
def IsFar (x y : ι → ℂ) : Prop := ∃ i, ‖x‖ ≤ ‖x i‖ ∧ 2 * ‖y i‖ ≤ ‖y‖

theorem isClosed_isFar : IsClosed {p : (ι → ℂ) × (ι → ℂ) | IsFar p.1 p.2} := by
  simp only [IsFar, ofPred_exists]
  exact isClosed_iUnion_of_finite fun i ↦
    (isClosed_le (by fun_prop) (by fun_prop)).and (isClosed_le (by fun_prop) (by fun_prop))

theorem IsFar.smul (far : IsFar x y) (c d : ℂ) : IsFar (c • x) (d • y) := by
  refine far.imp fun i ⟨largest, small⟩ ↦ ?_
  simp only [Pi.smul_apply, norm_smul, mul_left_comm (2 : ℝ)]
  constructor <;> gcongr

theorem not_isFar_self (ne : x ≠ 0) : ¬IsFar x x := fun ⟨i, largest, small⟩ ↦ by
  linarith [norm_pos_iff.2 ne]

/-- Let `X` be holomorphic on `U`, with no value far (`IsFar`) from `X s ≠ 0`. Then it has a
holomorphic multiple `u • X`, with `u` nowhere zero on `U`, whose norm is between `1` and `2` on
`U`, and equal to `1` at `s`. -/
theorem exists_norm_smul_mem_Icc {X : ℂ → ι → ℂ} {U : Set ℂ} {s : ℂ} (hX : DifferentiableOn ℂ X U)
    (ne : X s ≠ 0) (near : ∀ t ∈ U, ¬IsFar (X s) (X t)) :
    ∃ u : ℂ → ℂ, ‖u s • X s‖ = 1 ∧ DifferentiableOn ℂ (u • X) U ∧
      ∀ t ∈ U, u t ≠ 0 ∧ ‖u t • X t‖ ∈ Icc 1 2 := by
  -- Divide by a largest coordinate `i` of `X s`.
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨i, largest : ‖X s i‖ = ‖X s‖⟩ := (IsGreatest.pi_norm (X s)).1
  have large (t) (ht : t ∈ U) : ‖X t‖ < 2 * ‖X t i‖ :=
    not_le.1 fun le ↦ near t ht ⟨i, largest.ge, le⟩
  have unit (t) (ht : t ∈ U) : X t i ≠ 0 :=
    norm_pos_iff.1 (by linarith [large t ht, norm_nonneg (X t)])
  refine ⟨fun t ↦ (X t i)⁻¹, ?_, .smul (.inv (by fun_prop) unit) hX, fun t ht ↦ ?_⟩
  · simp [norm_smul, largest, ne]
  · simp [norm_smul, unit t ht, one_le_inv_mul₀, inv_mul_le_iff₀', norm_le_pi_norm, (large t ht).le]

/-- The relative size `‖φ x‖ / ‖x‖` of a linear form `φ` is a function on projective space. -/
theorem norm_apply_smul_div (φ : StrongDual ℂ (ι → ℂ)) {c : ℂ} (hc : c ≠ 0) :
    ‖φ (c • x)‖ / ‖c • x‖ = ‖φ x‖ / ‖x‖ := by simp [norm_smul, mul_div_mul_left, hc]

/-! ### Limits of discs -/

/-- **Reparametrisation** (Brody, Zalcman). Let `f` be a holomorphic map from the unit disc to
`T ∖ {0}`. Let `R ≥ 1`, and suppose that the values at `0` and at some `a` with `‖a‖ < 1 / (2 R)`
are far. Then there is a holomorphic map `Y` from the disc of radius `R` to `T ∖ {0}` (in the proof,
`f` after an affine map) whose values at `0` and `2` are far, while those at two points less than
`1` apart never are. The point `2` lies in this disc only if `R > 2`. -/
theorem exists_brody_reparametrization {f : ℂ → ι → ℂ} {T : Set (ι → ℂ)} {a : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (maps : MapsTo f (ball 0 1) (T \ {0})) (hR : 1 ≤ R)
    (short : a ∈ ball 0 (2⁻¹ / R)) (far : IsFar (f 0) (f a)) :
    ∃ Y : ℂ → ι → ℂ, DifferentiableOn ℂ Y (ball 0 R) ∧ MapsTo Y (ball 0 R) (T \ {0}) ∧
      IsFar (Y 0) (Y 2) ∧ ∀ s ∈ ball 0 R, ∀ t ∈ ball s 1, ¬IsFar (Y s) (Y t) := by
  -- Let `g (b, c)` be the largest modulus on the disc of radius `R |c - b|` about `b`. Minimise it
  -- on the compact set `K` of the pairs with `g ≤ 1 / 2` that have far values.
  let g (p : ℂ × ℂ) := ‖p.1‖ + R * dist p.2 p.1
  have inside : {p | g p ≤ 2⁻¹} ⊆ ball 0 1 ×ˢ ball 0 1 := by
    rintro ⟨b, c⟩ (le : ‖b‖ + R * dist c b ≤ 2⁻¹)
    grw [← hR, one_mul, dist_eq_norm] at le
    simp only [mem_prod, mem_ball_zero_iff]
    constructor <;> linarith [norm_nonneg (c - b), norm_le_insert' c b]
  let K := {p | g p ≤ 2⁻¹ ∧ IsFar (f p.1) (f p.2)}
  have K_closed : IsClosed K :=
    ((hf.continuousOn.prodMap hf.continuousOn).mono inside).preimage_isClosed_of_isClosed
      (isClosed_le (by fun_prop) continuous_const) isClosed_isFar
  have compact : IsCompact K := isCompact_of_isClosed_isBounded K_closed
    ((isBounded_ball.prod isBounded_ball).subset fun _ hp ↦ inside hp.1)
  have start : g (0, a) ≤ 2⁻¹ := by
    simpa [g, le_div_iff₀' (one_pos.trans_le hR)] using short.out.le
  obtain ⟨⟨b, c⟩, ⟨half, ends : IsFar (f b) (f c)⟩, least⟩ :=
    compact.exists_isMinOn (f := g) ⟨(0, a), start, far⟩ (by fun_prop)
  have pos : 0 < dist c b :=
    dist_pos.2 fun eq ↦ not_isFar_self (maps (inside half).1).2 (by rwa [eq] at ends)
  -- Let `φ` send `0` and `2` to `b` and `c`. It sends points less than `1` apart to a pair with a
  -- smaller value of `g`.
  let φ (t : ℂ) := b + t / 2 * (c - b)
  have scale (s t) : dist (φ t) (φ s) = dist t s * (dist c b / 2) := by
    simp [φ, dist_eq_norm, ← sub_mul, ← sub_div, field]
  have smaller {s t} (hs : s ∈ ball 0 R) (ht : t ∈ ball s 1) : g (φ s, φ t) < g (b, c) :=
    calc ‖φ s‖ + R * dist (φ t) (φ s) ≤ ‖φ 0‖ + dist (φ s) (φ 0) + R * dist (φ t) (φ s) := by
          grw [← norm_le_norm_add_const_of_dist_le le_rfl]
      _ < ‖φ 0‖ + R * (dist c b / 2) + R * (1 * (dist c b / 2)) := by
          rw [scale, scale]
          gcongr
          exacts [hs, ht]
      _ = g (b, c) := by simp [φ, g, add_assoc, ← mul_add]
  have small {s t} (hs : s ∈ ball 0 R) (ht : t ∈ ball s 1) : g (φ s, φ t) ≤ 2⁻¹ :=
    (smaller hs ht).le.trans half
  have disc : MapsTo φ (ball 0 R) (ball 0 1) :=
    fun s hs ↦ (inside (small hs (mem_ball_self one_pos))).1
  exact ⟨f ∘ φ, hf.comp (by fun_prop) disc, maps.comp disc, by simpa [φ],
    fun s hs t ht far ↦ (smaller hs ht).not_ge (least ⟨small hs ht, far⟩)⟩

/-- **Montel's theorem** for projective space. Let `Y n` be holomorphic without zeros on `U n`, and
let its values at two points less than `1` apart never be far. Let each disc of radius `1` lie in
`U n` eventually along the ultrafilter `𝒰`. Then there is an entire map `F` without zeros such that
each `F z` is the limit along `𝒰` of multiples of the `Y n z`. -/
theorem exists_differentiable_tendsto_smul {𝒰 : Ultrafilter ℕ} {Y : ℕ → ℂ → ι → ℂ} {U : ℕ → Set ℂ}
    (hY : ∀ n, DifferentiableOn ℂ (Y n) (U n)) (Y_ne : ∀ n, ∀ s ∈ U n, Y n s ≠ 0)
    (slow : ∀ n, ∀ s ∈ U n, ∀ t ∈ ball s 1, ¬IsFar (Y n s) (Y n t))
    (large : ∀ s, ∀ᶠ n in 𝒰, ball s 1 ⊆ U n) : ∃ F, Differentiable ℂ F ∧ ∀ z, F z ≠ 0 ∧
      ∃ c : ℕ → ℂ, Tendsto (fun n ↦ c n • Y n z) 𝒰 (𝓝 (F z)) := by
  -- On the disc about `s` the `Y n` have holomorphic multiples of norm between `1` and `2`. These
  -- have a limit `q s`, of norm at least `1`.
  have centre (s : ℂ) : s ∈ ball s 1 := mem_ball_self one_pos
  choose! u _ holomorphic u_ne one_le le_two using fun s n (subset : ball s 1 ⊆ U n) ↦
    exists_norm_smul_mem_Icc ((hY n).mono subset) (Y_ne n s (subset (centre s)))
      (slow n s (subset (centre s)))
  have family (s t) (ht : t ∈ ball s 1) : IsLocallyBoundedFamily (fun n ↦ u s n • Y n) 𝒰 t :=
    ⟨_, isOpen_ball.mem_nhds ht, 2, (large s).mono fun n hn ↦ ⟨holomorphic s n hn, le_two s n hn⟩⟩
  choose q hq uniform using fun s ↦ exists_analyticOnNhd_tendstoLocallyUniformlyOn (family s)
  have limit {s t} (ht : t ∈ ball s 1) : Tendsto (fun n ↦ u s n t • Y n t) 𝒰 (𝓝 (q s t)) :=
    (uniform s).tendsto_at ht
  have ne {s t} (ht : t ∈ ball s 1) : q s t ≠ 0 := norm_pos_iff.1 <| one_pos.trans_le <|
    ge_of_tendsto (limit ht).norm ((large s).mono (one_le s · · t ht))
  -- These limits are local lifts of one map.
  have same {s t} (ht : t ∈ ball s 1) : Proportional (q t t) (q s t) := by
    refine .of_tendsto (ne (centre t)) (ne ht) (limit (centre t)) (limit ht) ?_
    filter_upwards [large t, large s] with n own other
    exact (Proportional.rfl.smul (u_ne t n own t (centre t))).symm.smul (u_ne s n other t ht)
  obtain ⟨F, hF, lift⟩ := exists_analyticOnNhd_proportional (v := fun z ↦ q z z) isClosed_univ
    isPreconnected_univ (mem_univ 0) (ne (centre 0)) fun s _ ↦
      ⟨q s, hq s s (centre s), mem_of_superset (ball_mem_nhds s one_pos) fun _ ↦ same⟩
  refine ⟨F, fun z ↦ (hF z trivial).differentiableAt, fun z ↦ ⟨(lift z trivial).1, ?_⟩⟩
  obtain ⟨d, -, eq : F z = d • q z z⟩ := (lift z trivial).2 (ne (centre z))
  exact ⟨fun n ↦ d * u z n z, by simpa only [eq, mul_smul] using (limit (centre z)).const_smul d⟩

/-! ### Subsets without entire curves -/

variable {N : ℕ} {T : Set (Fin N → ℂ)} (closed : IsClosed T)
  (smul_mem : ∀ y ∈ T, ∀ c : ℂ, c • y ∈ T) (no_curve : IsBrodyHyperbolic (T \ {0}))
include closed smul_mem no_curve

/-- **Brody's theorem.** Let `T` be the closed cone over a subset of projective space in which every
entire curve is constant. Then the discs in `T ∖ {0}` cannot move arbitrarily fast: for all small
`a` and all discs `X`, the value `X a` is not far from `X 0`. -/
theorem brody : ∀ᶠ a in 𝓝 (0 : ℂ), ∀ X, DifferentiableOn ℂ X (ball 0 1) →
    MapsTo X (ball 0 1) (T \ {0}) → ¬IsFar (X 0) (X a) := by
  -- Suppose that discs `X n` move far in the times `a n`, which tend to zero. Rescaling gives discs
  -- `Y n` of radius `2 ^ n` whose values at `0` and `2` are far, while those at points less than
  -- `1` apart never are.
  by_contra! fast
  choose a moves short using fun n : ℕ ↦
    (fast.and_eventually (ball_mem_nhds 0 (ε := 2⁻¹ / 2 ^ n) (by positivity))).exists
  choose X hX inside far using moves
  choose Y hY maps ends slow using fun n ↦
    exists_brody_reparametrization (hX n) (inside n) (one_le_pow₀ one_le_two) (short n) (far n)
  have large (s : ℂ) : ∀ᶠ n in hyperfilter ℕ, ball s 1 ⊆ ball 0 (2 ^ n) :=
    Nat.hyperfilter_le_atTop <| ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop
      (1 + dist s 0)).mono fun _ ↦ ball_subset_ball'
  -- They tend to an entire curve `F`. Its values at `0` and `2` are far, but lie on one line.
  choose F hF ne c limit using
    exists_differentiable_tendsto_smul hY (fun n _ hs ↦ (maps n hs).2) slow large
  have mem (z) : F z ∈ T \ {0} := ⟨closed.mem_of_tendsto (limit z)
    ((large z).mono fun n subset ↦ smul_mem _ (maps n (subset (by simp))).1 _), ne z⟩
  have apart : IsFar (F 0) (F 2) := isClosed_isFar.mem_of_tendsto ((limit 0).prodMk_nhds (limit 2))
    (.of_forall fun n ↦ (ends n).smul _ _)
  obtain ⟨d, eq : F 2 = d • F 0⟩ := no_curve F hF mem 2 0
  exact not_isFar_self (ne 2) (by simpa [← eq] using apart.smul d 1)

/-- **Discs are uniformly Lipschitz at their centre.** Let `T` be as in Brody's theorem, and let `φ`
be a linear form. There is `C` such that the function `‖φ x‖ / ‖x‖` on projective space
grows by at most `C ‖a‖` from the value at `0` to the value at `a` of any disc in `T ∖ {0}`. -/
theorem exists_norm_div_norm_le (φ : StrongDual ℂ (Fin N → ℂ)) :
    ∃ C ≥ 0, ∀ X : ℂ → Fin N → ℂ, DifferentiableOn ℂ X (ball 0 1) →
      MapsTo X (ball 0 1) (T \ {0}) → ∀ a, ‖φ (X a)‖ / ‖X a‖ ≤ ‖φ (X 0)‖ / ‖X 0‖ + C * ‖a‖ := by
  -- Before some time `ρ` no disc moves far. Afterwards use that the function is at most `‖φ‖`.
  obtain ⟨ρ, pos, slow⟩ :=
    eventually_nhds_iff_ball.1 ((brody closed smul_mem no_curve).and (ball_mem_nhds 0 one_pos))
  choose near subset using slow
  refine ⟨4 * ‖φ‖ / ρ, by positivity, fun X hX maps a ↦ ?_⟩
  obtain late | early := le_or_gt ρ ‖a‖
  · grw [φ.ratio_le_opNorm, ← late, div_mul_cancel₀ _ pos.ne']
    linarith [norm_nonneg φ, show 0 ≤ ‖φ (X 0)‖ / ‖X 0‖ by positivity]
  -- Before that time Schwarz's lemma applies to a multiple `W` of norm between `1` and `2`.
  have ha : a ∈ ball 0 ρ := mem_ball_zero_iff.2 early
  obtain ⟨u, centre, holomorphic, bounds⟩ := exists_norm_smul_mem_Icc (hX.mono subset)
    (maps (mem_ball_self one_pos)).2 fun t ht ↦ near t ht X hX maps
  choose ne one_le le_two using bounds
  let W (t) := u t • X t
  have schwarz : ‖W a - W 0‖ ≤ 2 * 2 / ρ * ‖a - 0‖ :=
    norm_sub_le_of_forall_mem_ball_norm_le holomorphic le_two ha
  calc _ = ‖φ (W a)‖ / ‖W a‖ := (norm_apply_smul_div φ (ne a ha)).symm
    _ ≤ ‖φ (W a)‖ := div_le_self (norm_nonneg _) (one_le a ha)
    _ ≤ ‖φ (W 0)‖ + ‖φ‖ * ‖W a - W 0‖ := by grw [← φ.le_opNorm, map_sub, ← norm_le_insert']
    _ ≤ ‖φ (X 0)‖ / ‖X 0‖ + ‖φ‖ * (2 * 2 / ρ * ‖a - 0‖) := by
      grw [← norm_apply_smul_div φ (ne 0 (mem_ball_self pos)), centre, div_one, schwarz]
    _ = _ := by ring_nf

end SeveralVariables
