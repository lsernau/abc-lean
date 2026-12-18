import Lib.Complex.Uniformization.Perron

/-!
# A limit of Green's functions

This file constructs a substitute for Green's function on an open Riemann surface that may have
none. Let `S` be a simply connected Riemann surface with a holomorphic function that is not
constant, and `p` a point. There is a holomorphic function `f` on `S` with one simple zero, at `p`,
and of modulus at least one outside a compact set (`ContMDiff.exists_green_limit`); `log ‖f‖`
is the substitute. An example is `f z = z - p` on the plane.

Let `G` be Green's function of a compact set `Ω` with its pole at `p`. We work with `exp (-G)`,
which is `green p Ω`. Near a given point and for large `Ω` it is a *modulus* (`IsModulusOn`): the
absolute value of a holomorphic function with a simple zero at `p` and no other zero.
Normalised on the boundary of a small
neighbourhood of `p`, these moduli have lower bounds independent of `Ω`, by the minimum principle.
By Harnack's principle they converge as `Ω` exhausts `S` along an ultrafilter, to which "almost all"
refers (`harnack_principle`). The limit is `‖f‖`. It is used in the parabolic case of the
uniformisation theorem (`Uniformization.Theorem`).

Reference: Ahlfors, Conformal Invariants, 1973; cf. D. Marshall, The uniformization theorem
(author's notes), Lemma 5.
-/

open Complex Filter Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  [PreconnectedSpace S] {p : S} {K Ω : Set S} {g : S → ℂ}

omit [PreconnectedSpace S] in
/-- **Harnack's inequality** for the harmonic functions `log (u / a) ≥ 0`. On a neighbourhood `N` of
`s` let `a` be a modulus: the absolute value of a holomorphic function whose only zero is a simple
one at `p`, if `p ∈ N`. Then `N` holds an open set `V ∋ s` on which each modulus `u ≥ a` is at most
`a` times the square of the value of `2 u / a` at any one point other than `p`. -/
theorem IsModulusOn.harnack_inequality {s : S} {N : Set S} {a : S → ℝ} (ha : IsModulusOn p a N)
    (hN : N ∈ 𝓝 s) : ∃ V ⊆ N, IsOpen V ∧ s ∈ V ∧
      ∀ {u}, IsModulusOn p u N → (∀ x ∈ N, a x ≤ u x) →
        ∀ x ∈ V, ∀ y ∈ V \ {p}, u x ≤ a x * (2 * u y / a y) ^ 2 := by
  -- Take a disc `d` in `N`, and in it a ball of hyperbolic diameter `log 2`.
  obtain ⟨d, hd, embedding, rfl, mem⟩ := exists_disc hN
  refine ⟨d '' ball .I (Real.log 2 / 2), forall_mem_image.2 fun v _ ↦ mem v,
    embedding.isOpenMap _ isOpen_ball, ⟨_, mem_ball_self (by positivity), rfl⟩, ?_⟩
  rintro u hu le _ ⟨z, hz, rfl⟩ _ ⟨⟨w, hw, rfl⟩, ne⟩
  have close : Real.exp (dist z w) ≤ 2 := by
    grw [dist_triangle_right z w .I, mem_ball.1 hz, mem_ball.1 hw, add_halves, Real.exp_log two_pos]
  -- On the disc write `u = a |k|`, where `k` is holomorphic with `|k| ≥ 1`.
  have inside : range d ⊆ N := range_subset_iff.2 mem
  choose f hf _ norm_eq using hu.mono inside
  obtain ⟨k, hk⟩ := (ha.mono inside).exists_eq_mul_norm_of_le hf norm_eq (hu.mono inside).eq_zero
    embedding.isOpen_range (le · <| inside ·)
  choose hk eq one_le using forall_mem_range.1 hk
  -- Cancel the factor `a`, and apply Harnack's inequality on the half plane to `2 k`.
  have along : CMDiff ω fun v ↦ 2 * k (d v) :=
    contMDiff_const.mul fun v ↦ (hk v).comp v (hd v)
  have one_lt (v) : 1 < ‖2 * k (d v)‖ := by simpa using by linarith [one_le v]
  rw [eq]
  gcongr
  · exact ha.nonneg (mem z)
  calc ‖k (d z)‖ ≤ ‖2 * k (d z)‖ := by simpa using by linarith [one_le z]
    _ ≤ ‖2 * k (d w)‖ ^ Real.exp (dist z w) := (isExtremalAt_id w).harnack_inequality along one_lt z
    _ ≤ ‖2 * k (d w)‖ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_lt w).le close
    _ = (2 * u (d w) / a (d w)) ^ 2 := by simp [eq, (ha.pos (mem w) ne).ne', mul_div_assoc]

/-- **Harnack's principle** for functions `log (u i)` that are harmonic off a logarithmic pole at
`p`, on a connected surface.
Near each point let some function `a ≤ 1` and almost all `u i ≥ a`, along an ultrafilter, be
absolute values of holomorphic functions whose only zero is a simple one at `p`. If the minima of
the `u i` on a compact set that misses `p` are bounded, then the `u i` converge pointwise, and near
each point the limit is again such an absolute value. -/
theorem harnack_principle {ι : Type} {𝒰 : Ultrafilter ι} {u : ι → S → ℝ} {M : ℝ}
    (lower : ∀ s, ∃ N ∈ 𝓝 s, ∃ a, IsModulusOn p a N ∧ (∀ x ∈ N, a x ≤ 1) ∧
      ∀ᶠ i in 𝒰, IsModulusOn p (u i) N ∧ ∀ x ∈ N, a x ≤ u i x)
    (hK : IsCompact K) (off : p ∉ K) (le : ∀ᶠ i in 𝒰, ∃ x ∈ K, u i x ≤ M) :
    ∃ v : S → ℝ, (∀ s, Tendsto (u · s) 𝒰 (𝓝 (v s))) ∧ ∀ s, ∃ V ∈ 𝓝 s, IsModulusOn p v V := by
  -- Harnack's inequality holds on a small neighbourhood `V s` of each point. So the `u i` are
  -- bounded on `V s` if they are bounded at points `η i` with a limit `y ≠ p` in `V s`.
  choose N hN a ha le_one hu using lower
  choose V subset hV mem harnack using fun s ↦ (ha s).harnack_inequality (hN s)
  replace ha (s) : IsModulusOn p (a s) (V s) := (ha s).mono (subset s)
  let bounded (s) := ∃ M, ∀ᶠ i in 𝒰, ∀ x ∈ V s, u i x ≤ M
  have spread {s y M} {η : ι → S} (hy : y ∈ V s \ {p}) (to_y : Tendsto η 𝒰 (𝓝 y))
      (le : ∀ᶠ i in 𝒰, u i (η i) ≤ M) : bounded s := by
    obtain ⟨c, pos, lt : c < a s y⟩ := exists_between ((ha s).pos hy.1 hy.2)
    have large : ∀ᶠ z in 𝓝 y, c < a s z :=
      ((ha s).continuousOn.continuousAt ((hV s).mem_nhds hy.1)).eventually_const_lt lt
    use (2 * M / c) ^ 2
    filter_upwards [hu s, le, to_y (((hV s).sdiff isClosed_singleton).mem_nhds hy),
      to_y.eventually large] with i ⟨hi, ge⟩ le inside large x hx
    have nonneg : 0 ≤ u i (η i) := hi.nonneg (subset s inside.1)
    have small : a s x ≤ 1 := le_one s x (subset s hx)
    grw [harnack s hi ge x hx _ inside, small, one_mul, ← large, le]
    positivity [pos.trans large]
  -- Boundedness passes from `V s` to each `V t` that meets it.
  have chain {s t} (meet : (V s ∩ V t).Nonempty) : bounded s → bounded t := fun ⟨_, le⟩ ↦
    have ⟨y, ⟨hs, ht⟩, ne⟩ := (dense_compl_singleton p).inter_open_nonempty _
      ((hV s).inter (hV t)) meet
    spread ⟨ht, ne⟩ tendsto_const_nhds (le.mono fun _ hi ↦ hi y hs)
  have constant : IsLocallyConstant bounded := (IsLocallyConstant.iff_exists_open _).2
    fun s ↦ ⟨V s, hV s, mem s, fun t ht ↦ propext ⟨chain ⟨t, mem t, ht⟩, chain ⟨t, ht, mem t⟩⟩⟩
  -- It holds at a limit `q` of points where `u i ≤ M`, so by connectedness everywhere.
  obtain ⟨ξ, hξ⟩ := le.choice
  obtain ⟨q, hq, to_q⟩ := hK.ultrafilter_le_nhds' (𝒰.map ξ) (hξ.mono fun _ ↦ And.left)
  have at_q : bounded q :=
    spread ⟨mem q, ne_of_mem_of_not_mem hq off⟩ to_q (hξ.mono fun _ ↦ And.right)
  choose B le_B using fun s ↦ (constant.apply_eq_of_preconnectedSpace q s).mp at_q
  -- Hence the `u i` converge, and on `V s` the limit is a modulus.
  have moduli (s) : ∀ᶠ i in 𝒰, IsModulusOn p (u i) (V s) ∧ ∀ x ∈ V s, u i x ≤ B s :=
    ((hu s).and (le_B s)).mono fun _ ⟨hi, le⟩ ↦ ⟨hi.1.mono (subset s), le⟩
  choose v _ lim using fun s ↦ isCompact_Icc.ultrafilter_le_nhds' (𝒰.map (u · s))
    ((moduli s).mono fun _ ⟨hi, le⟩ ↦ ⟨hi.nonneg (mem s), le s (mem s)⟩)
  have modulus (s) : IsModulusOn p v (V s) := (ha s).of_tendsto (hV s) (moduli s) (fun x _ ↦ lim x)
    fun x hx ↦ ge_of_tendsto (lim x) ((hu s).mono fun _ hi ↦ hi.2 x (subset s hx))
  exact ⟨v, lim, fun s ↦ ⟨V s, (hV s).mem_nhds (mem s), modulus s⟩⟩

variable [T2Space S]

/-- **Lower bounds for the normalised Green's function**, which keep the limit over all `Ω` from
being zero. On a connected noncompact surface let `K` be a compact neighbourhood of `p` on which
`green p Ω` is the absolute value of a holomorphic function whose only zero is a simple one at `p`.
For some `m > 0` the quotient `green p Ω / m` is at most two somewhere on the frontier of `K` and at
least one outside `K`. If `L` satisfies the same hypothesis as `Ω`, then the quotient is at least
`green p L`. -/
theorem exists_le_green_div [NoncompactSpace S] (hK : IsCompact K) (near : p ∈ interior K)
    (modulus : IsModulusOn p (green p Ω) K) :
    ∃ m > 0, (∃ ξ ∈ frontier K, green p Ω ξ / m ≤ 2) ∧ (∀ x ∉ K, 1 ≤ green p Ω x / m) ∧
      ∀ {L}, IsModulusOn p (green p L) K → ∀ x, green p L x ≤ green p Ω x / m := by
  -- Let `2 m` be the least value on the frontier.
  have rim := hK.isClosed.frontier_subset
  obtain ⟨ξ, hξ, min⟩ := hK.frontier.exists_isMinOn (nonempty_frontier_iff.2
    ⟨⟨p, interior_subset near⟩, hK.ne_univ⟩) (modulus.mono rim).continuousOn
  let m := green p Ω ξ / 2
  obtain ⟨pos, lt⟩ : m ∈ Ioo 0 (green p Ω ξ) := by
    simpa [m] using modulus.pos (rim hξ) (ne_of_mem_of_not_mem near hξ.2).symm
  -- Apply the minimum principle to `b m`, for a modulus `b ≤ 1` on a side `C` of the frontier.
  have side {C b} (hC : IsClosed C) (subset : frontier C ⊆ frontier K) (hb : IsModulusOn p b C)
      (b_le : ∀ x ∈ C, b x ≤ 1) : ∀ x ∈ C, b x ≤ green p Ω x / m := by
    have small (x) (hx : x ∈ C) : b x * m < green p Ω ξ := by grw [b_le x hx, one_mul, lt]
    simpa only [le_div_iff₀ pos] using (hb.mul_const pos).le_green hC
      (hK.frontier.of_isClosed_subset isClosed_frontier subset) (small · · |>.le.trans green_le_one)
      fun x hx ↦ (small x (hC.frontier_subset hx)).trans_le (min (subset hx))
  -- Take `b = 1` outside `K`, and `b = green p L` on `K`.
  have outside (x) (hx : x ∉ K) : 1 ≤ green p Ω x / m :=
    side isOpen_interior.isClosed_compl (by simp [frontier_interior_subset])
      (isModulusOn_one (not_not_intro near)) (by simp) x (hx <| interior_subset ·)
  refine ⟨m, pos, ⟨ξ, hξ, (div_div_cancel₀ (pos.trans lt).ne').le⟩, outside, fun hL x ↦ ?_⟩
  by_cases inside : x ∈ K
  · exact side hK.isClosed .rfl hL (fun _ _ ↦ green_le_one) x inside
  · exact green_le_one.trans (outside x inside)

variable (p) in
/-- **The limit of Green's functions.** Let a simply connected Hausdorff surface carry a holomorphic
function that is not constant. There is a holomorphic function `f` whose only zero is a simple one
at `p`, and whose modulus is at least one outside a compact set. So `log ‖f‖` is harmonic off a
logarithmic pole at `p`, and nonnegative near infinity. -/
theorem ContMDiff.exists_green_limit [SimplyConnectedSpace S] (hg : CMDiff ω g)
    (varies : ¬g.IsConst) :
    ∃ f : S → ℂ, CMDiff ω f ∧ orderAt f = indicator {p} 1 ∧ ∀ᶠ x in cocompact S, 1 ≤ ‖f x‖ := by
  -- Let `Ω` exhaust the surface along an ultrafilter. By Perron's method each point `s` has a
  -- compact neighbourhood `N s` on which almost all `green p Ω` are moduli.
  have := hg.noncompactSpace varies
  obtain ⟨𝒰, exhausts⟩ := Ultrafilter.exists_le (atTop : Filter (Compacts S))
  have perron (s) : ∃ N ∈ 𝓝 s, IsCompact N ∧
      ∀ᶠ Ω : Compacts S in 𝒰, IsModulusOn p (green p Ω) N := by
    obtain ⟨L, near, hL, modulus⟩ := hg.exists_isModulusOn_green p s varies
    obtain ⟨N, hN, small, compact⟩ := local_compact_nhds (interior_mem_nhds.2 near)
    exact ⟨N, hN, compact, exhausts <| (eventually_ge_atTop ⟨L, hL⟩).mono fun Ω large ↦
      (modulus Ω large (Ω.isCompact.image hg.continuous).isBounded).mono small⟩
  choose N hN compact moduli using perron
  -- Divide them by numbers `m Ω` that normalise them on the frontier of `N p`.
  have centre : p ∈ interior (N p) := mem_interior_iff_mem_nhds.2 (hN p)
  obtain ⟨m, normalised⟩ := ((moduli p).mono fun _ ↦ exists_le_green_div (compact p) centre).choice
  let q (Ω : Compacts S) (x) := green p Ω x / m Ω
  have bounded : ∀ᶠ Ω in 𝒰, ∃ ξ ∈ frontier (N p), q Ω ξ ≤ 2 :=
    normalised.mono fun _ ⟨_, bounded, _⟩ ↦ bounded
  have outside : ∀ᶠ Ω in 𝒰, ∀ x ∉ N p, 1 ≤ q Ω x :=
    normalised.mono fun _ ⟨_, _, outside, _⟩ ↦ outside
  -- The quotients are at least `green p L`, for one large set `L`. So they have a limit.
  have minorant (s) : ∃ V ∈ 𝓝 s, ∃ a, IsModulusOn p a V ∧ (∀ x ∈ V, a x ≤ 1) ∧
      ∀ᶠ Ω in 𝒰, IsModulusOn p (q Ω) V ∧ ∀ x ∈ V, a x ≤ q Ω x := by
    obtain ⟨L, near_p, near_s⟩ := ((moduli p).and (moduli s)).exists
    refine ⟨N s, hN s, green p L, near_s, fun _ _ ↦ green_le_one, ?_⟩
    filter_upwards [normalised, moduli s] with Ω ⟨pos, _, _, lower⟩ modulus
    exact ⟨modulus.div_const pos, fun x _ ↦ (lower near_p x : green p L x ≤ q Ω x)⟩
  obtain ⟨u, lim : ∀ x, Tendsto (q · x) 𝒰 (𝓝 (u x)), locally⟩ :=
    harnack_principle minorant (compact p).frontier (·.2 centre) bounded
  -- The limit `u` is the modulus of a function `f`.
  obtain ⟨f, hf, order, norm_eq⟩ := exists_orderAt_eq_norm_eq locally
  refine ⟨f, hf, order, ?_⟩
  filter_upwards [(compact p).compl_mem_cocompact] with x hx
  exact norm_eq x ▸ ge_of_tendsto (lim x) (outside.mono fun _ one_le ↦ one_le x hx)
