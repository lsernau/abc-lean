import Lib.Complex.Plurisubharmonic.SubMean
import Lib.Complex.Uniformization.Divisor

/-!
# Green's function by Perron's method

This file sets up Perron's method for Green's function of a part `Ω` of a connected Riemann surface
`S`, with its pole at a point `p`, if a holomorphic function on `S` that is not constant is bounded
on `Ω`. We work with `exp (-G)` in place of Green's function `G`, so that *moduli* (`IsModulusOn`:
absolute values of holomorphic functions with a simple zero at `p` and no other zero) replace
harmonic functions. The Perron family (`IsPerron`) consists of the continuous functions that are at
most one and obey the maximum principle against moduli on compact parts of `Ω`; `green p Ω` is its
supremum.

Each point has a compact neighbourhood `K` inside which the supremum is a modulus for all such
`Ω ⊇ K` (`ContMDiff.exists_isModulusOn_green`). For on a small disc the Dirichlet problem
gives a modulus between `t w` and the supremum, for any `t < 1` and `w` in the family (Poisson
modification), and Montel's theorem applies to these. `Uniformization.GreenLimit` and
`Uniformization.Theorem` use this.

Reference: D. Marshall, The uniformization theorem (author's notes), Lemma 1; Ahlfors, Conformal
Invariants, 1973, ch. 10.
-/

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p s : S} {K N Ω : Set S} {g : S → ℂ}
  {u v w : S → ℝ} {t : ℝ}

/-! ### The Perron family -/

variable (p Ω) in
/-- `w` is a member of the **Perron family** at `p` for the part `Ω` of the surface: a continuous
function, at most one, that in `Ω` obeys the maximum principle against the moduli of holomorphic
functions with a simple zero at `p` and no other zero. A member stands for `exp (-v)`, where `v ≥ 0`
is superharmonic in `Ω` with at least a logarithmic pole at `p`. An example is the modulus of a
holomorphic map to the unit disc that vanishes at `p`. -/
structure IsPerron (w : S → ℝ) : Prop where
  continuous : Continuous w
  le_one (x : S) : w x ≤ 1
  /-- The maximum principle: if the function is below a modulus `u` on the frontier of a compact set
  `K ⊆ Ω`, then it is at most `u` on `K`. -/
  le_of_frontier {K : Set S} {u : S → ℝ} : IsCompact K → K ⊆ Ω → IsModulusOn p u K →
    (∀ x ∈ frontier K, w x < u x) → ∀ x ∈ K, w x ≤ u x

/-- The maximum of two members is a member. -/
theorem IsPerron.sup (hv : IsPerron p Ω v) (hw : IsPerron p Ω w) : IsPerron p Ω (v ⊔ w) where
  continuous := hv.continuous.sup hw.continuous
  le_one x := sup_le (hv.le_one x) (hw.le_one x)
  le_of_frontier hK subset hu lt x hx := sup_le
    (hv.le_of_frontier hK subset hu (le_sup_left.trans_lt <| lt · ·) x hx)
    (hw.le_of_frontier hK subset hu (le_sup_right.trans_lt <| lt · ·) x hx)

instance : Nonempty (Subtype (IsPerron p Ω)) :=
  ⟨0, continuous_const, by simp, fun _ _ hu _ _ ↦ hu.nonneg⟩

/-- The Perron family at `p` is closed under maxima, so it is directed. -/
instance : SemilatticeSup (Subtype (IsPerron p Ω)) := Subtype.semilatticeSup fun _ _ ↦ .sup

variable (p Ω) in
/-- The supremum of the Perron family at `p`. Classically, inside `Ω` it is `exp (-G)`, for Green's
function `G` of `Ω` with its pole at `p`. For the unit disc in the plane and `p = 0` it is
`min |z| 1`; for the whole plane, which has no Green's function, it is zero. -/
def green (x : S) : ℝ := ⨆ w : Subtype (IsPerron p Ω), w.1 x

theorem green_le_one : green p Ω s ≤ 1 := ciSup_le (·.2.le_one s)

theorem IsPerron.le_green (hw : IsPerron p Ω w) : w s ≤ green p Ω s :=
  le_ciSup_of_le ⟨1, forall_mem_range.2 (·.2.le_one s)⟩ ⟨w, hw⟩ le_rfl

/-- A continuous function that is below the supremum on a compact set is below some member there. -/
theorem IsCompact.exists_lt_of_lt_green (hK : IsCompact K) (hu : ContinuousOn u K)
    (lt : ∀ x ∈ K, u x < green p Ω x) : ∃ w, IsPerron p Ω w ∧ ∀ x ∈ K, u x < w x := by
  -- The parts of `K` where `u < w` are open in `K`, grow with `w` and cover `K`. So one is `K`.
  let U (w : Subtype (IsPerron p Ω)) : Set K := {x | u x < w.1 x}
  have isOpen (w) : IsOpen (U w) :=
    isOpen_lt hu.domRestrict w.2.continuous.continuousOn.domRestrict
  have cover : univ ⊆ ⋃ w, U w := fun x _ ↦ mem_iUnion.2 (exists_lt_of_lt_ciSup (lt x x.2))
  have grows : Monotone U := fun _ _ le x lt ↦ lt.trans_le (le x)
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨w, hw⟩ := isCompact_univ.elim_directed_cover U isOpen cover grows.directed_le
  exact ⟨w, w.2, fun x hx ↦ hw (mem_univ ⟨x, hx⟩)⟩

/-! ### The Dirichlet problem on small discs -/

/-- Let `U` be continuous and positive on a circle in the plane, and `0 < t < 1`. Then
`U * t < |exp Q| < U` on the circle for some entire function `Q`. -/
theorem Complex.exists_norm_exp_mem_Ioo {c : ℂ} {r : ℝ} (pos : 0 < r) {U : ℂ → ℝ}
    (hU : ContinuousOn U (sphere c r)) (U_pos : ∀ z ∈ sphere c r, 0 < U z) (ht : t ∈ Ioo 0 1) :
    ∃ Q, Differentiable ℂ Q ∧ ∀ z ∈ sphere c r, ‖exp (Q z)‖ ∈ Ioo (U z * t) (U z) := by
  -- Take `Q` with `log U + log t < Re Q < log U`.
  obtain ⟨Q, hQ, between⟩ := SeveralVariables.exists_entire_re_mem_Ioo pos
    ((hU.log (U_pos · · |>.ne')).domRestrict.add_const t.log) (neg_pos.2 (Real.log_neg ht.1 ht.2))
  refine ⟨Q, hQ, fun z hz ↦ ?_⟩
  simpa [norm_exp, Real.exp_add, Real.exp_log, U_pos z hz, ht.1] using
    (between ⟨z, hz⟩).imp Real.exp_lt_exp.2 Real.exp_lt_exp.2

variable [IsManifold 𝓘(ℂ) ω S] [T2Space S]

variable (p) in
/-- **The Dirichlet problem** has approximate solutions on small discs. Each point `s` has
arbitrarily small compact neighbourhoods `K` (closed discs in a chart) with this property. Let `u`
be continuous, positive on the frontier of `K`, and `0 < t < 1`. Then `u * t < v < u` on that
frontier for some `v = |f|`, where `f` is holomorphic on `K` with a simple zero at `p`, if `p ∈ K`,
and no other zero. So `log v` is harmonic off `p`, with boundary values close to `log u`. -/
theorem dirichlet_exists_isModulusOn (hN : N ∈ 𝓝 s) : ∃ K ∈ 𝓝 s, K ⊆ N ∧ IsCompact K ∧
    ∀ u : S → ℝ, ContinuousOn u (frontier K) → (∀ x ∈ frontier K, 0 < u x) →
      ∀ t ∈ Ioo 0 1, ∃ v, IsModulusOn p v K ∧ ∀ x ∈ frontier K, v x ∈ Ioo (u x * t) (u x) := by
  -- Take a closed disc `K ⊆ N` of the chart `e` at `s` that holds `p` only if `s = p`.
  have apart : ∀ᶠ x in 𝓝 s, s ≠ p → x ≠ p := eventually_imp_distrib_left.2 eventually_ne_nhds
  have discs := nhds_basis_chartAt_closedBall s
  set e := chartAt ℂ s
  obtain ⟨r, ⟨pos, target : closedBall (e s) r ⊆ e.target⟩, small⟩ :=
    discs.mem_iff.1 (inter_mem apart hN)
  let K := e.symm '' closedBall (e s) r
  obtain ⟨apart : ∀ x ∈ K, s ≠ p → x ≠ p, in_N : K ⊆ N⟩ := subset_inter_iff.1 small
  have source : K ⊆ e.source := forall_mem_image.2 fun _ hz ↦ e.map_target (target hz)
  have holomorphic {x} (hx : x ∈ K) : CMDiffAt ω e x := contMDiffAt_extChartAt' (source hx)
  have continuous : ContinuousOn e.symm (closedBall (e s) r) := e.continuousOn_symm.mono target
  have hK : IsCompact K := (isCompact_closedBall ..).image_of_continuousOn continuous
  refine ⟨K, discs.mem_of_mem ⟨pos, target⟩, in_N, hK, fun u hu u_pos t ht ↦ ?_⟩
  -- Some modulus `a` on `K` is one on the circle: `|e - e p| / r` if `s = p`, and one if not.
  obtain ⟨a, ha, one⟩ : ∃ a, IsModulusOn p a K ∧ ∀ x, e x ∈ sphere (e s) r → a x = 1 := by
    obtain rfl | ne := eq_or_ne s p
    · have chart : IsModulusOn s (‖e · - e s‖) K := ⟨_, fun _ hx ↦
        ⟨(holomorphic hx).sub contMDiffAt_const, orderAt_chartAt_sub (source hx), rfl⟩⟩
      exact ⟨_, chart.div_const pos, by simp +contextual [pos.ne']⟩
    · exact ⟨_, isModulusOn_one (apart p · ne rfl), by simp⟩
  -- The chart takes `K` to the disc, so the frontier of `K` to the circle.
  have disc : e.IsImage K (closedBall (e s) r) :=
    .of_symm_image_eq (by rw [inter_eq_right.2 target, inter_eq_right.2 source])
  have circle : e.IsImage (frontier K) (sphere (e s) r) :=
    frontier_closedBall (e s) pos.ne' ▸ disc.frontier
  -- So in the chart `u` is positive on the circle. Fit some `|exp Q|` to it, and take
  -- `v = a |exp (Q ∘ e)|`.
  have on_circle (z) (hz : z ∈ sphere (e s) r) : e.symm z ∈ frontier K :=
    (circle.symm_apply_mem_iff (target hz.le)).2 hz
  obtain ⟨Q, hQ, between⟩ := exists_norm_exp_mem_Ioo pos (U := u ∘ e.symm)
    (hu.comp (continuous.mono sphere_subset_closedBall) on_circle) (u_pos _ <| on_circle · ·) ht
  have modulus : IsModulusOn p (fun x ↦ a x * ‖exp (Q (e x))‖) K :=
    ha.of_eq_mul_norm (fun _ hx ↦ hQ.cexp.contDiff.comp_contMDiffAt (holomorphic hx))
      (fun _ _ ↦ exp_ne_zero _) fun _ _ ↦ rfl
  refine ⟨_, modulus, fun x hx ↦ ?_⟩
  have inside : x ∈ e.source := source (hK.isClosed.frontier_subset hx)
  have rim : e x ∈ sphere (e s) r := (circle inside).2 hx
  simpa [one x rim, inside] using between _ rim

/-! ### The supremum is locally a modulus -/

variable [PreconnectedSpace S] [NoncompactSpace S]

/-- Let `S` be connected, Hausdorff and not compact. If a holomorphic function `g` on `S` vanishes
at `p` and has `|g| ≤ 1` on `Ω`, then `min |g| 1` is a member of the Perron family. -/
theorem ContMDiff.isPerron_min_norm (hg : CMDiff ω g) (zero : g p = 0)
    (le : ∀ x ∈ Ω, ‖g x‖ ≤ 1) : IsPerron p Ω (min ‖g ·‖ 1) where
  continuous := hg.continuous.norm.min continuous_const
  le_one := by simp
  le_of_frontier hK subset hu := hu.ge_of_frontier (fun x _ ↦ hg x)
    (fun x hx ↦ (min_eq_left (le x (subset hx))).symm) (by simp [zero]) hK

/-- **The minimum principle** for the supremum `green p Ω` of the Perron family, on a connected
Hausdorff surface that is not compact. On a closed set `K` with a compact frontier let `u ≤ 1` be
the modulus of a function with the divisor `p`. If `u` is below `green p Ω` on the frontier, then
`u ≤ green p Ω` on `K`. -/
theorem IsModulusOn.le_green (hu : IsModulusOn p u K) (hK : IsClosed K)
    (compact : IsCompact (frontier K)) (le : ∀ x ∈ K, u x ≤ 1)
    (lt : ∀ x ∈ frontier K, u x < green p Ω x) : ∀ x ∈ K, u x ≤ green p Ω x := by
  -- On the frontier `u` is below a member `w`. Let `v` be `max w u` on `K` and `w` elsewhere.
  obtain ⟨w, perron, hw⟩ :=
    compact.exists_lt_of_lt_green (hu.mono hK.frontier_subset).continuousOn lt
  classical
  let v := K.piecewise (w ⊔ u) w
  have v_le {x c} : v x ≤ c ↔ w x ≤ c ∧ (x ∈ K → u x ≤ c) := by by_cases x ∈ K <;> simp [v, *]
  choose w_le_v u_le_v using fun x ↦ (v_le (x := x)).1 le_rfl
  have continuous : Continuous v := continuous_piecewise (by simpa using (hw · · |>.le))
    (perron.continuous.continuousOn.sup (hu.mono hK.closure_subset).continuousOn)
    perron.continuous.continuousOn
  -- If `v < a` on the frontier of `L`, compare `w` with `a` on `L`, then `u` with `a` on `L ∩ K`.
  have maximum {L a} (hL : IsCompact L) (subset : L ⊆ Ω) (ha : IsModulusOn p a L)
      (above : ∀ x ∈ frontier L, v x < a x) (x) (hx : x ∈ L) : v x ≤ a x := by
    have w_le : ∀ y ∈ L, w y ≤ a y :=
      perron.le_of_frontier hL subset ha fun y hy ↦ (w_le_v y).trans_lt (above y hy)
    have u_lt (y) (hy : y ∈ frontier (L ∩ K)) : u y < a y := by
      obtain ⟨rim_L, mem_K⟩ | ⟨mem_L, rim_K⟩ := frontier_inter_subset L K hy
      · exact (u_le_v y (hK.closure_subset mem_K)).trans_lt (above y rim_L)
      · exact (hw y rim_K).trans_le (w_le y (hL.isClosed.closure_subset mem_L))
    exact v_le.2 ⟨w_le x hx, fun mem ↦ (hu.mono inter_subset_right).le_of_frontier
      (ha.mono inter_subset_left) (hL.inter_right hK) u_lt x ⟨hx, mem⟩⟩
  -- So `v` is a member.
  have member : IsPerron p Ω v := ⟨continuous, fun x ↦ v_le.2 ⟨perron.le_one x, le x⟩, maximum⟩
  exact fun x hx ↦ (u_le_v x hx).trans member.le_green

/-- **Poisson modification**, on a connected Hausdorff surface that is not compact. Let `K ⊆ Ω` be
compact and `u` the modulus of a function with the divisor `p` on `K`. Let `w` be in the Perron
family and `t > 0`. If `w * t < u < w` on the frontier, then `w * t ≤ u ≤ green p Ω` on `K`. -/
theorem IsModulusOn.mem_Icc_green (hu : IsModulusOn p u K) (hK : IsCompact K) (subset : K ⊆ Ω)
    (hw : IsPerron p Ω w) (pos : 0 < t) (between : ∀ x ∈ frontier K, u x ∈ Ioo (w x * t) (w x)) :
    ∀ x ∈ K, u x ∈ Icc (w x * t) (green p Ω x) := by
  -- Apply the maximum principle to `w` and `u / t`, and the minimum principle to `u ≤ 1`.
  have lower : ∀ x ∈ K, w x ≤ u x / t :=
    hw.le_of_frontier hK subset (hu.div_const pos) fun x hx ↦ (lt_div_iff₀ pos).2 (between x hx).1
  have le_one : ∀ x ∈ K, u x ≤ 1 :=
    hu.le_const hK fun x hx ↦ (between x hx).2.le.trans (hw.le_one x)
  have upper : ∀ x ∈ K, u x ≤ green p Ω x := hu.le_green hK.isClosed hK.frontier le_one
    fun x hx ↦ (between x hx).2.trans_le hw.le_green
  exact fun x hx ↦ ⟨(le_div_iff₀ pos).1 (lower x hx), upper x hx⟩

omit [NoncompactSpace S] in
variable (p s) in
/-- **Perron's method.** On a connected Hausdorff surface let `g` be holomorphic and not constant.
Each point `s` has a compact neighbourhood `K` with this property: for each `Ω ⊇ K` on which `g` is
bounded, `green p Ω` is inside `K` the modulus of a holomorphic function with a simple zero at `p`,
if `p` lies there, and no other zero. -/
theorem ContMDiff.exists_isModulusOn_green (hg : CMDiff ω g) (varies : ¬g.IsConst) :
    ∃ K ∈ 𝓝 s, IsCompact K ∧
      ∀ Ω ⊇ K, Bornology.IsBounded (g '' Ω) → IsModulusOn p (green p Ω) (interior K) := by
  -- Take a small disc `K` on which `g` takes the value `g p` at most at `s`. Then a multiple of
  -- `g - g p` gives a member `w₀` that is positive on the frontier of `K`.
  have := hg.noncompactSpace varies
  obtain ⟨K, near, isolated : ∀ x ∈ K, x ≠ s → g x ≠ g p, hK, dirichlet⟩ :=
    dirichlet_exists_isModulusOn p
    (eventually_nhdsWithin_iff.1 (hg.eventually_ne varies (g p) s))
  refine ⟨K, near, hK, fun Ω large bounded ↦ ?_⟩
  obtain ⟨C, C_pos, subset⟩ := bounded.subset_closedBall_lt 0 (g p)
  have le_one (x) (hx : x ∈ Ω) : ‖(g x - g p) / C‖ ≤ 1 := by
    simpa [abs_of_pos, C_pos, div_le_one, dist_eq_norm] using subset ⟨x, hx, rfl⟩
  let w₀ (x) := min ‖(g x - g p) / C‖ 1
  have hw₀ : IsPerron p Ω w₀ :=
    ((hg.sub contMDiff_const).mul contMDiff_const).isPerron_min_norm (by simp) le_one
  have pos (x) (hx : x ∈ frontier K) : 0 < w₀ x := by
    have off : x ≠ s := (ne_of_mem_of_not_mem (mem_interior_iff_mem_nhds.2 near) hx.2).symm
    simp [w₀, C_pos.ne', sub_eq_zero, isolated x (hK.isClosed.frontier_subset hx) off]
  -- Each member `w ≥ w₀` and each `t < 1` give a Poisson modification `u (w, t)`.
  let l : Filter (Subtype (IsPerron p Ω) × ℝ) := atTop ×ˢ 𝓝[<] 1
  have poisson : ∀ᶠ z in l, ∃ u, IsModulusOn p u (interior K) ∧
      ∀ x ∈ interior K, u x ∈ Icc (z.1.1 x * z.2) (green p Ω x) := by
    filter_upwards [(eventually_ge_atTop ⟨w₀, hw₀⟩).prod_mk (Ioo_mem_nhdsLT one_pos)]
      with (⟨w, hw⟩, t) ⟨le, ht⟩
    obtain ⟨u, hu, between⟩ :=
      dirichlet w hw.continuous.continuousOn (fun x hx ↦ (pos x hx).trans_le (le x)) t ht
    exact ⟨u, hu.mono interior_subset,
      fun x hx ↦ hu.mem_Icc_green hK large hw ht.1 between x (interior_subset hx)⟩
  obtain ⟨u, hu⟩ := poisson.choice
  -- As `w` grows and `t → 1`, these moduli tend to the supremum from below.
  have lim (x) (hx : x ∈ interior K) : Tendsto (u · x) l (𝓝 (green p Ω x)) := by
    have w_lim : Tendsto (fun w : Subtype (IsPerron p Ω) ↦ w.1 x) atTop (𝓝 (green p Ω x)) :=
      tendsto_atTop_ciSup (fun _ _ le ↦ le x) ⟨1, forall_mem_range.2 (·.2.le_one x)⟩
    have lower : Tendsto (fun z ↦ z.1.1 x * z.2) l (𝓝 (green p Ω x)) := by
      have t_lim : Tendsto Prod.snd l (𝓝 1) := tendsto_snd.mono_right nhdsWithin_le_nhds
      simpa using (w_lim.comp tendsto_fst).mul t_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
      (hu.mono fun _ hz ↦ (hz.2 x hx).1) (hu.mono fun _ hz ↦ (hz.2 x hx).2)
  -- They are at most one, and the limit is above any one of them. So it is a modulus.
  obtain ⟨z, modulus, below⟩ := hu.exists
  exact modulus.of_tendsto isOpen_interior
    (hu.mono fun _ hz ↦ ⟨hz.1, fun x hx ↦ (hz.2 x hx).2.trans green_le_one⟩)
    lim (below · · |>.2)
