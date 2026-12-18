import Lib.Complex.Uniformization.Disc
import Lib.Topology.Monodromy

/-!
# Functions with one simple zero, and their moduli

Let `p` be a point of a Riemann surface `S`. A holomorphic function has the divisor `p` if it has a
simple zero at `p` and no other zero: its order of vanishing `orderAt f` is `indicator {p} 1`. Such
a function divides each holomorphic function that vanishes at `p`. Its absolute value is called a
*modulus* (`IsModulusOn`); the logarithm of a modulus is a harmonic function with a logarithmic pole
at `p`. Division gives the maximum principle for moduli, if `S` is connected and not compact. It
also gives that on an open set a limit of uniformly bounded moduli is a modulus if it is at least
some modulus (`IsModulusOn.of_tendsto`).

On a simply connected surface a function that is locally a modulus is so globally
(`exists_orderAt_eq_norm_eq`): two local functions with the same modulus differ by a locally
constant rotation, so the monodromy theorem glues them. All this is applied to `exp (-G)`, for
Green's functions `G` with a pole at `p` and their limits, in `Perron`, `GreenLimit` and `Theorem`.

Reference: D. Marshall, The uniformization theorem (author's notes), proof of Theorem 4.
-/

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p s : S} {f g k : S → ℂ} {K N : Set S}
  {u v : S → ℝ}

/-- On the set `K` the real function `u` is the modulus of a function that is holomorphic at each
point of `K` and has the divisor `p` there. So `log u` is harmonic inside `K`, with a logarithmic
pole at `p` if `p ∈ K`. -/
def IsModulusOn (p : S) (u : S → ℝ) (K : Set S) : Prop :=
  ∃ f : S → ℂ, ∀ x ∈ K, CMDiffAt ω f x ∧ orderAt f x = indicator {p} 1 x ∧ ‖f x‖ = u x

/-- The constant one is a modulus away from `p`. -/
theorem isModulusOn_one (off : p ∉ K) : IsModulusOn p 1 K :=
  ⟨fun _ ↦ 1, fun _ hx ↦ ⟨contMDiffAt_const,
    by simp [orderAt_of_ne_zero, ne_of_mem_of_not_mem hx off], norm_one⟩⟩

namespace IsModulusOn

variable (hu : IsModulusOn p u K)
include hu

theorem mono (subset : N ⊆ K) : IsModulusOn p u N := hu.imp fun _ hf _ hx ↦ hf _ (subset hx)

theorem continuousOn : ContinuousOn u K :=
  have ⟨_, hf⟩ := hu
  .congr (fun x hx ↦ (hf x hx).1.continuousAt.norm.continuousWithinAt)
    fun x hx ↦ (hf x hx).2.2.symm

theorem nonneg (hs : s ∈ K) : 0 ≤ u s := hu.elim fun _ hf ↦ (norm_nonneg _).trans_eq (hf s hs).2.2

theorem eq_zero_iff (hs : s ∈ K) : u s = 0 ↔ s = p :=
  have ⟨_, hf⟩ := hu
  have ⟨holomorphic, order, norm_eq⟩ := hf s hs
  norm_eq ▸ norm_eq_zero.trans (holomorphic.eq_zero_iff_of_orderAt order)

theorem eq_zero (hp : p ∈ K) : u p = 0 := (hu.eq_zero_iff hp).2 rfl

theorem pos (hs : s ∈ K) (ne : s ≠ p) : 0 < u s :=
  (hu.nonneg hs).lt_of_ne' (mt (hu.eq_zero_iff hs).1 ne)

/-- The product with the modulus of a holomorphic function without zeros is a modulus. -/
theorem of_eq_mul_norm (hk : ∀ x ∈ K, CMDiffAt ω k x) (ne : ∀ x ∈ K, k x ≠ 0)
    (eq : ∀ x ∈ K, v x = u x * ‖k x‖) : IsModulusOn p v K := by
  choose f hf order norm_eq using hu
  refine ⟨f * k, fun x hx ↦ ⟨(hf x hx).mul (hk x hx), ?_, by simp [norm_eq x hx, eq x hx]⟩⟩
  rw [(hf x hx).orderAt_mul (hk x hx), orderAt_of_ne_zero (ne x hx), add_zero, order x hx]

theorem mul_const {c : ℝ} (pos : 0 < c) : IsModulusOn p (u · * c) K :=
  hu.of_eq_mul_norm (k := fun _ ↦ c) (fun _ _ ↦ contMDiffAt_const)
    (fun _ _ ↦ mod_cast pos.ne') (by simp [abs_of_pos pos])

theorem div_const {c : ℝ} (pos : 0 < c) : IsModulusOn p (u · / c) K := hu.mul_const (inv_pos.2 pos)

variable [IsManifold 𝓘(ℂ) ω S] (hg : ∀ x ∈ K, CMDiffAt ω g x)
  (norm_eq : ∀ x ∈ K, ‖g x‖ = v x) (zero : p ∈ K → v p = 0)
include hg norm_eq zero

/-- **Division.** Let `u` be a modulus on `K`, and let `v = |g|` on `K`, where `g` is holomorphic
near `K` and vanishes at `p` if `p ∈ K`. Then `v` is `u` times the absolute value of a function that
is holomorphic near `K`. -/
theorem exists_eq_mul_norm : ∃ k : S → ℂ, ∀ x ∈ K, CMDiffAt ω k x ∧ v x = u x * ‖k x‖ := by
  -- Write `u = |f|`. Then `g` vanishes to at least the order of `f`, so `f` divides it.
  choose f hf order f_eq using hu
  have vanishes (hp : p ∈ K) : g p = 0 := norm_eq_zero.1 ((norm_eq p hp).trans (zero hp))
  choose k hk eq using exists_forall_eq_mul_of_orderAt_le hg hf fun x hx ↦
    order x hx ▸ (hg x hx).indicator_le_orderAt fun same ↦ vanishes (same ▸ hx)
  exact ⟨k, fun x hx ↦ ⟨hk x hx, by simp [← norm_eq x hx, eq x hx, f_eq x hx]⟩⟩

/-- If moreover `K` is open and `u ≤ v`, then the quotient has absolute value at least one, also at
`p`. -/
theorem exists_eq_mul_norm_of_le (hK : IsOpen K) (le : ∀ x ∈ K, u x ≤ v x) :
    ∃ k : S → ℂ, ∀ x ∈ K, CMDiffAt ω k x ∧ v x = u x * ‖k x‖ ∧ 1 ≤ ‖k x‖ := by
  -- Off `p` cancel `u > 0`, and pass to the limit at each point.
  choose k hk eq using hu.exists_eq_mul_norm hg norm_eq zero
  refine ⟨k, fun s hs ↦ ⟨hk s hs, eq s hs,
    ge_of_tendsto (hk s hs).continuousAt.norm.continuousWithinAt (x := 𝓝[≠] s) ?_⟩⟩
  filter_upwards [nhdsNE_le_cofinite s (eventually_cofinite_ne p),
    nhdsWithin_le_nhds (hK.mem_nhds hs)] with x ne hx
  simpa [eq x hx, hu.pos hx ne] using le x hx

section

variable [T2Space S] [PreconnectedSpace S] [NoncompactSpace S]

/-- **The maximum principle**, on a connected Hausdorff surface `S` that is not compact. Let `K` be
compact and `u` a modulus on `K`, and let `v = |g|` on `K`, where `g` is holomorphic near `K` and
vanishes at `p` if `p ∈ K`. If `v < u` on the frontier of `K`, then `v ≤ u` on `K`. -/
theorem ge_of_frontier (hK : IsCompact K) (lt : ∀ x ∈ frontier K, v x < u x) :
    ∀ x ∈ K, v x ≤ u x := by
  -- The quotient `k` is at most one on the frontier, so on `K`.
  choose k hk eq using hu.exists_eq_mul_norm hg norm_eq zero
  have le_one : ∀ x ∈ K, ‖k x‖ ≤ 1 := norm_le_of_frontier hK hk fun x hx ↦ by
    have mem := hK.isClosed.frontier_subset hx
    have pos : 0 < u x := (norm_nonneg _).trans_lt ((norm_eq x mem).trans_lt (lt x hx))
    simpa [eq x mem, pos] using (lt x hx).le
  exact fun x hx ↦ (eq x hx).trans_le (mul_le_of_le_one_right (hu.nonneg hx) (le_one x hx))

omit hg norm_eq zero

/-- The maximum principle for two moduli, on a connected Hausdorff surface that is not compact. -/
theorem le_of_frontier (hv : IsModulusOn p v K) (hK : IsCompact K)
    (lt : ∀ x ∈ frontier K, u x < v x) : ∀ x ∈ K, u x ≤ v x := by
  choose f hf _ norm_eq using id hu
  exact hv.ge_of_frontier hf norm_eq hu.eq_zero hK lt

/-- On a connected Hausdorff surface that is not compact, a bound for a modulus on the frontier of a
compact set holds on the set. -/
theorem le_const (hK : IsCompact K) {C : ℝ} (le : ∀ x ∈ frontier K, u x ≤ C) :
    ∀ x ∈ K, u x ≤ C := by
  choose f hf _ norm_eq using hu
  simpa +contextual [← norm_eq] using norm_le_of_frontier hK hf
    fun x hx ↦ (norm_eq x (hK.isClosed.frontier_subset hx)).trans_le (le x hx)

end

omit hg norm_eq zero in
/-- **Limits of moduli.** On an open set `K` let `v` be a pointwise limit of uniformly bounded
moduli: absolute values of holomorphic functions whose only zero is a simple one at `p`. If `v` is
at least some modulus `u`, then `v` is a modulus. -/
theorem of_tendsto {ι : Type} {l : Filter ι} [l.NeBot] {w : ι → S → ℝ} {M : ℝ} (hK : IsOpen K)
    (hw : ∀ᶠ i in l, IsModulusOn p (w i) K ∧ ∀ x ∈ K, w i x ≤ M)
    (lim : ∀ x ∈ K, Tendsto (w · x) l (𝓝 (v x))) (le : ∀ x ∈ K, u x ≤ v x) :
    IsModulusOn p v K := by
  -- Write `w i = |f i|`. By Montel's theorem the `f i` have a limit `g` along an ultrafilter.
  obtain ⟨𝒰, finer⟩ := Ultrafilter.exists_le l
  obtain ⟨f, hf⟩ := ((hw.filter_mono finer).mono fun _ ↦ And.left).choice
  obtain ⟨hf, -, f_eq⟩ := by simpa only [forall₂_and, eventually_and] using hf
  choose g to_g hg using 𝒰.montel (M := M) hK <| by
    filter_upwards [hf, f_eq, finer hw] with i hf f_eq ⟨_, le⟩ x hx
    exact ⟨hf x hx, (f_eq x hx).trans_le (le x hx)⟩
  have norm_eq (x) (hx : x ∈ K) : ‖g x‖ = v x := tendsto_nhds_unique_of_eventuallyEq
    (to_g x hx).norm ((lim x hx).mono_left finer) (f_eq.mono fun _ eq ↦ eq x hx)
  have zero (hp : p ∈ K) : v p = 0 := tendsto_nhds_unique_of_eventuallyEq (lim p hp)
    tendsto_const_nhds (hw.mono fun _ hi ↦ hi.1.eq_zero hp)
  -- So `v = |g| = u |k|`, where `k` has no zeros.
  choose k hk eq one_le using hu.exists_eq_mul_norm_of_le hg norm_eq zero hK le
  exact hu.of_eq_mul_norm hk (fun x hx ↦ norm_pos_iff.1 (one_pos.trans_le (one_le x hx))) eq

end IsModulusOn

/-- On a simply connected Riemann surface let `u` be locally the absolute value of a holomorphic
function whose only zero is a simple one at `p`. Then it is so globally. -/
theorem exists_orderAt_eq_norm_eq [IsManifold 𝓘(ℂ) ω S] [SimplyConnectedSpace S]
    (locally : ∀ s, ∃ V ∈ 𝓝 s, IsModulusOn p u V) :
    ∃ f : S → ℂ, CMDiff ω f ∧ orderAt f = indicator {p} 1 ∧ ∀ s, ‖f s‖ = u s := by
  -- Near `a` let `h a` have the modulus `u`. It is not zero off `p`.
  choose N hN h hh order norm_eq using locally
  have mem (a) : a ∈ N a := mem_of_mem_nhds (hN a)
  have unit {a z} (hz : z ∈ N a) (off : z ≠ p) : h a z ≠ 0 :=
    mt ((hh a z hz).eq_zero_iff_of_orderAt (order a z hz)).1 off
  have free (a) (c : Circle) (fixed : c • h a =ᶠ[𝓝 a] h a) : c = 1 := by
    obtain ⟨z, off, eq : c * h a z = h a z, hz⟩ :=
      (dense_compl_singleton p).inter_nhds_nonempty (fixed.and (hN a))
    exact Circle.ext ((mul_eq_right₀ (unit hz off)).1 eq)
  -- The quotient `k` of two such functions has modulus one off `p`, hence also at `p`. So it is not
  -- open, and it is locally constant.
  have agree (a) : ∀ᶠ x in 𝓝 a, ∃ c : Circle, h a =ᶠ[𝓝 x] c • h x := by
    filter_upwards [eventually_mem_nhds_iff.2 (hN a)] with x near
    have both : N a ∩ N x ∈ 𝓝 x := inter_mem near (hN x)
    choose k hk (eq : ∀ z ∈ N a ∩ N x, h a z = h x z * k z) using
      exists_forall_eq_mul_of_orderAt_le (K := N a ∩ N x) (hh a · ·.1) (hh x · ·.2)
        fun z hz ↦ by rw [order a z hz.1, order x z hz.2]
    specialize hk x (mem_of_mem_nhds both)
    have one : ∀ᶠ z in 𝓝 x, ‖k z‖ = 1 := by
      apply (hk.continuousAt.norm.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).1
      filter_upwards [nhdsWithin_le_nhds both, nhdsNE_le_cofinite x (eventually_cofinite_ne p)]
        with z hz off
      simpa [eq z hz, unit hz.2 off] using (norm_eq a z hz.1).trans (norm_eq x z hz.2).symm
    have constant : ∀ᶠ z in 𝓝 x, k z = k x := by
      by_contra! varies
      have inner : k x ∈ interior (sphere 0 1) := mem_interior_iff_mem_nhds.2 <|
        (hk.nhds_le_map_of_frequently_ne varies).1 (one.mono fun _ ↦ mem_sphere_zero_iff_norm.2)
      rwa [interior_sphere', mem_empty_iff_false] at inner
    use ⟨k x, mem_sphere_zero_iff_norm.2 one.self_of_nhds⟩
    filter_upwards [constant, both] with z same hz
    simpa only [same, mul_comm (h x z)] using! eq z hz
  -- By the monodromy theorem they glue to a function `f`.
  choose f c glued using exists_forall_eventuallyEq_smul free agree
  have product (a) : f =ᶠ[𝓝 a] (fun _ ↦ (c a : ℂ)) * h a := glued a
  have hf (a) : CMDiffAt ω f a :=
    (contMDiffAt_const.mul (hh a a (mem a))).congr_of_eventuallyEq (product a)
  refine ⟨f, hf, funext fun a ↦ ?_,
    fun a ↦ by simp [(glued a).eq_of_nhds, norm_eq a a (mem a)]⟩
  rw [orderAt_congr (product a), contMDiffAt_const.orderAt_mul (hh a a (mem a)), order a a (mem a)]
  simp [orderAt_of_ne_zero]
