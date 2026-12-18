import Lib.Analysis.Fourier.WavePacket

/-!
# Schwartz functions are told by their wave packet coefficients

This file shows that a square integrable function `h` from a Euclidean space `E` to a Hermitian
space `V` of finite dimension is a Schwartz function if its inner products with the wave packets
centred at `z` decay faster than every power of `‖z‖` (`SchwartzL2.mem_range_toL2_of_decay`). The
proof reads only the translates of one bump function `χ` by `x`, modulated with the frequency `η`,
where `z = (x, η)`.

These inner products are the values of the Fourier transform of `χ (y - x) ⟪c, h y⟫`, the part of a
coordinate of `h` near `x`. So this part is the transform of a rapidly decaying function, by Fourier
inversion. Hence `h` is smooth near `x`, with derivatives that decay rapidly in `x`. The theorem is
the last step of the elliptic regularity in `Lib.Analysis.Fourier.Regularity`.

Reference: Gröchenig, Foundations of Time-Frequency Analysis, 2001, Theorem 11.2.5; Folland,
Harmonic Analysis in Phase Space, 1989.
-/

open MeasureTheory FourierTransform Metric Filter Topology VectorFourier
open scoped InnerProductSpace Real ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Fourier inversion** almost everywhere: if `f` and its inverse transform are integrable, then
`f` is the transform of its inverse transform. -/
theorem MeasureTheory.Integrable.fourier_fourierInv_ae_eq [CompleteSpace V] {f : E → V}
    (hf : Integrable f) (hf' : Integrable (𝓕⁻ f)) : 𝓕 (𝓕⁻ f) =ᵐ[volume] f := by
  refine hf'.fourier_ae_eq hf.locallyIntegrable fun u ↦ ?_
  -- Move the inverse transform to the Schwartz function `𝓕 u` by Fubini's theorem.
  let w : SchwartzMap E ℂ := 𝓕 u
  have fubini : ∫ x, 𝓕⁻ (⇑w) x • f x = ∫ x, w x • 𝓕⁻ f x := by
    simpa [Real.fourierInv_eq, fourierIntegral, real_inner_comm] using
      integral_fourierIntegral_smul_eq_flip (L := -innerₗ E) Real.continuous_fourierChar
        continuous_inner.neg w.integrable hf
  simpa [← SchwartzMap.fourierInv_coe, w] using! fubini.symm

omit [InnerProductSpace ℂ V] in
/-- Let the continuous function `G x` agree with `h` almost everywhere on the unit ball about `x`,
for each `x`. Then the `G x` are the germs of one function, which is `h` almost everywhere. -/
theorem exists_eventuallyEq_of_ae_eq_on_ball {G : E → E → V} {h : E → V}
    (continuous : ∀ x, Continuous (G x)) (near : ∀ x, ∀ᵐ y, y ∈ ball x 1 → G x y = h y) :
    ∃ f, (∀ x, f =ᶠ[𝓝 x] G x) ∧ f =ᵐ[volume] h := by
  have patch (x y) (hy : y ∈ ball x 1) : G y y = G x y := by
    refine Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' (by measurability)).2 ?_)
      (isOpen_ball.inter isOpen_ball) (continuous y).continuousOn (continuous x).continuousOn
      ⟨mem_ball_self one_pos, hy⟩ (μ := volume)
    filter_upwards [near x, near y] with w left right ⟨hy, hx⟩
    rw [left hx, right hy]
  refine ⟨fun y ↦ G y y, fun x ↦ eventually_of_mem (ball_mem_nhds x one_pos) (patch x), ?_⟩
  -- Countably many of the balls cover the space.
  filter_upwards [ae_all_iff.2 (near <| TopologicalSpace.denseSeq E ·)] with y eq
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt y one_pos
  exact (patch _ y hj).trans (eq j hj)

namespace SchwartzL2

/-- **Schwartz functions are told by their wave packet coefficients.** Let `V` have finite dimension
and let `h` be square integrable. If its wave packet transform for each window decays faster than
every power of `‖z‖`, then `h` is a Schwartz function. -/
theorem mem_range_toL2_of_decay [FiniteDimensional ℂ V] {h : Lp V 2 (volume : Measure E)}
    (decay : ∀ (N : ℕ) ψ, BoundedAtFilter ⊤ fun z ↦ ‖z‖ ^ N * ‖packetTransform ψ h z‖) :
    h ∈ Set.range toL2 := by
  -- It is enough to see that each coordinate `⟪c, h⟫` is a Schwartz function.
  suffices coordinate : ∀ c, ∃ f : SchwartzMap E ℂ, f =ᵐ[volume] (⟪c, h ·⟫_ℂ) by
    choose f eq using coordinate
    let e := stdOrthonormalBasis ℂ V
    refine ⟨val.symm (∑ k, (f (e k)).postcompCLM (.toSpanSingleton ℂ (e k))),
      Lp.ext ((coe_toL2 _).trans ?_)⟩
    filter_upwards [ae_all_iff.2 fun k ↦ eq (e k)] with y eq
    simp [eq, e.sum_repr']
  -- Let `a x` be the inverse Fourier transform of the part of `⟪c, h⟫` near `x`. It is the wave
  -- packet transform for a bump function `χ` that equals `1` on the unit ball.
  intro c
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let part (x y : E) := ⟪val (bump χ c) (y - x), h y⟫_ℂ
  have integrable (x) : Integrable (part x) := memLp_one_iff_integrable.1 (memLp_inner _ h x 2 1)
  let a (x) := 𝓕⁻ (part x)
  have continuous (x) : Continuous (a x) :=
    fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg (integrable x)
  have transform (x η) : a x η = packetTransform (bump χ c) h (x, -η) :=
    (Real.fourierInv_eq_fourier_neg ..).trans (packetTransform_eq_fourier ..).symm
  -- So `a x η` decays rapidly in `x` and `η`, and its moments in `η` decay rapidly in `x`.
  have bound (k m : ℕ) : ∃ C, ∀ x η, ‖η‖ ^ m * ‖‖x‖ ^ k • a x η‖ ≤ C := by
    obtain ⟨C, le⟩ : ∃ C, ∀ z, ‖z‖ ^ (k + m) * ‖packetTransform (bump χ c) h z‖ ≤ C := by
      simpa using Asymptotics.isBigO_top.1 (decay (k + m) (bump χ c))
    refine ⟨C, fun x η ↦ .trans ?_ (le (x, -η))⟩
    grw [← transform, pow_add, ← norm_fst_le, ← norm_snd_le]
    simp [mul_left_comm, mul_assoc]
  have moment (k n : ℕ) : ∃ C, ∀ x, Integrable (fun η ↦ ‖η‖ ^ n * ‖‖x‖ ^ k • a x η‖) ∧
      ∫ η, ‖η‖ ^ n * ‖‖x‖ ^ k • a x η‖ ≤ C := by
    obtain ⟨C, le⟩ := bound k 0
    obtain ⟨C', le'⟩ := bound k (n + (volume : Measure E).integrablePower)
    simp only [pow_zero, one_mul] at le
    exact ⟨_, fun x ↦ ⟨integrable_of_le_of_pow_mul_le (le x) (le' x) (by fun_prop),
      integral_pow_mul_le_of_le_of_pow_mul_le (le x) (le' x)⟩⟩
  have finite (x n) : Integrable fun η ↦ ‖η‖ ^ n * ‖a x η‖ := by
    simpa using ((moment 0 n).choose_spec x).1
  -- The transforms of the `a x` are smooth, and they agree with `⟪c, h⟫` near `x`. Glue them.
  have smooth (x) : ContDiff ℝ ∞ (𝓕 (a x)) := Real.contDiff_fourier fun n _ ↦ finite x n
  have near (x) : ∀ᵐ y, y ∈ ball x 1 → 𝓕 (a x) y = ⟪c, h y⟫_ℂ := by
    have inversion : 𝓕 (a x) =ᵐ[volume] part x := (integrable x).fourier_fourierInv_ae_eq
      ((integrable_norm_iff (continuous x).aestronglyMeasurable).1 (by simpa using finite x 0))
    filter_upwards [inversion] with y eq hy
    have one : χ (y - x) = 1 :=
      χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (mem_ball_iff_norm.1 hy).le)
    simp [eq, part, val_bump, one]
  obtain ⟨f, germ, ae_eq⟩ := exists_eventuallyEq_of_ae_eq_on_ball (smooth · |>.continuous) near
  -- Differentiate under the integral sign: the derivatives at `x` are bounded by the moments.
  have rapid (k n : ℕ) : ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
    obtain ⟨C, le⟩ := moment k n
    refine ⟨(2 * π) ^ n * C, fun x ↦ ?_⟩
    have derivative : ‖iteratedFDeriv ℝ n (𝓕 (a x)) x‖ ≤ (2 * π) ^ n * ∫ η, ‖η‖ ^ n * ‖a x η‖ := by
      rw [Real.iteratedFDeriv_fourier (fun m _ ↦ finite x m) (continuous x).aestronglyMeasurable
        le_rfl, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((finite x n).const_mul _) (.of_forall fun η ↦ ?_)
      grw [Circle.norm_smul, norm_fourierPowSMulRight_le, norm_innerSL_le, mul_one, mul_assoc]
    grw [((germ x).iteratedFDeriv ℝ n).eq_of_nhds, derivative, mul_left_comm]
    gcongr
    simpa [norm_smul, mul_left_comm _ (‖x‖ ^ k), integral_const_mul] using (le x).2
  have smooth_f : ContDiff ℝ ∞ f :=
    contDiff_iff_contDiffAt.2 fun x ↦ (smooth x).contDiffAt.congr_of_eventuallyEq (germ x)
  exact ⟨⟨f, smooth_f, rapid⟩, ae_eq⟩

end SchwartzL2
