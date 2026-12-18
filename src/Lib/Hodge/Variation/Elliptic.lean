import Lib.Analysis.Fourier.Regularity
import Lib.Hodge.Variation.Harmonic

/-!
# Elliptic operators plus a harmonic projection

This file proves the estimates behind the Hodge theorem, for a family of operators `Y k` on the
Schwartz functions from a Euclidean space `E` to a Hermitian space `V` of finite dimension, globally
elliptic uniformly in `k` (`SchwartzL2.IsElliptic`). The kernel of each `Y k` has finite dimension.
Let `H` be the projection onto a finite-dimensional space of harmonic vectors.

By Rellich's lemma and elliptic regularity, if `Y j + H` is injective and each `(Y k + H)* w` is
continuous in `k` at `j`, then the operators `Y k + H` are uniformly bounded below for `k` near `j`
(`IsElliptic.exists_norm_le`). If the adjoint of `Y j + H` is bounded below, then `(Y j + H) h = f`
has a weak solution, which is a Schwartz function (`IsElliptic.surjective_add_harmonicProj`).
`Lib.Hodge.Variation.Deformation` deduces the Hodge theorem with parameters.

Reference: Kodaira, Spencer, On deformations of complex analytic structures III, 1960; Warner,
Foundations of Differentiable Manifolds and Lie Groups, 1983, Chapter 6.
-/

open Adjointable Filter Submodule Topology InnerProductSpace

namespace Adjointable

variable {S κ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {l : Filter κ}

/-- If the operators `Z k` are not uniformly bounded below along `l`, then `Z (k i) (u i) → 0` for a
sequence `k` that tends to `l` and unit vectors `u i`. -/
theorem exists_tendsto_zero [l.IsCountablyGenerated] {Z : κ → Adjointable S}
    (unbounded : ¬∃ C, ∀ᶠ k in l, ∀ u, ‖u‖ ≤ C * ‖Z k u‖) :
    ∃ (k : ℕ → κ) (u : ℕ → S), Tendsto k atTop l ∧ (∀ i, ‖u i‖ = 1) ∧
      Tendsto (fun i ↦ Z (k i) (u i)) atTop (𝓝 0) := by
  push Not at unbounded
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  choose k mem v lt using fun i : ℕ ↦ frequently_iff.1 (unbounded (i + 1)) (hU.mem i)
  have pos (i) : 0 < ‖v i‖ := (lt i).trans_le' (by positivity)
  refine ⟨k, fun i ↦ (‖v i‖⁻¹ : ℂ) • v i, hU.tendsto mem,
    fun i ↦ by simp [norm_smul, (pos i).ne'],
    squeeze_zero_norm (fun i ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  simpa [norm_smul, field, pos i, mul_comm] using (lt i).le

end Adjointable

namespace SchwartzL2.IsElliptic

variable {E V κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {D : Adjointable (SchwartzL2 E V)} {Y : κ → Adjointable (SchwartzL2 E V)}
  (hY : IsElliptic Y) (j : κ)
include hY

/-- The kernel of a globally elliptic operator has finite dimension. -/
theorem finiteDimensional : FiniteDimensional ℂ (LinearMap.ker (Y j).1) := by
  -- Otherwise it has a bounded sequence of vectors at distance at least one (Riesz), against
  -- Rellich's lemma.
  by_contra infinite
  obtain ⟨R, e, -, le, apart⟩ := exists_seq_norm_le_one_le_norm_sub infinite
  obtain ⟨h, φ, mono, limit⟩ := hY.exists_subseq_tendsto (j := fun _ ↦ j) (u := (e ·)) le
    fun i ↦ norm_le_zero_iff.2 (e i).2
  obtain ⟨N, near⟩ := Metric.cauchySeq_iff'.1 limit.cauchySeq 1 one_pos
  refine (apart (mono N.lt_succ_self).ne').not_gt ?_
  simpa [dist_eq_norm, ← map_sub] using near _ N.le_succ

variable [FiniteDimensional ℂ D.harmonic]

/-- Let `H` be the projection onto a finite-dimensional space of harmonic vectors. By elliptic
regularity for `Y j`, a weak solution `h` of `(Y j + H) h = f`, with `f` Schwartz, is a Schwartz
function that solves the equation. -/
theorem exists_add_harmonicProj_eq {h f} (weak : IsWeakSolution (Y j + D.harmonicProj) h f) :
    ∃ v, (Y j + D.harmonicProj) v = f ∧ toL2 v = h := by
  -- Let `w` be the projection of `h` to the harmonic vectors. Then `Y h = f - w`.
  have := FiniteDimensional.completeSpace ℂ D.harmonic
  let ι := toL2.toContinuousLinearMap ∘L D.harmonic.subtypeL
  let w := ι.adjoint h
  have solves : IsWeakSolution (Y j) h (f - w) := fun u ↦ by
    have harmonic : ⟪u, w⟫_ℂ = ⟪toL2 (D.harmonicProj u), h⟫_ℂ := by
      simpa [coe_harmonicProj] using! ι.adjoint_inner_right (orthogonalProjectionOnto _ u) h
    simpa [inner_sub_right, inner_add_left, harmonic, eq_sub_iff_add_eq] using weak u
  obtain ⟨v, rfl⟩ := hY.mem_range solves
  exact ⟨v, isWeakSolution_toL2_iff.1 weak, rfl⟩

/-- If the adjoint of `Y + H` is bounded below, then `Y + H` maps the Schwartz functions onto
themselves. -/
theorem surjective_add_harmonicProj {C : ℝ}
    (below : ∀ u, ‖u‖ ≤ C * ‖star (Y j + D.harmonicProj) u‖) :
    Function.Surjective ⇑(Y j + D.harmonicProj) := by
  -- The form `(Y + H)* u ↦ ⟪f, u⟫` is bounded. So it extends to `L²` (Hahn–Banach), where it is the
  -- inner product with some `h` (Riesz). This `h` is a weak solution.
  intro f
  let e := toL2.toLinearMap ∘ₗ (star (Y j + D.harmonicProj)).1
  have bound (u) : ‖innerₛₗ ℂ f u‖ ≤ ‖f‖ * C * ‖e u‖ := by
    grw [innerₛₗ_apply_apply, norm_inner_le_norm, below u, mul_assoc]
    rfl
  obtain ⟨g, extension, -⟩ := exists_extension_norm_eq _ ((innerₛₗ ℂ f).compLeftInverse e)
  obtain ⟨h, rfl⟩ := (toDual ℂ _).surjective g
  have weak (u) : ⟪h, e u⟫_ℂ = ⟪f, u⟫_ℂ :=
    (extension ⟨_, u, rfl⟩).trans ((innerₛₗ ℂ f).compLeftInverse_apply_of_bdd e ⟨_, bound⟩ u _ rfl)
  obtain ⟨v, solves, -⟩ := hY.exists_add_harmonicProj_eq j (h := h) (f := f) fun u ↦ by
    simpa only [inner_conj_symm] using! congr(starRingEnd ℂ $(weak u))
  exact ⟨v, solves⟩

variable [TopologicalSpace κ] [FirstCountableTopology κ]

/-- A lower bound that is uniform in the parameter. Let the family `Y` be globally elliptic,
uniformly in `k`, and let `H` be the projection onto the finite-dimensional space of harmonic
vectors of `D`. Let
`Y j + H` be injective, and let each `(Y k + H)* w` be continuous in `k` at `j`. Then
`‖u‖ ≤ C ‖(Y k + H) u‖` for all `u` and all `k` near `j`, with one constant `C`. -/
theorem exists_norm_le (injective : Function.Injective ⇑(Y j + D.harmonicProj))
    (continuous : ∀ w, ContinuousAt (fun k ↦ star (Y k + D.harmonicProj) w) j) :
    ∃ C, ∀ᶠ k in 𝓝 j, ∀ u, ‖u‖ ≤ C * ‖(Y k + D.harmonicProj) u‖ := by
  -- Otherwise `(Y k + H) u → 0` for some `k → j` and unit vectors `u`. Then
  -- `Y k u = (Y k + H) u - H u` is bounded, so by Rellich's lemma a subsequence converges to a unit
  -- vector `h`.
  by_contra unbounded
  obtain ⟨k, u, near, unit, small⟩ := exists_tendsto_zero unbounded
  obtain ⟨C, le⟩ := small.norm.bddAbove_range
  have bounded (i) : ‖Y (k i) (u i)‖ ≤ C + 1 := by
    have projection : ‖D.harmonicProj (u i)‖ ≤ 1 := by
      simpa [coe_harmonicProj, unit] using norm_starProjection_apply_le D.harmonic (u i)
    simpa using norm_sub_le_of_le (le ⟨i, rfl⟩) projection
  obtain ⟨h, φ, mono, limit⟩ := hY.exists_subseq_tendsto (unit · |>.le) bounded
  -- It solves `(Y j + H) h = 0` weakly, so it is a Schwartz function in the kernel of `Y j + H`.
  have weak : IsWeakSolution (Y j + D.harmonicProj) h 0 := fun w ↦ by
    have test : Tendsto (fun i ↦ toL2 (star (Y (k i) + D.harmonicProj) w)) atTop (𝓝 _) :=
      (toL2.continuous.tendsto _).comp ((continuous w).tendsto.comp near)
    refine tendsto_nhds_unique ((test.comp mono.tendsto_atTop).inner limit) ?_
    simpa only [Function.comp, LinearIsometry.inner_map_map, inner_star_left] using
      (tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) (small.comp mono.tendsto_atTop)
  obtain ⟨v, zero, rfl⟩ := hY.exists_add_harmonicProj_eq j weak
  simpa [(map_eq_zero_iff _ injective).1 zero, unit] using limit.norm

end SchwartzL2.IsElliptic
