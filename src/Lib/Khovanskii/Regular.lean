import Lib.Khovanskii.Basic

/-!
# Counting the regular solutions of a system of equations

This file collects the facts of differential calculus that are needed to count the solutions of a
system `Φ x = y`, where `Φ : E → V` is a map of real normed spaces, usually of finite dimension. A
solution `x` is regular if the derivative of `Φ` at `x` is bijective, and `regularFiber Φ y` is the
set of regular solutions.

This set is invariant under a linear change of the equations. The number of its points does not
decrease when an implicit function is replaced by a new unknown and its equation
(`encard_regularFiber_le_of_simple_root`). For continuously differentiable `Φ` it is lower
semicontinuous in `y`, by the inverse function theorem (`lowerSemicontinuous_encard_regularFiber`).
For differentiable `Φ`, by Sard's theorem in equal dimensions, all solutions are regular for almost
every `y` (`ae_forall_bijective_fderiv`). `Lib.Khovanskii.Curve` and `Lib.Khovanskii.FewZeros` use
these facts on the way to bounds of Khovanskii's type.
-/

open Set Function Module Filter Topology
open scoped ENNReal

/-- A set with more than `c` elements has a finite subset with more than `c` elements. -/
theorem Set.exists_finite_subset_lt_encard {α : Type*} {s : Set α} {c : ℝ≥0∞} (lt : c < s.encard) :
    ∃ Z ⊆ s, Z.Finite ∧ c < Z.encard := by
  obtain finite | infinite := s.finite_or_infinite
  · exact ⟨s, subset_rfl, finite, lt⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt lt.ne_top
  obtain ⟨Z, subset, card⟩ := exists_subset_encard_eq (k := n) (le_top.trans infinite.encard_eq.ge)
  exact ⟨Z, subset, finite_of_encard_eq_coe card, by simpa [card]⟩

/-- If each of a family of disjoint sets meets `S`, then `S` has at least as many elements as the
family. -/
theorem Set.PairwiseDisjoint.encard_le_of_nonempty_inter {α ι : Type*} [Nonempty α] {Z : Set ι}
    {O : ι → Set α} {S : Set α} (disjoint : Z.PairwiseDisjoint O)
    (meets : ∀ p ∈ Z, (S ∩ O p).Nonempty) : Z.encard ≤ S.encard := by
  choose! x mem using meets
  exact encard_le_encard_of_injOn (fun p hp => (mem p hp).1)
    fun p hp q hq same => disjoint.elim_set hp hq (x p) (mem p hp).2 (same ▸ (mem q hq).2)

namespace Khovanskii

variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {Φ : E → V} {y : V}

/-! ### Dimensions and derivatives -/

/-- Two spaces with a linear bijection between them have the same dimension. -/
theorem finrank_eq_of_bijective {L : E →L[ℝ] V} (hL : Bijective L) : finrank ℝ E = finrank ℝ V :=
  (LinearEquiv.ofBijective L.toLinearMap hL).finrank_eq

/-- The solution of an invertible linear system is regular. -/
theorem mem_regularFiber_of_bijective (L : E →L[ℝ] V) (hL : Bijective L) {x : E} (eq : L x = y) :
    x ∈ regularFiber L y :=
  ⟨eq, by rwa [L.fderiv]⟩

/-- The partial derivative in the second variable is the restriction of the derivative to the second
factor. -/
theorem fderiv_partial_right {H : E × W → V} (hH : Differentiable ℝ H) (x : E) (u : W) :
    fderiv ℝ (fun u => H (x, u)) u = (fderiv ℝ H (x, u)).comp (.inr ℝ E W) :=
  ((hH _).hasFDerivAt.comp u (hasFDerivAt_prodMk_right x u)).fderiv

/-- The chain rule along a graph: the derivative of `x ↦ H (x, φ x)` in the direction `ξ` is that of
`H` in the direction `(ξ, dφ ξ)`. -/
theorem fderiv_comp_graph {H : E × W → V} {φ : E → W} (hH : Differentiable ℝ H)
    (hφ : Differentiable ℝ φ) (x ξ : E) :
    fderiv ℝ (fun x => H (x, φ x)) x ξ = fderiv ℝ H (x, φ x) (ξ, fderiv ℝ φ x ξ) := by
  have graph := (hasFDerivAt_id x).prodMk (hφ x).hasFDerivAt
  exact congr($(((hH _).hasFDerivAt.comp x graph).fderiv) ξ)

/-! ### Regrouping the equations -/

variable [FiniteDimensional ℝ V]

/-- For a linear isomorphism `e`, the derivative of `e ∘ Φ` at `x` is bijective if and only if that
of `Φ` is. -/
theorem bijective_fderiv_comp_iff (e : V ≃ₗ[ℝ] W) {x : E} :
    Bijective (fderiv ℝ (fun x => e (Φ x)) x) ↔ Bijective (fderiv ℝ Φ x) := by
  change Bijective (fderiv ℝ (e.toContinuousLinearEquiv ∘ Φ) x) ↔ _
  rw [ContinuousLinearEquiv.comp_fderiv]
  exact e.bijective.of_comp_iff' _

/-- For a linear isomorphism `e`, the systems `e (Φ x) = e y` and `Φ x = y` have the same regular
solutions. -/
theorem regularFiber_comp (e : V ≃ₗ[ℝ] W) :
    regularFiber (fun x => e (Φ x)) (e y) = regularFiber Φ y := by
  simp only [regularFiber, e.injective.eq_iff, bijective_fderiv_comp_iff]

/-- Moving the first of `m + 1` real equations to the end does not change the regular solutions. -/
theorem regularFiber_tail_head {m : ℕ} {f : E → Fin (m + 1) → ℝ} {t : Fin (m + 1) → ℝ} :
    regularFiber (fun x => ((Φ x, Fin.tail (f x)), f x 0)) ((y, Fin.tail t), t 0) =
      regularFiber (fun x => (Φ x, f x)) (y, t) :=
  regularFiber_comp (Φ := fun x => (Φ x, f x)) (y := (y, t))
    (.prodCongr (.refl ..) ((Fin.consLinearEquiv ℝ fun _ => ℝ).symm ≪≫ₗ .prodComm ..) ≪≫ₗ
      (LinearEquiv.prodAssoc ..).symm)

variable [FiniteDimensional ℝ W]

/-- Exchanging the last group of equations `f = u` with a single real equation `g = v` does not
change the regular solutions. -/
theorem regularFiber_swap {f : E → W} {g : E → ℝ} {u : W} {v : ℝ} :
    regularFiber (fun x => ((Φ x, g x), f x)) ((y, v), u) =
      regularFiber (fun x => ((Φ x, f x), g x)) ((y, u), v) :=
  regularFiber_comp (Φ := fun x => ((Φ x, f x), g x)) (y := ((y, u), v))
    (.prodAssoc .. ≪≫ₗ .prodCongr (.refl ..) (.prodComm ..) ≪≫ₗ (LinearEquiv.prodAssoc ..).symm)

variable [FiniteDimensional ℝ E]

/-! ### Square systems and implicit functions -/

/-- A linear map between spaces of the same finite dimension is bijective if and only if its kernel
is zero. -/
theorem bijective_iff_map_eq_zero (dim : finrank ℝ E = finrank ℝ W) (L : E →L[ℝ] W) :
    Bijective L ↔ ∀ ξ, L ξ = 0 → ξ = 0 := by
  rw [← injective_iff_map_eq_zero]
  exact and_iff_left_of_imp (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).1

section Root

variable {φ : E → W} {p : E × W → W} {H : E × W → V} {c : W} (hφ : Differentiable ℝ φ)
  (hp : Differentiable ℝ p) (hH : Differentiable ℝ H)
  (root : ∀ x, φ x ∈ regularFiber (p ⟨x, ·⟩) c)
include hφ hp hH root

/-- **Lifting along a simple root.** Let `φ`, `p` and `H` be differentiable, and let `φ x` be a
regular solution `u` of `p (x, u) = c` for every `x`. If `x` is a regular solution of
`H (x, φ x) = y`, then `(x, φ x)` is one of `p = c`, `H = y`. -/
theorem mem_regularFiber_of_simple_root {x} (hx : x ∈ regularFiber (fun x => H (x, φ x)) y) :
    (x, φ x) ∈ regularFiber (fun z => (p z, H z)) (c, y) := by
  -- The kernel of `dp` is tangent to the graph of `φ`, and `dH` is injective along the graph.
  have value (x) : p (x, φ x) = c := (root x).1
  refine ⟨Prod.ext (value x) hx.1, ?_⟩
  rw [bijective_iff_map_eq_zero (by simp [finrank_eq_of_bijective hx.2, add_comm])]
  rintro ⟨ξ, υ⟩ zero
  obtain ⟨killed_p, killed_H⟩ : fderiv ℝ p (x, φ x) (ξ, υ) = 0 ∧
      fderiv ℝ H (x, φ x) (ξ, υ) = 0 := by
    simpa [(hp _).fderiv_prodMk (hH _)] using zero
  have tangent : fderiv ℝ p (x, φ x) (ξ, fderiv ℝ φ x ξ) = 0 := by
    simp [← fderiv_comp_graph hp hφ, value]
  obtain rfl : υ = fderiv ℝ φ x ξ := sub_eq_zero.1 <| (root x).2.injective <| by
    simpa [fderiv_partial_right hp, Prod.mk_zero_zero, ← map_sub] using congr($killed_p - $tangent)
  obtain rfl : ξ = 0 := hx.2.injective (by rw [fderiv_comp_graph hH hφ, killed_H, map_zero])
  simp

/-- Let `φ`, `p` and `H` be differentiable. If `φ x` is a regular solution `u` of `p (x, u) = c` for
every `x`, then `H (x, φ x) = y` has at most as many regular solutions as `p = c`, `H = y` in
`(x, u)`. -/
theorem encard_regularFiber_le_of_simple_root :
    (regularFiber (fun x => H (x, φ x)) y).encard ≤
      (regularFiber (fun z => (p z, H z)) (c, y)).encard :=
  encard_le_encard_of_injOn (fun _ => mem_regularFiber_of_simple_root hφ hp hH root)
    fun _ _ _ _ => congrArg Prod.fst

end Root

/-! ### Almost every value is regular, and regular preimages persist -/

open MeasureTheory in
/-- **Sard's theorem** in equal dimensions: for a differentiable map `Φ` and almost every `y`, the
derivative of `Φ` is bijective at every preimage of `y`. -/
theorem ae_forall_bijective_fderiv [MeasurableSpace W] [BorelSpace W] (μ : Measure W)
    [μ.IsAddHaarMeasure] {Φ : V → W} (hΦ : Differentiable ℝ Φ) (dim : finrank ℝ V = finrank ℝ W) :
    ∀ᵐ y ∂μ, ∀ x, Φ x = y → Bijective (fderiv ℝ Φ x) := by
  let e : W ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq dim.symm
  let D (w : W) : W →L[ℝ] W := (fderiv ℝ Φ (e w)).comp e.toContinuousLinearMap
  have critical_null : μ ((Φ ∘ e) '' {w | (D w).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun w _ => ((hΦ (e w)).hasFDerivAt.comp w e.hasFDerivAt).hasFDerivWithinAt) fun _ hw => hw
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 critical_null] with y hy x hx
  obtain ⟨w, rfl⟩ := e.surjective x
  have det_ne : (D w).det ≠ 0 := fun hw => hy ⟨w, hw, hx⟩
  exact (Bijective.of_comp_iff _ e.bijective).1
    ((D w).toContinuousLinearEquivOfDetNeZero det_ne).bijective

/-- **Regular solutions persist.** Let `Φ` be continuously differentiable, and let `p` be a regular
solution of `Φ x = y`. Every neighbourhood of `p` contains a regular solution of `Φ x = y'` for all
`y'` near `y`. -/
theorem eventually_nonempty_regularFiber_inter (hΦ : ContDiff ℝ 1 Φ) {p : E} {O : Set E}
    (hp : p ∈ regularFiber Φ y) (hO : O ∈ 𝓝 p) :
    ∀ᶠ y' in 𝓝 y, (regularFiber Φ y' ∩ O).Nonempty := by
  -- The points near `p` are regular. By the inverse function theorem they cover a neighbourhood of
  -- `y`.
  obtain ⟨rfl, regular⟩ := hp
  have near : ∀ᶠ x in 𝓝 p, (fderiv ℝ Φ x).IsInvertible :=
    (hΦ.continuous_fderiv one_ne_zero).continuousAt.eventually <|
      ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds
        ⟨(LinearEquiv.ofBijective _ regular).toContinuousLinearEquiv, rfl⟩
  rw [← (hΦ.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 regular.surjective), eventually_map]
  filter_upwards [near, hO] with x invertible mem using ⟨x, ⟨rfl, invertible.bijective⟩, mem⟩

/-- For a continuously differentiable map `Φ`, the number of regular solutions of `Φ x = y` is a
lower semicontinuous function of `y`. -/
theorem lowerSemicontinuous_encard_regularFiber (hΦ : ContDiff ℝ 1 Φ) :
    LowerSemicontinuous fun y => ((regularFiber Φ y).encard : ℝ≥0∞) := fun y _ lt => by
  -- Separate finitely many regular solutions by disjoint neighbourhoods `O p`. Each of these
  -- contains a regular solution for all `y'` near `y`.
  obtain ⟨Z, subset, finite, lt⟩ := exists_finite_subset_lt_encard lt
  obtain ⟨O, hO, disjoint⟩ := Z.pairwiseDisjoint_nhds.exists_mem_filter finite
  filter_upwards [finite.eventually_all.2 fun p hp =>
    eventually_nonempty_regularFiber_inter hΦ (subset hp) (hO p)] with y' meets
  exact lt.trans_le (ENat.toENNReal_mono (disjoint.encard_le_of_nonempty_inter meets))

end Khovanskii


