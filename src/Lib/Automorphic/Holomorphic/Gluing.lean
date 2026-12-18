import Lib.Automorphic.Holomorphic.Slash
import Lib.Hermitian.BoundedDomain.ChartAction

/-!
# Gluing along a group with dense orbits

This file builds a holomorphic function on a hermitian symmetric domain from compatible local
functions. Let a group `W` act on the domain by automorphisms `π w`, with dense orbits
(`HasDenseOrbits`). A chart `c` identifies the domain with an open subset of `ℂ^d` and the base
point with `0`; the action in the chart is written `w ∗ z`, and `j` is its factor of automorphy. Let
`B` be an open neighbourhood of `0`, and let `f w` be holomorphic functions on `B` with `f (v w) =
(f v) ∣ w` at `0`, in weight `k`, whenever `w ∗ 0 ∈ B`. Then `f w = F ∣ w` on `B` for one
holomorphic function `F` on the domain (`exists_isHolomorphic_slash_eq`). Indeed the sets `w ∗ B`
cover the domain, and on their overlaps the local definitions of `F` agree on the dense orbit of
`0`. If the values `(F ∣ w)(y₀)` at the base point are bounded and invariant under a group `Λ`, then
`F` has weight `k` for `Λ` and bounded Petersson norm (`HasDenseOrbits.mem_boundedForms`).
`New.Shimura.SmallForms.Deformation.Rigidity` uses this to glue deformed translates of cusp forms.
-/

open Matrix Set Topology Filter

namespace HermitianDatum.Chart

variable {n : ℕ} {D : HermitianDatum n} (c : D.Chart) {W : Type} [Group W]
  {π : W →* Matrix (Fin n) (Fin n) ℝ}

local notation:max w " ∗ " z:max => c.act (π w) z

/-- The factor of automorphy of `w`, in the chart. -/
local notation "j(" w ", " z ")" => D.automorphyFactor (Matrix.map (π w) Complex.ofReal) (c.point z)

/-- **Gluing.** Let the members `w` of a group act on the domain by automorphisms `π w`, with dense
orbits; write `w ∗ z` for this action in the chart `c`. Let `f w` be holomorphic functions on an
open neighbourhood `B` of `0` in the chart that obey the law of automorphy of weight `k` at `0`:
`f v (w ∗ 0) = j(w, 0) ^ k f (v w) 0` if `w ∗ 0` is in `B`. Then the `f w` are the translates
`F ∣ w` of one holomorphic function `F` on the domain. -/
theorem exists_isHolomorphic_slash_eq (dense : D.HasDenseOrbits π) {B} (isOpen : IsOpen B)
    (centre : 0 ∈ B) (subset : B ⊆ c.target) {f : W → _ → ℂ} (hf : ∀ w, AnalyticOnNhd ℂ (f w) B)
    {k} (law : ∀ v w, w ∗ 0 ∈ B → f v (w ∗ 0) = j(w, 0) ^ k * f (v * w) 0) :
    ∃ F, D.IsHolomorphic F ∧ ∀ w, ∀ z ∈ B, D.slash k (π w) F (c.point z) = f w z := by
  -- The value of `F` at `w ∗ z` has to be `φ w z`. As `j` is a cocycle, the law says that these
  -- values agree on the orbit of `0`.
  let φ (w z) := j(w, z) ^ k * f w z
  have hφ (w) : AnalyticOnNhd ℂ (φ w) B :=
    (((c.isHolomorphic_iff.1 (D.automorphyFactor_mem_growthLE _).1).mono subset).pow k).mul (hf w)
  have orbit (v w) (hw : w ∗ 0 ∈ B) : φ v (w ∗ 0) = φ (v * w) 0 := by
    have aut := dense.isRealAut w
    have cocycle : j(v * w, 0) = j(v, w ∗ 0) * j(w, 0) := by
      rw [map_mul, aut.automorphyFactor_mul (c.point_mem (subset centre)),
        c.point_act aut (subset centre)]
    simp only [φ, law v w hw, cocycle, mul_pow, mul_assoc]
  have act (w) := c.analyticOnNhd_act (dense.isRealAut w)
  have mul (v w) {z} (hz : z ∈ c.target) : v ∗ (w ∗ z) = (v * w) ∗ z := by
    rw [map_mul, c.act_mul (dense.isRealAut w) hz]
  -- The equation `φ v ∘ w = φ (v w)` holds on the orbit of `0`, so wherever both sides are defined.
  have agree (v w) {z} (hz : z ∈ B) (hw : w ∗ z ∈ B) : φ v (w ∗ z) = φ (v * w) z := by
    have continuous := (act w z (subset hz)).continuousAt
    refine c.eq_of_eventually_orbit dense (subset hz) ((hφ v _ hw).continuousAt.comp continuous)
      (hφ _ z hz).continuousAt ?_
    filter_upwards [isOpen.mem_nhds hz, continuous (isOpen.mem_nhds hw)] with _ hx hwx u rfl
    rw [mem_preimage, mul w u (subset centre)] at hwx
    rw [Function.comp, mul w u (subset centre), orbit _ _ hwx, orbit _ _ hx, mul_assoc]
  -- As orbits are dense, some element `u y` takes `y` into `B`. Put `F y = φ (u y)⁻¹ (u y ∗ y)`.
  have enters (y) (hy : y ∈ c.target) : ∃ u, u ∗ y ∈ B := by
    simpa [inter_nonempty_iff_exists_right] using
      mem_closure_iff.1 (c.target_subset_closure dense hy (subset centre)) _ isOpen centre
  choose! u mem using enters
  let F (y) := φ (u y)⁻¹ ((u y) ∗ y)
  have value (w) {z} (hz : z ∈ B) : F (w ∗ z) = φ w z := by
    have inside := mem _ (c.act_mem (dense.isRealAut w) (subset hz))
    simp only [F, mul _ w (subset hz)] at inside ⊢
    rw [agree _ _ hz inside, inv_mul_cancel_left]
  refine ⟨F ∘ c.coord, c.isHolomorphic_comp_coord fun y hy ↦ ?_, fun w z hz ↦ ?_⟩
  · -- Near `y` the function is `φ (u y)⁻¹ ∘ u y`.
    refine ((hφ (u y)⁻¹ _ (mem y hy)).comp (act _ y hy)).congr ?_
    filter_upwards [c.isOpen_target.mem_nhds hy,
      (act _ y hy).continuousAt (isOpen.mem_nhds (mem y hy))] with x hx inside
    simpa [mul _ _ hx, c.act_one hx] using (value (u y)⁻¹ inside).symm
  · have j_ne := (dense.isRealAut w).automorphyFactor_ne_zero (c.point_mem (subset hz))
    exact div_eq_of_eq_mul (pow_ne_zero k j_ne) ((value w hz).trans (mul_comm ..))

omit c in
/-- **A criterion for bounded forms.** Let the automorphisms `π w` have dense orbits, and let `F` be
a holomorphic function whose values `(F ∣ w)(y₀)` at the base point, in weight `k`, are bounded. Let
each member of a group `Λ` of integral automorphisms be some `π v` such that these values are the
same for `v w` and `w`. Then `F` has weight `k` for `Λ` and bounded Petersson norm. -/
theorem _root_.HermitianDatum.HasDenseOrbits.mem_boundedForms (dense : D.HasDenseOrbits π)
    {Λ : Subgroup D.aut} {k F C} (hF : D.IsHolomorphic F)
    (bound : ∀ w, ‖D.slash k (π w) F D.base‖ ≤ C)
    (invariant : ∀ g ∈ Λ, ∃ v, π v = D.realMatrix g ∧
      ∀ w, D.slash k (π (v * w)) F D.base = D.slash k (π w) F D.base) : F ∈ D.boundedForms Λ k := by
  -- It suffices to check the weight and the bound on the dense orbit of the base point.
  have aut := dense.isRealAut
  have orbit := range_subset_iff.2 fun w ↦ (aut w).mapsTo base_mem_domain
  refine ⟨hF, fun g hg ↦ ?_, C, fun y hy ↦ ?_⟩
  · obtain ⟨v, eq, same⟩ := invariant g hg
    rw [← eq]
    refine EqOn.of_subset_closure (forall_mem_range.2 fun w ↦ ?_) (hF.slash (aut _)).continuousOn
      hF.continuousOn orbit (dense.dense base_mem_domain)
    have values : D.slash k (π w) (D.slash k (π v) F) D.base = D.slash k (π w) F D.base := by
      rw [slash_slash (aut w) base_mem_domain, ← map_mul, same]
    have j_ne := (aut w).automorphyFactor_ne_zero base_mem_domain
    exact (div_left_inj₀ (pow_ne_zero k j_ne)).1 values
  · refine ((hF.continuousOn_peterssonNorm k y hy).mono orbit).closure_le
      (dense.dense base_mem_domain hy) continuousWithinAt_const (forall_mem_range.2 fun w ↦ ?_)
    simpa [← peterssonNorm_slash (aut w) base_mem_domain, peterssonNorm.eq_1 _ _ _ D.base,
      kernelMetric_base] using bound w

end HermitianDatum.Chart
