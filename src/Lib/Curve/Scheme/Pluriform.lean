import Definitions.Curve.Pluriform
import Lib.Curve.Scheme.BaseChange

/-!
# Pluricanonical forms on a smooth curve

This file identifies the regular pluricanonical forms of a curve with a Riemann–Roch space.

Let `K / k` be a separably generated function field of one variable (`IsFunctionField`). An `m`-fold
differential is an element of the `m`-th tensor power of `Ω[K⁄k]` over `K`; `power k m ω` is
`ω^{⊗m}`, and for a set `A` of functions `pluriformsOn k m A` is the `k`-span of the
`c du₁ ⊗ ⋯ ⊗ du_m` with `c, uᵢ ∈ A`. A form is regular at a point if it lies in this span for the
local ring `A` of the point.

For `ω ≠ 0` every `m`-fold differential is `s ω^{⊗m}` for a unique `s ∈ K` (`bijective_smul_power`).
On a smooth proper curve over a perfect field it is regular off a set of points if and only if
`div s + m div ω ≥ 0` there (`smul_power_mem_pluriforms_iff`). The proof writes `ω = f du` for a
uniformiser `u` at each place. This is applied in `New.Curves.SharpMordell.Pair.Sections`.
-/

open Module PiTensorProduct KaehlerDifferential WithZero
open scoped TensorProduct

noncomputable section

namespace Curve

variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

/-! ### The tensor power is a line -/

theorem power_smul (c : K) (ω : Ω[K⁄k]) : power k m (c • ω) = c ^ m • power k m ω := by
  simpa [power] using (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m ↦ c) fun _ ↦ ω

variable [IsFunctionField k K] {ω : Ω[K⁄k]}

/-- For `ω ≠ 0`, the product `η₁ ⊗ ⋯ ⊗ η_m` is `∏ (ηᵢ / ω)` times `ω^{⊗m}`. -/
theorem tprod_eq_smul_power (hω : ω ≠ 0) (η : Fin m → Ω[K⁄k]) :
    tprod K η = (∏ i, formRatio (η i) ω) • power k m ω := by
  simpa only [formRatio_smul_cancel hω, power, RingHom.id_apply] using
    (PiTensorProduct.tprod K).map_smul_univ (fun i ↦ formRatio (η i) ω) fun _ ↦ ω

/-- For `ω ≠ 0`, every `m`-fold differential is `s ω^{⊗m}` for a unique function `s`. -/
theorem bijective_smul_power (hω : ω ≠ 0) : Function.Bijective fun s : K ↦ s • power k m ω := by
  -- The basis `ω` of the differentials gives a basis of the tensor power with one element.
  let b := Basis.piTensorProduct fun _ : Fin m ↦
    FiniteDimensional.basisSingleton Unit (finrank_kaehlerDifferential k K) ω hω
  simpa [b, power, Function.comp_def] using
    b.equivFun.symm.bijective.comp (Equiv.funUnique _ K).symm.bijective

/-- For `ω ≠ 0`, the forms `s η^{⊗m}` and `t ω^{⊗m}` are equal if and only if
`s (η / ω) ^ m = t`. -/
theorem smul_power_eq_smul_power_iff (hω : ω ≠ 0) {η : Ω[K⁄k]} {s t : K} :
    s • power k m η = t • power k m ω ↔ s * formRatio η ω ^ m = t := by
  rw [← (bijective_smul_power (m := m) hω).injective.eq_iff, mul_smul, ← power_smul,
    formRatio_smul_cancel hω]

/-! ### Regular forms -/

/-- Over a perfect field and for `ω ≠ 0`, the form `s ω^{⊗m}` is regular at the place `P` if and
only if `s = 0` or `ord s + m ord ω ≥ 0` at `P`. -/
theorem smul_power_mem_pluriformsOn_iff [PerfectField k] (hω : ω ≠ 0) (P : Place k K) {s : K} :
    s • power k m ω ∈ pluriformsOn k m (P.ring : Set K) ↔ P.1 s ≤ exp (m * P.ordForm ω) := by
  -- Write the form as `r (du)^m` for a uniformiser `u`. Both sides say that `r` is regular.
  let u := P.uniformizer
  have hdu : diff k u ≠ 0 := P.diff_uniformizer_ne_zero
  let r := s * formRatio ω (diff k u) ^ m
  have expand : s • power k m ω = r • power k m (diff k u) :=
    (smul_power_eq_smul_power_iff hdu).2 rfl
  rw [expand, P.valuation_le_iff_mul_zpow_mem hω, zpow_natCast]
  change _ ↔ r ∈ P.ring
  refine ⟨fun mem ↦ ?_, fun regular ↦ ?_⟩
  · -- Each `c df₁ ⊗ ⋯ ⊗ df_m` has the regular coefficient `c ∏ (dfᵢ / du)`.
    let O := ValuationSubring.IsOver.toSubalgebra P.algebraMap_mem_ring
    have le : pluriformsOn k m P.ring ≤
        O.toSubmodule.map (.smulRight .id (power k m (diff k u))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, f, hf, rfl⟩
      exact ⟨c * ∏ i, derivation k u (f i), P.ring.mul_mem _ _ hc
        (prod_mem fun i _ ↦ P.valuation_derivation_le_one P.ord_uniformizer (hf i)),
        by simp [tprod_eq_smul_power hdu, smul_smul, derivation_apply, u]⟩
    obtain ⟨r', regular, eq⟩ := le mem
    rwa [← (bijective_smul_power hdu).injective eq]
  · exact Submodule.subset_span ⟨r, regular, fun _ ↦ u, fun _ ↦ P.uniformizer_mem_ring, rfl⟩

end Curve

namespace SmoothCurve

open AlgebraicGeometry Curve

/-- **Regular pluricanonical forms.** On a smooth proper curve over a perfect field and for `ω ≠ 0`,
the form `s ω^{⊗m}` is regular at every point off `T` if and only if `s = 0` or
`ord s + m ord ω ≥ 0` at each place whose point is off `T`. -/
theorem smul_power_mem_pluriforms_iff {k : Type} [Field k] [PerfectField k] {C : SmoothCurve k}
    {T : Set C.X} {m : ℕ} {ω : Ω[C.field⁄k]} (hω : ω ≠ 0) {s : C.field} :
    s • power k m ω ∈ C.pluriforms T m ↔ ∀ P, C.point P ∉ T → P.1 s ≤ exp (m * P.ordForm ω) := by
  -- The left side asks for regularity at all points off `T`, the right side at the points of
  -- places.
  simp only [pluriforms, Submodule.mem_iInf, ← smul_power_mem_pluriformsOn_iff hω]
  refine ⟨fun regular P off ↦ by simpa using! regular _ off, fun regular z off ↦ ?_⟩
  obtain rfl | ⟨P, rfl⟩ := eq_genericPoint_or_exists_point_eq z
  · -- At the generic point all functions are regular. For `ω = f dt` the form is `s f^m (dt)^m`.
    obtain ⟨f, t, rfl⟩ := exists_smul_diff_eq ω
    rw [power_smul, smul_smul]
    refine Submodule.subset_span ⟨s * f ^ m, ?_, fun _ ↦ t, ?_, rfl⟩ <;>
      simp [localRing_genericPoint]
  · -- At the point of a place the local ring is the ring of the place.
    simpa using! regular P off

end SmoothCurve
