import Lib.Field.LinearDisjointness.BaseChange
import Lib.Field.Transcendence.Dimension

/-!
# Linear systems and their fields of ratios

This file says in terms of fields when a linear system defines a birational map. A linear system is
given as a subset `U` of a function field `K / k`. The quotients of its members generate the field
of ratios (`fieldOfRatios`), which is the function field of the image of the rational map of `U`.
The system is birational if this field is all of `K` (`IsBirationalSystem`).

A quotient is linear in its numerator and can be inverted, so the field of ratios contains the
quotients of linear combinations of members, even with coefficients in that field. Hence it depends
only on the linear span of `U` (`fieldOfRatios_span`), and a system that spans `K` over a subfield
of its field of ratios is birational (`IsBirationalSystem.of_span_eq_top`). The field of ratios
commutes with an extension of the constants (`fieldOfRatios_image`). These notions are used for
big divisors (`Lib.Birational.Growth`), pluricanonical systems (`Lib.Birational.Canonical`) and
projective models (`Lib.Projective.Variety`).
-/

namespace FunctionField

open IntermediateField Pointwise Set Submodule

variable {k K F L : Type*} [Field k] [Field K] [Field F] [Field L] [Algebra k K] {U V : Set K}

variable (k) in
/-- The subfield generated over `k` by the quotients of members of `U`: the function field of the
image of the rational map that the linear system `U` defines. -/
noncomputable abbrev fieldOfRatios (U : Set K) : IntermediateField k K := adjoin k (U / U)

variable (k) in
/-- The ratios of elements of `U` generate the field: the linear system `U` is birational. -/
def IsBirationalSystem (U : Set K) : Prop := fieldOfRatios k U = ⊤

theorem div_mem_fieldOfRatios {f g : K} (hf : f ∈ U) (hg : g ∈ U) : f / g ∈ fieldOfRatios k U :=
  subset_adjoin k _ (div_mem_div hf hg)

theorem fieldOfRatios_le {E : IntermediateField k K} (h : ∀ f ∈ U, ∀ g ∈ U, f / g ∈ E) :
    fieldOfRatios k U ≤ E :=
  adjoin_le_iff.2 (div_subset_iff.2 h)

/-- A subfield that contains `f / c` for all `f ∈ U` and one fixed `c ≠ 0` contains the field of
ratios of `U`. -/
theorem fieldOfRatios_le_of_div_mem {E : IntermediateField k K} {c : K} (hc : c ≠ 0)
    (h : ∀ f ∈ U, f / c ∈ E) : fieldOfRatios k U ≤ E :=
  fieldOfRatios_le fun f hf g hg ↦ div_div_div_cancel_right₀ hc f g ▸ div_mem (h f hf) (h g hg)

theorem fieldOfRatios_mono (h : U ⊆ V) : fieldOfRatios k U ≤ fieldOfRatios k V :=
  fieldOfRatios_le fun _ hf _ hg ↦ div_mem_fieldOfRatios (h hf) (h hg)

/-- If `V` contains a nonzero multiple of the system `U`, it has all the ratios of `U`. -/
theorem fieldOfRatios_le_of_mul_mem {c : K} (hc : c ≠ 0) (h : ∀ f ∈ U, f * c ∈ V) :
    fieldOfRatios k U ≤ fieldOfRatios k V :=
  fieldOfRatios_le fun f hf g hg ↦
    mul_div_mul_right f g hc ▸ div_mem_fieldOfRatios (h f hf) (h g hg)

/-- If `U` contains `g ≠ 0` and `g * a` for all `a ∈ V`, its field of ratios contains `k(V)`. -/
theorem adjoin_le_fieldOfRatios {g : K} (hg : g ≠ 0) (mem : ∀ a ∈ insert 1 V, g * a ∈ U) :
    adjoin k V ≤ fieldOfRatios k U := adjoin_le_iff.2 fun a ha ↦ by
  simpa [hg] using div_mem_fieldOfRatios (k := k) (mem a (.inr ha)) (mem 1 (.inl rfl))

/-- The quotients of the members of `U` by any `g ≠ 0` generate all ratios of `U`. -/
theorem fieldOfRatios_le_adjoin {g : K} (hg : g ≠ 0) :
    fieldOfRatios k U ≤ adjoin k {a | g * a ∈ U} :=
  fieldOfRatios_le_of_div_mem hg fun f hf ↦ subset_adjoin k _ (by simpa [mul_div_cancel₀, hg])

/-- If `K` is algebraic over the ratios of a set `U`, then the quotients of members of `U` by any
`g ≠ 0` include a transcendence basis. -/
theorem _root_.IsTranscendenceBasis.exists_forall_mul_mem {σ : Type*} {z : σ → K}
    (hz : IsTranscendenceBasis k z) {g : K} (ne : g ≠ 0)
    (algebraic : Algebra.IsAlgebraic (fieldOfRatios k U) K) :
    ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∀ i, g * y i ∈ U :=
  have : Algebra.IsAlgebraic (adjoin k {a | g * a ∈ U}) K :=
    isAlgebraic_of_le (fieldOfRatios_le_adjoin ne)
  hz.exists_forall_mem {a | g * a ∈ U}

/-- Let the ring `R` map into the field of ratios of `U`. Then a quotient of two `R`-linear
combinations of members of `U` lies in the field of ratios. -/
theorem div_mem_fieldOfRatios_of_mem_span {R : Type*} [CommRing R] [Algebra R K]
    (le : ∀ c, algebraMap R K c ∈ fieldOfRatios k U) {f g : K} (hf : f ∈ span R U)
    (hg : g ∈ span R U) : f / g ∈ fieldOfRatios k U := by
  -- A ratio is linear in its numerator; invert to treat the denominator in the same way.
  have linear {d g : K} (h : ∀ u ∈ U, u / d ∈ fieldOfRatios k U) (hg : g ∈ span R U) :
      g / d ∈ fieldOfRatios k U := by
    induction hg using span_induction <;>
      simp [add_div, Algebra.smul_def, mul_div_assoc, add_mem, mul_mem, *]
  refine linear (fun u hu ↦ ?_) hf
  simpa using inv_mem (linear (fun u' hu' ↦ div_mem_fieldOfRatios hu' hu) hg)

/-- The field of ratios depends only on the span of a system. -/
theorem fieldOfRatios_span : fieldOfRatios k (span k U : Set K) = fieldOfRatios k U :=
  (fieldOfRatios_mono subset_span).antisymm' <| fieldOfRatios_le fun _ hf _ ↦
    div_mem_fieldOfRatios_of_mem_span (fieldOfRatios k U).algebraMap_mem hf

/-- A system whose span contains a birational system is birational. -/
theorem IsBirationalSystem.of_subset_span (h : IsBirationalSystem k U) (subset : U ⊆ span k V) :
    IsBirationalSystem k V :=
  eq_top_mono ((fieldOfRatios_mono subset).trans fieldOfRatios_span.le) h

/-- A system that spans `K` over a subfield `E` of its field of ratios is birational. -/
theorem IsBirationalSystem.of_span_eq_top {E : IntermediateField k K} (le : E ≤ fieldOfRatios k U)
    (spans : span E U = ⊤) : IsBirationalSystem k U :=
  eq_top_iff.2 fun y _ ↦
    div_one y ▸ div_mem_fieldOfRatios_of_mem_span (le ·.2) (spans.ge trivial) (spans.ge trivial)

/-- The members of a birational system generate the field. -/
theorem IsBirationalSystem.adjoin_eq_top (h : IsBirationalSystem k U) : adjoin k U = ⊤ :=
  eq_top_mono (fieldOfRatios_le fun _ hf _ hg ↦
    div_mem (subset_adjoin k U hf) (subset_adjoin k U hg)) h

/-- A system that contains `1` and generates the field is birational. -/
theorem IsBirationalSystem.of_one_mem (one : 1 ∈ U) (top : adjoin k U = ⊤) :
    IsBirationalSystem k U :=
  eq_top_mono (adjoin_le_fieldOfRatios one_ne_zero (by simpa using one)) top

/-- If the ratios of the `ψ a` generate the field, so do the ratios with one fixed nonzero
denominator. -/
theorem IsBirationalSystem.adjoin_div_eq_top {ι : Type*} {ψ : ι → K} {b : ι}
    (h : IsBirationalSystem k (range ψ)) (hb : ψ b ≠ 0) : adjoin k (range (ψ · / ψ b)) = ⊤ :=
  eq_top_mono (fieldOfRatios_le_of_div_mem hb <|
    forall_mem_range.2 fun a ↦ subset_adjoin k _ ⟨a, rfl⟩) h

/-- The field of ratios commutes with an extension `F` of the constants: that of `j U` over `F` is
the compositum of `F` with that of `U`. -/
theorem fieldOfRatios_image [Algebra k L] [Algebra F L] [Algebra k F] [IsScalarTower k F L]
    (j : K →ₐ[k] L) : fieldOfRatios F (j '' U) = adjoin F (j '' fieldOfRatios k U) := by
  have ratios : j '' (U / U) = j '' U / j '' U := image_image2_distrib (map_div₀ j)
  rw [adjoin_image_adjoin, ratios]

end FunctionField
