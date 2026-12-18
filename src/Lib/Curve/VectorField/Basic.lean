import Lib.Curve.Divisor.LinearSystem
import Lib.Curve.Pointed.Punctured
import Lib.Valuation.AbsoluteValue.NormedAlgClosed

/-!
# Vector fields on curves of genus at most one

This file constructs a non-zero vector field without poles on a curve of genus zero or one.

Let `L / K` be a function field of one variable over an algebraically closed field. A vector field
is a `K`-derivation of `L`; it has no pole if it maps the valuation ring of each place into itself.
If the genus is at most one, there is a non-zero such derivation
(`exists_regular_derivation_of_genus_le_one`): by the Riemann–Roch theorem some function `f ≠ 0`
vanishes at least as much as `dt`, and `f d/dt` will do. In characteristic zero and any genus, a
non-zero vector field kills only the constant functions (`mem_range_of_derivation_eq_zero`).

Both facts are used for the independence of high powers in `Lib.Curve.LowGenus.BrownawellMasser`,
and in `New.Corollaries.FourTerm.FermatSeptic.Derivatives`.
-/

open IntermediateField WithZero

namespace Curve

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsFunctionField K L]

/-- Let `K` have characteristic zero and be algebraically closed in `L`. If `D g = 0` for a non-zero
`K`-derivation `D` of `L`, then the function `g` is constant. -/
theorem mem_range_of_derivation_eq_zero [CharZero K] [IsIntegrallyClosedIn K L]
    {D : Derivation K L L} (hD : D ≠ 0) {g : L} (zero : D g = 0) :
    g ∈ Set.range (algebraMap K L) := by
  refine IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (IsAlgebraic.isIntegral (by_contra fun hg ↦ hD ?_))
  ext f
  simp [apply_eq_derivation_mul_apply (Transcendental.diff_ne_zero hg) D f, zero]

variable [IsAlgClosed K] (genus_le : genus K L ≤ 1)
include genus_le

/-- In genus at most one, the Riemann–Roch space of the anticanonical divisor `-div ω` is not
zero. -/
theorem sections_neg_divForm_ne_bot {ω : Ω[L⁄K]} (hω : ω ≠ 0) : (-divForm ω).sections ≠ ⊥ := by
  -- By Riemann–Roch `ℓ(-ω) = ℓ(2ω) + 3 - 3g`, and `2ω` has a section if `ω` has one.
  have riemann := riemann_roch hω (-divForm ω)
  have double (zero : (divForm ω + divForm ω).ell = 0) : genus K L = 0 := by
    simp only [← ell_divForm_eq_genus hω, Divisor.ell_eq_zero_iff, Submodule.eq_bot_iff] at zero ⊢
    exact fun f hf ↦ mul_self_eq_zero.1 (zero _ (Divisor.mul_mem_sections hf hf))
  rw [sub_neg_eq_add, map_neg, deg_divForm hω] at riemann
  exact Divisor.ell_eq_zero_iff.not.1 (by omega)

/-- A curve of genus at most one has a non-zero vector field without poles: a `K`-derivation of the
function field that maps the valuation ring of each place into itself. -/
theorem exists_regular_derivation_of_genus_le_one : ∃ D : Derivation K L L,
    D ≠ 0 ∧ ∀ P : Place K L, Set.MapsTo D P.ring P.ring := by
  -- Take `f d/dt`, where `f ≠ 0` vanishes at least as much as `dt`.
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := K) (K := L)
  have dt := ht.diff_ne_zero
  obtain ⟨f, hf, f_ne⟩ := (Submodule.ne_bot_iff _).1 (sections_neg_divForm_ne_bot genus_le dt)
  refine ⟨f • derivation K t, fun zero ↦ f_ne ?_, fun P ↦ (P.mapsTo_ring_iff dt _).2 ?_⟩
  · simpa [derivation_self dt] using congr($zero t)
  · simpa [derivation_self dt] using hf P

end Curve
