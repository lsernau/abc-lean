import Lib.Hermitian.Automorphism.CocharacterConjugacy
import Lib.Hermitian.Slice.Irreducible
import Lib.Hermitian.Slice.Direction

/-!
# Hermitian data without compact rational factors

This file shows that the domain of a datum without compact rational factors spans the Lie algebra
over `ℚ`. A datum `D` is a Lie algebra `𝔤` over `ℤ` of rank `n` with a hermitian symmetric domain in
`𝔤_ℝ`. It is faithful if no nonzero element of `𝔤_ℚ` commutes with all points of the domain.

The direction of the domain, `domainDirection`, is the least rational subspace whose real span
contains all differences of points of the domain. It is an ideal, its real span contains the domain,
and its centraliser consists of the elements that commute with the domain. As `𝔤_ℚ` is semisimple,
the direction of a faithful datum is all of `𝔤_ℚ` (`IsFaithful.domainDirection_eq_top`), so the
domain lies in no proper rational subspace. The removal of compact factors rests on this.

Reference: Milne, Introduction to Shimura varieties, 2017, axiom SV3 (Def. 4.22), Lemma 4.7.
-/

open Matrix Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ}

variable (D) in
/-- The direction of the domain: the least rational subspace whose real span contains all
differences of points of the domain. It is the sum of the `ℚ`-simple factors that are not
compact. -/
noncomputable abbrev domainDirection : Submodule ℚ (Fin n → ℚ) := rationalDirection D.domain

/-- The domain is the slice of `𝔤`, so its direction is a slice direction. -/
theorem isSliceDirection_domainDirection : D.IsSliceDirection D.domainDirection D.base := by
  simpa only [slice_top] using (isNormalisedSubalgebra_top base_mem_domain).isSliceDirection

/-- The tangent vectors `[b, y]` at a point `y` of the domain lie in the real span of the
direction. -/
theorem lie_mem_domainDirection (b) (hy : y ∈ D.domain) :
    ⁅b, y⁆ ∈ D.domainDirection.realSpan := by
  simpa [slice_top,
    hy] using (isNormalisedSubalgebra_top hy).lie_mem_rationalDirection (b := b) (x := y)

/-- The direction of the domain is an ideal of `𝔤_ℚ`. -/
theorem isIdeal_domainDirection : D.domainDirection.IsIdeal :=
  ⟨le_top, fun _ _ ↦ mem_normalizer_rationalDirection fun _ ↦ lie_mem_domainDirection _⟩

/-- The domain lies in the real span of its direction. Indeed this span is an ideal that contains
all `[b, y]`, and the Casimir operator is the identity. -/
theorem mem_realSpan_domainDirection (hy : y ∈ D.domain) : y ∈ D.domainDirection.realSpan := by
  rw [← D.sum_lie_lie_killing_inv_eq_self (D.isKilling.isUnit_killing ℝ) y]
  exact sum_mem fun a _ => lie_mem_comm.1 <|
    isIdeal_domainDirection.piBaseChange.mem_normalizer _ _ <|
      lie_mem_comm.1 (lie_mem_domainDirection _ hy)

/-- The direction of the domain is the least rational subspace whose real span contains the
domain. -/
theorem domainDirection_le_iff {U : Submodule ℚ (Fin n → ℚ)} :
    D.domainDirection ≤ U ↔ ∀ y ∈ D.domain, y ∈ U.realSpan :=
  ⟨fun le _ hy => piBaseChange_mono le (mem_realSpan_domainDirection hy),
    fun mem => rationalDirection_le (y := 0) (by simpa)⟩

/-- A rational element centralises the direction of the domain if and only if it commutes with every
point of the domain, that is, acts trivially on the domain. -/
theorem mem_centralizer_domainDirection_iff {a : Fin n → ℚ} :
    a ∈ D.domainDirection.centralizer ↔ ∀ y ∈ D.domain, ⁅y, (↑) ∘ a⁆ = 0 := by
  -- Both sides say that the real span of the centraliser of `a` contains the domain.
  simp only [mem_centralizer_iff_le_centralizer_span, domainDirection_le_iff,
    LieLattice.mem_realSpan_centralizer_span_singleton_iff]

/-- The direction of the domain of a faithful datum is the whole Lie algebra. -/
theorem IsFaithful.domainDirection_eq_top (faithful : D.IsFaithful) : D.domainDirection = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun a => ?_
  obtain ⟨v, hv, central⟩ :=
    isSliceDirection_domainDirection.isSemisimpleSubalgebra.exists_sub_mem_centralizer
      (isIdeal_domainDirection.mem_normalizer a)
  rwa [sub_eq_zero.1 (faithful _ (mem_centralizer_domainDirection_iff.1 central))]

/-- For a faithful datum the whole Lie algebra is a slice direction at each point. -/
theorem IsFaithful.isSliceDirection_top (faithful : D.IsFaithful) (hy : y ∈ D.domain) :
    D.IsSliceDirection ⊤ y :=
  ⟨isNormalisedSubalgebra_top hy, by rw [slice_top, ← faithful.domainDirection_eq_top]⟩

/-- A rational linear map that vanishes on the domain of a faithful datum is zero. -/
theorem IsFaithful.eq_zero_of_forall_mem_domain_mulVec_eq_zero (faithful : D.IsFaithful) {ι : Type}
    {β : Matrix ι (Fin n) ℚ} (zero : ∀ y ∈ D.domain, β.map (↑) *ᵥ y = 0) : β = 0 := by
  have le : ⊤ ≤ β.mulVecLin.ker :=
    faithful.domainDirection_eq_top.ge.trans <| domainDirection_le_iff.2 fun y hy =>
      (piBaseChange_ker ℝ β).ge (zero y hy)
  exact ext_iff_mulVec.2 fun a => by simpa using le trivial

end HermitianDatum
