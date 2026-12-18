import Lib.Hermitian.BoundedDomain.Translate
import Lib.Hermitian.Slice.Subalgebra

/-!
# The compact real form at a point

This file applies Weyl's unitary trick to the Lie algebra of a hermitian symmetric domain. Let `𝔤`
be a Lie algebra over `ℤ` with the Killing form `B`. Let `y ∈ 𝔤_ℝ` be a *period point*: `ad y` is
diagonalisable with eigenvalues among `0, ±i`, and `θ = 1 + 2 (ad y)²` is a Cartan involution, with
the eigenspaces `𝔨_y` for `1` and `𝔭_y` for `-1`. Then `σ a = θ ā` is the conjugation of `𝔤_ℂ` over
the compact real form `𝔨_y ⊕ i 𝔭_y` (`compactConj`), and `-B(σ x, z)` is a positive definite
hermitian form. Each subspace has a complement (in the proof, the orthogonal one) that is stable
under `ad a` whenever the subspace is stable under `ad (σ a)` (`exists_isCompl`). So the elements of
the compact form are semisimple.

Let `y` lie in the domain, and let `U` be a rational Lie subalgebra whose real span is stable under
`ad y`. Then `U_ℂ` is stable
under `σ`, so it acts completely reducibly on `𝔤_ℂ` (`IsNormalisedSubalgebra.exists_isCompl`). The
main result says that the centraliser in `𝔤_ℂ` of each ideal of `U_ℂ` is spanned by semisimple
elements (`centralizer_le_of_isSemisimple`): it is stable under `σ`, hence spanned by elements of
the compact form. It is used in `New.Period.Denominator.SmallEnvelope.Expansion`, and
`Lib.Hermitian.SpecialPoint.Basic` imports this file.
-/

open Matrix Complex Submodule
open scoped ComplexOrder

noncomputable section

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {y : Fin n → ℝ} {a : Fin n → ℂ}

variable (L y) in
/-- The conjugate-linear map `a ↦ θ ā` of `𝔤_ℂ`, where `θ` is the Cartan involution at `y`. For a
period point it is the conjugation over the compact real form. -/
def compactConj : (Fin n → ℂ) →ₗ⋆[ℂ] (Fin n → ℂ) :=
  ((L.cartanInvolution y).map ofReal).mulVecLin ∘ₛₗ (starLinearEquiv ℂ).toLinearMap

local notation "σ" => compactConj L y

/-- The hermitian form `-B(σ x, z)` is the Hodge form at `y`, extended to `𝔤_ℂ`. -/
theorem killing_compactConj (x z : Fin n → ℂ) :
    σ x ⬝ᵥ L.killing ℂ *ᵥ z = -(star x ⬝ᵥ (L.hodgeForm y).map ofReal *ᵥ z) := by
  rw [killing_comm, ((L.isSymm_hodgeForm y).map _).dotProduct_mulVec_comm]
  simp [compactConj, map_ofReal_hodgeForm, neg_mulVec]

variable (hy : y ∈ L.periodPoints)
include hy

theorem compactConj_lie (a b : Fin n → ℂ) : σ ⁅a, b⁆ = ⁅σ a, σ b⁆ :=
  (congrArg _ (L.comp_lie a b (starRingEnd ℂ))).trans
    (((isAutomorphism_cartanInvolution hy.1).isHom.map ofRealHom).mulVec_lie ..)

theorem compactConj_compactConj (a : Fin n → ℂ) : σ (σ a) = a := by
  let θ := (L.cartanInvolution y).map ofRealHom
  have real : star (σ a) = θ *ᵥ a := funext (by simp [θ, compactConj, mulVec, dotProduct])
  calc θ *ᵥ star (σ a) = (θ * θ) *ᵥ a := by rw [real, mulVec_mulVec]
    _ = a := by simp [θ, ← Matrix.map_mul, cartanInvolution_mul_self hy]

/-- If `B(σ x, x) = 0` then `x = 0`, as the Hodge form at a period point is positive definite. -/
theorem eq_zero_of_killing_compactConj {x} (zero : σ x ⬝ᵥ L.killing ℂ *ᵥ x = 0) : x = 0 := by
  rw [killing_compactConj, neg_eq_zero] at zero
  exact by_contra fun ne ↦ (hy.2.map_ofReal.dotProduct_mulVec_pos ne).ne' zero

/-- **The unitary trick.** Let `σ` be the conjugation of the complex Lie algebra `𝔤_ℂ` over the
compact real form at `y`. Each subspace `S` has a complement `S'` such that, for all `a` at once, if
`ad (σ a)` keeps `S` then `ad a` keeps `S'`. -/
theorem exists_isCompl (S : Submodule ℂ (Fin n → ℂ)) :
    ∃ S', IsCompl S S' ∧ ∀ a, σ a ∈ S.normalizer → a ∈ S'.normalizer := by
  -- Take the orthogonal complement for the Hodge form, which is the inner product `-B(σ x, z)`.
  let := toNormedAddCommGroup _ hy.2.map_ofReal
  let := toInnerProductSpace _ hy.2.map_ofReal.posSemidef
  have inner_eq (x z : Fin n → ℂ) : inner ℂ x z = -(σ x ⬝ᵥ L.killing ℂ *ᵥ z) := by
    rw [killing_compactConj, neg_neg, dotProduct_comm]
    rfl
  have adjoint (a x z : Fin n → ℂ) : inner ℂ x ⁅a, z⁆ = -inner ℂ ⁅σ a, x⁆ z := by
    simp [inner_eq, compactConj_lie hy, compactConj_compactConj hy, lie_dotProduct_killing]
  have isCompl : IsCompl S Sᗮ :=
    (isCompl_iff_disjoint _ _ S.finrank_add_finrank_orthogonal.ge).2 S.orthogonal_disjoint
  exact ⟨Sᗮ, isCompl, fun a keeps z perp x hx ↦ by rw [adjoint, perp _ (keeps x hx), neg_zero]⟩

/-- If `a` lies in the compact real form at a period point, that is, `σ a = a`, then `ad a` is a
semisimple endomorphism of `𝔤_ℂ`. -/
theorem isSemisimple_ad_of_compactConj_eq (fixed : σ a = a) :
    Module.End.IsSemisimple (L.ad ℂ a).mulVecLin := Module.End.isSemisimple_iff.2 fun S stable ↦
  have ⟨S', isCompl, keeps⟩ := exists_isCompl hy S
  ⟨S', keeps a (by rwa [fixed]), isCompl⟩

end LieLattice

namespace HermitianDatum.IsNormalisedSubalgebra

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {U : Submodule ℚ (Fin n → ℚ)}
  {N S : Submodule ℂ (Fin n → ℂ)} (hU : D.IsNormalisedSubalgebra U y)
include hU

/-- Let the real span of the rational subalgebra `U` be stable under `ad y`. Then its complex span
`U_ℂ` is stable under the conjugation over the compact real form at `y`. -/
theorem compactConj_mem {a} (ha : a ∈ U.complexSpan) : D.compactConj y a ∈ U.complexSpan :=
  -- Both complex conjugation and the Cartan involution keep `U_ℂ`.
  map_ofReal_mulVec_mem_piBaseChange hU.cartanInvolution_mulVec_mem
    (ringEquiv_comp_mem_complexSpan ha conjAe.toRingEquiv)

/-- **Complete reducibility.** Let the real span of the rational subalgebra `U` be stable under
`ad y` for a point `y` of the domain. A subspace of `𝔤_ℂ` that is stable under `U_ℂ` has a
complement stable under `U_ℂ`. -/
theorem exists_isCompl (stable : U.complexSpan ≤ S.normalizer) :
    ∃ S', IsCompl S S' ∧ U.complexSpan ≤ S'.normalizer :=
  have ⟨S', isCompl, keeps⟩ := D.exists_isCompl (mem_periodPoints hU.mem) S
  ⟨S', isCompl, fun a ha ↦ keeps a (stable (hU.compactConj_mem ha))⟩

/-- Let the real span of the rational subalgebra `U` be stable under `ad y`, and let `S` be an ideal
of its complex span `U_ℂ`. Then the centraliser of `S` in `𝔤_ℂ` is stable under the conjugation over
the compact real form at `y`. -/
theorem compactConj_mem_centralizer (ideal : S.IsIdeal U.complexSpan) {z}
    (hz : z ∈ S.centralizer) : D.compactConj y z ∈ S.centralizer := by
  -- For `b ∈ S` the conjugate `[σ b, z]` of `[b, σ z]` commutes with `b`, so the two are
  -- orthogonal.
  have hy := mem_periodPoints hU.mem
  refine mem_centralizer_iff.2 fun b hb ↦ D.eq_zero_of_killing_compactConj hy ?_
  have central : ⁅D.compactConj y b, z⁆ ∈ S.centralizer :=
    lie_mem_centralizer (ideal.normalizes (hU.compactConj_mem (ideal.le hb))) hz
  rw [D.compactConj_lie hy, D.compactConj_compactConj hy, ← D.killing_assoc,
    mem_centralizer_iff'.1 central b hb, zero_dotProduct]

/-- **The centraliser of an ideal is spanned by semisimple elements.** Let the real span of the
rational subalgebra `U` be stable under `ad y` for a point `y` of the domain, and let `S` be an
ideal of its complex span `U_ℂ`. A subspace `N` of `𝔤_ℂ` that contains each `z` in the centraliser
of `S` with `ad z` semisimple contains the whole centraliser. -/
theorem centralizer_le_of_isSemisimple (ideal : S.IsIdeal U.complexSpan)
    (mem : ∀ z ∈ S.centralizer, Module.End.IsSemisimple (D.ad ℂ z).mulVecLin → z ∈ N) :
    S.centralizer ≤ N := fun z hz ↦ by
  -- The elements `p z = z + σ z` lie in the compact form, and `2 z = p z - i p (i z)`.
  have hy := mem_periodPoints hU.mem
  have compact {z} (hz : z ∈ S.centralizer) : z + D.compactConj y z ∈ N :=
    mem _ (add_mem hz (hU.compactConj_mem_centralizer ideal hz)) <|
      D.isSemisimple_ad_of_compactConj_eq hy (by simp [D.compactConj_compactConj hy, add_comm])
  simpa [smul_smul, ← two_smul ℂ z, smul_mem_iff] using
    sub_mem (compact hz) (smul_mem _ I (compact (smul_mem _ I hz)))

end HermitianDatum.IsNormalisedSubalgebra
