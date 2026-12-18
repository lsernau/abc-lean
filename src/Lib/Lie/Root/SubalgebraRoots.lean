import Lib.Chevalley.RootSystem.Subalgebra
import Lib.Lie.Norm.Basic
import Lib.Lie.Subalgebra.Generated

/-!
# Root systems of subalgebras

This file reads two properties of a split semisimple subalgebra `𝔥` of a Lie algebra `𝔤 = Kⁿ` on its
roots. Here `𝔤` has integer structure constants `L`, `K` has characteristic zero, and the *frame*
`F` is a Chevalley basis of `𝔥`; it fixes a Cartan subalgebra and simple roots. A coweight that
generates `𝔥` as an ideal is not zero on any component of the root system
(`Frame.compactPart_eq_bot`). A grading of `𝔤` that normalises `𝔥` has conjugates that act on `𝔥` as
the coweights of one orbit of the Weyl group (`Frame.exists_weylOrbit_conjugates`). The first is
used in `Lib.Hermitian.SymmetricSpace.HodgeFrame` and
`New.Period.GaloisImage.ShortGrading.CartanCentralizer`, the second in
`New.Period.Denominator.Envelope.OrbitNearParabolic`.

Reference: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972.
-/

open Matrix Submodule

/-- If the ideal `P` of `U` that `a` generates is semisimple, then `a` generates `P` as an ideal of
`P`. -/
theorem LieLattice.IsSemisimpleSubalgebra.adLieSpan_self {n : ℕ} {L : LieLattice n} {K : Type}
    [Field K] {U : Submodule K (Fin n → K)} {a}
    (hP : L.IsSemisimpleSubalgebra (U.adLieSpan (K ∙ a))) :
    (U.adLieSpan (K ∙ a)).adLieSpan (K ∙ a) = U.adLieSpan (K ∙ a) := by
  -- The ideals of `P` are ideals of `U`.
  have ideal := hP.ad_mem.isIdeal_adLieSpan mem_adLieSpan
  refine ideal.le.antisymm (adLieSpan_le isSubalgebra_adLieSpan ?_ le_adLieSpan)
  exact le_normalizer_adLieSpan.trans (hP.normalizer_le_of_isIdeal ideal)

namespace LieLattice.Frame

variable {n m : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
  {𝔥 V : Submodule K (Fin n → K)} (F : L.Frame K 𝔥 m) {ν : Fin F.H.rank → ℤ}

/-- If the coweight `ν` generates `𝔥` as an ideal, then its compact part, the sum of the simple
factors on which `ν` vanishes, is zero. -/
theorem compactPart_eq_bot (generates : 𝔥.adLieSpan (K ∙ F.coweight ν) = 𝔥) :
    F.H.compactPart K ν = ⊥ := by
  -- In the basis `F` the coweight `ν` generates the whole algebra.
  let H := F.H
  have generates : adLieSpan ⊤ (K ∙ H.coweight K ν) = ⊤ := by
    apply map_injective_of_injective (f := F.φ.mulVecLin) F.injective
    rwa [F.isHom.map_adLieSpan, map_span, Set.image_singleton, mulVecLin_apply,
      Submodule.map_top, F.range_eq]
  -- The compact part is an ideal of degree zero. So it commutes with `ν` and with the ideal that
  -- `ν` generates.
  have commutes : H.coweight K ν ∈ (H.compactPart K ν).centralizer := fun _ hx ↦
    H.coweight_lie_eq_zero_iff.2 (H.compactPart_le_weightSpace_degree_zero hx)
  have central : H.compactPart K ν ≤ (adLieSpan ⊤ (K ∙ H.coweight K ν)).centralizer :=
    le_centralizer_adLieSpan (H.isIdeal_compactPart ν).normalizes commutes
  exact eq_bot_iff.2 fun x hx ↦ H.isKilling.eq_zero_of_forall_lie_eq_zero fun z ↦
    central hx z (generates.ge trivial)

/-- **The conjugates of a grading act as a whole Weyl orbit of coweights.** Let `μ` normalise `𝔥`,
and let `ad μ` be diagonalisable with integer eigenvalues. There is a coweight `ν` such that, for
each `w` in the Weyl group, some conjugate `g μ` acts on `𝔥` as `w ν`. Here `g` is a product of
exponentials of nilpotent elements of `𝔥`. So `μ` can be moved into any chosen Weyl chamber. -/
theorem exists_weylOrbit_conjugates {μ S} (graded : L.IsGradingElement μ S)
    (normal : μ ∈ 𝔥.normalizer) : ∃ ν, ∀ w : F.H.weylGroup, ∃ g ∈ L.elementaryGroup 𝔥,
      g.1 *ᵥ μ - F.coweight (w ν) ∈ 𝔥.centralizer := by
  -- The grading acts on `𝔥` as a coweight `ν` of a conjugate frame `g F`.
  obtain ⟨s, mem, acts⟩ := F.isSemisimpleSubalgebra.exists_sub_mem_centralizer normal
  obtain ⟨g, hg, ν, rfl⟩ := F.exists_eq_conj_coweight mem graded acts
  -- Each `w` lifts to an elementary automorphism `k`. Conjugate by `k g⁻¹`.
  refine ⟨ν, fun w ↦ ?_⟩
  obtain ⟨k, hk, lifts⟩ := F.exists_mem_elementaryGroup w
  have mem : k * g⁻¹ ∈ L.elementaryGroup 𝔥 := mul_mem hk (inv_mem hg)
  have eq : (k * g⁻¹).1 *ᵥ (F.conj hg).coweight ν = F.coweight (w ν) := by
    simp [← lifts, coweight_apply, Matrix.mul_assoc]
  exact ⟨_, mem, eq ▸ mulVec_sub_mem_centralizer mem acts⟩

end LieLattice.Frame
