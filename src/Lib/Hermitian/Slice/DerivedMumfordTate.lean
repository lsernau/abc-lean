import Lib.Hermitian.SpecialPoint.Cocharacter
import Lib.LinearAlgebra.BaseChange.ComplexDescent
import Lib.Hermitian.Datum.Subdatum
import Lib.Lie.Subalgebra.Reductive
import Lib.Lie.Padic.NearIdentity
import Lib.LinearAlgebra.Spectrum.Integer
import Lib.Hermitian.Siegel.Datum

/-!
# The derived Mumford–Tate algebra

This file relates the Mumford–Tate algebra of a point to its commutator algebra. Let `y ∈ 𝔤_ℝ` be a
point of the domain of the datum `D`. Its Mumford–Tate algebra `mt` is the least rational subalgebra
whose real span contains `y`. The Killing form is nondegenerate on it, so it is reductive: it lies
in the sum of `[mt, mt]` and its centraliser (`mumfordTateAlgebra_le_sup`), and `[mt, mt]` is
semisimple (`isSemisimpleSubalgebra_derivedMumfordTateAlgebra`). These facts are used for the
Galois images and the denominators in `New.Period`.

Reference: Milne, Shimura varieties and moduli, 2011, §6 (Cor. 6.4) and Prop. 8.1.
-/

open Matrix Submodule

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The *derived Mumford–Tate algebra* of `y`: the commutator algebra `[mt, mt]` of its Mumford–Tate
algebra `mt`. -/
abbrev derivedMumfordTateAlgebra (y : Fin n → ℝ) : Submodule ℚ (Fin n → ℚ) :=
  ⁅D.mumfordTateAlgebra y, D.mumfordTateAlgebra y⁆

variable {D} in
/-- Every conjugate of the Hodge cocharacter `-i y` under an automorphism of `ℂ` lies in the
complexified Mumford–Tate algebra of `y`. -/
theorem comp_hodgeCocharacter_mem_mumfordTateAlgebra {y : Fin n → ℝ} (φ : ℂ ≃+* ℂ) :
    φ ∘ hodgeCocharacter y ∈ (D.mumfordTateAlgebra y).complexSpan :=
  Submodule.ringEquiv_comp_mem_complexSpan
    (hodgeCocharacter_mem_complexSpan_iff.2 mem_realSpan_mumfordTateAlgebra) φ

variable {D} {x y : Fin n → ℝ} {V : Submodule ℂ (Fin n → ℂ)}

/-- The conjugates of the Hodge cocharacter generate the complexified Mumford–Tate algebra: it lies
in every complex subalgebra `V` that contains them. -/
theorem complexSpan_mumfordTateAlgebra_le (hV : V.IsSubalgebra)
    (mem : ∀ φ : ℂ ≃+* ℂ, φ ∘ hodgeCocharacter y ∈ V) :
    (D.mumfordTateAlgebra y).complexSpan ≤ V := by
  -- The vectors whose conjugates all lie in `V` form a subalgebra `Z` that is stable under `Aut ℂ`.
  let Z := ⨅ φ : ℂ ≃+* ℂ, V.comap (φ.toRingHom.compLeftₛₗ _)
  have mem_Z {z} : z ∈ Z ↔ ∀ φ : ℂ ≃+* ℂ, φ ∘ z ∈ V := mem_iInf _
  have hZ : Z.IsSubalgebra := isSubalgebra_sInf <| Set.forall_mem_range.2 fun φ a ha ↦
    comap_transporter_le (D.comp_lie · · φ.toRingHom) (hV.le_normalizer ha)
  -- So it is the span of a rational subalgebra `W`, whose real span contains `y`.
  obtain ⟨W, eq⟩ := exists_complexSpan_eq (V := Z) fun ψ _ hz ↦
    mem_Z.2 fun φ ↦ mem_Z.1 hz (ψ.trans φ)
  rw [← eq, isSubalgebra_complexSpan_iff] at hZ
  have y_mem : y ∈ W.realSpan := hodgeCocharacter_mem_complexSpan_iff.1 (eq.ge (mem_Z.2 mem))
  calc (D.mumfordTateAlgebra y).complexSpan ≤ W.complexSpan :=
        piBaseChange_mono (mumfordTateAlgebra_le hZ y_mem)
    _ ≤ V := fun _ hz ↦ mem_Z.1 (eq.le hz) (.refl ℂ)

/-! ### The derived algebra -/

/-- The derived Mumford–Tate algebra lies in the Mumford–Tate algebra. -/
theorem derivedMumfordTateAlgebra_le : D.derivedMumfordTateAlgebra y ≤ D.mumfordTateAlgebra y :=
  lie_le_iff.2 isSubalgebra_mumfordTateAlgebra

/-- The Mumford–Tate algebra of a point of the domain lies in the sum of its derived algebra and its
centraliser. -/
theorem mumfordTateAlgebra_le_sup (hy : y ∈ D.domain) :
    D.mumfordTateAlgebra y ≤ D.derivedMumfordTateAlgebra y ⊔ (D.mumfordTateAlgebra y).centralizer :=
  (LieLattice.reductive_of_nondegenerateOn isSubalgebra_mumfordTateAlgebra
    (isNormalisedSubalgebra_mumfordTateAlgebra hy).nondegenerateOn_killing).2

/-- The normaliser of the Mumford–Tate algebra of a point of the domain is the sum of the derived
algebra and the stabiliser. -/
theorem normalizer_mumfordTateAlgebra (hy : y ∈ D.domain) :
    (D.mumfordTateAlgebra y).normalizer = D.derivedMumfordTateAlgebra y ⊔ D.stabilizer y := by
  rw [(isNormalisedSubalgebra_mumfordTateAlgebra hy).normalizer_eq_sup_centralizer]
  exact (sup_le (mumfordTateAlgebra_le_sup hy) le_sup_right).antisymm
    (sup_le_sup_right derivedMumfordTateAlgebra_le _)

/-- The derived Mumford–Tate algebra of a point of the domain is semisimple: it is spanned by its
brackets, and the Killing form of `𝔤` is nondegenerate on it. -/
theorem isSemisimpleSubalgebra_derivedMumfordTateAlgebra (hy : y ∈ D.domain) :
    D.IsSemisimpleSubalgebra (D.derivedMumfordTateAlgebra y) :=
  (isNormalisedSubalgebra_mumfordTateAlgebra hy).isSemisimpleSubalgebra_bracket

/-- The derived Mumford–Tate algebra of a point `y` of the domain is normalised by `y`. -/
theorem isNormalisedSubalgebra_derivedMumfordTateAlgebra (hy : y ∈ D.domain) :
    D.IsNormalisedSubalgebra (D.derivedMumfordTateAlgebra y) y :=
  (isNormalisedSubalgebra_mumfordTateAlgebra hy).bracket

/-! ### The decomposition over `ℂ` -/

/-- The complexified derived algebra `[mt, mt]_ℂ` of a point of the domain is semisimple. -/
theorem isSemisimpleSubalgebra_complexSpan_derivedMumfordTateAlgebra (hy : y ∈ D.domain) :
    D.IsSemisimpleSubalgebra (D.derivedMumfordTateAlgebra y).complexSpan :=
  (isSemisimpleSubalgebra_derivedMumfordTateAlgebra hy).piBaseChange

/-- A conjugate of the Hodge cocharacter `-i y` differs from its orthogonal projection to the
complexified derived Mumford–Tate algebra by an element that centralises this algebra. -/
theorem sub_proj_mem_centralizer (hy : y ∈ D.domain) (φ : ℂ ≃+* ℂ) : φ ∘ hodgeCocharacter y -
    D.proj (D.derivedMumfordTateAlgebra y).complexSpan *ᵥ φ ∘ hodgeCocharacter y ∈
      (D.derivedMumfordTateAlgebra y).complexSpan.centralizer :=
  (isSemisimpleSubalgebra_complexSpan_derivedMumfordTateAlgebra hy).sub_proj_mem_centralizer <|
    (isNormalisedSubalgebra_derivedMumfordTateAlgebra hy).mumfordTateAlgebra_normalizes_complexSpan
      (comp_hodgeCocharacter_mem_mumfordTateAlgebra φ)

end HermitianDatum
