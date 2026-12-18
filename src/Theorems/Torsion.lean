import Definitions.AbelianVariety.Basic
import Definitions.NumberField.CMNumbers
import New.Shimura.CMTorsion.Main

/-!
# The torsion conjecture

The number of rational torsion points of an abelian variety over a number field `K` is bounded in
terms of the dimension and the degree of `K` (`torsion_conjecture`). The bound is explicit and
polynomial in the degree (`torsion_conjecture_explicit`). It holds even for the torsion points over
the infinite extension `K ℚ^cm`, where `ℚ^cm` is the field of CM numbers
(`torsion_conjecture_cm`). The last two theorems check that `ℚ^cm` contains what it should. Here
`ack` is Ackermann's function. The proof is in `New.Shimura.CMTorsion.Main`.
-/

open CategoryTheory AlgebraicGeometry MonObj NumberField Module IntermediateField

namespace Theorems

/-- **The torsion conjecture for abelian varieties.** An abelian variety is a proper, geometrically
integral group scheme. Over a number field `K` the number of its rational torsion points is bounded
in terms of its dimension and the degree of `K`. Merel (1996) proved this for elliptic curves. -/
theorem torsion_conjecture (g d : ℕ) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
      ∀ (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom],
        topologicalKrullDim A.left ≤ g →
        {P : Over.mk (𝟙 (Spec (.of K))) ⟶ A | IsOfFinOrder P}.encard ≤ B := by
  refine ⟨(d + 1) ^ ack 6 (g + 9), fun K _ _ degree_le A _ _ _ dim_le ↦ ?_⟩
  -- Bundle the abelian variety, read its dimension as a natural number, and write its points
  -- additively.
  let A' : AbelianVariety K := ⟨A, ‹_›, ‹_›, ‹_›⟩
  have dim_le' : A'.dim ≤ g :=
    ENat.toNat_le_of_le_natCast ((WithBot.unbotD_le_iff fun _ ↦ zero_le).2 dim_le)
  refine le_trans ?_ (A'.encard_torsion_le_pow degree_le dim_le')
  rw [← Spec.map_id]
  have torsion ⦃P : Over.mk (Spec.map (𝟙 (.of K))) ⟶ A⦄ (hP : IsOfFinOrder P) :
      IsOfFinAddOrder (G := A'.points (.id K)) (.ofMul P) := isOfFinAddOrder_ofMul_iff.2 hP
  exact Set.encard_le_encard_of_injOn torsion Additive.ofMul.injective.injOn

/-- **The torsion conjecture with an explicit bound.** An abelian variety of dimension at most `g`
over a number field `K` of degree at most `d` has at most `(d + 1) ^ ack 6 (g + 9)` rational torsion
points. For fixed `g` the bound is polynomial in `d`; the exponent is not sharp. -/
theorem torsion_conjecture_explicit {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {g d : ℕ} (degree_le : finrank ℚ K ≤ d) (dim_le : A.dim ≤ g) :
    {P : A.points (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ ((d + 1) ^ ack 6 (g + 9) : ℕ) :=
  A.encard_torsion_le_pow degree_le dim_le

/-- **Uniform bound for the torsion over `K ℚ^cm`.** Let `K ⊆ ℂ` be a number field of degree at most
`d`, and `K ℚ^cm` the field generated over `K` by all CM numbers; it contains all roots of unity and
all totally real numbers. An abelian variety over `K` of dimension at most `g` has at most
`(d + 1) ^ ack 6 (g + 9)` torsion points over `K ℚ^cm`. Ribet (1981) proved that the torsion
over the field generated over `K` by the roots of unity is finite. -/
theorem torsion_conjecture_cm {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (A : AbelianVariety K) {g d : ℕ} (degree_le : finrank ℚ K ≤ d) (dim_le : A.dim ≤ g) :
    {P : A.points (algebraMap K (adjoin K (Complex.cmNumbers : Set ℂ))) |
      IsOfFinAddOrder P}.encard ≤ ((d + 1) ^ ack 6 (g + 9) : ℕ) :=
  A.encard_torsion_adjoin_cmNumbers_le_pow degree_le dim_le

/-- Roots of unity are CM numbers. -/
theorem mem_cmNumbers_of_isOfFinOrder {ζ : ℂ} (hζ : IsOfFinOrder ζ) : ζ ∈ Complex.cmNumbers := by
  -- A root of unity has absolute value one, so its conjugate is its inverse.
  intro σ
  have image : ‖σ ζ‖ = 1 := (σ.toMonoidHom.isOfFinOrder hζ).norm_eq_one
  rw [Complex.star_def, ← Complex.inv_eq_conj image, ← Complex.inv_eq_conj hζ.norm_eq_one, map_inv₀]

/-- Under every embedding in `ℂ`, the elements of totally real fields and of CM fields are CM
numbers. -/
theorem mem_cmNumbers_of_isTotallyReal_or_isCMField {F : Type*} [Field F] [NumberField F]
    (hF : IsTotallyReal F ∨ IsCMField F) (e : F →+* ℂ) (x : F) : e x ∈ Complex.cmNumbers := by
  -- Some `y` in `F` is the conjugate of `x` under every embedding.
  obtain ⟨y, conj⟩ : ∃ y, ∀ φ : F →+* ℂ, φ y = star (φ x) := by
    obtain real | cm := hF
    · exact ⟨x, fun φ ↦ (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal φ) x).symm⟩
    · exact ⟨IsCMField.complexConj F x, fun φ ↦ IsCMField.complexEmbedding_complexConj F φ x⟩
  intro σ
  rw [← conj e]
  exact conj (σ.toRingHom.comp e)

end Theorems
