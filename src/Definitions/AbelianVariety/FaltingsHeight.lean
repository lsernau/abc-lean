import Definitions.AbelianVariety.Basic
import Definitions.Variety.DisjointCompositum
import Definitions.Variety.GeneralType

/-!
# The Faltings height of an abelian variety

Let `A` be an abelian variety of dimension `g` over a number field `K`, and `ω ≠ 0` an invariant
`g`-form. The `c ∈ K` for which `c ω` has no pole on the Néron model form a fractional ideal `I`.
The Faltings height is the Arakelov degree of the module `I ω` with its `L²` norms, divided by
`[K : ℚ]`. The definition below does not rest on the existence of Néron models: poles are tested at
all valuation rings of the function field that are essentially smooth over `𝓞 K`. On a Néron
model this gives the same ideal (`Theorems.faltingsHeightOver_eq_of_isNeron`). The stable height
is the infimum of the heights over finite extensions of `K`.

The norm is `‖ω‖² = 2⁻ᵍ ∫ |ω ∧ ω̄|`, as in Faltings' paper of 1983. Other normalisations change the
height by a constant multiple of `g`. For elliptic curves in Weierstrass form there is the explicit
`WeierstrassCurve.faltingsHeight`; no theorem here compares the two.
-/

open CategoryTheory AlgebraicGeometry NumberField Module
open scoped nonZeroDivisors

noncomputable section

variable {g : ℕ}

/-! ### Forms of top degree -/

/-- A nonzero rational form `a dx₁ ∧ ⋯ ∧ dx_g` of top degree on a function field `K` over `L`,
together with an affine model of `K` on which `a` and the `xⱼ` are regular. The model serves to
integrate the form. -/
structure TopFormModel (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  /-- The coordinate ring of the affine model. -/
  ring : Subalgebra L K
  /-- The ring is finitely generated over `L`. -/
  ring_fg : ring.FG
  /-- Its field of fractions is `K`. -/
  isFractionRing : IsFractionRing ring K
  /-- The functions `x₁, …, x_g`. -/
  coord : Fin g → ring
  /-- They are a transcendence basis of `K` over `L`. -/
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  /-- The coefficient `a`. -/
  coeff : ring
  /-- The coefficient is not zero; in characteristic zero, neither is the form. -/
  coeff_ne_zero : coeff ≠ 0

namespace TopFormModel

variable {L K : Type} [Field L] [Field K] [Algebra L K] (m : TopFormModel L K g)

/-- The squared `L²` norm `2⁻ᵍ ∫ |ω ∧ ω̄|` of `ω = a dx₁ ∧ ⋯ ∧ dx_g` over the complex points of the
model along `s : L → ℂ`: the integral over `z ∈ ℂᵍ`, for Lebesgue measure, of the sum of `|a|²` over
the points with `x = z`. It may be infinite. -/
def archSqNorm (s : L →+* ℂ) : ENNReal :=
  ∫⁻ z : Fin g → ℂ,
    ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
    (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

/-- The form has positive, finite `L²` norm at every complex embedding. On a smooth proper variety
over a number field this says that it has no pole; on an abelian variety, that it is invariant.
The condition is empty if `L` has no complex embedding. -/
def Regular : Prop := ∀ s : L →+* ℂ, 0 < m.archSqNorm s ∧ m.archSqNorm s < ⊤

/-- The form `a dx₁ ∧ ⋯ ∧ dx_g` as a Kähler differential form on an extension `K'` of `K`, relative
to a field of constants `L'`, meant to be an extension of `L`. -/
def formIn (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] : ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) •
    FunctionField.topWedge L' fun j ↦ algebraMap K K' (m.coord j : K)

/-- The Arakelov degree of the module `I ω`, divided by the degree of the field, for a regular form
`ω` over a number field `L` and a nonzero fractional ideal `I` of an extension `L'`:
`-log N(I) / [L' : ℚ] - ∑ log ‖ω‖_s / [L : ℚ]`, with the sum over the complex embeddings of `L`.
Each of them extends to `L'` in `[L' : L]` ways, so the second term is also the mean over `L'`.
A term with `I = 0` or with a zero or infinite norm has the junk value `0`. -/
def arakelovDegree [NumberField L] {L' : Type} [Field L'] [NumberField L']
    (I : FractionalIdeal (𝓞 L')⁰ L') : ℝ :=
  -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
    (∑ s : L →+* ℂ, Real.log (m.archSqNorm s).toReal / 2) / finrank ℚ L)

end TopFormModel

/-! ### Poles at smooth places -/

namespace FunctionField

variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K]

/-- A *smooth place* of a function field `K` over a number field `L`: a valuation ring of `K` that
is essentially of finite type and formally smooth over `𝓞 L`. These are `K` itself and the local
rings of the prime divisors on smooth models of `K` over `𝓞 L`. -/
def IsSmoothPlace (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

/-- The constants `c ∈ L` such that `c ω` is regular at every smooth place. -/
def smoothMultipliers (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O : Subalgebra (𝓞 L) K, IsSmoothPlace L O → RegularOn L O (algebraMap L K c • ω)}

end FunctionField

/-! ### The height -/

namespace AbelianVariety

open FunctionField

section Height

variable {K L : Type} [Field K] [Field L]

/-- The field `E` is `L(A)`, the function field of the base change of `A` along `a : K → L`. -/
abbrev IsFunctionFieldOver (E : Type) [Field E] (A : AbelianVariety K) [Algebra L E]
    [Algebra A.functionField E] (a : K →+* L) : Prop :=
  Field.IsDisjointCompositum a (algebraMap A.functionField E)

variable [NumberField K] [NumberField L] (A : AbelianVariety K)

/-- The Faltings height of the base change of `A` along `a : K → L`: the normalised Arakelov degree
of `I ω`, where `ω` is an invariant top form and `I` is the fractional ideal of the `c ∈ L` such
that `c ω` is regular at all smooth places of `L(A)`. Such `ω` and `L(A)` exist
(`Theorems.exists_regular_topForm`, `Theorems.exists_isFunctionFieldOver`), and so the set below
has exactly one element (`Theorems.faltingsHeightOver_eq_arakelovDegree`), which `sInf` picks. -/
def faltingsHeightOver (a : K →+* L) : ℝ :=
  sInf {h | ∃ (ω : TopFormModel K A.functionField A.dim) (E : Type) (_ : Field E) (_ : Algebra L E)
    (_ : Algebra A.functionField E) (I : FractionalIdeal (𝓞 L)⁰ L), ω.Regular ∧
      IsFunctionFieldOver E A a ∧ I ≠ 0 ∧ (I : Set L) = smoothMultipliers L (ω.formIn L E) ∧
      h = ω.arakelovDegree I}

/-- The *Faltings height* of `A` over its ground field. -/
def faltingsHeight : ℝ := A.faltingsHeightOver (.id K)

/-- The *stable Faltings height* of `A`: the infimum of its heights over the finite extensions of
`K`. These are bounded below (`Theorems.isGLB_stableFaltingsHeight`). The infimum is the degree
on a semi-abelian model, if there is one (`Theorems.stableFaltingsHeight_eq_arakelovDegree`);
this is the usual definition. -/
def stableFaltingsHeight : ℝ :=
  sInf {h | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : K →+* L),
    h = A.faltingsHeightOver a}

end Height

/-! ### Néron models -/

variable {L : Type} [Field L]

/-- A smooth, separated model of finite type of `A` over a ring `R` that maps to the ground field,
such as its ring of integers; the words below are meant for `R` with fraction field `L`. Closed
fibres may be empty, and no group law is asked. -/
structure SmoothModel (A : AbelianVariety L) (R : Type) [CommRing R] [Algebra R L] where
  /-- The underlying scheme. -/
  left : Scheme.{0}
  /-- The structure morphism. -/
  hom : left ⟶ Spec (.of R)
  /-- The model is smooth over `R`. -/
  smooth : Smooth hom
  /-- The model is separated over `R`. -/
  separated : IsSeparated hom
  /-- The model is quasi-compact. -/
  quasiCompact : QuasiCompact hom
  /-- The inclusion of `A` in the model. -/
  generic : A.toOver.left ⟶ left
  /-- It identifies `A` with the generic fibre. -/
  isPullback : IsPullback generic A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))

namespace SmoothModel

variable {A : AbelianVariety L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : SmoothModel A R)

/-- The *Néron mapping property*: for every smooth scheme `Y` over `R` with generic fibre `Y'`, each
morphism `Y' ⟶ A` over `L` extends in just one way to a morphism `Y ⟶ 𝒩` over `R`. -/
def IsNeron : Prop :=
  ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
    Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
      ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' →
        ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.generic

/-- The local ring of the model at a point `z`, inside the function field of `A`. -/
def localRing (z : 𝒩.left) : Set A.functionField :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.generic ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.generic ⁻¹ᵁ U) (𝒩.generic.app U s)}

/-- The constants `c ∈ L` such that `c ω` is regular at every point of the model. -/
def multipliers {g : ℕ} (ω : ⋀[A.functionField]^g Ω[A.functionField⁄L]) : Set L :=
  {c | ∀ z, RegularOn L (𝒩.localRing z) (algebraMap L A.functionField c • ω)}

end SmoothModel

end AbelianVariety

end
