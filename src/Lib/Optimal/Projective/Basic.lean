import Lib.Polynomial.Homogeneous.Basic
import Lib.Optimal.ClosedSets.Zariski
import Lib.Definable.Basic
import Lib.Height.Ratio

/-!
# Quasi-projective models

This file defines Zariski closed sets on a set that is mapped onto a quasi-projective variety, such
as a Hermitian domain with a basis of automorphic forms. A *quasi-projective model*, or *model*, `P`
(`QuasiProjectiveModel`) is a set `X = P.carrier` with homogeneous coordinates `θ : X → ℂ^κ ∖ 0`,
not necessarily injective, whose image in projective space is locally closed. The *cone* over
`W ⊆ X` consists of the nonzero multiples of the vectors `θ p`, `p ∈ W`, and the *equations* of `W`
are the polynomials that vanish on it. Subvarieties, dimension and components are defined from these
equations on `X` itself, so no quotient is formed.

The file also defines conjugate points (`IsConjugate`) and the quantities that effective bounds
refer to: the degree and the coefficients of defining equations (`IsCutOut`), the degree of a point
(`PointDegreeLE`), the size of a model (`SizeLE`) and of a family of sets (`FamilySizeLE`). The
theory of these notions begins in `Lib.Optimal.Projective.CoordinateRing`.

Reference: Hartshorne, Algebraic Geometry, 1977.
-/

open MvPolynomial Set

noncomputable section

/-- The set `S` of vectors is *Zariski open in* `Z`: each member of `S` has a neighbourhood `h ≠ 0`,
for a polynomial `h`, in which all members of `Z` lie in `S`. In all uses `S` is a subset of `Z`. -/
def Set.IsZariskiOpenIn {κ : Type} (S Z : Set (κ → ℂ)) : Prop :=
  ∀ x ∈ S, ∃ h, eval x h ≠ 0 ∧ ∀ y ∈ Z, eval y h ≠ 0 → y ∈ S

/-- The trace `S'` on a subset `Z'` of an open part `S` of `Z` is open in `Z'`. -/
theorem Set.IsZariskiOpenIn.mono {κ : Type} {S S' Z Z' : Set (κ → ℂ)} (hS : S.IsZariskiOpenIn Z)
    (hZ : Z' ⊆ Z) (subset : S' ⊆ S) (trace : S ∩ Z' ⊆ S') : S'.IsZariskiOpenIn Z' :=
  fun x hx => (hS x (subset hx)).imp fun _ => .imp_right fun mem y hy off =>
    trace ⟨mem y (hZ hy) off, hy⟩

/-- A *quasi-projective model*: a subset `X = carrier` of `A` with homogeneous coordinates `θ` that
map it onto a locally closed subset of complex projective space. The map need not be injective; an
example is a Hermitian domain with a basis of automorphic forms. -/
structure QuasiProjectiveModel (A : Type) where
  /-- The finite index set of the homogeneous coordinates. -/
  κ : Type
  [fintype : Fintype κ]
  /-- The set `X` of the points of the model. -/
  carrier : Set A
  /-- The homogeneous coordinates of a point. Their values outside `carrier` are irrelevant. -/
  coords : A → κ → ℂ
  /-- The coordinates of a point of `X` do not all vanish. -/
  ne_zero : ∀ p ∈ carrier, coords p ≠ 0
  /-- The cone over the image is open in its Zariski closure. -/
  locallyClosed : (coneOver coords carrier).IsZariskiOpenIn
    (zeroLocus ℂ (vanishingIdeal ℂ (coneOver coords carrier)))

attribute [instance] QuasiProjectiveModel.fintype

/-- The complex polynomial `F` has total degree at most `δ`, and its nonzero coefficients lie in
the set `K`. -/
def MvPolynomial.DegreeLEOver {κ : Type} (K : Set ℂ) (δ : ℕ) (F : MvPolynomial κ ℂ) : Prop :=
  F.totalDegree ≤ δ ∧ ↑F.coeffs ⊆ K

/-- The complex polynomial `F` has *size* `g`: its degree is at most `g`, and its coefficients are
roots of nonzero integer polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. These
integer polynomials may also involve a set `T` of *constants*, empty by default; for `T = ℂ` and
`g ≥ 1` only the degree of `F` is bounded. -/
abbrev MvPolynomial.AlgebraicSizeLE {κ : Type} (F : MvPolynomial κ ℂ) (g : ℕ) (T : Set ℂ := ∅) :
    Prop :=
  F.DegreeLEOver (Size.smallPolyRoots g T) g

namespace QuasiProjectiveModel

variable {A : Type} (P : QuasiProjectiveModel A)

/-- The affine cone over the image of `W` in projective space, without its vertex: the nonzero
multiples of the vectors `θ p`, `p ∈ W`. -/
abbrev cone (W : Set A) : Set (P.κ → ℂ) := coneOver P.coords W

/-- The homogeneous ideal of `W`: the polynomials that vanish on its cone. They are called the
equations of `W`. -/
abbrev ideal (W : Set A) : Ideal (MvPolynomial P.κ ℂ) := vanishingIdeal ℂ (P.cone W)

/-- The common zeros in `X` of the polynomials `𝒢`, which need not be homogeneous: the points `p`
such that each of them vanishes on the whole line through `θ p`. -/
def zeroSet (𝒢 : Set (MvPolynomial P.κ ℂ)) : Set A := {p ∈ P.carrier | ∀ F ∈ 𝒢, F ∈ P.ideal {p}}

/-- `W` is Zariski closed: it is the common zero set in `X` of a set of polynomials. -/
def IsClosed (W : Set A) : Prop := ∃ 𝒢, W = P.zeroSet 𝒢

/-- A subvariety is a nonempty irreducible Zariski closed subset of `X`. -/
abbrev IsSubvariety : Set A → Prop := Zariski.IsSubvariety P.IsClosed

/-- The Krull dimension of a subset of `X`: the greatest length of a chain of subvarieties in it. -/
abbrev dim : Set A → ℕ := Zariski.dim P.IsClosed

/-- `P.IsComponent W Z` says that `W` is an irreducible component of `Z`, that is, a maximal
subvariety contained in `Z`. -/
abbrev IsComponent : Set A → Set A → Prop := Zariski.IsComponent P.IsClosed

/-- `V` is *cut out in degree* `δ` *over* `K`: it is the common zero set in `X` of polynomials of
degree at most `δ` with coefficients in `K`. -/
def IsCutOut (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢, (∀ F ∈ 𝒢, F.DegreeLEOver K δ) ∧ V = P.zeroSet 𝒢

/-- `V` is the common zero set of polynomials of size `g` over the constants `T`
(`AlgebraicSizeLE`), so of bounded degree and height. -/
abbrev HasEquationsOfSize (g : ℕ) (V : Set A) (T : Set ℂ := ∅) : Prop :=
  P.IsCutOut (Size.smallPolyRoots g T) g V

/-- The family `𝒲` has few members, and they have equations of bounded size over the constants `T`.
Effective finiteness statements have this form, for the components or the optimal subvarieties of a
closed set. -/
structure FamilySizeLE (g : ℕ) (𝒲 : Set (Set A)) (T : Set ℂ := ∅) : Prop where
  /-- There are at most `g` members. -/
  encard_le : 𝒲.encard ≤ g
  /-- Each has equations of size `g` over `T`. -/
  small : ∀ W ∈ 𝒲, P.HasEquationsOfSize g W T

/-- The number of distinct images in projective space of the points of `S ⊆ X`, that is, of lines
`ℂ θ p` with `p ∈ S`. All counts of points of a model are meant in this sense. -/
def imageCount (S : Set A) : ℕ∞ := ((ℂ ∙ P.coords ·) '' S).encard

/-- The points `p` and `p'` of `X` are conjugate under `σ`: this automorphism of `ℂ` carries the
image of `p` in projective space to that of `p'`. -/
@[mk_iff]
structure IsConjugate (σ : ℂ ≃+* ℂ) (p p' : A) : Prop where
  left_mem : p ∈ P.carrier
  right_mem : p' ∈ P.carrier
  /-- The conjugated coordinates of `p` are a nonzero multiple of those of `p'`. -/
  comp_coords : Proportional (σ ∘ P.coords p) (P.coords p')

/-- The point `p` has degree at most `d` over `k`: the ratios of its coordinates lie in an extension
of `k` of degree at most `d`. -/
def PointDegreeLE (k : Type) [Field k] [Algebra k ℂ] (d : ℕ) (p : A) : Prop :=
  ∃ L : IntermediateField k ℂ,
    FiniteDimensional k L ∧ Module.finrank k L ≤ d ∧ HasRatiosIn L (P.coords p)

/-- The model is described by polynomials of bounded degree and height; effective bounds depend on
it through this number `g`, its *size*. There are at most `g` coordinates, and the cone is a
difference of zero sets of polynomials of size `g` over the constants `T` (`AlgebraicSizeLE`). The
same notion applies to the cone over a subset `V`, by default the whole of `X`. -/
structure SizeLE (g : ℕ) (T : Set ℂ := ∅) (V : Set A := P.carrier) : Prop where
  /-- There are at most `g` homogeneous coordinates. -/
  card_le : Fintype.card P.κ ≤ g
  /-- The cone is the set where all members of a family `𝓔` vanish and some member of a family `𝓧`
  does not; both families obey the bounds. -/
  locallyClosed : ∃ 𝓔 𝓧 : Set (MvPolynomial P.κ ℂ), (∀ F ∈ 𝓔 ∪ 𝓧, F.AlgebraicSizeLE g T) ∧
    P.cone V = {x | (∀ F ∈ 𝓔, eval x F = 0) ∧ ∃ F ∈ 𝓧, eval x F ≠ 0}

end QuasiProjectiveModel
