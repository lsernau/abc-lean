import Definitions.Curve.Basic
import Definitions.NumberField.Radical

/-!
# Pointed curves with a divisor, and their conductor

A *pair* `(C, x, Δ)` over a field `F` is a smooth projective curve `C` with a rational point `x` and
a reduced divisor `Δ` that does not contain `x`. It has good reduction at a valuation ring if `C`
has a smooth proper model on which the closure of `x + Δ` is étale, so that its geometric points
stay distinct. Over a number field the *conductor* adds the logarithms of the norms of the
bad primes and of the discriminant. These are the objects and the right side of
`Theorems.sharp_mordell`.
-/

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

noncomputable section

namespace SmoothCurve

variable {F : Type} [Field F]

/-- The curve `C` with the set of points `T` has good reduction at the valuation ring `O` of `F`:
there is a smooth proper `O`-scheme `𝒳` with generic fibre `C` and a closed subscheme `Z` of `𝒳`,
étale over `O`, that meets `C` in `T`. So the residue fields of the points of `T` are unramified
at `O`, and the geometric points of `T` have distinct reductions. No extension of `F` is allowed.
It fails unless `T` is a finite set of closed points with separable residue fields. -/
def HasEtaleReduction (C : SmoothCurve F) (T : Set C.X) (O : ValuationSubring F) : Prop :=
  ∃ (𝒳 Z : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳),
    Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧
      IsClosedImmersion z ∧ Etale (z ≫ t) ∧ i ⁻¹' Set.range z = T

variable (F) in
/-- A smooth projective curve `C` over `F` with a rational point `x` and a reduced divisor `Δ` off
`x`; that is, a rational point of the open curve `C ∖ Δ`. -/
structure Pair : Type 1 where
  /-- The curve. -/
  C : SmoothCurve F
  /-- The rational point. -/
  x : C.Point
  /-- The reduced divisor, as the finite set of its points; it may be empty. -/
  Δ : Finset C.X
  /-- The points of the divisor are closed points. -/
  closed : ∀ y ∈ Δ, IsClosed {y}
  /-- The rational point is not on the divisor. -/
  off : x.centre ∉ Δ

namespace Pair

section

variable (P : Pair F)

/-- The degree of the divisor `Δ`: the sum of the degrees over `F` of the residue fields of its
points, which are finite as the points are closed. In characteristic zero it is the number of
geometric points of `Δ` (`Theorems.exists_rational_points_above_divisor`). -/
def degree : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y

/-- The pair has good reduction at the valuation ring `O`: the curve has a smooth proper model over
`O` on which the closure of `x + Δ` is étale. -/
def IsGoodAt (O : ValuationSubring F) : Prop := P.C.HasEtaleReduction (insert P.x.centre P.Δ) O

end

variable [NumberField F] (P : Pair F)

/-- The primes of bad reduction of a pair over a number field. They are finite in number
(`Theorems.finite_bad_primes`). -/
def bad : Set (HeightOneSpectrum (𝓞 F)) := {l | ¬ P.IsGoodAt (l.valuation F).valuationSubring}

/-- The logarithmic conductor of a pair over a number field `F`, with the discriminant term:
`(∑ log N l + log |discr F|) / [F : ℚ]`, where `l` runs over the primes of bad reduction, each
counted once, and `N l` is the norm. The bad primes are finitely many
(`Theorems.finite_bad_primes`); were they not, the sum would take the junk value `0`. For `ℙ¹`
over `ℚ` with `x = ∞` and `Δ = {0, a, c}`, where `a + b = c` are nonzero coprime integers, it is
`log rad (a b c)`. -/
def conductor : ℝ :=
  (∑ᶠ l ∈ P.bad, l.logNorm + Real.log |(discr F : ℝ)|) / finrank ℚ F

end Pair

end SmoothCurve
