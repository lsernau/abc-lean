import Definitions.Curve.Nodal
import Definitions.Curve.Pair

/-!
# Families of stable pointed curves, and their Weil heights

A height on curves that vary is a Weil height on the total space of a family. A `WeilFamily` is a
proper family `π : X ⟶ T` of nodal curves over a base that is proper over `ℚ`, with a divisor `Z`
étale over `T` such that the log dualising sheaf `ω(Z)` is relatively ample (so the fibres are
stable pointed curves), and with two maps of `X` to projective spaces whose line bundles differ by
a power of `ω(Z)`. Mathlib has no ample or dualising sheaves, so a line bundle is given by nonzero
rational functions `c y`, one for each point `y`, that generate it near `y` inside the function
field. On the universal curve, `ω(Z)` is the cotangent line `ψ` at one more marked point.
`WeilFamily.IsHeight` gives the height that `Theorems.sharp_mordell` bounds.

`IsNodalChart` restates `NodalModel.IsGenerator` in the function field of `X`, because the generic
fibre of a family need not be a `SmoothCurve`.
-/

open CategoryTheory AlgebraicGeometry Module KaehlerDifferential Height
open AlgebraicGeometry.Scheme (localRing HasValue IsUnitAt)

noncomputable section

namespace SmoothCurve

section

variable {X T : Scheme.{0}} [IsIntegral X]

/-- All `u * s i` are regular at `y` and one does not vanish there. So `y` is not a base point of
the linear system `s`, and `1 / u` generates the line bundle spanned by the `s i` near `y`. -/
def IsFrame {n : ℕ} (y : X) (s : Fin n → X.functionField) (u : X.functionField) : Prop :=
  (∀ i, u * s i ∈ localRing y) ∧ ∃ i, IsUnitAt y (u * s i)

/-- The `a i` are homogeneous coordinates of the image of the `L`-valued point `p` under the map
`(s 0 : s 1 : ⋯)` to projective space. They are unique up to a scalar, and exist exactly if `p` is
not a base point of `s`. -/
def IsImage {L : Type} [Field L] {n : ℕ} (p : Spec (.of L) ⟶ X) (s : Fin n → X.functionField)
    (a : Fin n → L) : Prop :=
  a ≠ 0 ∧ ∃ u, ∀ i, HasValue p (u * s i) (a i)

/-- The linear systems `s` and `r` have no base points, and the line bundle spanned by `s` is that
spanned by `r` times the `k`-th power of the line bundle `L` with the local generators `c y`. So
for `k > 0` and `X` proper over `ℚ`, `(h(s(p)) - h(r(p))) / k` is a Weil height for `L`. -/
def IsPresentation {n n' : ℕ} (c : X → X.functionField) (s : Fin n → X.functionField)
    (r : Fin n' → X.functionField) (k : ℕ) : Prop :=
  ∀ y, ∃ u, IsFrame y s u ∧ IsFrame y r (u * c y ^ k)

/-- The line bundle `L` with the local generators `c y` is ample relative to `π`: each neighbourhood
`O` of a point `y` contains the set where `s` is nonzero, for some section `s` of a positive power
of `L` over the preimage of a neighbourhood `V` of `π y` with `s` nonzero at `y`. For proper `π`
this is the usual notion (EGA II, 4.5.2 and 4.6.1). -/
def IsAmple (π : X ⟶ T) (c : X → X.functionField) : Prop :=
  ∀ (O : X.Opens), ∀ y ∈ O, ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField),
    π y ∈ V ∧ IsUnitAt y (s / c y ^ m) ∧
      ∀ z, π z ∈ V → s / c z ^ m ∈ localRing z ∧ (IsUnitAt z (s / c z ^ m) → z ∈ O)

/-- The local ring of `T` at the image of the generic point of `X`; it is the function field of `T`
if `T` is integral and `π` dominant, as in a `NodalFamily`. Rational relative differentials are
taken over it. -/
def Base (π : X ⟶ T) : Type := T.presheaf.stalk (π (genericPoint X))

/-- The ring structure of the local ring. -/
instance (π : X ⟶ T) : CommRing (Base π) := inferInstanceAs (CommRing (T.presheaf.stalk _))

/-- Functions on `T` pull back to rational functions on `X`. -/
instance (π : X ⟶ T) : Algebra (Base π) X.functionField :=
  (π.stalkMap (genericPoint X)).hom.toAlgebra

/-- On the nonempty affine open set `U`, which lies above an affine open set `V`, the map `π` is cut
out by `n` equations in `n + 1` variables with at most nodes as singularities, and the rational
differential `θ` is the generator of the dualising sheaf that the equations give: `d a = δ a • θ`
for their Jacobian derivation `δ` (`Derivation.IsDualising`). -/
def IsNodalChart (π : X ⟶ T) (U : X.Opens) (θ : Ω[X.functionField⁄Base π]) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint X ∈ U), IsAffineOpen U ∧ IsAffineOpen V ∧
    letI := (π.appLE V U h).hom.toAlgebra
    ∃ δ : Derivation Γ(T, V) Γ(X, U) Γ(X, U), δ.IsDualising ∧ δ.IsNodal ∧
      ∀ a, D (Base π) X.functionField (X.presheaf.germ U _ g a) =
        (X.presheaf.germ U _ g (δ a) : X.functionField) • θ

end

/-- A proper family of geometrically connected nodal curves with integral total space, over a base
that is proper over `ℚ`, with local generators of its relative dualising sheaf `ω`. The charts make
`π` a flat local complete intersection with reduced geometric fibres of dimension one. As `π` is
also surjective, `T` is integral. No fibre is asked to be smooth. -/
structure NodalFamily : Type 1 where
  /-- The total space. -/
  X : Scheme.{0}
  /-- The base. -/
  T : Scheme.{0}
  /-- The projection, whose fibres are the curves. -/
  π : X ⟶ T
  /-- The structure map of the base. -/
  b : T ⟶ Spec (.of ℚ)
  /-- The total space is integral. -/
  [integral : IsIntegral X]
  /-- The projection is proper. -/
  [proper : IsProper π]
  /-- The base is proper over `ℚ`. -/
  [properBase : IsProper b]
  /-- The geometric fibres are connected and nonempty. -/
  [connected : GeometricallyConnected π]
  /-- A rational relative differential, which places `ω` inside the function field. -/
  θ : Ω[X.functionField⁄Base π]
  /-- The differential is not zero, so it spans the rational relative differentials. -/
  ne : θ ≠ 0
  /-- The differential `c y • θ` generates `ω` near `y`. -/
  c : X → X.functionField
  /-- Nodal charts cover `X`, and their generators of `ω` are the `c z • θ` up to units. -/
  chart : ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart π U (e • θ) ∧ ∀ z ∈ U, IsUnitAt z (e / c z)

namespace NodalFamily

attribute [instance] integral proper properBase connected

end NodalFamily

/-- A family of nodal curves with marked points: an effective Cartier divisor `Z` on the total
space that is étale over the base, with local equations. Such a divisor misses the nodes. It may be
empty, and its points are not numbered: it need not be a union of sections. -/
structure PointedFamily : Type 1 extends NodalFamily where
  /-- The divisor of the marked points. -/
  Z : Scheme.{0}
  /-- Its inclusion in the total space. -/
  z : Z ⟶ X
  /-- The divisor is a closed subscheme. -/
  [closed : IsClosedImmersion z]
  /-- The marked points stay distinct in every geometric fibre. -/
  [etale : Etale (z ≫ π)]
  /-- The function `f y` is an equation of `Z` near `y`. -/
  f : X → X.functionField
  /-- Locally the ideal of `Z` has one generator, which is `f w` up to a unit. -/
  equation : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧
      ∀ w ∈ U.1, IsUnitAt w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)

namespace PointedFamily

attribute [instance] closed etale

/-- The local generators of the log dualising sheaf `ω(Z)`: the differential `Φ.log y • θ` generates
it near `y`. -/
def log (Φ : PointedFamily) (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y

end PointedFamily

/-- A family of stable pointed curves with a Weil height for `ω(Z)`: the sheaf `ω(Z)` is relatively
ample, and a positive power of it is the difference of two linear systems without base points. -/
structure WeilFamily : Type 1 extends PointedFamily where
  /-- The number of functions in the first linear system. -/
  ν : ℕ
  /-- The number of functions in the second linear system. -/
  ν' : ℕ
  /-- The first linear system. -/
  s : Fin ν → X.functionField
  /-- The second linear system. -/
  r : Fin ν' → X.functionField
  /-- The power of `ω(Z)` by which the two systems differ. -/
  k : ℕ
  /-- The sheaf `ω(Z)` is relatively ample: the fibres are stable. -/
  ample : IsAmple π toPointedFamily.log
  /-- The power is positive. -/
  pos : 0 < k
  /-- The line bundle of `s` is that of `r` times `ω(Z) ^ k`. -/
  presentation : IsPresentation toPointedFamily.log s r k

/-- The pair `(C, x, Δ)` occurs in the family `Φ`, and `w` is the absolute Weil height of `x` for
`ω(Z)` there. That is, over some number field `E ⊇ F` the base change `C'` of `C` is the fibre of
`Φ` above an `E`-valued point `t`, the divisor `Z` meets it in the points above `Δ`, and
`w = (h(a) - h(b)) / k` for the images `a`, `b` under the two linear systems of the point `x'`
above `x`; here `h` is the absolute height, `logHeight` over `E` divided by `[E : ℚ]`. A pair may
occur in several fibres or in several ways in one fibre, with different `w`, or not at all. -/
def WeilFamily.IsHeight (Φ : WeilFamily) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (C' : SmoothCurve E) (p : C'.X ⟶ P.C.X) (x' : C'.Point)
    (t : Spec (.of E) ⟶ Φ.T) (i : C'.X ⟶ Φ.X) (a : Fin Φ.ν → E) (b : Fin Φ.ν' → E),
    IsBaseChange p ∧ p x'.centre = P.x.centre ∧
    IsPullback i C'.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = p ⁻¹' P.Δ ∧
    IsImage (x'.1 ≫ i) Φ.s a ∧ IsImage (x'.1 ≫ i) Φ.r b ∧
    w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

end SmoothCurve
