import Definitions.Curve.Pluriform

/-!
# Nodal and stable models of curves

A nodal model of a curve `C` over `E` is a proper flat scheme over a ring `R` with fibre `C` over
`E`, whose geometric fibres are reduced curves with at most nodes; it is stable if its relative
dualising sheaf `ω` is ample. Both the nodes and `ω` are described on affine open sets by a
derivation. On a plane curve `G(x, y) = 0` take `δ = G_y ∂/∂x - G_x ∂/∂y`. The form `ϑ = dx / G_y`
generates `ω`, and `da = δ(a) ϑ` for all functions `a`. The zero scheme `G = G_x = G_y = 0` of `δ`
is the singular locus; asking that it be unramified over the base allows nodes and excludes cusps.
For `G = x y - π ^ m` one gets `δ = x ∂/∂x - y ∂/∂y` and `ϑ = dx / x`; the exponent `m` is the
thickness of the node.
-/

open CategoryTheory AlgebraicGeometry MvPolynomial KaehlerDifferential
open Curve (power)
open scoped TensorProduct

noncomputable section

section Derivations

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

/-- The Jacobian determinant of the `n + 1` polynomials `p, f₁, …, fₙ` in `n + 1` variables. -/
def MvPolynomial.jacobianWith {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) : MvPolynomial (Fin (n + 1)) A :=
  (Matrix.of fun i j ↦ pderiv j (Fin.cons (α := fun _ ↦ _) p f i)).det

/-- The algebra `B` has a presentation over `A` by `n` equations `f₁, …, fₙ` in `n + 1` variables in
which the derivation `δ` sends `p` to the Jacobian determinant of `p, f₁, …, fₙ`. If `Spec B` is a
relative curve, then `δ` is dual to a generator of its dualising sheaf. -/
def Derivation.IsDualising (δ : Derivation A B B) : Prop :=
  ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
    ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith P.relation p)

/-- The zero scheme of the derivation `δ` is unramified over `A`. For a dualising derivation the
zero scheme is the singular locus of `Spec B ⟶ Spec A`, and the condition says that the
singularities of the geometric fibres are nodes. -/
def Derivation.IsNodal (δ : Derivation A B B) : Prop :=
  Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end Derivations

namespace NodalModel

/-- The affine open set `U` lies over an affine open set `V` of the base, and `δ` is a dualising
derivation of `Γ(U)` over `Γ(V)` whose zero scheme is unramified over `V`: `U ⟶ V` is a complete
intersection of relative dimension one with at most nodes. -/
def IsChart {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧
    letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ d.IsDualising ∧ d.IsNodal

section Models

variable {E : Type} [Field E] (C : SmoothCurve E)

/-- For a morphism `i : C ⟶ 𝒳` and an open set `U` that meets its image, the homomorphism that pulls
a function on `U` back to a rational function on `C`. -/
def restrict {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) :
    Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

/-- The scheme `𝒳` over `R` is a nodal (prestable) model of the curve `C` over `E`: it is proper and
flat, its fibre over `E` is `C`, and its geometric fibres are reduced with at most nodes. It need
not be regular or minimal. The ring `R` is meant to be a Dedekind domain with fraction field `E`;
for other `R` the "fibre over `E`" is the fibre at whatever point `Spec E ⟶ Spec R` picks out.
Over a domain the geometric fibres are connected, as `C` is. The fields `flat` and `reduced`
follow classically from `nodes`. Fibrewise form: `Theorems.isModel_iff_fibres`. -/
structure IsModel {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R))
    (i : C.X ⟶ 𝒳) : Prop where
  /-- The morphism `i` identifies `C` with the base change of `𝒳` to `E`. -/
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  /-- The model is proper over `R`. -/
  proper : IsProper f
  /-- The model is flat over `R`. -/
  flat : Flat f
  /-- The geometric fibres are reduced. -/
  reduced : GeometricallyReduced f
  /-- The model is covered by nodal charts. -/
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ IsChart f U δ

/-- The open set `U` is a nodal chart, and the rational differential `ϑ` on `C` is the generator of
the dualising sheaf on `U` that is dual to its derivation `δ`: `da = δ(a) ϑ` for all functions `a`
on `U`. -/
def IsGenerator {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens)
    (h : genericPoint C.X ∈ i ⁻¹ᵁ U) (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, IsChart f U δ ∧ ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ

/-- The scheme `𝒳` is a stable model of `C` in the sense of Deligne and Mumford: a nodal model whose
dualising sheaf is ample. Ampleness is spelled out: every point has an affine neighbourhood `W`
that is the set where some global section `ω` of a positive power of the dualising sheaf does not
vanish. As for `IsModel`, the ring `R` is meant to have fraction field `E`: a section is given by
its restriction to `C`. Ampleness forces the genus to be at least two. -/
def IsStable {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R))
    (i : C.X ⟶ 𝒳) : Prop :=
  IsModel C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens),
    y ∈ W ∧ IsAffineOpen W ∧ ∀ U h ϑ, IsGenerator C f i U h ϑ →
      ∃ a, ω = restrict C i U h a • power E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a

end Models

/-- The ring `A[x₀, x₁] / (x₀ x₁ - b)` of the standard node with parameter `b`. -/
abbrev NodeRing {A : Type} [CommRing A] (b : A) : Type :=
  MvPolynomial (Fin 2) A ⧸ Ideal.span {(X 0 * X 1 - C b : MvPolynomial (Fin 2) A)}

/-- The point `y` of `𝒳` is a node with parameter `b`: étale locally over `A` it is a point
`x₀ = x₁ = 0` of the curve `x₀ x₁ = b`. So `b` vanishes at the image of `y` in `Spec A`; the
branches need not be defined over the residue field. -/
def IsNode {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (NodeRing b))) (z : Y), Etale u ∧ Etale v ∧
    u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (X j) ∈ (v z).asIdeal

variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

/-- The point `y` is a node of thickness `m` with respect to the prime `P`: it is étale locally
`x₀ x₁ = π ^ m` for a uniformiser `π` at `P` (an element of `P` not in `P ^ 2`). It is meant for
a nodal model over a Dedekind domain `A` and points `y` of the fibre over `P ≠ 0`; there the
thickness is positive and unique (`Theorems.isThick_spec`). -/
def IsThick (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ IsNode f y (π ^ m)

/-- The nodes of the geometric fibre over the prime `P`, each paired with its thickness: the points
of `𝒳` over `A` with values in the algebraic closure of the residue field of `P` whose image is a
node of that thickness (`IsThick`). -/
def Node [P.IsPrime] : Type :=
  {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
    q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧
      IsThick f P (q.1 (IsLocalRing.closedPoint _)) q.2}

end NodalModel
