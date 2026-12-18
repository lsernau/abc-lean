import Mathlib

/-!
# Abelian varieties

An abelian variety over a field `F` is a proper, geometrically integral group scheme over `F`. This
file defines its group of points with values in an `F`-algebra, its dimension and function field,
the values of regular functions at points, and morphisms to projective space that are injective on
points. Over a subfield `K` of `ℚ̄` it defines the Galois action on the geometric points, and good
reduction at a prime of `K` by the criterion of Néron, Ogg and Shafarevich.

Used by `Theorems.Faltings`, `Theorems.FaltingsHeight`, `Theorems.LangSilverman` and
`Theorems.Torsion`. Points are morphisms from `Spec R`, so that they form a group. Good reduction
of curves (`SmoothCurve.HasGoodReduction`) is defined by smooth proper models instead, and theorems
on elliptic curves alone use Mathlib's `WeierstrassCurve`.
-/

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain

universe u

noncomputable section

open Classical in
/-- The value at the point `P : Spec R ⟶ Y` of a section `s` of the structure sheaf over `U`: its
pull-back to `R` along `P`. It is zero by convention if `P` does not factor through `U`. -/
def AlgebraicGeometry.sectionValue {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

/-- An *abelian variety* over a field `F`: a proper, geometrically integral group scheme. -/
structure AbelianVariety (F : Type) [Field F] where
  /-- The underlying scheme over `F`. -/
  toOver : Over (Spec (.of F))
  /-- The group law. -/
  grp : GrpObj toOver
  /-- The scheme is proper over `F`. -/
  proper : IsProper toOver.hom
  /-- The scheme stays integral over every extension of `F`. -/
  integral : GeometricallyIntegral toOver.hom

attribute [instance] AbelianVariety.grp AbelianVariety.proper AbelianVariety.integral

namespace AbelianVariety

variable {F : Type} [Field F]

/-! ### Points -/

/-- The spectrum of a ring `R`, as a scheme over `F` through `i : F → R`. -/
abbrev specOver {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))

/-- The group law of an abelian variety is commutative. -/
instance (A : AbelianVariety F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

/-- The group `A(R)` of points with values in a ring `R` that is an `F`-algebra through `i`: the
morphisms `Spec R ⟶ A` over `F`. The group is written additively. -/
def points (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (specOver i ⟶ A.toOver)

open MonObj in
instance (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.points i) :=
  inferInstanceAs (AddCommGroup (Additive (specOver i ⟶ A.toOver)))

/-- The group `A(F)` of rational points. -/
abbrev RationalPoint (A : AbelianVariety F) : Type := A.points (RingHom.id F)

/-- The homomorphism `A(R) → A(R')` induced by a ring homomorphism `ψ : R → R'` over `F`. -/
def pointsMap (A : AbelianVariety F) {R R' : Type} [CommRing R] [CommRing R'] {i : F →+* R}
    {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : A.points i →+ A.points i' where
  toFun P := Additive.ofMul ((Over.homMk (U := specOver i') (V := specOver i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q := congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))

/-- The homomorphism `A(R) → A(S)` induced by a homomorphism `R → S` of `F`-algebras. -/
abbrev mapPoints (A : AbelianVariety F) {R S : Type} [CommRing R] [CommRing S] [Algebra F R]
    [Algebra F S] (f : R →ₐ[F] S) : A.points (algebraMap F R) →+ A.points (algebraMap F S) :=
  A.pointsMap (f : R →+* S) f.comp_algebraMap

/-! ### Dimension and function field -/

/-- The dimension of `A`: the Krull dimension of the underlying space, which is a natural number. -/
def dim (A : AbelianVariety F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

instance (A : AbelianVariety F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

/-- The function field `F(A)`. -/
abbrev functionField (A : AbelianVariety F) : Type := A.toOver.left.functionField

instance (A : AbelianVariety F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩

/-- The elements of `F` are the constant functions on `A`. -/
instance (A : AbelianVariety F) : Algebra F A.functionField :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra

/-! ### Values of functions, and projective coordinates -/

section Values

variable {R : Type} [CommRing R] {A : AbelianVariety F} {i : F →+* R}

/-- The point `P : Spec R ⟶ A` lies in the open set `U`: it factors through `U`. -/
def PointMem (P : A.points i) (U : A.toOver.left.Opens) : Prop :=
  ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ U

/-- The value `s(P) ∈ R` of a regular function `s` on `U` at a point `P ∈ A(R)`. It is zero by
convention if `P` does not lie in `U`. -/
def pointValue (P : A.points i) (U : A.toOver.left.Opens) (s : Γ(A.toOver.left, U)) : R :=
  sectionValue (R := R) (Additive.toMul P).left U s

end Values

/-- A morphism from `A` to the projective space with `m` homogeneous coordinates `x_j` that is
injective on points over fields. It is given by the open sets `x_j ≠ 0` of `A` and the functions
`x_i / x_j` on them. Such a morphism is finite but need not be an immersion. Every closed immersion
is an example, so over a number field there is one (`Theorems.exists_closedEmbedding`). -/
structure Embedding (A : AbelianVariety F) (m : ℕ) where
  /-- The open set `x_j ≠ 0`, the *chart* `j`. -/
  U : Fin m → A.toOver.left.Opens
  /-- The function `s j i = x_i / x_j` on the chart `j`. -/
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  /-- The charts cover `A`. -/
  cover : ⨆ j, U j = ⊤
  /-- The identity `x_j / x_j = 1`. -/
  self : ∀ j, s j j = 1
  /-- The chart `i` meets the chart `j` where `x_i / x_j` does not vanish. -/
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  /-- The identity `x_k / x_j = (x_i / x_j) (x_k / x_i)`, at the points of both charts. -/
  mul : ∀ (R : Type) [Field R] (e : F →+* R) (P : A.points e) i j k, PointMem P (U i) →
    PointMem P (U j) → pointValue P _ (s j k) = pointValue P _ (s j i) * pointValue P _ (s i k)
  /-- Two points of a chart with the same coordinates are equal. -/
  inj : ∀ (R : Type) [Field R] (e : F →+* R) (P Q : A.points e) j, PointMem P (U j) →
    PointMem Q (U j) → (∀ i, pointValue P _ (s j i) = pointValue Q _ (s j i)) → P = Q

/-! ### Galois action and good reduction -/

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

/-- The group `A(ℚ̄)` of geometric points of an abelian variety over a subfield of `ℚ̄`. -/
abbrev geometricPoints (A : AbelianVariety K) : Type := A.points (algebraMap K (AlgebraicClosure ℚ))

/-- The action on `A(ℚ̄)` of an automorphism `γ` of `ℚ̄` that fixes the ground field `K`. -/
def galoisAct (A : AbelianVariety K) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hγ : ∀ x : K, γ x = x) : A.geometricPoints →+ A.geometricPoints :=
  A.pointsMap (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (RingHom.ext hγ)

/-- The automorphism `γ` of `ℚ̄` lies in the inertia group of some place of `ℚ̄` above the prime `w`
of `K`. The place is given by an embedding `e` of `ℚ̄` in an algebraic closure of `ℚ_p`; `γ` maps
its valuation ring to itself and acts trivially on its residue field. That `γ` fixes `K` is not
part of this condition. -/
def IsInertiaAt (w : HeightOneSpectrum (𝓞 K)) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure ℚ →+* PadicAlgCl p),
    (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1) ∧
    ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1

/-- *Good reduction* at the prime `w` of a number field `K`, in the form of the criterion of Néron,
Ogg and Shafarevich: the inertia groups of `ℚ̄ / K` above `w` fix the torsion points of order prime
to `w`. By Serre and Tate (1968) this holds if and only if `A` extends to an abelian scheme over the
local ring of `w`; neither direction is formalised here. The notion is meant for `K` of finite
degree: for `K = ℚ̄` it always holds. -/
def HasGoodReductionAt (A : AbelianVariety K) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x), IsInertiaAt w γ →
    ∀ (n : ℕ) (P : A.geometricPoints), (n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.galoisAct γ hγ P = P

end AbelianVariety

end
