import Lib.Elimination.Root.ChangeOfBasis
import Lib.Group.Congruence
import Lib.Lie.Grading.Filtration
import Lib.LinearAlgebra.Spectrum.Integer
import Lib.Hermitian.Slice.Direction
import Lib.Definable.Basic
import Lib.LinearAlgebra.BaseChange.Basic
import Lib.LinearAlgebra.Integral.Action
import Lib.Optimal.ClosedSets.Quotient

/-!
# Mixed Shimura data as graded Lie lattices

This file defines mixed Shimura data, their domains, arithmetic groups and special subvarieties in
terms of Lie algebras, in the form used to state the Zilber–Pink conjecture. A *Lie lattice* `P` is
a Lie algebra structure on `ℤ ^ n`. A `GradedShimuraDatum` is a Lie lattice with a rational element
`w` and a base point, such that `P = P₀ ⊕ P₁ ⊕ P₂` over `ℚ` with `ad w = k` on `Pₖ`. Here `P₁ ⊕ P₂`
is the unipotent radical, and `P₀` is reductive and may have a centre.

A *pure point* (`IsPurePoint`) is a real `J ∈ P₀` that defines a point of a hermitian symmetric
domain and a polarised complex structure on `P₁`. With a real `v ∈ P₁` and a complex `s ∈ P₂` it
gives the *Hodge cocharacter* `μ = exp (ad s) exp (ad v) (-i J - w / 2)` in `P_ℂ`; the eigenspaces
of `ad μ` define a Hodge filtration. The `domain` is the connected component of the base point among
these `μ`. Subsets of its quotient by a group `Γ` are handled as `Γ`-stable subsets of the domain.

Reference: Pink, *Arithmetical compactification of mixed Shimura varieties*, 1990, ch. 2; Gao,
*Towards the André-Oort conjecture for mixed Shimura varieties*, 2017, Def. 2.1, 2.4 and (4.1).
-/

open Matrix Complex

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) (w : Fin n → ℝ)

/-- A *pure point* for the grading `w`, with `Pₖ` the part of degree `k`: a real element `J` of
degree zero that is a point of a hermitian symmetric domain of `P₀`, gives `P₁` a polarised complex
structure and centralises `P₂`. For example, a point of Siegel space is a complex structure `I` on
a symplectic space `P₁`, and `J = I / 2`. -/
structure IsPurePoint (J : Fin n → ℝ) : Prop where
  /-- `J` has degree zero. -/
  mem : J ∈ L.degreePart w 0
  /-- On `P₀` the map `ad J` is semisimple with eigenvalues among `0, ±i`. -/
  cube_eq : ∀ x ∈ L.degreePart w 0, (L.ad ℝ J ^ 3) *ᵥ x = -⁅J, x⁆
  /-- The Hodge form `-B(x, θ x)`, where `B` is the Killing form and `θ = 1 + 2 (ad J)²`, is
  positive definite on the `B`-orthogonal complement of `w` in `P₀`. -/
  hodgeForm_pos : ∀ x ∈ L.degreePart w 0, x ≠ 0 → x ⬝ᵥ L.killing ℝ *ᵥ w = 0 →
    0 < x ⬝ᵥ L.hodgeForm J *ᵥ x
  /-- `2 ad J` is a complex structure on `P₁`. -/
  sq_eq : ∀ v ∈ L.degreePart w 1, ((4 : ℝ) • L.ad ℝ J ^ 2) *ᵥ v = -v
  /-- For some linear form `χ` the alternating form `χ [·, ·]` polarises this complex structure. -/
  exists_polarisation : ∃ χ : Fin n → ℝ, ∀ v ∈ L.degreePart w 1, v ≠ 0 →
    0 < χ ⬝ᵥ ⁅v, ⁅J, v⁆⁆
  /-- `J` centralises `P₂`. -/
  ad_eq_zero : ∀ s ∈ L.degreePart w 2, ⁅J, s⁆ = 0

end LieLattice

/-- A *graded Shimura datum*: a mixed Shimura datum given as a Lie algebra structure `P` on `ℤ ^ n`,
graded in degrees `0, 1, 2` by the adjoint action of a rational element `w`, with a pure point as
base point. -/
structure GradedShimuraDatum (n : ℕ) extends LieLattice n where
  /-- The grading element: `Pₖ` is the eigenspace of `ad w` for the eigenvalue `k`. -/
  w : Fin n → ℚ
  /-- The base point of the hermitian symmetric domain of `P₀`. -/
  base : Fin n → ℝ
  /-- `w` is a grading with degrees `0, 1, 2`: `ad w` is diagonalisable with these eigenvalues. -/
  isGradingElement_w : toLieLattice.IsGradingElement w (.Icc 0 2)
  /-- The orthogonal complement of `w` in `P₀` for the Killing form centralises `P₂`. -/
  ad_eq_zero : ∀ x ∈ toLieLattice.degreePart w 0, x ⬝ᵥ toLieLattice.killing ℚ *ᵥ w = 0 →
    ∀ s ∈ toLieLattice.degreePart w 2, ⁅x, s⁆ = 0
  /-- The base point is a pure point. -/
  base_mem : toLieLattice.IsPurePoint (fun i => w i) base

attribute [class] GradedShimuraDatum

namespace GradedShimuraDatum

/-- The underlying Lie lattice, as an instance: it gives the bracket `⁅x, y⁆` of vectors in
`Fin n → R` the structure constants of the datum at hand. -/
@[reducible] instance {n : ℕ} [D : GradedShimuraDatum n] : LieLattice n := D.toLieLattice

variable {n : ℕ} (D : GradedShimuraDatum n)

/-- The datum has size at most `b`: this bounds the dimension, the absolute values of the structure
constants, and the heights of the coordinates of the grading element. -/
structure SizeLE (b : ℕ) : Prop extends D.toLieLattice.SizeLE b where
  /-- The coordinates of `w` are roots of nonzero integer polynomials of degree at most `b` and
  `ℓ¹`-norm at most `2 ^ b`. In effect `b` bounds their logarithmic heights. -/
  heightLE : ∀ i, D.w i ∈ Size.smallPolyRoots b ∅

/-- The element `w` whose adjoint action defines the degrees, as a vector over the field `R`. -/
abbrev gradingElement (R : Type) [Field R] : Fin n → R := fun i => D.w i

/-- The graded piece `Pₖ` over the field `R`: the eigenspace of `ad w` for the eigenvalue `k`. -/
abbrev gradedPiece (R : Type) [Field R] (k : ℤ) : Submodule R (Fin n → R) :=
  D.degreePart (D.gradingElement R) k

/-- The unipotent radical `P₁ ⊕ P₂` over the field `R`: the ideal of the elements of positive
degree. -/
abbrev unipotentRadicalOf (R : Type) [Field R] : Submodule R (Fin n → R) :=
  D.degreeGE (D.gradingElement R) 1

/-- The projection onto `Pₖ` along the other degrees. -/
abbrev proj (R : Type) [Field R] (k : ℤ) : Matrix (Fin n) (Fin n) R :=
  D.degreeProj (D.gradingElement R) k

/-! ### The domain -/

/-- The point of the mixed domain with coordinates `J`, `v`, `s`: the vector
`μ = exp (ad s) exp (ad v) (-i J - w / 2)` of the complex Lie algebra `P_ℂ`. It is meant for
`J ∈ P₀` a point of the underlying hermitian symmetric domain (`IsPurePoint`), a real `v ∈ P₁` and a
complex `s ∈ P₂`. The eigenspaces of `ad μ` define the Hodge filtration at this point; `μ` is the
derivative of the Hodge cocharacter, and we identify the two. The exponential series are cut off
where their terms vanish for reasons of degree. -/
def point (J v : Fin n → ℝ) (s : Fin n → ℂ) : Fin n → ℂ :=
  ((1 + D.ad ℂ s) * (1 + D.ad ℝ v + (2 : ℝ)⁻¹ • D.ad ℝ v ^ 2).map ofReal) *ᵥ
    fun i => -I * J i - D.w i / 2

/-- The *period points*: the cocharacters `point J v s` for all pure points `J`, real `v ∈ P₁` and
complex `s ∈ P₂`. The domain is one connected component of this set. -/
def periodPoints : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, D.IsPurePoint (D.gradingElement ℝ) J ∧ v ∈ D.gradedPiece ℝ 1 ∧
    s ∈ D.gradedPiece ℂ 2 ∧ μ = D.point J v s}

/-- The base point of the domain: the cocharacter `-i J - w / 2` of the pure base point `J`. -/
def basePoint : Fin n → ℂ := D.point D.base 0 0

/-- The domain of the datum, which uniformises the connected mixed Shimura variety: the connected
component of the base point among the period points. -/
def domain : Set (Fin n → ℂ) := connectedComponentIn D.periodPoints D.basePoint

/-- The complex dimension of the domain: the dimension of its tangent space at the base point `μ`,
the eigenspace of `ad μ` for the eigenvalue `-1`. -/
def dim : ℕ := Module.finrank ℂ (Cocharacter.tangent D.basePoint)

/-- The pure point `J` below `μ = point J v s`, that is, the image of `μ` in the hermitian symmetric
domain. It is minus the part of degree zero of the imaginary part of `μ`. -/
def purePart (μ : Fin n → ℂ) : Fin n → ℝ := -(D.proj ℝ 0 *ᵥ im ∘ μ)

/-! ### Automorphisms -/

/-- A *real automorphism* of the datum: an automorphism of the real Lie algebra `P_ℝ` that fixes
`P₂` pointwise and maps the domain onto itself. -/
structure IsRealAut (a : Matrix (Fin n) (Fin n) ℝ) : Prop extends D.IsAutomorphism a where
  /-- The automorphism fixes `P₂` pointwise. -/
  mulVec_eq : ∀ s ∈ D.gradedPiece ℝ 2, a *ᵥ s = s
  /-- Its complexification maps the domain onto itself. -/
  image_eq : (fun μ => a.map ofReal *ᵥ μ) '' D.domain = D.domain

/-- A *graded automorphism*: a real automorphism that fixes the grading element, and so preserves
degrees. -/
structure IsGradedAut (g : Matrix (Fin n) (Fin n) ℝ) : Prop extends D.IsRealAut g where
  /-- The automorphism fixes the grading element. -/
  mulVec_w : g *ᵥ D.gradingElement ℝ = D.gradingElement ℝ

section RealAut

variable {D} {a a' : Matrix (Fin n) (Fin n) ℝ}

theorem IsRealAut.mul (ha : D.IsRealAut a) (ha' : D.IsRealAut a') : D.IsRealAut (a * a') where
  toIsAutomorphism := ha.toIsAutomorphism.mul ha'.toIsAutomorphism
  mulVec_eq s hs := by rw [← mulVec_mulVec, ha'.mulVec_eq s hs, ha.mulVec_eq s hs]
  image_eq := by
    simp only [map_ofReal_mul, ← mulVec_mulVec]
    rw [← Set.image_image, ha'.image_eq, ha.image_eq]

/-- The inverse of a real automorphism is a real automorphism. -/
theorem IsRealAut.of_mul_eq_one (ha : D.IsRealAut a) (inv : a' * a = 1) : D.IsRealAut a' where
  isUnit := .of_mul_eq_one a inv
  isHom := ha.isHom.of_mul_eq_one (mul_eq_one_comm.mp inv)
  mulVec_eq s hs := by simpa [inv] using congrArg (a' *ᵥ ·) (ha.mulVec_eq s hs).symm
  image_eq := by
    have leftInverse : Function.LeftInverse (a'.map ofReal *ᵥ ·) (a.map ofReal *ᵥ ·) :=
      fun μ => by simp [← map_ofReal_mul, inv]
    simpa only [ha.image_eq] using leftInverse.image_image D.domain

theorem IsRealAut.mulVec_mem_domain (ha : D.IsRealAut a) {μ : Fin n → ℂ} (hμ : μ ∈ D.domain) :
    a.map ofReal *ᵥ μ ∈ D.domain :=
  ha.image_eq.subset ⟨μ, hμ, rfl⟩

end RealAut

/-- The group of real automorphisms of the datum, as invertible real matrices. It acts on the
domain. The growth condition on an automorphic form (`IsAutomorphicForm`) bounds its translates by
this group at the base point. -/
def realAut : Subgroup (GL (Fin n) ℝ) where
  carrier := {a | D.IsRealAut a.1}
  mul_mem' := IsRealAut.mul
  one_mem' := by simpa using ⟨D.isAutomorphism_one, by simp, by simp⟩
  inv_mem' {a} ha := IsRealAut.of_mul_eq_one ha a.inv_mul

/-- The group of *integral automorphisms*: the invertible integer matrices that are real
automorphisms of the datum. The arithmetic groups are its subgroups of finite index. -/
def aut : Subgroup (GL (Fin n) ℤ) := D.realAut.comap (GeneralLinearGroup.map (Int.castRingHom ℝ))

instance : CanLift (Matrix (Fin n) (Fin n) ℝ) D.realAut (·.1.1) D.IsRealAut :=
  ⟨fun _ ha => ⟨⟨ha.isUnit.unit, ha⟩, rfl⟩⟩

/-- A real automorphism acts on `P_ℂ = ℂ ^ n` by its matrix, read over `ℂ`. The action preserves the
domain (`realAut_smul_mem`). -/
instance : MulAction D.realAut (Fin n → ℂ) :=
  .compHom _ ((GeneralLinearGroup.map ofRealHom).comp D.realAut.subtype)

variable {D} in
/-- An integral automorphism as a real automorphism. -/
def toRealAut : D.aut →* D.realAut := MonoidHom.subgroupComap _ D.realAut

@[simp] theorem toRealAut_smul (γ : D.aut) (μ : Fin n → ℂ) : toRealAut γ • μ = γ • μ := rfl

theorem realAut_smul_mem {D : GradedShimuraDatum n} (a : D.realAut) {μ} (hμ : μ ∈ D.domain) :
    a • μ ∈ D.domain :=
  IsRealAut.mulVec_mem_domain a.2 hμ

/-- The principal congruence subgroup of level `N`: the integral automorphisms that are congruent to
the identity modulo `N`. -/
abbrev level (N : ℕ) : Subgroup D.aut :=
  ((Units.coeHom _).comp D.aut.subtype).congruenceSubgroup N

/-! ### Special sets -/

/-- The *subdomain* of a rational subspace `U`, usually a subalgebra: the points of the domain whose
cocharacter lies in the complexification of `U`. -/
def subdomain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) := {μ ∈ D.domain | μ ∈ U.complexSpan}

/-- The set `S` is the preimage of a special subvariety of the quotient by `Γ`: it is the union of
the `Γ`-translates of the nonempty subdomain of a rational Lie subalgebra. -/
def IsSpecialSubvariety (Γ : Subgroup D.aut) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U, U.IsSubalgebra ∧ (D.subdomain U).Nonempty ∧ S = Zariski.orbit Γ (D.subdomain U)

/-- The coset `μ + u_ℂ` of the complexification of a rational subspace `u`. For `u ⊆ P₂` and `μ` in
the domain it is the orbit of `μ` under `exp (ad u_ℂ)`. -/
def coset (u : Submodule ℚ (Fin n → ℚ)) (μ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {ν | ν - μ ∈ u.complexSpan}

end GradedShimuraDatum
