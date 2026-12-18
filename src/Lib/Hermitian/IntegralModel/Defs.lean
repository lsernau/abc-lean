import Lib.Automorphic.Tower.Point
import Lib.Chevalley.Building.Neighbour
import Lib.Padic.Ramification.Unramified

/-!
# The integral model of a tower at a place over `p`: definitions

This file names the objects with which the folder and `New.Period.IntegralModel` study the reduction
modulo `p` of a tower of arithmetic quotients of a Hermitian symmetric domain, and defines the first
of them. The datum `D` is a Lie algebra `𝔤` over `ℤ` with such a domain, of dimension `N = D.dim`,
and a base point in it. The tower `T` consists of the congruence covers of a lowest model with
projective coordinates `θ_i`, modular forms of weight `k`; it is canonical (`IsCanonical`: Galois
acts through the ring of forms). That ring is graded, degree `j` being weight `k j`, and its
constants are `ℚ̄`. A symmetry is an automorphism of it with an adelic matrix, a Hecke map times a
deck map (one that fixes `θ`). The place `v` is an isomorphism `ℂ ≃ ℂ_p`, and `Λ` is its valuation
ring in the field of definition `ℚ(ζ)` of the tower.

No scheme is built. The model is `Proj Λ[θ]` off the boundary, and a point is a ring
map `ξ` from the forms to a field with a valuation ring `O`, so that reduction is expressed by
inequalities between valuations `|ξ F|`. `Point` imports this file, and the rest of
the folder builds on it.

## Glossary

* *chart* (`WronskianChart`): `N + 1` coordinates `θ_J` such that the set `θ_(J 0) ≠ 0` is affine,
  with the ring `ℂ[θ / θ_(J 0)]`, and étale over affine space by the `θ_(J i) / θ_(J 0)`. The common
  zeros of the `θ_(J 0)` are the boundary.
* *ring of a chart* (`WronskianChart.chartRing`): `Λ[θ / θ_(J 0)]`; *integral forms*
  (`allIntegralForms`): the forms of all levels that are integral over these rings.
* *norm* `|ξ|` (`Point.norm`): the largest of the `|ξ θ_i|`.
* *integral point* (`IsIntegral`): it reduces into a chart, that is, `|ξ θ_(J 0)| = |ξ|` for some
  `J`; `IsIntegralOver` says also that `O` induces `v` on `ℚ(ζ)`.
* *base level at `l`* (`integralGroup`): the `l`-adic component is integral and congruent to `1`
  modulo the level of the lowest model.
* `inertiaGroup`: the deck maps that are trivial away from `p`.
* *inertia at `ξ`* (`HasInertiaIn`): the deck maps that move `ξ` as an element of the inertia group
  of its field does. At a valuation ring of the function field, *inertia* (`placeInertia`) fixes all
  residues.
* *good reduction* (`GoodReduction`): `ℚ(ζ)` is unramified at `v`, `p` does not divide the lowest
  level, the charts are étale over affine space over `Λ`, the special fibre is integral and meets
  each chart, and integral points have integral translates.
* *test maps*: symmetries whose values at the base point detect forms modulo `p`.
* the *function field* (`FunctionField`) consists of the quotients of forms of equal degree.
* *Gauss place* (`IsGaussPlace`): a valuation ring of the function field over the generic point of
  the special fibre. With the generic point `ξ` of a chart it forms a *Gauss point*.
* *split frame* (`SplitFrame`): an isomorphism of `𝔤 ⊗ ℤ_p` with a split form that takes the base
  point to `i μ`, for a minuscule cocharacter `μ`; it also asks that `p` is large and `ζ ∈ ℚ_p`.
* *vertex*: a coset of `G(ℤ_p)` (`padicIntegralGroup`) in `GL_n(ℚ_p)`; the cosets in `G(ℚ_p)` are
  as in the Bruhat–Tits building. `baseVertex` is `o`, and the *step down* `μ(p)⁻¹` (`stepDown`)
  leads to a neighbour below.
* *split prime* (`SplitPrime`): good reduction with a split frame, test maps, and for each
  cocharacter `ν` a symmetry that is `ν(p)` up to a unit at `p` (`torusHecke`); the *reflex norm*
  is the one for `μ`, and it fixes the base point.
* *extremal neighbours* (`IsExtremalNeighbour`): vertices `x` below `z` with `|z| = |p| ^ (N k) |x|`
  at the point, equality in the bound given by the different.
* *canonical lift* (`IsCanonicalLift`): a Gauss place of the function field with a Frobenius
  element, a symmetry `β` with `β a ≡ a ^ p` on the place that moves the base vertex to an extremal
  neighbour above it; it imitates the Serre–Tate lift of the generic ordinary point.
-/

open Matrix IntermediateField

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower}

variable (T) in
/-- The base ring `Λ` of the integral model: the valuation ring of the place `v` in the field of
definition `ℚ(ζ)` of the tower. -/
abbrev baseRing {p : ℕ} [Fact p.Prime] (v : PadicPlace p) := v.integers ℚ⟮T.ζ⟯

instance : NumberField ℚ⟮T.ζ⟯ where
  to_finiteDimensional := adjoin.finiteDimensional T.isIntegral_ζ.tower_top

instance : Algebra ℚ⟮T.ζ⟯ (algebraicClosure ℚ ℂ) :=
  (inclusion (adjoin_simple_le_iff.2 T.zeta.2)).toAlgebra

/-- The members of `ℚ(ζ)` are constant forms. -/
instance : Algebra ℚ⟮T.ζ⟯ T.formRing :=
  ((algebraMap (algebraicClosure ℚ ℂ) _).comp (algebraMap _ _)).toAlgebra

/-- The algebraic integer `ζ` lies in the base ring. -/
theorem exists_algebraMap_eq_zetaForm {p : ℕ} [Fact p.Prime] (v : PadicPlace p) :
    ∃ ζ : T.baseRing v, algebraMap _ _ ζ = T.zetaForm ∧ algebraMap _ _ ζ = T.ζ :=
  have integral : T.ζ ∈ v.ring := v.abs_le_one_of_isIntegral T.isIntegral_ζ
  ⟨⟨AdjoinSimple.gen ℚ T.ζ, integral⟩, rfl, rfl⟩

variable [T.IsCanonical]

/-- Symmetries fix the base ring, as they fix the generator `ζ` of `ℚ(ζ)`. -/
theorem Symmetry.smul_baseRing {p : ℕ} [Fact p.Prime] {v : PadicPlace p} (ψ : T.Symmetry)
    (a : T.baseRing v) : ψ • algebraMap _ T.formRing a = algebraMap _ _ a := by
  let ι := algebraMap ℚ⟮T.ζ⟯ T.formRing
  let := (ι.comp (algebraMap ℚ _)).toAlgebra
  have fixes : ((MulSemiringAction.toRingHom _ _ ψ).comp ι).toRatAlgHom = ι.toRatAlgHom := by
    refine adjoin_algHom_ext ℚ ?_
    rintro _ rfl
    exact smul_zetaForm ψ
  exact congr($fixes a)

/-! ### Points -/

namespace Point

variable {Ω : Type} [Field Ω] (ξ : T.Point Ω) {p : ℕ} [Fact p.Prime] (v : PadicPlace p)
  (O : ValuationSubring Ω)

/-- An integral point over `v`: up to a scalar, an `O`-point of the integral model at `v`. An
integral form `F` of degree `j` has `|ξ F| ≤ |ξ| ^ j` there (`valuation_le_norm_pow`). -/
@[mk_iff] structure IsIntegralOver : Prop where
  /-- The base ring `Λ` has its values in `O`. -/
  algebraMap_mem (a : T.baseRing v) : ξ (algebraMap _ _ a) ∈ O
  /-- The prime lies in the maximal ideal, so `O` induces `v` on `ℚ(ζ)`. -/
  valuation_prime_lt_one : O.valuation (p : Ω) < 1
  /-- The point reduces into a chart: its first coordinate has the largest valuation. -/
  isIntegral : ξ.IsIntegral O

end Point

/-! ### The integral model and the symmetries at a prime -/

variable (p : ℕ) [Fact p.Prime]

variable (T) in
/-- The deck maps with component `1` at all primes other than `p`: the Galois group of the tower
over the levels prime to `p`. At a split prime it contains the inertia groups of all integral points
(`SplitPrime.isEtaleTower` with `IsEtaleTower.hasInertiaIn`). -/
def inertiaGroup : Subgroup T.Symmetry where
  carrier := {κ ∈ T.deckGroup | κ.away p = 1}
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by simp [h.2, h'.2]⟩
  one_mem' := ⟨one_mem _, map_one _⟩
  inv_mem' h := ⟨inv_mem h.1, by simp [h.2]⟩

variable {p} (v : PadicPlace p)

/-! ### Split frames -/

variable (T) in
/-- A split frame at `v`: a split form, that is, a Chevalley lattice with a minuscule
cocharacter `μ` that has `D.dim` roots of degree `-1`, and an isomorphism of `𝔤 ⊗ ℤ_p` with it that
carries the base point to `i μ`. The prime `p` must be large, and `ζ` must lie in `ℚ_p`. The frame
lets the components at `p` of symmetries act on the vertices of the building of the split group. -/
structure SplitFrame extends MinusculeChevalleyLattice n D.dim where
  /-- The frame matrix: the matrix of the isomorphism from `𝔤 ⊗ ℤ_p` to the split form. -/
  splitIso : GL (Fin n) ℤ_[p]
  /-- The prime `p` exceeds `characteristicBound` of the split form. -/
  isLargeCharacteristic : toMinusculeChevalleyLattice.IsLargeCharacteristic ℤ_[p]
  /-- The frame matrix commutes with the brackets. -/
  isHom : D.IsHom toLieLattice splitIso.1
  /-- The frame takes the Hodge cocharacter `-i y` of the base point `y` to `μ`. -/
  mulVec_hodgeCocharacter : (splitIso.rationalize.map v.ofPadic).1 *ᵥ hodgeCocharacter
    D.base = toMinusculeChevalleyLattice.coweight ℂ μ
  /-- The algebraic integer `ζ` over which the tower is defined lies in `ℚ_p`, embedded by `v`. -/
  ζ_mem : T.ζ ∈ v.ofPadic.range

namespace SplitFrame

variable {v} (e : T.SplitFrame v)

omit [T.IsCanonical] in
include e in
/-- If there is a split frame at `v`, the field of definition lies in `ℚ_p`, as `ζ` does. -/
theorem mem_range_ofPadic (a : ℚ⟮T.ζ⟯) : algebraMap _ ℂ a ∈ v.ofPadic.range :=
  (adjoin_simple_le_iff (K := v.ofPadic.toRatAlgHom.fieldRange)).2 e.ζ_mem a.2

/-- The `p`-adic matrix of a symmetry, written in the basis of the split form. -/
def localComponent : T.Symmetry →* GL (Fin n) ℚ_[p] :=
  (MulAut.conj e.splitIso.rationalize).toMonoidHom.comp (Symmetry.component p)

/-- The base vertex `o`: the coset of `1` modulo `G(ℤ_p)` (`padicIntegralGroup`), that is, the
standard lattice. -/
abbrev baseVertex : e.Vertex p := ↑(1 : GL (Fin n) ℚ_[p])

/-- The symmetries act on the vertices through their components at `p`. -/
instance : MulAction T.Symmetry (e.Vertex p) := .compHom _ e.localComponent

end SplitFrame

end HermitianDatum.CongruenceTower
