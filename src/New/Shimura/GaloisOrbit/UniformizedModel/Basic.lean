import Lib.Projective.Cone.Uniformization
import Lib.Definable.SmallSet
import Lib.Height.Ratio
import Lib.NumberField.Discriminant.Basic
import Lib.Elimination.Integral.Growth
import Lib.Valuation.ZariskiRiemann.Chart

/-!
# Uniformised models and their covers

The folder `GaloisOrbit` proves step 15, "Dichotomy", of the overview and prepares step 16, "Large
orbits": the complexity of the least special subvariety through a point of a Shimura variety is at
most polynomial in the degree of the point, as the discriminant of a CM point is by Brauer–Siegel.
The point and a conjugate are deformed together in an algebraic family. Either the monodromy of
some degeneration imitates the Galois group of the point (a *Galois degeneration*), or the primes
that ramify in its field have a mass (about `∑ log p`) of at most `ε h + C`, for `h` its height, and
an inequality of Szpiro type (`HasSzpiroBound`) bounds `h`; this main theorem is in `Families.Main`.
In the first case the point lies on a weakly special subvariety of small complexity, along which an
induction descends.
Read `UniformizedModel`, `Families`, `Isolated`, `Descent`, `SmallSlice`; `New.Period.Main` treats
small height and runs the induction. The bound for torsion points over CM fields (`CMTorsion`,
`Theorems.torsion_conjecture_cm`) uses of this folder only the dichotomy,
`Families.SubHodgeStructure` and the covers of `UniformizedModel.Division`, on Siegel space; for it
the terms below from *family through a pair* to *Galois degeneration*, with *Hodge variation*, are
enough.

The argument is the same for pure and mixed Shimura varieties and for Siegel space. So it is run on
any connected space `Pt` that covers its quotient by a free action of a group `Γ`, with a map `θ`
that embeds the quotient in projective space. The image must be closed in the complement of a
boundary that is cut out by monomials, and stable under `Aut (ℂ / ℚ(ζ))`, `ζ` an algebraic integer.
The simplest example is the upper half-plane over a modular curve `Y(m)`, with the cusps as
boundary. Level structures such as `Y(2 m) → Y(m)` are given by their coordinate functions
(`Cover`). In `UniformizedModel` this file is followed by `Value`, `DiscLifting`, `Covers`, `Tower`
and `Division`.

## Terms

The words of this file:

* *Uniformised model* (`UniformizedModel`): as above. Its *boundary* is the common zero set of
  finitely many monomials in the coordinates.
* *Size `b`* of an integer polynomial (`PolySizeLE`): degree at most `b`, `ℓ¹`-norm at most `2 ^ b`.
  The size of a model (`HasEquationsOfSize`) bounds that of its equations. The size of a cover
  (`Cover.size`) bounds the number of points in a fibre and the growth of its coordinates.
* *Conjugate points* (`IsConjugate`): an automorphism `σ` of `ℂ` fixes `ζ` and takes the image of
  one point to that of the other.
* *Place*: a valuation ring of `ℂ`. A point *reduces off the boundary* there (`IsOffZeroLocus`) if
  the variables of some boundary monomial have the largest absolute value among its coordinates.
  On `Y(2)`, with `λ = θ₁ / θ₀`, this says that `λ` and `1 - λ` are units.
* *Cover*, *twists* (`Cover`): coordinates on a finite cover, and the self-maps of their index set
  that give the points of a fibre.

The words of the later files, each explained again where it is defined:

* *Small*: at most `σ (s + c)`, with `c` fixed, for data at most `σ s`. Here `σ` is a fast growing
  sequence of bounds (`GrowthScale`), in which one step of the index `s` allows a power:
  `σ s ^ σ.dim s ≤ σ (s + 1)`. In this file and the next, `σ` is an automorphism of `ℂ` instead.
* *Marking* (`CongruenceTower.Marking`): on a pure Shimura variety with Lie algebra `𝔤` over `ℤ`,
  the automorphism of `𝔤 ⊗ ℤ̂` by which an automorphism of `ℂ` moves level structures.
* *Level covers* (`HasLevelCovers`): covers of size polynomial in `2 ^ j` on which conjugate points
  have the same level structure modulo `2 ^ j`.
* *Family through a pair* (`FamilyThroughPair`): an algebraic family of pairs of points, on a
  covering of its base off a discriminant, that contains the given pair.
* *Branch* (`Degeneration.branch`): a lift to the family, on the upper half-plane, of a punctured
  disc in the base. The inherited field `FamilyThroughPair.branch` is another thing, the map from
  the family to the variety that it covers.
* *Degeneration* (`Degeneration`): a branch along which the two points meet off the boundary, or on
  it; in the second case the first point has no limit in the quotient.
* *Partner* (`Degeneration.partner`): the translate of the second point with the limit of the first,
  or the first itself if it has no limit.
* *Monodromy quotients* (`Degeneration.monodromyQuotient`): the elements of `Γ` that compare the
  monodromies of the first point and its partner, up to turns around the puncture.
* *Level lattice* (`LevelLattice`, in `Families.MonodromyCongruence`): a lattice with an action `φ`
  of `Γ` and a relation `IsConjugateMod r`, conjugate with the same level structure modulo `r`.
  Sizes of matrices are read in the bases from a group `frames`.
* *Galois span* (`galoisSpan`): the rational span of the Galois group of a point on level
  structures.
* *Galois degeneration* (`HasGaloisDegeneration`): a degeneration whose monodromy
  quotients lie in the Galois span of the first point and have a span with small generators.
* *Monomial curve* (`weightedSMul`): the curve `q ↦ (q ^ b i * y i)` in the base, with small
  exponents `b` and generic parameters `y`. The proof of the dichotomy counts the branches above
  such curves, in the form of Puiseux expansions (`IsPuiseuxBranch`), also called branches. A
  *twist* of an expansion (`LaurentSeries.twist`) is unrelated to the twists of a cover.
* *Degenerate places* (`IsDegenerateAt`): those whose inertia group takes the first point of a
  pair to the second. For a pair `(p, p)` one counts those at which `p` meets the boundary.
* *Mass* (`OutsideFewPlaces`) of a set of `p`-adic places: all places above `p` have mass `log p`,
  and those above a prime `𝔭` of a number field `k` have the share `e f / [k : ℚ]` of it.
* *Gluing conjugates* (`GluesConjugates`): a Puiseux expansion along which the two points meet as
  they do modulo a degenerate place.
* *Hodge variation* (`HodgeVariation`): a `Γ`-lattice with level structures, Hodge operators and
  Hodge metrics.
* *Large Galois orbits* (`Model.SizeLE.complexity_le`): the complexity of the least special
  subvariety through a point is polynomial in the degree of the point.
* *Isolated* (`IsIsolatedBySubalgebra`): determined by a subalgebra that it normalises.
* *Small slice* (`HasSmallSlice`): of a point `y ∈ 𝔤_ℝ`, the slice `X ∩ (y + U_ℝ)` of an ideal `U`
  of its Mumford–Tate algebra that has bounded denominator and is not central.
-/

open MvPolynomial Filter Set Topology

noncomputable section

/-- A connected space `Pt` with a free action of a group `Γ` and an embedding `θ` of the quotient in
projective space, whose image has a boundary that is cut out by monomials and is stable under
`Aut (ℂ / ℚ(ζ))`. The example is a Shimura variety `Γ\X` in a Baily–Borel embedding, with `Pt = X`.
The structure retains what the lower bound for Galois orbits uses. -/
structure UniformizedModel (Pt : Type) [TopologicalSpace Pt] where
  [connected : ConnectedSpace Pt]
  /-- The index set of the coordinates. -/
  κ : Type
  [fintype : Fintype κ]
  /-- The homogeneous coordinates of the image of a point. -/
  θ : Pt → κ → ℂ
  /-- The monomials, given by their sets of variables, whose common zero set is the boundary. For
  `Y(2)`, on the line `θ₀ = θ₁ + θ₂`, the one monomial `θ₀ θ₁ θ₂` cuts out the three cusps. -/
  boundary : Set (Finset κ)
  /-- The group of the covering. -/
  Γ : Type
  [deck : Group Γ]
  [action : MulAction Γ Pt]
  /-- An algebraic integer that generates the field of definition. -/
  ζ : ℂ
  /-- The space covers its quotient by `Γ`, which `θ` maps homeomorphically onto the image. -/
  isUniformization : IsUniformization Γ θ
  /-- The image lies off the boundary, which is where all the monomials vanish, and is closed off
  it. -/
  isBoundary : IsBoundary θ univ boundary
  isIntegral_ζ : IsIntegral ℤ ζ
  /-- The image is stable under the automorphisms of `ℂ` that fix `ζ`. -/
  exists_proportional : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x, ∃ x', Proportional (σ ∘ θ x) (θ x')

attribute [instance] UniformizedModel.fintype UniformizedModel.deck UniformizedModel.action

namespace UniformizedModel

variable {Pt : Type} [TopologicalSpace Pt] (M : UniformizedModel Pt)

@[fun_prop] theorem continuous_θ : Continuous M.θ := M.isUniformization.continuous_θ

theorem ne_zero (x : Pt) : M.θ x ≠ 0 := M.isUniformization.ne_zero x

theorem isOffZeroLocus (x : Pt) : IsOffZeroLocus M.boundary (M.θ x) :=
  M.isBoundary.isOffZeroLocus x trivial

/-- The cone over the image is closed off the boundary. -/
theorem mem_coneOver_of_mem_closure {v} (interior : IsOffZeroLocus M.boundary v)
    (mem : v ∈ closure (coneOver M.θ univ)) : v ∈ coneOver M.θ univ :=
  (M.isBoundary.isSemiproperAt v interior).mem_coneOver_of_mem_closure
    M.continuous_θ.continuousOn (fun x _ ↦ M.ne_zero x) mem

instance : ContinuousConstSMul M.Γ Pt :=
  ⟨M.isUniformization.isQuotientCoveringMap.continuous_const_smul⟩

/-- The group acts freely. -/
instance : IsCancelSMul M.Γ Pt := M.isUniformization.isQuotientCoveringMap.isCancelSMul

/-- The affine coordinates `θ_i / θ_{i₀}` of the image of `x` in the chart `θ_{i₀} ≠ 0` (all zero
off the chart). -/
def ratio (i₀ : M.κ) (x : Pt) (i : M.κ) : ℂ := M.θ x i / M.θ x i₀

/-- The automorphism `σ` of `ℂ` fixes `ζ` and takes the image of `x` in projective space to that of
`x'`. -/
structure IsConjugate (σ : ℂ ≃+* ℂ) (x x' : Pt) : Prop where
  map_ζ : σ M.ζ = M.ζ
  proportional : Proportional (σ ∘ M.θ x) (M.θ x')

/-- The model has equations of size `b`: the cone over the image is given by equations and
inequations `F(a, X)`, for integer polynomials `F` of degree at most `b` and `ℓ¹`-norm at most
`2 ^ b` and roots `a` of such polynomials. Also `b` bounds the number of coordinates and the size of
an equation for `ζ`. -/
structure HasEquationsOfSize (b : ℕ) : Prop where
  card_le : Fintype.card M.κ ≤ b
  /-- `ζ` is a root of a nonzero integer polynomial of size `b`. -/
  ζ_mem_smallPolyRoots : M.ζ ∈ Size.smallPolyRoots b ∅
  isSmallConstructible : Size.IsSmallConstructible b (coneOver M.θ Set.univ)

/-- A finite cover of the model, given by coordinates: in each chart, finitely many continuous
functions on `Pt` that are integral over the affine coordinates. Galois conjugation moves their
values by a set of self-maps of the index set, the *twists*, which number the points of a fibre, and
these points are distinct modulo the places prime to `N`, off the boundary. It imitates a cover that
is finite étale over `ℤ[ζ, 1 / N]`. No group structure is asked of the twists; they are finitely
many, as the index set is finite. That each `γ ∈ Γ` acts by one twist and that the cover is
unramified is shown in `Value`.

The smallest example is the squaring map of `𝔾_m`. Let `Γ = ℤ` translate `Pt = ℂ`, with
`θ u = (1, t)` for `t = exp (2 π i u)` and the boundary monomial `θ₀ θ₁`. In the chart `θ₀ ≠ 0` the
two values are `± exp (π i u)`, the square roots of `t`; the twists are the identity and the swap,
and `N = 2`, as the values differ by `2 √t`.

For `Y(2 m) → Y(m)`, with `ζ` a root of unity of order `2 m`, take in each chart integral generators
`f` of the functions on the cover. The indices are the pairs `(f, δ)`, for `δ` in the deck group,
the values are the `f (δ x)`, and the twists are the maps `(f, δ) ↦ (f, δ γ)`. The integer `N` is
divisible by the primes of bad reduction. -/
structure Cover where
  /-- The index set of the coordinates. -/
  Index : Type
  [finite : Finite Index]
  /-- The values of the coordinates at `x`, in the chart `θ_{i₀} ≠ 0`. They are defined for all `x`,
  but continuity and integrality are asked only on that chart. -/
  value (i₀ : M.κ) (x : Pt) : Index → ℂ
  /-- The points of the cover above `x` have the coordinates `value i₀ x ∘ π` for the twists `π`. -/
  twists : Set (Index → Index)
  id_mem : id ∈ twists
  /-- If `σ` takes `x` to `x'` on the model, it takes the values at `x` to a twist of those at `x'`.
  -/
  exists_map_value {σ x x'} : M.IsConjugate σ x x' →
    ∃ π ∈ twists, ∀ i₀ a, σ (value i₀ x a) = value i₀ x' (π a)
  /-- The coordinates of the chart `i₀` are continuous on that chart. -/
  continuousAt_value {i₀ x} : M.θ x i₀ ≠ 0 → ∀ a, ContinuousAt (value i₀ · a) x
  /-- A number `d` that bounds the number of points in a fibre and the growth of the values. -/
  size : ℕ
  ncard_twists_le : twists.ncard ≤ size
  /-- The values are integral over `ℤ[t]`, for `t` the affine coordinates, and of absolute value at
  most `2 ^ d max (1, ‖t‖) ^ d` under every specialisation to `ℂ`. -/
  isIntegralOfGrowth_value {i₀ x} : M.θ x i₀ ≠ 0 → ∀ a,
    Size.IsIntegralOfGrowth size size (M.ratio i₀ x) (value i₀ x a)
  /-- A positive integer divisible by the primes at which points of a fibre may meet. -/
  N : ℕ+
  /-- At a place prime to `N` at which `x` reduces off the boundary, different twists give
  incongruent values. -/
  separated {i₀ x} {O : ValuationSubring ℂ} {π π'} : M.θ x i₀ ≠ 0 →
    IsOffZeroLocus M.boundary (M.θ x) O → O.valuation (N : ℕ) = 1 → π ∈ twists → π' ∈ twists →
    (∀ a, O.valuation (value i₀ x (π a) - value i₀ x (π' a)) < 1) → π = π'

attribute [instance] Cover.finite

namespace Cover

variable {M} (Λ : M.Cover)

/-- The size of a cover is positive, because the identity is a twist. -/
theorem size_pos : 0 < Λ.size :=
  ((ncard_pos (toFinite _)).2 ⟨_, Λ.id_mem⟩).trans_le Λ.ncard_twists_le

/-- The group of the cover: the elements of `Γ` under which all its coordinates are invariant. -/
def group : Subgroup M.Γ where
  carrier := {γ | ∀ i₀ x a, Λ.value i₀ (γ • x) a = Λ.value i₀ x a}
  mul_mem' hγ hδ i₀ x a := by rw [mul_smul, hγ, hδ]
  one_mem' i₀ x a := by rw [one_smul]
  inv_mem' hγ i₀ x a := by rw [← hγ, smul_inv_smul]

/-- The automorphism `σ` takes `x` to `x'` on the model, and the values of the coordinates of the
cover at `x` to those at `x'`. -/
structure IsConjugate (σ : ℂ ≃+* ℂ) (x x' : Pt) : Prop extends M.IsConjugate σ x x' where
  map_value (i₀ a) : σ (Λ.value i₀ x a) = Λ.value i₀ x' a

end Cover

end UniformizedModel

/-! ### An inequality of Szpiro type -/

open NumberField

variable {Pt κ : Type} {θ : Pt → κ → ℂ} {b d : ℕ}

variable (θ b) in
/-- An inequality of Szpiro type for the points `θ p` of projective space: one that is defined over
a number field `k` has height at most `b` times the error term `degreeDiscrError k b`, that is
`(1 + log n) ^ b + log |D| / n` for the degree `n` and the discriminant `D` of `k`. This is the
arithmetic hypothesis of the dichotomy. No conductor occurs, because it is applied at a deep level,
where the variety is of general type even without its boundary. On `Y(m)` an elliptic curve over `F`
gives a point over `k = F(E[m])`, and the conductor bounds the ramification of `k / F` away
from `m`; so this is a bound of Szpiro type, uniform in `F`, with a large factor in place of
`6 + ε`. `CanonicalTower.Szpiro` proves it in the pure case. -/
def HasSzpiroBound : Prop :=
  ∀ (k : IntermediateField ℚ ℂ) [NumberField k] p,
    HasRatiosIn k (θ p) → absLogHeight (θ p) ≤ b * degreeDiscrError k b

theorem HasSzpiroBound.mono (h : HasSzpiroBound θ b) (le : b ≤ d) : HasSzpiroBound θ d :=
  fun k _ p hp ↦ (h k p hp).trans (mul_degreeDiscrError_mono le le)
