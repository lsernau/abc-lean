import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.CommAlg.IntegralExtension.DualBases
import Lib.Valuation.IntegralClosure.Basic
import Lib.Valuation.Place.Chevalley
import Lib.CommAlg.Affine.Nullstellensatz
import Lib.Field.Embedding
import Lib.Field.LinearDisjointness.RegularExtension
import Lib.Hermitian.IntegralModel.GaussPoint
import Lib.Padic.Place.Split

/-!
# Primes of good reduction and split primes

This file defines the properties of a large prime `p` on which reduction modulo `p` rests. `T` is a
canonical tower over a datum `D` (a Lie algebra `𝔤` of rank `n` over `ℤ` with a period point,
imitating an adjoint Shimura datum): the congruence covers of a projective model of `Γ\X`,
the *lowest model*, with coordinates `θ_i`. `Λ` is the valuation ring of a `p`-adic place `v` in its
field of definition. *Symmetries* of its ring of forms are Hecke maps times *deck maps*, which fix
the `θ_i`. A *point* `ξ` maps forms to a valued field, with norm `|ξ| = max |ξ θ_i|` and translates
`ξψ : F ↦ ξ(ψF)`. It is *integral* if it reduces off the boundary: `|ξ θ_b| = |ξ|` for a *boundary
coordinate* `θ_b`, a cusp form whose powers multiply the forms of the lowest level into polynomials
in `θ`.

At a prime of good reduction (`GoodReduction`, defined in `SmoothModel`) translates of integral
points are integral.
`SplitPrime` concerns the base point of `D`. It has a split torus over `ℤ_p` and symmetries that are
`ν(p)` up to a unit, for each cocharacter `ν`, as for a CM point at a split prime; and a polynomial
of low degree in `θ` over `Λ` vanishes modulo `v` at the generic point of a chart if it does so at
the images in the chart of the base point under the *test maps*. Existence is proved in
`GoodPrimes.Main` for small towers (`IsSmall`); the files on Frobenius and displays
assume these structures.
-/

open Matrix Pointwise
open scoped IntermediateField

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] (v : PadicPlace p)

variable (T) in
/-- The group `G` contains inertia at every integral point `ξ` over the place `v`: the deck maps
that move `ξ` as an element of the inertia group of its field does. For a closed normal subgroup `G`
of the deck group this says that the level of the tower cut out by `G` is unramified over the
interior of the integral model. -/
def HasInertiaIn (G : Subgroup T.Symmetry) : Prop :=
  ∀ ⦃Ω : Type⦄ [Field Ω] ⦃O : ValuationSubring Ω⦄ ⦃ξ : T.Point Ω⦄, ξ.IsIntegralOver v O →
    ∀ ⦃τ κ⦄, τ ∈ O.inertia (Ω ≃+* Ω) → κ ∈ T.deckGroup → ξ.IsMarking τ κ → κ ∈ G

variable {v} in
/-- At a place of good reduction, the Hecke map of a rational element of denominator less than `p`
has the lowest level at `p`. -/
theorem GoodReduction.hecke_mem_integralGroup [r : T.GoodReduction v] {B : ℕ} (large : B < p)
    {g : D.rationalGroup} (small : g.1 ∈ D.autDenLE B) :
    Symmetry.hecke T g ∈ T.integralGroup p := by
  have unit : ‖(B.factorial : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 (Nat.Prime.coprime_factorial_of_lt Fact.out large)
  refine Symmetry.mem_integralGroup_of_norm_le_one r.not_dvd_level fun i j ↦ ?_
  simpa [Symmetry.component_hecke g p, unit] using
    Matrix.den_dvd_iff_forall_padic_norm_le_one.1 (isHecke_factorial small).den_dvd p i j

variable {v} in
/-- **Hecke translates of integral points are integral.** At a place `v` of good reduction let the
point `ξ` lie over `v` and reduce off the boundary. Then so does its translate `ξψ` by every
symmetry. -/
theorem Point.IsIntegralOver.translate {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {ξ : T.Point Ω}
    [r : T.GoodReduction v] (h : ξ.IsIntegralOver v O) (ψ) :
    (ξ.translate ψ).IsIntegralOver v O where
  -- Symmetries fix the base ring.
  algebraMap_mem a := by simpa [ψ.smul_baseRing] using h.algebraMap_mem a
  valuation_prime_lt_one := h.valuation_prime_lt_one
  isIntegral := r.isIntegral_translate h ψ

variable (T) in
/-- A split prime: a prime of good reduction with three further data. The first is a splitting of
`𝔤 ⊗ ℤ_p` that takes the Hodge cocharacter of the base point to a cocharacter `μ` of
the split torus (`SplitFrame`). The second is a set of symmetries, the test maps, such that a
polynomial of low degree in the coordinates, over `T.baseRing v`, vanishes modulo `v` at the generic
point of a chart if it does so at their images of the base point that lie in the chart. The
third is, for each cocharacter `ν`, a symmetry that is `ν(p)` up to a unit at `p`, and integral and
`1` modulo `T.M` at the other primes; the one for `μ` fixes the base point. It imitates a CM point
with its Hecke images, a prime that splits completely in a field of definition, and the norms of a
generator of that prime. -/
structure SplitPrime [T.GoodReduction v] extends T.SplitFrame v where
  /-- The test maps; the translates of the base point by them are the *test points*. -/
  testMaps : Set T.Symmetry
  /-- The base point is a test point. -/
  one_mem_test : 1 ∈ testMaps
  /-- The matrices of the test maps at `p` are integral and `1` modulo `T.M`. -/
  mem_integralGroup_of_mem_test : ∀ ψ ∈ testMaps, ψ ∈ T.integralGroup p
  /-- The ratios of the coordinates of the test points lie in `ℤ_p`. -/
  hasRatiosIn : ∀ ψ ∈ testMaps,
    HasRatiosIn v.padicInt fun i ↦ T.basePoint.translate ψ (T.coord i)
  /-- The Hilbert bound `r`, a bound for the growth of the Hilbert function of the lowest model. -/
  hilbertBound : ℕ
  /-- Any `r c ^ dim` or more invariant forms of degree `(dim + 1) c`, for `c ≠ 0`, are linearly
  dependent. -/
  not_linearIndependent : ∀ {ι : Type} [Fintype ι] {c : ℕ} {F : ι → T.formRing}, c ≠ 0 →
    (∀ i, IsHomogeneous ((D.dim + 1) * c) (F i)) → (∀ i, ∀ κ ∈ T.deckGroup, κ • F i = F i) →
      hilbertBound * c ^ D.dim ≤ Fintype.card ι → ¬ LinearIndependent ℚ⟮T.ζ⟯ F
  /-- A polynomial that vanishes modulo `v` at all test points of a chart does so at its generic
  point, up to the degree needed in `Frobenius.Congruence` (see `testExponent` there). -/
  valuation_lt_of_forall_test : ∀ {O} {J : T.WronskianChart} {P : MvPolynomial _ (T.baseRing v)},
    T.IsGaussPlace v O →
      P.totalDegree ≤ D.dim * (hilbertBound * (n * (2 * (D.dim * T.weight) + 1) + 2)) →
      (∀ ψ ∈ testMaps, ∀ η, (T.basePoint.translate ψ).IsMultiple η → η (T.coord (J 0)) = 1 →
        v.ring.valuation (η (P.aeval T.coord)) < 1) →
      O.valuation (J.ξ (P.aeval T.coord)) < 1
  /-- The torus Hecke map for the cocharacter `ν`. -/
  torusHecke : (Fin rank → ℤ) → T.Symmetry
  /-- At `p`, in the frame, the map for `ν` is `ν(p)` times a `ℤ_p`-point of the centraliser of
  `μ`. -/
  inv_mul_localComponent_mem : ∀ ν, (toMinusculeChevalleyLattice.cocharacterAtPrime p ν)⁻¹ *
    toSplitFrame.localComponent (torusHecke ν) ∈ toMinusculeChevalleyLattice.padicIntegralLevi p
  /-- The torus Hecke maps, and their conjugates by the test maps, are integral
  and `1` modulo `T.M` (the lowest level) at each prime other than `p`. -/
  conj_mem : ∀ ν, ∀ ψ ∈ testMaps, ψ⁻¹ * torusHecke ν * ψ ∈ T.integralAwayGroup p
  /-- The map for `μ`, the reflex norm of a generator of the prime, fixes the base point with a
  factor of automorphy `p ^ N` times a unit, for `N` the dimension. So it multiplies the values of
  the forms of degree `j`, which have the weight `k j`, by `c ^ j` with `|c| = |p| ^ (N k)`. -/
  exists_basePoint_smul_eq : ∃ c : ℂ, v.ring.valuation c = v.ring.valuation p ^ (D.dim * T.weight) ∧
    ∀ (j : ℕ) F, IsHomogeneous j F → T.basePoint (torusHecke μ • F) = c ^ j * T.basePoint F

/-- At a split prime the base point reduces off the boundary, as the ratios of its coordinates are
integral. -/
theorem SplitPrime.isIntegralOver_basePoint [T.GoodReduction v] (e : T.SplitPrime v) :
    T.basePoint.IsIntegralOver v v.ring := by
  -- The base point is a test point, so the ratios of its coordinates lie in `ℤ_p`.
  have ratios : HasRatiosIn v.padicInt (T.θ D.basePoint) := fun i j ↦ by
    simpa [basePoint, Point.ofCone_coord] using e.hasRatiosIn 1 e.one_mem_test i j
  exact Point.isIntegralOver_ofCone (ratios.mono Set.inter_subset_left)

end HermitianDatum.CongruenceTower
