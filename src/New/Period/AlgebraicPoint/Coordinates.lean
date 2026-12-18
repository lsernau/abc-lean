import New.Shimura.CanonicalTower.Graph
import New.Shimura.CanonicalTower.Small
import New.Shimura.GaloisOrbit.Descent
import Lib.NumberField.Discriminant.SmallField
import Lib.Field.Automorphism.GenericPoint
import Lib.Hermitian.Slice.SpecialPoint
import New.Period.Defs

/-!
# The coordinates of an algebraic point

The folder `AlgebraicPoint` collects the facts on one algebraic point `y` of a Shimura variety that
the bound for Galois orbits (`New.Period.Main`) needs. Read, in this order: this file; `Height`,
with the main theorem that, in an effective tower (`IsEffective`: bounded sizes and degrees,
Szpiro's bound), `y` has height polynomial in its degree unless it lies on a weakly special
subdomain of positive dimension and small denominator; `SplittingExtension`, which makes the Lie
algebra quasi-split at all primes by an extension of scalars; `InnerMarking` and `Continuity`, which
show that Galois acts on the level structures at `y` by inner automorphisms and, in a small
quasi-split tower (`IsSmall`), continuously.

Here `T` is a tower of models of the congruence quotients of a hermitian domain (`New.Period.Defs`),
and `T.baseModel.θ y` is the vector of projective coordinates `θ_i(y)` at the lowest level, indexed
by `T.baseModel.κ`. Main result of this file (`DegreeHeightLE.hasRatiosIn_smallPolyRoots`): the
ratios `θ_i(y) / θ_j(y)` are roots of integer polynomials whose degree and logarithmic height are
polynomial in the degree and height of `y`. The reason is that each ratio has height at most that of
`y`. `Display.HasReductionAt` uses this to bound the numbers that must lie in `ℤ_p` for `y` to have
good reduction over `𝔽_p`, so that small such primes `p` exist.

## Glossary

* `HasRatiosIn S v`: all ratios `v_i / v_j` lie in the set `S`.
* `y` is *defined over* the number field `k` (`IsDefinedOver`): `k` contains the ratios of the
  coordinates of `y` and `ζ`, an algebraic integer that generates the field of definition of `T`.
* `DegreeHeightLE k y B`: `y` is defined over `k`, and both `[k : ℚ]` and the absolute logarithmic
  height of `θ(y)` are at most `B`.
* *scale* (`GrowthScale`): a sequence of bounds `τ s` with a sequence `τ.dim s` of exponents, such
  that `τ s ^ τ.dim s ≤ τ (s + 1)`. So "at most `τ (s + 10)`" stands for "polynomial in `τ s`".
* *small root* (`Size.smallPolyRoots g ∅`): a root of a nonzero integer polynomial of degree at most
  `g` and `ℓ¹`-norm at most `2 ^ g`. The empty set says that no further constants are allowed.
-/

open Matrix NumberField

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

/-- The absolute logarithmic height of an affine coordinate `θ_i / θ_j` of a point over `k` is at
most the height of the point. -/
theorem IsDefinedOver.absLogHeight₁_div_le (hy : T.IsDefinedOver k y) (i j : T.baseModel.κ) :
    absLogHeight₁ (⟨_, hy.hasRatiosIn i j⟩ : k) ≤ absLogHeight (T.baseModel.θ y) :=
  have := hy.finiteDimensional
  (absLogHeight₁_coe k _).ge.trans (hy.hasRatiosIn.absLogHeight₁_div_le i j)

open Size in
/-- **Coordinates are small roots.** Let `y` be defined over `k`, with `[k : ℚ]` and the height of
`y` at most the term `τ s` of a scale. Then each ratio `θ_i(y) / θ_j(y)` is a root of a nonzero
integer polynomial of degree at most `τ (s + 2)` and `ℓ¹`-norm at most `2 ^ τ (s + 2)`: for
`B = τ s` there is a polynomial of degree at most `B` and norm at most `2 ^ (4 B²)`. -/
theorem DegreeHeightLE.hasRatiosIn_smallPolyRoots (hy : T.DegreeHeightLE k y (τ s)) :
    HasRatiosIn (smallPolyRoots (τ (s + 2)) ∅) (T.baseModel.θ y) := fun i j => by
  have := hy.finiteDimensional
  let a : k := ⟨_, hy.hasRatiosIn i j⟩
  have height_le : absLogHeight₁ a ≤ τ s := (hy.absLogHeight₁_div_le i j).trans hy.height_le
  have root : a ∈ smallPolyRoots (τ (s + 2)) ∅ :=
    mem_smallPolyRoots_empty_of_absLogHeight₁_le hy.finrank_le height_le
  exact algebraMap_mem_smallPolyRoots (c := a) root

/-- For a point `y` defined over `k` and any scale `τ`, the degree of `k` and the height of `y` are
at most `τ s` for all large `s`. -/
theorem IsDefinedOver.eventually_degreeHeightLE_size (hy : T.IsDefinedOver k y) (τ : GrowthScale) :
    ∀ᶠ s in Filter.atTop, T.DegreeHeightLE k y (τ s) := by
  filter_upwards [τ.eventually_le (Module.finrank ℚ k),
    τ.eventually_le (absLogHeight (T.baseModel.θ y))] with s finrank_le height_le
  exact { hy with finrank_le := mod_cast finrank_le, height_le }

end HermitianDatum.CongruenceTower


