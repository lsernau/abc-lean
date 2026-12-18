import Lib.BDivisor.Arc
import Lib.BDivisor.Model
import Lib.Combinatorics.TranslationNumber
import Lib.Complex.Multivalued.Model
import Lib.Valuation.Divisorial.BranchGerm

/-!
# Ordered monodromy: monodromy with translation numbers

This is the first file of the folder `MilnorWood`. On a hyperbolic punctured curve the Euler number
of a flat circle bundle is at most the degree of the log canonical class (Milnor–Wood). The folder
proves an analogue in every dimension: if the covers that the bundle defines are generically large
(`IsGenericallyLarge`), then the log canonical class minus the Euler class `ψ` is pseudo-effective,
over suitable constants `k ⊆ ℂ` (`Pseudoeffective`, the main file). For a family of pointed curves
`ψ` is the cotangent line, whose height Vojta's inequality can then bound. After this file one reads
`CumulativeMass`, `Connection`, `PoleOrder`, `Curve` (the inequality on a curve), `Limit` and
`Variety` (its form for divisors), then `AlgebraicTower`, `BDivisor.SeshadriTower`,
`MeromorphicLevels`, `CliffordSeveri` (an upper bound for sections on finite covers), `Halving` (a
lower bound) and `Pseudoeffective`.

This file defines the first hypothesis of the main theorem, `OrderedMonodromy M ψ Δ`, which is what
is kept of the circle bundle. Let `K / k` be a function field, `k ⊆ ℂ`, and `ψ` a *b-divisor*, a
`ℚ`-divisor on all models at once, with a coefficient `ψ v` at each real valuation `v`; for
`ψ = div f` and `v = exp (-ord)` it is `ord f`. Let `ρ` map the fundamental group of an affine model
of `K` to a group `G` that behaves like a group of lifted circle homeomorphisms. A Zariski
dense *arc*, a germ of curve with a parameter `s → 0`, gives a valuation `v = exp (-ord_s)` and a
loop `|s| = ε`, with monodromy `g ∈ G`. We ask that `g` have the translation number `ψ v`, and that
`g = 1` unless the valuation ring lies in a set `Δ`, the boundary in the base `K`. We also ask that
`G` be residually finite, so that sections can be counted on finite covers;
`AlgebraicTower` builds their function fields.
-/

open FunctionField CartierBDivisor meromorphicGerms
open scoped Cardinal

variable {k K σ : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype σ]
  {ξ : σ → K} {M : EtaleModel k ξ} {ψ : CartierBDivisor k K} {Δ : Set (ValuationSubring K)}

variable (M ψ Δ) in
/-- An *ordered monodromy* on a model, with Euler class `ψ` and boundary `Δ`: a homomorphism from
the fundamental group to a countable, residually finite group `G` with points `φ g ∈ ℝ` such that
`⌊φ g - φ g'⌋` is invariant under left translation, whose loops turn at the rates given by the
b-divisor `ψ` and are trivial off the set `Δ` of valuation rings. The model `M` is an affine
variety, finite étale over the complement of a hypersurface in `𝔸^σ`. The parent `M.Cover` is a
universal cover of its complex points, with the space `A.Y`, the fundamental group `A.group` and the
projection `A.branch`, written simply `A`.

The notion imitates the monodromy of a flat circle bundle, lifted to the line. There `G` acts on `ℝ`
by increasing maps that commute with `t ↦ t + 1`, and `φ g = g • 0`; the action keeps
`⌊φ g - φ g'⌋`, the number of full turns from `φ g'` to `φ g`, and with it the cyclic order of the
`φ g` modulo one. An element `g` has the *translation number* `r` (`HasTranslationNumber`) if
`φ (gⁿ) - n r` is bounded.

Take `K = k(x)`, the model `x ≠ 0` and `G = π₁ = ℤ`, acting by the shifts `t ↦ t + n r` for a
rational `r`. Then `φ n = n r`, and `1` has the translation number `r`. The arc `x = s` has the
monodromy `1 ∈ ℤ` and the arc `x = 1 / s` has `-1`. So `ψ = r div x`, with the coefficients `r` at
`0` and `-r` at `∞`, and `Δ` consists of these two points. In the application
(`PointedCurve.Monodromy.Main`), `ψ` is the logarithm of the least radius of a pointed curve
over `K`, and `Δ` is where its normal form is not good (`PointedCurve.IsGoodAt`): where the curve
degenerates, and also where `ψ ≠ 0`. -/
structure OrderedMonodromy extends M.Cover where
  /-- The group in which the monodromy lies. Its finite quotients give a tower of finite coverings
  of the model, whose function fields are constructed in `MilnorWood.AlgebraicTower`. -/
  G : Type
  [instGroup : Group G]
  [residuallyFinite : Group.ResiduallyFinite G]
  [countable : Countable G]
  /-- The monodromy homomorphism. -/
  ρ : toCover.group →* G
  /-- The orbit on the line, `φ` in the comments: points `φ g ∈ ℝ` with `⌊φ g - φ g'⌋` left
  invariant. -/
  line : CircleLiftOrbit G
  /-- Let `c` be a Zariski dense arc with the points `c.point s`, `s → 0`. Let `τ` lift it to the
  cover in the coordinate `ζ = log s`: for `re ζ` small `τ ζ` lies above `c.point (exp ζ)`, and
  `τ (ζ + 2πi) = h • τ ζ` (`IsArcLift`). So `g = ρ h` is the monodromy of a small turn of `s` around
  `0`. Then `g` has as translation number the coefficient of `ψ` at the valuation `exp (-order)` of
  `c`. And `g = 1` if the valuation ring of `c`, the ring `holomorphic.comap c.germ` of the
  functions with no pole along `c`, is not in `Δ`. So `Δ` contains the branch locus. -/
  localMonodromy ⦃c : ComplexPoint.Arc M.ring⦄ ⦃h : toCover.group⦄ ⦃τ : ℂ → toCover.Y⦄ :
    IsArcLift toCover c.point h τ → line.HasTranslationNumber (ρ h) (ψ c.valuation) ∧
      (holomorphic.comap c.germ ∉ Δ → ρ h = 1)

namespace OrderedMonodromy

attribute [instance] instGroup residuallyFinite countable

/-- As a function, `A` is the map `branch` from its covering space `A.Y` onto the complex points of
the model `M`. -/
instance : CoeFun (OrderedMonodromy M ψ Δ) fun A ↦ A.Y → M.Point := ⟨(·.branch)⟩

variable (A : OrderedMonodromy M ψ Δ)

/-- The pull-back. Let the ring of `M'` contain that of `M`, and let `F` lift the map `M' → M` to
the covers, equivariantly for `π`. Then `ρ ∘ π` has as Euler class the pull-back of `ψ`, and as
boundary the valuation rings whose restriction to `K` lies in `Δ`. -/
protected noncomputable abbrev comap {k' K' σ' : Type} [Field k'] [Algebra k' ℂ] [Field K']
    [Algebra k' K'] [Fintype σ'] {ξ' : σ' → K'} {M' : EtaleModel k' ξ'} {B : M'.Cover}
    [Algebra K K'] [Algebra k k'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K']
    [IsScalarTower k k' ℂ] (le : Set.MapsTo (algebraMap K K') M.ring M'.ring) {F : C(B.Y, A.Y)}
    {π : B.group →* A.group} (above : A ∘ F = ComplexPoint.restrict le ∘ B)
    (moves : ∀ h y, F (h • y) = π h • F y) :
    OrderedMonodromy M' (pullback k' K' ψ) {O | O.comap (algebraMap K K') ∈ Δ} where
  toCover := B
  G := A.G
  ρ := A.ρ.comp π
  line := A.line
  localMonodromy c h _ lift :=
    A.localMonodromy (c := c.map le) (lift.map F.continuous above (moves h))

/-- The same monodromy, with values in its image. -/
noncomputable abbrev rangeRestrict : OrderedMonodromy M ψ Δ where
  toCover := A.toCover
  G := A.ρ.range
  ρ := A.ρ.rangeRestrict
  line := ⟨(A.line ·), fun g i j ↦ A.line.floor_sub g i j⟩
  localMonodromy _ _ _ lift :=
    (A.localMonodromy lift).imp_right fun eq_one good ↦ Subtype.ext (eq_one good)

variable [Fact (ℵ₀ ≤ Algebra.trdeg k ℂ)]

/-- **The loop round a prime divisor.** Each prime divisor `O` is crossed by a transversal arc,
which has a lift and a loop `h`: the ring `O` consists of the functions without a pole along the
arc, and one of them has a simple zero. The infinite transcendence degree of `ℂ / k` provides a
generic point of the divisor. -/
theorem _root_.ComplexPoint.Cover.exists_isArcLift (B : M.Cover) {O : ValuationSubring K}
    (hO : IsDivisorial k O) :
    ∃ (c : ComplexPoint.Arc M.ring) (h : B.group) (τ : _), IsArcLift B c.point h τ ∧
      holomorphic.comap c.germ = O ∧ ∃ π, place.ord (c.germ π) = 1 := by
  -- A transversal germ `φ` centred at `O` is that of an arc.
  have := M.fg_field
  obtain ⟨φ, rfl, transversal⟩ := exists_comap_holomorphic_eq_of_isDivisorial hO
  obtain ⟨z, represents, continuous⟩ := exists_complexPoint_family_represents (φ.comp M.ring.val)
  obtain ⟨h, τ, lift⟩ := B.isQuotientCoveringMap.exists_isArcLift continuous
  exact ⟨⟨z, φ, represents⟩, h, τ, lift, rfl, transversal⟩

/-- If `ℂ / k` has infinite transcendence degree, the coefficient of `ψ` at a prime divisor `O` is
the translation number of a loop, whose monodromy is trivial if `O` lies outside `Δ`. -/
theorem exists_hasTranslationNumber {O : ValuationSubring K} (hO : IsDivisorial k O) :
    ∃ h, A.line.HasTranslationNumber (A.ρ h) (ψ (O.realValuation k)) ∧ (O ∉ Δ → A.ρ h = 1) := by
  obtain ⟨c, h, τ, lift, rfl, transversal⟩ := A.exists_isArcLift hO
  -- The orders at `O` are the orders along the transversal arc `c`, with the factor one. So `ψ` has
  -- the same coefficient at both valuations.
  have order : ψ ((holomorphic.comap c.germ).realValuation k) = (1 : ℕ) * ψ c.valuation := by
    refine CartierBDivisor.apply_eq_mul_of_log_eq (fun f _ ↦ ?_) ψ
    rw [Nat.cast_one, one_mul, log_realValuation hO.isOver, c.ord_comap_holomorphic transversal]
    exact (place.log_realValuation _).symm
  -- The loop `h` of the arc has the required properties by the definition of the monodromy.
  obtain ⟨turns : A.line.HasTranslationNumber (A.ρ h) (ψ c.valuation),
    trivial : _ ∉ Δ → A.ρ h = 1⟩ := A.localMonodromy lift
  exact ⟨h, by rwa [order, Nat.cast_one, one_mul], trivial⟩

include A in
/-- If `ℂ / k` has infinite transcendence degree, the coefficients of `ψ` vanish at the prime
divisors outside `Δ`, since a trivial loop has the translation number zero. -/
theorem coeff_eq_zero {O : ValuationSubring K} (hO : IsDivisorial k O) (outside : O ∉ Δ) :
    ψ (O.realValuation k) = 0 := by
  obtain ⟨h, turns, trivial⟩ := A.exists_hasTranslationNumber hO
  rw [trivial outside] at turns
  exact turns.eq_zero

end OrderedMonodromy
