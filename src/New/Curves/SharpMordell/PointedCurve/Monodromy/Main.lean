import Lib.Complex.Germ.Puiseux
import New.Curves.SharpMordell.MilnorWood.OrderedMonodromy
import New.Curves.SharpMordell.PointedCurve.PsiDivisor
import New.Curves.SharpMordell.PointedCurve.Monodromy.TranslationNumber
import New.Curves.SharpMordell.PointedCurve.Monodromy.FuchsianGroup

/-!
# The monodromy of a pointed curve over a function field

This file reads the cotangent line of a family of pointed curves off its monodromy; a Milnor–Wood
inequality turns this into the positivity of `K + D - ψ` (`Positive`). Let `x` be the normal form of
a pointed curve over a function field `K / k`, with `k ⊆ ℂ` algebraically closed in
`K`, `2 g + n ≥ 2`, and let `ψ = log |a|` for the least radius `a` (see the glossary in
`PointedCurve.Defs`). Over a suitable model of `K`, étale over affine space, each fibre, without its
centre and marks, is `ℍ / Γ`, with the centre as the cusp `∞` of width one. The tangent vector fixes
`Γ` itself, not only its conjugacy class, so the fundamental group of the model acts on the `Γ` of
one fibre (`TranslationNumber`). The geodesic from `∞` to the cusp `γ ∞` leaves the centre in a
direction given by `γ ∞` modulo one, and the action keeps the cyclic order of these directions. So
the circle bundle is that of the tangent directions at the centre, which is why `ψ` appears. The
mean displacement of the reals `-γ ∞` is the *translation number*.

**Result** (`IsPsiDivisor.exists_orderedMonodromy`): some ordered monodromy has the translation
numbers `ψ` and is trivial at good reduction. The proof takes the action above. Its group is
countable and residually finite, as `Γ` is finitely generated and linear (Malcev, Baumslag); its
finite quotients give finite covers of the model. Along a Zariski dense meromorphic arc with the
parameter `s` the least radius is `s ^ d`, `d` rational (Puiseux), so `ψ = -d` at the valuation
`exp (-ord_s)`. A small loop has the translation number `-d`, and it acts trivially if `x` has good
reduction. For the uniformiser `s ^ d t` the groups have only countably many limits of elements
(`IsPsiDivisor.countable_clusterPoints`). So some element, followed along the arc, stays near one of
them, and only the turning of `s ^ d` moves its position without bound
(`hasTranslationNumber_of_turn`). For a constant curve rescaled by `s ^ d`, `d ∈ ℤ`, the loop acts
by conjugation with `z ↦ z + d`, which moves the `-γ ∞` by `-d`.
-/

open FunctionField CartierBDivisor Set

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]

namespace PointedCurve

variable {g n : ℕ} {x : WeierstrassCoord g n → K} {ψ : CartierBDivisor k K}

open meromorphicGerms in
/-- Let `x` be the normal form of a pointed curve with the uniformiser `t`, and `ψ = log |a|` for
its least radius, the smallest `a` such that `a t` has a Weierstrass form that is integral in the
pole orders `k ≥ 2 g`. Let `c` be an arc with the parameter `s`, and `ψ(c)` the value of `ψ` at its
valuation `exp (-ord_s)`. Then `ψ(c)` is a fraction `e / N`, and after the substitution `s ↦ s ^ N`
the least radius is `s ^ (-e)`. So the least radius of `x` along `c` is `s ^ (-ψ(c))`. -/
theorem IsPsiDivisor.exists_isLeastRadiusAt_expand (R : IsPsiDivisor x ψ) {A : Subalgebra k K}
    (c : ComplexPoint.Arc A) :
    ∃ (N : ℕ+) (e : ℤ), ψ c.valuation = e / (N : ℕ) ∧
      IsLeastRadiusAt ((c.expand N).germ ∘ x) holomorphic (param ^ e)⁻¹ := by
  -- The least radius is attained over a finite extension `E`, which Puiseux's theorem embeds in the
  -- germs after a base change.
  obtain ⟨E, _, attained⟩ := R.isModuliPoint.exists_forall_isLeastRadiusAt
  obtain ⟨N, φ, extends_germ : φ.comp (algebraMap K E) = (c.expand N).germ⟩ :=
    exists_comp_algebraMap_eq_expand c.germ.toRingHom E
  let c' := c.expand N
  -- So it is attained at a germ `a`. Let `-e` be its order.
  obtain ⟨a, least⟩ : ∃ a, IsLeastRadiusAt (c'.germ ∘ x) holomorphic a := by
    obtain ⟨b, least⟩ := attained (holomorphic.comap φ)
    exact ⟨φ b, by simpa only [← RingHom.coe_coe c'.germ, c', ← extends_germ] using! least.map⟩
  let e := -place.ord a
  have order_eq : ψ c'.valuation = e := by
    have size : (holomorphic.realValuation ℂ).1 a = Real.exp (ψ c'.valuation) :=
      R.eq_exp rfl (by rwa [valuationSubring_realValuation place.algebraMap_mem_ring])
    simp [e, ← place.log_realValuation, size]
  have scaled : ψ c.valuation = e / (N : ℕ) := by
    rw [← order_eq, c.apply_valuation_expand, mul_div_cancel_left₀ _ (by simp)]
  -- The germ `s ^ (-e)` has the same order.
  have same : holomorphic.valuation (param ^ e)⁻¹ = holomorphic.valuation a :=
    place.1.isEquiv_valuation_valuationSubring.eq_iff.1 <| by
      simp [e, place.valuation_eq_exp_neg_ord least.isRadius.ne_zero, ← WithZero.exp_zsmul]
  exact ⟨N, e, scaled, least.isRadius.mono same.ge, least.isBelowRadii.mono same.le⟩

open Complex Filter meromorphicGerms Pointwise Subgroup Topology

/-- **The limits of the Fuchsian groups along an arc.** Let the coordinates `x` be regular on an
affine variety, and let `γ ζ` be the point of an arc `c` with the parameter `s = exp ζ`. Let `C ζ`
be the complex curve at this point, with the uniformiser multiplied by the least radius
`s ^ (-ψ(c))`. As `re ζ → -∞` the groups of the `C ζ` have countably many cluster points (limits of
elements), one of which has a positive lower left entry. -/
theorem IsPsiDivisor.countable_clusterPoints {A : Subalgebra k K}
    {x : WeierstrassCoord g n → A} (R : IsPsiDivisor (fun p ↦ (x p : K)) ψ) {c : ComplexPoint.Arc A}
    {γ : ℂ → ComplexPoint k A} (along : γ =ᶠ[atBot.comap re] c.point ∘ exp)
    (C : ∀ ζ, CurveOf (scale (exp (ψ c.valuation * ζ)) (γ ζ ∘ x))) :
    (clusterPoints (C · |>.fuchsianGroup) (atBot.comap re)).Countable ∧
      ∃ δ ∈ clusterPoints (C · |>.fuchsianGroup) (atBot.comap re), 0 < δ 1 0 := by
  -- The claim is known for curves whose normal forms are the values of a germ with the least
  -- radius `1`, at parameters that tend to zero. Such a germ `ξ` arises by the substitution
  -- `s ↦ s ^ N` and the rescaling by `s ^ e`, where `ψ(c) = e / N`.
  let r := ψ c.valuation
  obtain ⟨N, e, order_eq : r = e / (N : ℕ), least⟩ := R.exists_isLeastRadiusAt_expand c
  let ξ := scale (param ^ e) ((c.expand N).germ <| x ·)
  have ne : param ^ e ≠ 0 := zpow_ne_zero e transcendental_param.ne_zero
  have least_one : IsLeastRadiusAt ξ holomorphic 1 := mul_inv_cancel₀ ne ▸ least.scale ne
  -- Its value at a small `s` is the form at the point `s ^ N` of the arc, rescaled by `s ^ e`.
  have sums (p) :
      (ξ p).val.eval =ᶠ[𝓝[≠] 0] fun s ↦ scale (s ^ e) (c.point (s ^ (N : ℕ)) ∘ x) p :=
    (((hasSumNearZero_param_zpow e).pow p.weight).mul ((c.expand N).represents (x p))).eval_eq
  -- The parameters `s ζ = exp (ζ / N)` tend to zero, and the form of `C ζ` is the value at `s ζ`.
  let s (ζ : ℂ) := exp (ζ / N)
  have tendsto : Tendsto s (atBot.comap re) (𝓝[≠] 0) :=
    tendsto_exp_comap_re_atBot_nhdsNE.comp (tendsto_div_comap_re_atBot N)
  have power (ζ) : s ζ ^ (N : ℕ) = exp ζ := by rw [← exp_nat_mul, mul_div_cancel₀ _ (by simp)]
  have factor (ζ) : s ζ ^ e = exp (r * ζ) := by
    simp [s, ← exp_int_mul, order_eq, div_mul_eq_mul_div, mul_div_assoc]
  have values (p) :
      ∀ᶠ ζ in atBot.comap re, scale (exp (r * ζ)) (γ ζ ∘ x) p = (ξ p).val.eval (s ζ) := by
    filter_upwards [along, tendsto.eventually (sums p)] with ζ (eq : γ ζ = c.point (exp ζ)) sum
    rw [sum, factor, power, eq]
  exact least_one.countable_clusterPoints_fuchsianGroup C tendsto values

/-- **Some ordered monodromy measures the least radius.** Let `x` be the normal form of a pointed
curve over a function field `K / k`, with `k ⊆ ℂ` algebraically closed in `K`,
and let `ψ` be the logarithm of its least radius. Then some étale model of `K` carries a monodromy
in a countable, residually finite group (`OrderedMonodromy`) with this property. Let `c` be an arc,
a Zariski dense germ of a punctured disc in the model. The monodromy around its puncture has the
translation number `ψ(c)`, and it is trivial unless the valuation ring of `c` lies in the bad locus
`{O | IsGoodAt x O}ᶜ`. The proof takes the monodromy of the Fuchsian groups. -/
theorem IsPsiDivisor.exists_orderedMonodromy [IsIntegrallyClosedIn k K] {m : ℕ}
    [HasDimension k K m] (R : IsPsiDivisor x ψ) :
    ∃ (ξ : Fin m → K) (M : EtaleModel k ξ),
      Nonempty (OrderedMonodromy M ψ {O | IsGoodAt x O}ᶜ) := by
  -- The complex specialisations of the point have Fuchsian groups `Γ y`. The fundamental group of
  -- the model permutes the continuous sections of this family, and this is the monodromy.
  -- First spread the point over a model `M`, on which it has good reduction everywhere: its
  -- coordinates `x` now lie in `M.ring`, and each point `w` of `M` with values in `U` is good.
  obtain ⟨S, spreads⟩ := R.isModuliPoint.exists_finset_isGoodAt
  obtain ⟨ξ, basis⟩ := HasDimension.exists_isTranscendenceBasis k K
  obtain ⟨M, contains⟩ := EtaleModel.exists_of_isTranscendenceBasis basis S
  obtain ⟨x : _ → M.ring, rfl, special : ∀ {F : Type} [Field F] (w : M.ring →+* F)
      (U : ValuationSubring F), (∀ a, w a ∈ U) → IsGoodAt (w ∘ x) U⟩ :=
    spreads M.ring.toSubring contains
  obtain ⟨B⟩ : Nonempty M.Cover := inferInstance
  -- Let `C y` be the curve at the complex point `y`, and `Γ y` its group.
  have curve (y : M.Point) : Nonempty (CurveOf (y ∘ x)) := by
    have good : IsGoodAt (y ∘ x) ⊤ := special y.toRingHom ⊤ fun _ ↦ trivial
    obtain ⟨C, -⟩ := good (Ω := ℂ) (ρ := .id ℂ) (U := ⊤) rfl
    exact ⟨C⟩
  let C (y) := (curve y).some
  let Γ (y) := (C y).fuchsianGroup
  -- The group moves continuously, as points `u i → y` define a point `w` of `M` with values in the
  -- finite numbers of an ultrapower, which has good reduction.
  have values (a) : Continuous (B · a) :=
    (ComplexPoint.continuous_apply a).comp B.branch.1.continuous
  have good (y) : IsGoodAlong (fun p y ↦ B y (x p)) (𝓝 y) := fun _ 𝒰 u hu ↦ by
    let w := 𝒰.classOf.comp (.pi fun i ↦ (B (u i)).toRingHom)
    have finite (a) : w a ∈ 𝒰.finiteNumbers :=
      Ultrafilter.classOf_mem_finiteNumbers.2 ⟨B y a, ((values a).tendsto y).comp hu⟩
    exact special w 𝒰.finiteNumbers finite
  have continuous : IsContinuousFamily (Γ ∘ B) :=
    isContinuousFamily_fuchsianGroup (C <| B ·) (values <| x ·) good
  -- Over the universal cover `B` some section `t₀` has a positive lower left entry everywhere. It
  -- gives the monodromy its orbit on the line.
  obtain ⟨y₀⟩ : Nonempty B.Y := inferInstance
  obtain ⟨γ, mem, base⟩ : ∃ γ ∈ Γ (B y₀), 0 < γ 1 0 :=
    (C (B y₀)).isUniformization.exists_lowerLeft_pos (by simpa using finite_range _)
  obtain ⟨t₀, rfl : t₀.1 y₀ = γ⟩ := (continuous.range_evalSection y₀).ge mem
  have pos (y) : 0 < t₀.1 y 1 0 := lowerLeft_pos_of_pos continuous.hasWidthOneCusp y₀ y t₀ base
  have invariant (h : B.group) (y) : (Γ ∘ B) (h • y) = (Γ ∘ B) y := congrArg Γ (B.apply_smul h y)
  let ρ := (monodromy invariant).rangeRestrict
  let line := lineOrbit invariant continuous pos y₀
  obtain ⟨residuallyFinite, countable_aut⟩ := continuous.residuallyFinite_mulAut
  -- It remains to study `ρ h`, for the loop `h` around the puncture of an arc `c`.
  refine ⟨ξ, M, ⟨B, _, ρ, line, fun c h τ lift ↦ ?_⟩⟩
  show line.HasTranslationNumber (ρ h) (ψ c.valuation) ∧
    (holomorphic.comap c.germ ∉ {O | IsGoodAt (fun p ↦ (x p : K)) O}ᶜ → ρ h = 1)
  -- Rescale the curves along the lift `τ` of `c` by the least radius. Their groups `Δ ζ` are turned
  -- back at the rate `ψ(c)` and have only countably many cluster points. This gives the translation
  -- number of `h`.
  let C' (ζ) := (C (B (τ ζ))).scale (exp_ne_zero (ψ c.valuation * ζ))
  let Δ (ζ) := (C' ζ).fuchsianGroup
  have turned (ζ) : Δ ζ = MulAut.conj _ • Γ (B (τ ζ)) := (C _).fuchsianGroup_scale _
  obtain ⟨countable : (clusterPoints Δ (atBot.comap re)).Countable,
      moves : ∃ δ ∈ clusterPoints Δ (atBot.comap re), 0 < δ 1 0⟩ :=
    R.countable_clusterPoints lift.lifts C'
  have translation : line.HasTranslationNumber (ρ h) (ψ c.valuation) :=
    hasTranslationNumber_of_turn invariant continuous pos y₀ lift.continuous lift.turn
      turned countable moves
  refine ⟨translation, fun outside ↦ ?_⟩
  -- For good reduction the groups are not turned, and have generators of bounded size.
  have good_germ : IsGoodAt (c.germ ∘ fun p ↦ x p) holomorphic := (not_not.1 outside).map
  have zero : ψ c.valuation = 0 := R.eq_zero_of_isGoodAt rfl
    (by rwa [valuationSubring_realValuation place.algebraMap_mem_ring])
  have unturned : Δ = (Γ ∘ B) ∘ τ := funext fun ζ ↦ (turned ζ).trans (by simp [zero])
  rw [unturned] at countable
  have good_family : IsGoodAlong (fun p ζ ↦ B (τ ζ) (x p)) (atBot.comap re) := by
    -- The coordinates at `τ ζ` are the values of the good germ at `exp ζ → 0`.
    have small := tendsto_exp_comap_re_atBot_nhdsNE
    refine good_germ.isGoodAlong small fun p ↦ ?_
    filter_upwards [lift.lifts, small.eventually (c.represents (x p)).eval_eq] with ζ point sum
    exact congr($point (x p)).trans sum.symm
  obtain ⟨size, bounded⟩ : ∃ size, ∀ᶠ ζ in atBot.comap re, (Γ (B (τ ζ))).IsGeneratedWithin size :=
    good_family.exists_isGeneratedWithin (C <| B <| τ ·)
  have trivial : monodromy invariant h = 1 :=
    monodromy_eq_one_of_turn invariant continuous lift.continuous lift.turn countable bounded
  exact Subtype.ext trivial

end PointedCurve

