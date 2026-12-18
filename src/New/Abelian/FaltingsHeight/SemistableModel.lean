import Lib.Abelian.Semistable.Multipliers
import New.Abelian.FaltingsHeight.Stable

/-!
# The stable Faltings height is the degree on a semi-abelian model

This file proves a known result: the stable height, defined as an infimum over number fields,
agrees with the usual one. Let `A` be an abelian variety over a number field `K`, and `L ⊇ K` a
number field over which `A` has semi-abelian reduction. Then the height over `L` is the stable
Faltings height (`faltingsHeightOver_eq_stableFaltingsHeight`).

The main step is imported from `Lib.Abelian.Semistable.Multipliers`. Over every prime a semi-abelian
model has a component with uniform denominators. An invariant form with no pole along that component
has none at any smooth place above the prime, even over a larger field; this comes from `p`-adic
estimates for the flows of the invariant vector fields. So the multipliers of the model are the
smooth multipliers (`multipliers_eq_of_hasUniformDenominators`) and stay so in extensions
(`mem_multiplierModule_of_hasUniformDenominators`). Hence the degree does not fall in extensions,
and it is the infimum. Further words are in the glossary of `Main`.

## Glossary

* *multipliers of a model* (`SmoothModel.multipliers`): the `c ∈ L` such that `c ω` has no pole on
  the model.
* *degree* (`DegreeBelow`): `-log N I / [L : ℚ] + archHeight`, for multipliers that form a
  fractional ideal `I`. For the smooth multipliers it is the Faltings height over `L`
  (`FaltingsHeightLE`).
* *component of a fibre* (`IsFibreComponent`): a point of the model whose local ring `O` is a
  valuation ring above a prime.
* *uniform denominators* (`HasUniformDenominators`): each vector field has one nonzero constant
  multiple that maps each of the rings `([n]^*)⁻¹ O`, `n ≠ 0`, into itself. At a prime of good
  reduction all these rings are `O`, and the condition holds.

Reference: Bost, Périodes et isogénies des variétés abéliennes sur les corps de nombres, Bourbaki
795, 1996, §2.1.3; Grothendieck, SGA 7 IX; Faltings, Endlichkeitssätze für abelsche Varietäten über
Zahlkörpern, 1983.
-/

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain FunctionField

namespace AbelianVariety.SmoothModel

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {A : AbelianVariety K}
  {B : AbelianVariety L} [Algebra A.functionField B.functionField] {a : K →+* L}
  {𝒢 : B.SmoothModel (𝓞 L)}
  (semistable : 𝒢.HasSemiabelianReduction ∨ 𝒢.HasQuasiFiniteMultiplication)
include semistable

/-- A semistable model has above each prime a component with uniform denominators. -/
theorem exists_hasUniformDenominators (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v, ∃ z : 𝒢.left, IsFibreComponent w v z ∧ B.HasUniformDenominators v.valuationSubring := by
  obtain semiabelian | ⟨onto, multiple⟩ := semistable
  · exact semiabelian.exists_hasUniformDenominators w
  · exact 𝒢.exists_hasUniformDenominators_of_locallyQuasiFinite onto
      (fun n hn ↦ (multiple n hn).imp fun _ ↦ .imp_right (·.2)) w

/-- **The height over a field of semistable reduction is the stable height.** Here `B` has the
function field `L(A)`, and `𝒢` is a semistable model of `B` over `𝓞 L`. -/
theorem faltingsHeightOver_eq_stableFaltingsHeight (hB : IsFunctionFieldOver B.functionField A a) :
    A.faltingsHeightOver a = A.stableFaltingsHeight := by
  -- The height `H` over any number field `L'` bounds the height over `L`.
  obtain ⟨m, hm, -⟩ := A.exists_regular_and_forall_regular_iff
  have uniform := exists_hasUniformDenominators semistable
  have semiabelian_eq : 𝒢.multipliers (m.formIn L _) = multiplierModule m a :=
    multipliers_eq_of_hasUniformDenominators hm hB uniform
  refine le_antisymm (A.isGLB_stableFaltingsHeight.2 ?_)
    (A.isGLB_stableFaltingsHeight.1 ⟨L, _, ‹_›, a, rfl⟩)
  rintro H ⟨L', _, _, a', H_eq⟩
  have bound : FaltingsHeightLE m a' H := (faltingsHeightLE_iff hm).2 H_eq.ge
  rw [← faltingsHeightLE_iff hm]
  -- The bound holds over a common extension `M` of `L'` and `L`, where the multipliers form a
  -- fractional ideal `J`.
  obtain ⟨M, _, _, i, j, comm : i.comp a' = j.comp a⟩ := exists_compositum a' a
  let := j.toAlgebra
  have bound_M : FaltingsHeightLE m (j.comp a) H := comm ▸ bound.baseChange hm i
  obtain ⟨J, -, coe_eq, le : archHeight m - primeAverage (J.count M ·) ≤ H⟩ :=
    degreeBelow_iff.1 bound_M
  -- Multipliers over `L` stay multipliers over `M`, so `J` bounds their orders from below.
  have mem (c) (hc : c ∈ multiplierModule m a) : j c ∈ J := coe_eq.ge
    (mem_multiplierModule_of_hasUniformDenominators hm hB uniform (semiabelian_eq.ge hc))
  have count_le (w : HeightOneSpectrum (𝓞 M)) (c) (hc : c ∈ multiplierModule m a) (ne : c ≠ 0) :
      (J.count M w : ℝ) ≤ w.ord (j c) := mod_cast w.count_le_ord (mem c hc) (by simpa)
  exact degreeBelow_of_le_ord (multiplierModule_ne_bot a hm) J.hasFiniteSupport_count count_le le

end AbelianVariety.SmoothModel
