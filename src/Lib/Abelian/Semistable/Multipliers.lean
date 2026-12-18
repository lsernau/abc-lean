import Lib.Abelian.Height.Form
import Lib.Abelian.Semistable.Fibre

/-!
# Regular top forms on a semistable model

This file proves a step of the theorem that a semistable model computes the stable Faltings height.
Let `ω` be a nonzero regular form of top degree on an abelian variety `A` over a number field, and
`𝒩` a smooth model, over `𝓞 L`, of its base change `B` to a number field `L`. The *multipliers* of
`𝒩` are the `s ∈ L` with `s ω` regular on `𝒩`. The *smooth multipliers* (`multiplierModule`) are
those with `s ω` regular at every valuation ring of the function field that is essentially smooth
over `𝓞 L`.

Assume that each closed fibre has a component with *uniform denominators*
(`HasUniformDenominators`): every derivation has a nonzero constant multiple that preserves the
images of its valuation ring under all the maps `[n]`, `n ≠ 0`. Semi-abelian and semistable models
are examples.
Then the multipliers are the smooth multipliers (`multipliers_eq_of_hasUniformDenominators`), and
they remain smooth multipliers over every larger number field
(`mem_multiplierModule_of_hasUniformDenominators`). The reason is that an invariant form regular
along such a component is regular at all smooth valuation rings above the same prime. The height
comparisons in `New.Abelian` use both results.

Reference: Milne, Abelian Varieties (notes v2.0), 2008, I Thm 17.3, IV §6; Pazuki, Heights, ranks
and regulators of abelian varieties, 2016, Prop. 3.4(1); SGA 7 IX.
-/

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain FunctionField

namespace AbelianVariety.SmoothModel

/- The variety `B` is `A` over the larger field `L`; its model has components with uniform
denominators. -/
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {A : AbelianVariety K} {B : AbelianVariety L}
  [Algebra A.functionField B.functionField] {𝒩 : SmoothModel B (𝓞 L)}
  {m : TopFormModel K A.functionField A.dim} (hm : m.Regular) {a : K →+* L}
  (hB : IsFunctionFieldOver B.functionField A a)
  (uniform : ∀ w, ∃ η, ∃ z : 𝒩.left, IsFibreComponent w η z ∧
      B.HasUniformDenominators η.valuationSubring)
include hm hB uniform

/-- Let the model `𝒩` have above each prime of `L` a fibre component with uniform denominators
(`HasUniformDenominators`: vector fields have poles of bounded order at its multiples). Let `ω` be
the form given by `m`, and let `s ω` be regular on `𝒩`. Let `M` be a number field over `L`. Then
`s ω` is regular at every valuation ring of `M(A)` that is essentially smooth over `𝓞 M`. -/
theorem mem_multiplierModule_of_hasUniformDenominators {M : Type} [Field M] [NumberField M]
    [Algebra L M] {s : L} (hs : s ∈ 𝒩.multipliers (m.formIn L _)) :
    algebraMap L M s ∈ multiplierModule m ((algebraMap L M).comp a) := by
  -- We show that `s ω` is regular at a smooth valuation `v` of `F = M(A)` above `w`.
  obtain ⟨F, _, _, _, hF⟩ := exists_isFunctionFieldOver A ((algebraMap L M).comp a)
  refine mem_multiplierModule_of_above_primes hm hF
    fun w v (hv : v.valuationSubring.LiesOver w.valuationRing) smooth ↦ ?_
  show RegularOn M v.valuationSubring (algebraMap M F (algebraMap L M s) • m.formIn M F)
  obtain ⟨T, chart⟩ : ∃ T : Fin A.dim → F, IsLocalCoordinates (integerSubalgebra M v) T :=
    exists_isLocalCoordinates (hF.isTranscendenceBasis m.isTranscendenceBasis) smooth
  -- From here on the degree of the form is written as the dimension of `B`.
  have dim_eq : B.dim = A.dim :=
    B.dim_eq_of_isTranscendenceBasis (hB.isTranscendenceBasis m.isTranscendenceBasis)
  generalize A.dim = g at *
  subst dim_eq
  -- The function field of `B` embeds in `F` by a map `j` over that of `A`.
  let := a.toAlgebra
  obtain ⟨i, hi,
    comp_eq : i.comp (algebraMap A.functionField B.functionField) = algebraMap A.functionField F⟩ :=
    hB.exists_lift hF
  algebraize [(algebraMap M F).comp (algebraMap L M)]
  let j : B.functionField →ₐ[L] F := ⟨i, hi.commutes⟩
  -- On `B` we have `s ω = ψ dx`. This form is invariant, since it has no pole on the generic fibre.
  let ψ := algebraMap L B.functionField s * algebraMap A.functionField B.functionField m.coeff
  let x (l) := algebraMap A.functionField B.functionField (m.coord l)
  have on_model (z) : RegularOn L (𝒩.localRing z) (ψ • topWedge L x) := by
    rw [mul_smul]
    exact hs z
  obtain ⟨κ, invariant⟩ :
      ∃ κ, formPairing B.invariantVectorField (ψ • topWedge L x) = algebraMap L _ κ := by
    refine formPairing_const_of_regularOn fun y ↦ RegularOn.mono ?_ (on_model (𝒩.generic y))
    rintro _ ⟨U, hy : y ∈ 𝒩.generic ⁻¹ᵁ U, _, f, rfl⟩
    exact germ_mem_localRing hy _
  -- It is regular at the given component `η` above the prime of `L` below `w`.
  obtain ⟨η, z, component : IsFibreComponent (w.under (𝓞 L)) η z,
    denominators : B.HasUniformDenominators η.valuationSubring⟩ := uniform (w.under (𝓞 L))
  obtain ⟨S, gauss : η.IsGaussFamily L S⟩ := component.exists_isGaussFamily
  have regular : RegularOn L η.valuationSubring (ψ • topWedge L x) :=
    RegularOn.mono ((𝒩.localRing_eq_stalk z).trans_subset component.stalk_eq.le) (on_model z)
  -- As `η` has uniform denominators, the regularity of an invariant form passes from `η` to every
  -- valuation above `w` with étale coordinates, and so to `v`.
  have at_v : RegularOn M v.valuationSubring (j ψ • topWedge M (j ∘ x)) :=
    denominators.regularOn_of_isLocalCoordinates j gauss invariant regular
      component.liesOver hv chart
  have image : j ψ • topWedge M (j ∘ x) = algebraMap L F s • m.formIn M F := by
    rw [formIn_eq_smul_topWedge, smul_smul, ← comp_eq, map_mul, j.commutes]
    rfl
  rwa [image] at at_v

/-- Let the model `𝒩` have above each prime of `L` a fibre component with uniform denominators. For
`s ∈ L`, the form `s ω` is regular on `𝒩` if and only if it is regular at every valuation ring of
the function field of `B` that is essentially smooth over `𝓞 L`. -/
theorem multipliers_eq_of_hasUniformDenominators :
    𝒩.multipliers (m.formIn L _) = multiplierModule m a :=
  subset_antisymm (fun _ ↦ mem_multiplierModule_of_hasUniformDenominators hm hB uniform) fun _ hc ↦
    𝒩.smoothMultipliers_subset (hB.isTranscendenceBasis m.isTranscendenceBasis) _ (hc hB)

end AbelianVariety.SmoothModel
