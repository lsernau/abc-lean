import Lib.Abelian.Reduction.SmoothPlace

/-!
# Integrality of top forms at generic points

This file proves two facts on the integrality of a differential form `ω` of top degree on a function
field `F` over a number field `K`, for the bounds on heights of abelian varieties
(`Lib.Abelian.Height.Form`, `Lib.Abelian.Reduction.Trace`). Call `c ∈ K` a *smooth multiplier* of
`ω` if `c ω` is regular on every valuation ring of `F` that is essentially smooth over `𝓞 K`.

* Let `L / K` be a finite extension, linearly disjoint from `F`. A `K`-linear form on `L` that maps
  `𝓞 L` to `𝓞 K`, such as a trace, takes the smooth multipliers over `L`, on the compositum, to
  smooth multipliers over `K` (`map_mem_smoothMultipliers`).
* Let `Ω` be an algebraic closure of `K(X)`, with a valuation `W` for which the variables `X` are a
  *Gauss family*: `W` of a polynomial in `X` is the largest `W` of a coefficient. If `F` is a
  subfield of `Ω` that the inertia group of `W` over `K(X)` fixes, and `c` is a smooth multiplier,
  then `c ω` has an integral value on derivations that are integral on `X`
  (`IsGaussFamily.valuation_mul_jacobian_le_one`), since `W` induces a smooth valuation ring on `F`.

Reference: Néron, Modèles minimaux des variétés abéliennes sur les corps locaux et globaux, 1964;
Bosch, Lütkebohmert, Raynaud, Néron Models, 1990, ch. 3.
-/

open IntermediateField IsDedekindDomain NumberField Set
open Field (IsDisjointCompositum)
open scoped NNReal

namespace FunctionField

variable {K F Ω : Type} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra K Ω]
  {W : Valuation Ω ℝ≥0}

/-! ### Regular forms at a generic point -/

/-- Let the form `φ dx₁ ∧ ⋯ ∧ dx_g` be regular on the valuation ring induced at `Q`, and let the
derivations `D j` of `Ω` take the integral elements of `Q(F)` to integral elements. Then the value
`Q φ · det (D j (Q (x i)))` of the form on these derivations is integral. -/
theorem RegularOn.valuation_mul_jacobian_le_one {g : ℕ} {Q : F →ₐ[K] Ω} {φ : F} {x : Fin g → F}
    (regular : RegularOn K (W.comap Q.toRingHom).valuationSubring (φ • topWedge K x))
    {D : Fin g → Derivation K Ω Ω}
    (preserves : ∀ j f, W (Q f) ≤ 1 → W (D j (Q f)) ≤ 1) : W (Q φ * jacobian D (Q ∘ x)) ≤ 1 := by
  -- The image of the form is regular on the image of the ring, which the `D j` keep integral.
  have image : RegularOn K (Q '' {f | W (Q f) ≤ 1}) (Q φ • topWedge K (Q ∘ x)) :=
    RegularOn.map (a := .id K) Q.comp_algebraMap
      (RegularOn.mono (subset_preimage_image Q _) regular)
  simpa [formPairing_topWedge] using RegularOn.formPairing_mem (O := W.valuationSubring) image
    (image_subset_iff.2 fun _ ↦ id) fun j ↦ forall_mem_image.2 (preserves j)

/-! ### Extension of the constants -/

variable {L E : Type} [Field L] [Field E] {g : ℕ}

section Extension

variable [Algebra K L] [Algebra L E] {j : F →+* E}
  (hj : IsDisjointCompositum (algebraMap K L) j) {φ : F} {c : L}
  {l : L →ₗ[K] K} (integral : ∀ r : 𝓞 L, l r ∈ (algebraMap (𝓞 K) K).range)
include hj

include integral in
/-- Let `E` be the compositum of `L` and `F`, linearly disjoint over `K`, and `l` a `K`-linear form
on `L` that maps `𝓞 L` to `𝓞 K`. Let `O` be an `𝓞 K`-subalgebra of `F`. If `c φ` lies in `𝓞 L [O]`,
for `c` in `L` and `φ` in `F`, then `l (c) φ` lies in `O`. -/
theorem map_smul_mem_of_mul_mem_adjoin {O : Subalgebra (𝓞 K) F}
    (mem : algebraMap L E c * j φ ∈ Algebra.adjoin (𝓞 L) (j '' O)) :
    l c • φ ∈ O := by
  -- Write `c φ` as a sum of products `r b`. This equation holds in the tensor product.
  obtain ⟨s, subset, r, sum_eq⟩ := (Submodule.mem_span_image_iff_exists_fun _).1
    ((Algebra.adjoin_coe_eq_span (𝓞 L) (O.toSubring.map j)).le mem)
  obtain ⟨_, injective, product⟩ := hj.exists_algHom_tensorProduct_injective
  have tensor : c ⊗ₜ[K] φ = ∑ b : s, (r b : L) ⊗ₜ[K] b.1 :=
    injective (by simpa [product, Algebra.smul_def] using! sum_eq.symm)
  choose a ha using integral
  have value : l c • φ = ∑ b : s, a (r b) • b.1 := by
    simpa [← ha] using congr(TensorProduct.lid K F (l.rTensor F $tensor))
  exact value ▸ sum_mem fun b _ ↦ O.smul_mem (subset b.2) _

variable [NumberField K] [NumberField L] {x : Fin g → F} (hx : IsTranscendenceBasis K x)
  (hc : c ∈ smoothMultipliers L (j φ • topWedge L (j ∘ x)))
include hx hc

include integral in
/-- Let `E` be the compositum of `L` and `F`, linearly disjoint over `K`. A `K`-linear form on `L`
that maps `𝓞 L` to `𝓞 K` takes the smooth multipliers of the form `ω = φ dx₁ ∧ ⋯ ∧ dx_g` on `E / L`
to smooth multipliers on `F / K`. These are the constants `c` such that `c ω` is regular on all
valuation rings that are essentially smooth over the integers. -/
theorem map_mem_smoothMultipliers : l c ∈ smoothMultipliers K (φ • topWedge K x) := by
  -- Let the form be `ψ dT` in coordinates of a smooth place `O`.
  intro O hO
  obtain ⟨T, chart⟩ := exists_isLocalCoordinates hx hO
  obtain ⟨ψ, eq⟩ : ∃ ψ : F, ψ • topWedge K T = φ • topWedge K x :=
    chart.isTranscendenceBasis.exists_smul_topWedge_eq _
  have image : j ψ • topWedge L (j ∘ T) = j φ • topWedge L (j ∘ x) := by
    obtain ⟨Φ, Φ_eq⟩ := exists_map_smul_topWedge_eq hj.comp_eq (g := g)
    rw [← Φ_eq, eq, Φ_eq]
  -- A form is regular on `O` if its coefficient in these coordinates lies in `O`.
  suffices l c • ψ ∈ O by rwa [← eq, smul_smul, chart.regularOn_iff, ← Algebra.smul_def]
  -- The ring `𝓞 L [O]` is a chart. By purity `c ω` is regular on it, so it contains `c ψ`.
  algebraize [(algebraMap L E).comp (algebraMap K L)]
  have : IsScalarTower (𝓞 K) (𝓞 L) E := .of_algebraMap_eq' rfl
  have chart' : IsLocalCoordinates (Algebra.adjoin (𝓞 L) (j '' O)) (j ∘ T) :=
    chart.adjoin (j := ⟨j, fun c ↦ hj.commutes c⟩) hj.adjoin_eq_top
      (hj.isTranscendenceBasis hx).trdeg_eq_fintypeCard.ge
  have purity : algebraMap L E c * j ψ ∈ Algebra.adjoin (𝓞 L) (j '' O) := by
    rw [← chart'.regularOn_iff, mul_smul, image]
    exact chart'.regularOn_of_forall_isSmoothPlace hc
  exact map_smul_mem_of_mul_mem_adjoin hj integral purity

end Extension

/-! ### Points fixed by inertia -/

/-- A top form that is regular on smooth models is integral at unramified points. Let `Ω` be
algebraically closed, let `W` lie above a prime of `K`, and let `X` be a transcendence basis of
`Ω / K` such that `W` of a polynomial in `X` is the largest `W` of a coefficient (`gauss`). Let the
inertia group of `W` over `K(X)` fix the finitely generated subfield `E`, and let the form
`c φ dx₁ ∧ ⋯ ∧ dx_g` be regular on each valuation ring of `E` that is essentially smooth over `𝓞 K`
(`hc`). If the derivations `D j` are integral on `X`, then the value `c φ det (D j (x i))` of the
form on them is integral. -/
theorem _root_.Valuation.IsGaussFamily.valuation_mul_jacobian_le_one [NumberField K]
    [IsAlgClosed Ω] {ι : Type} [Fintype ι] {X : ι → Ω}
    (gauss : W.IsGaussFamily K X) (basis : IsTranscendenceBasis K X)
    {w : HeightOneSpectrum (𝓞 K)} (above : W.valuationSubring.LiesOver w.valuationRing)
    {E : IntermediateField K Ω} [Algebra.EssFiniteType K E]
    (fixed : E ≤ (W.valuationSubring.inertiaField (adjoin K (range X))).restrictScalars K)
    {D : Fin g → Derivation K Ω Ω} (hD : ∀ j i, W (D j (X i)) ≤ 1)
    {x : Fin g → E} {φ : E} {c : K} (hc : c ∈ smoothMultipliers K (φ • topWedge K x)) :
    W (algebraMap K Ω c * (φ * jacobian D (x ·))) ≤ 1 := by
  -- `Ω` is an algebraic closure of `K(X)`, so it is Galois over `K(X)`. The elements that inertia
  -- fixes have their values in those of `K`, and the `D j` preserve their integrality.
  have := (isAlgClosure_iff (adjoin K (range X)) Ω).2 ⟨‹_›, basis.isAlgebraic_field⟩
  have values (f : E) : ∃ c : K, W f = W (algebraMap K Ω c) := by
    obtain ⟨a, ha⟩ := W.valuationSubring.exists_valuation_eq_of_mem_inertiaField
      (E := adjoin K (range X)) (AlgEquiv.isLocallyConstant_smul _) (fixed f.2)
    exact W.isEquiv_valuation_valuationSubring.eq_iff.2 ha ▸
      gauss.exists_valuation_eq_valuation_algebraMap a.2
  have preserves (j) (f : E) : W f ≤ 1 → W (D j f) ≤ 1 :=
    (W.derivation_le_of_mem_inertiaField (D j)
      (fun a : adjoin K (range X) ↦ gauss.derivation_le (hD j) a.2) (fixed f.2)).trans
  -- By Abhyankar's inequality `E` has a Gauss transcendence basis. So the ring `O` of `W` in `E` is
  -- a smooth place, on which the form is regular.
  let v := W.comap (algebraMap E Ω)
  let O := integerSubalgebra K v
  obtain ⟨n, dim⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 K E)
  have place : IsSmoothPlace K O := (isSmoothPlace_iff (v := v) above dim).2
    ⟨values, gauss.exists_comap E.val dim.ge basis.trdeg_eq_fintypeCard.le (by simp)⟩
  have regular := hc O place
  rw [smul_smul] at regular
  simpa [mul_assoc] using! RegularOn.valuation_mul_jacobian_le_one (Q := E.val) regular preserves

end FunctionField
