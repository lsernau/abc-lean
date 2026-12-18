import Lib.CommAlg.Smooth.Normal
import Lib.Hermitian.IntegralModel.GaussPoint
import New.Period.IntegralModel.GoodPrimes.Small
import New.Shimura.CanonicalTower.EffectiveProperness

/-!
# The charts at a large prime

This file shows that the integral model of a Shimura variety is smooth off its boundary at all large
primes. `T` is a canonical tower over a datum `D` (a Lie algebra `𝔤` of rank `n` over `ℤ` with a
period point, imitating an adjoint Shimura datum): the congruence covers of a projective model of
`Γ\X`, the *lowest model*, with coordinates `θ_i` of weight `k`. `Λ` is the valuation ring of a
`p`-adic place `v` in its field of definition. *Small* means bounded by a term of a scale `σ`
(`GrowthScale`, a fast growing sequence) some steps above the size `σ s` of `T`; `p` exceeds these
terms.

A chart `J` lists `dim X + 1` coordinates `θ_J`; its type is `T.WronskianChart`, the atlas
`Model.Atlas` of the lowest model. Its ring `Λ[θ / θ_(J 0)]` is étale over the polynomials in the
`θ_(J i) / θ_(J 0)` (`IsSmall.isEtaleCoordinates`). By the Jacobian
criterion this says that a tangent vector on which these coordinates vanish is zero. That holds over
`ℂ`, and a point of this ring with a tangent vector satisfies the same small equations as a complex
point with a complex vector. `GoodPrimes.Main` builds `GoodReduction` from this.

Reference: spreading out of smoothness, Jacobian criterion: Grothendieck, EGA IV, 1967, §17;
qualitative: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024.
-/

open Matrix MvPolynomial Size

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s : ℕ}

/-! ### Complex points -/

/-- **Complex tangent vectors on a chart.** Let `P` be a model by forms of weight `k` with data of
size `σ s` (`Model.IsSmall`), where each term of `σ` may serve as an exponent at the next level
(`hσ`). Let `y` lie in the chart `J`, that is, `θ_(J 0)(y) ≠ 0`. At the point `θ(y) / θ_(J 0)(y)`
of the cone let the derivative along `U` kill each polynomial of size `σ (s + 5000)` (`smallPolys`)
that vanishes on the cone; the offset is a round bound that makes these span the relations of low
degree. If `U ∘ J = 0`, then `U = 0`. -/
theorem Model.IsSmall.complexTangentVector_eq_zero {P : D.Model} {k : ℕ} (hP : P.IsSmall k σ s)
    (hσ : σ.Absorbs id) {J : P.Atlas k} {y : D.domain} (first : P.θ y (J 0) ≠ 0) {U : P.κ → ℂ}
    (tangent : ∀ G ∈ vanishingIdeal ℂ P.cone, G ∈ smallPolys (σ (s + 5000)) _ →
      derivAlong ((P.θ y (J 0))⁻¹ • P.θ y) U G = 0) (zero : ∀ b, U (J b) = 0) : U = 0 := by
  -- The vector `U` is tangent to all homogeneous relations `F` of small degree, as small ones span
  -- them.
  have low (j) (le : j ≤ σ (s + 296)) (F : MvPolynomial _ ℂ) (form : F.IsHomogeneous j)
      (relation : ∀ x ∈ D.domain, eval (P.θ x) F = 0) :
      derivAlong ((P.θ y (J 0))⁻¹ • P.θ y) U F = 0 := by
    -- Forms of weight `k j` are detected by their small values at small Hecke points.
    have later := hP.mono (s.le_add_right 80)
    have detects : D.DetectsForms _ (k * j) (D.autDenLE (σ (s + 1000))) :=
      later.detectsForms_mul hP.dimAbsorbs later.index_le later.weight_le le
    have values w (hw : w ∈ D.autDenLE (σ (s + 1000))) (i) :
        D.heckeValue k (P.θ · i) w ∈ smallPolyRoots (σ (s + 5000)) ∅ :=
      hP.heckeValue_mem_smallPolyRoots (by omega) hw (by small) i
    have spanned : F ∈ Submodule.span ℂ {G ∈ smallPolys (σ (s + 5000)) _ |
        G.IsHomogeneous j ∧ ∀ x ∈ D.domain, eval (P.θ x) G = 0} :=
      detects.mem_span_relations (τ := σ) (u := s + 4992)
        (hθ := by simpa using hP.mem_automorphicForms)
        (values := by simpa using values) (card := by small [hP.card_le]) form
        (degree := form.totalDegree_le.trans (by small)) relation
    refine LinearMap.eqOn_span (g := 0) ?_ spanned
    exact fun G ⟨small, hG, root⟩ ↦ tangent G (hG.mem_vanishingIdeal_coneOver_iff.2 root) small
  -- So `U` is a combination, with coefficients `u`, of `θ` and its first derivatives at `y`. The
  -- Wronskian of the entries `J` is not zero and `U ∘ J = 0`, so `u = 0`.
  obtain ⟨u, rfl⟩ : ∃ u, U = (of fun i ↦ D.fixedChart.firstJet (P.θ · i) y) *ᵥ u :=
    hP.exists_eq_firstJet_mulVec (e := id) le_rfl hP.mem_automorphicForms y.2
      (separates := fun _ mem _ _ ↦ mem) _ (inv_ne_zero first)
      (tangent := fun j le ↦ low j <| le.trans <| by
        rw [Subgroup.relIndex_self]
        small [hP.discrLE.dim_le])
  have etale : D.wronskians P.θ y J ≠ 0 := J.wronskian_ne_zero hP.pos y.2 first
  rw [Matrix.eq_zero_of_mulVec_eq_zero etale (v := u) (funext zero), Matrix.mulVec_zero]

namespace CongruenceTower.IsSmall

variable {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ} [Fact p.Prime] {v : PadicPlace p}
  {J : T.WronskianChart}

local notation "Λ" => T.baseRing v

/-! ### The integral model -/

-- The margin `10 ^ 6` is far more than is needed.
variable (hT : T.IsSmall σ s) (large : σ (s + 10 ^ 6) < p)
include hT large

open IntermediateField in
omit [T.IsCanonical] in
/-- The field of definition of the tower is unramified, as its generator `ζ` is small. -/
theorem adjoin_le_inertiaField : ℚ⟮T.ζ⟯ ≤ v.inertiaField := adjoin_simple_le_iff.2
  (v.mem_inertiaField_of_mem_smallPolyRoots hT.absorbs.id_of_ack large hT.ζ_mem_smallPolyRoots)

local notation "θ" => Model.WronskianChart.coordinate v J

/-- **Tangent vectors on a chart.** At a point of the chart `J` with values in a field, a tangent
vector `δ` that vanishes on the affine coordinates is zero. -/
theorem tangentVector_eq_zero (L : Type) [Field L] [Algebra (J.chartRing v) L] [Algebra Λ L]
    [IsScalarTower Λ (J.chartRing v) L] (δ : Derivation Λ (J.chartRing v) L)
    (affine : ∀ b : Fin _, δ (θ (J b.succ)) = 0) : δ = 0 := by
  -- It vanishes on `θ_(J 0) = 1` too.
  have zero : ∀ b, δ (θ (J b)) = 0 := Fin.cases (by simp) affine
  -- The point and the vector of the `δ θ_i` are together a point `Φ` in twice as many
  -- variables. Some complex point `x` has the same small equations.
  have hσ := hT.absorbs.id_of_ack
  let Φ := aeval (R := Λ) (Sum.elim (fun i ↦ algebraMap _ L (θ i)) (δ ∘ θ))
  have point (P) : Φ (rename .inl P) = algebraMap _ L (aeval θ P) :=
    (aeval_rename ..).trans (aeval_algebraMap_apply ..)
  obtain ⟨x, same⟩ := v.exists_complex_point_map_eq_zero_iff (s := s + 10) hσ large
    (by small [hT.isSmall_baseModel.card_le]) Φ.toRingHom
  have entry (i) : δ (θ i) = 0 ↔ x (.inr i) = 0 := by
    simpa [Φ] using
      same _ (smallPolysOver_mono (σ.one_le _) le_rfl (X_mem_smallPolysOver (.inr i)))
  -- The first half of `x` is a point of the chart.
  obtain ⟨y, first, eq : (T.θ y (J 0))⁻¹ • T.θ y = x ∘ .inl⟩ :=
    hT.exists_chart_point_eq_of_small_equations large (J := J)
      fun P small relation ↦ by
        simpa [map_rename, eval_rename, point, relation] using
          same (rename .inl P) (rename_mem_smallPolysOver small _)
  -- The second half is tangent to each small relation `P` there: by the chain rule,
  -- `δ (P(θ)) = 0` is the small equation `Q = ∑ ∂ᵢ P * Yᵢ = 0` at `Φ`. So it is zero.
  have tangent : x ∘ .inr = 0 := by
    obtain ⟨r, model, lift⟩ := hT.exists_smallPolys_subset large v
    refine model.complexTangentVector_eq_zero hσ first
      (fun G relation small ↦ ?_) fun b ↦ (entry _).1 (zero b)
    obtain ⟨P, hP, rfl⟩ := lift small
    let Q : MvPolynomial (T.κ ⊕ T.κ) Λ := ∑ i, rename .inl (pderiv i P) * X (.inr i)
    have Q_small : Q ∈ smallPolysOver (σ (s + 10)) (smallPolyRoots (σ s) ∅) _ := by
      have partials (i) :=
        rename_mem_smallPolysOver (ι := T.κ ⊕ T.κ) (pderiv_mem_smallPolysOver hP i) .inl
      unfold Q
      small [hT.isSmall_baseModel.card_le]
    have Q_zero : Φ Q = 0 := by
      simpa [Q, point, Φ, Algebra.smul_def, aeval_coordinate_eq_zero relation] using
        (δ.map_aeval_eq_sum_pderiv θ P).symm
    simpa [Q, eq, derivAlong_apply, map_rename, eval_rename, pderiv_map, mul_comm] using
      (same Q (smallPolysOver_mono le_rfl (by small) Q_small)).1 Q_zero
  -- Hence the `δ θ_i` are zero, and so is `δ`.
  have all (i) : δ (θ i) = 0 := (entry i).2 (congrFun tangent i)
  exact Derivation.ext ((J.aeval_surjective v).forall.2 fun P ↦ by
    simp [δ.map_aeval_eq_sum_pderiv, all])

open IntermediateField in
omit hT large in
/-- The affine coordinates of a chart, the values of the `θ_(J i)` at its generic point, are
algebraically independent over `Λ`. -/
theorem algebraicIndependent : AlgebraicIndependent Λ (θ ∘ J ∘ .succ) := by
  -- The values of the constants at `ξ` put `ℚ(ζ)` in the function field. There the coordinates are
  -- independent over `ℚ`, so over the number field `ℚ(ζ)`.
  let := (J.ξ.toRingHom.comp (algebraMap ℚ⟮T.ζ⟯ _)).toAlgebra
  have field : AlgebraicIndependent ℚ⟮T.ζ⟯ (chartCoord J) :=
    (isTranscendenceBasis_chartCoord J).1.extendScalars _
  -- The inclusions of `Λ` in `ℚ(ζ)` and of the chart ring in the function field are compatible.
  exact .of_ringHom_of_comp_eq (algebraMap Λ ℚ⟮T.ζ⟯) (J.chartRing v).subtype
    (by simpa only [funext chartCoord_eq] using! field) Subtype.val_injective rfl

variable (J) in
/-- **The charts are étale.** The ring `Λ[θ / θ_(J 0)]` of the chart `J` is étale over the
polynomial ring over `Λ` in the `θ_(J i) / θ_(J 0)`, by the Jacobian criterion. -/
theorem isEtaleCoordinates : Algebra.IsEtaleCoordinates Λ (θ ∘ J ∘ .succ) :=
  have : Algebra.FiniteType Λ (J.chartRing v) := .of_surjective _ (J.aeval_surjective v)
  Algebra.isEtaleCoordinates_of_forall_isMaximal algebraicIndependent fun 𝔪 _ ↦
    letI := Ideal.Quotient.field 𝔪
    hT.tangentVector_eq_zero large _

end CongruenceTower.IsSmall

end HermitianDatum
