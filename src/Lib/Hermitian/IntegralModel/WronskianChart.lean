import Lib.CommAlg.IntegralExtension.FreeAction
import Lib.Derivation.Unramified
import Lib.Derivation.Taylor
import Lib.PowerSeries.Etale
import Lib.Hermitian.IntegralModel.GoodReduction

/-!
# Wronskian charts of a smooth model

This file studies forms on the étale charts of a smooth integral model; the results are known
consequences of étaleness. Let `T` be a canonical congruence tower of modular varieties of dimension
`N`, `θ_i` the coordinates, of weight `k`, of its lowest model, `v` a place of good reduction over
`p`, and `Λ` its valuation ring in the field of definition. On a chart `J` (`WronskianChart`), the
open set `θ_(J 0) ≠ 0`, the model is étale over affine space with the coordinates
`θ_(J i) / θ_(J 0)`.

* The values of all forms are formally étale over the chart (`formallyEtale_range`), since the deck
  group is compact and acts freely.
* On a ring that is unramified over the chart, Taylor series (`taylor`) have their coefficients in
  this ring (`coeff_taylor_mem`).

`GaussChart`, `Order`, `Purity` and the folders `New.Period.IntegralModel` and `New.Period.Display`
use these results.
-/

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {Ω : Type} [Field Ω] {O : ValuationSubring Ω}
  {ξ : T.Point Ω} {κ : T.Symmetry} {F : T.formRing} {j : ℕ}

/-! ### Wronskian charts -/

omit [Fact p.Prime] in
/-- Where the first coordinate of a chart is largest, the monomial of the chart, up to a constant a
power of its Wronskian, has the largest valuation for its degree. -/
theorem Point.valuation_monomial {J : T.WronskianChart}
    (largest : O.valuation (ξ (T.coord (J 0))) = ξ.norm O) :
    O.valuation (ξ (J.monomial T.coord)) = ξ.norm O ^ D.wronskianDegree T.weight := by
  -- Each factor `θ_u` is largest too, as `θ_u θ_i = θ_(J 0) ^ 2`.
  have factor (l) : O.valuation (ξ (T.coord (J.factor l))) = ξ.norm O := by
    obtain ⟨i, product⟩ := exists_coord_factor_mul_eq J l
    have le : ξ.norm O * ξ.norm O ≤ O.valuation (ξ (T.coord (J.factor l))) * ξ.norm O := by
      nth_grw 3 [← valuation_coord_le_norm i]
      rw [← map_mul, ← map_mul, product, map_pow, map_pow, largest, sq]
    exact (valuation_coord_le_norm _).antisymm (le_of_mul_le_mul_right le norm_pos)
  simp [factor]

/-! ### The tower is formally étale over a chart -/

variable (v) in
/-- **The tower is formally étale over a chart.** Let `v` be a place of good reduction over `p`. The
functions `ξ F = F / θ_(J 0) ^ j`, for modular forms `F` of degree `j` and any level, generate a
ring that is formally étale over `Λ[θ / θ_(J 0)]`. This ring contains `ℚ̄`, so `p` is invertible in
it and the statement concerns the generic fibre. -/
theorem formallyEtale_range [T.GoodReduction v] (J : T.WronskianChart) :
    (Subring.inclusion (J.chartRing_le_range v)).FormallyEtale := by
  -- The compact group `K` acts on this ring `S`. A point `y` of `S` is a point `η` of the tower,
  -- which no deck map but `1` fixes.
  let K := T.deckGroup
  let S := J.ξ.toRingHom.range
  let x := J.ξ.toRingHom.rangeRestrict
  have equivariant (κ : K) (F) : κ • J.ξ F = J.ξ (κ • F) := J.smul_ξ κ.2 F
  have : IsInvariantSubring K S := ⟨fun κ _ ⟨F, eq⟩ ↦ ⟨κ • F, by rw [← eq, equivariant]⟩⟩
  have free (L : Type) [Field L] (y : S →+* L) (κ : K) (fixes : ∀ a, y (κ • a) = y a) (a : S) :
      κ • a = a := by
    have one : x (T.coord (J 0)) = 1 := Subtype.ext J.ξ_coord
    let η : T.Point L := ⟨y.comp x, J, by simp [one]⟩
    have fixed (F) : η (κ.1 • F) = η F :=
      (congrArg y (Subtype.ext (equivariant κ F))).symm.trans (fixes (x F))
    obtain rfl : κ = 1 :=
      Subtype.ext (η.eq_one_of_isMultiple κ.2 (IsScalarMultiple.of_forall_eq fixed))
    exact one_smul K a
  -- The invariants are fractions over powers of `p`.
  have unit : IsUnit (p : S) := by
    simpa using (NeZero.ne (p : algebraicClosure ℚ ℂ)).isUnit.map (x.comp (algebraMap ..))
  exact Subring.formallyEtale_of_inertia_eq_bot FunctionField.isLocallyConstant_smul free _
    (fun κ ↦ J.smul_chartRing κ.2) (w := p) unit (exists_pow_mul_mem v J)

/-! ### Taylor series -/

open MvPowerSeries

variable (J : T.WronskianChart)

local notation "𝐝" => gradient J

/-- The gradient commutes with the deck transformations, since they fix the affine coordinates. -/
theorem gradient_smul_of_mem (deck : κ ∈ T.deckGroup) (a i) : 𝐝 i (κ • a) = κ • 𝐝 i a := by
  have identity : jacobian J J κ = 1 :=
    jacobian_eq_one J (congrFun (smul_chartCoord_of_mem_deckGroup deck))
  simp [gradient_smul J, identity, Matrix.one_apply]

/-- The partial derivatives on the function field commute. -/
theorem isCommuting_gradient : Derivation.IsCommuting 𝐝 :=
  (isTranscendenceBasis_chartCoord J).isCommuting_partials

/-- The Taylor series `∑ ∂ ^ α a X ^ α / α!` of a function in the affine coordinates of the
chart. -/
def taylor : T.FunctionField →+* MvPowerSeries (Fin D.dim) T.FunctionField :=
  ((isCommuting_gradient J).taylorHom (.id ℚ _)).toRingHom

@[simp]
theorem constantCoeff_taylor (a) : constantCoeff (taylor J a) = a :=
  Derivation.constantCoeff_taylor ..

theorem taylor_chartCoord (i) : taylor J (chartCoord J i) = C (chartCoord J i) + X i :=
  (isCommuting_gradient J).taylor_eq_C_add_X (j := i) (.id ℚ _) (by simp [gradient_chartCoord])

/-- Taylor expansion commutes with the deck transformations. -/
theorem coeff_taylor_smul (deck : κ ∈ T.deckGroup) (a α) :
    coeff α (taylor J (κ • a)) = κ • coeff α (taylor J a) :=
  (Derivation.map_coeff_taylor (MulSemiringAction.toRingHom _ _ κ)
    (fun i a ↦ (gradient_smul_of_mem J deck a i).symm) a α).symm

variable {J} in
/-- A ring that contains the Taylor coefficients of a function contains its partial derivatives,
the linear coefficients. -/
theorem gradient_mem {S : Subring T.FunctionField} {a} (mem : ∀ α, coeff α (taylor J a) ∈ S) (i) :
    𝐝 i a ∈ S := by
  -- Compare the constant terms of `∂/∂X_i` of the series of `a` and of the series of `∂_i a`.
  have linear : coeff (.single i 1) (taylor J a) = 𝐝 i a := by
    simpa [taylor, coeff_pderiv, Derivation.coeff_taylor] using
      congr(coeff 0 $((isCommuting_gradient J).pderiv_taylor (.id ℚ _) i a))
  simpa only [linear] using mem (.single i 1)

variable {J} in
/-- A ring of functions that is unramified over the ring of the chart `J` contains the Taylor
coefficients `∂ ^ α a / α!` of its members in the affine coordinates of `J`. -/
theorem coeff_taylor_mem [r : T.GoodReduction v] {S : Subring T.FunctionField}
    {le : J.chartRing v ≤ S}
    (unramified : (Subring.inclusion le).FormallyUnramified) {a} (ha : a ∈ S) (α) :
    coeff α (taylor J a) ∈ S := by
  -- Only the coordinates are to be tested, and they have the series `tᵢ + Xᵢ`.
  let t := Subring.inclusion le ∘ J.coordinate v ∘ J ∘ .succ
  have series (i) : taylor J (t i) ∈ withCoeffsIn S _ :=
    ⟨C (t i) + X i, by simp [t, ← chartCoord_eq, taylor_chartCoord]⟩
  refine mem_withCoeffsIn.1 ?_ α
  have := PadicPlace.integers.formallyEtale r.unramified
  exact mem_withCoeffsIn_of_span_eq_top ((r.etale J).span_eq_top unramified)
    (Φ := (taylor J).comp S.subtype) (origin := by simp) (base := by simp) series ⟨a, ha⟩

end HermitianDatum.CongruenceTower
