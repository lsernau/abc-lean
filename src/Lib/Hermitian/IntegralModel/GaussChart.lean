import Lib.Derivation.Unramified
import Lib.Padic.Place.Liouville
import Lib.Polynomial.Norm.RootBound
import Lib.Elimination.Size
import Lib.CommAlg.Affine.JacobianCriterion
import Lib.PowerSeries.Bounded
import Lib.PowerSeries.Adic
import Lib.Ramification.Log.Different
import Lib.Valuation.Inertia.Field
import Lib.Valuation.ZariskiRiemann.Compact
import Lib.Hermitian.IntegralModel.WronskianChart

/-!
# The function field of the tower at a Gauss place

This file applies the ramification theory of valued fields to the function field of the tower.

Let `T` be a canonical tower of congruence covers, `θ` the projective coordinates of its lowest
model, `v` a place over `p` of good reduction. A chart `J` lists `dim + 1` coordinates
that are étale where the first is not zero. A *Gauss place* is a valuation ring `O` of the function
field over the generic point of the special fibre (`IsGaussPlace`). Let `ξ` be the generic point of
`J`, and let `d` be the vector of the derivatives in the affine coordinates of `J`
(`gradient`).

All Gauss places meet the invariants `K₀` of the Galois group `deckGroup` in one valuation
ring, whose members have denominators prime to `p` (`exists_mul_eq_of_mem`). So they are
conjugate, and `p` is a uniformiser of the fixed field of inertia. The members of `O` in this field
have Taylor series with coefficients in `O` (`coeff_taylor_mem`), so derivatives raise no value
(`isLogBase`), which serves to bound the different. A symmetry (a Hecke map times a deck
transformation) `ψ` changes the largest size of a coordinate by the factor `|det u| ^ k`, for the
weight `k` and its Jacobian matrix `u` into a chart whose first coordinate is a largest one at the
translate (`norm_translate_eq`). `AffineChart` imports the file.
-/

open MulAction MvPowerSeries

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {ψ κ : T.Symmetry}

open Point CongruenceTower.FunctionField

variable {J : T.WronskianChart}

variable (T) in
/-- The inertia group of a valuation ring `V` of the function field: the deck maps that preserve `V`
and act trivially on its residue field. -/
abbrev placeInertia (V : ValuationSubring T.FunctionField) : Subgroup T.Symmetry :=
  T.deckGroup ⊓ V.inertia T.Symmetry

/-- The function field is algebraic over the invariants of inertia, a group of deck maps. -/
instance (V : ValuationSubring T.FunctionField) :
    Algebra.IsIntegral (FixedPoints.subfield (T.placeInertia V) T.FunctionField) T.FunctionField :=
  FunctionField.isIntegral inf_le_left

namespace IsGaussPlace

variable {O : ValuationSubring _} (h : T.IsGaussPlace v O)
include h

/-- The conjugate of a Gauss place under a deck map is a Gauss place. -/
theorem comap_of_mem (hκ : κ ∈ T.deckGroup) :
    T.IsGaussPlace v (O.comap (MulSemiringAction.toRingHom _ _ κ)) where
  -- The map fixes the rings of all charts.
  chartRing_le {J} a ha := by simpa [J.smul_chartRing hκ ⟨a, ha⟩] using h.chartRing_le ha
  lt := by simpa [O.valuation_comap_lt_one_iff] using h.lt
  dvd {J} g := by simpa [O.valuation_comap_lt_one_iff, J.smul_chartRing hκ] using h.dvd g

theorem zpow_strictAnti : StrictAnti fun i : ℤ ↦ O.valuation p ^ i :=
  zpow_right_strictAnti₀ (by simp [zero_lt_iff, NeZero.ne p]) h.lt

variable [T.GoodReduction v]

omit h in
/-- **Normality.** A homogeneous form whose value is integral at every Gauss place is integral. -/
theorem _root_.HermitianDatum.Model.WronskianChart.mem_allIntegralForms (J : T.WronskianChart) {j F}
    (hF : IsHomogeneous j F) (le : ∀ V, T.IsGaussPlace v V → V.valuation (J.ξ F) ≤ 1) :
    F ∈ T.allIntegralForms v :=
  have ⟨_, h⟩ := T.exists_isGaussPlace v
  h.mem_allIntegralForms_of_smul (J := J) hF fun κ hκ ↦ by
    simpa [J.smul_ξ hκ] using le _ (h.comap_of_mem hκ)

/-! ### Values and conjugates -/

local notation "𝒦" => T.deckGroup
local notation "K₀" => FixedPoints.subfield T.deckGroup T.FunctionField
local notation "𝒪" => Model.WronskianChart.chartRing v J

variable (J) in
/-- A member of `O` that the Galois group `𝒦` fixes is `f / g`, for members `f`, `g` of the ring
`Λ[θ / θ_(J 0)]` of the chart with `g` prime to `p`. -/
theorem exists_mul_eq_of_mem (a : K₀) (mem : a.1 ∈ O) : ∃ f g : 𝒪, ¬ ↑p ∣ g ∧ a * g.1 = f := by
  -- Let `a g` be the function of a form. It is invariant and lies in `O`.
  obtain ⟨g, not_dvd, polynomial⟩ := exists_not_dvd_mul_mem v J a.1
  have lowest : a * g.1 ∈ 𝒪 :=
    h.mem_chartRing polynomial (a * algebraMap 𝒪 K₀ g).2 (mul_mem mem (h.chartRing_le g.2))
  exact ⟨⟨_, lowest⟩, g, not_dvd, rfl⟩

/-- The nonzero values on the fixed field of inertia are the powers of `|p|`. -/
theorem exists_zpow_eq {y : T.FunctionField} (ne : y ≠ 0)
    (fixed : y ∈ FixedPoints.subfield (T.placeInertia O) T.FunctionField) :
    ∃ i : ℤ, O.valuation (p ^ i) = O.valuation y := by
  -- The value is that of some `a` in `K₀`, a quotient of `p ^ l f` and `p ^ m g` with `f`, `g` in
  -- `𝒪` prime to `p`.
  obtain ⟨a, size : O.valuation a = O.valuation y⟩ := O.exists_valuation_eq_of_mem_inertiaField
    (E := K₀) FunctionField.isLocallyConstant_smul fun ⟨κ, hκ⟩ ↦ fixed ⟨κ, κ.2, hκ⟩
  obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
  obtain ⟨b, c, -, quotient⟩ := IsFractionRing.div_surjective (J.chartRing v) a
  have eq : b.1 / c.1 = a := congr(($quotient).1)
  obtain ⟨b_ne, c_ne⟩ : b ≠ 0 ∧ c ≠ 0 := by
    simpa [← eq] using O.valuation.ne_zero_iff.1 (size.trans_ne (O.valuation.ne_zero_iff.2 ne))
  obtain ⟨l, f, hf, rfl⟩ := exists_eq_pow_mul b_ne
  obtain ⟨m, g, hg, rfl⟩ := exists_eq_pow_mul c_ne
  exact ⟨l - m, by simp [← size, ← eq, zpow_sub₀, NeZero.ne p, h.valuation_eq_one, hf, hg]⟩

/-- At a Gauss place `p` is a uniformiser of the fixed field of inertia: an element fixed by inertia
that lies in the maximal ideal has `|y| ≤ |p|`. -/
theorem valuation_le_of_fixed {y : T.FunctionField}
    (fixed : y ∈ FixedPoints.subfield (T.placeInertia O) T.FunctionField)
    (lt : O.valuation y < 1) : O.valuation y ≤ O.valuation p := by
  obtain rfl | ne := eq_or_ne y 0
  · simp
  obtain ⟨i, size⟩ := h.exists_zpow_eq ne fixed
  have pos : 0 < i := h.zpow_strictAnti.lt_iff_gt.1 (by simpa [← size] using lt)
  simpa [← size] using h.zpow_strictAnti.antitone (show 1 ≤ i from pos)

/-- The function field is algebraic over the lowest level, so each nonzero value has a power that is
a power of `|p|`. -/
theorem exists_pow_eq_zpow {x : O.ValueGroup} (ne : x ≠ 0) :
    ∃ m > 0, ∃ i : ℤ, x ^ m = O.valuation p ^ i := by
  obtain ⟨y, rfl⟩ := O.valuation_surjective x
  obtain ⟨m, pos, a, value : O.valuation y ^ m = O.valuation a.1⟩ :=
    O.exists_valuation_pow_eq (F := K₀) (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨i, size⟩ := h.exists_zpow_eq (O.valuation.ne_zero_iff.1 (value ▸ pow_ne_zero m ne))
    fun κ ↦ a.2 ⟨κ, κ.2.1⟩
  exact ⟨m, pos, i, by simp [value, ← size]⟩

/-- A valuation ring `O` over the generic point modulo `p` has rank at most one. -/
theorem mulArchimedean : MulArchimedean O.ValueGroup where
  arch x y large := by
    -- Let `x > 1`, and write `x ^ m = |p| ^ i` and `y ^ k = |p| ^ j`. Then `j` is negative.
    obtain small | one_lt := le_or_gt x 1
    · exact ⟨0, by simpa⟩
    obtain ⟨m, hm, i, hi⟩ := h.exists_pow_eq_zpow (zero_lt_one.trans one_lt).ne'
    obtain ⟨k, hk, j, hj⟩ := h.exists_pow_eq_zpow (zero_lt_one.trans large).ne'
    have neg : j < 0 :=
      h.zpow_strictAnti.lt_iff_gt.1 (by simpa [← hj] using one_lt_pow₀ large hk.ne')
    have exponent : j * |i| ≤ i := by nlinarith [neg_abs_le i, abs_nonneg i]
    use k * i.natAbs
    calc x ≤ O.valuation p ^ i := (le_self_pow one_lt.le hm.ne').trans_eq hi
      _ ≤ O.valuation p ^ (j * |i|) := h.zpow_strictAnti.antitone exponent
      _ = y ^ (k * i.natAbs) := by rw [zpow_mul, ← hj, ← i.natCast_natAbs, zpow_natCast, pow_mul]

variable (J) in
/-- A form `F` has finitely many conjugates `κ F` under the deck group. So one exponent `m` gives
`|κ F| ^ m ≤ |p| ^ i` for all conjugates with `|κ F| < 1`, the values being taken at the generic
point of the chart. Such powers clear denominators in the maximum principle. -/
theorem exists_pow_le (F : T.formRing) (i : ℕ) : ∃ m : ℕ, ∀ κ ∈ 𝒦,
    O.valuation (J.ξ (κ • F)) < 1 → O.valuation (J.ξ (κ • F)) ^ m ≤ O.valuation p ^ i := by
  -- All large exponents serve for one function `a`.
  have := h.mulArchimedean
  have each (a) : ∀ᶠ m in .atTop, O.valuation a < 1 → O.valuation a ^ m ≤ O.valuation p ^ i :=
    Filter.eventually_imp_distrib_left.2 fun lt ↦ by
      simpa [mul_inv_le_iff₀, zero_lt_iff, NeZero.ne p] using
        O.valuation.eventually_pow_mul_le_one lt (p ^ i)⁻¹
  exact ((finite_orbit_deckGroup F).eventually_all.2 fun G _ ↦ each (J.ξ G)).exists.imp
    fun _ all κ hκ ↦ all _ ⟨⟨κ, hκ⟩, rfl⟩

open Pointwise in
/-- A symmetry that keeps a Gauss place is an isometry of the function field. -/
theorem valuation_smul (keeps : ψ ∈ MulAction.stabilizer T.Symmetry (O : Set T.FunctionField)) (a) :
    O.valuation (ψ • a) = O.valuation a := by
  -- The valuation `|ψ ·|` has the same ring as `|·|`, so the two are equivalent.
  let π := MulSemiringAction.toRingHom _ T.FunctionField ψ
  have equiv : O.valuation.IsEquiv (O.valuation.comap π) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ by
      simpa using! (MulAction.mem_stabilizer_set.1 keeps x).symm
  -- A power of `a` has the value of a power of `p`, which `ψ` fixes.
  obtain rfl | ne := eq_or_ne a 0
  · simp
  obtain ⟨m, pos, i, size⟩ := h.exists_pow_eq_zpow (O.valuation.ne_zero_iff.2 ne)
  have moved : O.valuation (π (a ^ m)) = O.valuation (π (p ^ i)) :=
    equiv.eq_iff.1 (by simpa using size)
  simpa [← size, pow_left_inj₀, pos.ne'] using! moved

/-- All Gauss places agree on the lowest level. -/
theorem comap_eq {V} (h' : T.IsGaussPlace v V) :
    O.comap (algebraMap K₀ _) = V.comap (algebraMap K₀ _) := by
  have le {V V'} (h : T.IsGaussPlace v V) (h' : T.IsGaussPlace v V') (a : K₀)
      (mem : a.1 ∈ V) : a.1 ∈ V' := by
    obtain ⟨f, g, not_dvd, eq⟩ := h.exists_mul_eq_of_mem (Classical.arbitrary _) a mem
    simpa [← eq, h'.valuation_eq_one not_dvd] using
      V'.valuation_le_one ⟨_, h'.chartRing_le f.2⟩
  exact le_antisymm (le h h') (le h' h)

/-- **Gauss places are conjugate** under the Galois group `𝒦`, as they agree on its invariants. -/
theorem exists_comap_eq {V} (gauss : T.IsGaussPlace v V) :
    ∃ κ ∈ 𝒦, O.comap (MulSemiringAction.toRingHom _ _ κ) = V :=
  have ⟨κ, same⟩ := ValuationSubring.exists_comap_toRingHom_eq
    (FunctionField.isLocallyConstant_smul (H := 𝒦)) rfl (gauss.comap_eq h)
  ⟨κ, κ.2, same⟩

/-! ### The gradient -/

local notation "𝐝" => gradient J

/-- **Integral Taylor coefficients.** A member of `O` that inertia fixes has a Taylor series with
coefficients in `O`. -/
theorem coeff_taylor_mem {a} (fixed : a ∈ FixedPoints.subfield (T.placeInertia O) T.FunctionField)
    (mem : a ∈ O) (α) : coeff α (taylor J a) ∈ O := by
  -- The chart ring `𝒪` lies in the ring `A` of invariants in `O`, by an inclusion `g`.
  let A := O.comap (algebraMap K₀ _)
  let g : 𝒪 →+* A := (algebraMap 𝒪 K₀).codRestrict _ fun a ↦ h.chartRing_le a.2
  have injective : Function.Injective g := fun _ _ eq ↦ Subtype.ext congr($eq.1.1)
  -- Members of `A` are fractions with denominators `w` prime to `p`, which are units in `A`. So `A`
  -- is a localisation of `𝒪`.
  have fraction (b : A) : ∃ f w, IsUnit (g w) ∧ b * g w = g f := by
    obtain ⟨f, w, not_dvd, eq⟩ := h.exists_mul_eq_of_mem J b b.2
    have one : A.valuation (g w) = 1 :=
      (O.valuation_comap_eq_one_iff _).2 (h.valuation_eq_one not_dvd)
    exact ⟨f, w, (A.valuation_eq_one_iff _).2 one, Subtype.ext (Subtype.ext eq)⟩
  have etale : g.FormallyEtale := .of_fractions injective fraction
  -- The integers `R` of the inertia field, among them `a`, are unramified over `A`. They lie in
  -- `O`.
  let R := O.inertiaIntegers K₀ 𝒦
  have inertia : (algebraMap A R).FormallyUnramified := RingHom.formallyUnramified_algebraMap.2
    (O.formallyUnramified_inertiaIntegers K₀ FunctionField.isLocallyConstant_smul)
  have a_mem : a ∈ R := ⟨mem, fun ⟨κ, hκ⟩ ↦ fixed ⟨κ, κ.2, hκ⟩⟩
  -- So `R` is unramified over `𝒪`, and holds the Taylor coefficients of its members.
  have le : 𝒪 ≤ R.toSubring := fun b hb ↦ (algebraMap A R (g ⟨b, hb⟩)).2
  have unramified : (Subring.inclusion le).FormallyUnramified :=
    etale.formallyUnramified.comp inertia
  exact (CongruenceTower.coeff_taylor_mem (v := v) unramified a_mem α).1

omit [T.GoodReduction v] in
/-- **A symmetry scales norms by its Jacobian.** Let the first coordinate of the chart `J'` be a
largest one at the translate `ξ ψ`. Then its size is `|det u| ^ k`, for the Jacobian matrix `u` of
`ψ` in the charts `J` and `J'` and the weight `k`. -/
theorem norm_translate_eq {J' : T.WronskianChart}
    (largest : O.valuation (J.ξ (ψ • T.coord (J' 0))) = (J.ξ.translate ψ).norm O) :
    (J.ξ.translate ψ).norm O = O.valuation (jacobian J J' ψ).det ^ T.weight := by
  -- Take sizes in the transformation law of the Wronskians. Monomials have the largest size.
  set N := (J.ξ.translate ψ).norm O
  let ℓ := (D.dim + 1) * T.weight
  have unit : O.valuation (J.ξ (ψ • J'.monomial T.coord)) = N ^ (ℓ + 1) :=
    valuation_monomial (ξ := J.ξ.translate ψ) largest
  have one : O.valuation (J.ξ (J.monomial T.coord)) = 1 := by
    simpa [h.norm_eq] using valuation_monomial (ξ := J.ξ) (O := O) (by simp [h.norm_eq])
  have law := congr(O.valuation $(det_jacobian_pow_mul_monomial_eq J (ψ := ψ) J'))
  rw [map_mul, map_mul, map_pow, map_pow, largest, unit, one, mul_one, pow_succ'] at law
  exact (mul_right_cancel₀ (pow_ne_zero _ norm_ne_zero) law).symm

variable (J) in
/-- Inertia at a Gauss place satisfies `IsLogBase`, the hypotheses under which the different is
bounded: it preserves `O` and commutes with the gradient, and `|∂a / ∂tᵢ| ≤ |a|` holds on its
fixed field. -/
theorem isLogBase : O.IsLogBase 𝐝 (T.placeInertia O) where
  smul_mem κ _ := (O.smul_mem_iff_of_mem_inertia κ.2.2).2
  apply_smul := fun ⟨_, deck, _⟩ ↦ gradient_smul_of_mem J deck
  apply_le {a} fixed i := by
    -- The function `a` has the value of some `p ^ l`, and `a / p ^ l` an integral Taylor series.
    obtain rfl | ne := eq_or_ne a 0
    · simp
    obtain ⟨l, size⟩ := h.exists_zpow_eq ne fixed
    have stays : a / p ^ l ∈ FixedPoints.subfield (T.placeInertia O) T.FunctionField :=
      div_mem fixed (zpow_mem (natCast_mem _ p) l)
    have integral : 𝐝 i (a / p ^ l) ∈ O := gradient_mem (S := O.toSubring)
      (h.coeff_taylor_mem (J := J) stays (O.div_mem_of_valuation_le size.ge)) i
    -- This derivative is that of `a`, divided by `p ^ l`.
    rw [← size, O.valuation_le_iff_div_mem (zpow_ne_zero l (NeZero.ne _))]
    simpa [div_eq_inv_mul, ← zpow_neg, Derivation.leibniz_zpow] using integral

end IsGaussPlace

end HermitianDatum.CongruenceTower
