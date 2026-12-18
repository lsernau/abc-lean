import Lib.Curve.Extension.Fibre
import Lib.Curve.PlaneModel.Monic
import Lib.StableReduction.Models.Cover

/-!
# Euler's lemma for regular differentials

This file shows that `dx / G_Y` divides all regular integral differentials on a plane curve
`G(x, y) = 0` that is monic in `y`. Here `L / K` is a function field of one variable over an
algebraically closed field of characteristic zero. The *Gauss points* of `x` over a valuation ring
`W` of `K` extend the Gauss valuation of `K(x)` to `L`.

Let `G` have its coefficients in `W`. If `η dx` is regular where `x` is finite and `η` is integral
at the Gauss points of `x`, then `f = G_Y η` lies in `W[x, y]`
(`IsMonicPlaneModel.mem_adjoin_of_smul_form_regular`). Indeed `W[x, y] / G_Y` is the dual of
`W[x, y]` for the trace to `K(x)`, and the traces of the `η z`, `z ∈ W[x, y]`, are polynomials in
`x` by Dedekind's bound: at a place of ramification index `e` where `x` is finite, the different of
`L / K(x)` vanishes to order at least `e - 1` (`Place.valuation_le_of_mem_differentIdeal`). So does
`G_Y`, which lies in the different (`IsMonicPlaneModel.valuation_derivY_le`); for separating `x`
these two facts hold in every characteristic. So `dx / G_Y` has no zero where `x` is finite
(`IsMonicPlaneModel.ordForm_form_nonpos`). `Families.Polarization` uses this to compare plane
charts.

Reference: Serre, Local Fields, 1979, ch. III, §6, Lemma 2 and Proposition 13; Dedekind, Weber,
1882.
-/

open FunctionField Polynomial IntermediateField WithZero
open scoped Algebra IntermediateField.algebraAdjoinAdjoin Polynomial.Bivariate nonZeroDivisors

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L]
  [IsFunctionField K L] {x y f η : L} {G : K[X][Y]}

omit [IsAlgClosed K] [CharZero K] [IsFunctionField K L] in
/-- The function `y` generates `L` as an algebra over `K(x)`. -/
theorem IsMonicPlaneModel.algebraAdjoin_snd_eq_top (hG : IsMonicPlaneModel G x y) :
    Algebra.adjoin K⟮x⟯ {y} = ⊤ :=
  Algebra.adjoin_eq_top_of_primitive_element hG.isIntegral.isAlgebraic
    (adjoin_pair_eq_top_iff.1 hG.adjoin_eq_top)

/-! ### Dedekind's bound for the different -/

section Different

variable [FiniteDimensional K⟮x⟯ L] [Algebra.IsSeparable K⟮x⟯ L]

-- The integral closure of `K[x]` in `L` is a Dedekind domain, finite over `K[x]`.
local instance : SMul K[x] (integralClosure K[x] L) := Algebra.toSMul

local instance : IsScalarTower K[x] (integralClosure K[x] L) L := .of_algebraMap_eq' rfl

local instance : IsDedekindDomain (integralClosure K[x] L) :=
  integralClosure.isDedekindDomain _ K⟮x⟯ L

local instance : IsFractionRing (integralClosure K[x] L) L :=
  integralClosure.isFractionRing_of_finite_extension K⟮x⟯ L

local instance : Module.Finite K[x] (integralClosure K[x] L) :=
  IsIntegralClosure.finite _ K⟮x⟯ L _

omit [IsFunctionField K L] [IsAlgClosed K] [CharZero K] in
/-- **Dedekind's bound.** Let `L / K(x)` be finite and separable, and let `x - x(Q)` have order `e`
at a place `Q` where `x` is finite. Then the different of the integral closure of `K[x]` in `L`
vanishes at `Q` to order at least `e - 1`. -/
theorem Place.valuation_le_of_mem_differentIdeal (hx : Transcendental K x) {Q : Place K L}
    (hQ : Q.1 x ≤ 1) {d : integralClosure K[x] L} (hd : d ∈ differentIdeal K[x] _) :
    Q.1 d ≤ exp (1 - Q.ord (x - algebraMap K L (Q.value x))) := by
  -- The place `Q` is a prime `P` of the integral closure, and `P ^ e` divides the prime
  -- `(x - x(Q))`.
  set a := Q.value x
  let t : K[x] := ⟨x, Algebra.self_mem_adjoin_singleton K x⟩ - algebraMap K _ a
  have irreducible : Irreducible t := by
    simpa [t] using
      (MulEquiv.irreducible_iff (algEquivOfTranscendental K x hx)).2 (irreducible_X_sub_C a)
  have := PrincipalIdealRing.isMaximal_of_irreducible irreducible
  obtain ⟨e, he⟩ : ∃ e : ℕ, Q.ord (x - algebraMap K L a) = e := Int.eq_ofNat_of_zero_le <|
    Q.valuation_le_one_iff.1 (Q.ring.sub_mem hQ (Q.algebraMap_mem_ring a))
  obtain ⟨P : IsDedekindDomain.HeightOneSpectrum (integralClosure K[x] L), eq⟩ :=
    Q.exists_ofPrime_eq hQ
  have order (b : integralClosure K[x] L) (n : ℕ) :
      Q.1 b ≤ exp (-n : ℤ) ↔ P.asIdeal ^ n ∣ .span {b} := by
    rw [← eq, ← P.intValuation_le_pow_iff_dvd, ← P.valuation_of_algebraMap (K := L)]
    rfl
  have ramified : P.asIdeal ^ e ∣ .span {algebraMap _ _ t} := by
    simpa [← order, t, he] using
      (Q.valuation_eq_exp_neg_ord (sub_algebraMap_ne_zero_of_transcendental hx a)).le
  have dedekind : P.asIdeal ^ (e - 1) ∣ differentIdeal K[x] _ :=
    pow_sub_one_dvd_differentIdeal_aux _ K⟮x⟯ L (p := .span {t}) P.asIdeal
      (by simpa using irreducible.ne_zero) (by simpa [Ideal.map_span] using ramified)
  grw [(order d _).2 (dedekind.trans (Ideal.dvd_span_singleton.2 hd)), exp_le_exp]
  omega

/-- If `η dx` is regular wherever `x` is, the trace of `η` to `K(x)` is a polynomial in `x`. -/
theorem exists_aeval_eq_trace (hx : Transcendental K x)
    (regular : ∀ Q : Place K L, Q.1 x ≤ 1 → 0 ≤ Q.ordForm (η • diff K x)) :
    ∃ p : K[X], aeval (AdjoinSimple.gen K x) p = Algebra.trace K⟮x⟯ L η := by
  -- The poles of `η` have order at most `e - 1`, so `η` lies in the inverse of the different.
  let B := integralClosure K[x] L
  have dual : η ∈ FractionalIdeal.dual K[x] K⟮x⟯ (1 : FractionalIdeal B⁰ L) := by
    have different := coeIdeal_differentIdeal K[x] K⟮x⟯ L B
    rw [← inv_eq_iff_eq_inv.2 different, FractionalIdeal.mem_inv_iff (by simp [different])]
    rintro _ ⟨d, hd, rfl⟩
    have no_pole : η * d ∈ B := mem_integralOver fun Q hQ ↦ by
      grw [map_mul, (Q.ordForm_smul_nonneg_iff hx.diff_ne_zero).1 (regular Q hQ),
        Q.ordForm_diff_eq_ord_sub_value hx,
        Q.valuation_le_of_mem_differentIdeal hx hQ hd, ← exp_add]
      simp
    exact (FractionalIdeal.mem_one_iff _).2 ⟨⟨_, no_pole⟩, rfl⟩
  obtain ⟨⟨_, mem⟩, trace_eq⟩ :=
    (FractionalIdeal.mem_dual one_ne_zero).1 dual 1 (FractionalIdeal.one_mem_one _)
  obtain ⟨p, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval K x).le mem
  exact ⟨p, by simpa [Subtype.ext_iff] using trace_eq⟩

omit [IsFunctionField K L] [IsAlgClosed K] [CharZero K] in
/-- On a monic plane model `G(x, y) = 0` with `x` separating, let `x - x(Q)` have order `e` at a
place `Q` where `x` is finite. Then `G_Y` vanishes at `Q` to order at least `e - 1`. -/
theorem IsMonicPlaneModel.valuation_derivY_le (hG : IsMonicPlaneModel G x y) {Q : Place K L}
    (hQ : Q.1 x ≤ 1) : Q.1 hG.derivY ≤ exp (1 - Q.ord (x - algebraMap K L (Q.value x))) := by
  -- `G(x, Y)` is the minimal polynomial of the integral generator `y`, so `G_Y` is in the
  -- different.
  let b : integralClosure K[x] L :=
    ⟨y, hG.adjoin_le_integralOver ⟨G, by simp⟩ (Algebra.subset_adjoin (by simp))⟩
  have minpoly_eq : minpoly K⟮x⟯ y = (minpoly K[x] b).map (algebraMap _ _) :=
    minpoly.isIntegrallyClosed_eq_field_fractions K⟮x⟯ L (Algebra.IsIntegral.isIntegral b)
  have derivative_eq : hG.derivY = aeval b (minpoly K[x] b).derivative := by
    rw [hG.derivY_eq_aeval_minpoly, minpoly_eq, derivative_map, aeval_map_algebraMap]
    exact aeval_algebraMap_apply L b _
  rw [derivative_eq]
  exact Q.valuation_le_of_mem_differentIdeal hG.transcendental hQ
    (aeval_derivative_mem_differentIdeal _ K⟮x⟯ L b hG.algebraAdjoin_snd_eq_top)

end Different

namespace IsMonicPlaneModel

variable (hG : IsMonicPlaneModel G x y)
  (regular : ∀ Q : Place K L, Q.1 x ≤ 1 → 0 ≤ Q.ordForm (f • hG.form))
include regular

/-- **Euler's lemma**, in a form for differentials. Let `G` have its coefficients in a valuation
ring `W` of `K`. If `f dx / G_Y`
is regular at every place where `x` is finite, and `f / G_Y` is integral at the Gauss points of `x`
over `W`, then `f` lies in `W[x, y]`. -/
theorem mem_adjoin_of_smul_form_regular {W : ValuationSubring K}
    (G_mem : G ∈ lifts (mapRingHom (algebraMap W K)))
    (integral : ∀ V : ConstantReduction W L, V.IsGauss x → f / hG.derivY ∈ V.ring) :
    f ∈ Algebra.adjoin W {x, y} := by
  -- Let `A = W[x]`. The dual of `A[y]` for the trace form is `A[y] / G_Y`. So it is enough that for
  -- `η = f / G_Y` and all `z ∈ A[y]` the trace of `η z` lies in `A`.
  have := finiteDimensional_adjoin hG.transcendental
  simp only [form, smul_smul, ← div_eq_mul_inv] at regular
  set η := f / hG.derivY
  let t := AdjoinSimple.gen K x
  let A := Algebra.adjoin W {t}
  have ring_eq : Algebra.adjoin W {x, y} = (Algebra.adjoin A {y}).restrictScalars W := by
    simp [A, t, ← Algebra.adjoin_algebraMap_image_union_eq_adjoin_adjoin, Set.pair_comm]
  -- The ring `A` is normal with the fraction field `K(x)`, and `y` is integral over it.
  have ht : Transcendental K t := mt isAlgebraic_iff.1 hG.transcendental
  have : IsIntegrallyClosed A :=
    .of_equiv (algEquivOfTranscendental W t (ht.restrictScalars W.subtype_injective)).toRingEquiv
  have : IsFractionRing A K⟮x⟯ :=
    A.isFractionRing_of_adjoin_eq_top (adjoin_gen_eq_top K x) Algebra.subset_adjoin
  have hy : IsIntegral A y := hG.isIntegral_of_mem_lifts G_mem ⟨t, Algebra.subset_adjoin rfl⟩ rfl
  suffices η ∈ (Algebra.traceForm K⟮x⟯ L).dualSubmodule (Algebra.adjoin A {y}).toSubmodule by
    rw [traceForm_dualSubmodule_adjoin A K⟮x⟯ hG.algebraAdjoin_snd_eq_top hy,
      ← hG.derivY_eq_aeval_minpoly] at this
    obtain ⟨g, hg, eq : hG.derivY⁻¹ * g = f / hG.derivY⟩ := this
    obtain rfl : g = f := by grind [hG.derivY_ne_zero]
    exact ring_eq.ge hg
  -- As `z` is integral over `W[x]`, the form `η z dx` is regular where `x` is finite.
  intro z hz
  replace hz : z ∈ integralOver W {x} := hG.adjoin_le_integralOver G_mem (ring_eq.ge hz)
  obtain ⟨p, hp⟩ := exists_aeval_eq_trace hG.transcendental (η := η * z) fun Q hQ ↦ by
    rw [mul_comm, mul_smul]
    exact Q.le_ordForm_smul (Q.integralOver_subset hQ hz) le_rfl (regular Q hQ)
  -- This trace `p(x)` lies in the Gauss valuation ring `O` of `K(x)`, so the coefficients of `p`
  -- lie in `W`.
  obtain ⟨O, coefficients, extension⟩ := exists_liesOver_iff W hG.transcendental
  have product : IsIntegral O (η * z) := O.isIntegral_of_forall_liesOver <| by
    simpa [extension] using fun V hV ↦
      mul_mem (integral V hV) (V.liesOver.integralOver_subset hV.mem_ring hz)
  obtain ⟨c, hc : c.1 = Algebra.trace K⟮x⟯ L (η * z)⟩ :=
    IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := K⟮x⟯) product)
  obtain ⟨p, rfl⟩ := coefficients p (by simp [hp, ← hc])
  exact Submodule.mem_one.2 ⟨⟨_, aeval_mem_adjoin_singleton W t (p := p)⟩, by simpa using hp⟩

/-- Euler's lemma over `K`: if `f dx / G_Y` is regular at every place where `x` is finite, then `f`
lies in each `K`-algebra that contains `x` and `y`. -/
theorem mem_of_smul_form_regular {S : Subalgebra K L} (subset : {x, y} ⊆ (S : Set L)) : f ∈ S := by
  -- Take the trivial valuation ring `W = K`, for which all norms are at most one.
  let W : ValuationSubring K := ⊤
  have onto : Function.Surjective W.subtype := fun a ↦ ⟨⟨a, trivial⟩, rfl⟩
  have le_one : ∀ γ : W.ValueGroup, γ ≤ 1 := W.valuation_surjective.forall.2 (by simp [W])
  have polynomial : f ∈ Algebra.adjoin W {x, y} := hG.mem_adjoin_of_smul_form_regular regular
    (map_surjective _ (map_surjective _ onto) G) fun V _ ↦ V.norm_le_one_iff.1 (le_one _)
  exact Algebra.adjoin_le (S := S.restrictScalars W) subset polynomial

omit regular in
/-- The differential `form = dx / G_Y` has no zero at a place where `x` is finite. It may have a
pole there, if the plane curve is singular. -/
theorem ordForm_form_nonpos {Q : Place K L} (hQ : Q.1 x ≤ 1) : Q.ordForm hG.form ≤ 0 := by
  -- If `x` has ramification index `e` at `Q`, then `dx` has order `e - 1`, and `G_Y` at least that.
  have := finiteDimensional_adjoin hG.transcendental
  have ne := hG.derivY_ne_zero
  have dedekind : Q.1 hG.derivY ≤
      exp (1 - Q.ord (x - algebraMap K L (Q.value x))) := hG.valuation_derivY_le hQ
  rw [Q.valuation_eq_exp_neg_ord ne, exp_le_exp] at dedekind
  rw [form, Q.ordForm_smul (inv_ne_zero ne) hG.transcendental.diff_ne_zero,
    Q.ordForm_diff_eq_ord_sub_value hG.transcendental]
  linarith [Q.1.ord_inv hG.derivY]

end IsMonicPlaneModel

end Curve
