import Lib.Polynomial.Derivative.Bivariate
import Lib.Curve.PlaneModel.Degree
import Lib.Curve.Divisor.LinearSystem
import Lib.Curve.PlaneModel.Basic
import Lib.Curve.Divisor.RiemannRoch
import Lib.Field.FiniteExtension.TraceDual

/-!
# Monic plane models of a function field

This file treats the equation of a plane curve as a polynomial in `Y` with coefficients in `k[X]`.
Let `K/k` be a field extension and `G(t, y) = 0` an irreducible equation between elements of `K`,
with `t` transcendental over `k`. A plane model whose equation is monic in `Y` is called a monic
plane model (`IsMonicPlaneModel`); it carries the differential `dt / G_Y` (`form`).

In a function field the equation can be taken monic if `y` is regular wherever `t` is, because `y`
is then integral over `k[t]` (`exists_monic_isIrreducibleEquation`). Up to a nonzero factor in
`k(t)` the equation is the minimal polynomial of `y` (`IsIrreducibleEquation.associated_minpoly`).
Its zeros in `k²` are the pairs of values at places
(`evalEval_eq_zero_iff`). In a function field over a perfect field `k`, if `dt ≠ 0`, then `y` is a
simple root, and `dy / dt = -G_X / G_Y`. These facts are used for Euler's lemma (`Charts.Adjoint`)
and for the slope of the plane curves of `New.Corollaries.Mordell.Model`.
-/

open Polynomial Bivariate IntermediateField

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Let `s` lie in an intermediate ring `A` and have the image `t` in `K`. Substituting `s` for `X`
in `u`, and evaluating the resulting polynomial over `A` at `y`, gives `u(t, y)`. -/
theorem aeval_map_eq_aevalAeval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra R K]
    [Algebra A K] [IsScalarTower R A K] (s : A) (y : K) (u : R[X][Y]) :
    aeval y (u.map (aeval s).toRingHom) = aevalAeval (algebraMap A K s) y u := by
  rw [aeval_def, eval₂_map, aevalAeval_eq_eval₂]
  exact congrArg (eval₂ · y u) (RingHom.ext fun p ↦ (aeval_algebraMap_apply K s p).symm)

variable {G : k[X][Y]} {t y : K}

/-- The value of `G(t, y)` at a place where `t` and `y` have the values `a` and `b` is `G(a, b)`. -/
theorem aevalAeval_mem_fibre {P : Place k K} {a b : k} (ha : P ∈ fibre k t a)
    (hb : P ∈ fibre k y b) (G : k[X][Y]) : P ∈ fibre k (aevalAeval t y G) (G.evalEval a b) := by
  rw [← aeval_equivMvPolynomial, ← eval_equivMvPolynomial]
  exact Place.aeval_mem_fibre (Fin.forall_fin_two.2 ⟨ha, hb⟩) _

/-! ### Equations as polynomials in `Y` -/

/-- If `t` is transcendental and `y` is regular wherever `t` is, they satisfy an irreducible
equation that is monic in `Y`. -/
theorem exists_monic_isIrreducibleEquation [IsFunctionField k K] (ht : Transcendental k t)
    (regular : ∀ P : Place k K, P.1 t ≤ 1 → P.1 y ≤ 1) :
    ∃ G : k[X][Y], G.Monic ∧ IsIrreducibleEquation (equivMvPolynomial k G) t y := by
  -- Take the minimal polynomial over `k[X]`, which acts through `t`.
  let := (aeval t : k[X] →ₐ[k] K).toAlgebra
  have integral : IsIntegral k[X] y :=
    isIntegral_iff_valuation_le_one.2 fun P finite ↦ regular P (aeval_X (R := k) t ▸ finite X :)
  refine ⟨minpoly k[X] y, minpoly.monic integral, (minpoly.irreducible integral).map _, ht, ?_⟩
  rw [aeval_equivMvPolynomial, aevalAeval_eq_eval₂]
  exact minpoly.aeval k[X] y

namespace IsIrreducibleEquation

variable (hG : IsIrreducibleEquation (equivMvPolynomial k G) t y)
include hG

/-- A polynomial in `k[X][Y]` vanishes at `(t, y)` if and only if it is a multiple of `G`. -/
theorem aevalAeval_eq_zero_iff_dvd_of_irreducible {u : k[X][Y]} : aevalAeval t y u = 0 ↔ G ∣ u := by
  rw [← aeval_equivMvPolynomial, hG.aeval_eq_zero_iff_dvd, map_dvd_iff]

/-- The equation `G(t, y) = 0`, for `G` as a polynomial in `Y` over `k[X]`. -/
theorem aevalAeval_eq_zero : aevalAeval t y G = 0 :=
  hG.aevalAeval_eq_zero_iff_dvd_of_irreducible.2 dvd_rfl

/-- The points of the plane curve `G = 0` in `k²` are the pairs of values of `t` and `y` at the
places where both have a value in `k`. -/
theorem evalEval_eq_zero_iff [IsFunctionField k K] {a b : k} :
    G.evalEval a b = 0 ↔ ∃ P ∈ fibre k t a, P ∈ fibre k y b := by
  refine ⟨fun root ↦ ?_, fun ⟨P, ha, hb⟩ ↦ ?_⟩
  · simpa using hG.exists_mem_fibre ((eval_equivMvPolynomial ..).trans root)
  · rw [← fibre.value_eq (aevalAeval_mem_fibre ha hb G), hG.aevalAeval_eq_zero, map_zero]

/-- Up to a nonzero factor in `k(t)`, the polynomial `G(t, Y)` is the minimal polynomial of `y` over
`k(t)`. -/
theorem associated_minpoly :
    Associated (minpoly k⟮t⟯ y) (G.map (aeval (AdjoinSimple.gen k t)).toRingHom) := by
  have gen : Transcendental k (AdjoinSimple.gen k t) := mt isAlgebraic_iff.1 hG.transcendental
  refine associated_of_dvd_of_natDegree_le
    (minpoly.dvd _ _ ((aeval_map_eq_aevalAeval ..).trans hG.aevalAeval_eq_zero))
    ((Polynomial.map_ne_zero_iff (transcendental_iff_injective.1 gen)).2
      (ne_zero_of_map hG.irreducible.ne_zero)) ?_
  grw [natDegree_map_le, hG.natDegree_minpoly, degreeOf_one_equivMvPolynomial]

/-- If `G` is monic in `Y`, then `G(t, Y)` is the minimal polynomial of `y` over `k(t)`. -/
theorem map_eq_minpoly (monic : G.Monic) :
    G.map (aeval (AdjoinSimple.gen k t)).toRingHom = minpoly k⟮t⟯ y :=
  eq_of_monic_of_associated (monic.map _) (minpoly.monic hG.isIntegral) hG.associated_minpoly.symm

end IsIrreducibleEquation

/-! ### Implicit differentiation -/

section Separating

variable [PerfectField k] [IsFunctionField k K] {H : MvPolynomial (Fin 2) k}
    (hH : IsIrreducibleEquation H t y)
  (ht : diff k t ≠ 0)
include hH ht

/-- In a function field over a perfect field, if `dt ≠ 0`, that is, `t` is separating, then `y` is a
simple root of its equation: `H_Y(t, y) ≠ 0`. -/
theorem IsIrreducibleEquation.aeval_pderiv_ne_zero : (H.pderiv 1).aeval ![t, y] ≠ 0 := by
  obtain ⟨G, rfl⟩ := (equivMvPolynomial k).surjective H
  have separable : IsSeparable k⟮t⟯ y := (isSeparating_iff_diff_ne_zero.2 ht).separable.1 y
  rw [pderiv_one_equivMvPolynomial, aeval_equivMvPolynomial, ← AdjoinSimple.algebraMap_gen k t,
    ← aeval_map_eq_aevalAeval, ← derivative_map]
  exact (hH.associated_minpoly.separable separable).aeval_derivative_ne_zero
    ((aeval_map_eq_aevalAeval ..).trans hH.aevalAeval_eq_zero)

/-- In a function field over a perfect field, if `dt ≠ 0`, the slope on a plane curve `H = 0` is
`dy / dt = -H_X / H_Y`. -/
theorem IsIrreducibleEquation.derivation_eq_neg_pderiv_div_pderiv :
    derivation k t y = -(H.pderiv 0).aeval ![t, y] / (H.pderiv 1).aeval ![t, y] := by
  rw [eq_div_iff (hH.aeval_pderiv_ne_zero ht), eq_neg_iff_add_eq_zero, add_comm, mul_comm]
  simpa [hH.aeval_eq_zero, derivation_self ht] using
    ((derivation k t).map_aeval_eq_sum_pderiv ![t, y] H).symm

end Separating

/-! ### Monic models -/

/-- A monic plane model: a plane model `G(t, y) = 0` of `K/k` whose equation is monic in `Y`. Then
`y` is integral over `k[t]`, so the affine curve is a finite cover of the `t`-line. -/
structure IsMonicPlaneModel (G : k[X][Y]) (t y : K) :
    Prop extends IsPlaneModel (equivMvPolynomial k G) t y where
  monic : G.Monic

namespace IsMonicPlaneModel

/-- The partial derivative `G_Y` of the equation, evaluated at `(t, y)`. -/
noncomputable abbrev derivY (_ : IsMonicPlaneModel G t y) : K := aevalAeval t y G.derivative

/-- The differential `dt / G_Y`. If `G_Y(t, y) ≠ 0`, as in characteristic zero, it is the Poincaré
residue, which generates the dualising sheaf of the affine plane curve `G(t, y) = 0`. Otherwise it
is zero, as `0⁻¹ = 0`. -/
noncomputable def form (hG : IsMonicPlaneModel G t y) : Ω[K⁄k] := hG.derivY⁻¹ • diff k t

variable (hG : IsMonicPlaneModel G t y)

section Integral

variable {R : Type*} [CommRing R] [Algebra R k] [Algebra R K] [IsScalarTower R k K]
  (G_mem : G ∈ lifts (mapRingHom (algebraMap R k)))
include hG G_mem

/-- If the monic equation of `t` and `y` has its coefficients in `R`, then `y` is integral over each
`R`-algebra whose image contains `t`. -/
theorem isIntegral_of_mem_lifts {A : Type*} [CommRing A] [Algebra R A] [Algebra A K]
    [IsScalarTower R A K] (s : A) (hs : algebraMap A K s = t) : IsIntegral A y := by
  -- It is a root of the monic polynomial `G(s, Y)`.
  obtain ⟨G, rfl, -, monic⟩ := lifts_and_natDegree_eq_and_monic G_mem hG.monic
  have root : aeval y (G.map (aeval s).toRingHom) = 0 := by
    rw [← hG.aevalAeval_eq_zero, aevalAeval_map_algebraMap, aeval_map_eq_aevalAeval, hs]
  exact ⟨_, monic.map _, root⟩

/-- If the monic equation of `t` and `y` has its coefficients in `R`, then `R[t, y]` is integral
over `R[t]`. -/
theorem adjoin_le_integralOver : Algebra.adjoin R {t, y} ≤ integralOver R {t} :=
  Algebra.adjoin_le <| Set.pair_subset (subset_integralOver rfl) <|
    hG.isIntegral_of_mem_lifts G_mem ⟨t, Algebra.self_mem_adjoin_singleton R t⟩ rfl

end Integral

/-- The function `G_Y(t, y)` is the derivative at `y` of the minimal polynomial of `y` over
`k(t)`. -/
theorem derivY_eq_aeval_minpoly : hG.derivY = aeval y (minpoly k⟮t⟯ y).derivative := by
  rw [← hG.map_eq_minpoly hG.monic, derivative_map, aeval_map_eq_aevalAeval,
    AdjoinSimple.algebraMap_gen]

variable [CharZero k]

/-- In characteristic zero `t` is separating, so `G_Y(t, y) ≠ 0`. -/
theorem derivY_ne_zero : hG.derivY ≠ 0 := by
  have := hG.isFunctionField
  simpa only [pderiv_one_equivMvPolynomial, aeval_equivMvPolynomial] using
    hG.aeval_pderiv_ne_zero hG.transcendental.diff_ne_zero

theorem form_ne_zero : hG.form ≠ 0 :=
  have := hG.isFunctionField
  smul_ne_zero (inv_ne_zero hG.derivY_ne_zero) hG.transcendental.diff_ne_zero

theorem derivY_smul_form : hG.derivY • hG.form = diff k t :=
  smul_inv_smul₀ hG.derivY_ne_zero _

end IsMonicPlaneModel

end Curve
