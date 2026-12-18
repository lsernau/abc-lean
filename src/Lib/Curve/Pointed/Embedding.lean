import Lib.Curve.Pointed.Monic
import Lib.StableReduction.Charts.Existence

/-!
# Critical points of Weierstrass equations

This file bounds the number of critical points of a plane model of a curve, and finds a second plane
model without critical points over given values. These are the ingredients for embedding a curve
minus a point by three functions; the embedding itself is not stated. Let `L / K` be a function
field of genus `g` over an algebraically closed field, with a place `x` and a uniformiser `t`. A
function is *monic* of order `k` if it is `t ^ (-k) + ⋯` and has no other pole. Monic functions `y`,
`a` of coprime orders `q`, `k` satisfy a *Weierstrass equation* `G(y, a) = a ^ q + ⋯ - y ^ k = 0` of
`a` over `y`. Its *different* is `∂G / ∂a`, and its *critical points* are the points of `G = 0`
where the different vanishes. Elsewhere `y` is a local coordinate. If `q ≠ 0` in `K`, there are at
most `q k` critical points (`Place.IsWeierstrassPair.encard_criticalPoints_le`).

Given finitely many values of `y`, there is a monic function `b`, of any order above `2 g` prime to
`q`, such that the equation of `y` over `b` has no critical point at which `y` takes one of these
values (`Place.IsMonic.exists_forall_criticalPoints_notMem`). For, by Riemann–Roch, a general `b`
separates the points of these fibres of `y` and is a local coordinate at each; so the roots of the
equation in the fibres can be counted. This is used for models with good reduction
(`Curve.Weierstrass.Good`) and for the charts of a complex curve (`Uniformization.Curve`).
-/

open Weierstrass WithZero
open Finsupp (single)

namespace Curve

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [IsFunctionField K L]
  {k q : ℕ} {t a y : L}

section Critical

variable {x P : Place K L} {e : Term q k → K} (pair : x.IsWeierstrassPair t y a e)
include pair

omit [IsAlgClosed K] in
/-- The critical points of the equation of `y` and `a` are the pairs of their values at the zeros of
the different. -/
theorem Place.IsWeierstrassPair.mem_criticalPoints_iff {v w : K} : (v, w) ∈ criticalPoints e ↔
    ∃ P ∈ fibre K y v ∩ fibre K a w, P.1 (different e y a) < 1 := by
  -- The solutions are the pairs of values at places, and there the different has its value.
  have zero_iff (P) (hP : P ∈ fibre K y v ∩ fibre K a w) :
      P.1 (different e y a) < 1 ↔ different e v w = 0 := by
    simpa only [different, Polynomial.coe_aevalAeval_eq_evalEval] using
      P.valuation_lt_one_iff_of_mem_fibre (aevalAeval_mem_fibre hP.1 hP.2 _)
  have root_iff : IsRoot e v w ↔ ∃ P, P ∈ fibre K y v ∩ fibre K a w :=
    evalEval_polynomial_eq_zero.symm.trans pair.isMonicPlaneModel.evalEval_eq_zero_iff
  grind [criticalPoints]

/-- **The Jacobian criterion**, in one direction. Let `y` and `a` be monic of coprime orders at the
place `x`, their
only pole, and let `e` be the coefficients of their Weierstrass equation. If `dy ≠ 0` has a zero
at a place `P ≠ x`, their values at `P` form a critical point of this equation. -/
theorem Place.IsWeierstrassPair.value_mem_criticalPoints (ne : P ≠ x)
    (ramified : P.ordForm (diff K y) ≠ 0) : (P.value y, P.value a) ∈ criticalPoints e := by
  -- The function `u = y - y(P)` has a multiple zero at `P`.
  have hy : y ∈ P.ring := pair.isMonic_fst.regular P ne
  have y_value := P.mem_fibre_value P.deg_eq_one hy
  have a_value := P.mem_fibre_value P.deg_eq_one (pair.isMonic_snd.regular P ne)
  obtain ⟨transcendental, _, _⟩ : IsSeparating K y :=
    isSeparating_iff_diff_ne_zero.2 fun zero ↦ ramified (by simp [zero])
  let u := y - algebraMap K L (P.value y)
  have pos : 0 < P.ord u :=
    (P.valuation_lt_one_iff (sub_algebraMap_ne_zero_of_transcendental transcendental _)).1 y_value
  have multiple : P.ord u ≠ 1 := mt P.ordForm_diff_of_ord_eq_one (by simpa [u])
  -- So the different vanishes there, by Dedekind's bound for the separating function `y`.
  have dedekind : P.1 (different e y a) ≤ exp (1 - P.ord u) := by
    simpa only [different] using pair.isMonicPlaneModel.valuation_derivY_le hy
  exact pair.mem_criticalPoints_iff.2
    ⟨P, ⟨y_value, a_value⟩, dedekind.trans_lt (exp_lt_exp.2 (show _ < 0 by omega))⟩

variable (unit : (q : K) ≠ 0)
include unit

omit [IsAlgClosed K] [IsFunctionField K L] in
/-- Let `y` and `a` be monic of coprime orders `q` and `k`, with `q ≠ 0` in `K`. The product
`q y ^ k + ⋯` of `a` with the different `∂G / ∂a` has a pole of order `q k` at `x`. -/
theorem Place.IsWeierstrassPair.valuation_mul_different :
    x.1 (a * different e y a) = exp (q * k : ℕ).cast := by
  -- At the pole `x` of `y`, where `q` is a unit, the product has the size of its top term `y ^ k`.
  obtain ⟨-, hq, -, -, hy, -, root⟩ := pair
  have one : x.1 q = 1 := by simpa using Valuation.IsTrivialOn.eq_one (v := x.1) _ unit
  rw [root.valuation_mul_different (fun _ ↦ x.algebraMap_mem_ring _) (hy.one_lt_valuation hq) one,
    (hy.pow k).valuation_eq]

/-- Let `y` and `a` be monic of coprime orders `q` and `k > 0`, with `q ≠ 0` in `K`. On the plane
curve `G(y, a) = 0` of their Weierstrass equation, `∂G / ∂a` vanishes at no more than `q k`
points. -/
theorem Place.IsWeierstrassPair.encard_criticalPoints_le : (criticalPoints e).encard ≤ q * k := by
  -- They are images of zeros of the function `b`, which has one pole, of order `q k`.
  let b := a * different e y a
  have pole : x.1 b = exp (q * k : ℕ).cast := pair.valuation_mul_different unit
  have regular : b ∈ x.affineRing := by
    lift y to x.affineRing using pair.isMonic_fst.regular
    lift a to x.affineRing using pair.isMonic_snd.regular
    exact mul_mem a.2 ((x.affineRing.val.map_different y a).subst (different e y a).2)
  have subset : criticalPoints e ⊆ (fun P ↦ (P.value y, P.value a)) '' fibre K b 0 := by
    rintro ⟨v, w⟩ critical
    obtain ⟨P, ⟨hv, hw⟩, zero⟩ := pair.mem_criticalPoints_iff.1 critical
    exact ⟨P, by simpa using mul_mem_fibre (b := 0) hw (by simpa [mem_fibre]),
      Prod.ext (fibre.value_eq hv) (fibre.value_eq hw)⟩
  have transcendental : Transcendental K b := x.transcendental_of_ord_ne_zero <| by
    simp [x.ord_eq_neg_of_valuation_eq_exp pole, pair.pos_fst.ne', pair.pos_snd.ne']
  grw [Set.encard_le_encard subset, Set.encard_image_le, encard_fibre_le transcendental,
    x.finrank_adjoin_eq x.deg_eq_one regular pole, Nat.cast_mul]

end Critical

/-- **Some monic function embeds a given finite set.** Let `t` be a uniformiser at `x`, `k > 2 g`,
and `S` a finite set of other places. Some function `a = t ^ (-k) + ⋯` without other poles has
distinct values on `S`, and `a - a(P)` has a simple zero at each `P ∈ S`. -/
theorem Place.exists_isMonic_injOn {x : Place K L} (ht : x.ord t = 1) (hk : 2 * genus K L < k)
    {S : Set (Place K L)} (finite : S.Finite) (off : ∀ P ∈ S, P ≠ x) : ∃ a, x.IsMonic t k a ∧
      S.InjOn (·.value a) ∧ ∀ P ∈ S, P.ord (a - algebraMap K L (P.value a)) = 1 := by
  -- Let `E = k x`. As `E - P` has no base point, some `f P Q ∈ L(E - P)` has the least possible
  -- order at `Q`. Put `d P e = e - e(P)`, so that `d P (f P Q) = f P Q`.
  have := finite.to_subtype
  let E : Divisor K L := single x k
  let d (P : Place K L) := LinearMap.id - Algebra.linearMap K L ∘ₗ P.value
  have free (P Q : S) : ∃ f : E.sections, Q.val.1 (d P f) = exp (-single P.val 1 Q) := by
    obtain ⟨f, mem, order⟩ := (E - single P.val 1).exists_mem_sections_valuation_eq
      (by simpa [E, deg_eq_one] using mod_cast hk) Q.val.deg_eq_one
    have zero : P.val.value f = 0 := P.val.value_eq_zero ((mem P).trans_lt (by simp [E, off P P.2]))
    have mem_E : f ∈ E.sections := Divisor.sections_mono (sub_le_self _ (by simp)) mem
    exact ⟨⟨f, mem_E⟩, by simpa [d, zero, E, off Q Q.2] using order⟩
  choose f order using free
  -- A general `e ∈ L(E)` has a pole of order `k`, like `m`, and each `d P e` is as large at `Q` as
  -- `f P Q`.
  obtain ⟨m, m_regular, top : x.1 m = exp (k : ℤ)⟩ := mem_poleOrders_of_le x.deg_eq_one hk.le
  have mem : m ∈ E.sections := x.mem_sections_single_iff.2 ⟨m_regular, top.le⟩
  obtain ⟨e, at_x, large⟩ : ∃ e : E.sections, exp (k : ℤ) ≤ x.1 e ∧
      ∀ P Q : S, exp (-single P.val 1 Q) ≤ Q.val.1 (d P e) := by
    -- There is one condition at `x`, with the index `none`, and one for each pair `(P, Q)`.
    simpa only [Option.forall, Prod.forall, ← top, ← order] using! Valuation.exists_forall_le_map
      (fun i : Option (S × S) ↦ (i.elim x (·.snd)).1)
      (fun i ↦ i.elim .id (d ·.fst) ∘ₗ E.sections.subtype) (·.elim ⟨m, mem⟩ f.uncurry)
  obtain ⟨regular, pole : x.1 e ≤ exp (k : ℤ)⟩ := x.mem_sections_single_iff.1 e.2
  obtain ⟨μ, ne, monic⟩ := exists_isMonic_smul x.deg_eq_one ht regular (pole.antisymm at_x)
  -- The multiple `a` of `e` is monic. The function `d P a` vanishes at `P`, but not twice, and not
  -- at `Q ≠ P`.
  set a := μ • e.1
  have zero (P) (hP : P ∈ S) : P.1 (d P a) < 1 :=
    P.mem_fibre_value P.deg_eq_one (monic.regular P (off P hP))
  have few {P Q} (hP : P ∈ S) (hQ : Q ∈ S) : exp (-single P 1 Q) ≤ Q.1 (d P a) := by
    rw [map_smul, Q.valuation_smul ne]
    exact large ⟨P, hP⟩ ⟨Q, hQ⟩
  refine ⟨a, monic, fun P hP Q hQ (eq : P.value a = Q.value a) ↦ by_contra fun ne ↦ ?_,
    fun P hP ↦ P.ord_eq_neg_of_valuation_eq_exp (n := -1) ?_⟩
  · have nonzero : 1 ≤ Q.1 (d Q a) := by simpa [d, ne, eq] using few hP hQ
    exact (zero Q hQ).not_ge nonzero
  · have simple : exp (-1) ≤ P.1 (d P a) := by simpa using few hP hP
    exact (P.valuation_le_exp_neg_one (zero P hP)).antisymm simple

open Polynomial in
/-- Let `G(x, y) = 0` be a plane model that is monic in `y`. If `y` has distinct values at the
places `P` where `x = a`, and `y - y(P)` has a simple zero at each of them, then `∂G / ∂X` does not
vanish at any point `(a, b)` of the plane curve. -/
theorem IsMonicPlaneModel.evalEval_derivX_ne_zero {G} {x : L} (hG : IsMonicPlaneModel G x y)
    {a b : K} (distinct : (fibre K x a).InjOn (·.value y))
    (simple : ∀ P ∈ fibre K x a, P.ord (y - algebraMap K L (P.value y)) = 1)
    (root : G.evalEval a b = 0) : (Bivariate.derivX G).evalEval a b ≠ 0 := by
  -- The order `Z P` of `x - a` at `P` is at most the multiplicity `μ P` of the root `y(P)` of
  -- `G(a, Y)`, and equality gives `G_X(a, y(P)) ≠ 0`.
  let Z := (div K (x - algebraMap K L a))⁺
  have support : Z.support = fibre K x a := (fibre_eq hG.transcendental a).symm
  let μ (P : Place K L) : ℤ := (G.map (evalRingHom a)).rootMultiplicity (P.value y)
  have compare {P} (hP : P ∈ fibre K x a) :
      Z P ≤ μ P ∧ (Z P = μ P → (Bivariate.derivX G).evalEval a (P.value y) ≠ 0) := by
    have above : P.IsAbove G a (P.value y) _ _ :=
      { vanishes_fst := hP
        vanishes_snd := P.valuation_lt_one_of_ord_pos (simple P hP).ge
        root := by simpa using hG.aevalAeval_eq_zero }
    simpa [Z, posPart_def, max_eq_left (P.valuation_le_one_iff.1 above.vanishes_fst.le)] using
      above.ord_le_rootMultiplicity hG.monic (simple P hP)
  obtain ⟨P, hP, value⟩ := hG.evalEval_eq_zero_iff.1 root
  obtain rfl := fibre.value_eq value
  -- The orders add up to the degree of `x`, so they are the multiplicities.
  have degree : (G.map (evalRingHom a)).natDegree = ∑ P ∈ Z.support, Z P := by
    simp [hG.monic.natDegree_map, ← Bivariate.degreeOf_one_equivMvPolynomial,
      ← hG.finrank_eq_degreeOf, ← deg_posPart_div_sub_algebraMap x a,
      Divisor.deg_eq_sum, Place.deg_eq_one, Z]
  obtain ⟨-, eq⟩ := eq_rootMultiplicity_of_le (distinct.mono support.le)
    (fun P hP ↦ (compare (support.le hP)).1) degree.le
  exact (compare hP).2 (eq P (support.ge hP))

open Polynomial in
/-- **A plane model that is smooth over given values.** Let `y = t ^ (-q) + ⋯` have no pole off `x`,
where `q > 0`. Let `k > 2 g` be prime to `q`, and let `S ⊆ K` be finite. Then there is a function
`b = t ^ (-k) + ⋯` with no pole off `x` such that the Weierstrass equation
`H(b, y) = y ^ k + ∑ d (i, j) y ^ i b ^ j - b ^ q = 0` has `∂H / ∂y ≠ 0` at each solution whose
second coordinate lies in `S`. So `b` is a local coordinate wherever `y` takes a value in `S`. -/
theorem Place.IsMonic.exists_forall_criticalPoints_notMem {x : Place K L} (hy : x.IsMonic t q y)
    (hq : 0 < q) (hk : 2 * genus K L < k) (coprime : q.Coprime k)
    {S : Set K} (finite : S.Finite) : ∃ (b : L) (d : Term k q → K),
      x.IsWeierstrassPair t b y d ∧ ∀ r ∈ criticalPoints d, r.2 ∉ S := by
  -- Take `b` general for the fibres of `y` over `S`. Then the plane model `G(y, b) = 0` has
  -- `G_X ≠ 0` over `S`, and the different is `-G_X`.
  let Z := ⋃ v ∈ S, fibre K y v
  have off : ∀ Q ∈ Z, Q ≠ x := by
    simpa [Z] using fun Q _ _ hQ ↦ hy.ne_of_mem hq (fibre.valuation_le_one hQ)
  obtain ⟨b, monic, distinct, simple⟩ := exists_isMonic_injOn hy.ord_eq hk
    (finite.biUnion fun v _ ↦ finite_fibre (hy.transcendental hq) v) off
  obtain ⟨d, pair⟩ := monic.exists_isWeierstrassPair x.deg_eq_one hk.pos hy hq coprime.symm
  -- Suppose that `(w, v)` is a critical point with `v ∈ S`. Here `G(y, b) = -H(b, y)`.
  refine ⟨b, d, pair, fun ⟨w, v⟩ ⟨on_curve, critical⟩ mem ↦ ?_⟩
  let G := polynomial (-d ∘ Term.swap)
  have model : IsMonicPlaneModel G y b := pair.swap.isMonicPlaneModel
  have zero : G.evalEval v w = 0 := evalEval_polynomial_eq_zero.2 on_curve.swap
  have deriv_zero : (Bivariate.derivX G).evalEval v w = 0 := by
    simpa only [different_eq_derivX, neg_eq_zero, coe_aevalAeval_eq_evalEval] using critical
  have subset : fibre K y v ⊆ Z := Set.subset_biUnion_of_mem mem
  exact model.evalEval_derivX_ne_zero (distinct.mono subset) (fun P hP ↦ simple P (subset hP))
    zero deriv_zero

end Curve
