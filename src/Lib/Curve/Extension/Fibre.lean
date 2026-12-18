import Lib.Curve.Divisor.RiemannRoch
import Lib.Valuation.Congruence

/-!
# A function as a map to the projective line

This file treats the fibres and the ramification of the map to `ℙ¹` given by a nonconstant element
`x` of a function field `K/k`. The fibre above `a ∈ k` is the set of zeros of `x - a` (`fibre`).

The divisor of zeros of `x - a` has degree `[K : k(x)]`, so the fibre has at most that many places
(`encard_fibre_le`). If `k` is algebraically closed and `x` is tame, that is, `[K : k(x)]!` is
nonzero in `k`, the order of `dx` at a place `P` is one less than that of `x - x(P)`
(`Place.ordForm_diff_eq_ord_sub_value`, and `Place.ordForm_diff_of_tame` for a perfect field). As
the divisor of `dx` has degree `2 g - 2`, for `g` the genus, this gives the Riemann–Hurwitz formula,
stated as a count of the zeros of `dx` (`riemann_hurwitz`).

These facts are used for local coordinates, plane models and curves of genus at most one.

Reference: Hartshorne, Algebraic Geometry, 1977, IV 2.4, for tame maps to `ℙ¹`.
-/

open Module IntermediateField

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {x : K} {P : Place k K}

/-! ### Fibres -/

theorem sub_algebraMap_ne_zero_of_transcendental {t : K} (ht : Transcendental k t) (c : k) :
    t - algebraMap k K c ≠ 0 :=
  sub_ne_zero.2 fun eq ↦ ht (eq ▸ isAlgebraic_algebraMap c)

/-- For nonconstant `x`, the function `x - a` is a unit at `P` if and only if `x` is regular at `P`
and does not have the value `a`. -/
theorem Place.ord_sub_algebraMap_eq_zero_iff (P : Place k K) (hx : Transcendental k x) (a : k) :
    P.ord (x - algebraMap k K a) = 0 ↔ P.1 x ≤ 1 ∧ P ∉ fibre k x a := by
  -- A unit is a regular function that does not vanish.
  have regular : P.1 (x - algebraMap k K a) ≤ 1 ↔ P.1 x ≤ 1 :=
    (P.1.leSubmodule 1).sub_mem_iff_left (P.algebraMap_mem_ring a)
  rw [P.1.ord_eq_zero_iff (sub_algebraMap_ne_zero_of_transcendental hx a), eq_iff_le_not_lt,
    regular, mem_fibre]

variable [IsFunctionField k K]

/-- The fibre above `a` is the support of the divisor of zeros of `x - a`. -/
theorem fibre_eq (hx : Transcendental k x) (a : k) :
    fibre k x a = (div k (x - algebraMap k K a))⁺.support := by
  ext P
  simp [posPart_def, mem_fibre,
    P.valuation_lt_one_iff (sub_algebraMap_ne_zero_of_transcendental hx a)]

theorem finite_fibre (hx : Transcendental k x) (a : k) : (fibre k x a).Finite :=
  fibre_eq hx a ▸ Finset.finite_toSet _

/-- A function `x` has at most `[K : k(x)]` poles. -/
theorem card_support_poles_le (x : K) : (poles k x).support.card ≤ finrank k⟮x⟯ K :=
  mod_cast (Divisor.card_support_le_deg (poles_nonneg x)).trans_eq (deg_poles_eq_finrank x)

/-- A fibre of a nonconstant function `x` has at most `[K : k(x)]` places. -/
theorem encard_fibre_le (hx : Transcendental k x) (a : k) :
    (fibre k x a).encard ≤ finrank k⟮x⟯ K := by
  rw [fibre_eq hx, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Divisor.card_support_le_deg (posPart_nonneg _)).trans_eq
    (deg_posPart_div_sub_algebraMap x a)

section IsAlgClosed

variable [IsAlgClosed k]

/-- Over an algebraically closed field, `x` has the value `a` at `P` if and only if it is regular
there and `P.value x = a`. -/
theorem Place.mem_fibre_iff (P : Place k K) {a : k} : P ∈ fibre k x a ↔ P.1 x ≤ 1 ∧ P.value x = a :=
  ⟨fun above ↦ ⟨fibre.valuation_le_one above, fibre.value_eq above⟩,
    fun ⟨regular, value_eq⟩ ↦ value_eq ▸ P.mem_fibre_value P.deg_eq_one regular⟩

/-- Over an algebraically closed field, for nonconstant `x`, every place `P` is a zero or a pole of
`x - x(P)`; at a pole of `x` the constant `x(P)` is arbitrary. -/
theorem Place.ord_sub_value_ne_zero (P : Place k K) (hx : Transcendental k x) :
    P.ord (x - algebraMap k K (P.value x)) ≠ 0 := by
  simp [P.ord_sub_algebraMap_eq_zero_iff hx, P.mem_fibre_iff]

end IsAlgClosed

/-! ### Tame ramification -/

/-- The order of `x - a` at a place, the ramification index of `x` up to sign if it is not zero, is
at most `[K : k(x)]` in absolute value. -/
theorem Place.abs_ord_sub_algebraMap_le (P : Place k K) (x : K) (a : k) :
    |P.ord (x - algebraMap k K a)| ≤ finrank k⟮x⟯ K :=
  adjoin_simple_sub_algebraMap x a ▸ P.abs_ord_le_finrank _

section Tame

variable [PerfectField k] [IsTame k x] (P) {a : k}

/-- Let `k` be perfect and `x` tame. If `x - a` has order `e ≠ 0` at `P`, then `dx` has order
`e - 1` at `P`. -/
theorem Place.ordForm_diff_of_tame (ne : P.ord (x - algebraMap k K a) ≠ 0) :
    P.ordForm (diff k x) = P.ord (x - algebraMap k K a) - 1 := by
  -- The order `e` is nonzero in `k`, since `|e|` is at most the degree.
  simpa using P.ordForm_diff_eq_ord_sub_one
    (IsTame.intCast_ne_zero ne (P.abs_ord_sub_algebraMap_le x a))

/-- Let `k` be perfect and `x` tame. If `x` has order `e ≠ 0` at `P`, then `dx` has order `e - 1` at
`P`. -/
theorem Place.ordForm_diff_of_ord_ne_zero (hx : P.ord x ≠ 0) :
    P.ordForm (diff k x) = P.ord x - 1 := by
  simpa using P.ordForm_diff_of_tame (a := 0) (by simpa using hx)

omit [PerfectField k] in
/-- For tame nonconstant `x` over an algebraically closed field, the order of `dx` at `P` is one
less than that of `x - x(P)`. With `e` the ramification index of `x` at `P`, it is `e - 1` if `x` is
regular at `P` and `-e - 1` if `x` has a pole there. -/
theorem Place.ordForm_diff_eq_ord_sub_value [IsAlgClosed k] (hx : Transcendental k x) :
    P.ordForm (diff k x) = P.ord (x - algebraMap k K (P.value x)) - 1 :=
  P.ordForm_diff_of_tame (P.ord_sub_value_ne_zero hx)

end Tame

section RiemannHurwitz

variable [IsAlgClosed k] [IsTame k x] (hx : Transcendental k x)
include hx

/-- **The Riemann–Hurwitz formula** for a tame map `x` from a curve of genus `g` over an
algebraically closed field to the projective line. Here tame means that `n!` is nonzero in `k`, for
`n` the degree of `x`; this is more than tame ramification. If `x` has `r` distinct poles,
then `dx` has `2 g - 2 + n + r` zeros. This is the formula `2 g - 2 = -2 n + ∑ (e_P - 1)` for the
ramification indices `e_P`: the zeros of `dx` are the terms `e_P - 1` above finite points
(`Place.ordForm_diff_of_tame`), and the terms above infinity add up to `n - r`. -/
theorem riemann_hurwitz : (divForm (diff k x))⁺.deg =
    2 * genus k K - 2 + finrank k⟮x⟯ K + (poles k x).support.card := by
  -- The poles of `dx` are those of `x`, with one order more, and `div dx` has degree `2 g - 2`.
  have poles_eq : (divForm (diff k x))⁻ = poles k x + .ofSet (poles k x).support := by
    classical
    ext P
    obtain pole | regular := lt_or_ge (P.ord x) 0
    · have order : P.ordForm (diff k x) = P.ord x - 1 := P.ordForm_diff_of_ord_ne_zero pole.ne
      simp [negPart_def, poles_apply, order, pole]
      omega
    · have order : 0 ≤ P.ordForm (diff k x) :=
        P.ordForm_diff_nonneg (P.valuation_le_one_iff.2 regular)
      simp [negPart_def, poles_apply, order, regular]
  rw [eq_add_of_sub_eq (posPart_sub_negPart (divForm (diff k x))), poles_eq]
  simp [deg_divForm hx.diff_ne_zero, Divisor.deg_ofSet, deg_poles_eq_finrank, add_assoc]

/-- Over an algebraically closed field, if `x` is nonconstant and tame, then `dx` has at most
`2 g + 2 n` zeros, for `g` the genus and `n` the degree of `x`. -/
theorem deg_posPart_divForm_diff_le :
    (divForm (diff k x))⁺.deg ≤ 2 * genus k K + 2 * finrank k⟮x⟯ K := by
  grw [riemann_hurwitz hx, card_support_poles_le]
  linarith

end RiemannHurwitz

end Curve
