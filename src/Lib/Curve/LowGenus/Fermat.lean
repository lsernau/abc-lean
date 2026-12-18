import Lib.Curve.Differential.Cartier
import Lib.Curve.Extension.Fibre

/-!
# Superelliptic equations and Fermat curves

This file shows that certain equations have no nonconstant solution in a function field `K/k` of
genus at most one, also in positive characteristic. The field `k` is perfect and algebraically
closed in `K`.

If `y ^ (N + 1) = f(x)` in `K`, with `dx ≠ 0`, `f` separable and `N deg f > 2 (N + 1)`, then the
genus is at least two (`two_le_genus_of_pow_eq_aeval`), because the form `dx / y ^ N` is regular and
has a zero. So in genus at most one `dx = 0` on a Fermat curve `xᴺ + yᴺ = c`, with `c ≠ 0` and
degree `N ≥ 4` prime to the characteristic (`diff_eq_zero_of_fermat`). If `k` is algebraically
closed, then `x` is even constant (`isAlgebraic_of_fermat`). In characteristic `p` this is a
descent: `x` and `y` are `p`-th powers, and their `p`-th roots lie on a Fermat curve of the same
degree.

The first result is used in `Lib.Curve.PlaneModel.Genus`, the last for Fermat surfaces in
`New.Corollaries.FourTerm.Main` and `New.Corollaries.FourTerm.FermatSeptic.Derivatives`.
-/

open IntermediateField Module Polynomial WithZero

namespace Curve

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] {x y : K}

section

variable [PerfectField k] [IsIntegrallyClosedIn k K] {N : ℕ}

/-- Let `dx ≠ 0`. If a form `dx / g` is regular, and vanishes at each pole of `x` at least to the
order of the pole, then the genus is at least two. -/
theorem two_le_genus_of_le (dx_ne : diff k x ≠ 0) {g : K}
    (le : ∀ P : Place k K, max (P.1 x) 1 ≤ P.1 g * exp (P.ordForm (diff k x))) : 2 ≤ genus k K := by
  have pos : 0 < (poles k x).deg := deg_poles_pos (transcendental_of_diff_ne_zero dx_ne)
  have deg_le : (poles k x + div k g).deg ≤ (divForm (diff k x)).deg := Divisor.deg_mono fun P ↦ by
    have g_ne : g ≠ 0 := fun zero ↦ by simpa [zero] using le P
    simpa [← exp_poles, P.valuation_eq_exp_neg_ord g_ne, ← exp_add, add_comm] using le P
  rw [map_add, deg_div, deg_divForm dx_ne] at deg_le
  omega

/-- If `y ^ (N + 1) = f(x)` in `K`, where `dx ≠ 0` and `f` is separable with `N deg f > 2 (N + 1)`,
then `K` has genus at least two. The bound on the degree makes the form `dx / y ^ N` vanish at the
poles of `x`. -/
theorem two_le_genus_of_pow_eq_aeval (dx_ne : diff k x ≠ 0) {f : k[X]} (separable : f.Separable)
    (degree : 2 * (N + 1) < N * f.natDegree) (eq : y ^ (N + 1) = f.aeval x) : 2 ≤ genus k K := by
  refine two_le_genus_of_le dx_ne (g := y ^ N) fun P ↦ ?_
  obtain finite | pole := le_or_gt (P.1 x) 1
  · -- If `a f + b f' = 1`, then `dx / y ^ N = a(x) y dx + (N + 1) b(x) dy`, a regular form.
    obtain ⟨a, b, bezout⟩ := separable
    let δ := derivation k x
    let v := a.aeval x * y * δ x + ((N + 1) * b).aeval x * δ y
    have tangent : (N + 1) * y ^ N * δ y = f.derivative.aeval x := by
      simpa [δ, derivation_self dx_ne, mul_assoc] using congr(δ $eq)
    have inverse : y ^ N * v = 1 := by
      rw [← map_one (aeval x (R := k)), ← bezout]
      simp [v, δ, derivation_self dx_ne, ← eq, ← tangent]
      ring
    have regular := P.valuation_aeval_le_one finite
    have y_le : P.1 y ≤ 1 := (pow_le_one_iff N.succ_ne_zero).1 (by simpa [← eq] using regular f)
    have slope {u} (hu : P.1 u ≤ 1) := P.valuation_derivation_le_exp_ordForm dx_ne hu
    have v_le : P.1 v ≤ exp (P.ordForm (diff k x)) := P.1.map_add_le
      (by grw [map_mul, map_mul, regular, y_le, slope finite, one_mul, one_mul])
      (by grw [map_mul, regular, slope y_le, one_mul])
    grw [max_eq_right finite, ← v_le, ← map_mul, inverse, map_one]
  · -- If `x` has a pole of order `e`, that of `y ^ N` exceeds `2 e`, and that of `dx` is at most
    -- `e + 1`.
    have neg := P.one_lt_valuation_iff.1 pole
    have order : (N + 1) * P.ord y = f.natDegree * P.ord x := by
      simpa [← eq] using P.1.ord_congr
        ((P.valuation_aeval_of_one_lt pole separable.ne_zero).trans (map_pow ..).symm)
    have large : P.ord (y ^ N) < 2 * P.ord x := by
      nlinarith [P.1.ord_pow y N, order, neg, degree]
    have dx_ge : P.ord x - 1 ≤ P.ordForm (diff k x) := P.ord_sub_one_le_ordForm_diff dx_ne
    have y_ne : y ^ N ≠ 0 := by grind [P.1.ord_zero]
    rw [max_eq_left pole.le, P.valuation_eq_exp_neg_ord y_ne, ← exp_add,
      P.valuation_le_exp_iff (ne_zero_of_diff_ne_zero dx_ne)]
    omega

/-- **A curve of genus at most one does not cover a Fermat curve separably.** If `xᴺ + yᴺ = c` for
a constant `c ≠ 0`, where `N ≥ 4` is prime to the characteristic, then `dx = 0`. -/
theorem diff_eq_zero_of_fermat {c : k} (genus_le : genus k K ≤ 1) (hN : 4 ≤ N) (tame : (N : k) ≠ 0)
    (hc : c ≠ 0) (fermat : x ^ N + y ^ N = algebraMap k K c) : diff k x = 0 := by
  by_contra ne
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have separable : (C c - X ^ (n + 4)).Separable :=
    (separable_X_pow_sub_C c tame hc).of_dvd (dvd_sub_comm.1 dvd_rfl)
  have eq : y ^ (n + 4) = aeval x (C c - X ^ (n + 4)) := by simp [← fermat]
  exact genus_le.not_gt <|
    two_le_genus_of_pow_eq_aeval ne separable (by simp [natDegree_sub (p := C c)]) eq

end

/-- **A Fermat curve has only constant points in genus at most one.** Let `k` be algebraically
closed. If `xᴺ + yᴺ = c` for a constant `c ≠ 0`, where `N ≥ 4` is prime to the characteristic, then
`x` is algebraic over `k`, that is, constant. -/
theorem isAlgebraic_of_fermat [IsAlgClosed k] {N : ℕ} {c : k} (genus_le : genus k K ≤ 1)
    (hN : 4 ≤ N) (tame : (N : k) ≠ 0) (hc : c ≠ 0)
    (fermat : x ^ N + y ^ N = algebraMap k K c) : IsAlgebraic k x := by
  by_contra nonconstant
  obtain _ | ⟨p, prime, _⟩ := CharP.exists' k
  · -- In characteristic zero, `dx = 0` says that `x` is constant.
    exact Transcendental.diff_ne_zero nonconstant
      (diff_eq_zero_of_fermat genus_le hN tame hc fermat)
  -- In characteristic `p` a Fermat point is the `p`-th power of another, of smaller degree.
  have : CharP K p := charP_of_injective_algebraMap' k p
  induction degree : finrank k⟮x⟯ K using Nat.strong_induction_on generalizing x y c with | _ n ih
  obtain ⟨u, rfl⟩ := exists_pow_eq_of_diff_eq_zero p
    (diff_eq_zero_of_fermat genus_le hN tame hc fermat)
  obtain ⟨v, rfl⟩ := exists_pow_eq_of_diff_eq_zero p
    (diff_eq_zero_of_fermat genus_le hN tame hc ((add_comm ..).trans fermat))
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c prime.out.pos
  have root : u ^ N + v ^ N = algebraMap k K b :=
    frobenius_inj K p (by simpa [frobenius_def, add_pow_char, pow_right_comm _ N] using fermat)
  replace nonconstant : Transcendental k u := mt (·.pow p) nonconstant
  have := finiteDimensional_adjoin nonconstant
  have smaller : finrank k⟮u⟯ K < n := by
    simp [← degree, finrank_adjoin_pow, finrank_pos, prime.out.one_lt]
  exact ih _ smaller (ne_zero_pow prime.out.ne_zero hc) root nonconstant rfl

end Curve
