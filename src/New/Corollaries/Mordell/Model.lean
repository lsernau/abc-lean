import Lib.Curve.PlaneModel.Bezoutian
import Lib.Curve.PlaneModel.Monic

/-!
# Orbifold hyperbolic plane models

This folder proves effective forms of Mordell's conjecture (Faltings's theorem) and Siegel's theorem
(`absLogHeight₁_le_of_two_le_genus` and `absLogHeight₁_le_of_places_at_infinity` in `PlaneCurve`). A
curve of genus at least two, or with enough points at infinity, has an *orbifold hyperbolic* plane
model (`SmallModel`), which stays hyperbolic modulo large primes (`Reduction`). Modulo `p` one uses
the first `p`-jet space, an analogue of the tangent bundle whose sections are lifts of Frobenius
modulo `p²`. On a hyperbolic curve it has no section of low degree, so it carries functions
without common zero that vanish to high order at infinity (`AuxiliaryFunction`), as an ample
canonical class would give. At a point of large height the Witt vanishing theorem, which replaces
the product formula, gives a common zero of all such functions for arbitrarily large `p`
(`VanishingChain`, `Height`); so the height is bounded. Reading order: `Model`, `Reduction`,
`AuxiliaryFunction`, `VanishingChain`, `Height`, `SmallModel`, `PlaneCurve`.

This file defines orbifold hyperbolic models. Let `G(t, s)` be a polynomial over a field `k`, with
`t = X 0` and `s = X 1`, and let `deg f = [L : k(f)]` be the degree of a function `f` on a curve.
The curve `G = 0` is orbifold hyperbolic for `m ≥ 1` (`IsOrbifoldHyperbolic`) if it has many
vertical tangents: `deg (ds/dt) > (1 + 1/m) (deg t + deg s)`. The bound of `Height` holds at
points whose common denominator is nearly an `m`-th power `w ^ m`. So `m = 1` serves all rational
points; integral points allow any `m`, and a large `m` weakens the inequality. Main result
(`IsOrbifoldHyperbolic.independent_pderiv_pow`): for `k` perfect of large characteristic `p` the
powers `G_t ^ p`, `G_s ^ p` have no linear relation on the curve with coefficients of degree about
`(1 + 1/m) p`, as `(ds/dt) ^ p` has too many poles.

## Glossary

The words of the whole folder; a later file is named if it defines the word.

* *orbifold hyperbolic model*, or *hyperbolic model* for short (`IsOrbifoldHyperbolic`): on the
  curve `G = 0` we have `dt ≠ 0`, `deg t + deg s ≤ N` and `deg (ds/dt) > (1 + 1/m) (deg t + deg s)`.
  This is a property of the equation, a stronger form of `2 g - 2 + n > 0` for the curve with `n`
  points removed; no complex analysis is meant.
* *first `p`-jet space* (`AuxiliaryFunction`): the zeros of the first two Witt coordinates `G₀`,
  `G₁` of `G(t, s)`, in the Witt coordinates `t₀, t₁, s₀, s₁` of `t` and `s`.
* *jet weight* (`AuxiliaryFunction`): the degree in which `t₀, s₀` count `1` and `t₁, s₁` count
  `p + ⌊p / m⌋ + 1`.
* *vanishes at infinity* (`VanishesAtInfinity`): `y` has jet weight at most `n`, and so has
  `φ(t₀, s₀) y` for `deg φ ≤ j`, modulo `G₁` and a power of `G₀`, although `j > n`. So `y` has
  zeros of order `j - n` over the points at infinity, paid for by its growth in `t₁, s₁`.
* *atlas of the cone*, *vanishing chain* (`VanishingChain`): the input and the output of the Witt
  vanishing theorem.
* *size `e`* of a polynomial or a function (`SmallModel`): given by integer polynomials of degree at
  most `e` and `ℓ¹`-norm at most `2 ^ e`; *small* means of size polynomial in the degrees. In
  `VanishingChain` the size at a valuation `v` is another notion, `log v`.
-/

open Curve MvPolynomial IntermediateField Module

noncomputable section

namespace PlaneModel

variable {k : Type} [Field k] {N m : ℕ} {G : MvPolynomial (Fin 2) k}

variable (N m G) in
/-- An *orbifold hyperbolic model*: `G` is the irreducible equation of functions `t`, `s` in a
function field `L`, which they need not generate, with `dt ≠ 0`, `deg t + deg s ≤ N` and
`deg (ds/dt) > (1 + 1/m) (deg t + deg s)`. Let `k` be algebraically closed of characteristic zero,
let `L` have genus `g`, let `t` have `n` distinct poles, and let `s` have poles of order `m` only,
and `ds` neither a zero nor a pole at the zeros and poles of `dt`. Then the slope has poles at the
`2 g - 2 + n + deg t` zeros of `dt`, and poles of order `m + 1` at those of `s`. So the inequality
says `2 g - 2 + n > deg t / m`, as for an orbifold with points of order `m` over `t = ∞` if the
poles of `t` are simple. -/
def IsOrbifoldHyperbolic : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : IsFunctionField k L) (t s : L),
    IsIrreducibleEquation G t s ∧ diff k t ≠ 0 ∧ finrank k⟮t⟯ L + finrank k⟮s⟯ L ≤ N ∧
      (m + 1) * (finrank k⟮t⟯ L + finrank k⟮s⟯ L) < m * finrank k⟮derivation k t s⟯ L

namespace IsOrbifoldHyperbolic

variable (h : IsOrbifoldHyperbolic N m G)
include h

theorem one_le : 1 ≤ m := by
  obtain ⟨L, _, _, _, t, s, -, -, -, lt_deg⟩ := h
  exact Nat.pos_of_mul_pos_right lt_deg.pos

/-- The total degree of a hyperbolic model is positive, and at most `deg t + deg s ≤ N`. -/
theorem totalDegree_mem : G.totalDegree ∈ Set.Ioc 0 N := by
  obtain ⟨L, _, _, _, t, s, equation, -, deg_le, -⟩ := h
  exact ⟨equation.totalDegree_pos, equation.totalDegree_le_finrank_add.trans deg_le⟩

theorem pos : 0 < N := h.totalDegree_mem.1.trans_le h.totalDegree_mem.2

theorem ne_zero : G ≠ 0 := fun zero ↦ by simpa [zero] using h.totalDegree_mem.1

theorem totalDegree_le : G.totalDegree ≤ N := h.totalDegree_mem.2

/-- A nonzero constant multiple of a hyperbolic model is a hyperbolic model. -/
theorem C_mul {c : k} (ne : c ≠ 0) : IsOrbifoldHyperbolic N m (C c * G) := by
  obtain ⟨L, _, _, _, t, s, equation, degrees⟩ := h
  exact ⟨L, _, _, ‹_›, t, s, equation.C_mul ne, degrees⟩

/-- **Frobenius powers of the partial derivatives are independent.** Let `G` be hyperbolic over a
perfect field of characteristic `p > m N e`. If `G` divides `β G_t ^ p + γ G_s ^ p`, where `β`, `γ`
have total degree at most `p + p / m + e`, then it divides `β` and `γ` (`IsIndependentMod`). -/
theorem independent_pderiv_pow {p e : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k]
    (large : m * N * e < p) : IsIndependentMod (fun _ ↦ p + p / m + e) G (pderiv · G ^ p) := by
  -- On the curve `ds / dt = -G_t / G_s`, so the relation reads `γ₀ (ds / dt) ^ p = γ₁`.
  intro x x_le relation
  obtain ⟨L, _, _, _, t, s, equation, dt, deg_le, lt_deg⟩ := h
  have : CharP L p := charP_of_injective_algebraMap' k p
  simp only [← equation.aeval_eq_zero_iff_dvd] at relation ⊢
  let γ (l) := aeval ![t, s] (x l)
  have quotient : γ 0 * derivation k t s ^ p = γ 1 := by
    rw [equation.derivation_eq_neg_pderiv_div_pderiv dt, div_pow, neg_pow, neg_one_pow_char,
      ← mul_div_assoc, div_eq_iff (pow_ne_zero p (equation.aeval_pderiv_ne_zero dt))]
    simp [dotProduct] at relation
    linear_combination -relation
  suffices zero : γ 0 = 0 from Fin.forall_fin_two.2 ⟨zero, by simpa [zero] using quotient.symm⟩
  -- Otherwise `(ds / dt) ^ p = γ₁ / γ₀` has degree at most `w d`, for `w = p + p / m + e` and
  -- `d = deg t + deg s`.
  by_contra ne
  set w := p + p / m + e
  set d := finrank k⟮t⟯ L + finrank k⟮s⟯ L
  have le : p * finrank k⟮derivation k t s⟯ L ≤ w * d := by
    rw [← finrank_adjoin_pow]
    exact finrank_le_of_aeval_mul_eq (x_le 0) (x_le 1) ne quotient
  -- But `w` is about `(1 + 1 / m) p`, and the slope has degree more than `(1 + 1 / m) d`.
  have w_le : m * w ≤ (m + 1) * p + m * e := by linear_combination Nat.mul_div_le p m
  refine lt_irrefl _ <| calc
    m * (w * d) ≤ p * ((m + 1) * d) + m * N * e := by linear_combination d * w_le + m * e * deg_le
    _ < p * ((m + 1) * d + 1) := by linarith
    _ ≤ m * (w * d) := by grw [Nat.add_one_le_of_lt lt_deg, mul_left_comm, le]

end IsOrbifoldHyperbolic

end PlaneModel
