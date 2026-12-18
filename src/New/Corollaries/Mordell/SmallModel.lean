import Lib.Curve.PlaneModel.LocalCoordinate
import New.Corollaries.Mordell.Model

/-!
# A small hyperbolic model

This file replaces a plane curve by a model to which the height bound of `Height` applies, with
control of its size. Let `G(x, y) = 0`, of degree at most `δ`, be a plane model of a function field
`Ω` of genus `g` over an algebraically closed field `k` of characteristic zero. A polynomial has
*size* `e` if it is an integer polynomial, of degree at most `e` and `ℓ¹`-norm at most `2 ^ e`, in
the variables and a given set `S` of constants; a function of size `e` is a quotient of two such.
*Small* means of size polynomial in `δ` and `m`. Let `G` and the nonconstant function `t` have
size `7 δ`, and let `deg t < m (2 g - 2 + n)` for the number `n` of distinct poles of `t`. Then `dt`
has more than `(1 + 1/m) deg t` zeros. Examples: for `g ≥ 2` and `m = 1`, any `t` with simple poles;
for `2 g - 2 + n > 0`, any `m > deg t`.

Main result (`exists_isOrbifoldHyperbolic`): for some small `s` the equation of `t` and `u = s ^ m`
is small and hyperbolic (`IsOrbifoldHyperbolic`); so `deg (du/dt) > (1 + 1/m) (deg t + deg u)`. The
power makes `m` divide the order of a pole of `(t, u)` at each prime where `t` is integral, as
`Height` needs. Take an `s` that has simple poles and is a unit and a local coordinate at the zeros
and poles of `dt`. Then `du/dt` has poles at the zeros of `dt`, counted by the Riemann–Hurwitz
formula (`riemann_hurwitz`), and poles of order `m + 1` at the poles of `s`.
-/

open Curve IntermediateField Module Size WithZero Set

namespace PlaneModel

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
  {m : ℕ} {t s : Ω} (ht : Transcendental k t)
  (ramified : (finrank k⟮t⟯ Ω : ℤ) < m * (2 * genus k Ω - 2 + (poles k t).support.card))
include ht ramified

/-- **The slope has many poles.** Let `deg t < m (2 g - 2 + n)`, for an integer
`m`, the genus `g` and the number `n` of distinct poles of `t`. Let the nonconstant `s` have only
simple poles, and let `s` and `ds` have order zero at the zeros and poles of `dt`. Then `u = s ^ m`
has `deg (du/dt) > (1 + 1/m) (deg t + deg u)`, that is, the plane curve traced by `(t, u)` has many
vertical tangents. This is the inequality of `IsOrbifoldHyperbolic`. -/
theorem lt_finrank_derivation_pow [IsFunctionField k Ω] (hs : Transcendental k s)
    (simple : ∀ P : Place k Ω, -1 ≤ P.ord s)
    (coordinate : ∀ P : Place k Ω, P.ordForm (diff k t) ≠ 0 →
      P.ord s = 0 ∧ P.ordForm (diff k s) = 0) :
    (m + 1) * (finrank k⟮t⟯ Ω + finrank k⟮s ^ m⟯ Ω) < m * finrank k⟮derivation k t (s ^ m)⟯ Ω := by
  have hm : 0 < m := by grind
  have dt := ht.diff_ne_zero
  have ds := hs.diff_ne_zero
  -- The slope is `ψ = m s ^ (m - 1) ds / dt`.
  let ψ := derivation k t (s ^ m)
  have order (P : Place k Ω) :
      P.ord ψ = (m - 1) * P.ord s + (P.ordForm (diff k s) - P.ordForm (diff k t)) := by
    have ψ_eq : ψ = (m : k) • (s ^ (m - 1) * derivation k t s) := by simp [ψ, Algebra.smul_def]
    rw [ψ_eq, P.ord_smul (by simpa using hm.ne'), ← P.ord_derivation dt ds]
    simp [P.1.ord_mul, hs.ne_zero, derivation_ne_zero dt ds, hm]
  -- It has poles at the zeros of `dt` and poles of order `m + 1` at those of `s`.
  have le : (divForm (diff k t))⁺ + (m + 1) • poles k s ≤ poles k ψ := by
    intro P
    simp only [Finsupp.add_apply, Finsupp.smul_apply, posPart_def, poles_apply]
    by_cases pole : P.ord s = -1
    · -- At a pole of `s` the form `ds` has a double pole, and `dt` has order zero.
      have dt_order : P.ordForm (diff k t) = 0 := by grind [coordinate P]
      simp [order, pole, dt_order, P.ordForm_diff_of_ord_ne_zero]
      omega
    · -- Off the poles of `s`, the slope has a pole at each zero of `dt`, of the same order.
      have regular : 0 ≤ P.ord s := by grind [simple P]
      simp [order, regular]
      grind [coordinate P]
  -- The Riemann–Hurwitz formula counts the zeros of `dt`.
  have count : 2 * genus k Ω - 2 + (poles k t).support.card + finrank k⟮t⟯ Ω +
      (m + 1) * finrank k⟮s⟯ Ω ≤ (finrank k⟮ψ⟯ Ω : ℤ) := by
    simpa [riemann_hurwitz ht, deg_poles_eq_finrank, add_right_comm] using Divisor.deg_mono le
  rw [finrank_adjoin_pow]
  zify
  grw [← count]
  linarith

/-- **A small hyperbolic model.** *Size `e`* means given by integer polynomials of degree at most
`e` and `ℓ¹`-norm at most `2 ^ e`, in the variables and the constants `S`. Let `G = 0` be a plane
curve of genus `g`, degree at most `δ` and size `7 δ`. Let `t` be a nonconstant function of size
`7 δ` with `n` distinct poles, let the integer `m` satisfy `deg t < m (2 g - 2 + n)`, and let
`D ≥ (15 δ m) ^ 24`. Then there is an `s` of size `D` such that `t` and `s ^ m` satisfy an equation
`H` of size `D ^ 33` that is hyperbolic (`IsOrbifoldHyperbolic N m H`): the sum of their degrees is
at most some `N` with `(8 m N)³ ≤ D`, and `d(s ^ m)/dt` has more than `1 + 1/m` times this
degree. -/
theorem exists_isOrbifoldHyperbolic {G : MvPolynomial (Fin 2) k} {x y : Ω} {δ D : ℕ} {S : Set k}
    (model : IsPlaneModel G x y) (degree_le : G.totalDegree ≤ δ)
    (hG : G ∈ smallPolysOver (7 * δ) S (Fin 2))
    (t_mem : t ∈ smallFractions (7 * δ) (planeGenerators S x y)) (hD : (15 * δ * m) ^ 24 ≤ D) :
    ∃ s ∈ smallFractions D (planeGenerators S x y),
      ∃ N, (8 * (m * N)) ^ 3 ≤ D ∧ ∃ H ∈ smallPolysOver (D ^ 33) S (Fin 2),
        IsOrbifoldHyperbolic N m H ∧ H.aeval ![t, s ^ m] = 0 := by
  have := model.isFunctionField
  -- The form `dt` has at most `44 δ²` zeros and poles. Take a local coordinate `v` at all of them,
  -- and move its poles, so that they are simple. This gives `s`.
  have card_le : (divForm (diff k t)).support.card ≤ (7 * δ) ^ 2 :=
    (card_support_divForm_diff_le model degree_le ht t_mem).trans (by nlinarith)
  obtain ⟨v, v_mem, dv, v_coordinate⟩ := exists_small_forall_localCoordinate model hG card_le
  obtain ⟨s, s_mem, hs, simple, -, s_coordinate⟩ :=
    exists_small_simplePoles model (by omega) dv v_mem card_le
  -- It is a unit and a local coordinate at these places, so the slope has many poles.
  have slope : (m + 1) * (finrank k⟮t⟯ Ω + finrank k⟮s ^ m⟯ Ω) <
      m * finrank k⟮derivation k t (s ^ m)⟯ Ω := lt_finrank_derivation_pow ht ramified hs simple
    (by simpa using fun P hP ↦ s_coordinate P hP (v_coordinate P hP))
  -- It has size `64 (7 δ)⁷ + 7 δ + 4 ≤ 66 (7 δ)⁷`.
  have δ_pos := model.totalDegree_pos.trans_le degree_le
  have le_pow : 7 * δ ≤ (7 * δ) ^ 7 := Nat.le_self_pow (by simp) _
  replace s_mem : s ∈ smallFractions (66 * (7 * δ) ^ 7) (planeGenerators S x y) :=
    smallFractions_mono (by omega) subset_rfl s_mem
  -- So `G`, `t` and `s ^ m` all have size `e = 66 m (7 δ)⁷`.
  have hm : 0 < m := by grind
  set e := m * (66 * (7 * δ) ^ 7)
  have s_le : 66 * (7 * δ) ^ 7 ≤ e := Nat.le_mul_of_pos_left _ hm
  have G_le : 7 * δ ≤ e := by omega
  have power : s ^ m ∈ smallFractions e (planeGenerators S x y) :=
    pow_mem_smallFractions s_mem m
  replace t_mem := smallFractions_mono G_le subset_rfl t_mem
  -- Each of `t` and `s ^ m` has degree at most `2 δ e`. Take `N = 4 δ e`.
  have deg_add_le : finrank k⟮t⟯ Ω + finrank k⟮s ^ m⟯ Ω ≤ e * (4 * δ) := by
    grw [model.finrank_le_of_mem_smallFractions t_mem,
      model.finrank_le_of_mem_smallFractions power, degree_le]
    lia
  -- The constant `8 · 4 · 66 · 7⁷` is less than `15⁸`.
  have base : 8 * (m * (e * (4 * δ))) ≤ (15 * δ * m) ^ 8 :=
    calc _ = 8 * (4 * 66 * 7 ^ 7) * δ ^ 8 * m ^ 2 := by ring
      _ ≤ _ := by rw [mul_pow, mul_pow]; gcongr <;> omega
  have large : (8 * (m * (e * (4 * δ)))) ^ 3 ≤ D :=
    (Nat.pow_le_pow_left base 3).trans ((pow_mul ..).symm.trans_le hD)
  -- The equation of `t` and `s ^ m` is small, and `2 e ≤ D`.
  obtain ⟨H, H_mem, equation⟩ := model.exists_small_isIrreducibleEquation
    (smallPolysOver_mono G_le subset_rfl hG) t_mem power ht
  have e_le : 2 * e ≤ D := by
    grw [← large, ← Nat.le_self_pow three_ne_zero]
    nlinarith only [mul_pos hm δ_pos]
  -- All conditions of `IsOrbifoldHyperbolic` are now at hand.
  have hyperbolic : IsOrbifoldHyperbolic (e * (4 * δ)) m H :=
    ⟨Ω, _, _, ‹_›, t, s ^ m, equation, ht.diff_ne_zero, deg_add_le, slope⟩
  exact ⟨s, smallFractions_mono (by omega) subset_rfl s_mem, _, large, H,
    smallPolysOver_mono (by gcongr) subset_rfl H_mem, hyperbolic, equation.aeval_eq_zero⟩

end PlaneModel
