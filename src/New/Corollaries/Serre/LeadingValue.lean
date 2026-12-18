import Lib.Modular.Functions.LocalIntersection
import New.Corollaries.Serre.Conjugates
import New.Corollaries.Serre.HeckeDivisorBounds

/-!
# The leading Taylor coefficient of the auxiliary function

This file studies the number `ξ` with which `Intersection` counts congruences, in the proof of Serre
uniformity. It plays the role of a difference `x - y`. Let `P` be a point of small image at `p`
(`SmallImagePoint`), `Q` a conjugate of `P`, `M` the bad modulus and
`H = h(j P) + (1 + log p) ^ 5 + log M`. Let `f` have the Hecke divisor of `Q` for a Borcherds input
`F` (`HasHeckeDivisor`): it is a function on `X(p)` with zeros at images of `Q` under isogenies and
poles of order at most `N = F.poleOrderBound` in `exp (2 π i τ)`. If its sheet `f 1` has the order
`μ` at `P`, then `ξ = ∂ ^ μ (f 1) (P) / μ!` (`taylorCoeff`). The derivation
`∂ = (E₄ E₆ / Δ) q d/dq = -j (j - 1728) d/dj` keeps modular functions, and degenerates only at
`j = 0, 1728`, so not at a point without CM.

Two results. In a valuation ring `O` in which `M` is a unit, `f 1` is a modular function over `O`
(`mem_modularFunctions_of_hasHeckeDivisor`); so the differences `λ P - λ R ≠ 0` of Legendre's
function at its zeros `R` with the reduction of `P` divide `ξ` (`Modular.valuation_taylorCoeff_le`,
applied in `Intersection`). And `h(ξ) = O((μ + N) H)` (`isIntegral_taylorCoeff_and_height_le`), by
the bounds of `HeckeDivisorBounds` at each place. This holds for every `μ` up to the order; only
`ξ ≠ 0`, in `Intersection`, needs the exact order.
-/

open UpperHalfPlane Real Modular NumberField
open scoped MatrixGroups LaurentSeries

namespace Serre.SmallImagePoint

variable {p T : ℕ} [Fact p.Prime] {O : ValuationSubring ℂ} (S : SmallImagePoint p)
  (Q : S.conjugates) {ψ : MatMod p} {F : BorcherdsInput T ψ} {f} (hf : F.HasHeckeDivisor Q f)
      {μ : ℕ}
  (vanishes : μ ≤ orderAt (f 1) S.P)
include hf vanishes

omit vanishes in
/-- Let `f` have the Hecke divisor of the conjugate `Q`, and let `M = badModulus` be a unit of the
valuation ring `O`. Then the function `f 1` on `ℍ` is a modular function of level `M` over `O`,
since `j Q` and `1 / p` lie in `O`. -/
theorem mem_modularFunctions_of_hasHeckeDivisor (unit : O.valuation S.badModulus = 1) :
    ⇑(f 1) ∈ modularFunctions S.badModulus O := by
  have j_mem : jInvariant Q ∈ O := S.jInvariant_conjugate_mem Q unit
  have inv_mem : (1 / p : ℂ) ∈ O := O.mem_of_valuation_le_one _ <| by
    simp [O.valuation.map_natCast_eq_one_of_dvd S.dvd_badModulus unit]
  have coeff_mem (g) : (f g).series ∈ coeffSubring O.toSubring := by
    simpa using hf.series_smul_mem_coeffSubring (by simpa) inv_mem g
  exact mem_modularFunctions_of_dvd
    ⟨f, regularFunctions.mem_forms f, coeff_mem, rfl⟩ S.dvd_badModulus

/-- **Denominators.** If a valuation ring `O` of `ℂ` contains `s`, `s j(P)`, `s j(Q)` and `s / M`
for `M = badModulus`, then it contains `s ^ C` times the `μ`-th Taylor coefficient of `f 1` at `P`,
for every `C ≥ 103682 N + 3 μ`. Here `N` bounds the order of the poles of `f`, and `f 1` has order
at least `μ` at `P` (`vanishes`). -/
theorem pow_mul_taylorCoeff_mem {s : ℂ} (hs : s ∈ O) (hP : s * jInvariant S.P ∈ O)
    (hQ : s * jInvariant Q ∈ O) (hM : s / S.badModulus ∈ O) {C : ℕ}
    (le : 103682 * F.poleOrderBound + 3 * μ ≤ C) : s ^ C * taylorCoeff μ (f 1) S.P ∈ O := by
  -- The coefficient is `∂ ^ μ (f 1) (P) / μ!`. At a bad place `s ^ (103681 N)` clears the
  -- `q`-expansions of `f`, a further `s ^ (N + 2 μ)` clears the value of the derivative, and
  -- `s ^ μ` clears `1 / μ!`. The exponents add up to `103682 N + 3 μ`.
  by_cases unit : O.valuation S.badModulus = 1
  · -- At a good place the leading coefficient of an integral function is integral.
    exact mul_mem (pow_mem hs _) <| O.mem_of_valuation_le_one _ <| valuation_taylorCoeff_le_one
      (f := ⟨_, S.mem_modularFunctions_of_hasHeckeDivisor Q hf unit⟩) S.two_dvd_badModulus
      (S.valuation_six_mul_badModulus unit) (S.jInvariant_mem unit) S.nonCM vanishes
  -- Otherwise `μ!` divides the `μ`-th power of the bad modulus, which divides `s ^ μ`. Also
  -- `p` divides the bad modulus, so it divides `s`.
  have le_m : O.valuation s ≤ O.valuation S.badModulus :=
    (O.valuation_le_iff_div_mem (NeZero.ne _)).2 hM
  have factorial : s ^ μ / μ.factorial ∈ O := by
    grw [← O.valuation_le_iff_div_mem (mod_cast μ.factorial_ne_zero), map_pow, le_m,
      O.valuation.pow_le_map_factorial unit]
  have level : s / p ∈ O := by
    grw [← O.valuation_le_iff_div_mem (NeZero.ne _), le_m,
      O.valuation.map_natCast_le_of_dvd S.dvd_badModulus]
  set N := F.poleOrderBound
  obtain ⟨e, he⟩ : ∃ e : ℕ, 103681 * N = e := exists_eq'
  have expansions (g) : (s ^ e • f g).series ∈ coeffSubring O.toSubring := by
    simpa only [← he] using hf.series_smul_mem_coeffSubring hQ level g
  have derivative : s ^ (N + 2 * μ) * (s ^ e * invariantDeriv^[μ] (f 1) S.P) ∈ O :=
    pow_mul_iterate_invariantDeriv_mem (regularFunctions.mem_forms f) expansions hf.mem hP level
  obtain ⟨k, hk⟩ : ∃ k : ℕ, e + (N + 2 * μ) + μ + k = C := Nat.le.dest (by omega)
  have split : s ^ C * taylorCoeff μ (f 1) S.P =
      s ^ (N + 2 * μ) * (s ^ e * invariantDeriv^[μ] (f 1) S.P) * (s ^ μ / μ.factorial) * s ^ k := by
    rw [← hk, taylorCoeff]
    ring
  exact split ▸ mul_mem (mul_mem derivative factorial) (pow_mem hs k)

/-- **The conjugates of the leading coefficient.** Let `σ` be an automorphism of `ℂ` with
`log⁺ |σ (j P)|` and `log⁺ |σ (j Q)|` at most `l`. Then `σ` of the leading coefficient has absolute
value at most `exp (10 ^ 30 (μ + N) (l + (1 + log p) ^ 5))`. The crude constant absorbs those of the
bound for `f` (`exists_isConjugate_norm_le`) and of Schwarz's lemma (`norm_taylorCoeff_le`). -/
theorem norm_map_taylorCoeff_le (σ : ℂ ≃+* ℂ) {l : ℝ} (P_le : log⁺ ‖σ (jInvariant S.P)‖ ≤ l)
    (Q_le : log⁺ ‖σ (jInvariant Q)‖ ≤ l) :
    ‖σ (taylorCoeff μ (f 1) S.P)‖ ≤
      exp (10 ^ 30 * (μ + F.poleOrderBound) * (l + (1 + log p) ^ 5)) := by
  -- It is the leading coefficient of a conjugate function at a point `P'` of the fundamental
  -- domain.
  choose f' conj size using hf.exists_isConjugate_norm_le σ
  obtain ⟨P', hj, le_im⟩ := exists_eq_jInvariant_and_le_im (σ (jInvariant S.P))
  obtain ⟨g, hg⟩ : ∃ g, ∀ k, σ (taylorCoeff k (f 1) S.P) = taylorCoeff k (f' g) P' :=
    exists_map_taylorCoeff_eq_of_isConjugate (regularFunctions.mem_forms f) conj hj
  -- The lower coefficients vanish, so the conjugate function vanishes to order `≥ μ` too.
  have le_order : μ ≤ orderAt (f' g) P' := by
    simpa [le_orderAt_iff_taylorCoeff_eq_zero (f' g).mdifferentiable (S.nonCM.conj hj), ← hg,
      le_orderAt_iff_taylorCoeff_eq_zero (f 1).mdifferentiable S.nonCM] using vanishes
  have one_le : 1 ≤ (1 + log p) ^ 5 := one_le_pow₀ (by linarith [log_natCast_nonneg p])
  have l_nonneg := posLog_nonneg.trans P_le
  set R := (1 + log p) ^ 5
  -- Apply Schwarz's lemma to the conjugate function.
  calc ‖σ (taylorCoeff μ (f 1) S.P)‖ = ‖taylorCoeff μ (f' g) P'‖ := by rw [hg]
    _ ≤ exp ((μ + F.poleOrderBound) * (l + 58) + F.poleOrderBound * (l + 10 ^ 14 * R)) := by
        grw [norm_taylorCoeff_le (f' g).mdifferentiable le_order le_im (size g), ← hj, P_le, Q_le]
    _ ≤ exp ((μ + F.poleOrderBound) * (l + 58 + (l + 10 ^ 14 * R))) := by
        rw [mul_add _ (l + 58)]
        gcongr
        simp
    _ ≤ _ := by
        rw [mul_comm (10 ^ 30), mul_assoc]
        gcongr
        linarith

/-- **The height of the leading coefficient.** Let `f` have the Hecke divisor of the conjugate `Q`,
with poles of order at most `N`, and let its sheet `f 1` have order at least `μ` at `P`
(`vanishes`). Then the `μ`-th Taylor coefficient at `P` is algebraic, of height at most
`10 ^ 31 (μ + N) H`, for the reference height `H = h(j P) + (1 + log p) ^ 5 + log M` and the bad
modulus `M`. -/
theorem isIntegral_taylorCoeff_and_height_le : IsIntegral ℚ (taylorCoeff μ (f 1) S.P) ∧
    absLogHeight₁ (taylorCoeff μ (f 1) S.P) ≤
      10 ^ 31 * (μ + F.poleOrderBound) * S.referenceHeight := by
  -- At every place it is bounded by the `C`-th power of the largest of the numbers `j P`, `j Q`,
  -- `1 / M` and `1`, up to a factor at the infinite places.
  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  let y := ![jInvariant S.P, jInvariant Q, (↑S.badModulus)⁻¹]
  have hy : ∀ i, IsAlgebraic ℚ (y i)
    | 0 => S.isAlgebraic
    | 1 => (hσ ▸ S.isAlgebraic.algHom (σ : ℂ →+* ℂ).toRatAlgHom :)
    | 2 => (isAlgebraic_natCast _).inv
  let C := 10 ^ 30 * (μ + F.poleOrderBound)
  set ξ := taylorCoeff μ (f 1) S.P
  obtain ⟨algebraic, height_le⟩ : IsAlgebraic ℚ ξ ∧
      absLogHeight₁ ξ ≤ C * affineAbsLogHeight y + C * (1 + log p) ^ 5 := by
    refine isAlgebraic_and_absLogHeight₁_le hy (by positivity) (fun O s hs clears ↦ ?finite)
      fun ρ l _ le ↦ ?infinite
    case finite =>
      exact S.pow_mul_taylorCoeff_mem Q hf vanishes hs (clears 0) (clears 1) (clears 2)
        (by omega)
    case infinite =>
      grw [S.norm_map_taylorCoeff_le Q hf vanishes ρ (le 0) (le 1), mul_add]
      norm_num [C]
  -- The heights of these numbers are parts of the reference height.
  have y_le : affineAbsLogHeight y ≤ 2 * absLogHeight₁ (jInvariant S.P) + log S.badModulus := by
    simpa [y, Fin.sum_univ_three, ← hσ, absLogHeight₁_natCast, two_mul] using
      affineAbsLogHeight_le_sum y
  have size_le : affineAbsLogHeight y + (1 + log p) ^ 5 ≤ 10 * S.referenceHeight := by
    rw [referenceHeight]
    linarith [show 0 ≤ (1 + log p) ^ 5 by positivity, log_natCast_nonneg S.badModulus,
      absLogHeight₁_nonneg (jInvariant S.P)]
  refine ⟨algebraic.isIntegral, ?_⟩
  grw [height_le, ← mul_add, size_le]
  exact le_of_eq (by push_cast [C]; ring)

end Serre.SmallImagePoint
