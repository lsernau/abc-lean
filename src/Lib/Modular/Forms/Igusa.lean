import Lib.Modular.Hecke.Expander
import Lib.Modular.Functions.LineUnit

/-!
# Igusa's theorem: comparing the expansions at different cusps

This file compares the expansions at the cusps of a regular function `f` on `Y(p)`, `p` prime, with
poles of order at most `a` in `exp (2 π i τ)`. They are indexed by `g ∈ SL(2, 𝔽_p)`. Fix a valuation
subring `O` of `ℂ`, with absolute value `|·|`; the Gauss norm of an expansion is the largest
absolute value of a coefficient. If the product of the norms is at most `1`, then each norm is at
most `|p| ^ (-C a)` (`regularFunctions.pow_mul_gaussNorm_le_one`, for `f ^ p`). Hence, if the
product of the expansions is integral at `O`, then so is each expansion of `p ^ (C a) f`
(`regularFunctions.smul_mem_coeffSubring_of_prod_mem`), which
`New.Corollaries.Serre.HeckeDivisorBounds` uses.

Translations of `τ` preserve the norm. The cusp `g` belongs to the line in `𝔽_p²` spanned by the
first column of `g⁻¹`. The maximum principle of `Lib.Modular.Forms.Family`, applied to `f` times a
modular unit that vanishes at the cusps of one line, gives a cusp of another line where the norm is
not much smaller. A random walk on `SL(2, 𝔽_p)` with these two kinds of steps soon becomes evenly
spread.

Reference: Igusa, Kroneckerian model of fields of elliptic modular functions, 1959; at p cf.
Deligne, Rapoport, Les schémas de modules de courbes elliptiques, 1973, VII Cor. 3.12, Prop. 3.20
(for Γ0(p)).
-/

open UpperHalfPlane Matrix Finset LaurentSeries
open ZMod (stdAddChar)
open Matrix.SpecialLinearGroup (translation)
open scoped MatrixGroups Pointwise

namespace Modular.regularFunctions

variable {p a : ℕ} [Fact p.Prime] (O : ValuationSubring ℂ) (f : regularFunctions p)

variable {O f} in
/-- The Gauss norm is at most `1` if and only if the expansion has its coefficients in `O`. -/
theorem gaussNorm_le_one_iff {g : SL(2, ZMod p)} :
    gaussNorm O g f ≤ 1 ↔ (f g).series ∈ coeffSubring O.toSubring :=
  gaussNorm_le_iff.trans (forall_congr' fun _ => O.valuation_le_one_iff _)

/-- The Gauss norm at the translation `!![1, t; 0, 1]` is at least that at `1`, as the coefficients
of the two expansions differ by roots of unity. -/
theorem gaussNorm_le_translation (t : ZMod p) :
    gaussNorm O 1 f ≤ gaussNorm O (translation t) f := by
  refine gaussNorm_le_iff.2 fun n => ?_
  have coeff_eq : (f 1).series.coeff n = stdAddChar (t * n : ZMod p) *
      (f (translation t)).series.coeff n := by
    simpa using coeff_series_eq_stdAddChar_mul (regularFunctions.mem_forms f) t 1 n
  grw [coeff_eq, map_mul, valuation_coeff_le_gaussNorm,
    O.valuation_le_one ⟨_, cyclotomicIntegers_le O (stdAddChar_mem_cyclotomicIntegers _)⟩, one_mul]

variable (ha : 0 < a)
include ha

/-- Let `f` have poles of order at most `a p` in `exp (2 π i τ)`, where `a > 0`. At some cusp `d`
not equivalent to `∞` under `Γ₀(p)` (that is, `d 1 0 ≠ 0`) its Gauss norm is at least `|p| ^ (36 a)`
times that at `∞`. The factor arises as the proof multiplies `f` by the power `3 a` of the modular
unit `p ^ 12 Δ(p τ) / Δ(τ)`, which vanishes at the cusps equivalent to `∞` and has the leading
coefficient `p ^ 12` there. -/
theorem exists_cusp_pow_mul_gaussNorm_le
    (pole_le : ∀ g, (-(a * p * p) : ℤ) ≤ (f g).series.orderTop) :
    ∃ d : SL(2, ZMod p), d 1 0 ≠ 0 ∧
      O.valuation p ^ (36 * a) * gaussNorm O 1 f ≤ gaussNorm O d f := by
  -- Take the `d` of largest norm, and let `u` be the unit of the line of `∞`. Apply the maximum
  -- principle to `u ^ (3 a) f`, which vanishes at all cusps of that line.
  obtain ⟨d, hd, largest⟩ := Set.exists_max_image {d : SL(2, ZMod p) | d 1 0 ≠ 0} (gaussNorm O · f)
    (Set.toFinite _) ⟨ModularGroup.S, by simp [ModularGroup.coe_S]⟩
  have hU := lineUnit_mem_arithmeticForms (p := p) ![1, 0]
  let u : regularFunctions p := ⟨_, hU.mem_regularFunctions⟩
  have start (g : SL(2, ZMod p)) (hg : g 1 0 = 0) :
      StartsWith (u g).series (p ^ 2 - p) (p ^ 12) := by
    simpa [u, hg] using startsWith_lineUnit (mulVec_ne_zero (v := ![1, 0]) (by simp) g)
  have lower : O.valuation p ^ 12 ≤ gaussNorm O 1 u := by
    grw [← map_pow, ← (start 1 rfl).coeff_eq, valuation_coeff_le_gaussNorm]
  have upper (g) : gaussNorm O g u ≤ 1 :=
    gaussNorm_le_one_iff.2 (hU.mem_coeffSubring_valuationSubring O g)
  have maximum : gaussNorm O 1 (u ^ (3 * a) * f) ≤ gaussNorm O d f := by
    refine gaussNorm_le_of_forall_cusp fun g => ?_
    by_cases hg : g 1 0 = 0
    · -- The zero of order `3 (p ^ 2 - p) a` outweighs the pole of order `a p ^ 2`.
      have zero : (p ^ 2 - p : ℤ) ≤ (u g).series.orderTop := (start g hg).le_orderTop
      have order_le : (1 : ℤ) ≤ (3 * a : ℕ) * (p ^ 2 - p) + -(a * p * p) := by
        push_cast
        nlinarith [mul_pos (NeZero.pos p) ha, (Fact.out : p.Prime).two_le]
      left
      simpa using le_orderTop_mul (le_orderTop_pow zero (3 * a) le_rfl) (pole_le g) order_le
    · right
      grw [map_mul, map_pow, upper, one_pow, one_mul, largest g hg]
  refine ⟨d, hd, ?_⟩
  grw [← maximum, map_mul, map_pow, ← lower, ← pow_mul, ← mul_assoc]
  rfl

/-- Let `f` have poles of order at most `a p` in `exp (2 π i τ)`, where `a > 0`. Its Gauss norms at
the cusps `g ∈ SL(2, 𝔽_p)` are comparable: if their product is at most `1`, then so is each norm
times `|p| ^ (103680 a p)`. In `103680 = 2 * 1440 * 36` the factor `36` is that of
`exists_cusp_pow_mul_gaussNorm_le`, and `1440 p` steps of a random walk on `SL(2, 𝔽_p)` suffice to
come near the uniform distribution. -/
theorem pow_mul_gaussNorm_le_one (pole_le : ∀ g, (-(a * p * p) : ℤ) ≤ (f g).series.orderTop)
    (prod_le : ∏ g, gaussNorm O g f ≤ 1) (g : SL(2, ZMod p)) :
    O.valuation p ^ (103680 * a * p) * gaussNorm O g f ≤ 1 := by
  -- A product `F` of translates of `f` is nearly as large as at `1` at all translations and at one
  -- matrix that is not triangular. By iteration the largest norm, at `g₀`, spreads over the group.
  let ν (g) := gaussNorm O g f
  obtain ⟨g₀, largest⟩ := Finite.exists_max ν
  let ε := O.valuation p ^ (36 * a)
  have step (e : SL(2, ZMod p) → ℕ) (he : 0 < ∑ h, e h) :
      {γ | ε ^ (∑ h, e h) * ∏ h, ν h ^ e h ≤
        min (∏ h, ν h ^ e h) (∏ h, ν (γ * h) ^ e h)} ^ 6 = Set.univ := by
    let F := ∏ h, translate f h ^ e h
    let μ (g) := gaussNorm O g F
    have poles (g) : (-((a * ∑ h, e h : ℕ) * p * p) : ℤ) ≤ (F g).series.orderTop := by
      simpa [F, mul_sum, sum_mul, mul_assoc, mul_left_comm] using le_orderTop_prod (s := univ)
        (fun h _ => le_orderTop_pow (pole_le (g * h)) (e h) le_rfl) le_rfl
    obtain ⟨d, lower, le⟩ : ∃ d : SL(2, ZMod p), d 1 0 ≠ 0 ∧ ε ^ (∑ h, e h) * μ 1 ≤ μ d := by
      rw [← pow_mul, mul_assoc]
      exact exists_cusp_pow_mul_gaussNorm_le O F (by positivity) poles
    have loss : ε ^ (∑ h, e h) * μ 1 ≤ μ 1 :=
      mul_le_of_le_one_left' (pow_le_one' (pow_le_one' (O.valuation_le_one p) _) _)
    have spread : {γ | ε ^ (∑ h, e h) * μ 1 ≤ min (μ 1) (μ γ)} ^ 6 = Set.univ :=
      pow_six_eq_univ_of_translation_mem (le_min loss le) lower fun t =>
        le_min loss (loss.trans (gaussNorm_le_translation O F t))
    simpa only [μ, F, map_prod, map_pow, gaussNorm_translate, one_mul] using spread
  -- For the diameter `6` the iteration needs at most `1440 p` rounds. It is stated for a family of
  -- norms; here the family has one member.
  have enough : 2 * (2 * 6) ^ 2 * Real.log (2 * Fintype.card SL(2, ZMod p)) ≤ (1440 * p : ℕ) := by
    push_cast
    linarith [log_two_mul_card_le (p := p), Real.log_le_self p.cast_nonneg]
  rw [show 103680 * a * p = 36 * a * (2 * (1440 * p)) by ring, pow_mul]
  exact pow_mul_le_of_prod_le (by norm_num) (ν := fun _ => ν) (w₀ := ()) (fun _ => largest)
    (step := fun e he _ => by simpa only [exists_const] using step e he) (hr := enough)
    (prod_le := fun _ => by rwa [one_pow]) () g

variable {O} in
/-- **Igusa's theorem**, with a bound at `p`: a function is integral at all cusps, up to a power of
`p`, if its norm to level one is integral. Let `O` be a valuation subring of `ℂ`. Let `f` have poles
of order at most `a > 0`, and let the expansion of the product of the `f g` over `g ∈ SL(2, 𝔽_p)`
have its coefficients in `O`. Then so does the expansion of every `p ^ (103680 a) f g`. -/
theorem smul_mem_coeffSubring_of_prod_mem
    (pole_le : ∀ g, (-(a * p) : ℤ) ≤ (f g).series.orderTop)
    (prod_mem : (∏ g, f g).series ∈ coeffSubring O.toSubring) (g : SL(2, ZMod p)) :
    ((p : ℂ) ^ (103680 * a) • f g).series ∈ coeffSubring O.toSubring := by
  -- The product of the norms is the norm of the product, so at most `1`. Apply the last theorem to
  -- `f ^ p`.
  have prod_le : gaussNorm O 1 (∏ g, translate f g) ≤ 1 :=
    gaussNorm_le_one_iff.2 (by simpa using prod_mem)
  have prod_pow_le : ∏ g, gaussNorm O g (f ^ p) ≤ 1 := by
    simpa [prod_pow] using pow_le_one' prod_le p
  have pow_le : (O.valuation p ^ (103680 * a) * gaussNorm O g f) ^ p ≤ 1 := by
    simpa [mul_pow, ← pow_mul] using pow_mul_gaussNorm_le_one O (f ^ p) ha
      (fun g => le_orderTop_pow (pole_le g) p (by grind)) prod_pow_le g
  rw [pow_le_one_iff (NeZero.ne p)] at pow_le
  intro m
  grw [← valuation_coeff_le_gaussNorm O g f m] at pow_le
  simpa [← O.valuation_le_one_iff] using pow_le

end Modular.regularFunctions
