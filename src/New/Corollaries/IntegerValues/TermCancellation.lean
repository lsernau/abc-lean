import Lib.Polynomial.Derivative.Bivariate
import Lib.Valuation.Gauss.Norm

/-!
# Cancellation among the terms of a polynomial under a valuation

`Main` shows that a polynomial `f` in two variables without a section takes few values, by a descent
on its degree (`JacobianBound`). This file is the algebra behind that descent: it bounds how far the
value of a polynomial can fall below its largest term. Let `w = |·|` be a valuation of `ℚ[u][v]`;
think of `|g|` as the order of magnitude of `g` at integer points far
out. Let it have the *Jacobian bound* for `f` (`HasJacobianBound`), so that nonzero polynomials have
value at least one and `|f| |g'| ≤ |u| |g|` for all `g`: roughly, no algebraic function `α` of `u`
has `|v - α| < |f| / |u|`. Let also `|v| ≤ |v - c(u)|` for all polynomials `c`. Main result
(`HasJacobianBound.pow_mul_termRatio_le`): then the largest term of `g` is at most
`(|u v| / |f|) ^ ⌊deg g / 2⌋ |g|`. Derivatives and degrees refer to `v`.

The picture: a root of `g` in the cluster near the point costs a factor up to `|u v| / |f|`, and at
most half of the roots lie in it. If `|v - √2 u| = |f| / |u|`, the root `√2 u` of `v² - 2 u²` is
near and `-√2 u` is not (else `2 v`, the sum of the two factors, would be smaller than `v`), so the
polynomial is smaller than its terms by exactly this factor. The proof passes from `g` to a polar
derivative `n ℓ' g - ℓ g'` (`Polynomial.polarDeriv`), which lowers the degree by two and loses one
such factor. For the degree in place of a valuation the bound is a weak form of the inequality of
Shestakov and Umirbaev (Poisson brackets and two-generated subalgebras of rings of polynomials,
2004) as given by Vénéreau (A parachute for the degree of a polynomial in algebraically independent
ones, 2007); `|u v| / |f|` is the parachute. Their sharper exponent, a bound for the multiplicity of
a root of a leading form, is not proved here.
-/

open Polynomial Polynomial.Bivariate

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]

/-! ### The polar derivative -/

namespace Polynomial

variable {g ℓ : R[X]}

/-- The **polar derivative** `n ℓ' g - ℓ g'` of a polynomial `g` of degree `n` with respect to the
root of a linear polynomial `ℓ` (Laguerre). Up to a factor it is the derivative of `g / ℓ ^ n`. -/
noncomputable def polarDeriv (ℓ g : R[X]) : R[X] :=
  g.natDegree * derivative ℓ * g - ℓ * derivative g

variable [IsDomain R] [CharZero R]

/-- Over a domain of characteristic zero and for linear `ℓ`, the polar derivative commutes with the
derivative. -/
theorem derivative_polarDeriv (linear : ℓ.natDegree = 1) (g : R[X]) :
    derivative (polarDeriv ℓ g) = polarDeriv ℓ (derivative g) := by
  have second : derivative (derivative ℓ) = 0 := by simp [linear]
  cases degree : g.natDegree with
  | zero => simp [polarDeriv, degree, derivative_eq_zero.2 degree]
  | succ n =>
    simp [polarDeriv, degree, second]
    ring

/-- Over a domain of characteristic zero some polar derivative lowers the degree by at least two.
One takes for `ℓ` the higher derivative of `g` that has degree one; its root is the mean of the
roots of `g`. -/
theorem exists_natDegree_polarDeriv_le {n : ℕ} (degree : g.natDegree = n + 2) :
    ∃ ℓ : R[X], ℓ.natDegree = 1 ∧ (polarDeriv ℓ g).natDegree ≤ n := by
  induction n generalizing g with
  | zero =>
    have linear : (derivative g).natDegree = 1 := by simp [degree]
    have constant : derivative (polarDeriv (derivative g) g) = 0 := by
      rw [derivative_polarDeriv linear, polarDeriv, linear]
      ring
    exact ⟨_, linear, (derivative_eq_zero.1 constant).le⟩
  | succ n ih =>
    obtain ⟨ℓ, linear, le⟩ := ih (g := derivative g) (by simp [degree])
    rw [← derivative_polarDeriv linear, natDegree_derivative] at le
    exact ⟨ℓ, linear, by omega⟩

end Polynomial

namespace Valuation

/-- A valuation that is at least `1` on all nonzero elements is trivial on the constants. -/
theorem isTrivialOn_of_one_le [Algebra ℚ R] [Nontrivial R] {v : Valuation R Γ}
    (one_le : ∀ x ≠ 0, 1 ≤ v x) : v.IsTrivialOn ℚ where
  eq_one c hc := eq_one_of_mul_le_one_left (one_le _ (by simpa))
    (one_le (algebraMap ℚ R c⁻¹) (by simpa)) (by simp [← map_mul, hc])

/-- If all nonzero elements have value at least `1`, a constant factor does not increase values. -/
theorem map_smul_le_of_one_le [Algebra ℚ R] [Nontrivial R] {v : Valuation R Γ}
    (one_le : ∀ x ≠ 0, 1 ≤ v x) (a : ℚ) (x : R) : v (a • x) ≤ v x := by
  have := isTrivialOn_of_one_le one_le
  grw [Algebra.smul_def, map_mul, IsTrivialOn.valuation_algebraMap_le_one, one_mul]

/-- A valuation that is at least `1` on all nonzero elements is so on a subring. -/
theorem one_le_comap {S : Type*} [CommRing S] {v : Valuation R Γ} (one_le : ∀ x ≠ 0, 1 ≤ v x)
    {φ : S →+* R} (injective : Function.Injective φ) : ∀ x ≠ 0, 1 ≤ v.comap φ x :=
  fun _ hx ↦ one_le _ ((map_ne_zero_iff φ injective).2 hx)

/-! ### Polynomials in one variable -/

section

variable {v : Valuation ℚ[X] Γ} (one_le : ∀ c ≠ 0, 1 ≤ v c)
include one_le

/-- If nonzero polynomials have value at least one, the value of `c ≠ 0` is `|X| ^ deg c`. -/
theorem map_eq_pow_natDegree {c : ℚ[X]} (hc : c ≠ 0) : v c = v X ^ c.natDegree := by
  have : v.IsTrivialOn ℚ := isTrivialOn_of_one_le one_le
  obtain unit | lt := (one_le X X_ne_zero).eq_or_lt'
  · -- For `|X| = 1` all terms are at most one.
    refine le_antisymm ?_ (by simpa [unit] using one_le c hc)
    rw [unit, one_pow, c.as_sum_range_C_mul_X_pow]
    exact v.map_sum_le fun i _ ↦ by
      simpa [unit] using IsTrivialOn.valuation_algebraMap_le_one v (c.coeff i)
  · -- For `|X| > 1` the leading term prevails.
    simpa using valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ lt hc

/-- If nonzero polynomials have value at least one and `deg b < deg c`, then `|b| |X| ≤ |c|`. -/
theorem map_mul_le_of_degree_lt {b c : ℚ[X]} (lt : b.degree < c.degree) : v b * v X ≤ v c := by
  obtain rfl | hb := eq_or_ne b 0
  · simp
  rw [map_eq_pow_natDegree one_le hb, map_eq_pow_natDegree one_le (ne_zero_of_degree_gt lt),
    ← pow_succ]
  exact pow_le_pow_right₀ (one_le _ X_ne_zero) (natDegree_lt_natDegree hb lt)

end

end Valuation

/-! ### The terms of a polynomial against its value

Here `ℚ[u][v]` is `ℚ[X][Y]`, so that `|u|` is `w (C X)` and `|v|` is `w Y`.
-/

variable {w : Valuation ℚ[X][Y] Γ} {f g ℓ : ℚ[X][Y]}

namespace Valuation

variable (w) in
/-- The largest value `|c_i| |v| ^ i` of a term of a polynomial `∑ c_i(u) v ^ i`: the Gauss norm on
the disc of radius `|v|`, itself a valuation. -/
noncomputable def termNorm : Valuation ℚ[X][Y] Γ :=
  (w.comap C).monoidGauss ⟨(w Y ^ ·), pow_zero _, pow_add _⟩

variable (w) in
/-- The largest value of a term of `g` divided by the value of `g`. It measures cancellation among
the terms, and it is `0` if `|g| = 0`. -/
noncomputable def termRatio (g : ℚ[X][Y]) : Γ := w.termNorm g / w g

/-- The largest term is at most `γ` if and only if every term is. -/
theorem termNorm_le_iff {γ : Γ} : w.termNorm g ≤ γ ↔ ∀ i : ℕ, w (C (g.coeff i)) * w Y ^ i ≤ γ :=
  (w.comap C).supTerms_le_iff _

@[simp] theorem termNorm_C (c : ℚ[X]) : w.termNorm (C c) = w (C c) :=
  ((w.comap C).supTerms_single _ 0 c).trans (by simp)

@[simp] theorem termNorm_X : w.termNorm Y = w Y :=
  ((w.comap C).supTerms_single _ 1 1).trans (by simp)

/-- Each term is at most the largest term. -/
theorem mul_pow_le_termNorm (g : ℚ[X][Y]) (i : ℕ) : w (C (g.coeff i)) * w Y ^ i ≤ w.termNorm g :=
  termNorm_le_iff.1 le_rfl i

/-- The value of a polynomial is at most that of its largest term. -/
theorem le_termNorm (g : ℚ[X][Y]) : w g ≤ w.termNorm g := by
  nth_rw 1 [g.as_sum_range_C_mul_X_pow]
  exact w.map_sum_le fun i _ ↦ by simpa using mul_pow_le_termNorm g i

/-- If `g` is smaller than its largest term and `q` is not, then `q` does not cancel the largest
terms of `g`. -/
theorem termNorm_le_termNorm_sub {q : ℚ[X][Y]} (lt : w g < w.termNorm g)
    (hq : w.termNorm q ≤ w q) : w.termNorm g ≤ w.termNorm (g - q) := by
  by_contra! sub_lt
  have q_lt : w q < w.termNorm g := by
    simpa using w.map_sub_lt lt ((le_termNorm _).trans_lt sub_lt)
  simpa using w.termNorm.map_add_lt sub_lt (hq.trans_lt q_lt)

section

variable (one_le : ∀ g ≠ 0, 1 ≤ w g)
include one_le

/-- If nonzero polynomials have value at least one, a nonzero `c ∈ ℚ[u]` has the value
`|u| ^ deg c`. -/
theorem map_C_eq_pow_natDegree {c : ℚ[X]} (hc : c ≠ 0) : w (C c) = w (C X) ^ c.natDegree :=
  map_eq_pow_natDegree (one_le_comap one_le C_injective) hc

/-- If nonzero polynomials have value at least one, then for each nonzero term `c(u) v ^ i` of `g`
the largest term is at least `|u| ^ deg c * |v| ^ i`. -/
theorem pow_mul_pow_le_termNorm {i : ℕ} (hi : g.coeff i ≠ 0) :
    w (C X) ^ (g.coeff i).natDegree * w Y ^ i ≤ w.termNorm g :=
  map_C_eq_pow_natDegree one_le hi ▸ mul_pow_le_termNorm g i

/-- If nonzero polynomials have value at least one, the largest term is the value times the term
ratio. -/
theorem mul_termRatio (g : ℚ[X][Y]) : w g * w.termRatio g = w.termNorm g := by
  obtain rfl | hg := eq_or_ne g 0
  · simp
  · exact mul_div_cancel₀ _ (one_pos.trans_le (one_le g hg)).ne'

/-- Let nonzero polynomials have value at least one, so that positive integers have value one. Then
the largest term of `v g'` has the value of the largest non-constant term of `g`. -/
theorem termNorm_derivative_mul (g : ℚ[X][Y]) :
    w.termNorm (derivative g) * w Y = w.termNorm (g - C (g.coeff 0)) := by
  have term : ∀ i, w (C ((derivative g * Y).coeff i)) = w (C ((g - C (g.coeff 0)).coeff i))
    | 0 => by simp
    | i + 1 => by
      have unit : w (i + 1) = 1 := by
        simpa using (isTrivialOn_of_one_le one_le).eq_one (i + 1) (by positivity)
      simp [coeff_derivative, coeff_C_succ, unit]
  calc _ = w.termNorm (derivative g * Y) := by simp
    _ = _ := eq_of_forall_ge_iff fun γ ↦ by simp only [termNorm_le_iff, term]

/-- If nonzero polynomials have value at least one, the terms of `v g'` are at most those of `g`. -/
theorem termNorm_derivative_mul_le (g : ℚ[X][Y]) : w.termNorm (derivative g) * w Y ≤ w.termNorm g :=
  termNorm_derivative_mul one_le g ▸ w.termNorm.map_sub_le le_rfl
    (by simpa using mul_pow_le_termNorm g 0)

/-- Let nonzero polynomials have value at least one. If `g` is smaller than its largest term, then
`v g'` has a term as large. -/
theorem le_termNorm_derivative_mul (lt : w g < w.termNorm g) :
    w.termNorm g ≤ w.termNorm (derivative g) * w Y := by
  rw [termNorm_derivative_mul one_le]
  exact termNorm_le_termNorm_sub lt (by simp)

end

end Valuation

/-! ### The Jacobian bound -/

namespace BinaryValues

open Valuation hiding map_add map_sub
open FunctionField (jacobian jacobian_fin_two)

/-- The valuation `w = |·|` of a polynomial ring in two variables, with the partial derivatives `D`,
has the *Jacobian bound* for `f ≠ 0`: it is at least one on nonzero polynomials, and
`|f| |Jac (g, h)| ≤ |g| |h|` for all `g`, `h`. For `r > 1` the valuation `r ^ (total degree)` has it
if `f` has degree at most two. It is the hypothesis of the descent on the degree of `f`. The file
`Jacobian` proves it for orders of magnitude at integer points where `f` has typical values, unless
the points are polynomials in these values. -/
structure HasJacobianBound [Algebra ℚ R] (D : Fin 2 → Derivation ℚ R R) (w : Valuation R Γ)
    (f : R) : Prop where
  ne_zero : f ≠ 0
  /-- Nonzero polynomials have value at least one, as nonzero integers do. -/
  one_le : ∀ g ≠ 0, 1 ≤ w g
  /-- The quotient `Jac (g, h) / (g h)` has value at most `1 / |f|`, with denominators cleared. -/
  mul_jacobian_le : ∀ g h, w f * w (jacobian D ![g, h]) ≤ w g * w h

namespace HasJacobianBound

variable (h : HasJacobianBound partials w f)
include h

/-- Nonzero polynomials have nonzero value. -/
theorem pos (hg : g ≠ 0) : 0 < w g :=
  one_pos.trans_le (h.one_le g hg)

/-- The value of `f` is at least one. -/
theorem one_le_self : 1 ≤ w f :=
  h.one_le f h.ne_zero

/-- The derivative in `v` enlarges values by a factor at most `|u| / |f|`, as `g' = Jac (u, g)`.
Since `g' / g = ∑ 1 / (v - α)`, this keeps `v` roughly at a distance `|f| / |u|` from the roots
`α`. -/
theorem mul_derivative_le (g : ℚ[X][Y]) : w f * w (derivative g) ≤ w (C X) * w g := by
  simpa [jacobian_fin_two] using h.mul_jacobian_le (C X) g

/-- The polar derivative is small: both its summands are at most `|u| |ℓ| |g| / |f|`. -/
theorem mul_polarDeriv_le (ℓ g : ℚ[X][Y]) : w f * w (polarDeriv ℓ g) ≤ w (C X) * w ℓ * w g := by
  have integral : w g.natDegree ≤ 1 := natCast_mem w.integer _
  grw [polarDeriv, w.map_sub, ← max_mul_mul_left]
  refine max_le ?_ ?_
  · grw [map_mul, map_mul, integral, one_mul, ← mul_assoc, h.mul_derivative_le]
  · grw [map_mul, mul_left_comm, h.mul_derivative_le, mul_left_comm, mul_assoc]

variable (nearest : ∀ c, w Y ≤ w (Y - C c))
include nearest

/-- If `|v| ≤ |v - c(u)|` for all polynomials `c`, then no polynomial of degree at most one in `v`
is smaller than its largest term. -/
theorem termNorm_le (linear : ℓ.natDegree ≤ 1) : w.termNorm ℓ ≤ w ℓ := by
  obtain ⟨α, β, eq⟩ := ℓ.exists_eq_X_add_C_of_natDegree_le_one linear
  obtain rfl | hα := eq_or_ne α 0
  · simp [eq]
  -- Let `ℓ = α v + β`, and divide `β = α q + ρ`. The remainder `ρ` has smaller degree than
  -- `α = ℓ'`, so `|ρ| |u| ≤ |α| ≤ |f| |ℓ'| ≤ |ℓ| |u|`.
  have remainder : w (C (β % α)) ≤ w ℓ := by
    refine le_of_mul_le_mul_right ?_ (h.pos (C_ne_zero.2 X_ne_zero))
    calc w (C (β % α)) * w (C X) ≤ w (C α) :=
          map_mul_le_of_degree_lt (one_le_comap h.one_le C_injective) (degree_mod_lt β hα)
      _ ≤ w f * w (derivative ℓ) := by simpa [eq] using le_mul_of_one_le_left' h.one_le_self
      _ ≤ w ℓ * w (C X) := by grw [h.mul_derivative_le, mul_comm]
  -- The root `-q` of `ℓ - ρ = α (v + q)` is no nearer to `v` than zero. This bounds the first term.
  have leading : w (C α * Y) ≤ w ℓ :=
    calc w (C α * Y) ≤ w (C α * (Y - C (-(β / α)))) := by grw [map_mul, map_mul, ← nearest]
      _ = w (ℓ - C (β % α)) := by
        simp [eq, EuclideanDomain.mod_eq_sub_mul_div, mul_add, add_sub_assoc]
      _ ≤ w ℓ := w.map_sub_le le_rfl remainder
  -- The second term is `β = ℓ - α v`.
  have constant : w (C β) ≤ w ℓ := by simpa [eq] using w.map_sub_le le_rfl leading
  calc w.termNorm ℓ ≤ max (w.termNorm (C α * Y)) (w.termNorm (C β)) :=
        eq ▸ w.termNorm.map_add _ _
    _ = max (w (C α * Y)) (w (C β)) := by simp
    _ ≤ w ℓ := max_le leading constant

/-- A polynomial that is smaller than its largest term has degree at least two. -/
theorem two_le_natDegree (lt : w g < w.termNorm g) : 2 ≤ g.natDegree :=
  lt_of_not_ge fun linear ↦ lt.not_ge (h.termNorm_le nearest linear)

/-- The polar derivative has large terms. Let `ℓ` be linear, and let `g`, of degree `n`, be smaller
than its largest term. Then the largest term of `n ℓ' g - ℓ g'` is at least that of `ℓ g'`. (The two
summands do cancel if `g` is a power of `ℓ`, which is as large as its terms.) -/
theorem termNorm_le_termNorm_polarDeriv (linear : ℓ.natDegree = 1) (lt : w g < w.termNorm g) :
    w.termNorm (ℓ * derivative g) ≤ w.termNorm (polarDeriv ℓ g) := by
  -- Differentiate until `g'` is as large as its terms.
  induction g using degree_lt_wf.induction with | _ g ih
  have degree := h.two_le_natDegree nearest lt
  obtain le | lt' := le_or_gt (w.termNorm (derivative g)) (w (derivative g))
  · -- Then so is `ℓ g'`, and it cannot cancel the terms of `a g`, which is smaller than its terms.
    let a := g.natDegree * derivative ℓ
    have ha : a ≠ 0 := by simp [a, linear]; omega
    have first : w (a * g) < w.termNorm (a * g) := by
      grw [w.map_mul a, w.termNorm.map_mul a, ← le_termNorm a]
      exact mul_lt_mul_of_pos_left lt (h.pos ha)
    have second : w.termNorm (ℓ * derivative g) ≤ w (ℓ * derivative g) := by
      grw [map_mul, map_mul, le, h.termNorm_le nearest linear.le]
    calc w.termNorm (ℓ * derivative g) = w.termNorm (a * g - polarDeriv ℓ g) := by
          rw [polarDeriv, sub_sub_cancel]
      _ ≤ _ := w.termNorm.map_sub_le (termNorm_le_termNorm_sub first second) le_rfl
  -- Otherwise use the claim for `g'`, whose polar derivative is the derivative of that of `g`.
  calc w.termNorm (ℓ * derivative g) ≤ w.termNorm (ℓ * derivative (derivative g)) * w Y := by
        grw [map_mul, map_mul, le_termNorm_derivative_mul h.one_le lt', mul_assoc]
    _ ≤ w.termNorm (derivative (polarDeriv ℓ g)) * w Y := by
        grw [ih _ (degree_derivative_lt (by aesop)) lt', derivative_polarDeriv linear]
    _ ≤ w.termNorm (polarDeriv ℓ g) := termNorm_derivative_mul_le h.one_le _

/-- **Lowering the degree by two costs a factor `|u v| / |f|`.** Some `r` of degree at most
`deg g - 2`, or constant, has a term ratio at least that of `g` divided by this factor. -/
theorem exists_mul_termRatio_le (g : ℚ[X][Y]) : ∃ r : ℚ[X][Y],
    r.natDegree ≤ g.natDegree - 2 ∧ w f * w.termRatio g ≤ w (C X) * w Y * w.termRatio r := by
  obtain le | lt := le_or_gt (w.termNorm g) (w g)
  · -- Without cancellation take `r = 1`. The factor is at least one.
    have le_one : w.termRatio g ≤ 1 := div_le_one_of_le₀ le zero_le
    have f_le : w f ≤ w (C X) * w Y := by simpa using h.mul_derivative_le Y
    exact ⟨1, by simp, by grw [le_one, f_le, termRatio, map_one, map_one, div_one]⟩
  -- Otherwise take a polar derivative. Multiply the lower bound for its terms and the upper bound
  -- for its value.
  obtain ⟨n, degree⟩ := Nat.exists_eq_add_of_le' (h.two_le_natDegree nearest lt)
  obtain ⟨ℓ, linear, lower⟩ := exists_natDegree_polarDeriv_le degree
  set r := polarDeriv ℓ g
  have terms : w ℓ * w.termNorm g ≤ w.termNorm r * w Y := by
    grw [le_termNorm ℓ, le_termNorm_derivative_mul h.one_le lt, ← mul_assoc, ← map_mul,
      h.termNorm_le_termNorm_polarDeriv nearest linear lt]
  have value : w f * w r ≤ w (C X) * w ℓ * w g := h.mul_polarDeriv_le ℓ g
  have hg : 0 < w g := h.pos (ne_zero_of_natDegree_gt (h.two_le_natDegree nearest lt))
  have hℓ : 0 < w ℓ := h.pos (ne_zero_of_natDegree_gt linear.ge)
  refine ⟨r, by omega, le_of_mul_le_mul_left ?_ (mul_pos hℓ hg)⟩
  calc w ℓ * w g * (w f * w.termRatio g) = w f * (w ℓ * (w g * w.termRatio g)) := by ac_rfl
    _ ≤ w f * w r * w.termRatio r * w Y := by
      grw [mul_termRatio h.one_le, terms, ← mul_termRatio h.one_le, ← mul_assoc, ← mul_assoc]
    _ ≤ w (C X) * w ℓ * w g * w.termRatio r * w Y := by grw [value]
    _ = w ℓ * w g * (w (C X) * w Y * w.termRatio r) := by ac_rfl

/-- Lowering the degree by `2 j` costs a factor `(|u v| / |f|) ^ j`: some `r` of degree at most
`deg g - 2 j`, or constant, has a term ratio at least that of `g` divided by this factor. -/
theorem exists_pow_mul_termRatio_le (g : ℚ[X][Y]) (j : ℕ) :
    ∃ r : ℚ[X][Y], r.natDegree ≤ g.natDegree - 2 * j ∧
      w f ^ j * w.termRatio g ≤ (w (C X) * w Y) ^ j * w.termRatio r := by
  induction j with
  | zero => exact ⟨g, by simp⟩
  | succ j ih =>
    obtain ⟨r, degree, le⟩ := ih
    obtain ⟨s, lower, step⟩ := h.exists_mul_termRatio_le nearest r
    refine ⟨s, by omega, ?_⟩
    grw [pow_succ', mul_assoc, le, mul_left_comm, step, ← mul_assoc, ← pow_succ]

/-- **The bound for cancellation.** Let `w` have the Jacobian bound for `f`, and let
`|v| ≤ |v - c(u)|` for all `c`. Then the largest term of `g` is at most `(|u v| / |f|) ^ j |g|`, for
every `j ≥ ⌊deg g / 2⌋`. -/
theorem pow_mul_termRatio_le {j : ℕ} (hj : g.natDegree / 2 ≤ j) :
    w f ^ j * w.termRatio g ≤ (w (C X) * w Y) ^ j := by
  -- Lower the degree to one, where nothing cancels.
  obtain ⟨r, linear, le⟩ := h.exists_pow_mul_termRatio_le nearest g j
  have le_one : w.termRatio r ≤ 1 := div_le_one_of_le₀ (h.termNorm_le nearest (by omega)) zero_le
  grw [le, le_one, mul_one]

end HasJacobianBound

end BinaryValues
