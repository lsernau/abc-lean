import Lib.Elimination.Arithmetic.Height
import Lib.Elimination.Root.Bound

/-!
# Signs of algebraic functions of bounded degree and height

This file studies continuous functions whose values satisfy equations of bounded degree and height.
A polynomial has *size* `g` over a set `S ⊆ ℂ` if it arises, by substituting elements of `S`, from
an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. The bounds `τ s` for
sizes grow fast with `s` (`GrowthScale`).

Let `φ` be continuous on the real line, with each `φ t` a root of size `τ s` over `{t}`. Its graph
lies on the axis and a curve that does not meet the axis past `2 ^ 2 ^ τ (s + 5)`. So `φ` does not
change sign beyond this bound (`nonneg_of_frequently_nonneg`).

A further fact on roots of bounded size is recorded. If `S` is stable under complex conjugation,
their conjugates, real parts and absolute values are again such roots (`norm_mem_smallPolyRoots`).
The file serves linear recurrences, as in `Lib.Recurrence.StableClass`.
-/

open ComplexConjugate

namespace Size

/-- The field of algebraic numbers: the algebraic closure of `ℚ` in `ℂ`. -/
abbrev AlgebraicNumber : Type := algebraicClosure ℚ ℂ

variable {τ : GrowthScale} {s : ℕ}

section RealConstants

variable {S : Set ℂ} {a : ℂ} (real : conj '' S ⊆ S) (ha : a ∈ smallPolyRoots (τ s) S)
include real ha

/-- If `S` is stable under complex conjugation, so is the set of roots of size `τ s` over `S`. -/
theorem conj_mem_smallPolyRoots : conj a ∈ smallPolyRoots (τ s) S :=
  map_mem_smallPolyRoots (starRingEnd ℂ).injective real ha

/-- If `S` is stable under complex conjugation, the real part of a root of size `τ s` over `S` is a
root of size `τ (s + 20)` over `S`. -/
theorem re_mem_smallPolyRoots : (a.re : ℂ) ∈ smallPolyRoots (τ (s + 20)) S := by
  rw [Complex.re_eq_add_conj]
  exact div_mem_smallPolyRoots (s := s + 10)
    (add_mem_smallPolyRoots ha (conj_mem_smallPolyRoots real ha))
    (mem_smallPolyRoots_of_mem_smallPolyValues (ofNat_mem_smallPolyValues (τ.two_le _)))

/-- If `S` is stable under complex conjugation, the absolute value of a root of size `τ s` over `S`
is a root of size `τ (s + 22)` over `S`. -/
theorem norm_mem_smallPolyRoots : (‖a‖ : ℂ) ∈ smallPolyRoots (τ (s + 22)) S :=
  mem_smallPolyRoots_of_pow_mem_smallPolyRoots (s := s + 10) (n := 2)
    (Complex.mul_conj' a ▸ mul_mem_smallPolyRoots ha (conj_mem_smallPolyRoots real ha)) two_pos
      (τ.two_le _)

end RealConstants

open Set MvPolynomial in
/-- **No change of sign beyond an explicit bound.** Let `φ : ℝ → ℝ` be continuous, and let each
`φ t` be a root of a nonzero polynomial over `ℤ[t]` of degree and logarithmic height at most `τ s`.
If `φ` is nonnegative at arbitrarily large points, it is so at every point `x ≥ 2 ^ 2 ^ τ (s + 5)`.
-/
theorem nonneg_of_frequently_nonneg {x : ℝ} (hx : 2 ^ 2 ^ τ (s + 5) ≤ x) {φ : ℝ → ℝ}
    (continuous : Continuous φ) (small : ∀ t : ℝ, (φ t : ℂ) ∈ smallPolyRoots (τ s) {(t : ℂ)})
    (often : ∃ᶠ y in .atTop, 0 ≤ φ y) : 0 ≤ φ x := by
  -- The points `p t = (φ t, t)` lie on one plane curve `W = 0` of bounded size.
  let p (t : ℝ) (o : Option Unit) : ℂ := o.elim (φ t) fun _ => t
  have hp : Continuous p := continuous_pi <|
    Option.rec (Complex.continuous_ofReal.comp continuous) fun _ => Complex.continuous_ofReal
  obtain ⟨W, W_ne, W_small, vanishes⟩ := exists_common_equation_of_hasSmallRelation (k := ℂ)
    (τ := Option Unit) finite_empty (n := 2) (by simp) (τ s)
  have on_curve (t) : eval (p t) W = 0 := vanishes ℂ _ <|
    .of_mem_smallPolyRoots (i := none)
      (smallPolyRoots_mono le_rfl (by simp [p, Option.exists]) (small t))
  -- Divide `W` by the largest power of the first variable. The set `Z` where `φ t ≤ 0` and `p t` is
  -- a zero of the quotient is closed, and it holds all `t` with `φ t < 0`.
  obtain ⟨Q, Q_small, Q_ne, n, U, rfl⟩ := exists_eq_X_pow_mul W_small W_ne
  let Z := {t | φ t ≤ 0} ∩ {t | eval (p t) (X none * U + rename some Q) = 0}
  have closed : IsClosed Z := (isClosed_le continuous continuous_const).inter <|
    isClosed_eq ((continuous_eval _).comp hp) continuous_const
  have mem_Z {t} (neg : φ t < 0) : t ∈ Z := ⟨neg.le, by simpa [p, neg.ne] using on_curve t⟩
  -- The ray is connected. If `φ` took both signs, `Z` would meet the closed set `φ ≥ 0` there.
  by_contra! neg
  obtain ⟨y, nonneg, hy⟩ := (often.and_eventually (Filter.eventually_ge_atTop _)).exists
  obtain ⟨t, large : 2 ^ 2 ^ τ (s + 5) ≤ t, ge : 0 ≤ φ t, le : φ t ≤ 0, root⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Ici _ Z (isClosed_le continuous_const continuous)
      closed (fun t _ => (le_or_gt 0 (φ t)).imp_right mem_Z) ⟨y, hy, nonneg⟩ ⟨x, hx, mem_Z neg⟩
  -- At such a point `p t = (0, t)`, so `t` is a root of the constant term, against Cauchy's bound.
  have mem : (t : ℂ) ∈ smallPolyRoots (τ.exp 2 (s + 4)) ∅ :=
    mem_smallPolyRoots_iff_hasSmallRelation.2
      ⟨Q, smallPolysOver_mono (Nat.pow_le_pow_right two_pos (by small)) le_rfl Q_small, Q_ne,
        by simpa [p, le.antisymm ge, eval_rename] using! root⟩
  exact large.not_gt (lt_of_abs_lt (by simpa using norm_lt_two_pow_of_mem_smallPolyRoots mem))

end Size
