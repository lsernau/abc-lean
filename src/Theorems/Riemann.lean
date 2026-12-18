import Theorems.Bridge.CyclotomicZeta

/-!
# The Riemann hypothesis

The Riemann hypothesis for Mathlib's `riemannZeta`, for the Dirichlet L-functions
`DirichletCharacter.LFunction`, and for the Dedekind zeta function of a number field. Mathlib
defines `NumberField.dedekindZeta` as a Dirichlet series, so the last statements speak of its
analytic continuation, which exists and is unique. The proof for Dedekind zeta functions ends in
`New.Zeta.RiemannHypothesis.Main`. Dirichlet L-functions are factors of the zeta function of a
cyclotomic field, and `riemannZeta` is the L-function of the character modulo `1`. For Artin
L-functions see `Theorems.artin_holomorphy_riemannHypothesis`.
-/

open NumberField

namespace Theorems

/-- **The Riemann hypothesis** (Riemann, 1859), as stated in Mathlib: every zero `s ≠ 1` of
`riemannZeta` other than `-2, -4, …` has real part `1 / 2`. -/
theorem riemannHypothesis : _root_.RiemannHypothesis := by
  -- The zeros with `Re s ≤ 0` are the trivial ones, and `ζ` is the L-function modulo `1`.
  intro s zero nontrivial ne_one
  have pos : 0 < s.re := lt_of_not_ge fun le ↦
    nontrivial ((riemannZeta_eq_zero_iff_of_re_nonpos le).1 zero)
  exact Bridge.re_eq_half_of_LFunction_eq_zero (N := 1) 1 pos ne_one
    (by rwa [DirichletCharacter.LFunction_modOne_eq])

/-- **The generalized Riemann hypothesis** (Piltz, 1884). Every zero of a Dirichlet L-function in
the strip `0 < Re s < 1` has real part `1 / 2`. The character need not be primitive. Nothing is
claimed on zeros with `Re s ≤ 0`, nor on the value at `s = 1 / 2`. -/
theorem generalizedRiemannHypothesis {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (zero : χ.LFunction s = 0) (pos : 0 < s.re) (lt_one : s.re < 1) : s.re = 1 / 2 :=
  Bridge.re_eq_half_of_LFunction_eq_zero χ pos (ne_of_apply_ne Complex.re lt_one.ne) zero

/-- **The extended Riemann hypothesis.** Let `ζ` be the continuation of the Dedekind zeta function
of `K` to `ℂ \ {1}`. Every zero of `ζ` in the strip `0 < Re s < 1` has real part `1 / 2`. The
continuation exists (`exists_continuation_dedekindZeta`). -/
theorem extendedRiemannHypothesis (K : Type) [Field K] [NumberField K] {ζ : ℂ → ℂ}
    (differentiable : DifferentiableOn ℂ ζ {1}ᶜ)
    (eq : ∀ s : ℂ, 1 < s.re → ζ s = dedekindZeta K s) {s : ℂ}
    (zero : ζ s = 0) (pos : 0 < s.re) (lt_one : s.re < 1) : s.re = 1 / 2 := by
  -- By uniqueness of continuation, `(s - 1) ζ(s)` is the entire function `entireZeta K`.
  have same : Set.EqOn (entireZeta K) (fun s ↦ (s - 1) * ζ s) {s | 0 < s.re ∧ s ≠ 1} :=
    Bridge.eqOn_of_eq_of_one_lt_re (differentiable_entireZeta K).differentiableOn
      (.mul (by fun_prop) (differentiable.mono fun _ ↦ And.right))
      fun s hs ↦ by rw [entireZeta_eq_sub_one_mul_dedekindZeta K hs, eq s hs]
  exact Bridge.re_eq_half_of_entireZeta_eq_zero K pos
    (by simp [same ⟨pos, ne_of_apply_ne Complex.re lt_one.ne⟩, zero])

/-- **The extended Riemann hypothesis, with the continuation.** The function `(s - 1) ζ_K(s)`
extends from `Re s > 1` to an entire function `Z` (Hecke, 1917), and every zero of `Z` with
positive real part has real part `1 / 2`. So the continuation `Z s / (s - 1)` of `ζ_K` has a
simple pole at `s = 1` and no zero on the line `Re s = 1`; Mathlib's `dedekindZeta K s` itself is
only the Dirichlet series, and a junk value where it does not converge. Nothing is claimed on zeros
with `Re s ≤ 0`. -/
theorem extendedRiemannHypothesis_entire (K : Type) [Field K] [NumberField K] :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2 :=
  ⟨entireZeta K, differentiable_entireZeta K, fun _ ↦ entireZeta_eq_sub_one_mul_dedekindZeta K,
    fun _ ↦ Bridge.re_eq_half_of_entireZeta_eq_zero K⟩

/-- The Dedekind zeta function of a number field extends to a holomorphic function on `ℂ \ {1}`
(Hecke, 1917), so `extendedRiemannHypothesis` applies. -/
theorem exists_continuation_dedekindZeta (K : Type) [Field K] [NumberField K] :
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → ζ s = dedekindZeta K s := by
  obtain ⟨Z, entire, eq, -⟩ := extendedRiemannHypothesis_entire K
  refine ⟨fun s ↦ Z s / (s - 1), ?_, fun s hs ↦ ?_⟩
  · exact entire.differentiableOn.div (by fun_prop) fun s ↦ sub_ne_zero.2
  · simp [eq s hs, Complex.sub_one_ne_zero_of_one_lt_re hs]

end Theorems
