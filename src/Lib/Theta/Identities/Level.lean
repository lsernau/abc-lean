import Lib.Theta.Series
import Lib.Theta.Basic

/-!
# Theta functions of finite level

This file describes how a theta function with rational characteristic depends on the way the
characteristic is written. Here `τ` is a period matrix of size `g`. A characteristic of level `M`
(`ThetaChar`) is a vector `c` in `(ℤ/M)^{2g}`; it stands for `c / M`, with entries in `[0, 1)`. For
even `M` its parity class is its class modulo two. The root of unity `ζ = thetaRootOfUnity M` is
`exp (2πi / 2M²)`.

Adding an integer vector to a characteristic multiplies the theta function by a sign and a
symplectic phase, which at points of order dividing `M` is a power of `ζ`
(`exists_pow_eq_symplecticPhase`). The theta function with characteristic `c / M` depends only on
`c` modulo `2 M²` (`SiegelSpace.theta_intCast_div_congr`). A theta null of level `N` is also one of
each level divisible by `N` (`SiegelSpace.thetaNull_raiseLevel`). The file is used for
Riemann's relation, the transformation law, markings, local heights, size estimates and the Fourier
expansions of theta nulls.
-/

open Complex Matrix
open scoped Real

noncomputable section

variable {ι : Type}

/-- Integer vectors that are congruent modulo `N` differ by a multiple of `N`. -/
theorem ZMod.exists_eq_add_nsmul_of_intCast_comp_eq {κ : Type} {N : ℕ} {y y' : κ → ℤ}
    (congr : (Int.cast ∘ y : κ → ZMod N) = Int.cast ∘ y') : ∃ l : κ → ℤ, y' = y + N • l := by
  choose l hl using fun s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun congr s)
  exact ⟨l, funext fun s => by simpa using eq_add_of_sub_eq' (hl s)⟩

/-- Every integer power of `ζ` is a root of unity of order dividing `2 M²`. -/
theorem thetaRootOfUnity_zpow_pow {M : ℕ} [NeZero M] (r : ℤ) :
    (thetaRootOfUnity M ^ r) ^ (2 * M ^ 2) = 1 := by
  rw [← zpow_natCast, zpow_comm, isPrimitiveRoot_thetaRootOfUnity.zpow_eq_one, _root_.one_zpow]

/-- For two points `x = l / M` and `y = m / M` of order dividing `M`, the symplectic phase
`exp (π i E(x, y))` is a power of `ζ`. -/
theorem exists_pow_eq_symplecticPhase [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    {x y : ι ⊕ ι → ℝ} (l m : ι ⊕ ι → ℤ) (hx : x = (l · / M : _ → ℝ))
    (hy : y = (m · / M : _ → ℝ)) :
    ∃ k : ℕ, thetaRootOfUnity M ^ k = symplecticPhase x y := by
  -- The exponent is `π i E(l, m) / M²`, with `E(l, m)` an integer.
  have root : symplecticPhase x y ^ (2 * M ^ 2) = 1 := by
    have M_ne := NeZero.ne M
    rw [symplecticPhase, ← exp_nat_mul, exp_eq_one_iff]
    use bilinForm (-J ι ℤ) l m
    simp [hx, hy, ↓bilinForm_neg_J, dotProduct, div_mul_div_comm, ← Finset.sum_div, field]
  exact (isPrimitiveRoot_thetaRootOfUnity.eq_pow_of_pow_eq_one root).imp fun _ => And.right

/-! ### Characteristics -/

namespace ThetaChar

variable {M N : ℕ}

/-- A characteristic of level `N`, written at a level `M` divisible by `2 N`, is zero modulo two. -/
theorem parity_raiseLevel [NeZero M] (dvd : 2 * N ∣ M) (c : ThetaChar ι N) :
    (c.raiseLevel M).parity = 0 := by
  funext s
  have even : 2 ∣ M / N := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
  exact (ZMod.cast_natCast (dvd_of_mul_right_dvd dvd) _).trans
    ((ZMod.natCast_eq_zero_iff _ _).2 (even.mul_left _))

/-- Write a characteristic of level `N` at a level `M` divisible by `2 N`, and add an integer vector
`l`. The parity class of the sum is `l` modulo two. -/
theorem parity_raiseLevel_add [NeZero M] (dvd : 2 * N ∣ M) (c : ThetaChar ι N) (l : ι ⊕ ι → ℤ) :
    (c.raiseLevel M + Int.cast ∘ l).parity = Int.cast ∘ l := funext fun s => by
  simpa [parity, dvd_of_mul_right_dvd dvd] using congrFun (c.parity_raiseLevel dvd) s

/-- A characteristic of level `M` is `l / M` for an integer vector `l` that represents it. -/
theorem exists_toReal_eq_div [NeZero M] (c : ThetaChar ι M) :
    ∃ l : ι ⊕ ι → ℤ, Int.cast ∘ l = c ∧ c.toReal = (l · / M : _ → ℝ) :=
  ⟨fun s => (c s).val, funext (by simp), rfl⟩

/-- The standard additive character takes the entry `c s` to `exp(2πi c s / M)`. -/
theorem stdAddChar_apply [NeZero M] (c : ThetaChar ι M) (s) :
    ZMod.stdAddChar (c s) = exp (2 * π * I * c.toReal s) := by
  simp [ZMod.stdAddChar_apply, ZMod.toCircle_apply, toReal, mul_div_assoc, -ZMod.natCast_val]

/-- On a half-integer characteristic, written at an even level, the standard additive character is a
sign. -/
theorem stdAddChar_raiseLevel_two [NeZero M] (even : Even M) {η : ThetaChar ι 2} {s} {n : ℤ}
    (eq : η s = n) : ZMod.stdAddChar (η.raiseLevel M s) = (-1 : ℂ) ^ n := by
  rw [stdAddChar_apply, toReal_raiseLevel even.two_dvd, ← stdAddChar_apply, eq,
    ZMod.stdAddChar_coe, ← exp_pi_mul_I, ← exp_int_mul]
  ring_nf

theorem toReal_zero : (0 : ThetaChar ι M).toReal = 0 := by
  ext s
  simp [toReal]

end ThetaChar

/-! ### Theta functions -/

namespace SiegelSpace

variable [Fintype ι] (τ : SiegelSpace ι) {M N : ℕ}

/-- Writing a characteristic of level `N` at a level `M` divisible by `N` does not change its theta
null. -/
theorem thetaNull_raiseLevel [NeZero M] (h : N ∣ M) (c : ThetaChar ι N) :
    τ.thetaNull M (c.raiseLevel M) = τ.thetaNull N c := by
  simp only [thetaNull, ThetaChar.toReal_raiseLevel h]

/-- For an integer vector `c`, the theta function with characteristic `c / M` depends only on `c`
modulo `2 M²`. -/
theorem theta_intCast_div_congr [NeZero M] {c c' : ι ⊕ ι → ℤ}
    (congr : (Int.cast ∘ c : _ → ZMod (2 * M ^ 2)) = Int.cast ∘ c') :
    τ.theta (c · / M) = τ.theta (c' · / M) := by
  -- The characteristics differ by an integer vector `2 M w`, whose sign and phase are one.
  classical
  obtain ⟨w, rfl⟩ := ZMod.exists_eq_add_nsmul_of_intCast_comp_eq congr
  have M_ne := NeZero.ne M
  have phase : symplecticPhase (c · / M) (Int.cast ∘ ((2 * M) • w)) = 1 := by
    refine exp_eq_one_iff.2 ⟨bilinForm (-J ι ℤ) c w, ?_⟩
    simp [↓bilinForm_neg_J, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, mul_left_comm,
      ← Finset.mul_sum, field]
  ext z
  calc _ = τ.theta ((c · / M : _ → ℝ) + Int.cast ∘ ((2 * M) • w)) z := by
        simp only [theta_add_intCast, (even_two_mul M).neg_one_zpow_nsmul_dotProduct, phase,
          one_mul]
    _ = _ := congrArg (τ.theta · z) (funext (by simp [field]))

end SiegelSpace

end
