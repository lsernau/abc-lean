import Lib.Analysis.SumBounds
import Lib.LinearAlgebra.Rank.Basic
import Lib.LinearAlgebra.Determinant.Bounds
import Lib.Theta.LineBundle.Family
import Lib.Theta.LineBundle.Space

/-!
# Riemann's theta relations

This file proves Riemann's quartic relations between theta functions and deduces that theta
functions of even level have no common zero. Here `τ` is a point of the Siegel space of genus
`g = card ι`, and `E` is the standard symplectic form. The function `Θ_c` (`unitaryTheta`) is the
theta function with characteristic `c`, in real coordinates and normalised to have periodic absolute
value. Level `M` means `c ∈ M⁻¹ ℤ^{2g}`, the type of a theta function is its Chern class, and `η`
runs over `{0, 1/2}^{2g}`.

Riemann's relation compares products at four points `s ± w`, `z ± u` and at `s ± z`, `w ± u`. For
theta constants (`prod_theta_eq_sum`) it is Schur's orthogonality relation for the twisted
translations by the `η` on the theta functions of type `2 E`. It passes to theta functions
(`prod_unitaryTheta_eq_sum`; at even level, `exists_prod_unitaryThetaVector_eq_sum`). It follows
that `Θ_η(x)` is nonzero for some `η` (`unitaryThetaVector_ne_zero`). The estimates for theta
functions and their heights use both.

Reference: Mumford, Tata Lectures on Theta I, 1983, ch. II §6; Mumford, On the equations defining
abelian varieties I, 1966, §3; David, Philippon, Minorations des hauteurs normalisées … II, 2002,
Lemme 3.5.
-/

open Complex Matrix Heisenberg
open scoped Real

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace SiegelSpace

variable (τ : SiegelSpace ι)

omit [DecidableEq ι] in
/-- The theta constant `θ(τ; x; 0)` is an even function of its characteristic `x`. -/
theorem theta_neg (x : ι ⊕ ι → ℝ) : τ.theta (-x) 0 = τ.theta x 0 := by
  -- Change the sign of the index of summation.
  rw [theta, theta, ← (Equiv.neg _).tsum_eq]
  refine tsum_congr fun n ↦ congrArg exp ?_
  simp [dotProduct, mulVec, ← neg_add, -neg_add_rev]

/-- **Parity.** For each characteristic `c` of level `M`, the value `Θ_c(-x)` is a fixed root of
unity times `Θ_{-c}(x)`. -/
theorem exists_unitaryThetaVector_neg_eq {M : ℕ} [NeZero M] (c : ThetaChar ι M) : ∃ k : ℕ, ∀ x,
    τ.unitaryThetaVector M (-x) c = thetaRootOfUnity M ^ k * τ.unitaryThetaVector M x (-c) := by
  obtain ⟨l, lift, eq⟩ := c.exists_toReal_eq_div
  obtain ⟨k, reduce⟩ := exists_unitaryTheta_eq_pow_mul (M := M) (-l)
  have opposite : ((-l) · / M : _ → ℝ) = -c.toReal := funext (by simp [eq, neg_div])
  have residue : (↑) ∘ (-l) = -c := funext (by simp [← lift])
  -- As `θ` is even, `Θ_c(-x) = Θ_{-c}(x)`.
  have even (c x) : τ.unitaryTheta c (-x) = τ.unitaryTheta (-c) x := by
    simp [unitaryTheta_eq_symplecticPhase_mul_theta, symplecticPhase, ← τ.theta_neg (c + -x),
      add_comm]
  exact ⟨k, fun x ↦ by rw [unitaryThetaVector, even, ← opposite, reduce, residue]⟩

/-! ### Riemann's relation -/

/-- The four points `s ± w` and `z ± u`. -/
local notation "±[" s ", " w ", " z ", " u "]" => ![s + w, s - w, z + u, z - u]

/-- **Riemann's relation for theta constants** `θ(x) = θ(τ; x; 0)`. The product of the values of `θ`
at `a ± b` and `c ± d`, times `2^g`, is the sum over `η ∈ {0, 1/2}^{2g}` of `exp(2πi E(η, b - c))`
times the product of the values at `a ± (c - η)` and `(b + η) ± d`. -/
theorem prod_theta_eq_sum (a b c d : ι ⊕ ι → ℝ) :
    2 ^ Fintype.card ι * ∏ i, τ.theta (±[a, b, c, d] i) 0 = ∑ η : ThetaChar ι 2,
      symplecticPhase η.toReal (2 • (b - c)) *
        ∏ i, τ.theta (±[a, c - η.toReal, b + η.toReal, d] i) 0 := by
  -- As `θ` is even, the product is `F a b * F d c`, for the functions `F x = θ(x + ·) θ(x - ·)` of
  -- type `2 E`.
  let F (x y) := τ.theta (x + y) 0 * τ.theta (x - y) 0
  have mem (x) : F x ∈ τ.thetaSpace 2 := by
    simpa only [div_self'] using add_mul_sub_mem_thetaFunctions (by simp)
      τ.theta_mem_thetaFunctions τ.theta_mem_thetaFunctions x
  have product (b c) : ∏ i, τ.theta (±[a, b, c, d] i) 0 = F a b * F d c := by
    simp [Fin.prod_univ_four, F, ← τ.theta_neg (c - d), add_comm c, mul_assoc]
  -- Expand `F a` in the translates of `F d` by the points of order two.
  let T := twistedTranslation (2 • -J ι ℤ)
  calc _ = 2 ^ Fintype.card ι * F d c * F a b := by simp only [product, mul_assoc, mul_comm (F d c)]
    _ = ∑ η : ThetaChar ι 2, T (-η.toReal) (F a) c * T η.toReal (F d) b :=
        (congrFun (smul_eq_sum_twistedTranslation (mem d) (mem a) c) b).trans (Finset.sum_apply ..)
    _ = _ := Finset.sum_congr rfl fun η _ ↦ by
        -- The translations give the phases `exp(-2πi E(η, c))` and `exp(2πi E(η, b))`.
        rw [product]
        simp [T, twistedTranslation_apply, symplecticPhase, sub_eq_add_neg, two_smul, mul_add,
          exp_add, Complex.exp_neg, field]

/-- **Riemann's relation.** Take the functions `Θ` with the characteristics `a ± b`, `c ± d` in
order at the points `s ± w`, `z ± u`. Their product, times `2^g`, is the sum over
`η ∈ {0, 1/2}^{2g}` of `exp(2πi E(η, b - c))` times the same product for the characteristics
`a ± (c - η)`, `(b + η) ± d` and the points `s ± z`, `w ± u` (Mumford, *Tata Lectures on Theta I*,
II §6). -/
theorem prod_unitaryTheta_eq_sum (a b c d s w z u : ι ⊕ ι → ℝ) :
    2 ^ Fintype.card ι * ∏ i, τ.unitaryTheta (±[a, b, c, d] i) (±[s, w, z, u] i) =
      ∑ η : ThetaChar ι 2, symplecticPhase η.toReal (2 • (b - c)) *
        ∏ i, τ.unitaryTheta (±[a, c - η.toReal, b + η.toReal, d] i) (±[s, z, w, u] i) := by
  -- Each `Θ_c(x)` is the phase `e(c, x) = exp(πi E(c, x))` times `θ(c + x)`. By bilinearity
  -- `e(a + b, s + w) e(a - b, s - w) = e(a, s)² e(b, w)²`.
  let e := symplecticPhase (ι := ι)
  have product (b c w z) : ∏ i, τ.unitaryTheta (±[a, b, c, d] i) (±[s, w, z, u] i) =
      (e a s * e b w * e c z * e d u) ^ 2 * ∏ i, τ.theta (±[a + s, b + w, c + z, d + u] i) 0 := by
    simp [Fin.prod_univ_four, unitaryTheta_eq_symplecticPhase_mul_theta, e, symplecticPhase,
      add_add_add_comm a, add_add_add_comm c, sub_add_sub_comm, mul_add, mul_sub, exp_add, exp_sub,
      Complex.exp_neg, field]
  -- Apply the relation for constants. The phases agree, again by bilinearity.
  have phase (η) : (e a s * e b w * e c z * e d u) ^ 2 * e η (2 • (b + w - (c + z))) =
      e η (2 • (b - c)) * (e a s * e (c - η) z * e (b + η) w * e d u) ^ 2 := by
    simp [e, symplecticPhase, two_smul, mul_add, mul_sub, exp_add, exp_sub, Complex.exp_neg, field]
  rw [product, mul_left_comm, prod_theta_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← mul_assoc, phase, mul_assoc, product, add_sub_right_comm c, add_right_comm b]

/-! ### The relation at level `M` -/

variable {M : ℕ} [NeZero M]

/-- **Riemann's quartic relation** for the unitary theta functions of an even level `M`. Let the
classes modulo `2` of four characteristics `c j` have sum zero. Then `2^g` times the product of
their functions, taken in order at `s + w`, `s - w`, `z + u`, `z - u`, is a sum of `4^g` products of
four functions of level `M` at `s + z`, `s - z`, `w + u`, `w - u`, each times a power of
`exp(πi / M²)`. The exponents and characteristics depend neither on `τ` nor on the points. -/
theorem exists_prod_unitaryThetaVector_eq_sum (even : Even M) {c : Fin 4 → ThetaChar ι M}
    (hc : ∑ j, (c j).parity = 0) :
    ∃ (k : ThetaChar ι 2 → ℕ) (e : ThetaChar ι 2 → Fin 4 → ThetaChar ι M),
    ∀ (τ : SiegelSpace ι) s w z u,
      2 ^ Fintype.card ι * ∏ j, τ.unitaryThetaVector M (±[s, w, z, u] j) (c j) =
        ∑ η, thetaRootOfUnity M ^ k η * ∏ j, τ.unitaryThetaVector M (±[s, z, w, u] j) (e η j) := by
  -- Write `c j = n j / M` and `η = m η / M`. By the parity condition `n 0 - n 1 - n 2 - n 3 = 2 h`.
  choose n (lift : ∀ j, Int.cast ∘ n j = c j)
    (point : ∀ j, (c j).toReal = (n j · / M : _ → ℝ)) using fun j => (c j).exists_toReal_eq_div
  choose m _ half using fun η : ThetaChar ι 2 => (η.raiseLevel M).exists_toReal_eq_div
  simp only [ThetaChar.toReal_raiseLevel even.two_dvd] at half
  have even_sum (s) : Even (n 0 s - n 1 s - n 2 s - n 3 s) := by
    rw [← ZMod.intCast_eq_zero_iff_even]
    simpa [← lift, ThetaChar.parity, even.two_dvd, Fin.sum_univ_four, CharTwo.sub_eq_add] using
      congrFun hc s
  choose h sum_eq using even_sum
  simp only [sub_eq_iff_eq_add] at sum_eq
  -- Write the `c j` as sums and differences, by means of their halves `x j`. The characteristics on
  -- the right of Riemann's relation are `c j ∓ (h / M + η)`, so they have the form `l η j / M`.
  let x (j) := (c j).toReal / 2
  have left (j) : (c j).toReal = ±[x 0 + x 1, x 0 - x 1, x 2 + x 3, x 2 - x 3] j := by
    ext
    fin_cases j <;> simp [x]
  let l (η j) := n j + ![-1, 1, 1, 1] j • (h + m η)
  have right (η j) : ±[x 0 + x 1, x 2 + x 3 - η.toReal, x 0 - x 1 + η.toReal, x 2 - x 3] j =
      (l η j · / M : _ → ℝ) := by
    ext
    fin_cases j <;> simp [x, l, point, half, sum_eq] <;> ring
  -- So the coefficients are powers of the root of unity, and reducing `l η j` costs such powers.
  choose k₀ coefficient using fun η => exists_pow_eq_symplecticPhase
    (y := 2 • (x 0 - x 1 - (x 2 + x 3))) (m η) (n 0 - n 1 - (n 2 + n 3)) (half η)
    (funext (by simp [x, point, field]))
  choose k reduce using exists_unitaryTheta_eq_pow_mul (ι := ι) (M := M)
  refine ⟨fun η => k₀ η + ∑ j, k (l η j), fun η j => (↑) ∘ l η j, fun τ s w z u => ?_⟩
  calc 2 ^ Fintype.card ι * ∏ j, τ.unitaryTheta (c j).toReal (±[s, w, z, u] j)
    _ = ∑ η, thetaRootOfUnity M ^ k₀ η * ∏ j, τ.unitaryTheta (l η j · / M) (±[s, z, w, u] j) := by
      simp only [left, prod_unitaryTheta_eq_sum, coefficient, right]
    _ = _ := by
      simp only [reduce, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, mul_assoc]

/-! ### Nonvanishing -/

/-- The theta functions of an even level have no common zero. -/
theorem unitaryThetaVector_ne_zero (even : Even M) (x : ι ⊕ ι → ℝ) :
    τ.unitaryThetaVector M x ≠ 0 := fun zero ↦ by
  -- For some `a` the product `Θ_0(a + x)³ Θ_0(a - x)` is not zero. But Riemann's relation writes it
  -- as a sum of products whose third factor is taken at `x`.
  obtain ⟨a, add_ne, sub_ne⟩ :
      ∃ a, τ.unitaryThetaVector M (a + x) 0 ≠ 0 ∧ τ.unitaryThetaVector M (a - x) 0 ≠ 0 :=
    τ.exists_unitaryTheta_add_ne_zero _ _ x
  obtain ⟨k, e, relation⟩ := exists_prod_unitaryThetaVector_eq_sum (ι := ι) even (c := 0)
    (by simp [ThetaChar.parity])
  simpa [Fin.prod_univ_four, zero, add_ne, sub_ne] using relation τ a x (a + x) 0

/-- The theta nulls of an even level are not all zero. -/
theorem thetaNull_ne_zero_of_even (even : Even M) : τ.thetaNull M ≠ 0 := by
  simpa using τ.unitaryThetaVector_ne_zero even 0

/-- Let `m` be a vector of odd numbers. Each class `s` modulo `2` contains a characteristic `c` of
level four such that the theta constant with characteristic `(mᵢ cᵢ)` is not zero. -/
theorem exists_parity_eq_theta_mul_ne_zero {m : ι ⊕ ι → ℕ} (odd : ∀ i, Odd (m i))
    (s : ThetaChar ι 2) :
    ∃ c : ThetaChar ι 4, c.parity = s ∧ τ.theta (fun i => m i * c.toReal i) 0 ≠ 0 := by
  -- Some `Θ_{η / 2}` is not zero at `x = m s / 4`. Take `c = s / 4 + η / 2`.
  choose j m_eq using odd
  let x (i) : ℝ := m i * (s i).val / 4
  obtain ⟨η, ne_zero⟩ := Function.ne_iff.1 (τ.unitaryThetaVector_ne_zero even_two x)
  have digits : ∀ a b : ZMod 2, ∃ c : ZMod 4, c.cast = a ∧ c.val = a.val + 2 * b.val := by decide
  choose c parity val_eq using fun i ↦ digits (s i) (η i)
  -- As `m = 2 j + 1`, the characteristic `m c` is `η / 2 + x` up to the integral vector `j η`.
  have char_eq : (fun i => m i * ThetaChar.toReal c i) =
      η.toReal + x + Int.cast ∘ fun i => (j i * (η i).val : ℤ) := by
    ext i
    simp [x, ThetaChar.toReal, val_eq, m_eq, -ZMod.natCast_val]
    ring
  refine ⟨c, funext parity, ?_⟩
  -- So its theta constant is `Θ_{η / 2}(x)` times a phase.
  rw [char_eq, theta_add_intCast]
  simpa [unitaryThetaVector, unitaryTheta_eq_symplecticPhase_mul_theta, zpow_ne_zero] using ne_zero

/-- Each class `s` modulo `2` contains a characteristic of level four whose theta null is not
zero. -/
theorem exists_parity_eq_thetaNull_ne_zero (s : ThetaChar ι 2) :
    ∃ c : ThetaChar ι 4, c.parity = s ∧ τ.thetaNull 4 c ≠ 0 := by
  simpa [thetaNull] using τ.exists_parity_eq_theta_mul_ne_zero (fun _ => odd_one) s

/-- If `4 ∣ M`, the products of theta nulls over the sets in `cuspSupports` have no common zero on
Siegel space. -/
theorem isOffZeroLocus_thetaNull (hM : 4 ∣ M) :
    IsOffZeroLocus (cuspSupports ι M) (τ.thetaNull M) :=
  exists_mem_cuspSupports_iff.2 <| by
    simpa [τ.thetaNull_raiseLevel hM] using τ.exists_parity_eq_thetaNull_ne_zero

end SiegelSpace

end
