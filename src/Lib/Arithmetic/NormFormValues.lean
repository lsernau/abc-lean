import Lib.Arithmetic.BinaryValues

/-!
# Landau's bound for the values of a binary norm form

This file proves the upper bound of Landau and Bernays: if the integer `Δ` is not a square, then
`x ^ 2 - Δ y ^ 2` takes `O(Y / √(log Y))` values of absolute value at most `Y` on `ℤ × ℤ`
(`NormFormValues.hasLandauBound_normForm`). The same bound follows for a rational polynomial that is
a norm `p² - Δ q²` up to constants (`BinaryValues.hasLandauBound_of_smul_eq_norm`), which is used in
the descent of `New.Corollaries.IntegerValues`.

The proof is elementary. Up to sign, a value is a square times a number modulo which `Δ` is a
square, and all such numbers up to `Y` divide one `b ^ 2 - Δ`. By Thue's lemma two divisors `m`,
`m'` of `b ^ 2 - Δ` are determined, up to boundedly many choices, by an integer point of size at
most `√(m m')`. Hence the reciprocals of the divisors up to `Y` add up to `O(√(log Y))`, and
Chebyshev's method (`Set.HasLandauBound.of_sq_sum_inv_le`) turns this sum into a count.

Reference: Bernays, dissertation, Göttingen, 1912, pp. 59, 115–116, as stated in Brink, Moree,
Osburn, Principal forms X^2+nY^2 representing many integers, 2011, eq. (2); cf. Landau 1908.
-/

open Finset
open scoped Classical

namespace NormFormValues

variable {Δ : ℤ} {m m' : ℕ}

/-- **Thue's lemma** for two congruences. For `m, m' > 0`, some integer point `(x, y) ≠ 0` with
`k = max |x| |y| ≤ √(m m')` has `x ≡ b y` modulo `m` and `x ≡ -b y` modulo `m'`. -/
theorem thue_lemma_two_moduli (hm : 0 < m) (hm' : 0 < m') (b : ℤ) : ∃ k > 0, k ^ 2 ≤ m * m' ∧
    ∃ x y : ℤ, (x, y) ∈ box k ∧ (m : ℤ) ∣ x - b * y ∧ (m' : ℤ) ∣ x + b * y := by
  -- The two residues take `m m'` values.
  have := NeZero.of_pos hm
  have := NeZero.of_pos hm'
  let residues : ℤ × ℤ →+ ZMod m × ZMod m' :=
    .mk' (fun z ↦ ((z.1 - b * z.2 : ℤ), (z.1 + b * z.2 : ℤ))) <| by
      simp [mul_add, add_add_add_comm, add_sub_add_comm]
  obtain ⟨⟨x, y⟩, ne, zero, le⟩ := (Module.Basis.finTwoProd ℤ).exists_map_eq_zero_abs_repr_le
    residues (Real.sqrt_nonneg (m * m' : ℕ)) (by simp [-Nat.cast_mul])
  have dvd : (m : ℤ) ∣ x - b * y ∧ (m' : ℤ) ∣ x + b * y := by
    simpa only [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Prod.mk_eq_zero] using! zero
  let k := max x.natAbs y.natAbs
  have k_le : k ≤ √(m * m' : ℕ) := by simpa [k, -Nat.cast_mul] using ⟨le 0, le 1⟩
  exact ⟨k, by grind [Prod.mk_eq_zero], mod_cast (Real.le_sqrt (by simp) (by positivity)).1 k_le,
    x, y, by simp [k], dvd⟩

/-- If `u` and `v` divide `b ^ 2 - Δ`, and `u ∣ x - b y` and `v ∣ x + b y`, then `u v` divides
`2 Δ (x ^ 2 - Δ y ^ 2)`. -/
theorem mul_dvd_normForm {b x y u v : ℤ} (hu : u ∣ b ^ 2 - Δ) (hv : v ∣ b ^ 2 - Δ)
    (dvd_sub : u ∣ x - b * y) (dvd_add : v ∣ x + b * y) : u * v ∣ 2 * Δ * (x ^ 2 - Δ * y ^ 2) := by
  -- The right side lies in the product of the ideals `(x - b y, b ^ 2 - Δ)`,
  -- `(x + b y, b ^ 2 - Δ)`.
  have identity : 2 * Δ * (x ^ 2 - Δ * y ^ 2) =
      (x - b * y) * (2 * Δ * (x + b * y) - b * y * (b ^ 2 - Δ)) +
        (b ^ 2 - Δ) * (b * y * (x + b * y) - 2 * y ^ 2 * (b ^ 2 - Δ)) := by ring
  have second (s t : ℤ) : v ∣ s * (x + b * y) - t * (b ^ 2 - Δ) :=
    (dvd_add.mul_left s).sub (hv.mul_left t)
  rw [identity]
  exact (mul_dvd_mul dvd_sub (second ..)).add (mul_dvd_mul hu (second ..))

variable (hΔ : ¬ IsSquare Δ)
include hΔ

/-- As `Δ` is not a square, `b ^ 2 - Δ` is not zero. -/
theorem sq_sub_ne_zero (b : ℤ) : b ^ 2 - Δ ≠ 0 := fun zero ↦ hΔ ⟨b, by linarith⟩

/-- Any two numbers of the form `b ^ 2 - Δ` divide a third. So finitely many congruences
`b ^ 2 ≡ Δ`, each of which has a solution, have a common solution. -/
theorem directed_dvd_sq_sub : Directed (· ∣ ·) fun b : ℕ ↦ (b : ℤ) ^ 2 - Δ := by
  -- Their least common multiple is a product of coprime divisors `a` of the first and `a'` of the
  -- second. By the Chinese remainder theorem take `c ≡ b` modulo `a` and `c ≡ b'` modulo `a'`.
  intro b b'
  let m (b : ℕ) := (b ^ 2 - Δ).natAbs
  have ne (b) : m b ≠ 0 := Int.natAbs_ne_zero.2 (sq_sub_ne_zero hΔ b)
  have coprime := (m b).coprime_factorizationLCMLeft_factorizationLCMRight (m b')
  obtain ⟨c, hc, hc'⟩ := Nat.chineseRemainder coprime b b'
  have root {a b : ℕ} (hc : c ≡ b [MOD a]) (dvd : a ∣ m b) : ↑a ∣ c ^ 2 - Δ :=
    (((Int.natCast_modEq_iff.2 hc).pow 2).sub_right Δ).dvd_iff.2 (Int.natCast_dvd.2 dvd)
  have lcm_dvd : ↑((m b).lcm (m b')) ∣ c ^ 2 - Δ := by
    rw [← Nat.factorizationLCMLeft_mul_factorizationLCMRight (ne b) (ne b')]
    exact coprime.isCoprime.mul_dvd (root hc (Nat.factorizationLCMLeft_dvd_left ..))
      (root hc' (Nat.factorizationLCMRight_dvd_right ..))
  exact ⟨c, Int.coe_lcm_dvd_iff.1 lcm_dvd⟩

/-- Let `Δ` not be a square. For some constant `c`, and uniformly in `b`, the greatest common
divisors of `b ^ 2 - Δ` with `x - b y` and `x + b y` have a product of at most `c k ^ 2`, where
`k = max |x| |y| > 0`. -/
theorem exists_gcd_mul_gcd_le : ∃ c : ℕ, ∀ (b x y : ℤ), ∀ k > 0, (x, y) ∈ box k →
    (b ^ 2 - Δ).gcd (x - b * y) * (b ^ 2 - Δ).gcd (x + b * y) ≤ c * k ^ 2 := by
  -- The product divides `2 Δ (x ^ 2 - Δ y ^ 2)`, which is not zero.
  refine ⟨(2 * Δ).natAbs * (1 + Δ.natAbs), fun b x y k pos mem ↦ ?_⟩
  have size : max x.natAbs y.natAbs = k := Int.mem_box.1 mem
  have norm_ne : x ^ 2 - Δ * y ^ 2 ≠ 0 := by
    -- This is the norm of `x + y √Δ`.
    have ne : (⟨x, y⟩ : ℤ√Δ) ≠ 0 := by rintro ⟨⟩; lia
    simpa [Zsqrtd.norm, sq, mul_assoc] using (Zsqrtd.norm_eq_zero (not_exists.1 hΔ) _).not.2 ne
  have Δ_ne : Δ ≠ 0 := by simpa using sq_sub_ne_zero hΔ 0
  obtain ⟨x_le, y_le⟩ := max_le_iff.1 size.le
  calc _ ≤ (2 * Δ * (x ^ 2 - Δ * y ^ 2)).natAbs :=
        Nat.le_of_dvd (by simp [Δ_ne, norm_ne]) <| Int.natCast_dvd.1 <| mul_dvd_normForm
          (Int.gcd_dvd_left ..) (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..) (Int.gcd_dvd_right ..)
    _ ≤ (2 * Δ).natAbs * (k ^ 2 + Δ.natAbs * k ^ 2) := by
        grw [Int.natAbs_mul, Int.natAbs_sub_le, Δ.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, x_le,
          y_le]
    _ = _ := by ring

/-- Let `Δ` not be a square. For some constant `C`, and uniformly in `b`, the sum of `1 / m` over
divisors `m ≤ n` of `b ^ 2 - Δ` has a square of at most `C (1 + 1 / 2 + ⋯ + 1 / n)`. -/
theorem exists_sq_sum_inv_le_harmonic :
    ∃ C : ℕ, ∀ (b : ℤ) (n : ℕ), ∀ F ⊆ Ioc 0 n, (∀ m ∈ F, (m : ℤ) ∣ b ^ 2 - Δ) →
      (∑ m ∈ F, (m : ℝ)⁻¹) ^ 2 ≤ C * harmonic n := by
  -- By Thue's lemma two divisors `m`, `m'` divide `x - b y`, `x + b y` for a point of size
  -- `k ≤ √(m m')`. Their cofactors `i`, `i'` in the greatest common divisors with `b ^ 2 - Δ` are
  -- at most `c`, and the tuple of `k`, `(x, y)`, `i`, `i'` determines the pair `m`, `m'`.
  obtain ⟨c, gcd_mul_le⟩ := exists_gcd_mul_gcd_le hΔ
  refine ⟨8 * c ^ 2, fun b n F subset dvd ↦ ?_⟩
  let g := (b ^ 2 - Δ).gcd
  have g_pos (a) : 0 < g a := Int.gcd_pos_of_ne_zero_left a (sq_sub_ne_zero hΔ b)
  let tuples := (Icc 1 n).sigma fun k ↦ (box k : Finset (ℤ × ℤ)) ×ˢ Icc 1 c ×ˢ Icc 1 c
  let pair : (_ : ℕ) × (ℤ × ℤ) × ℕ × ℕ → ℕ × ℕ :=
    fun ⟨_, (x, y), i, i'⟩ ↦ (g (x - b * y) / i, g (x + b * y) / i')
  have onto : ∀ p ∈ F ×ˢ F, ∃ t ∈ tuples, t.1 ^ 2 ≤ p.1 * p.2 ∧ pair t = p := by
    rintro ⟨m, m'⟩ both
    obtain ⟨hm, hm'⟩ : m ∈ F ∧ m' ∈ F := mem_product.1 both
    obtain ⟨pos, le⟩ := mem_Ioc.1 (subset hm)
    obtain ⟨pos', le'⟩ := mem_Ioc.1 (subset hm')
    obtain ⟨k, k_pos, k_le, x, y, mem, dvd_sub, dvd_add⟩ := thue_lemma_two_moduli pos pos' b
    obtain ⟨i, hi⟩ : m ∣ g (x - b * y) := Int.dvd_gcd (dvd m hm) dvd_sub
    obtain ⟨i', hi'⟩ : m' ∣ g (x + b * y) := Int.dvd_gcd (dvd m' hm') dvd_add
    have i_pos : 0 < i := Nat.pos_of_mul_pos_left ((g_pos _).trans_eq hi)
    have i'_pos : 0 < i' := Nat.pos_of_mul_pos_left ((g_pos _).trans_eq hi')
    have product : m * i * (m' * i') ≤ c * (m * m') := by
      grw [← hi, ← hi', gcd_mul_le b x y k k_pos mem, k_le]
    have small : i * i' ≤ c := le_of_mul_le_mul_left (by linarith) (mul_pos pos pos')
    have i_le : i ≤ c ∧ i' ≤ c := by constructor <;> nlinarith only [small, i_pos, i'_pos]
    have le_n : k ≤ n := by nlinarith only [k_le, le, le']
    exact ⟨⟨k, (x, y), i, i'⟩, by grind, k_le, by simp [pair, hi, hi', i_pos, i'_pos]⟩
  choose! t mem size inverse using onto
  -- There are `8 k` points of size `k`.
  calc (∑ m ∈ F, (m : ℝ)⁻¹) ^ 2 = ∑ p ∈ F ×ˢ F, ((p.1 * p.2 : ℕ) : ℝ)⁻¹ := by
        simp [sq, sum_mul_sum, sum_product, mul_comm]
    _ ≤ ∑ t ∈ tuples, ((t.1 ^ 2 : ℕ) : ℝ)⁻¹ := by
        refine sum_le_sum_of_injOn t (Set.LeftInvOn.injOn inverse) (image_subset_iff.2 mem)
          (fun p hp ↦ ?_) (by simp)
        have pos : 0 < (t p).1 := (mem_Icc.1 (mem_sigma.1 (mem p hp)).1).1
        grw [size p hp]
    _ = ∑ k ∈ Icc 1 n, 8 * c ^ 2 * (k : ℝ)⁻¹ := (sum_sigma ..).trans <|
        sum_congr rfl fun k hk ↦ by simp [Int.card_box (n := k) (by grind), field]
    _ = _ := by simp [harmonic_eq_sum_Icc, mul_sum]

/-- If `Δ` is not a square, there are `O(N / √(log N))` numbers `m ≤ N` modulo which it is a
square. -/
theorem hasLandauBound_dvd_sq_sub :
    Set.HasLandauBound (Nat.cast '' {m : ℕ | ∃ b : ℕ, ↑m ∣ b ^ 2 - Δ}) := by
  -- These numbers are closed under divisors, so it is enough to bound their reciprocals.
  obtain ⟨C, sq_le⟩ := exists_sq_sum_inv_le_harmonic hΔ
  refine .of_sq_sum_inv_le (C := C) (by simp [sq_sub_ne_zero hΔ])
    (fun _ ⟨b, root⟩ _ dvd ↦ ⟨b, dvd.natCast.trans root⟩) fun n ↦ ?_
  -- One root `b` serves for all those up to `n`.
  let F : Finset ℕ := {m ∈ Ioc 0 n | ∃ b : ℕ, ↑m ∣ b ^ 2 - Δ}
  obtain ⟨b, dvd⟩ : ∃ b : ℕ, ∀ m ∈ F, ↑m ∣ b ^ 2 - Δ := by
    choose root dvd using fun m : F ↦ (mem_filter.1 m.2).2
    obtain ⟨b, common⟩ := (directed_dvd_sq_sub hΔ).finite_le root
    exact ⟨b, fun m hm ↦ (dvd ⟨m, hm⟩).trans (common _)⟩
  exact sq_le b n F (filter_subset ..) dvd

/-- **Landau's bound.** If `Δ` is not a square, then `x ^ 2 - Δ y ^ 2` takes `O(N / √(log N))`
values of absolute value at most `N` at the integer points. -/
theorem hasLandauBound_normForm :
    (Set.range fun z : ℤ × ℤ ↦ (z.1 ^ 2 - Δ * z.2 ^ 2 : ℚ)).HasLandauBound := by
  -- A value is a square times the value at a primitive point. As norms multiply, the latter
  -- divides some `b ^ 2 - Δ`.
  refine (hasLandauBound_dvd_sq_sub hΔ).mul_sq.preimage_abs.mono ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  obtain ⟨d, x, y, rfl, rfl, u, v, bezout⟩ :
      ∃ d x' y' : ℤ, x = d * x' ∧ y = d * y' ∧ IsCoprime x' y' :=
    ⟨_, by simpa only [gcd_isUnit_iff] using extract_gcd x y⟩
  have dvd : x ^ 2 - Δ * y ^ 2 ∣ (v * x + Δ * u * y) ^ 2 - Δ :=
    ⟨v ^ 2 - Δ * u ^ 2, by linear_combination Δ * (u * x + v * y + 1) * bezout⟩
  have scaled : ((d * x) ^ 2 - Δ * (d * y) ^ 2 : ℚ) = (x ^ 2 - Δ * y ^ 2) * d ^ 2 := by
    ring
  exact ⟨(x ^ 2 - Δ * y ^ 2).natAbs, ⟨(v * x + Δ * u * y).natAbs, by simpa using dvd⟩, d.natAbs,
    by simp [scaled]⟩

end NormFormValues

namespace BinaryValues

open MvPolynomial

/-- If `a f = p² - Δ q² + r` with `a ≠ 0` and `Δ` not a rational square, then `f` takes
`O(N / √(log N))` values of absolute value at most `N` on `ℤ²`. -/
theorem hasLandauBound_of_smul_eq_norm {a r Δ : ℚ} {f p q : Poly} (ha : a ≠ 0) (hΔ : ¬ IsSquare Δ)
    (eq : a • f = p ^ 2 - Δ • q ^ 2 + C r) : (Set.range (value f)).HasLandauBound := by
  -- Let `Δ = s² d` with an integer `d`, and let `D p` and `D s q` take integer values. Then
  -- `D² (a f - r)` takes values `X² - d Y²` with integers `X` and `Y`, which are few.
  obtain ⟨s, d, rfl, -⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ Δ
  have not_square : ¬ IsSquare d := fun square ↦ hΔ ((IsSquare.sq s).mul (square.map _))
  obtain ⟨D, D_pos, F, hF⟩ := exists_mul_value_eq_intCast ![p, s • q]
  let c : ℚ := D ^ 2
  refine ((NormFormValues.hasLandauBound_normForm not_square).preimage_affine
    (c := c * a) (by positivity) (-c * r)).mono ?_
  rintro _ ⟨z, rfl⟩
  have value_eq : a * value f z = value p z ^ 2 - d * value (s • q) z ^ 2 + r := by
    simpa [value, mul_pow, mul_left_comm, mul_assoc] using congr(value $eq z)
  refine ⟨(value (F 0) z, value (F 1) z), ?_⟩
  simp only [← hF, Matrix.cons_val]
  linear_combination -c * value_eq

end BinaryValues
