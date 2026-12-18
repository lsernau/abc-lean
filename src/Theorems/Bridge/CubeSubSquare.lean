import Theorems.Bridge.Radical
import Theorems.Bridge.SmallRadical

/-!
# The difference of a cube and a square

Let `x`, `y` be integers with `x ^ 3 ≠ y ^ 2`, let `g` be the greatest common divisor of `x ^ 3` and
`y ^ 2`, and write `x ^ 3 - y ^ 2 = g k`. By `abc`, the numbers `|x ^ 3|` and `y ^ 2` are at most
about `(g rad k) ^ 6` (`max_cube_sq_rpow_le`). This gives the weak Hall conjecture, and Szpiro's for
semistable curves over `ℚ`. It also shows that, up to the scaling `(u ^ 4 x, u ^ 6 y)`, only
finitely many pairs have all prime factors of `x ^ 3 - y ^ 2` in a given finite set
(`exists_finite_cube_sub_sq_primeFactors_subset`), which gives Shafarevich's theorem for elliptic
curves over `ℚ`.
-/

open UniqueFactorizationMonoid

namespace Theorems.Bridge

/-- The `abc` inequality for two distinct integers `a`, `b`, which may vanish or have a common
factor. Here `k` is `a - b` divided by the greatest common divisor. -/
theorem max_abs_rpow_le_gcd_mul_radical {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b k : ℤ, a ≠ b → a - b = a.gcd b * k →
      ((max |a| |b| : ℤ) : ℝ) ^ (1 - ε) ≤
        K * a.gcd b * (radical a * radical b * radical k : ℤ) := by
  -- The primes of `a b (a - b)` are those of `a b k`. Take the root of order `1 + ε` in `abc`, and
  -- note that `1 - ε ≤ 1 / (1 + ε)`.
  obtain ⟨K, one_le_K, abc⟩ := exists_max_abs_le_gcd_mul_radical_rpow hε
  refine ⟨K, by positivity, fun a b k hab hk ↦ ?_⟩
  set R : ℤ := radical a * radical b * radical k
  have R_pos : 0 < R := by positivity [Int.radical_pos a, Int.radical_pos b, Int.radical_pos k]
  have radical_dvd : radical (a * -b * (a - b)) ∣ R := by
    have gcd_dvd : -(a.gcd b : ℤ) ∣ a * b * k := by simp [dvd_mul_of_dvd_left]
    rw [hk, show a * -b * (a.gcd b * k) = -(a.gcd b : ℤ) * (a * b * k) by ring,
      radical_mul_of_dvd gcd_dvd]
    grw [radical_mul_dvd, radical_mul_dvd]
  have radical_pos := Int.radical_pos (a * -b * (a - b))
  have max_le : ((max |a| |b| : ℤ) : ℝ) ≤ (K * a.gcd b * R) ^ (1 + ε) :=
    calc ((max |a| |b| : ℤ) : ℝ) ≤ (max |a| (max |-b| |a - b|) : ℤ) := mod_cast by grind
      _ ≤ K * (a.gcd b * radical (a * -b * (a - b)) : ℤ) ^ (1 + ε) := by
          simpa only [Int.gcd_neg] using abc a (-b) _ (sub_eq_add_neg a b).symm
      _ ≤ K ^ (1 + ε) * (a.gcd b * R : ℤ) ^ (1 + ε) := by
          grw [Int.le_of_dvd R_pos radical_dvd,
            ← Real.self_le_rpow_of_one_le one_le_K (by linarith)]
      _ = (K * a.gcd b * R) ^ (1 + ε) := by
          rw [← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
          simp
  have one_le_max : (1 : ℝ) ≤ (max |a| |b| : ℤ) := mod_cast by grind
  calc ((max |a| |b| : ℤ) : ℝ) ^ (1 - ε) ≤ ((max |a| |b| : ℤ) : ℝ) ^ (1 + ε)⁻¹ := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_max ?_
        field_simp
        nlinarith
    _ ≤ K * a.gcd b * R := by
        rwa [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)]

/-- If `x ^ 3 - y ^ 2 = g k` is not zero, where `g` is the greatest common divisor of the two terms,
then `max |x ^ 3| |y ^ 2|` to the power `1 / 6 - ε` is at most a constant times `g rad k`. -/
theorem max_cube_sq_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y k : ℤ, x ^ 3 ≠ y ^ 2 → x ^ 3 - y ^ 2 = (x ^ 3).gcd (y ^ 2) * k →
      ((max |x ^ 3| |y ^ 2| : ℤ) : ℝ) ^ (1 / 6 - ε) ≤
        K * ((x ^ 3).gcd (y ^ 2) * radical k : ℤ) := by
  -- If `M` is that maximum, then `x ^ 3` and `y ^ 2` have radicals at most `M ^ (1 / 3)` and
  -- `M ^ (1 / 2)`, and `1 - 1 / 3 - 1 / 2 = 1 / 6`.
  obtain ⟨K, K_pos, abc⟩ := max_abs_rpow_le_gcd_mul_radical hε
  refine ⟨K, K_pos, fun x y k hxy hk ↦ ?_⟩
  set M : ℤ := max |x ^ 3| |y ^ 2|
  set g := (x ^ 3).gcd (y ^ 2)
  have M_pos : 0 < M := by grind
  have radical_x := radical_pow_le_rpow_inv three_ne_zero M_pos (le_max_left _ _)
  have radical_y := radical_pow_le_rpow_inv two_ne_zero M_pos (le_max_right _ _)
  have radical_y_pos := Int.radical_pos (y ^ 2)
  have radical_k_pos := Int.radical_pos k
  refine le_of_mul_le_mul_right (a := (M : ℝ) ^ (3⁻¹ : ℝ) * M ^ (2⁻¹ : ℝ)) ?_ (by positivity)
  calc (M : ℝ) ^ (1 / 6 - ε) * (M ^ (3⁻¹ : ℝ) * M ^ (2⁻¹ : ℝ)) = M ^ (1 - ε) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
        ring_nf
    _ ≤ K * g * (radical (x ^ 3) * radical (y ^ 2) * radical k : ℤ) := abc _ _ k hxy hk
    _ ≤ K * g * (M ^ (3⁻¹ : ℝ) * M ^ (2⁻¹ : ℝ) * (radical k : ℤ)) := by
        push_cast at radical_x radical_y ⊢
        gcongr
    _ = K * (g * radical k : ℤ) * (M ^ (3⁻¹ : ℝ) * M ^ (2⁻¹ : ℝ)) := by
        push_cast
        ring

/-- If `x ^ 3 - y ^ 2 = z` is nonzero and `gcd (x ^ 3) (y ^ 2) ≤ G`, then `|z|` and `|x| ^ 3` are at
most `C * rad z ^ (6 + ε)`, where `C` depends only on `G` and `ε`. -/
theorem cube_le_radical_cube_sub_sq {G : ℕ} (hG : 0 < G) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ x y z : ℤ, z ≠ 0 → x ^ 3 - y ^ 2 = z → (x ^ 3).gcd (y ^ 2) ≤ G →
      (max |z| (|x| ^ 3) : ℤ) ≤ C * (radical z : ℤ) ^ (6 + ε) := by
  have inv_lt : (6 + ε)⁻¹ < 1 / 6 := by
    field_simp
    linarith
  obtain ⟨K, K_pos, bound⟩ := max_cube_sq_rpow_le (sub_pos.2 inv_lt)
  refine ⟨2 * (K * G) ^ (6 + ε), by positivity, fun x y z hz sub_eq gcd_le ↦ ?_⟩
  obtain ⟨k, hk⟩ := (Int.gcd_dvd_left (x ^ 3) (y ^ 2)).sub (Int.gcd_dvd_right ..)
  set M : ℤ := max |x ^ 3| |y ^ 2|
  have radical_k_pos := Int.radical_pos k
  have radical_z_pos := Int.radical_pos z
  have radical_le : radical k ≤ radical z :=
    Int.le_of_dvd radical_z_pos (radical_dvd_radical (by grw [← sub_eq, hk, ← dvd_mul_left]) hz)
  have root_le : (M : ℝ) ^ (6 + ε)⁻¹ ≤ K * G * (radical z : ℤ) := by
    grw [← sub_sub_cancel (1 / 6) (6 + ε)⁻¹, bound x y k (by omega) hk, gcd_le, radical_le]
    simp [mul_assoc]
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)] at root_le
  have max_le : max |z| (|x| ^ 3) ≤ 2 * M := by grind [abs_pow]
  grw [max_le, Int.cast_mul, root_le]
  simp [mul_assoc]

/-- Only finitely many pairs have `x ^ 3 - y ^ 2 = g k ≠ 0` with `g rad k` below a given bound,
where `g` is the greatest common divisor of the two terms. -/
theorem finite_gcd_mul_radical_le (B : ℤ) :
    {(x, y) : ℤ × ℤ | x ^ 3 ≠ y ^ 2 ∧ ∃ k, x ^ 3 - y ^ 2 = (x ^ 3).gcd (y ^ 2) * k ∧
      (x ^ 3).gcd (y ^ 2) * radical k ≤ B}.Finite := by
  obtain ⟨K, K_pos, bound⟩ := max_cube_sq_rpow_le (ε := 1 / 12) (by norm_num)
  obtain ⟨N, hN⟩ := exists_int_ge ((K * B) ^ (12 : ℝ))
  refine (Set.finite_Icc (-N, -N) (N, N)).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, k, hk, le_B⟩
  have root_le : ((max |x ^ 3| |y ^ 2| : ℤ) : ℝ) ^ (12⁻¹ : ℝ) ≤ K * B := by
    grw [← le_B, ← bound x y k hxy hk]
    norm_num
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (le_trans (by positivity) root_le) (by simp)]
    at root_le
  have max_le : max |x ^ 3| |y ^ 2| ≤ N := mod_cast root_le.trans hN
  have x_le : x.natAbs ≤ (x ^ 3).natAbs := by simpa using Nat.le_self_pow three_ne_zero x.natAbs
  have y_le : y.natAbs ≤ (y ^ 2).natAbs := by simpa using Nat.le_self_pow two_ne_zero y.natAbs
  simp only [Set.mem_Icc, Prod.mk_le_mk]
  grind

/-- A pair `(a, b)` of integers with `a ^ 3 ≠ b ^ 2` is `(u ^ 4 x, u ^ 6 y)` for a pair `(x, y)`
such that no twelfth power of a prime divides both `x ^ 3` and `y ^ 2`. -/
theorem exists_eq_pow_mul_forall_not_dvd_gcd {a b : ℤ} (hab : a ^ 3 ≠ b ^ 2) :
    ∃ u x y : ℤ, u ≠ 0 ∧ a = u ^ 4 * x ∧ b = u ^ 6 * y ∧
      ∀ p : ℕ, p.Prime → ¬ p ^ 12 ∣ (x ^ 3).gcd (y ^ 2) := by
  -- Take the largest `u` whose twelfth power divides `a ^ 3` and `b ^ 2`.
  obtain ⟨u, hu, dvd_iff⟩ : ∃ u : ℕ, u ≠ 0 ∧ ∀ v, v ^ 12 ∣ (a ^ 3).gcd (b ^ 2) ↔ v ∣ u :=
    ⟨_, Nat.floorRoot_ne_zero.2 ⟨by simp, (Int.gcd_pos_iff.2 (by omega)).ne'⟩,
      fun _ ↦ Nat.pow_dvd_iff_dvd_floorRoot⟩
  obtain ⟨dvd_a, dvd_b⟩ := Int.dvd_gcd_iff.1 ((dvd_iff u).2 dvd_rfl)
  obtain ⟨x, rfl⟩ : (u : ℤ) ^ 4 ∣ a :=
    (Int.pow_dvd_pow_iff three_ne_zero).1 (by simpa [← pow_mul] using dvd_a)
  obtain ⟨y, rfl⟩ : (u : ℤ) ^ 6 ∣ b :=
    (Int.pow_dvd_pow_iff two_ne_zero).1 (by simpa [← pow_mul] using dvd_b)
  refine ⟨u, x, y, by positivity, rfl, rfl, fun p hp dvd_gcd ↦ hp.not_dvd_one ?_⟩
  have mul_dvd : u * p ∣ u * 1 := by
    rw [mul_one, ← dvd_iff]
    simpa [mul_pow, ← pow_mul, Int.gcd_mul_left] using mul_dvd_mul_left (u ^ 12) dvd_gcd
  exact (mul_dvd_mul_iff_left hu).1 mul_dvd

/-- Up to the scaling `(u ^ 4 x, u ^ 6 y)`, there are finitely many pairs of integers such that
`x ^ 3 - y ^ 2` is not zero and has all its prime factors in a given finite set. -/
theorem exists_finite_cube_sub_sq_primeFactors_subset (S : Finset ℕ) :
    ∃ T : Finset (ℤ × ℤ), ∀ a b : ℤ, a ^ 3 ≠ b ^ 2 → (a ^ 3 - b ^ 2).natAbs.primeFactors ⊆ S →
      ∃ u x y : ℤ, u ≠ 0 ∧ a = u ^ 4 * x ∧ b = u ^ 6 * y ∧ (x, y) ∈ T := by
  -- After scaling, `g = gcd (x ^ 3) (y ^ 2)` has its primes in `S` and is divisible by no `p ^ 12`,
  -- so it is bounded. The radical of `(x ^ 3 - y ^ 2) / g` is bounded too.
  set N := ∏ p ∈ S with p.Prime, p
  have N_pos : 0 < N := Finset.prod_pos fun p hp ↦ (Finset.mem_filter.1 hp).2.pos
  refine ⟨(finite_gcd_mul_radical_le (N ^ 12 * N)).toFinset, fun a b hab subset ↦ ?_⟩
  obtain ⟨u, x, y, hu, ha, hb, not_dvd⟩ := exists_eq_pow_mul_forall_not_dvd_gcd hab
  have sub_eq : a ^ 3 - b ^ 2 = (x ^ 3 - y ^ 2) * u ^ 12 := by grind
  have hxy : x ^ 3 ≠ y ^ 2 := by grind
  have prime_dvd (p : ℕ) (hp : p.Prime) (dvd : (p : ℤ) ∣ x ^ 3 - y ^ 2) : p ∣ N := by
    have dvd_sub : (p : ℤ) ∣ a ^ 3 - b ^ 2 := by grw [sub_eq, ← dvd_mul_right, dvd]
    have mem : p ∈ S := subset (hp.mem_primeFactors (Int.natCast_dvd.1 dvd_sub) (by omega))
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨mem, hp⟩)
  set g := (x ^ 3).gcd (y ^ 2)
  obtain ⟨k, hk⟩ : (g : ℤ) ∣ x ^ 3 - y ^ 2 := (Int.gcd_dvd_left ..).sub (Int.gcd_dvd_right ..)
  have g_dvd : g ∣ N ^ 12 := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p n hp dvd_g ↦ ?_
    obtain rfl | hn := eq_or_ne n 0
    · simp
    have n_le : n ≤ 12 :=
      by_contra fun h ↦ not_dvd p hp (Nat.pow_dvd_of_le_of_pow_dvd (by omega) dvd_g)
    have p_dvd : (p : ℤ) ∣ g := mod_cast (dvd_pow_self p hn).trans dvd_g
    have dvd_sub : (p : ℤ) ∣ x ^ 3 - y ^ 2 := by grw [hk, ← dvd_mul_right, p_dvd]
    exact pow_dvd_pow_of_dvd_of_le (prime_dvd p hp dvd_sub) n_le
  have radical_dvd : radical k.natAbs ∣ N := by
    refine (Nat.radical_dvd_iff N_pos.ne').2 fun p mem ↦ ?_
    obtain ⟨hp, dvd_k, -⟩ := Nat.mem_primeFactors.1 mem
    have dvd_sub : (p : ℤ) ∣ x ^ 3 - y ^ 2 := by grw [hk, ← dvd_mul_left, Int.natCast_dvd.2 dvd_k]
    exact hp.mem_primeFactors (prime_dvd p hp dvd_sub) N_pos.ne'
  refine ⟨u, x, y, hu, ha, hb, (Set.Finite.mem_toFinset _).2 ⟨hxy, k, hk, ?_⟩⟩
  rw [← Int.radical_natAbs_eq_radical]
  exact mod_cast Nat.le_of_dvd (by positivity) (mul_dvd_mul g_dvd radical_dvd)

end Theorems.Bridge
