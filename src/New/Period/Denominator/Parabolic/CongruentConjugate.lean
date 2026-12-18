import Lib.Padic.Place.Liouville
import New.Period.SplitPrimes.QuadraticField

/-!
# A number on the unit circle that is congruent to its conjugate

This file is the number theory in the last step of the period bound (`ModulusBound`), which bounds a
number `W` modulo which a parabolic subalgebra holds a Galois orbit (`IsModulus`). It finds a
number `u` with about the absolute value of `W` at one place over each prime of `W`, and a modulus
`B` with `ς u / u ≡ 1`, for a
conjugate `ς u`. Liouville's inequality bounds `W` in terms of `B`, and `ModulusBound` bounds `B`.
The model is a prime `W = π π̄` with `π = x + i y`, and `u = π / π̄`: then
`ς u / u - 1 = -4 i x y / π²` and `B = 4 |x y|`.

`L ⊆ ℂ` is a CM field, `v l` an `l`-adic place of `ℂ` for each prime `l`, and `p` a prime. *Small*
means at most a term of the scale `τ`; for a field this bounds degree and discriminant. At a place,
`x` *divides* `y` if `|y| ≤ |x|`. `X.IsUnitaryOfSize v m u` gives that all conjugates of `u ∈ K`
lie on the unit circle, `m W u` is integral, `|m W| ≤ |u| ≤ |W / m|` at the `v l`, and `u` divides
`m` at the other places of `K`. Main result (`exists_congruentConjugate`): let `L`, `log W` and
the number of divisors of `W` be small. Then a small quadratic extension of `L`, with the
conjugation `ς` over `L`, contains such a `u`, for the fixed places `v = chosen`, with `ς u / u ≡ 1`
modulo `B` at one place over each prime of `B`. Here `B` is prime to `p`, and `W` is at most a small
number times a power of `B`.
-/

open NumberField IntermediateField

/-- Let `c² = -a` with `a > 0`, let finitely many absolute values `w i` satisfy `|n| ≥ 1 / n` for
all `n > 0`, and let `T` be at least `a` plus their number. For some `j ≤ T` the number
`x ((j - c) / (j + c))²` has distance at least `1 / R` from `1` for all of them, if `R ≥ 8 T⁹`. -/
theorem exists_rotation_far_from_one {F ι : Type*} [Field F] [CharZero F] [Fintype ι]
    (w : ι → AbsoluteValue F ℝ) (large : ∀ i, ∀ n : ℕ, 0 < n → 1 ≤ n * w i n) {a T R : ℕ}
    (pos : 0 < a) (le : Fintype.card ι + a ≤ T) (le_R : 8 * T ^ 9 ≤ R) {c : F} (sq_eq : c ^ 2 = -a)
    (x : F) : ∃ j ≤ T, ∀ i, 1 ≤ R * w i (x * ((j - c) / (j + c)) ^ 2 - 1) := by
  -- Otherwise each of the `card ι + 1` values `j ≤ card ι` fails at some `f j`, so two values
  -- `j < k` fail at one absolute value `v`: both `|δ j|` and `|δ k|` are below `1 / R`.
  by_contra! bad
  choose f near using fun j : Fin (Fintype.card ι + 1) ↦ bad j (by omega)
  suffices f.Injective by simpa using Fintype.card_le_of_injective f this
  refine .of_lt_imp_ne fun j k (lt : j.1 < k) eq ↦ ?_
  let v := w (f k)
  let δ (j : ℕ) := x * ((j - c) / (j + c)) ^ 2 - 1
  let ε := v (δ j) + v (δ k)
  have close : R * ε < 2 := by linarith [near k, eq ▸ near j]
  -- Eliminate `x` from `δ j` and `δ k`; what remains is an integer `0 < N ≤ 4 T⁴`.
  let N := 4 * a * (k - j) * (j * k + a)
  have N_pos : 0 < N := by positivity [Nat.sub_pos_of_lt lt]
  have N_le : N ≤ 4 * T * T * T ^ 2 := by
    unfold N
    gcongr <;> first | omega | nlinarith [j.2, k.2]
  -- Here `i + c ≠ 0`, as `(i + c) (i - c) = i² + a > 0`.
  have ne_zero (i : ℕ) : i + c ≠ 0 := fun zero ↦
    (by positivity : (i ^ 2 + a : ℕ) ≠ 0) (Nat.cast_injective (R := F) (by grind))
  have identity : N = c * (δ j * ((j + c) * (k - c)) ^ 2 - δ k * ((k + c) * (j - c)) ^ 2) := by
    push_cast [δ, N, lt.le]
    field_simp [ne_zero]
    linear_combination 4 * (k - j) * (j * k + a - c ^ 2) * sq_eq
  -- The coefficients are small: `|c| ≤ a`, so `|i ± c| ≤ card ι + a ≤ T`.
  have c_le : v c ≤ a := by
    refine le_of_sq_le_sq ?_ a.cast_nonneg
    grw [← map_pow, sq_eq, v.map_neg, v.apply_nat_le_self]
    exact_mod_cast Nat.le_self_pow two_ne_zero a
  have sum_le (i : Fin (Fintype.card ι + 1)) : v i.1 + v c ≤ T := by
    grw [v.apply_nat_le_self, c_le, i.is_le, ← Nat.cast_add, le]
  have size (i i' : Fin (Fintype.card ι + 1)) : v ((i.1 + c) * (i'.1 - c)) ≤ T * T := by
    grw [map_mul, v.add_le, v.sub_le_add, sum_le, sum_le]
  have upper : v N ≤ T ^ 5 * ε := by
    grw [identity, map_mul, v.sub_le_add, map_mul, map_mul, map_pow, map_pow, size, size, c_le,
      show a ≤ T by omega]
    exact le_of_eq (by ring)
  -- But `|N| ≥ 1 / N`, so `ε` is not that small.
  refine close.not_ge ?_
  calc 2 ≤ 2 * (N * v N) := by linarith [large (f k) N N_pos]
    _ ≤ 2 * ((4 * T * T * T ^ 2 : ℕ) * (T ^ 5 * ε)) := by grw [upper, N_le]
    _ = (8 * T ^ 9 : ℕ) * ε := by
      push_cast
      ring
    _ ≤ R * ε := by grw [le_R]

namespace PadicPlace

variable {K L : IntermediateField ℚ ℂ} {τ : GrowthScale} {s l m n B R W p : ℕ} [Fact l.Prime]
  {z : ℂ} {u : ℂˣ} {v : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l}

/-- **The numerator.** Let `z ≠ 0` lie in a number field with the discriminant `±D`. For some
`B > 0` the number `B D / z` is an algebraic integer, and over each prime of `B` lies a place with
`|z| ≤ |B|`. -/
theorem exists_numerator [NumberField K] (mem : z ∈ K) (ne : z ≠ 0) :
    ∃ B > 0, IsIntegral ℤ ((B * (discr K).natAbs : ℕ) / z) ∧
      ∀ (l : ℕ) [Fact l.Prime], l ∣ B → ∃ w : PadicPlace l, w.abs z ≤ w.abs B := by
  -- Let `B` be the least denominator of `y = D / z`.
  set D := (discr K).natAbs
  let y : K := D / ⟨z, mem⟩
  obtain ⟨B, pos, integral, least⟩ := exists_least_denominator y
  refine ⟨B, pos, by simpa [y, mul_div_assoc] using integral.map K.val.toIntAlgHom,
    fun l _ dvd ↦ ?_⟩
  -- Over each prime `l` of `B` lies a place with `|l| < |B y|`, so `|D| ≤ |B y|` and `|z| ≤ |B|`.
  obtain ⟨w, lt : w.abs l < w.abs (B * y)⟩ := least l dvd
  have D_le : w.abs D ≤ w.abs (B * y) := by
    -- An element of `K` that is smaller than `D` is a multiple of `l`.
    by_contra! small
    exact lt.not_ge (w.abs_le_of_lt_abs_discr K (fun _ _ fixes ↦ fixes _ (B * y).2) small)
  have D_pos : 0 < w.abs D := by simp [D, discr_ne_zero]
  refine ⟨w, le_of_mul_le_mul_left ?_ D_pos⟩
  calc w.abs D * w.abs z ≤ w.abs (B * y) * w.abs z := by grw [D_le]
    _ = w.abs D * w.abs B := by simp [y, ← mul_div_assoc, ne, mul_comm]

/-- **The part prime to `p`.** Over each prime of `n > 0` let there be a place with `|z| ≤ |n|`, and
let `|z| ≥ 1 / R` at the places over `p`. Then `n ≤ R B` for a divisor `B` of `n` prime to `p`. -/
theorem exists_not_dvd_le_mul [Fact p.Prime] (pos : 0 < n) (R_pos : 0 < R)
    (divides : p ∣ n → ∃ w : PadicPlace p, w.abs z ≤ w.abs n)
    (far : ∀ w : PadicPlace p, 1 ≤ R * w.abs z) : ∃ B, B ∣ n ∧ ¬ p ∣ B ∧ n ≤ R * B := by
  -- Write `n = p ^ e B`. If `e > 0`, then `1 / R ≤ |z| ≤ |p ^ e| = 1 / p ^ e` at some place.
  obtain ⟨e, B, not_dvd, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p (Fact.out : p.Prime).ne_one
  refine ⟨B, dvd_mul_left .., not_dvd, mul_le_mul_left ?_ B⟩
  obtain rfl | e_pos := e.eq_zero_or_pos
  · exact R_pos
  obtain ⟨w, close⟩ := divides ((dvd_pow_self p e_pos.ne').mul_right B)
  have le : 1 ≤ R * w.abs (p ^ e : ℕ) := by
    grw [far w, close, IsNonarchimedean.abs_natCast_le_of_dvd Fact.out (dvd_mul_right ..)]
  have power : (p : ℝ) ^ e ≤ R := by
    simpa [w.isPadic_abs.apply_prime, le_mul_inv_iff₀, NeZero.pos p] using le
  exact_mod_cast power

/-- **Liouville's inequality: a numerator bounds a denominator.** Let `z` lie in a number field of
degree `d`, with complex conjugates of absolute value at least `1 / R`. If `n > 0` and `n / z` is an
algebraic integer, then so is `N z` for some `0 < N ≤ (n R) ^ d`. -/
theorem exists_denominator_le [NumberField K] (mem : z ∈ K) (pos : 0 < n)
    (integral : IsIntegral ℤ (n / z)) (far : ∀ φ : ℂ ≃+* ℂ, 1 ≤ R * ‖φ z‖) :
    ∃ N ∈ Set.Ioc 0 ((n * R) ^ Module.finrank ℚ K), IsIntegral ℤ (N * z) := by
  -- The integer `n / z` has conjugates at most `n R`, so it divides a small `N > 0`.
  have ne : z ≠ 0 := fun zero ↦ by simpa [zero, zero_lt_one.not_ge] using far 1
  have house_le (φ : ℂ ≃+* ℂ) : ‖φ (n / z)‖ ≤ (n * R : ℕ) :=
    calc _ ≤ ‖φ (n / z)‖ * (R * ‖φ z‖) := le_mul_of_one_le_right (norm_nonneg _) (far φ)
      _ = (n * R : ℕ) := by simp [div_mul_eq_mul_div, ← mul_assoc, ne]
  obtain ⟨N, N_pos, N_le, multiple : IsIntegral ℤ (N / (n / z))⟩ :=
    integral.exists_isIntegral_natCast_div (div_mem (K.natCast_mem n) mem)
      (by simp [ne, pos.ne']) house_le
  -- Multiply `N / (n / z)` by `n`.
  exact ⟨N, ⟨N_pos, mod_cast N_le⟩,
    by simpa [div_div_eq_mul_div, pos.ne'] using multiple.mul (isIntegral_natCast n)⟩

/-- **A number `u` on the unit circle that is far from its conjugate `ς u`.** Let `K = L(√-a)` be a
CM field, with the conjugation `ς` over `L`, and let the primes of `W > 0` split in `ℚ(√-a)`. Fix a
prime `p` and a place `v l` over each prime `l`. Let `[K : ℚ] ≤ τ.dim s`, let the term `τ s` of the
growth scale `τ` (`GrowthScale`) bound `a` and `|disc K|`, and let `R = τ (s + 20)`. Then some
`u ∈ K` on the unit circle satisfies `|m W| ≤ |u| ≤ |W / m|` at the `v l` for an integer `m ≤ R`
(`IsUnitaryOfSize`), and `|ς u / u - 1| ≥ 1 / R` at all places over infinity and `p`. -/
theorem SplitQuadratic.exists_isUnitaryOfSize_far_from_conj [Fact p.Prime] (X : SplitQuadratic L W)
    (small : X.K.IsSmallNumberField τ s) (a_le : X.a ≤ τ s) :
    ∃ m ≤ τ (s + 20), ∃ u, X.IsUnitaryOfSize v m u ∧
      (∀ φ : ℂ ≃+* ℂ, 1 ≤ τ (s + 20) * ‖φ (X.ς u / u - 1)‖) ∧
        ∀ w : PadicPlace p, 1 ≤ τ (s + 20) * w.abs (X.ς u / u - 1) := by
  -- Take any `u` of the size of `W`, and rotate it by some `(j + c) / (j - c)`.
  have := small.numberField
  obtain ⟨m, m_le, u, h : X.IsUnitaryOfSize v m u⟩ := X.exists_isUnitaryOfSize (v := v)
  -- The places over infinity and `p` come from the `[K : ℚ]` embeddings of `K` in `ℂ` and as
  -- many in `ℂ_p`. At all of them `|n| ≥ 1 / n`, so some `j` suits them all.
  let abs : (X.K →+* ℂ) ⊕ (X.K →+* ℂ_[p]) → AbsoluteValue X.K ℝ := Sum.elim place place
  have large (i) (n : ℕ) (pos : 0 < n) : 1 ≤ n * abs i n := by
    obtain φ | φ := i
    · simpa [abs, place_apply] using mod_cast Nat.mul_pos pos pos
    · simpa [abs, place_apply, abs_apply, inv_le_iff_one_le_mul₀, pos.ne'] using
        (Classical.ofNonempty : PadicPlace p).isPadic_abs.inv_apply_natCast_le n
  have card : Fintype.card ((X.K →+* ℂ) ⊕ (X.K →+* ℂ_[p])) + X.a ≤ τ (s + 5) :=
    calc _ = Module.finrank ℚ X.K + Module.finrank ℚ X.K + X.a := by simp [Embeddings.card]
      _ ≤ _ := by small [small.finrank_le]
  obtain ⟨c, c_eq⟩ : ∃ c : X.K, c = X.c := ⟨⟨X.c, X.mem⟩, rfl⟩
  obtain ⟨x, x_eq⟩ : ∃ x : X.K, x = X.ς u / u := ⟨⟨_, div_mem (X.conj_mem h.mem) h.mem⟩, rfl⟩
  have sq_eq : c ^ 2 = -X.a := Subtype.ext (by simpa [c_eq] using X.sq_eq)
  obtain ⟨j, j_le, far⟩ :
      ∃ j ≤ τ (s + 5), ∀ i, 1 ≤ τ (s + 20) * abs i (x * ((j - c) / (j + c)) ^ 2 - 1) :=
    exists_rotation_far_from_one abs large X.a_pos card (by small) sq_eq x
  -- The rotation multiplies `ς u / u` by `((j - c) / (j + c))²`.
  obtain ⟨u', rotated, quotient⟩ := h.exists_rotation j
  refine ⟨m * (j ^ 2 + X.a), by small [small.natAbs_discr_le], u', rotated, ?_⟩
  -- So the estimate `far` is the claim, at the embeddings of `K` that `φ` and `w` induce.
  rw [quotient]
  refine ⟨fun φ ↦ ?_, fun w ↦ ?_⟩
  · simpa [abs, x_eq, c_eq] using! far (.inl (φ.toRingHom.comp (algebraMap X.K ℂ)))
  · simpa [abs, abs_apply, x_eq, c_eq] using
      far (.inr (w.toRingHom.comp (algebraMap X.K ℂ)))

/-! ### Conjugates

Let `K = L(c)` be a quadratic extension in which the primes of `W` split, and let `u ∈ K` have the
absolute value of `W` at the `v l`, up to `m`. -/

namespace SplitQuadratic.IsUnitaryOfSize

variable {X : SplitQuadratic L W} (h : X.IsUnitaryOfSize v m u)
include h

/-- **The height of `ς u / u`.** Let `u ∈ K` satisfy `IsUnitaryOfSize`, so that its conjugates lie
on the unit circle and `m W u` is integral. Let `[K : ℚ] ≤ τ.dim s`, `|disc K| ≤ τ s` and
`m W ≤ 2 ^ τ s`. Then the quotient `ς u / u` is a root of a nonzero integer polynomial of degree
and logarithmic height at most `τ (s + 12)` (`Size.smallPolyRoots`). The offset `12` is not
sharp. -/
theorem div_mem_smallPolyRoots (small : X.K.IsSmallNumberField τ s) (crude : m * W ≤ 2 ^ τ s) :
    X.ς u / u ∈ Size.smallPolyRoots (τ (s + 12)) ∅ := by
  -- The number `z = m W u` is an algebraic integer whose conjugates have the absolute value `m W`.
  have := small.numberField
  let z : X.K := ⟨(m * W : ℕ) * u, mul_mem (X.K.natCast_mem _) h.mem⟩
  have integral : IsIntegral ℤ z := isIntegral_of_forall_abs_le_one fun l _ w ↦ by
    grw [map_mul, h.isUnitUpTo.2, mul_inv_le_one]
  have house_le : house z ≤ (m * W : ℕ) := house_le_iff_forall_embedding.2 <|
    (Complex.surjective_comp (algebraMap X.K ℂ)).forall.2 fun φ ↦ by simp [z, h.norm_map]
  have mem := map_mem_smallPolyRoots_of_house_le small.finrank_le integral
    (house_le.trans (mod_cast crude))
  rw [show X.ς u / u = X.ς z / z by
    simp [z, -Nat.cast_mul, mul_div_mul_left, h.pos.ne', X.size_pos.ne']]
  exact Size.div_mem_smallPolyRoots (mem (X.ς.toRingHom.comp (algebraMap ..))) (mem (algebraMap ..))

/-- The conjugate `ς u` divides `m` at the places that agree with `v l` on `K`, as `ς` moves
them if `l ∣ W`. -/
theorem le_abs_conj {w : PadicPlace l} (below : Set.EqOn w.abs (v l).abs X.K) :
    w.abs m ≤ w.abs (X.ς u) := by
  simpa using h.le_abs (w := w.twist X.ς) fun dvd conj_below ↦
    X.not_eqOn X.neg dvd (conj_below.trans below.symm)

/-- Let `K = L(c)` be the quadratic extension given by `X`, with the conjugation `ς` over `L`. Let
`u ∈ K` lie on the unit circle with `|m W| ≤ |u| ≤ |W / m|` at the places `v l`
(`IsUnitaryOfSize`). At each place `w`, over any prime, where `|ς u| = |u|`, the number `u` is a
unit up to the integer `m`, that is, `|m| ≤ |u| ≤ 1 / |m|` (`IsUnitUpTo`). -/
theorem isUnitUpTo_of_abs_eq {w : PadicPlace l} (same : w.abs (X.ς u) = w.abs u) :
    w.IsUnitUpTo m u := by
  -- One of `ς u` and `u` divides `m`, as a place and its conjugate do not both lie below `v l`.
  have lower {w : PadicPlace l} (same : w.abs (X.ς u) = w.abs u) : w.abs m ≤ w.abs u := by
    by_cases below : Set.EqOn w.abs (v l).abs X.K
    · exact same ▸ h.le_abs_conj below
    · exact h.le_abs fun _ ↦ below
  -- The complex conjugate place inverts both absolute values, so they agree there too.
  have same_conj : (w.twist starRingAut).abs (X.ς u) = (w.twist starRingAut).abs u := by
    simp [← Complex.inv_eq_conj h.norm_eq, ← Complex.inv_eq_conj (h.norm_map X.ς), same]
  -- At the conjugate place the lower bound reads `|m| ≤ 1 / |u|`.
  have upper : w.abs m ≤ (w.abs u)⁻¹ := by
    simpa [← Complex.inv_eq_conj h.norm_eq] using lower same_conj
  exact ⟨lower same, le_inv_of_le_inv₀ (w.abs.pos (mod_cast h.pos.ne')) upper⟩

/-- **`W` nearly divides every denominator of `ς u / u`.** Let `u ∈ K = L(c)` lie on the unit circle
with `|m W| ≤ |u| ≤ |W / m|` at the places `v l` (`IsUnitaryOfSize`), and let `ς` be the conjugation
over `L`. If `N ς u / u` is an algebraic integer, then `W ∣ m² N`. -/
theorem dvd_sq_mul_of_isIntegral_mul_div {N : ℕ} (integral : IsIntegral ℤ (N * (X.ς u / u))) :
    W ∣ m * m * N := by
  -- At `v l` the number `ς u` divides `m`, as `ς` moves the place, and `W` divides `m u`.
  suffices (W : ℤ) ∣ (m * m * N : ℕ) from mod_cast this
  refine natCast_dvd_of_forall_abs_le fun l _ _ ↦ ⟨v l, ?_⟩
  calc _ = (v l).abs m * (v l).abs m * (v l).abs N := by simp
    _ ≤ (v l).abs m * (v l).abs (X.ς u) * (v l).abs N := by
      grw [← h.le_abs_conj (Set.eqOn_refl _ _)]
    _ = (v l).abs m * (v l).abs u * (v l).abs (N * (X.ς u / u)) := by simp [field]
    _ ≤ (v l).abs W := by grw [h.abs_le, (v l).abs_le_one_of_isIntegral integral, mul_one]

end SplitQuadratic.IsUnitaryOfSize

variable (L m W p) in
/-- A number `u` on the unit circle in a quadratic extension `K` of `L`, with the absolute value of
`W` up to `m` at the places `chosen l` (`PadicPlace.chosen`), that is congruent to its conjugate
`ς u` over `L` modulo an integer `B` prime to `p`, at one place `w l` over each prime of `B`. The
model is `L = ℚ`, `K = ℚ(i)`, `u = π / π̄` for a prime `W = π π̄` with `π = x + i y`: then
`ς u / u - 1 = -4 i x y / π²` and `B = 4 |x y|`, if `p` does not divide this number. -/
structure CongruentConjugate extends SplitQuadratic L W where
  /-- The modulus of the congruence. -/
  B : ℕ
  /-- The number on the unit circle. -/
  u : ℂˣ
  /-- Its conjugates lie on the unit circle, and up to `m` it has the size of `W` at `chosen l`. -/
  isUnitaryOfSize : toSplitQuadratic.IsUnitaryOfSize chosen m u
  not_dvd : ¬ p ∣ B
  div_ne_one : ς u / u ≠ 1
  /-- The places, over the primes of `B`, at which the congruence holds. They are unrelated to the
  places `chosen l` over the primes of `W`. -/
  w : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l
  /-- At `w l`, for `l ∣ B`, the quotient is `1` modulo `B`. -/
  congruent : ∀ (l : ℕ) [Fact l.Prime], l ∣ B → (w l).abs (ς u / u - 1) ≤ (w l).abs B

/-- The modulus `B` is positive, as it is prime to `p`. -/
theorem CongruentConjugate.pos (G : CongruentConjugate L m W p) : 0 < G.B :=
  Nat.pos_of_ne_zero fun zero ↦ G.not_dvd (zero ▸ dvd_zero p)

/-- **The congruence depends only on the place of the real subfield.** Let `u ∈ L(c)` satisfy
`ς u / u ≡ 1` modulo `B` at the place `w l`, for `l ∣ B` (`CongruentConjugate`). Let `v` agree with
`w l` on the real subfield of `L`. Then `|m| ≤ |u| ≤ 1 / |m|` and `ς u / u ≡ 1` modulo `B` at
`v`. -/
theorem CongruentConjugate.isUnitUpTo_and_congruent (G : CongruentConjugate L m W p)
    (dvd : l ∣ G.B) {v : PadicPlace l}
    (agree : Set.EqOn (G.w l).abs v.abs ↑(L ⊓ Complex.totallyReal)) :
    v.IsUnitUpTo m G.u ∧ v.abs (G.ς G.u / G.u - 1) ≤ v.abs G.B := by
  -- Both `ς` and complex conjugation invert `a = ς u / u`. So `(a - 1) (a⁻¹ - 1)` lies in the real
  -- subfield of `L`.
  set a := G.ς G.u / G.u
  have h := G.isUnitaryOfSize
  have twice : G.ς (G.ς G.u) = G.u := G.apply_eq (φ := G.ς.trans G.ς) (ψ := 1)
    (by simp +contextual [G.fixes]) (by simp [G.neg]) h.mem
  have conj : G.ς a = a⁻¹ := by simp [a, twice]
  have mem : (a - 1) * (a⁻¹ - 1) ∈ L := L.mem_of_forall_ringEquiv_eq fun φ fixes ↦ by
    obtain eq | eq := G.eq_or_eq_conj fixes <;>
      simp [eq a (div_mem (G.conj_mem h.mem) h.mem), conj, mul_comm]
  have real : (a - 1) * (a⁻¹ - 1) ∈ Complex.totallyReal := fun φ ↦ by
    have unitary : ‖φ a‖ = 1 := by simpa [a, h.norm_map] using h.norm_map (G.ς.trans φ)
    simp [← Complex.inv_eq_conj unitary, mul_comm]
  -- A number that is `1` modulo `B` is a unit, and its inverse is `1` modulo `B` too.
  have inverse {v : PadicPlace l} {x : ℂ} (near : v.abs (x - 1) ≤ v.abs G.B) :
      v.abs (x⁻¹ - 1) ≤ v.abs G.B := by
    have unit : v.abs x = 1 := abs_eq_one_of_abs_sub_one_le dvd near
    have ne : x ≠ 0 := v.abs.ne_zero_iff.1 (unit.trans_ne one_ne_zero)
    rwa [inv_eq_one_div, div_sub_one ne, map_div₀, unit, div_one, v.abs.map_sub]
  -- So `B²` divides the product at `w l`, hence at `v`, where `B` divides one factor, so both.
  have product : v.abs (a - 1) * v.abs (a⁻¹ - 1) ≤ v.abs G.B * v.abs G.B := by
    grw [← map_mul, ← agree ⟨mem, real⟩, ← agree (_root_.natCast_mem _ G.B), map_mul,
      inverse (G.congruent l dvd), G.congruent l dvd]
  have near : v.abs (a - 1) ≤ v.abs G.B := by
    obtain le | le : v.abs (a - 1) ≤ v.abs G.B ∨ v.abs (a⁻¹ - 1) ≤ v.abs G.B := by
      by_contra! ⟨far, far'⟩
      exact product.not_gt (by gcongr)
    · exact le
    · simpa using inverse le
  have same : v.abs (G.ς G.u) = v.abs G.u := by
    simpa [a, div_eq_one_iff_eq] using abs_eq_one_of_abs_sub_one_le dvd near
  exact ⟨h.isUnitUpTo_of_abs_eq same, near⟩

/-- **A number that is congruent to its conjugate modulo a large integer.** Let the CM field `L`
have degree at most `τ.dim s` and discriminant at most `τ s`, let `0 < W ≤ 2 ^ τ s` have at most
`τ s` divisors. Then a quadratic extension of `L`, with the automorphism `ς`, contains a `u` on the
unit circle with about the absolute value of `W` at the places `chosen l`, and `ς u / u ≡ 1` modulo
an integer `B` prime to `p`, at one place over each prime of `B`
(`CongruentConjugate`). The extension and the factor `m` up to which absolute values are known are
small of level `s + 200`, and `W ≤ τ (s + 200) * B ^ τ.dim (s + 200)`; the offset is not sharp. In
the proof `B` is the part prime to `p` of the numerator of `ς u / u - 1`. -/
theorem exists_congruentConjugate [Fact p.Prime] (hL : L.IsSmallNumberField τ s)
    (cmL : L ≤ Complex.cmNumbers) (hW : W ∈ Set.Ioc 0 (2 ^ τ s))
    (divisors : W.divisors.card ≤ τ s) :
    ∃ m ≤ τ (s + 200), ∃ G : CongruentConjugate L m W p, G.K.IsSmallNumberField τ (s + 200) ∧
      W ≤ τ (s + 200) * G.B ^ τ.dim (s + 200) := by
  -- Adjoin a root `c` that splits the primes of `W`, and take `u` far from its conjugate.
  obtain ⟨X, a_le, small : X.K.IsSmallNumberField τ (s + 60)⟩ :=
    exists_splitQuadratic hL cmL hW divisors
  have := small.numberField
  let R := τ (s + 80)
  obtain ⟨m, m_le, u, h, far, far_p⟩ : ∃ m ≤ R, ∃ u, X.IsUnitaryOfSize chosen m u ∧
      (∀ φ : ℂ ≃+* ℂ, 1 ≤ R * ‖φ (X.ς u / u - 1)‖) ∧
        ∀ w : PadicPlace p, 1 ≤ R * w.abs (X.ς u / u - 1) :=
    X.exists_isUnitaryOfSize_far_from_conj small (by small)
  have div_ne_one : X.ς u / u ≠ 1 := fun one ↦ by simpa [one, zero_lt_one.not_ge] using far 1
  -- The numerator `n` of `δ = ς u / u - 1` is nearly its part `B` prime to `p`. It bounds a
  -- denominator `N`, which `W` nearly divides.
  let D := (discr X.K).natAbs
  let d := Module.finrank ℚ X.K
  set δ := X.ς u / u - 1
  have mem : δ ∈ X.K := sub_mem (X.K.div_mem (X.conj_mem h.mem) h.mem) (one_mem _)
  obtain ⟨n, n_pos, integral, divides⟩ : ∃ n > 0, IsIntegral ℤ ((n * D : ℕ) / δ) ∧
      ∀ (l : ℕ) [Fact l.Prime], l ∣ n → ∃ w : PadicPlace l, w.abs δ ≤ w.abs n :=
    exists_numerator mem (sub_ne_zero.2 div_ne_one)
  obtain ⟨B, B_dvd : B ∣ n, not_dvd : ¬ p ∣ B, n_le : n ≤ R * B⟩ :=
    exists_not_dvd_le_mul n_pos (τ.one_le _) (divides p) far_p
  have congruent (l) [Fact l.Prime] (dvd : l ∣ B) : ∃ w : PadicPlace l, w.abs δ ≤ w.abs B :=
    (divides l (dvd.trans B_dvd)).imp
      fun w le ↦ le.trans (IsNonarchimedean.abs_natCast_le_of_dvd Fact.out B_dvd)
  obtain ⟨N, ⟨N_pos, N_le : N ≤ (n * D * R) ^ d⟩, clears⟩ :=
    exists_denominator_le mem (by positivity [discr_ne_zero X.K]) integral far
  have dvd : W ∣ m * m * N := h.dvd_sq_mul_of_isIntegral_mul_div
    (by simpa [δ, mul_sub] using clears.add (isIntegral_natCast N))
  -- The other factors in the bound for `W` are small.
  have factor : m * m * (R * D * R) ^ d ≤ τ (s + 200) := by
    small [small.finrank_le, small.natAbs_discr_le]
  have exponent : d ≤ τ.dim (s + 200) := small.finrank_le.trans (τ.dim_mono (by omega))
  have B_pos : 0 < B := Nat.pos_of_dvd_of_pos B_dvd n_pos
  have le_pow : W ≤ τ (s + 200) * B ^ τ.dim (s + 200) :=
    calc W ≤ m * m * N := Nat.le_of_dvd (by positivity [h.pos]) dvd
      _ ≤ m * m * (R * B * D * R) ^ d := by grw [N_le, n_le]
      _ = m * m * (R * D * R) ^ d * B ^ d := by ring
      _ ≤ _ := by gcongr
  exact ⟨m, by small, { X with
    B, u, not_dvd, div_ne_one
    isUnitaryOfSize := h
    w l _ := Classical.epsilon _
    congruent l _ dvd := Classical.epsilon_spec (congruent l dvd) },
    small.mono (by omega), le_pow⟩

end PadicPlace

