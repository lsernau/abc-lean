import Lib.NumberField.Ideal.Count
import Lib.NumberField.Place.ValuationRing
import Lib.NumberField.Prime.PrescribedCompletions
import Lib.Padic.Place.Basic

/-!
# Numbers with prescribed absolute values

This file constructs numbers with prescribed absolute values at given places, and collects the facts
on CM fields that put their quotients on the unit circle. A *place* of `ℂ` over a prime `l` is a
field isomorphism from `ℂ` to `ℂ_l`; it gives `ℂ` an `l`-adic absolute value. If two places agree on
a subfield, an automorphism of `ℂ` over it carries one to the other (`exists_carries`). At a place,
`x` *divides* `y` if `|y| ≤ |x|`.

Let `K ⊆ ℂ` be a number field and `B > 0` an integer. Fix a place `v l` over each prime `l`, and let
`𝔟` be the part of `B` below the `v l` (`localPart`). By Minkowski's bound some `z ∈ K` has the
divisor `𝔟` up to an integer `0 < m ≤ |disc K|` (`exists_integer_of_size`). In a CM field the
conjugates of `z / z̄` lie on the unit circle too (`Complex.norm_map_eq_one`). These numbers are
made in `New.Period.SplitPrimes.QuadraticField`, and the facts on places are also used in
`New.Period.Translates`.
-/

open NumberField IntermediateField

namespace Complex

variable {K : IntermediateField ℚ ℂ} {φ : ℂ ≃+* ℂ} {z : ℂ}

/-- A field that holds a CM number `z` holds `z̄`, as the automorphisms over it fix `z̄`. -/
theorem star_mem_of_mem_cmNumbers (cm : z ∈ cmNumbers) (mem : z ∈ K) : star z ∈ K :=
  K.mem_of_forall_ringEquiv_eq fun φ fixes ↦ (cm φ).trans congr(star $(fixes z mem))

/-- If a CM number lies on the unit circle, so do its conjugates. -/
theorem norm_map_eq_one (cm : z ∈ cmNumbers) (one : ‖z‖ = 1) (φ : ℂ ≃+* ℂ) : ‖φ z‖ = 1 := by
  -- The automorphism commutes with conjugation on `z`, so it preserves `z z̄ = 1`.
  have unit : z * star z = 1 := by simp [mul_conj', one]
  have product : φ z * star (φ z) = 1 := by rw [← cm φ, ← map_mul, unit, map_one]
  have square : ‖φ z‖ ^ 2 = 1 := by simpa [sq] using congrArg norm product
  simpa [pow_eq_one_iff_of_nonneg] using square

/-- An automorphism of `ℂ` that fixes the totally real numbers of a field `K` of CM numbers acts on
`K` as the identity or as complex conjugation. -/
theorem eq_or_eq_star (cm : K ≤ cmNumbers) (fixes : ∀ z ∈ K ⊓ totallyReal, φ z = z) :
    (∀ z ∈ K, φ z = z) ∨ ∀ z ∈ K, φ z = star z := by
  -- A real CM number is totally real.
  have real {x} (hx : x ∈ K) (eq : star x = x) : φ x = x :=
    fixes x ⟨hx, fun σ ↦ by rw [← cm hx σ, eq]⟩
  -- So `φ` fixes the coefficients of `X² - (z + z̄) X + z z̄`, and sends `z` to `z` or to `z̄`.
  have either {z} (hz : z ∈ K) : φ z = z ∨ φ z = star z := by
    have mem := star_mem_of_mem_cmNumbers (cm hz) hz
    have trace : φ (z + star z) = z + star z := real (add_mem hz mem) (by simp [add_comm])
    have norm : φ (z * star z) = z * star z := real (mul_mem hz mem) (by simp [mul_comm])
    grind only [map_add, map_mul]
  -- If `a` were not fixed and `b` not conjugated, then `a + b` would be neither.
  by_contra! ⟨⟨a, ha, moves⟩, b, hb, moves'⟩
  grind [either ha, either hb, either (add_mem ha hb)]

end Complex

namespace PadicPlace

variable {l : ℕ} [Fact l.Prime] {K F : IntermediateField ℚ ℂ} {w w' : PadicPlace l} {m n B : ℕ}
  {v : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l} {φ : ℂ ≃+* ℂ} {y z : ℂ}

variable (w φ) in
/-- The place with the absolute value `a ↦ |φ a|`, the conjugate of `w` by an automorphism `φ`. -/
noncomputable def twist : PadicPlace l := φ.trans w

@[simp] theorem abs_twist (a : ℂ) : (w.twist φ).abs a = w.abs (φ a) := rfl

@[simp] theorem apply_ofPadic_twist (a : ℚ_[l]) : φ ((w.twist φ).ofPadic a) = w.ofPadic a :=
  φ.apply_symm_apply _

/-- All places of `ℂ` over `l` are conjugate. -/
theorem twist_surjective : Function.Surjective w.twist :=
  fun w' ↦ ⟨w'.trans w.symm, by ext; simp [twist]⟩

variable (w) in
/-- If `m` divides `n > 0`, then `|m|⁻¹ ≤ |n|⁻¹` at every place. -/
theorem inv_abs_le_of_dvd (dvd : m ∣ n) (pos : 0 < n) : (w.abs m)⁻¹ ≤ (w.abs n)⁻¹ :=
  inv_anti₀ (w.abs.pos (mod_cast pos.ne')) (IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd)

theorem abs_natCast_le_one : w.abs m ≤ 1 := w.abs_le_one_of_isIntegral (isIntegral_natCast m)

/-- A number that is `1` modulo a multiple `B` of `l` is a unit at the places over `l`. -/
theorem abs_eq_one_of_abs_sub_one_le (dvd : l ∣ B) (near : w.abs (z - 1) ≤ w.abs B) :
    w.abs z = 1 := by
  have lt : w.abs (z - 1) < w.abs 1 := by
    grw [near, IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd, map_one,
      w.isPadic_abs.apply_prime_lt_one]
  simpa using IsNonarchimedean.add_eq_right_of_lt w.abs.map_neg lt Fact.out

/-! ### Places of a subfield -/

/-- An element of a number field that is integral at all places is an algebraic integer. -/
theorem isIntegral_of_forall_abs_le_one [NumberField K] {x : K}
    (le : ∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), w.abs x ≤ 1) : IsIntegral ℤ x := by
  refine Place.isIntegral_iff_abs_finite_le_one.2 fun 𝔭 ↦ ?_
  obtain ⟨w, below⟩ := exists_liesOver 𝔭
  simpa [← below.apply] using le _ w

/-- **The least denominator.** An element `y` of a number field has a denominator `B > 0` that is
least in this sense: over each prime `l` of `B` lies a place at which `l` does not divide `B y`. -/
theorem exists_least_denominator [NumberField K] (y : K) : ∃ B > 0, IsIntegral ℤ (B • y) ∧
    ∀ (l : ℕ) [Fact l.Prime], l ∣ B → ∃ w : PadicPlace l, w.abs l < w.abs (B * y) := by
  have integral := Algebra.isIntegral_natDenominator_smul y
  have pos :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ y)).natDenominator_ne_zero.bot_lt
  refine ⟨Algebra.natDenominator y, pos, integral, fun l prime ⟨B, eq⟩ ↦ ?_⟩
  -- Let the least denominator be `l B`. If the claim fails, then `B y` is integral over `l`, and
  -- over the other primes as `l B y` is. But `B < l B`.
  by_contra! le
  have smaller : IsIntegral ℤ (B • y) := isIntegral_of_forall_abs_le_one fun r _ w ↦ by
    obtain rfl | ne := eq_or_ne r l
    · simpa [eq, mul_assoc, NeZero.ne r] using le w
    have unit : w.abs l = 1 := w.isPadic_abs.apply_prime_eq_one_of_ne prime.out ne
    simpa [eq, mul_assoc, unit] using w.abs_le_one_of_isIntegral (integral.map K.val.toIntAlgHom)
  have lt : B < Algebra.natDenominator y := by nlinarith [prime.out.two_le]
  exact Nat.not_dvd_of_pos_of_lt (by grind) lt (Algebra.natDenominator_dvd_iff.2 smaller)

/-- The automorphism `φ` of `ℂ` fixes the field `K` and *carries* the place `w'` to `w`. For
`w' = w` these `φ` form the decomposition group over `K`, whose fixed field is the completion of
`K`. -/
structure Carries (K : IntermediateField ℚ ℂ) (w' w : PadicPlace l) (φ : ℂ ≃+* ℂ) : Prop where
  fixes : ∀ z ∈ K, φ z = z
  abs_eq : ∀ z, w.abs (φ z) = w'.abs z

/-- An automorphism `φ` over `K` carries the conjugate `w ∘ φ` to `w`. -/
theorem carries_twist (fixes : ∀ z ∈ K, φ z = z) : (w.twist φ).Carries K w φ :=
  ⟨fixes, fun _ ↦ rfl⟩

/-- If an automorphism over `K` carries `w'` to `w`, the two places agree on `K`. -/
theorem Carries.eqOn (carries : w'.Carries K w φ) : Set.EqOn w'.abs w.abs K :=
  fun z hz ↦ by rw [← carries.abs_eq, carries.fixes z hz]

/-- **Conjugacy of the extensions of a place.** If `w` and `w'` lie over the same place of `K`, some
automorphism of `ℂ` over `K` carries `w'` to `w`. -/
theorem exists_carries (same : Set.EqOn w'.abs w.abs K) : ∃ φ, w'.Carries K w φ :=
  have ⟨φ, abs_eq, fixes⟩ :=
    w.exists_isometry_comp_eq (algebraMap K ℂ) (algebraMap K ℂ) fun z ↦ (same z.2).symm
  ⟨φ, Subtype.forall.1 fixes, abs_eq⟩

/-! ### Numbers on the unit circle -/

/-- The number `z` is a unit at `w` up to `m`: `|m| ≤ |z| ≤ |m|⁻¹`. For `m, z ≠ 0` this says that
`m z` and `m / z` are integral at `w`; for `m = 1`, that `z` is a unit. -/
abbrev IsUnitUpTo (w : PadicPlace l) (m : ℕ) (z : ℂ) : Prop :=
  w.abs z ∈ Set.Icc (w.abs m) (w.abs m)⁻¹

/-- The number `z` is a unit up to `m` at the conjugate of `w` by `φ` if and only if `φ z` is one at
`w`. -/
theorem isUnitUpTo_twist : (w.twist φ).IsUnitUpTo m z ↔ w.IsUnitUpTo m (φ z) := by simp [IsUnitUpTo]

/-- A unit up to `m` is a unit up to each positive multiple of `m`. -/
theorem IsUnitUpTo.of_dvd {m' : ℕ} (near : w.IsUnitUpTo m z) (dvd : m ∣ m')
    (pos : 0 < m') : w.IsUnitUpTo m' z :=
  ⟨(IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd).trans near.1,
    near.2.trans (w.inv_abs_le_of_dvd dvd pos)⟩

/-- A unit up to `m` times a unit up to `n` is a unit up to `m n`. -/
theorem IsUnitUpTo.mul (hy : w.IsUnitUpTo m y) (hz : w.IsUnitUpTo n z) :
    w.IsUnitUpTo (m * n) (y * z) := by
  rw [IsUnitUpTo, Nat.cast_mul, map_mul, map_mul, mul_inv]
  exact ⟨by grw [hy.1, hz.1], mul_le_mul hy.2 hz.2 (w.abs.nonneg z) (inv_nonneg.2 (w.abs.nonneg _))⟩

/-- The quotient of two integral divisors of `m > 0` is a unit up to `m`. -/
theorem isUnitUpTo_div (pos : 0 < m) (hy : w.abs y ∈ Set.Icc (w.abs m) 1)
    (hz : w.abs z ∈ Set.Icc (w.abs m) 1) : w.IsUnitUpTo m (y / z) := by
  have m_pos : 0 < w.abs m := w.abs.pos (mod_cast pos.ne')
  rw [IsUnitUpTo, map_div₀]
  constructor
  · grw [hy.1, hz.2, div_one]
    exact m_pos.trans_le hz.1
  · grw [hy.2, ← hz.1, one_div]

open Classical in
/-- The part of `B` below the places `v l`, as the place `w` sees it: `B` if `w` agrees with `v l`
on `K`, and `1` otherwise. These numbers describe an ideal `𝔟` of `K` that divides `B`. For a prime
`B = π π̄` that splits in a quadratic field, with `v B` above `π`, it is the ideal `(π)`. -/
noncomputable def localPart (K : IntermediateField ℚ ℂ)
    (v : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l) (B : ℕ) (w : PadicPlace l) : ℕ :=
  if Set.EqOn w.abs (v l).abs K then B else 1

theorem localPart_dvd : localPart K v B w ∣ B := by
  unfold localPart
  split_ifs <;> simp

/-- The part of `B` at `w` is an `l`-adic unit, unless `l ∣ B` and `w` agrees with `v l` on `K`. -/
theorem abs_localPart_eq_one (off : l ∣ B → ¬ Set.EqOn w.abs (v l).abs K) :
    w'.abs (localPart K v B w) = 1 :=
  w'.isPadic_abs.apply_natCast_eq_one_iff.2 <| by
    grind [localPart, (Fact.out : l.Prime).not_dvd_one]

open IsDedekindDomain in
/-- **An integer with prescribed absolute values.** Fix an integer `B > 0` and a place `v l` over
each prime `l`. There are an integer `0 < m ≤ |disc K|` and `z ≠ 0` in `K` with `|m B| ≤ |z| ≤ |B|`
at the places of `K` below the `v l`, and `|m| ≤ |z| ≤ 1` at the other finite places: up to `m`, the
divisor of `z` is the part of `B` below the `v l` (`localPart`). -/
theorem exists_integer_of_size [NumberField K] (pos : 0 < B) :
    ∃ m ∈ Set.Ioc 0 (discr K).natAbs, ∃ z ∈ K, z ≠ 0 ∧ ∀ {l} [Fact l.Prime] (w : PadicPlace l),
      w.abs (z / localPart K v B w) ∈ Set.Icc (w.abs m) 1 := by
  -- Take the part of the divisor of `B` on the set `S` of the primes below the `v l`.
  let S := {𝔭 : HeightOneSpectrum (𝓞 K) | (v 𝔭.p).abs.LiesOver (Place.finite 𝔭).abs}
  obtain ⟨m, hm, z, ne, order⟩ :=
    exists_ord_sub_mem_Icc (n := S.indicator (·.ord (B : K))) (by fun_prop)
  refine ⟨m, hm, z, z.2, by simpa, fun w ↦ ?_⟩
  -- At the prime `𝔭` below `w` this part has the order of `b`.
  obtain ⟨𝔭, rfl, liesOver⟩ := w.isPadic_abs.exists_liesOver K
  have below (x : K) : w.abs x = (Place.finite 𝔭).abs x := liesOver.apply x
  have same : Set.EqOn w.abs (v 𝔭.p).abs K ↔ 𝔭 ∈ S := by
    simp [Set.EqOn, S, AbsoluteValue.liesOver_iff, DFunLike.ext_iff, ← below, eq_comm]
  set b := localPart K v B w
  have m_ne : (m : K) ≠ 0 := mod_cast hm.1.ne'
  have b_ne : (b : K) ≠ 0 := mod_cast ne_zero_of_dvd_ne_zero pos.ne' localPart_dvd
  have ord_b : S.indicator (·.ord (B : K)) 𝔭 = 𝔭.ord (b : K) := by
    by_cases mem : 𝔭 ∈ S <;> simp [b, localPart, same.not.2, same.2, mem]
  -- So the order of `z / b` lies between `0` and that of `m`; a larger order is a smaller size.
  obtain ⟨nonneg, le⟩ : 𝔭.ord (z / b) ∈ Set.Icc 0 (𝔭.ord (m : K)) := by
    simpa [Valuation.ord_div _ ne b_ne, ord_b] using order 𝔭
  have sizes : (Place.finite 𝔭).abs (z / b) ∈ Set.Icc ((Place.finite 𝔭).abs m) 1 := by
    simpa [Place.abs_finite_le_iff, Place.abs_finite_le_one_iff, 𝔭.valuation_eq_exp_neg_ord, m_ne,
      div_ne_zero ne b_ne, -map_div₀] using ⟨le, nonneg⟩
  simpa [← below] using sizes

end PadicPlace

