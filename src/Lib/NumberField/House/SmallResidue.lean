import Lib.Combinatorics.CardBound
import Lib.NumberField.House.Bounds
import Lib.NumberField.Prime.PadicPoint

/-!
# Small algebraic integers with a given residue

This file lifts residues to algebraic integers of small house (the largest absolute value of a
conjugate). Let `L` be a number field of degree `d`, and let `ω` be a `ℤ`-basis of `𝓞 L`. If `𝓞 L`
maps to a ring with at most `t ^ d` elements, every integer has the same image as one of house at
most `C t`, where `C` depends only on `ω` (`exists_map_eq_house_le`). Indeed, by Thue's lemma
the kernel has a nonzero element of house `O(t)`, and one divides by it with remainder.

For `L` Galois over `ℚ`, this prescribes residues modulo powers of the conjugates of an unramified
prime of degree one, with a bound that depends on the exponents only through their mean
(`exists_toZModPow_smul_eq`). That statement is used in `New.Zeta.HeightLowerBound.RandomVector`.
-/

open Module
open scoped BigOperators

namespace NumberField

variable {L : Type} [Field L] [NumberField L] {κ : Type} [Fintype κ]

/-- A combination of numbers `y k` with rational coefficients at most `q` in absolute value has
house at most `q` times the sum of their houses. -/
theorem house_sum_smul_le {y : κ → L} {c : κ → ℚ} {q : ℝ} (hc : ∀ k, |(c k : ℝ)| ≤ q) :
    house (∑ k, c k • y k) ≤ (∑ k, house (y k)) * q := by
  have term_le (k) : house (c k • y k) ≤ house (y k) * q := by
    grw [house, map_rat_smul, norm_smul_le, show ‖c k‖ ≤ q from hc k, mul_comm, house]
  grw [house_sum_le_sum_house, term_le, ← Finset.sum_mul]

/-- An integer whose coordinates in the basis `ω` are at most `q` in absolute value has house at
most `q` times the sum of the houses of the basis vectors. -/
theorem house_le_of_abs_repr_le {ω : Basis κ ℤ (𝓞 L)} {q : ℝ} {x : 𝓞 L}
    (hx : ∀ k, |(ω.repr x k : ℝ)| ≤ q) :
    house (x : L) ≤ (∑ k, house (ω k : L)) * q := by
  have expand : (x : L) = ∑ k, ω.repr x k • (ω k : L) := mod_cast (ω.sum_repr x).symm
  simpa [expand, Int.cast_smul_eq_zsmul] using
    house_sum_smul_le (y := fun k ↦ (ω k : L)) (c := (ω.repr x ·)) (mod_cast hx)

/-- Every number of `L` differs from an integer by a number whose house is at most the sum of the
houses of an integral basis. -/
theorem exists_house_sub_le (ω : Basis κ ℤ (𝓞 L)) (x : L) :
    ∃ z : 𝓞 L, house (x - z) ≤ ∑ k, house (ω k : L) := by
  -- Round the coordinates `c` of `x` down; the fractional parts remain.
  obtain ⟨c, rfl⟩ := (ω.localizationLocalization ℚ (nonZeroDivisors ℤ) L).equivFun.symm.surjective x
  use ∑ k, ⌊c k⌋ • ω k
  calc _ = house (∑ k, Int.fract (c k) • (ω k : L)) := by
        simp [Int.fract, sub_smul, Int.cast_smul_eq_zsmul, -Int.self_sub_floor]
    _ ≤ _ := (house_sum_smul_le fun k ↦ by simp [Int.abs_fract, (Int.fract_lt_one _).le]).trans_eq
        (mul_one _)

/-- Let `π` map `𝓞 L` to a ring with at most `t ^ d` elements, where `d = [L : ℚ]` and `t ≥ 0`.
Every integer has the same image as an integer of house at most `s ^ 2 t`, where `s` is the sum of
the houses of an integral basis. -/
theorem exists_map_eq_house_le [Nonempty κ] (ω : Basis κ ℤ (𝓞 L)) {R : Type} [CommRing R]
    [Finite R] (π : 𝓞 L →+* R) {t : ℝ} (nonneg : 0 ≤ t)
    (le : Nat.card R ≤ t ^ Fintype.card κ) (x : 𝓞 L) :
    ∃ y, π y = π x ∧ house (y : L) ≤ (∑ k, house (ω k : L)) ^ 2 * t := by
  -- By Thue's lemma the kernel has a member `a ≠ 0` with coordinates at most `t`.
  set s := ∑ k, house (ω k : L)
  obtain ⟨a, ne, zero : π a = 0, coord_le⟩ :=
    ω.exists_map_eq_zero_abs_repr_le π.toAddMonoidHom nonneg le
  have a_le : house (a : L) ≤ s * t := house_le_of_abs_repr_le coord_le
  -- Take the remainder of `x` on division by `a`.
  obtain ⟨z, z_le : house (x / a - z : L) ≤ s⟩ := exists_house_sub_le ω (x / a)
  refine ⟨x - a * z, by simp [zero], ?_⟩
  calc house (↑(x - a * z) : L) = house (a * (x / a - z) : L) := by
        simp [mul_sub, mul_div_cancel₀, ne]
    _ ≤ s * t * s := (house_mul_le ..).trans <|
        mul_le_mul a_le z_le (house_nonneg _) ((house_nonneg _).trans a_le)
    _ = s ^ 2 * t := by ring

/-- Let `ω` be an integral basis indexed by the automorphisms `τ` of `L`, which exists if `L` is
Galois over `ℚ`. Let `v` be a ring map `𝓞 L → ℤ_p`, and let the exponents `e τ` have the mean `N`.
For any residues `z τ` modulo `p ^ e τ` there is an integer `y` with `v (τ y) ≡ z τ` for all `τ` and
of house at most `s ^ 2 p ^ N`, where `s` is the sum of the houses of `ω`. -/
theorem exists_toZModPow_smul_eq (ω : Basis Gal(L/ℚ) ℤ (𝓞 L)) (v : PadicIntPoint L)
    (e : Gal(L/ℚ) → ℕ) (z : ∀ τ, ZMod (v.p ^ e τ)) :
    ∃ y : 𝓞 L, (∀ τ, v.toZModPow (e τ) (τ • y) = z τ) ∧
      house (y : L) ≤ (∑ k, house (ω k : L)) ^ 2 * v.p ^ 𝔼 τ, (e τ : ℝ) := by
  classical
  obtain ⟨x, rfl⟩ := v.surjective_toZModPow_smul e z
  let π := RingHom.pi fun τ => (v.toZModPow (e τ)).comp (MulSemiringAction.toRingHom _ _ τ)
  -- The residues form a ring with `p ^ ∑ e τ = (p ^ N) ^ d` elements, where `d` is the degree.
  have card : (Nat.card (∀ τ, ZMod (v.p ^ e τ)) : ℝ) =
      (v.p ^ 𝔼 τ, (e τ : ℝ)) ^ Fintype.card Gal(L/ℚ) := by
    rw [← Real.rpow_mul_natCast v.p.cast_nonneg, mul_comm, Fintype.card_mul_expect]
    simp [Finset.prod_pow_eq_pow_sum, ← Nat.cast_sum]
  exact (exists_map_eq_house_le ω π (by positivity) card.le x).imp fun _ => .imp_left congrFun

end NumberField
