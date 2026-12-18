import New.Vojta.Abc.SlopeTwo
import New.Corollaries.Serre.Main

/-!
# Serre uniformity with an explicit threshold

Let `W` be an elliptic curve over a number field `F` of degree `d` and discriminant `D`, without
complex multiplication. The image of Galois on the `p`-torsion is *large* (`HasLargeImage`) if it
contains `SL₂(𝔽_p)` and, for `p ∤ D`, is `GL₂(𝔽_p)`. It is large for all primes
`p > 2 ^ 2 ^ 145 * d ^ 4`, whatever `W` is (`hasLargeImage`). The argument is
`hasLargeImage_of_abcBound`; this file supplies the form of `abc` that it needs (`abcBound`), and
writes the conclusion out on the group of `p`-torsion points, for `Theorems.serre_uniformity`.
-/

open NumberField Module Real Matrix
open scoped Classical

namespace Serre

/-- For `a ≥ 109`, every `x ≠ 0, 1` in a number field `F` has height at most
`3 (logRadical x + log (rootDiscr F)) + A * √[F : ℚ]` with `A = 2 ^ 2 ^ a`; this is `AbcBound A`.
Here `logRadical x` sums `log N v / [F : ℚ]` over the primes `v` at which `x` reduces to `0`, `1`
or `∞`. The factor `3` is the slope `2 + 1 / (t + 1)` of `Abc.abc_inequality_slope_two` at
`t = 0`. The exponent `a` is a variable so that `A` is never evaluated. -/
theorem abcBound {a : ℕ} (ha : 109 ≤ a) : AbcBound (2 ^ 2 ^ a) := by
  -- The error at `t = 0` is `2 ^ c (1 + log d) ^ N` with `c = 2 ^ 108` and `N = 2 ^ s = 2 ^ 22`.
  -- It is at most `2 ^ c (2 N) ^ N √d`, and this constant is at most `2 ^ 2 ^ 109`.
  intro F _ _ x hx₀ hx₁
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 22 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (4096 * (0 + 1)) ^ 9 := ⟨_, rfl⟩
  set d := finrank ℚ F
  have abc : absLogHeight₁ x ≤
      3 * (logRadical x + log (rootDiscr F)) + 2 ^ c * (1 + log d) ^ 2 ^ s := by
    rw [hs, hc, show (3 : ℝ) = 2 + 1 / ((0 : ℕ) + 1) by norm_num]
    exact Abc.abc_inequality_slope_two 0 hx₀ hx₁
  have log_le : (1 + log d) ^ 2 ^ s ≤ (2 ^ (s + 1)) ^ 2 ^ s * √d := by
    -- With `y = log d / 2` we have `(1 + y / N) ^ N ≤ exp y` and `1 + 2 y ≤ 2 N (1 + y / N)`.
    have root : (1 + log d / 2 / (2 ^ s : ℕ)) ^ 2 ^ s ≤ √d := by
      grw [one_add_div_pow_le_exp (neg_le_iff_add_nonneg.2 (by positivity)), exp_half,
        exp_log (mod_cast finrank_pos)]
    have base : 1 + log d ≤ 2 ^ (s + 1) * (1 + log d / 2 / (2 ^ s : ℕ)) := by
      norm_num [hs]
      linarith
    grw [base, mul_pow, root]
  have constant_le : (2 ^ c * (2 ^ (s + 1)) ^ 2 ^ s : ℝ) ≤ 2 ^ 2 ^ a := by
    have exponent_le : c + (s + 1) * 2 ^ s ≤ 2 ^ 109 := by norm_num [hc, hs]
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (exponent_le.trans (Nat.pow_le_pow_right two_pos ha))
  grw [abc, log_le, ← mul_assoc, constant_le]

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ}

/-- **Serre uniformity.** Without complex multiplication, the Galois image on the `p`-torsion is
large for every prime `p > 2 ^ 2 ^ b * [F : ℚ] ^ 4`, if `b ≥ 145`. Here `145 = 136 + 9`: the number
`A = 2 ^ 2 ^ 136` has `AbcBound A` (`abcBound`) and exceeds `exp (2 ^ 135)`, and the threshold
`A ^ 448 * [F : ℚ] ^ 4` of `hasLargeImage_of_abcBound` is at most `A ^ 2 ^ 9 * [F : ℚ] ^ 4`. -/
theorem hasLargeImage [W.IsElliptic] (hW : ¬W.HasComplexMultiplication) {b : ℕ} (hb : 145 ≤ b)
    (hp : p.Prime) (hlt : 2 ^ 2 ^ b * finrank ℚ F ^ 4 < p) : HasLargeImage W p := by
  have := Fact.mk hp
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, b = a + 9 := ⟨b - 9, by omega⟩
  have large : exp (2 ^ 135) ≤ 2 ^ 2 ^ a := exp_le_two_pow <| by
    rw [← pow_succ', Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have le_p : ((2 : ℝ) ^ 2 ^ a) ^ 448 * finrank ℚ F ^ 4 ≤ p := by
    grw [pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by norm_num : 448 ≤ 2 ^ 9), ← pow_mul,
      ← pow_add]
    exact_mod_cast hlt.le
  exact hasLargeImage_of_abcBound hW (abcBound (by omega)) large le_p

/-- A large image, written out: in some basis `e` of the `p`-torsion, every matrix of determinant
one is induced by an element of the Galois group, and so is every invertible matrix if `p` does not
divide the discriminant of `F`. -/
theorem HasLargeImage.exists_addEquiv (large : HasLargeImage W p) :
    ∃ e : (Fin 2 → ZMod p) ≃+ AddSubgroup.torsionBy W.GeometricPoint p,
      ∀ g : GL (Fin 2) (ZMod p), g.1.det = 1 ∨ ¬(p : ℤ) ∣ discr F →
        ∃ σ, ∀ v, W.galoisAction σ (e v) = e (g.1 *ᵥ v) := by
  obtain ⟨e, ⟨injective, onto⟩, contains, eq_top⟩ := large
  have range : e.range = AddSubgroup.torsionBy _ p := by
    ext P
    rw [AddSubgroup.torsionBy.nsmul_iff]
    refine ⟨?_, onto P⟩
    rintro ⟨v, rfl⟩
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero]
  refine ⟨(AddMonoidHom.ofInjective injective).trans (.addSubgroupCongr range), fun g ↦ ?_⟩
  rintro (det_eq | unramified)
  · exact contains (Units.ext det_eq)
  · exact (Subgroup.eq_top_iff' _).1 (eq_top unramified) g

/-- If the image is large and `p` does not divide the discriminant of `F`, every automorphism of
the group of `p`-torsion points is induced by an element of the Galois group. -/
theorem HasLargeImage.exists_galoisAction_eq (large : HasLargeImage W p)
    (unramified : ¬(p : ℤ) ∣ discr F) (φ : AddAut (AddSubgroup.torsionBy W.GeometricPoint p)) :
    ∃ σ, ∀ P, W.galoisAction σ P.1 = φ P := by
  -- In the basis `e` the automorphism is an invertible matrix.
  obtain ⟨e, induced⟩ := large.exists_addEquiv
  let ψ := (e.trans φ).trans e.symm
  obtain ⟨g, matrix⟩ : ∃ g : GL (Fin 2) (ZMod p), ∀ v, g.1 *ᵥ v = ψ v :=
    ⟨GeneralLinearGroup.toLin.symm (.ofLinearEquiv (ψ.toLinearEquiv (ZMod.map_smul ψ))),
      fun v ↦ LinearMap.toMatrix'_mulVec _ v⟩
  obtain ⟨σ, acts⟩ := induced g (.inr unramified)
  exact ⟨σ, e.surjective.forall.2 fun v ↦ by simp [acts, matrix, ψ]⟩

end Serre
