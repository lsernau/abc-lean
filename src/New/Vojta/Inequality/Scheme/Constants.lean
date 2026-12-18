import New.Vojta.Inequality.Scheme.Main
import Lib.Scheme.SmoothProper.Weil
import Lib.Scheme.SmoothProper.Presentation

/-!
# The constants in Vojta's inequality

Let `V` be a smooth proper variety over a number field `k` with divisors `K` (canonical), `D`
(normal crossings) and `A` (big). `Presentation.vojta_inequality` holds for a presentation of size
`g` and has two constants: the bound `shadowError g` in the moduli of the Weil functions, and the
size `E` of the exceptional set and the error. This file bounds them by towers of exponentials
(`shadowError_dvd`, `inequalityConstant_lt_tower`), for `Theorems.vojta_explicit`. As
presentations and moduli exist, the inequality also follows without explicit constants, relative to
a subfield `k₀` of the field of the point (`exists_vojta_inequality`); `Theorems.Vojta` takes
`k₀ = ℚ` and `k₀ = F`.
-/

open Module NumberField Real TopologicalSpace Vojta Growth

namespace SmoothProperVariety

variable {g : ℕ}

/-- The bound `maxSize g` is at most doubly exponential in a quadratic polynomial of `g`, as
its level `100 g + 350` is below `400 (g + 1)`. -/
theorem maxSize_le : maxSize g ≤ 2 ^ 2 ^ (400 * (g + 1)) ^ 2 :=
  GrowthScale.slowest_le_pow (by omega)

/-- The integer `shadowError g`, the factorial of three exponentials of `maxSize g`, divides the
factorial of five exponentials of `(400 (g + 1)) ^ 2`. -/
theorem shadowError_dvd :
    (Presentation.shadowError g : ℕ) ∣ (tower 5 ((400 * (g + 1)) ^ 2)).factorial := by
  rw [← tower_tower 3 2, Presentation.shadowError, factorial, PNat.mk_coe]
  exact Nat.factorial_dvd_factorial (tower_mono le_rfl maxSize_le)

/-- For `g < a ≤ b` and `n > 0`, the constant `inequalityConstant a (n * maxSize g)` is less than
three exponentials of `(n + 1) ^ 2 ^ (300 b) ^ 4`. In use `n = ⌈1 / ε⌉` and `a = g + [F : k₀]`. -/
theorem inequalityConstant_lt_tower {a b n : ℕ} (hg : g < a) (ha : a ≤ b) (hn : 0 < n) :
    inequalityConstant a (n * maxSize g) < tower 3 ((n + 1) ^ 2 ^ (300 * b) ^ 4) := by
  -- Both sides are three exponentials: on the left of a power of `X`, which is polynomial in `n`.
  set X := n * maxSize g + a + 2
  set c := (100 * (a + 1)) ^ 4 -- the exponent in the definition of `inequalityConstant`
  set e := (400 * a) ^ 2 -- this bounds the exponent in `maxSize_le`
  have a_le : a + 2 ≤ 2 ^ 2 ^ e := le_trans (by unfold e; nlinarith) (le_tower 2 e)
  have X_le : X ≤ (n + 1) ^ 2 ^ (e + 1) :=
    calc X = n * maxSize g + (a + 2) := add_assoc ..
      _ ≤ n * 2 ^ 2 ^ e + 2 ^ 2 ^ e := by grw [maxSize_le, show g + 1 ≤ a from hg, a_le]
      _ = 2 ^ 2 ^ e * (n + 1) := by rw [← Nat.succ_mul, mul_comm]
      _ ≤ (n + 1) ^ 2 ^ e * (n + 1) ^ 2 ^ e := by
          gcongr
          · exact Nat.succ_le_succ hn
          · exact Nat.le_self_pow (Nat.two_pow_pos e).ne' _
      _ = (n + 1) ^ 2 ^ (e + 1) := by rw [← pow_add, pow_succ, mul_two]
  have exponent_lt : e + 1 + c < (300 * b) ^ 4 := by
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    unfold c e
    grw [← ha]
    linarith [a.zero_le, (a ^ 2).zero_le, (a ^ 3).zero_le, (a ^ 4).zero_le]
  refine tower_strictMono 3 ?_
  calc X ^ 2 ^ c ≤ ((n + 1) ^ 2 ^ (e + 1)) ^ 2 ^ c := by grw [X_le]
    _ = (n + 1) ^ 2 ^ (e + 1 + c) := by rw [← pow_mul, ← pow_add]
    _ < (n + 1) ^ 2 ^ (300 * b) ^ 4 :=
        Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right one_lt_two exponent_lt)

variable {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k} {K D A : V.Divisor}

/-- Weil functions of the three divisors of a presentation have a common modulus, for each bound
`M` on the coordinates. -/
theorem Presentation.exists_hasModulus (Δ : Presentation K D A g) {lK lD lA : V.LocalHeight}
    (hK : K.IsWeilFunction lK) (hD : D.IsWeilFunction lD) (hA : A.IsWeilFunction lA) (M : ℕ+) :
    ∃ N, Δ.atlas.HasModulus K Δ.κ lK M N ∧ Δ.atlas.HasModulus D Δ.h lD M N ∧
      Δ.atlas.HasModulus A Δ.a lA M N := by
  -- All large factorials are moduli of each Weil function.
  choose equationK equationD equationA using Δ.equations
  obtain ⟨n, moduli⟩ := ((eventually_hasModulus hK (fun i ↦ (equationK i).1) M).and
    ((eventually_hasModulus hD (fun i ↦ (equationD i).1) M).and
      (eventually_hasModulus hA (fun i ↦ (equationA i).1) M))).exists
  exact ⟨_, moduli⟩

/-- **Vojta's inequality relative to a subfield.** Given `ε > 0` and `r` there are a proper closed
set `Z` and an integer `E` such that, for each `S` and all Weil functions, there is `C` as follows.
The points off `Z` over a field `F` of degree at most `r` over a number field `k₀` satisfy
`h_K + h_D ≤ N⁽¹⁾ + δ_F - δ_{k₀} + ε h_A + E ((1 + log [k₀ : ℚ]) ^ E + δ_{k₀}) + C`, for the log
root discriminants `δ`. -/
theorem exists_vojta_inequality (canonical : K.IsCanonical) (crossings : D.IsNormalCrossings)
    (big : A.IsBig) {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ (Z : Closeds V.X) (E : ℕ), Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
      ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
        K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA →
        ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (k₀ : Type) [Field k₀] [NumberField k₀] [Algebra k₀ F], finrank k₀ F ≤ r →
          ∀ P : V.Point F, P.pt ∉ Z → lK.height P + lD.height P ≤
            lD.truncatedCount P S + (log (rootDiscr F) - log (rootDiscr k₀)) + ε * lA.height P +
              E * degreeDiscrError k₀ E + C := by
  -- Apply the explicit inequality to any presentation, with `ε' = min ε 1`.
  obtain ⟨g, ⟨Δ⟩⟩ := exists_presentation_of_bounded_size D canonical big
  let ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  let E := max (maxSize g) (tower 3 ((⌈ε'⁻¹⌉₊ + 1) ^ 2 ^ (300 * (g + r)) ^ 4))
  refine ⟨⟨Δ.exceptional E, Δ.isClosed_exceptional E⟩, E,
    fun top ↦ Δ.exceptional_ne_univ _ (congrArg SetLike.coe top), Set.subset_union_left,
    fun S lK lD lA hK hD hA ↦ ?_⟩
  obtain ⟨N, modulusK, modulusD, modulusA⟩ :=
    Δ.exists_hasModulus hK hD hA (Presentation.shadowError g)
  let c := Presentation.heightShift g N
  refine ⟨(ε - ε') * c + 6 * log (N : ℕ) + ∑ v ∈ S, v.logNorm, fun F _ _ _ k₀ _ _ _ hr P hP ↦ ?_⟩
  have constant_lt : inequalityConstant (g + finrank k₀ F) (⌈ε'⁻¹⌉₊ * maxSize g) < E :=
    lt_max_of_lt_right <| inequalityConstant_lt_tower (lt_add_of_pos_right g finrank_pos)
      (by gcongr) (Nat.ceil_pos.2 (inv_pos.2 hε'))
  have inequality := Presentation.vojta_inequality k₀ crossings hε' (min_le_right ε 1)
    modulusK modulusD modulusA constant_lt hP S
  -- The height of `A` is bounded below, so its coefficient may be raised from `ε'` to `ε`.
  have raise : 0 ≤ (ε - ε') * (lA.height P + c) := mul_nonneg (sub_nonneg.2 (min_le_left ε 1)) <|
    Presentation.height_add_nonneg (Presentation.notMem_exceptional_of_le hP le_sup_left) modulusA
  linarith

end SmoothProperVariety
