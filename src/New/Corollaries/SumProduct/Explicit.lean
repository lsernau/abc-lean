import New.Corollaries.SumProduct.Main

/-!
# The sum–product theorem in number fields, with explicit constants

Let `A`, `B`, `C` be nonempty sets of at most `N` elements in a number field of degree `d`, with
`0 ∉ A, C`, and let `ε = 1 / s` with `s = n + 1`. If `N` is at least a tower of nine twos on
`700 s + d`, then `|A + B| > |A| |B| N ^ (-ε)` or `|A C| > |A| |C| N ^ (-ε)`
(`lt_card_add_or_lt_card_mul`). If both bounds fail, many ratios in `C` are `S`-units for one set
`S` of places, close to `1` at places of `S` to a depth that is a fixed share of a bound for their
height (`Refinement.exists_two_pow_lt_encard_isUnitNearOne`), and Vojta's inequality allows only few
(`encard_isUnitNearOne_le_tower`). Here the constants are chosen.

The larger of the sets `h • A = A + ⋯ + A` and `A ^ h = A ⋯ A` has at least `|A| ^ (h - ε)`
elements, up to an explicit factor (`rpow_le_tower_mul_max_card`). For large `A` with `0 ∉ A`,
apply the first result to `A`, `j • A` and `A ^ i`, for any `i, j < h`: one more summand, or else
one more factor, multiplies the size by almost `|A|`. So if the sums fail to grow at one `j`, the
products grow at every `i`. `Theorems.SumProduct` states both results.
-/

open Finset Real Module Growth
open scoped Pointwise

namespace SumProduct

variable {F : Type} [Field F] [NumberField F] [DecidableEq F] {A : Finset F} {h s : ℕ}

/-! ### Three sets -/

/-- A tower of three twos on `y > 88 k` is at least `exp ((11 k) ^ 8)`, the lower bound for `u` in
`Refinement.exists_two_pow_lt_encard_isUnitNearOne`. The proof shows it already for two twos. -/
theorem exp_pow_le_tower {k y : ℕ} (lt : 88 * k < y) : exp ((11 * k) ^ 8) ≤ tower 3 y := by
  have power_le : 2 * (11 * k) ^ 8 ≤ 2 ^ y := by
    grw [Nat.pow_le_two_pow_mul (11 * _), ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by omega)
  calc exp ((11 * k) ^ 8) ≤ 2 ^ 2 ^ y := exp_le_two_pow (mod_cast power_le)
    _ ≤ tower 3 y := mod_cast tower_mono (by omega : 2 ≤ 3) le_rfl

/-- **Sum–product theorem for three sets.** Let `A`, `B`, `C` be nonempty sets of at most `N`
elements, with `0 ∉ A, C`, in a number field of degree `d`, and let `s = n + 1`. If
`N ≥ tower 9 (700 s + d)`, then `|A + B|` exceeds `|A| |B| N ^ (-1 / s)` or `|A C|` exceeds
`|A| |C| N ^ (-1 / s)`. -/
theorem lt_card_add_or_lt_card_mul (n : ℕ) {B C : Finset F} {N : ℕ} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (hA₀ : 0 ∉ A) (hC₀ : 0 ∉ C) (hAN : #A ≤ N) (hBN : #B ≤ N)
    (hCN : #C ≤ N) (hN : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ N) :
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
      (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C) := by
  -- Otherwise the largest potential (`Refinement.potential`) of weight `k = 7 s` gives over
  -- `2 ^ m` units near one (`IsUnitNearOne`); of the weight, six parts pay for `2 log |A × B × C|`.
  -- Take for `m` the tower of eight twos for which Vojta's inequality allows `2 ^ m` such units. It
  -- is large against `k` and `u`, and small against `log N`.
  by_contra! ⟨hsum, hmul⟩
  have N_pos := hA.card_pos.trans_le hAN
  -- Write the two failures as `N ^ (1 / s) |A + B| ≤ |A| |B|` and `N ^ (1 / s) |A C| ≤ |A| |C|`.
  rw [← Nat.cast_add_one, one_div, rpow_neg N.cast_nonneg, le_mul_inv_iff₀' (by positivity)]
    at hsum hmul
  have hs : 0 < n + 1 := n.succ_pos
  generalize n + 1 = s at *
  -- Choose the constants: `y` exceeds `d` and `88 k`, and `σ x` is `tower 8 x`.
  obtain ⟨k, k_eq⟩ : ∃ k : ℕ, k = 7 * s := exists_eq
  obtain ⟨y, y_eq⟩ : ∃ y : ℕ, y = 88 * k + finrank ℚ F + 1 := exists_eq
  let u := tower 3 y
  let σ := GrowthScale.fixedTower 5
  let m := σ (y + 20)
  have hu : exp ((11 * k) ^ 8) ≤ u := exp_pow_le_tower (by omega)
  have one_le : (1 : ℝ) ≤ k := mod_cast by omega
  -- The sizes are `k, u ≤ σ y ≪ m ≪ σ (y + 30) ≤ log₂ N`: sums and products of a few numbers
  -- below `σ x` stay below `σ (x + 10)`, and `y + 30 = 616 s + d + 31` is at most `700 s + d`.
  have k_le : k ≤ σ y := (le_tower 8 y).trans' (by omega)
  have u_le : u ≤ σ y := tower_mono (by omega) le_rfl
  have hm : k * (2 * u) ≤ m := by small [k_le, u_le]
  have m_le : 2 * (k * (m + 2)) ≤ σ (y + 30) := by small [k_le]
  have top_le : y + 30 ≤ 700 * s + finrank ℚ F := by omega
  have large : 2 ^ σ (y + 30) ≤ N := (tower_mono (k := 9) le_rfl top_le).trans hN
  have le_log : (k * (m + 2) : ℝ) ≤ log N := (le_log_iff_exp_le (mod_cast N_pos)).2 <|
    calc exp (k * (m + 2)) ≤ 2 ^ σ (y + 30) := exp_le_two_pow (mod_cast m_le)
      _ ≤ N := mod_cast large
  -- Some refinement of `A × B × C` (`Refinement`) has a large potential.
  have space_le : log #(A ×ˢ B ×ˢ C) ≤ 3 * log N := by
    grw [card_product, card_product, hAN, hBN, hCN, ← pow_three, Nat.cast_pow, log_pow]
    rfl
  have saving_eq : k * log ((N : ℝ) ^ (s : ℝ)⁻¹) = 7 * log N := by
    rw [log_rpow (by positivity), k_eq]
    push_cast
    field
  obtain ⟨τ₀, le_potential⟩ : ∃ τ₀ : Refinement A B C,
      k * (log ((N : ℝ) ^ (s : ℝ)⁻¹) - 1) - 2 * log #(A ×ˢ B ×ˢ C) ≤ τ₀.potential k m :=
    Refinement.exists_le_potential k m (hA.product (hB.product hC)) (by positivity) hsum hmul
  -- The bound is at least `7 log N - k - 6 log N`, and `log N ≥ k m + 2 k`.
  have large_potential : k * m < τ₀.potential k m := by linarith
  -- So at the largest potential some piece has two triples, and many ratios are units near one.
  obtain ⟨τ, stable : IsMaxOn (Refinement.potential k m) Set.univ τ, ω, hω : ω ∈ τ.triples,
    two : 1 < #(τ.piece ω)⟩ := τ₀.exists_isMaxOn_potential large_potential
  obtain ⟨Δ, step_le, many : (2 ^ m : ℕ) < {x | IsUnitNearOne Δ u x}.encard⟩ :=
    τ.exists_two_pow_lt_encard_isUnitNearOne (notMem_mono τ.subset hC₀) hu (mod_cast hm) hA₀
      one_le stable hω two
  -- But units near one are few: at most `tower 9 (y + 20) = 2 ^ m`.
  have degree_le : finrank ℚ F ≤ u := (le_tower 3 y).trans' (by omega)
  have few : {x | IsUnitNearOne Δ u x}.encard ≤ (2 ^ m : ℕ) :=
    encard_isUnitNearOne_le_tower degree_le step_le le_rfl
  exact many.not_ge few

/-! ### Many summands and many factors -/

/-- For a set `A` of nonzero numbers that is large in terms of `h`, `s` and the degree, the `h`-fold
sums or the `h`-fold products of `A` number at least `|A| ^ (h - 1 / s)`. -/
theorem rpow_le_max_card (hh : 1 ≤ h) (hs : 1 ≤ s) (hA₀ : 0 ∉ A)
    (large : tower 9 (700 * (h ^ 2 * s) + finrank ℚ F) ≤ #A) :
    (#A : ℝ) ^ (h - 1 / s : ℝ) ≤ max (#(h • A) : ℝ) #(A ^ h) := by
  -- Put `b = |A| ^ (1 - 1 / (h s))`, so that `b ^ h` is the bound. For all `i, j < h`, by the
  -- theorem for `A`, `j • A`, `A ^ i` and `N = |A| ^ h`, one more summand multiplies `|j • A|` by
  -- at least `b`, or one more factor does so for `|A ^ i|`. So the sums grow at every `j`, or the
  -- products at every `i`.
  have A_pos : 0 < #A := (Nat.two_pow_pos _).trans_le large
  have hA := card_pos.1 A_pos
  have le_N : #A ≤ #A ^ h := Nat.le_self_pow (by omega) _
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (by positivity : 0 < h ^ 2 * s)
  let b : ℝ := #A * ((#A ^ h : ℕ) : ℝ) ^ (-(1 / (n + 1) : ℝ))
  have zero_notMem (i : ℕ) : 0 ∉ A ^ i := by
    induction i with
    | zero => simp [mem_one]
    | succ i ih =>
      rw [pow_succ, mem_mul]
      rintro ⟨a, ha, c, hc, zero⟩
      obtain rfl | rfl := mul_eq_zero.1 zero <;> contradiction
  have threshold : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #A ^ h := by
    simpa only [← hn] using large.trans le_N
  have step (j) (hj : j < h) (i) (hi : i < h) :
      b * #(j • A) ≤ #((j + 1) • A) ∨ b * #(A ^ i) ≤ #(A ^ (i + 1)) := by
    have sums_le : #(j • A) ≤ #A ^ h := card_nsmul_le.trans (Nat.pow_le_pow_right A_pos hj.le)
    have prods_le : #(A ^ i) ≤ #A ^ h := card_pow_le.trans (Nat.pow_le_pow_right A_pos hi.le)
    obtain sums | prods := lt_card_add_or_lt_card_mul n hA hA.nsmul hA.pow hA₀
      (zero_notMem i) le_N sums_le prods_le threshold
    · exact .inl (by simpa only [b, succ_nsmul', mul_right_comm] using sums.le)
    · exact .inr (by simpa only [b, pow_succ' A, mul_right_comm] using prods.le)
  -- The exponents agree: `h - 1 / s = h - h · h / (h ^ 2 s)`.
  have pow_eq : (#A : ℝ) ^ (h - 1 / s : ℝ) = b ^ h := by
    rw [sub_eq_add_neg, rpow_add (by positivity), rpow_natCast, mul_pow, Nat.cast_pow,
      ← rpow_natCast_mul (by positivity), ← rpow_mul_natCast (by positivity),
      ← Nat.cast_add_one, ← hn]
    congr 2
    push_cast
    field
  rw [pow_eq, le_max_iff]
  by_cases! sums_grow : ∀ j < h, b * #(j • A) ≤ #((j + 1) • A)
  · exact .inl (by simpa using geom_le (u := fun j ↦ (#(j • A) : ℝ)) (by positivity) h sums_grow)
  · obtain ⟨j, hj, slow⟩ := sums_grow
    have prods_grow (i) (hi : i < h) := (step j hj i hi).resolve_left slow.not_ge
    exact .inr (by simpa using geom_le (u := fun i ↦ (#(A ^ i) : ℝ)) (by positivity) h prods_grow)

/-- **Sum–product theorem for many terms.** Let `h ≥ 1`, and let `A` be a nonempty finite set in a
number field of degree `d`. The larger of the numbers of `h`-fold sums and of `h`-fold
products of `A`, times `tower 9 (700 h ^ 2 (n + 1) + d + 1)`, is at least
`|A| ^ (h - 1 / (n + 1))`. -/
theorem rpow_le_tower_mul_max_card (hh : 1 ≤ h) (n : ℕ) (hA : A.Nonempty) :
    (#A : ℝ) ^ (h - 1 / (n + 1) : ℝ) ≤
      tower 9 (700 * h ^ 2 * (n + 1) + finrank ℚ F + 1) * max (#(h • A) : ℝ) #(A ^ h) := by
  -- Let `e` be the exponent of `|A|`, and `T` the threshold of `rpow_le_max_card`. The constant
  -- `T ^ e` covers the sets of at most `T` elements, and pays for removing zero from the others.
  let x := 700 * (h ^ 2 * (n + 1)) + finrank ℚ F
  let T := tower 9 x
  set e : ℝ := h - 1 / (n + 1)
  have two_le : 2 ≤ T := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2
  have e_nonneg : 0 ≤ e := sub_nonneg.2 <|
    (div_le_self zero_le_one (by simp)).trans (mod_cast hh)
  have h_le : h ≤ tower 8 x :=
    calc h ≤ h ^ 2 * (n + 1) := by nlinarith
      _ ≤ x := by omega
      _ ≤ tower 8 x := le_tower 8 x
  -- Raising a tower to a power below the next lower tower adds at most one to its top.
  have pow_le : T ^ h ≤ tower 9 (x + 1) :=
    (GrowthScale.fixedTower 6).pow_le_size_succ_of_le_dim le_rfl h_le
  have constant_le : (T : ℝ) ^ e ≤ tower 9 (700 * h ^ 2 * (n + 1) + finrank ℚ F + 1) :=
    calc (T : ℝ) ^ e ≤ T ^ (h : ℝ) := rpow_le_rpow_of_exponent_le
          (mod_cast one_le_two.trans two_le) (sub_le_self _ (by positivity))
      _ ≤ tower 9 (x + 1) := mod_cast pow_le
      _ = _ := by rw [mul_assoc]
  suffices (#A : ℝ) ^ e ≤ T ^ e * max (#(h • A) : ℝ) #(A ^ h) from this.trans (by gcongr)
  obtain small | large := le_or_gt #A T
  · calc (#A : ℝ) ^ e ≤ T ^ e := by gcongr
      _ ≤ T ^ e * max (#(h • A) : ℝ) #(A ^ h) :=
        le_mul_of_one_le_right (by positivity) (le_max_of_le_right (mod_cast hA.pow.card_pos))
  · -- Removing zero leaves at least `T` elements, and at least half of them.
    have erase_card : #A - 1 ≤ #(A.erase 0) := pred_card_le_card_erase
    have main : (#(A.erase 0) : ℝ) ^ e ≤ max (#(h • A.erase 0) : ℝ) #(A.erase 0 ^ h) := by
      simpa only [Nat.cast_succ] using
        rpow_le_max_card hh n.succ_pos (notMem_erase 0 A) (by omega : T ≤ _)
    have card_le : #A ≤ T * #(A.erase 0) :=
      calc #A ≤ 2 * #(A.erase 0) := by omega
        _ ≤ T * #(A.erase 0) := by gcongr
    calc (#A : ℝ) ^ e ≤ (T * #(A.erase 0) : ℝ) ^ e :=
          rpow_le_rpow (by positivity) (mod_cast card_le) e_nonneg
      _ = T ^ e * (#(A.erase 0) : ℝ) ^ e := mul_rpow (by positivity) (by positivity)
      _ ≤ T ^ e * max (#(h • A.erase 0) : ℝ) #(A.erase 0 ^ h) := by grw [main]
      _ ≤ T ^ e * max (#(h • A) : ℝ) #(A ^ h) := by grw [erase_subset]

/-- **Sum–product theorem for sets of integers.** For `h ≥ 1` and `ε > 0` there is `c > 0` such that
the `h`-fold sums or the `h`-fold products of a nonempty finite set `A` of integers number at least
`c |A| ^ (h - ε)`. -/
theorem exists_mul_rpow_le_max_card_int (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      c * (#A : ℝ) ^ (h - ε) ≤ max #(h • A) #(A ^ h) := by
  -- Apply the explicit bound to the image of `A` in the field `ℚ`, with `1 / (n + 1) < ε`.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ A : Finset ℚ, A.Nonempty →
      (#A : ℝ) ^ (h - 1 / (n + 1) : ℝ) ≤ K * max (#(h • A) : ℝ) #(A ^ h) :=
    ⟨_, fun _ ↦ rpow_le_tower_mul_max_card hh n⟩
  refine ⟨(K + 1 : ℝ)⁻¹, by positivity, fun A hA ↦ ?_⟩
  have bound := hK (A.image (Int.castRingHom ℚ)) (hA.image _)
  rw [← image_nsmul, ← image_pow] at bound
  simp only [card_image_of_injective _ (Int.castRingHom ℚ).injective_int] at bound
  rw [inv_mul_le_iff₀ (by positivity), Nat.cast_max]
  calc (#A : ℝ) ^ (h - ε) ≤ (#A : ℝ) ^ (h - 1 / (n + 1) : ℝ) := by
        gcongr
        exact_mod_cast hA.card_pos
    _ ≤ K * max (#(h • A) : ℝ) #(A ^ h) := bound
    _ ≤ (K + 1) * max (#(h • A) : ℝ) #(A ^ h) := by
        gcongr
        linarith

end SumProduct
