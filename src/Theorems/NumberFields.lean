import New.Corollaries.FieldCount.UnramifiedOutside

/-!
# Torsion in class groups and counts of number fields

For number fields of bounded degree, the `l`-torsion of the class group is at most a constant times
`|discr K| ^ ε`. The number of fields is at most a constant times `X ^ (1 + ε)` for
`|discr K| ≤ X`, times `D ^ ε` for `|discr K| = D`, and times `m ^ ε` for the fields unramified
outside `m`. The upper bound in Malle's conjecture holds over `ℚ`.

Fields are counted as subfields of an algebraic closure of `ℚ` (`NumberSubfield`). A count is stated
as a bound for every finite set `T` of fields with the property, so it also says that there are
finitely many. Each theorem is followed by its form with `ε = 1 / n` and an explicit constant, where
`tower 4 x = 2 ^ 2 ^ 2 ^ 2 ^ x` and `a ^ b ^ c` means `a ^ (b ^ c)`; the constants are not meant to
be sharp. All follow from the count of the fields unramified outside `m`
(`New.Corollaries.FieldCount.UnramifiedOutside`) by the deductions of
`Lib.NumberField.Discriminant.FieldCounts`.
-/

open Growth Module NumberField

namespace Theorems

/-! ### Torsion in class groups -/

/-- **The `l`-torsion conjecture for class groups** (Brumer and Silverman, Duke, Zhang, Ellenberg
and Venkatesh). For `l > 0` and fields of degree at most `d` the number of ideal classes `c` with
`c ^ l = 1` is at most `C * |discr K| ^ ε`, where `C` depends on `d`, `l`, `ε`. -/
theorem classGroup_torsion_le (d : ℕ) {l : ℕ} (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
      Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤ C * |(discr K : ℝ)| ^ ε := by
  obtain ⟨C, count⟩ := FieldCount.exists_cardLE_unramifiedOutside (d * l) hε
  exact ⟨_, card_classGroup_torsion_le_rpow hl count⟩

/-- The bound for the `l`-torsion of the class group of a field of degree at most `d`, with
`ε = 1 / n` and an explicit constant. -/
theorem classGroup_torsion_le_explicit {d l n : ℕ} (hl : 0 < l) (hn : 0 < n) (K : Type) [Field K]
    [NumberField K] (degree : finrank ℚ K ≤ d) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤
      tower 4 ((n + 1) ^ 2 ^ (d * l + 41) ^ 2) * |(discr K : ℝ)| ^ (1 / n : ℝ) := by
  have l_le : l ≤ d * l := Nat.le_mul_of_pos_left l (finrank_pos.trans_le degree)
  have root_le : (l : ℝ) ^ (1 / n : ℝ) ≤ l :=
    Real.rpow_le_self_of_one_le (mod_cast hl) (by simpa using Nat.cast_inv_le_one n)
  grw [card_classGroup_torsion_le_rpow hl (FieldCount.cardLE_unramifiedOutside_explicit _ hn) K
    degree, root_le, ← FieldCount.pow_mul_tower_le hn l_le, Nat.cast_mul, Nat.cast_pow,
    pow_succ (l : ℝ)]

/-! ### Fields of bounded discriminant -/

/-- **Counting number fields.** There are at most `C * X ^ (1 + ε)` number fields of degree at most
`d` with `|discr K| ≤ X`. The conjectured bound `C * X`, known for `d ≤ 5`, is not claimed. -/
theorem card_numberFields_discr_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ T : Finset NumberSubfield,
      (∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X) → T.card ≤ C * X ^ (1 + ε) := by
  obtain ⟨C, count⟩ := FieldCount.exists_cardLE_unramifiedOutside d hε
  exact ⟨C, fun _ hX _ ↦ card_le_of_discr_le count hε.le hX⟩

/-- The count of fields with `|discr K| ≤ X`, with `ε = 1 / n` and an explicit constant. -/
theorem card_numberFields_discr_le_explicit {d n : ℕ} (hn : 0 < n) {X : ℝ} (hX : 1 ≤ X)
    (T : Finset NumberSubfield) (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X) :
    T.card ≤ tower 4 ((n + 1) ^ 2 ^ (d + 40) ^ 2) * X ^ (1 + 1 / n : ℝ) :=
  card_le_of_discr_le (FieldCount.cardLE_unramifiedOutside_explicit d hn) (by positivity) hX hT

/-- **The upper bound in Malle's conjecture** (2002), over `ℚ`. The Galois group of the normal
closure of a number field `K` permutes the embeddings of `K`, and the index of a permutation is
the degree of `K` less the number of its orbits. For `a ≥ 1` there are at most
`C * X ^ (1 / a + ε)` fields of degree at most `d` with `|discr K| ≤ X` in which every permutation
other than the identity has index at least `a`. For the fields with a given group `G` take for `a`
the least index of an element `≠ 1` of `G`. The lower bound is not claimed.
Malle's power of `log X` (2004) can fail (Klüners, 2005). -/
theorem malle_upper_bound (d : ℕ) {a : ℕ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ T : Finset NumberSubfield,
      (∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, K.index σ ≠ 0 → a ≤ K.index σ) →
      T.card ≤ C * X ^ (1 / a + ε) := by
  obtain ⟨C, count⟩ := FieldCount.exists_cardLE_unramifiedOutside d hε
  exact ⟨C, fun _ hX _ ↦ card_le_of_discr_le_of_index count hε.le ha hX⟩

/-- Malle's upper bound, with `ε = 1 / n` and an explicit constant. -/
theorem malle_upper_bound_explicit {d a n : ℕ} (ha : 0 < a) (hn : 0 < n) {X : ℝ} (hX : 1 ≤ X)
    (T : Finset NumberSubfield) (hT : ∀ K ∈ T,
      finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, K.index σ ≠ 0 → a ≤ K.index σ) :
    T.card ≤ tower 4 ((n + 1) ^ 2 ^ (d + 40) ^ 2) * X ^ (1 / a + 1 / n : ℝ) :=
  card_le_of_discr_le_of_index (FieldCount.cardLE_unramifiedOutside_explicit d hn) (by positivity)
    ha hX hT

/-! ### Fields of given discriminant or ramification -/

/-- **The discriminant multiplicity conjecture** (Duke; Ellenberg and Venkatesh). There are at most
`C * D ^ ε` number fields of degree at most `d` with `|discr K| = D`. -/
theorem card_numberFields_discr_eq (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ D : ℕ, 0 < D → ∀ T : Finset NumberSubfield,
      (∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ (discr K.1).natAbs = D) → T.card ≤ C * D ^ ε := by
  obtain ⟨C, count⟩ := FieldCount.exists_cardLE_unramifiedOutside d hε
  exact ⟨C, fun _ hD _ ↦ card_le_of_natAbs_discr_eq count hD⟩

/-- The count of fields with `|discr K| = D`, with `ε = 1 / n` and an explicit constant. -/
theorem card_numberFields_discr_eq_explicit {d n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (T : Finset NumberSubfield) (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ (discr K.1).natAbs = D) :
    T.card ≤ tower 4 ((n + 1) ^ 2 ^ (d + 40) ^ 2) * (D : ℝ) ^ (1 / n : ℝ) :=
  card_le_of_natAbs_discr_eq (FieldCount.cardLE_unramifiedOutside_explicit d hn) hD hT

/-- **Fields unramified outside `m`.** There are at most `C * m ^ ε` number fields of degree at
most `d` in which only primes that divide `m` ramify. The ramified primes are those that divide the
discriminant (Dedekind). That there are finitely many such fields is Hermite's theorem. -/
theorem card_numberFields_unramified_outside (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ T : Finset NumberSubfield,
      (∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) →
      T.card ≤ C * m ^ ε := by
  obtain ⟨C, count⟩ := FieldCount.exists_cardLE_unramifiedOutside d hε
  exact ⟨C, fun _ hm _ ↦ card_le_of_prime_dvd_discr count hm⟩

/-- The count of fields unramified outside `m`, with `ε = 1 / n` and an explicit constant. -/
theorem card_numberFields_unramified_outside_explicit {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (T : Finset NumberSubfield)
    (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) :
    T.card ≤ tower 4 ((n + 1) ^ 2 ^ (d + 40) ^ 2) * (m : ℝ) ^ (1 / n : ℝ) :=
  card_le_of_prime_dvd_discr (FieldCount.cardLE_unramifiedOutside_explicit d hn) hm hT

end Theorems
