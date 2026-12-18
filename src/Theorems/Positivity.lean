import New.Corollaries.PowerSum.Recurrence.Dichotomy

/-!
# The positivity problem

The *positivity problem* asks whether all terms of an integer linear recurrence sequence are
nonnegative, the *ultimate positivity problem* whether all but finitely many are. Both are decidable
for simple recurrences (no repeated characteristic root), for order at most five, for non-degenerate
sequences with simple dominant roots, and more generally when the subsequences along residue classes
are non-degenerate and *tame* (`Definitions.Recurrence`); the simple and the tame case have explicit
bounds. Throughout, `u` solves Mathlib's `LinearRecurrence` `E` of order `k`, and zero is not a
characteristic root. An algorithm reads the lists `E.toLists u`; it answers correctly under the
hypotheses, and is not said to test them. The number `tower h x` is `2 ^ 2 ^ ⋯ ^ x` with `h` twos.
The general problems are not decided. The proofs are in
`New.Corollaries.PowerSum.Recurrence.Dichotomy`.
-/

open Filter Growth Polynomial Recurrence

namespace Theorems

/-! ### Simple recurrences and low order -/

/-- **The positivity problem is decidable for simple recurrences.** One algorithm decides, for all
integer recurrences whose characteristic polynomial has distinct nonzero complex roots, whether all
terms are nonnegative. Ouaknine and Worrell proved this for order at most nine. -/
theorem positivity_decidable_of_separable :
    ∃ always : List ℤ × List ℤ → Bool, Computable always ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        (E.charPoly.map (Int.castRingHom ℚ)).Separable →
          (always (E.toLists u) ↔ ∀ n, 0 ≤ u n) :=
  have ⟨f, _, hf, _, correct⟩ := exists_computable_nonneg_factorial
  ⟨f, hf, fun E u solution nonzero separable ↦
    (correct E u solution nonzero (hasTameClasses_of_separable solution nonzero separable)).1⟩

/-- **Positivity of simple recurrences, explicit form.** Let the recurrence have order `k`, distinct
nonzero characteristic roots, and coefficients and initial values that are at most `H` in
absolute value. If the terms of index below `tower 7 (k + H + 230)` are nonnegative, all are. -/
theorem positivity_explicit_of_separable (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0)
    (separable : (E.charPoly.map (Int.castRingHom ℚ)).Separable) {H : ℕ}
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H)
    (nonneg : ∀ n < tower 7 (E.order + H + 230), 0 ≤ u n) (n : ℕ) : 0 ≤ u n :=
  nonneg_of_forall_lt (H := E.order + H + 4)
    ⟨solution, nonzero, by grind, by grind⟩ (by omega)
    ((factorial_two_mul_pow_four_le _).trans (tower_mono le_rfl (by omega)))
    (hasTameClasses_of_separable solution nonzero separable) (Nat.factorial_pos _) nonneg n

/-- **The ultimate positivity problem is decidable for simple recurrences** (Ouaknine–Worrell). One
algorithm decides, for all integer recurrences whose characteristic polynomial has distinct nonzero
complex roots, whether all but finitely many terms are nonnegative. -/
theorem ultimate_positivity_decidable_of_separable :
    ∃ ultimately : List ℤ × List ℤ → Bool, Computable ultimately ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        (E.charPoly.map (Int.castRingHom ℚ)).Separable →
          (ultimately (E.toLists u) ↔ ∀ᶠ n in atTop, 0 ≤ u n) :=
  have ⟨_, g, _, hg, correct⟩ := exists_computable_nonneg_factorial
  ⟨g, hg, fun E u solution nonzero separable ↦
    (correct E u solution nonzero (hasTameClasses_of_separable solution nonzero separable)).2⟩

/-- **Ultimate positivity of simple recurrences, explicit form.** Let the recurrence have order
`k`, distinct nonzero characteristic roots, and coefficients and initial values that are at most `H`
in absolute value. If all but finitely many terms are nonnegative, then all terms from the index
`tower 6 (k + H + 227)` on are. The proof of Ouaknine and Worrell gives no such index. -/
theorem ultimate_positivity_explicit_of_separable (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0)
    (separable : (E.charPoly.map (Int.castRingHom ℚ)).Separable) {H : ℕ}
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H)
    (nonneg : ∀ᶠ n in atTop, 0 ≤ u n) {n : ℕ} (large : tower 6 (E.order + H + 227) ≤ n) :
    0 ≤ u n :=
  nonneg_of_eventually_nonneg (H := E.order + H + 4)
    ⟨solution, nonzero, by grind, by grind⟩ (by omega)
    ((factorial_two_mul_pow_four_le _).trans (tower_mono le_rfl (by omega)))
    (hasTameClasses_of_separable solution nonzero separable) (Nat.factorial_pos _) nonneg large

/-- **Positivity and ultimate positivity are decidable up to order five** (Ouaknine–Worrell), for
integer recurrences with nonzero characteristic roots. -/
theorem positivity_decidable_of_order_le_five :
    ∃ always ultimately : List ℤ × List ℤ → Bool, Computable always ∧ Computable ultimately ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        E.order ≤ 5 →
          (always (E.toLists u) ↔ ∀ n, 0 ≤ u n) ∧
            (ultimately (E.toLists u) ↔ ∀ᶠ n in atTop, 0 ≤ u n) :=
  have ⟨f, g, hf, hg, correct⟩ := exists_computable_nonneg_factorial
  ⟨f, g, hf, hg, fun E u solution nonzero order_le ↦
    correct E u solution nonzero (hasTameClasses_of_order_le_five solution nonzero order_le)⟩

/-! ### Tame classes -/

/-- **Positivity and ultimate positivity are decidable for tame recurrences.** Two algorithms take
an integer recurrence with nonzero characteristic roots and a modulus `L > 0`. If the classes
`m ↦ u (L m + r)`, `r < L`, are non-degenerate and tame, they decide whether all terms, or all but
finitely many, are nonnegative. For `L = (2 k⁴)!` only tameness is a condition
(`Theorems.exists_classForm`, `Theorems.classForm_isNondegenerate`). -/
theorem positivity_decidable_of_hasTameClasses :
    ∃ always ultimately : (List ℤ × List ℤ) × ℕ → Bool, Computable always ∧ Computable ultimately ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (L : ℕ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        0 < L → HasTameClasses u L →
          (always (E.toLists u, L) ↔ ∀ n, 0 ≤ u n) ∧
            (ultimately (E.toLists u, L) ↔ ∀ᶠ n in atTop, 0 ≤ u n) :=
  exists_computable_nonneg

/-- **Positivity of tame recurrences, explicit form.** Let the order, the coefficients and the
initial values be at most `H` in absolute value, let `0 < L ≤ tower 3 H`, and let the classes modulo
`L` be non-degenerate and tame. If the terms of index below `tower 7 (H + 226)` are nonnegative, all
are. If all but finitely many terms are nonnegative, all from `tower 6 (H + 223)` on are. -/
theorem positivity_explicit_of_hasTameClasses (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0) {H L : ℕ}
    (order_le : E.order ≤ H) (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) (modulus_pos : 0 < L) (modulus_le : L ≤ tower 3 H)
    (tame : HasTameClasses u L) :
    ((∀ n < tower 7 (H + 226), 0 ≤ u n) → ∀ n, 0 ≤ u n) ∧
      ((∀ᶠ n in atTop, 0 ≤ u n) → ∀ n, tower 6 (H + 223) ≤ n → 0 ≤ u n) :=
  have bounded : IsBoundedSolution E H u := ⟨solution, nonzero, coeffs_le, initial_le⟩
  ⟨nonneg_of_forall_lt bounded order_le modulus_le tame modulus_pos, fun eventually _ ↦
    nonneg_of_eventually_nonneg bounded order_le modulus_le tame modulus_pos eventually⟩

/-- **Positivity and ultimate positivity are decidable if the dominant roots are simple**, for
non-degenerate sequences `u m = ∑ Qᵢ(m) βᵢ ^ m` in which the `Qᵢ` at the `βᵢ` of largest modulus are
constants. -/
theorem positivity_decidable_of_simple_dominant :
    ∃ always ultimately : List ℤ × List ℤ → Bool, Computable always ∧ Computable ultimately ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → E.charPoly.coeff 0 ≠ 0 →
        ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u 1 0 β Q → IsNondegenerate β →
          dominantDegree β Q = 0 →
            (always (E.toLists u) ↔ ∀ n, 0 ≤ u n) ∧
              (ultimately (E.toLists u) ↔ ∀ᶠ n in atTop, 0 ≤ u n) := by
  obtain ⟨f, g, hf, hg, correct⟩ := exists_computable_nonneg
  refine ⟨_, _, hf.comp (.pair .id (.const 1)), hg.comp (.pair .id (.const 1)),
    fun E u solution nonzero s β Q form nondegenerate simple ↦
      correct E u 1 solution nonzero one_pos fun r hr ↦ ?_⟩
  obtain rfl : r = 0 := Nat.lt_one_iff.1 hr
  exact ⟨s, β, Q, form, nondegenerate, (isStableClass_or_isOscillatingClass simple).imp_right .inl⟩

/-- **The dominant roots decide the sign, explicitly.** Let the order, the coefficients and the
initial values be at most `H` in absolute value, and let `r < L ≤ tower 3 H`. Let
`u (L m + r) = ∑ Qᵢ(m) βᵢ ^ m` be non-degenerate and not the empty sum. Then for
`m ≥ tower 5 (H + 125)` the term `u (L m + r)` and the sum of the terms with the largest `|βᵢ|` are
nonzero and have the same sign. For `L = 1` this concerns a non-degenerate sequence `u` itself. -/
theorem sign_eq_sign_dominantPart (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0) {H L r : ℕ}
    (order_le : E.order ≤ H) (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) (modulus_le : L ≤ tower 3 H) (residue_lt : r < L)
    {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (form : IsClassForm u L r β Q)
    (nondegenerate : IsNondegenerate β) (nonempty : 0 < s) {m : ℕ} (large : tower 5 (H + 125) ≤ m) :
    0 < (u (L * m + r) : ℝ) * dominantPart β Q m m :=
  mul_dominantPart_pos ⟨solution, nonzero, coeffs_le, initial_le⟩ order_le modulus_le residue_lt
    form nondegenerate nonempty large

/-- **The sign dichotomy for tame classes.** Let the order, the coefficients and the initial values
be at most `H` in absolute value, and let `r < L ≤ tower 3 H`. Let `u (L m + r) = ∑ Qᵢ(m) βᵢ ^ m` be
non-degenerate and tame. Then `u (L m + r) ≥ 0` for all `m ≥ tower 6 (H + 222)`, or else
`u (L m + r) < 0` for some `m` between this index and `tower 7 (H + 223)` and for infinitely many
`m`. -/
theorem sign_dichotomy_of_isTameClass (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0) {H L r : ℕ}
    (order_le : E.order ≤ H) (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) (modulus_le : L ≤ tower 3 H) (residue_lt : r < L)
    {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (form : IsClassForm u L r β Q)
    (nondegenerate : IsNondegenerate β) (tame : IsTameClass β Q) :
    (∀ m, tower 6 (H + 222) ≤ m → 0 ≤ u (L * m + r)) ∨
      (∃ m, tower 6 (H + 222) ≤ m ∧ m ≤ tower 7 (H + 223) ∧ u (L * m + r) < 0) ∧
        ∃ᶠ m in atTop, u (L * m + r) < 0 :=
  signDichotomy_of_isTameClass ⟨solution, nonzero, coeffs_le, initial_le⟩ order_le modulus_le
    residue_lt form nondegenerate tame

/-! ### When the hypotheses on classes hold -/

/-- Every class `m ↦ u (L m + r)` of a recurrence sequence with nonzero characteristic roots has a
closed form `∑ Qᵢ(m) βᵢ ^ m` with distinct nonzero `βᵢ` and nonzero `Qᵢ`. -/
theorem exists_classForm (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u)
    (nonzero : E.charPoly.coeff 0 ≠ 0) (L r : ℕ) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u L r β Q :=
  exists_isClassForm L r solution nonzero

/-- Modulo a positive multiple of `(2 k⁴)!`, the classes of a recurrence of order `k` are
non-degenerate. -/
theorem classForm_isNondegenerate (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u)
    (nonzero : E.charPoly.coeff 0 ≠ 0) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (form : IsClassForm u L r β Q) (pos : 0 < L) (dvd : (2 * E.order ^ 4).factorial ∣ L) :
    IsNondegenerate β :=
  isNondegenerate_of_factorial_dvd solution nonzero form pos dvd

/-- A class of a recurrence of order `k` has at most `k` roots with multiplicity. So up to order
seven a class is tame unless it is critical with the constant `7`. -/
theorem classForm_sum_natDegree_le (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u)
    (nonzero : E.charPoly.coeff 0 ≠ 0) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (form : IsClassForm u L r β Q) : ∑ i, ((Q i).natDegree + 1) ≤ E.order :=
  sum_natDegree_add_one_le solution nonzero form

/-- The dominant roots of a class of a simple recurrence are simple. -/
theorem classForm_dominantDegree_eq_zero (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) (nonzero : E.charPoly.coeff 0 ≠ 0)
    (separable : (E.charPoly.map (Int.castRingHom ℚ)).Separable) {L r s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (form : IsClassForm u L r β Q) : dominantDegree β Q = 0 :=
  dominantDegree_eq_zero_of_separable solution nonzero form separable

/-- A power sum whose dominant roots are simple is tame. -/
theorem isTameClass_of_dominantDegree_eq_zero {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (degree_eq : dominantDegree β Q = 0) : IsTameClass β Q :=
  (isStableClass_or_isOscillatingClass degree_eq).imp_right .inl

end Theorems
