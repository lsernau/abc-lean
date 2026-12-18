import Definitions.NumberField.Subfield
import Lib.NumberField.Discriminant.SmallField
import Lib.NumberField.Discriminant.Index
import Lib.NumberField.Ideal.Kummer

/-!
# Counts by discriminant and torsion in class groups

This file gives known deductions from a bound for the number of number fields of bounded degree that
are unramified outside `m`. Fields are subfields of a fixed algebraic closure of `ℚ`, and `D` is the
discriminant. Suppose that for all `m > 0` at most `C m ^ ε` fields of degree at most `d` are
unramified outside `m`. This bounds the fields with all prime factors of `D` dividing `m`, and
those with given `|D|`. At most `C X ^ (1 / a + ε)` fields have `|D| ≤ X` and Malle index at least
`a` (`card_le_of_discr_le_of_index`; `a = 1` counts all fields): such a field is unramified outside
some `m` with `m ^ a ∣ D`, so one sums over all `m ≤ X ^ (1 / a)`. Also `#Cl(K)[l] = O(|D| ^ ε)`
(`card_classGroup_torsion_le_rpow`), since a class of order dividing `l` gives a Kummer extension
of `K` that is unramified outside `l D`. The hypothesis is proved in
`New.Corollaries.FieldCount.UnramifiedOutside`, and `Theorems.NumberFields` draws the
conclusions.

Reference: Pierce, Turnage-Butterbaugh, Wood, On a conjecture for l-torsion in class groups, 2019,
Thm 1.7, Cor. 1.8 (l prime, by the Hilbert class field; after Ellenberg, Venkatesh 2005, p. 164);
other counts routine.
-/

open NumberField Module IsDedekindDomain IntermediateField

namespace NumberField

/-- The number fields in the algebraic closure of `ℚ` of degree at most `d` that are unramified
outside (the primes dividing) `m`. -/
def unramifiedOutside (d m : ℕ) : Set NumberSubfield :=
  {K | finrank ℚ K.1 ≤ d ∧ IsUnramifiedOutside ℚ K.1 (primesDividing ℚ m)}

/-- The index of `σ ∈ Gal(ℚ̄/ℚ)` for `K` is `[K : ℚ]` minus the number of orbits of `σ` on the
embeddings of `K`; it is `0` exactly if `σ` fixes them all. If every `σ` has index `0` or at least
`a`, then `K` is unramified outside the largest number whose `a`-th power divides the discriminant
(`Nat.floorRoot`). -/
theorem isUnramifiedOutside_floorRoot {a : ℕ} {K : NumberSubfield}
    (hindex : ∀ σ, K.index σ ≠ 0 → a ≤ K.index σ) :
    IsUnramifiedOutside ℚ K.1 (primesDividing ℚ (a.floorRoot (discr K.1).natAbs)) := by
  -- Let `v` lie above a prime `p` whose `a`-th power does not divide the discriminant. By the index
  -- bound an element `σ` of inertia above `v` has index less than `a`, hence `0`, and so fixes `K`.
  classical
  intro v off
  obtain ⟨O, hO⟩ := v.valuationRing.exists_liesOver (L := AlgebraicClosure ℚ)
  refine v.ramificationIdx_eq_one_of_inertia_fixes hO (IntermediateField.adjoin_univ ..)
    fun x _ ⟨σ, inertial⟩ ↦ ?_
  have dvd : v.p ^ K.index σ ∣ (discr K.1).natAbs :=
    pow_sum_cycleType_sub_one_dvd_discr hO.valuation_p_lt_one inertial
  have zero : K.index σ = 0 := by_contra fun ne ↦
    off (by simpa using Nat.pow_dvd_iff_dvd_floorRoot.1 ((pow_dvd_pow _ (hindex σ ne)).trans dvd))
  exact congr($(Equiv.Perm.sum_cycleType_sub_one_eq_zero.1 zero) K.1.val x)

/-- **Torsion classes give Kummer fields.** Let `K` have degree `d` and discriminant `D`, and let at
most `B` fields of degree at most `d l` be unramified outside `l |D|`. Then at most `B l ^ l` ideal
classes `c` of `K` have `c ^ l = 1`. -/
theorem card_classGroup_torsion_le (K : Type) [Field K] [NumberField K] {l : ℕ} (hl : 0 < l) {B : ℝ}
    (count : (unramifiedOutside (finrank ℚ K * l) (l * (discr K).natAbs)).CardLE B) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤ B * l ^ l := by
  -- Send a class `c` to `K(θ)`, where `θ ^ l = z c` represents `c`. All orders of `z c` are
  -- divisible by `l`, so these fields are among those counted.
  let _ : Algebra K (AlgebraicClosure ℚ) := (IsAlgClosed.lift (R := ℚ)).toAlgebra
  have : IsGalois K (AlgebraicClosure ℚ) := .tower_top_of_isGalois ℚ K _
  obtain ⟨z, hz, dvd_ord, inj⟩ := exists_torsion_classGroup_representatives K hl
  choose θ pow_eq using fun c ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure ℚ) (z c)) hl
  have kummer (c) : ∃ _ : NumberField K⟮θ c⟯, finrank ℚ K⟮θ c⟯ ≤ finrank ℚ K * l ∧
      IsUnramifiedOutside ℚ K⟮θ c⟯ (primesDividing ℚ (l * (discr K).natAbs)) :=
    isUnramifiedOutside_discr.adjoin_of_pow_eq (pow_eq c) hl fun v _ ↦ dvd_ord c v
  let field (c) : NumberSubfield := ⟨K⟮θ c⟯.restrictScalars ℚ, (kummer c).1.to_finiteDimensional⟩
  have fields : (Set.range field).CardLE B :=
    count.mono (Set.range_subset_iff.2 fun c ↦ (kummer c).2) le_rfl
  -- Each of these fields contains the root `θ c'` for at most `l ^ l` classes `c'`, and each
  -- class has its root in its own field.
  have roots (c) : {c' | θ c' ∈ K⟮θ c⟯}.CardLE (l ^ l) :=
    (cardLE_setOf_mem_of_pow_eq _ hl hz pow_eq inj).mono subset_rfl
      (pow_le_pow_right₀ (mod_cast hl) (finrank_adjoin_le_of_pow_eq hl (pow_eq c)))
  rw [← Set.ncard_univ]
  exact (fields.of_cover (S := fun L ↦ {c | θ c ∈ L.1}) (by positivity)
    (Set.forall_mem_range.2 roots) fun c _ ↦ ⟨field c, ⟨c, rfl⟩, mem_adjoin_simple_self K _⟩).2

/-- **The torsion of the class group.** Let `l > 0`, and for all `m > 0` let at most `C m ^ ε`
fields of degree at most `d l` be unramified outside `m`. Then a field of degree at most `d` and
discriminant `D` has at most `l ^ l l ^ ε C |D| ^ ε` ideal classes `c` with `c ^ l = 1`. -/
theorem card_classGroup_torsion_le_rpow {d l : ℕ} (hl : 0 < l) {C ε : ℝ}
    (count : ∀ m : ℕ, 0 < m → (unramifiedOutside (d * l) m).CardLE (C * m ^ ε))
    (K : Type) [Field K] [NumberField K] (degree : finrank ℚ K ≤ d) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤ l ^ l * l ^ ε * C * |(discr K : ℝ)| ^ ε := by
  have m_pos : 0 < l * (discr K).natAbs := mul_pos hl (Int.natAbs_pos.mpr (discr_ne_zero K))
  have le := card_classGroup_torsion_le K hl
    ((count _ m_pos).mono (fun _ hL ↦ ⟨hL.1.trans (by gcongr), hL.2⟩) le_rfl)
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Nat.cast_natAbs,
    Int.cast_abs] at le
  exact le.trans_eq (by ring)

/-! ### Counts of fields

From here on, for all `m > 0` at most `C m ^ ε` fields of degree at most `d` are unramified outside
`m`, and `T` is a finite set of fields. -/

variable {d : ℕ} {C ε : ℝ} {T : Finset NumberSubfield}
  (count : ∀ m : ℕ, 0 < m → (unramifiedOutside d m).CardLE (C * m ^ ε))
include count

/-- At most `C m ^ ε` fields of degree at most `d` have a discriminant all of whose prime factors
divide `m`, as these are unramified outside `m`. -/
theorem card_le_of_prime_dvd_discr {m : ℕ} (hm : 0 < m)
    (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m) :
    T.card ≤ C * m ^ ε := by
  have subset : ↑T ⊆ unramifiedOutside d m := fun K hK ↦ ⟨(hT K hK).1,
    isUnramifiedOutside_discr.mono fun v h ↦ (hT K hK).2 _ v.prime_p (Int.natCast_dvd.2 h)⟩
  simpa using ((count m hm).mono subset le_rfl).2

/-- At most `C D ^ ε` fields of degree at most `d` have discriminant `± D`. -/
theorem card_le_of_natAbs_discr_eq {D : ℕ} (hD : 0 < D)
    (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ (discr K.1).natAbs = D) : T.card ≤ C * D ^ ε :=
  card_le_of_prime_dvd_discr count hD fun K hK ↦
    ⟨(hT K hK).1, fun _ _ dvd ↦ (hT K hK).2 ▸ Int.natCast_dvd.1 dvd⟩

/-- **The weak form of Malle's upper bound.** For `a > 0` and `X ≥ 1` at most `C X ^ (1 / a + ε)`
fields of degree at most `d` have `|D| ≤ X` and every `σ ∈ Gal(ℚ̄/ℚ)` of index `0` or at least
`a`. -/
theorem card_le_of_discr_le_of_index (hε : 0 ≤ ε) {a : ℕ} (ha : 0 < a) {X : ℝ} (hX : 1 ≤ X)
    (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, K.index σ ≠ 0 → a ≤ K.index σ) :
    T.card ≤ C * X ^ (1 / (a : ℝ) + ε) := by
  -- Count the fields that are unramified outside some `m ≤ Y = X ^ (1 / a)`.
  have C_nonneg : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (count 1 one_pos).2
  rw [Real.rpow_add (by positivity), mul_left_comm, ← Set.ncard_coe_finset]
  set Y := X ^ (1 / a : ℝ)
  have Y_le : Y ≤ X := Real.rpow_le_self_of_one_le hX (by simpa using Nat.cast_inv_le_one a)
  have moduli : (Set.Ioc 0 ⌊Y⌋₊).CardLE Y :=
    ⟨Set.finite_Ioc _ _, by simpa [← Finset.coe_Ioc] using Nat.floor_le (by positivity)⟩
  have few (m : ℕ) (hm : m ∈ Set.Ioc 0 ⌊Y⌋₊) : (unramifiedOutside d m).CardLE (C * X ^ ε) :=
    (count m hm.1).mono subset_rfl (by grw [hm.2, Nat.floor_le (by positivity), Y_le])
  refine (moduli.of_cover (by positivity) few fun K hK ↦ ?_).2
  -- The largest number whose `a`-th power divides the discriminant `D` is such an `m`.
  obtain ⟨degree, discr_le, hindex⟩ := hT K hK
  let D := (discr K.1).natAbs
  have D_pos : 0 < D := Int.natAbs_pos.2 (discr_ne_zero K.1)
  have root_le : a.floorRoot D ≤ Y := by
    simp only [Y, one_div]
    rw [Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (mod_cast ha)]
    calc (a.floorRoot D : ℝ) ^ (a : ℝ) ≤ D := mod_cast Nat.le_of_dvd D_pos Nat.floorRoot_pow_dvd
      _ ≤ X := by simpa [D] using discr_le
  exact ⟨a.floorRoot D, ⟨by simp [pos_iff_ne_zero, ha.ne', D_pos.ne'], Nat.le_floor root_le⟩,
    degree, isUnramifiedOutside_floorRoot hindex⟩

/-- The case `a = 1` of Malle's upper bound: at most `C X ^ (1 + ε)` fields of degree at most `d`
have `|D| ≤ X`. -/
theorem card_le_of_discr_le (hε : 0 ≤ ε) {X : ℝ} (hX : 1 ≤ X)
    (hT : ∀ K ∈ T, finrank ℚ K.1 ≤ d ∧ |(discr K.1 : ℝ)| ≤ X) : T.card ≤ C * X ^ (1 + ε) := by
  simpa using card_le_of_discr_le_of_index count hε one_pos hX fun K hK ↦
    ⟨(hT K hK).1, (hT K hK).2, fun _ ↦ Nat.pos_of_ne_zero⟩

end NumberField
