import Lib.NumberField.Discriminant.FieldCounts
import New.Corollaries.FieldCount.RelativeMinimum

/-!
# Few fields of bounded degree are unramified outside `m`

This is the main file of the folder, a consequence of the short tangent theorem.
By Hermite, finitely many number fields of degree at most `d` are unramified outside `m`.
Main result (`cardLE_unramifiedOutside`): for each `ε > 0` there are at most `A m ^ ε`, with `A`
explicit in `d` and `ε`; here `m > 0`.
The set counted is `unramifiedOutside d m`: the subfields of a fixed
algebraic closure of `ℚ`, of degree at most `d`, whose primes that do not divide `m` are unramified.
The last section writes `A` out (`cardLE_unramifiedOutside_explicit`); `Theorems.NumberFields`
deduces counts by discriminant and bounds for torsion in class groups.

Any `K` lies in `K(i)`, which has few subfields and is unramified outside `2 m`; so let `i ∈ K` and
`m ≥ 2`. Minkowski's theorem gives a relative minimum `α` (no nonzero integer of `K` is smaller
at all infinite places) with `|α| < 1` at all infinite places but one, `w₀`. As `|α| ≥ 1` at `w₀`,
an embedding that agrees on `α` with an embedding `φ` of `w₀` is `φ` or its conjugate; these
differ at `i`, so `K = ℚ(i, α)` (`exists_isRelativeMinimum`). The height of `α`
is at most the log root discriminant plus `O(log d)`, and that is at most `log m + 6 d` by Hensel's
bound for the different (`IsUnramifiedOutside.log_rootDiscr_le`). The minimal polynomial of `α` and
the radical of `m` give a rigid point of height `H = O(log m)` (`RelativeMinimum`). Its box and its
number of coordinates do not depend on `m`, so there are `O(exp (ε' H)) = O(m ^ ε)` such
points (`cardLE_rigid`), each from at most `d` numbers `α`. For `σ s`, `tower` and `CardLE` see the
glossary of `RigidPoints`.
-/

open NumberField Module IsDedekindDomain IntermediateField MvPolynomial Growth Size
open UniqueFactorizationMonoid Real Abc.Relative
open scoped Polynomial Nat

namespace FieldCount

variable {σ : GrowthScale} {s n d m : ℕ}

/-- A bound for the loss `velocityLoss n` is a bound for the degree `n`. -/
theorem le_of_velocityLoss_le {b : ℕ} (hb : velocityLoss n ≤ b) : n ≤ b :=
  le_trans (by lia) <| (pow_six_lt_derivativeMinorBound n).le.trans <|
    derivativeMinorBound_le_velocityLoss.trans hb

/-! ### Numbers with a rigid point of derivative minors -/

/-- **Few algebraic numbers give a rigid point of small height.** Attach to an algebraic number the
rational point formed by `m` and the derivative minors of its minimal polynomial
(`derivativeMinorPoint`). Let the term `R = σ s` of a growth scale exceed the constant
`velocityLoss d`, which depends only on `d`, and let `H ≥ 0`. For at most
`tower 4 (σ (s + 27)) * exp (H / R)` numbers of degree at most `d` this point `z` has height at most
`H` and is rigid (`rigidPoints`): it has no first-order deformation `v ≠ 0` that fixes `m`, keeps
the relations of size `R`, has `v / z` integral up to simple poles, and has
`|v l| ≤ |z l| / exp R`. -/
theorem cardLE_setOf_derivativeMinorPoint_mem_rigidPoints (hd : velocityLoss d < σ s) {H : ℝ}
    (hH : 0 ≤ H) : {α : AlgebraicClosure ℚ | (minpoly ℚ α).natDegree ≤ d ∧
      derivativeMinorPoint m d α ∈ rigidPoints (σ s) {(m : ℚ)} (fun _ ↦ σ s) H}.CardLE
      (tower 4 (σ (s + 27)) * exp (H / σ s)) := by
  -- There are at most `x` rigid points, as they have at most `σ s` coordinates.
  let points : Set (Option (genericDerivativeMinors d) → ℚ) :=
    rigidPoints (σ s) {(m : ℚ)} (fun _ ↦ σ s) H
  let x := tower 4 (σ (s + 26)) * exp (H / σ s) * exp (σ (s + 1))
  have card_le : Fintype.card (Option (genericDerivativeMinors d)) ≤ σ s := by
    simpa using!
      card_genericDerivativeMinors_le.trans_lt (derivativeMinorBound_le_velocityLoss.trans_lt hd)
  have box : ∑ _l : Option (genericDerivativeMinors d), (σ s : ℝ) ≤ σ (s + 1) := by
    grw [Finset.sum_const, Finset.card_univ, card_le, nsmul_eq_mul, ← Nat.cast_mul, σ.mul_self_le]
  have few : points.CardLE x :=
    (cardLE_rigid card_le (hg := le_rfl) (he := by simp) hH).mono subset_rfl (by grw [box])
  -- Each point `z` lists the coefficients of a polynomial `μ z`, which has at most `d` roots.
  let μ (z : Option (genericDerivativeMinors d) → ℚ) := Polynomial.ofFn _ (z ∘ some ∘ coeffIndex)
  have roots (z) : ((μ z).rootSet (AlgebraicClosure ℚ)).CardLE d := by
    have degree_le : (μ z).natDegree ≤ d :=
      Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt d.succ_pos _)
    exact ⟨(μ z).rootSet_finite _, mod_cast ((μ z).ncard_rootSet_le _).trans degree_le⟩
  refine (few.of_cover d.cast_nonneg (fun z _ ↦ roots z) ?_).mono subset_rfl (?_ : x * d ≤ _)
  · -- A number is a root of the polynomial of its point, which is its minimal polynomial.
    rintro α ⟨degree_le, rigid⟩
    refine ⟨derivativeMinorPoint m d α, rigid, ?_⟩
    have eq : μ (derivativeMinorPoint m d α) = minpoly ℚ α :=
      (congrArg _ (funext derivativeMinor_coeffIndex)).trans
        (Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le degree_le))
    simp [eq, (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) α)).mem_rootSet]
  · -- The factors that do not depend on `H` cost one level, as `exp n ≤ 2 ^ (2 n)`.
    have d_le : d ≤ σ s := le_of_velocityLoss_le hd.le
    have absorb : d * 2 ^ (2 * σ (s + 1)) * tower 4 (σ (s + 26)) ≤ tower 4 (σ (s + 27)) :=
      σ.mul_tower_le (by small)
    have exp_le : exp (σ (s + 1)) ≤ 2 ^ (2 * σ (s + 1)) := exp_le_two_pow (by simp)
    unfold x
    grw [exp_le, ← absorb]
    exact le_of_eq (by push_cast; ring)

/-! ### Fields -/

/-- **Few fields that contain `i` are unramified outside `m`**; the general count reduces to this
one. Let `m ≥ 2` and `i ^ 2 = -1`. At most `A m ^ ε` fields of degree at most `d` contain `i` and
are unramified outside `m`. Here `ε = 1 / σ s`, where `σ s` is any term of a fast-growing sequence
that is at least the constant `velocityLoss d`, which depends only on `d`. The factor `A` is the
fourfold exponential `tower 4` of a later term. -/
theorem cardLE_unramifiedOutside_containing {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1)
    (hd : velocityLoss d ≤ σ s) (hm : 2 ≤ m) :
    {K ∈ unramifiedOutside d m | i ∈ K.1}.CardLE
      (tower 4 (σ (s + 37)) * (m : ℝ) ^ (1 / σ s : ℝ)) := by
  -- Each field is generated by `i` and a relative minimum `α` of height `O(log m)`. The point of
  -- the radical `M` of `m` and the derivative minors of `α` is rigid, so there are few such
  -- numbers. Count them at a higher level `R`, up to the height `H` with `exp (H / R) = m ^ ε`.
  have m_ne : m ≠ 0 := by omega
  let M := radical m
  let R := σ (s + 10)
  let H := R * (log m / σ s)
  have exp_eq : exp (H / R) = (m : ℝ) ^ (1 / σ s : ℝ) := by
    rw [mul_div_cancel_left₀ _ (σ.cast_pos _).ne', rpow_def_of_pos (by positivity), mul_one_div]
  have loss : velocityLoss d < R := hd.trans_lt (σ.strictMono (by omega))
  have few := cardLE_setOf_derivativeMinorPoint_mem_rigidPoints (m := M) (H := H) loss
    (by positivity)
  rw [exp_eq] at few
  refine (few.image (ℚ⟮i, ·⟯)).of_injOn ?_ Subtype.val_injective.injOn
  rintro K ⟨⟨n_le, unramified⟩, i_mem⟩
  obtain ⟨α, hα, generates, height_le⟩ :=
    exists_isRelativeMinimum (i := (⟨i, i_mem⟩ : K.1)) (Subtype.ext hi)
  -- For the degree `n`, the logarithmic root discriminant is at most `log m + 6 n`, and Minkowski's
  -- theorem adds at most `8 n + 1`.
  have d_le : d ≤ σ s := le_of_velocityLoss_le hd
  have discr_le : logDegreeRootDiscr K.1 ≤ log m + 14 * finrank ℚ K.1 := by
    grw [← truncatedCount_primesDividing_le (K := ℚ) m_ne]
    simpa using unramified.logDegreeRootDiscr_le (finite_setOf_p_dvd m_ne)
  have half_le : 1 / 2 ≤ log m := by
    grw [← hm, Nat.cast_ofNat, ← log_two_gt_d9]
    norm_num
  have α_le : absLogHeight₁ α + 1 ≤ 32 * σ s * log m := by
    grw [height_le, discr_le, n_le, d_le]
    nlinarith [σ.ofNat_le (σ.two_le s)]
  -- Each multiple of `log m` by a constant `c` of low level is at most `H`.
  have mul_le {c : ℝ} (hc : c * σ s ≤ R) : c * log m ≤ R * (log m / σ s) := by
    grw [← hc, mul_assoc, mul_div_cancel₀ _ (σ.cast_pos s).ne']
  have control_le : velocityLoss d * (2 * d + 1 : ℕ) * (absLogHeight₁ α + 1) ≤ H := by
    grw [α_le, ← mul_assoc, mul_le (by small)]
  have M_le : log M ≤ H := by
    grw [show M ≤ m from Nat.radical_le_self_iff.2 m_ne]
    simpa using mul_le (c := 1) (by small)
  have unramified_M : IsUnramifiedOutside ℚ K.1 (primesDividing ℚ M) :=
    unramified.mono fun v ↦ (dvd_radical_iff_of_irreducible v.prime_p m_ne).2
  have rigid : derivativeMinorPoint M d α ∈ rigidPoints R {(M : ℚ)} (fun _ ↦ R) H :=
    derivativeMinorPoint_mem_rigidPoints n_le squarefree_radical unramified_M loss hα M_le
      control_le
  refine ⟨α, ?_, by simpa [Set.image_pair] using congrArg IntermediateField.lift generates⟩
  -- In the algebraic closure `α` has the same minimal polynomial, and so the same point.
  unfold derivativeMinorPoint derivativeMinor
  rw [Set.mem_ofPred_eq, ← minpoly_eq α]
  exact ⟨(minpoly.natDegree_le α).trans n_le, rigid⟩

/-- **Few fields are unramified outside `m`.** For `m > 0`, at most `A m ^ ε` number fields of
degree at most `d` are unramified outside `m`. Here `ε = 1 / σ s` and `A` is the fourfold
exponential `tower 4 (σ (s + 38))`, where `σ s` is any term of a growth scale that is at least
`velocityLoss (2 d) = 2 ^ (2 g)`, for `g = (4 d + 4) ^ (8 d + 8)`. So `ε` is as small as one likes,
and `A` does not depend on `m`. The degree `2 d` bounds that of `K(i)`. For a constant without `σ`
see `cardLE_unramifiedOutside_explicit`. -/
theorem cardLE_unramifiedOutside (hd : velocityLoss (d * 2) ≤ σ s) (hm : 0 < m) :
    (unramifiedOutside d m).CardLE (tower 4 (σ (s + 38)) * (m : ℝ) ^ (1 / σ s : ℝ)) := by
  -- A field `K` is a subfield of `L = K(i)`, which is unramified outside `2 m`.
  -- Count these `L`; each has at most `2 ^ (2 d)` subfields.
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos
  let fields := {L ∈ unramifiedOutside (d * 2) (2 * m) | i ∈ L.1}
  set ε : ℝ := 1 / σ s
  have few : fields.CardLE (tower 4 (σ (s + 37)) * (2 * m : ℕ) ^ ε) :=
    cardLE_unramifiedOutside_containing hi hd (by omega)
  have subfields (L) (hL : L ∈ fields) :
      {K : NumberSubfield | K.1 ≤ L.1}.CardLE (2 ^ (d * 2)) :=
    (L.1.cardLE_Iic.of_injOn (f := Subtype.val) (fun _ ↦ id) Subtype.val_injective.injOn).mono
      subset_rfl (pow_le_pow_right₀ one_le_two hL.1.1)
  have covered : ∀ K ∈ unramifiedOutside d m, ∃ L ∈ fields, K.1 ≤ L.1 := by
    rintro K ⟨degree_K, unramified_K⟩
    obtain ⟨numberField, degree_le, unramified⟩ :=
      unramified_K.adjoin_of_pow_eq (θ := i) (z := -1) (by simpa using hi) two_pos (by simp)
    let L : NumberSubfield := ⟨K.1⟮i⟯.restrictScalars ℚ, numberField.to_finiteDimensional⟩
    have mem : L ∈ fields :=
      ⟨⟨degree_le.trans (by gcongr), unramified⟩, mem_adjoin_simple_self K.1 i⟩
    exact ⟨L, mem, fun x hx ↦ K.1⟮i⟯.algebraMap_mem ⟨x, hx⟩⟩
  refine (few.of_cover (by positivity) subfields covered).mono subset_rfl ?_
  -- The factors `2 ^ (2 d)` and `2 ^ ε ≤ 2` cost one level.
  have degree_le : d * 2 ≤ σ s := le_of_velocityLoss_le hd
  have root_le : (2 : ℝ) ^ ε ≤ 2 :=
    rpow_le_self_of_one_le one_le_two (by simpa [ε] using Nat.cast_inv_le_one _)
  grw [← σ.mul_tower_le (s := s + 37) (x := 2 * 2 ^ (d * 2)) (by small)]
  push_cast
  grw [mul_rpow two_pos.le m.cast_nonneg, root_le]
  exact le_of_eq (by ring)

/-! ### The constant written out -/

/-- For `n, m > 0` at most `A m ^ (1 / n)` number fields of degree at most `d` are unramified
outside `m`, where `A` is the tower of four twos with `(n + 1) ^ 2 ^ (d + 40) ^ 2` on top. -/
theorem cardLE_unramifiedOutside_explicit (d : ℕ) (hn : 0 < n) (m : ℕ) (hm : 0 < m) :
    (unramifiedOutside d m).CardLE
      (tower 4 ((n + 1) ^ 2 ^ (d + 40) ^ 2) * (m : ℝ) ^ (1 / n : ℝ)) := by
  -- Put `a = (d + 1) (d + 79)` and `X = (n + 1) ^ 2 ^ a`, which bounds `n` and
  -- `velocityLoss (2 d)`. On the slowest scale `σ` that starts above `X`, the count has the
  -- exponent `1 / σ 0` and the constant `tower 4 (σ 38)`. Here `σ 38 ≤ X ^ 2 ^ 39 ^ 2`, and
  -- `a + 39 ^ 2 = (d + 40) ^ 2`.
  have base_le : 2 * (d * 2) + 4 ≤ 2 ^ (d / 8 + 5) := by
    have lt : d / 8 < 2 ^ (d / 8) := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have bound_le : 2 * derivativeMinorBound (d * 2) ≤ 2 ^ ((d + 1) * (d + 79)) :=
    calc _ = 2 * (2 * (d * 2) + 4) ^ (4 * (d * 2 + 2)) := by rw [derivativeMinorBound]
      _ ≤ 2 ^ ((d / 8 + 5) * (4 * (d * 2 + 2)) + 1) := by grw [base_le, ← pow_mul, pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith [d.div_mul_le_self 8])
  have exponent_eq : (d + 1) * (d + 79) + (38 + 1) ^ 2 = (d + 40) ^ 2 := by ring
  generalize (d + 1) * (d + 79) = a, (d + 40) ^ 2 = b at bound_le exponent_eq ⊢
  let X := (n + 1) ^ 2 ^ a
  let σ := GrowthScale.slowest.polySameDim X
  have loss_le : velocityLoss (d * 2) ≤ X :=
    (Nat.pow_le_pow_right two_pos bound_le).trans (Nat.pow_le_pow_left (by omega) _)
  have n_lt : n < X := Nat.le_self_pow (by positivity) _
  have start : X ≤ σ 0 := GrowthScale.le_polySameDim ..
  have count : (unramifiedOutside d m).CardLE (tower 4 (σ 38) * (m : ℝ) ^ (1 / σ 0 : ℝ)) :=
    cardLE_unramifiedOutside (loss_le.trans start) hm
  have root_le : (m : ℝ) ^ (1 / σ 0 : ℝ) ≤ m ^ (1 / n : ℝ) := by
    gcongr
    · exact mod_cast hm
    · exact n_lt.le.trans start
  have level_le (s : ℕ) (eq : a + (s + 1) ^ 2 = b) : σ s ≤ (n + 1) ^ 2 ^ b :=
    calc σ s ≤ X ^ GrowthScale.slowest.dim s ^ (s + 1) :=
          GrowthScale.polySameDim_le_pow _ (by omega) s
      _ = X ^ 2 ^ (s + 1) ^ 2 := by rw [GrowthScale.slowest, ← pow_mul (n := s + 1), ← sq]
      _ = (n + 1) ^ 2 ^ b := by rw [← pow_mul, ← pow_add, eq]
  exact count.mono subset_rfl (by grw [level_le 38 exponent_eq, root_le])

/-- For each `ε > 0` there is `A` such that for all `m > 0` at most `A m ^ ε` number fields of
degree at most `d` are unramified outside `m`. -/
theorem exists_cardLE_unramifiedOutside (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ m : ℕ, 0 < m → (unramifiedOutside d m).CardLE (A * m ^ ε) := by
  obtain ⟨g, hg⟩ := exists_nat_one_div_lt hε
  refine ⟨_, fun m hm ↦ (cardLE_unramifiedOutside_explicit d g.succ_pos m hm).mono subset_rfl
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  exact rpow_le_rpow_of_exponent_le (mod_cast hm) (mod_cast hg.le)

/-- The factor `l ^ (l + 1)` that the `l`-torsion of class groups adds to the constant for the
degree `e ≥ l` is absorbed by raising `e` by one. -/
theorem pow_mul_tower_le {l e : ℕ} (hn : 0 < n) (hl : l ≤ e) :
    l ^ (l + 1) * tower 4 ((n + 1) ^ 2 ^ (e + 40) ^ 2) ≤ tower 4 ((n + 1) ^ 2 ^ (e + 41) ^ 2) := by
  -- The factor is at most `2 ^ b`, so it raises the top `y` of the tower by at most `b ≤ y`.
  have factor_le : l * (l + 1) ≤ (e + 40) ^ 2 := by nlinarith
  have lt : (e + 40) ^ 2 + 1 ≤ (e + 41) ^ 2 := by nlinarith
  generalize (e + 40) ^ 2 = b, (e + 41) ^ 2 = c at factor_le lt ⊢
  set y := (n + 1) ^ 2 ^ b
  have b_lt : b < y := b.lt_two_pow_self.trans (Nat.lt_pow_self (by omega))
  have two_le : n + 1 ≤ y := Nat.le_self_pow (by positivity) _
  have top_le : y + b ≤ (n + 1) ^ 2 ^ c :=
    calc y + b ≤ y ^ 2 := by nlinarith
      _ = (n + 1) ^ 2 ^ (b + 1) := by rw [← pow_mul, ← pow_succ]
      _ ≤ _ := by grw [lt]
  calc l ^ (l + 1) * tower 4 y ≤ 2 ^ b * tower 4 y := by grw [Nat.pow_le_two_pow_mul, factor_le]
    _ ≤ tower 4 (y + b) := two_pow_mul_tower_le 3 b y
    _ ≤ _ := tower_mono le_rfl top_le

end FieldCount
