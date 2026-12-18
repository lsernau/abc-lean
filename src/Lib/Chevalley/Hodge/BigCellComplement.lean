import Lib.Chevalley.Group.CocharacterConjugacy
import Lib.Chevalley.RootSystem.CartanIntegers
import Lib.Polynomial.Homogeneous.Basic
import Lib.Polynomial.Multivariate.TotalDegree

/-!
# The complement of the big cell

This file describes the complement of the big cell in a flag variety `G / P`, for counting points
over a finite field. Here `P` is the parabolic subgroup of a minuscule cocharacter `μ` of a
Chevalley group, over a field `K` of *large characteristic* (zero, or above a bound depending on the
group). The *big cell* consists of the flags `exp Y P`, for `Y` in the part `𝔤₋₁ = K ^ d` of degree
`-1` of the Lie algebra. These are the `g P` for which the minor of `g⁻¹` on `𝔤₋₁`
(`hasseInvariant`) is nonzero (`mk_mem_flagCell_iff`).

For `X` in `𝔤₁`, the minor of `g⁻¹ exp X` is a nonzero polynomial of degree at most `2 n d`
(`exists_hasseInvariant_mul_translation_eq_eval`). Over a finite field it has few zeros, so each
flag lies in most of the translates of the big cell by the `exp X`, and the big cell is most of the
flag variety (`ncard_flags_lt`).
If `g` is not in the opposite parabolic subgroup, each point of the big cell has a coordinate line
through it that leaves the translate of the big cell by `g`, so the two cells differ in many points
(`pow_le_mul_ncard_flagCell_diff`). With `K = 𝔽_p`, both counts are carried over to the
neighbours of a vertex of the Bruhat–Tits building in `Building.Neighbour`.
-/

open Matrix

namespace MinusculeChevalleyLattice

open ChevalleyLattice

variable {n d : ℕ} {H : MinusculeChevalleyLattice n d}

section Ring

variable {R : Type} [CommRing R] {g : GL (Fin n) R} (good : H.IsLargeCharacteristic R)
include good

/-- Over a ring of large characteristic, an automorphism `g` whose minor on `𝔤₋₁` is a unit is a
product `exp (X) q`, with `X` in `𝔤₁` and `q` in the opposite parabolic subgroup. -/
theorem exists_opposite_translation_mul_eq (hg : g ∈ H.autGroup R)
    (unit : IsUnit (H.hasseInvariant g.1)) :
    ∃ X, ∃ q ∈ H.parabolic R (-H.μ), H.opposite.translation X * q = g := by
  -- Some `g exp Z` lies in `P`, so it is `exp (X) m` with `m` in the Levi subgroup.
  obtain ⟨Z, filtered⟩ := (exists_mul_translation_mem_filtered_iff good hg).2 unit
  obtain ⟨X, m, levi, eq : H.opposite.translation X * m = g * H.translation Z⟩ :=
    H.opposite.exists_translation_mul_eq good (by simpa)
  exact ⟨X, m * (H.translation Z)⁻¹,
    mul_mem (levi_le_parabolic levi) (inv_mem translation_mem_parabolic_neg),
    by simp [← mul_assoc, eq]⟩

/-- Over a local ring of large characteristic with an infinite residue field, let `g` preserve the
conjugacy class of `μ`. Then some translate `g exp X`, with `X` in `𝔤₁`, has a unit as its Hasse
invariant. -/
theorem exists_isUnit_hasseInvariant_mul_translation [IsLocalRing R]
    [Infinite (IsLocalRing.ResidueField R)] (hg : g ∈ H.conjClassStabilizer R) :
    ∃ X, IsUnit (H.hasseInvariant (g * H.opposite.translation X).1) := by
  -- Write `g⁻¹ = e m`, with `e` elementary and `m` in the Levi subgroup. Some `x exp X` and
  -- `x e exp X'` lie in the opposite parabolic subgroup. So does their quotient `q`.
  obtain ⟨e, elementary, m, levi, eq⟩ := exists_elementaryGroup_mul_levi_eq good (inv_mem hg)
  obtain ⟨x, -, ⟨X, first⟩, X', second⟩ :=
    H.opposite.exists_mul_translation_mem_filtered_and good (Λ := ⊤) (by simpa using elementary)
  let q := (x * e * H.opposite.translation X')⁻¹ * (x * H.opposite.translation X)
  have lower : q ∈ H.parabolic R (-H.μ) := mul_mem (inv_mem second) first
  -- The translate `g exp X` is the product of `m⁻¹ exp X'`, which lies in `P`, and `q`.
  have upper : m⁻¹ * H.opposite.translation X' ∈ H.parabolic R H.μ :=
    mul_mem (levi_le_parabolic (inv_mem levi)) opposite_translation_mem
  have product : g * H.opposite.translation X = m⁻¹ * H.opposite.translation X' * q := by
    simp [q, inv_eq_iff_eq_inv.1 eq.symm, mul_assoc]
  use X
  rw [product, Units.val_mul, isUnit_hasseInvariant_mul_iff lower]
  exact isUnit_hasseInvariant_of_mem_triangularMod bot_le upper.2

end Ring

variable {K : Type} [Field K] {g : GL (Fin n) K} (good : H.IsLargeCharacteristic K)
include good

/-- Let `g⁻¹ c` be an automorphism of `𝔤`. The flag `g P` lies in the translate of the big cell by
`c` if and only if the minor of `g⁻¹ c` on `𝔤₋₁` is nonzero. -/
theorem mk_mem_flagCell_iff {c} (aut : g⁻¹ * c ∈ H.autGroup K) :
    ↑g ∈ H.flagCell c ↔ H.hasseInvariant (g⁻¹ * c).1 ≠ 0 := by
  -- Both say that some `g⁻¹ c exp Z` lies in `P`.
  rw [← isUnit_iff_ne_zero, ← exists_mul_translation_mem_filtered_iff good aut]
  refine exists_congr fun Z ↦ ?_
  rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
  exact (and_iff_right (mul_mem aut translation_mem_parabolic_neg.1)).symm

section Polynomial

open MvPolynomial

/-- The entries of `exp X` have degree at most `2 n` in the coordinates of the tangent vector
`X`. -/
theorem totalDegree_translation_le (i j) :
    ((H.translation (X : _ → MvPolynomial (Fin d) K)).1 i j).totalDegree ≤ 2 * n := by
  -- The entries of `D = ad X` are linear forms, and `exp X` is the sum of the `D ^ k / k!` for
  -- `k < 2 n`.
  set D := H.ad (MvPolynomial (Fin d) K) (H.tangentVector X) with D_eq
  have linear (i j) : (D i j).IsHomogeneous 1 := by
    rw [← mem_homogeneousSubmodule, D_eq, LieLattice.ad_apply]
    refine sum_mem fun k _ ↦ ?_
    rw [mul_comm, ← zsmul_eq_mul]
    exact zsmul_mem (tangentVector_apply_mem (fun _ ↦ isHomogeneous_X ..) k) _
  have power (k : ℕ) : ((D ^ k) i j).totalDegree ≤ k :=
    (isHomogeneous_pow_apply linear ..).totalDegree_le
  have unit := good.isUnit_factorial_two_mul
  rw [translation, H.val_expAdUnit (by simpa using unit.map C) ad_tangentVector_pow,
    Polynomial.aeval_truncatedExp, Matrix.sum_apply]
  refine totalDegree_finsetSum_le fun k hk ↦ ?_
  have le := (Finset.mem_range.1 hk).le
  grw [← map_natCast C, ← (unit.natCast_factorial_of_le le).map_ringInverse, Matrix.smul_apply,
    smul_eq_mul, totalDegree_mul, totalDegree_C, power, le, zero_add]

/-- If `g` preserves the conjugacy class of `μ`, the Hasse invariant of `g exp Y` is a nonzero
polynomial of degree at most `2 n d` in the coordinates of the vector `Y` of `𝔤₁`. -/
theorem exists_hasseInvariant_mul_translation_eq_eval (hg : g ∈ H.conjClassStabilizer K) :
    ∃ F : MvPolynomial (Fin d) K, F ≠ 0 ∧ F.totalDegree ≤ 2 * n * d ∧
      ∀ Y, H.hasseInvariant (g * H.opposite.translation Y).1 = eval Y F := by
  let F : MvPolynomial (Fin d) K := H.hasseInvariant (g.map C * H.opposite.translation X).1
  have value {B : Type} [CommRing B] (f : MvPolynomial (Fin d) K →+* B) :
      f F = H.hasseInvariant (g.map (f.comp C) * H.opposite.translation (f ∘ X)).1 := by
    rw [← map_hasseInvariant, ← H.opposite.map_translation (good.map C)]
    exact congrArg _ Matrix.map_mul
  refine ⟨F, ?_, ?_, fun Y ↦ by simp [value, Function.comp_def]⟩
  · -- It has a nonzero value over an algebraic closure `Ω`.
    let Ω := AlgebraicClosure K
    let f := algebraMap K Ω
    have : Infinite (IsLocalRing.ResidueField Ω) :=
      .of_injective _ (IsLocalRing.residue Ω).injective
    obtain ⟨Z, unit⟩ :=
      exists_isUnit_hasseInvariant_mul_translation (good.map f) (map_mem_classStabilizer f hg)
    refine ne_zero_of_map (f := eval₂Hom f Z) ?_
    simpa [value, Function.comp_def, -coe_eval₂Hom] using! unit.ne_zero
  · -- It is a minor of size `d` of a matrix whose entries have degree at most `2 n`.
    have entry (i j) : ((g.map C * H.opposite.translation X).1 i j).totalDegree ≤ 2 * n :=
      totalDegree_finsetSum_le fun k _ ↦
        (totalDegree_mul ..).trans (by simpa using H.opposite.totalDegree_translation_le good k j)
    simpa using! totalDegree_det_le (A := H.tangentBlock _) fun _ _ ↦ entry _ _

open Finset Classical in
/-- Let `K` be finite of large characteristic, and let `g` preserve the conjugacy class of `μ`. The
flag `g P` lies in more than half of the translates of the big cell by the `exp X`, for `X` in
`𝔤₁`. -/
theorem lt_card_mem_flagCell [Fintype K] (hg : g ∈ H.conjClassStabilizer K) :
    (Fintype.card K ^ d / 2 : ℚ) < #{X : _ → K | ↑g ∈ H.flagCell (H.opposite.translation X)} := by
  -- The Hasse invariant of `g⁻¹ exp X` is a polynomial `F` in `X`, with few zeros by the lemma of
  -- Schwartz and Zippel: its degree is less than half the number `q` of elements of `K`, as `q`
  -- exceeds the characteristic bound.
  obtain ⟨F, ne, degree_le, value⟩ :=
    exists_hasseInvariant_mul_translation_eq_eval good (inv_mem hg)
  have mem (X) : ↑g ∈ H.flagCell (H.opposite.translation X) ↔ eval X F ≠ 0 := by
    rw [mk_mem_flagCell_iff good (mul_mem (inv_mem hg.1) opposite_translation_mem.1), value]
  set q := Fintype.card K
  have pos : (0 : ℚ) < q := mod_cast Fintype.card_pos
  have zeros : (#{Y | eval Y F = 0} / q ^ d : ℚ) ≤ F.totalDegree / q := by
    simpa [← NNRat.coe_le_coe] using schwartz_zippel_totalDegree ne univ
  have large : H.characteristicBound < q := lt_of_not_ge fun le ↦ by
    simpa [q] using good.isUnit_intCast (m := q) (by simp [q]) le
  have degree : (F.totalDegree / q : ℚ) < 1 / 2 := by
    rw [div_lt_div_iff₀ pos two_pos]
    norm_cast
    have square : n * (2 * d) ≤ n ^ 4 := by
      grw [H.two_mul_dim_tangent_le_dim, ← sq, Nat.le_self_pow two_ne_zero (n ^ 2), ← pow_mul]
    grind [characteristicBound]
  have total : (#{Y | eval Y F = 0} + #{Y | eval Y F ≠ 0} : ℚ) = q ^ d :=
    mod_cast (card_filter_add_card_filter_not _).trans (by simp [q])
  have few : (#{Y | eval Y F = 0} : ℚ) < 1 / 2 * q ^ d :=
    (div_lt_iff₀ (pow_pos pos d)).1 (zeros.trans_lt degree)
  simp only [mem]
  linarith

end Polynomial

open Finset in
/-- **The big cell is most of the flag variety.** Over a finite field of large characteristic with
`q` elements there are fewer than `2 q ^ d` flags `g P`, where `g` preserves the conjugacy class of
`μ`. -/
theorem ncard_flags_lt [Fintype K] :
    (QuotientGroup.mk '' H.conjClassStabilizer K : Set (H.Flag K)).ncard <
      2 * Fintype.card K ^ d := by
  -- Each flag lies in more than half of the translates `C X` of the big cell by the `exp X`, for
  -- `X` of degree one.
  classical
  set q := Fintype.card K
  let C (X : Fin d → K) := H.flagCell (H.opposite.translation X)
  obtain ⟨s, hs⟩ :=
    (QuotientGroup.mk '' H.conjClassStabilizer K : Set (H.Flag K)).toFinite.exists_finset_coe
  have many (y) (hy : y ∈ s) : (q ^ d / 2 : ℚ) < #{X | y ∈ C X} := by
    obtain ⟨g, hg, rfl⟩ := hs.le hy
    exact lt_card_mem_flagCell good hg
  -- There are `q ^ d` translates, of `q ^ d` points. Count the pairs of a translate and a flag in
  -- it.
  have cell (X) : #{y ∈ s | y ∈ C X} ≤ q ^ d := by
    grw [card_le_card (t := (C X).toFinset) (by simp [subset_iff]), Set.toFinset_card,
      Fintype.card_range_le]
    simp [q]
  have pairs : #s * (q ^ d / 2 : ℚ) < q ^ d * q ^ d := by
    simpa [q] using card_nsmul_lt_card_nsmul_of_lt_of_le (t := univ) (· ∈ C ·)
      ⟨_, hs.ge ⟨1, one_mem _, rfl⟩⟩ many (n := (q ^ d : ℚ)) fun X _ ↦ mod_cast cell X
  rw [← hs, Set.ncard_coe_finset]
  qify
  exact lt_of_mul_lt_mul_right (a := (q ^ d : ℚ)) (by linarith) (by positivity)

/-- Let the automorphism `g` lie outside the parabolic subgroup of `-μ`. There is a multiple `Y` of
a single root vector in `𝔤₋₁` such that the minor of `exp (-ad Y) g` on `𝔤₋₁` (its Hasse invariant)
is zero. -/
theorem exists_hasseInvariant_inv_translation_mul_eq_zero (hg : g ∈ H.autGroup K)
    (notMem : g ∉ H.parabolic K (-H.μ)) :
    ∃ j t, H.hasseInvariant ((H.translation (Pi.single j t))⁻¹ * g).1 = 0 := by
  by_cases outside : H.hasseInvariant g.1 = 0
  · -- Take `Y = 0`. There is a coordinate, since the empty determinant is one.
    obtain ⟨j⟩ : Nonempty (Fin d) :=
      not_isEmpty_iff.1 fun _ ↦ one_ne_zero (det_isEmpty.symm.trans outside)
    exact ⟨j, 0, by simpa⟩
  -- Otherwise `g = exp (X) q`, with `q` in the opposite parabolic subgroup and `X ≠ 0`.
  obtain ⟨X, q, hq, rfl⟩ := exists_opposite_translation_mul_eq good hg (Ne.isUnit outside)
  have ne : X ≠ 0 := fun zero ↦ notMem (by simpa [zero])
  -- Let `x` be the part of `X` at a longest root `i` that occurs, and `x, y` an `sl₂`-pair for it.
  let r := H.opposite.tangentRoot
  obtain ⟨a, occurs : X a ≠ 0, longest⟩ := Set.exists_min_image {a | X a ≠ 0}
    (fun a ↦ H.form (H.coroot (r a)) (H.coroot (r a))) (Set.toFinite _) (Function.ne_iff.1 ne)
  set i := r a
  have one : H.degree H.μ i = 1 := degree_opposite_tangentRoot a
  have root : H.wt i ≠ 0 := wt_ne_zero_of_degree_eq_one one
  obtain ⟨j, j_eq : H.tangentRoot j = H.oppositeRoot i⟩ :=
    mem_range_tangentRoot.2 (by rw [degree_oppositeRoot, one])
  let x : Fin n → K := Pi.single i (X a)
  let y : Fin n → K := Pi.single (H.oppositeRoot i) (X a)⁻¹
  -- The lift `s` of the reflection in `i` takes the filtration of the reflection `η` of `μ` to the
  -- filtration of `μ`.
  let s := H.expAdUnit x * H.expAdUnit (-y) * H.expAdUnit x
  let η := H.reflection i H.μ
  have maps : H.MapsFiltration η H.μ s := reflection_reflection H.μ ▸
    (good.induces_reflection root (mul_inv_cancel₀ occurs)).mapsFiltration η
  -- The rest `X'` of `X` does not lower the degree for `η`, which is one at the tangent vector `y`.
  let X' := X - Pi.single a (X a)
  have rest (k) (ne : H.opposite.tangentVector X' k ≠ 0) : 0 ≤ H.degree η k := by
    obtain ⟨b, rfl⟩ := mem_range_tangentRoot.2
      (Not.imp_symm (H.opposite.tangentVector_mem_tangent k) ne)
    obtain ⟨other, occurs'⟩ : b ≠ a ∧ X b ≠ 0 := by by_cases b = a <;> simp_all [X']
    rw [degree_reflection, one, degree_opposite_tangentRoot, mul_one, sub_nonneg]
    exact degree_coroot_le_one (r.injective.ne other) (longest b occurs')
  have parabolic : H.opposite.translation X' ∈ H.parabolic K η := elementaryGroup_le_parabolic <|
    H.expAdUnit_mem_elementaryGroup fun k ↦ not_imp_comm.1 (rest k)
  have high : H.degree η (H.tangentRoot j) = 1 := by
    rw [j_eq, degree_oppositeRoot, degree_reflection_self, one, neg_neg]
  -- So a column of the block of `s exp X'` vanishes.
  have zero : H.hasseInvariant (s * H.opposite.translation X').1 = 0 :=
    det_eq_zero_of_column_eq_zero j fun b ↦ maps.mul parabolic.2 _ _ (by simp [high])
  -- Up to a factor in `P` this is `exp (-y) exp X`.
  have product : (H.translation (Pi.single j (X a)⁻¹))⁻¹ * H.opposite.translation X =
      (H.opposite.translation (Pi.single a (X a)))⁻¹ * (s * H.opposite.translation X') := by
    rw [← H.opposite.inv_translation_mul_translation good]
    simp [translation, tangentVector_single, j_eq, s, x, y, i, r, H.expAdUnit_neg, mul_assoc]
  refine ⟨j, (X a)⁻¹, ?_⟩
  rw [← mul_assoc, Units.val_mul, hasseInvariant_mul_right hq, product, Units.val_mul,
    hasseInvariant_mul_left (inv_mem opposite_translation_mem).2, zero, mul_zero, zero_mul]

/-- **Two big cells differ in many points.** Let `K` have `q` elements and large characteristic, and
let the automorphism `g` lie outside the parabolic subgroup of `-μ`. Then at least `q ^ d / (n q)`
points of the big cell lie outside its translate by `g`. -/
theorem pow_le_mul_ncard_flagCell_diff [Finite K] (hg : g ∈ H.autGroup K)
    (notMem : g ∉ H.parabolic K (-H.μ)) :
    Nat.card K ^ d ≤ n * Nat.card K * (H.flagCell 1 \ H.flagCell g).ncard := by
  -- Through each point `exp (Y) P` of the cell some coordinate line leaves the translate, as
  -- `exp (-Y) g` lies outside the opposite parabolic subgroup too.
  let D := H.flagCell 1 \ H.flagCell g
  have lower (Y : Fin d → K) : (H.translation Y)⁻¹ ∈ H.parabolic K (-H.μ) :=
    inv_mem translation_mem_parabolic_neg
  have line (Y : Fin d → K) : ∃ j t, ↑(1 * H.translation (Y + Pi.single j t)) ∈ D := by
    obtain ⟨j, t, zero⟩ := exists_hasseInvariant_inv_translation_mul_eq_zero good
      (mul_mem (lower Y).1 hg) (mt (mul_mem_cancel_left (lower Y)).1 notMem)
    refine ⟨j, t, ⟨_, rfl⟩, ?_⟩
    rw [one_mul, mk_mem_flagCell_iff good (mul_mem (lower _).1 hg), not_not]
    simpa [translation_add good, mul_assoc] using zero
  -- The direction, the step and the new flag determine `Y`, and there are `d ≤ n` directions.
  choose j t leaves using line
  have injective : Function.Injective fun Y ↦ (j Y, t Y, (⟨_, leaves Y⟩ : D)) := fun Y Y' eq ↦ by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at eq
    obtain ⟨direction, step, flag⟩ := eq
    have shifted := mk_mul_translation_injective good 1 flag
    rwa [direction, step, add_left_inj] at shifted
  grw [← show d ≤ n by linarith [H.two_mul_dim_tangent_le_dim]]
  simpa [mul_assoc, Nat.card_fun] using Nat.card_le_card_of_injective _ injective

end MinusculeChevalleyLattice
