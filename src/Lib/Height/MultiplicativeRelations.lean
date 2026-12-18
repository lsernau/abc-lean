import Lib.Height.Lehmer
import Lib.GeometryOfNumbers.SmallKernel
import Lib.Group.AddChar

/-!
# Multiplicative relations among algebraic numbers

This file shows that the multiplicative relations among algebraic numbers of bounded degree and
height are spanned over `ℚ` by relations with bounded exponents. A *relation* among nonzero numbers
`x j` is an integer vector `c` with `∏ x j ^ c j = 1`. Bounds refer to a scale `σ` (`GrowthScale`):
`σ s` bounds degrees, heights and exponents, `σ.dim s` bounds numbers of variables, and both grow
with the level `s`.

The result is `NumberField.dotProduct_eq_zero_of_small_relations`. If an integer vector is near a
rational multiple of a relation, its monomial has a height below the gap of `Lib.Height.Lehmer`, so
it is a root of unity of bounded order. This is the hypothesis of Masser's lemma. It follows that
the least torsion coset of `𝔾_m^κ` through a point is small
(`NumberField.exists_least_torsion_coset`). `Lib.Recurrence.Orbit` and
`New.Mixed.Heights.PeriodBound` use these results.

Reference: Vaaler, *Heights on groups and small multiplicative dependencies*, arXiv 1211.5066, Thm
3; Loher, Masser, 2004, Cor. 3.2; Masser, 1988; Loxton, van der Poorten, *Multiplicative dependence
in number fields*, 1983.
-/

open Module

variable {κ : Type} [Fintype κ] {k : IntermediateField ℚ ℂ} [NumberField k] {σ : GrowthScale}
  {s : ℕ} (card_le : Fintype.card κ ≤ σ.dim s) (degree_le : finrank ℚ k ≤ σ s)
include card_le degree_le

/-- **Small multiplicative relations span all relations** (Masser). Let `x j` be nonzero elements of
a number field `k ⊆ ℂ`. Let the term `σ s` of a fast-growing sequence (`GrowthScale`) bound their
heights and `[k : ℚ]`, and let the term `σ.dim s` of its slower companion bound their number. Then
the relations `∏ x j ^ c j = 1` with exponents at most the later term `σ (s + 11)` span all
relations over `ℚ`: a vector `w` over a field of characteristic zero that is orthogonal to each of
them is orthogonal to every relation. The offset `11` is not sharp. -/
theorem NumberField.dotProduct_eq_zero_of_small_relations {F : Type} [Field F] [CharZero F]
    {x : κ → ℂ} {w : κ → F} (mem : ∀ j, x j ∈ k) (ne : ∀ j, x j ≠ 0)
    (height_le : ∀ j, absLogHeight₁ (x j) ≤ σ s)
    (zero : ∀ c : κ → ℤ, ∏ j, x j ^ c j = 1 → (∀ j, (c j).natAbs ≤ σ (s + 11)) → (↑) ∘ c ⬝ᵥ w = 0)
    {a : κ → ℤ} (ha : ∏ j, x j ^ a j = 1) : (↑) ∘ a ⬝ᵥ w = 0 := by
  -- Write the products as integer combinations of the `w j`, and work in the field `k`.
  simp only [dotProduct, Function.comp_apply, ← zsmul_eq_mul] at zero ⊢
  lift x to κ → k using mem
  simp only [absLogHeight₁_map, ← k.algebraMap_apply, ← map_zpow₀, ← map_prod, map_ne_zero,
    FaithfulSMul.algebraMap_eq_one_iff] at height_le ne zero ha
  -- The relations form the kernel of a character. Let `N c - d` be a relation, with `d` much
  -- smaller than `N`. By Masser's lemma it suffices that the monomial `ζ` of `c` is a root of unity
  -- of small order.
  have (j : κ) : NeZero (x j) := ⟨ne j⟩
  let monomial := AddChar.laurentMonomial x
  refine monomial.toAddMonoidHom.ker.sum_smul_eq_zero_of_small_relations (s := s + 7) (by small)
    (fun c d N pos (mem : monomial (N • c - d) = 1) (d_le : ∀ j, (|d j| : ℝ) ≤ N / σ (s + 7)) ↦ ?_)
    zero ha
  let ζ := monomial c
  have power : ζ ^ N = ∏ j, x j ^ d j :=
    eq_of_div_eq_one (by rwa [monomial.map_sub_eq_div, monomial.map_nsmul_eq_pow] at mem)
  -- So `ζ` lies below the height gap.
  have mul_le := calc N * absLogHeight₁ ζ
    _ ≤ ∑ j, absLogHeight₁ (x j ^ d j) := by grw [← absLogHeight₁_pow, power, absLogHeight₁_prod_le]
    _ ≤ ∑ _j : κ, (N / σ (s + 7) : ℝ) * σ s := by grw [(absLogHeight₁_zpow ..).le, height_le, d_le]
    _ = N * (Fintype.card κ * σ s / σ (s + 7)) := by simp [field]
  have tiny : 2 ^ 16 * finrank ℚ k ^ 3 * absLogHeight₁ ζ < 1 := by
    grw [le_of_mul_le_mul_left mul_le (by positivity), ← mul_div_assoc, div_lt_one (σ.cast_pos _),
      mul_assoc]
    exact mod_cast by small
  have ζ_ne : ζ ≠ 0 := (monomial.val_isUnit c).ne_zero
  have torsion : IsOfFinOrder ζ :=
    by_contra fun infinite ↦ tiny.not_ge (one_le_mul_absLogHeight₁ ζ_ne infinite)
  exact ⟨orderOf ζ, ⟨torsion.orderOf_pos, (orderOf_le_two_mul_finrank_sq _).trans (by small)⟩,
    (monomial.map_nsmul_eq_pow ..).trans (pow_orderOf_eq_one ζ)⟩

open Complex Matrix Real in
/-- **The least torsion coset through a point of a torus has small complexity.** Let the numbers
`exp (2 π i z j)`, at most `σ.dim s` in number, lie in a number field, and let `σ s` bound their
heights and the degree of the field. Then a multiple `t z` lies in `L_ℂ + ℤ^κ` for a rational
subspace `L`, the Lie algebra of a subtorus of `𝔾_m^κ`, and `σ (s + 19)` bounds `t ≥ 1` and integer
generators of `L` (`IsTorsionCosetThrough`). If `z` lies in `U_ℂ + ℚ^κ`, so that a torsion coset of
the subtorus of `U` holds the point, then `L ≤ U`. -/
theorem NumberField.exists_least_torsion_coset {z : κ → ℂ} (mem : ∀ j, cexp (2 * π * I * z j) ∈ k)
    (height_le : ∀ j, absLogHeight₁ (cexp (2 * π * I * z j)) ≤ σ s) :
    ∃ L : Submodule ℚ (κ → ℚ), L.IsTorsionCosetThrough z (σ (s + 19)) ∧
      ∀ (U : Submodule ℚ (κ → ℚ)) (m : κ → ℚ), z - (↑) ∘ m ∈ U.complexSpan → L ≤ U := by
  -- The multiplicative relations are the integer forms with an integer value at `z`.
  let x (i) := cexp (2 * π * I * z i)
  have relation_iff (c : κ → ℤ) : ∏ i, x i ^ c i = 1 ↔ ∃ n : ℤ, n = (↑) ∘ c ⬝ᵥ z := by
    have monomial : ∏ i, x i ^ c i = cexp ((↑) ∘ c ⬝ᵥ z * (2 * π * I)) := by
      rw [mul_comm]
      simp [x, ← exp_int_mul, ← Complex.exp_sum, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [monomial, Complex.exp_eq_one_iff]
    simp [eq_comm]
  -- The small ones are the rows of a matrix `A`, whose kernel `L` is small.
  let S := {c : κ → ℤ | ∏ i, x i ^ c i = 1 ∧ ∀ i, (c i).natAbs ≤ σ (s + 11)}
  let A : Matrix S κ ℤ := of (·.1)
  let L := (A.map ((↑) : ℤ → ℚ)).mulVecLin.ker
  have coset : L.IsTorsionCosetThrough z (σ (s + 11 + 8)) :=
    Submodule.isTorsionCosetThrough_ker (by small) (fun ⟨_, _, le⟩ ↦ le)
      fun ⟨c, relation, _⟩ ↦ (relation_iff c).1 relation
  -- An integer equation `c` of `U` has a rational value at `z`, so a multiple of it is a relation.
  refine ⟨L, coset, fun U m near w hw ↦ by_contra fun not_mem ↦ ?_⟩
  obtain ⟨c, c_ne, zero⟩ := Submodule.exists_int_dotProduct_ne_zero not_mem
  obtain ⟨r, value⟩ : ∃ r : ℚ, (↑) ∘ c ⬝ᵥ z = r := ⟨(↑) ∘ c ⬝ᵥ m, by
    simpa [dotProduct, Rat.smul_def, mul_sub, sub_eq_zero] using
      Submodule.mem_piBaseChange_iff_forall_sum_smul_eq_zero.1 near _ zero⟩
  have relation : ∏ i, x i ^ (r.den • c) i = 1 := (relation_iff _).2 ⟨r.num, by
    simpa [dotProduct, Finset.mul_sum, mul_assoc, Rat.cast_def, mul_div_cancel₀]
      using congr(r.den * $value).symm⟩
  -- But all relations vanish on `L`, since the small ones do.
  have all : (↑) ∘ (r.den • c) ⬝ᵥ w = 0 :=
    dotProduct_eq_zero_of_small_relations card_le degree_le mem (by simp) height_le
      (fun c relation c_le ↦ congrFun hw ⟨c, relation, c_le⟩) relation
  exact c_ne (by simpa [dotProduct, mul_assoc, ← Finset.mul_sum] using all)
