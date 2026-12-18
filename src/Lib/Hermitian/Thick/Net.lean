import Lib.Hermitian.Automorphism.RationalGroup
import Lib.Hermitian.SpecialPoint.Basic
import Lib.Hermitian.Thick.Schwarz
import Lib.Hermitian.Thick.ShortBasis
import Lib.Lie.Lattice.Basic

/-!
# Finite nets in the thick part of an arithmetic quotient

This file proves a quantitative form of Mahler's compactness theorem for a hermitian symmetric
domain with Lie algebra `ℤⁿ` and an arithmetic group `Γ`. Bounds are taken from a scale `τ`, where a
step in `s` allows raising `τ s` to the power `τ.dim s`. A point is thick if every nonzero integral
vector has squared Hodge norm at least `1 / τ s` there. Two points are within `κ` if their Hodge
norms agree up to the factor `κ`. A slice is the intersection of the domain with `y + U ⊗ ℝ`, for a
rational subalgebra `U` normalised by `y`.

Modulo `Γ`, the thick points of a slice that is defined by integral data of bounded size
(`IsSmallSlice`) lie within `τ (s + 10)` of at most `τ (s + 20) [D.aut : Γ]` of them
(`IsSmallSlice.exists_net`). Indeed a thick point has a short basis, one that is orthonormal up to a
bounded factor. In such bases the bracket has bounded coefficients, so they fall into a bounded
number of classes modulo `Γ`, and points with a common short basis are at bounded distance. The
*marks* of a slice are small matrices that commute with `U` (`IsMarkedSlice`). They have small
entries in a short basis, and a rational automorphism that commutes with them keeps the slice. The
nets serve to bound dimensions of spaces of automorphic forms.

Reference: Mahler, On lattice points in n-dimensional star bodies I, 1946, Theorem 2; Borel,
Harish-Chandra, 1962. For related quantitative results see Daw, Orr, Quantitative reduction theory
and unlikely intersections, 2019, Theorems 1.1 and 1.2.
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {s : ℕ} {y : Fin n → ℝ}
  {U : Submodule ℚ (Fin n → ℚ)}

/-- Matrices of bounded height are few. Let the size `n` be at most `τ.dim s`, the bound for
exponents of the growth scale `τ` at the step `s`. One set `T` of at most `τ (s + 5)` matrices
contains `P⁻¹ M P` whenever `τ s` bounds the denominator of `M` and the entries of its numerator in
the lattice basis `P`. -/
theorem _root_.Matrix.exists_finset_forall_conj_mem (dim_le : n ≤ τ.dim s) :
    ∃ T : Finset (Matrix (Fin n) (Fin n) ℚ), T.card ≤ τ (s + 5) ∧
      ∀ {M : Matrix _ _ ℚ} {P : GL _ ℤ}, M.den ≤ τ s →
        (∀ i j, ((P⁻¹.1 * M.num * P.1) i j).natAbs ≤ τ s) → P.toRat⁻¹.1 * M * P.toRat.1 ∈ T := by
  obtain ⟨T, card_T, mem_T⟩ :=
    Matrix.exists_finset_card_le_forall_mem_of_natAbs_le (σ := τ) (s := s) (ι := Fin n) (by simpa)
  refine ⟨(Finset.Ioc 0 (τ s)).image₂ (fun (N : ℕ) A ↦ (N : ℚ)⁻¹ • A.map (↑)) T, ?_, ?_⟩
  · grw [Finset.card_image₂_le, Nat.card_Ioc, tsub_zero]
    small
  intro M P den_le num_le
  have eq : (M.den : ℚ)⁻¹ • (P⁻¹.1 * M.num * P.1).map (↑) = P.toRat⁻¹.1 * M * P.toRat.1 := by
    simp [map_mul_intCast, map_num_eq_smul, M.den_pos.ne', ← map_inv, -coe_units_inv]
  exact Finset.mem_image₂.2 ⟨M.den, by simp [M.den_pos, den_le], _, mem_T _ num_le, eq⟩

/-- Matrices of small denominator and small operator norm have few values in short bases. Let the
growth scale `τ` bound the rank `n` at the step `s`. One set `T` of at most `τ (s + 16)` matrices
contains `P⁻¹ M P` whenever the basis `P` is orthonormal at a point `y` up to `τ (s + 8)`
(`IsShortBasis`) and `τ s` bounds the denominator of `M` and its squared operator norm at `y`. -/
theorem exists_finset_conj_mem_of_isShortBasis (dim_le : n ≤ τ.dim s) :
    ∃ T : Finset (Matrix (Fin n) (Fin n) ℚ), T.card ≤ τ (s + 16) ∧
      ∀ {D : HermitianDatum n} {P y} {M : Matrix _ _ ℚ}, D.IsShortBasis P y (τ (s + 8)) →
        M.den ≤ τ s → (∀ v, D.hodgeNormSq y (M.map (↑) *ᵥ v) ≤ τ s * D.hodgeNormSq y v) →
          P.toRat⁻¹.1 * M * P.toRat.1 ∈ T := by
  -- The numerator has a small operator norm, so small entries in the basis `P`.
  obtain ⟨T, card_T, mem_T⟩ := exists_finset_forall_conj_mem (τ := τ) (s := s + 11) (by small)
  refine ⟨T, card_T, fun {D P y M} hP den_le norm_le ↦ mem_T (by small) fun i j ↦ ?_⟩
  have num_le (v) :
      D.hodgeNormSq y (M.num.map (↑) *ᵥ v) ≤ (M.den * τ s) ^ 2 * D.hodgeNormSq y v := by
    have nonneg := hodgeNormSq_nonneg hP.mem v
    grw [map_num_eq_smul, smul_mulVec, hodgeNormSq_smul_eq, norm_le, mul_pow, mul_assoc,
      ← le_self_pow₀ (τ.one_le_cast s) two_ne_zero]
  exact Int.natAbs_le_iff_abs_cast_le.2 <|
    (hP.abs_entry_le_of_hodgeNormSq_mulVec_le (by positivity) num_le i j).trans (by small)

/-- **Mahler compactness for marked points.** Let the points `x a` be thick, and let each carry
`n + 1` *marks*: rational matrices `M a j` of small denominator and small squared operator norm.
Here the bounds, and that for the Killing discriminant, are the term `τ s` of a fast growing
sequence, and the rank satisfies `3 ^ n ≤ τ.dim s`. Then each `a` matches one of at most
`τ (s + 20) [D.aut : Γ]` fixed indices `b`: some `γ ∈ Γ` conjugates the `M a j` to the `M b j`, and
the Hodge norms at `γ (x a)` and `x b` agree up to `τ (s + 10)`. -/
theorem exists_net_of_mark (disc : D.DiscrLE τ s) (Γ : Subgroup D.aut) [Γ.FiniteIndex] {α : Type}
    {A : Set α} (x : α → Fin n → ℝ) (M : α → Option (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (thick : ∀ a ∈ A, D.IsThick (τ s) (x a)) (den_le : ∀ a ∈ A, ∀ j, (M a j).den ≤ τ s)
    (norm_le : ∀ a ∈ A, ∀ j v,
      D.hodgeNormSq (x a) ((M a j).map (↑) *ᵥ v) ≤ τ s * D.hodgeNormSq (x a) v) :
    ∃ S : Finset α, ↑S ⊆ A ∧ S.card ≤ τ (s + 20) * Γ.index ∧ ∀ a ∈ A, ∃ b ∈ S, ∃ γ ∈ Γ,
      D.HodgeNormsComparable (τ (s + 10)) (γ • x a) (x b) ∧
      ∀ j, SemiconjBy γ.1.toRat.1 (M a j) (M b j) := by
  -- Choose a short basis `P a` at each point. In it the marks have small entries, so few values.
  have dim_le := (disc.mono (s.le_add_right 8)).dim_le
  choose! P hP using fun a (ha : a ∈ A) => (thick a ha).exists_isShortBasis disc
  obtain ⟨T, card_T : T.card ≤ τ (s + 16), mem_T⟩ :=
    exists_finset_conj_mem_of_isShortBasis disc.dim_le
  let M' (a j) := (P a).toRat⁻¹.1 * M a j * (P a).toRat.1
  have few (a) (ha : a ∈ A) (j) : M' a j ∈ T := mem_T (hP a ha) (den_le a ha j) (norm_le a ha j)
  -- These bases have small structure constants. Take one point for each class modulo `Γ` and each
  -- value of the `n + 1` marks.
  obtain ⟨S, subset, card_S, classes⟩ := exists_finset_small_bases (s := s + 10) (mark := M')
    (Int.castRingHom ℝ) (by small) (fun _ => mem_aut_iff) Γ
    (fun a ha => (hP a ha).exists_isHom_structureConstants_le dim_le)
    fun a ha => Fintype.mem_piFinset.2 (few a ha)
  refine ⟨S, subset, ?_, fun a ha => ?_⟩
  · calc S.card ≤ τ (s + 16) * T.card ^ (n + 1) * Γ.index := by simpa [mul_right_comm] using card_S
      _ ≤ τ (s + 20) * Γ.index := Nat.mul_le_mul_right _ (by rw [pow_succ]; small)
  -- If `b` represents `a`, then `P b = γ (P a)` with `γ ∈ Γ`. So `γ` takes the marks of `a` to
  -- those of `b`, and `P b` is short at `γ (x a)`.
  obtain ⟨b, hb, γ, hγ, basis : γ * P a = P b, same : M' b = M' a⟩ := classes a ha
  have moved : D.IsShortBasis (P b) (γ • x a) (τ (s + 8)) := basis ▸ (hP a ha).mul γ
  have near : D.HodgeNormsComparable (τ (s + 8)) (γ • x a) (x b) :=
    (hP b (subset hb)).hodgeNormsComparable moved (τ.one_le_cast _) (sq _).ge
  have conj (j) : γ.1.toRat.1 * M a j = M b j * γ.1.toRat.1 := by
    -- Both sides are `(P b) (M' a j) (P a)⁻¹ = (P b) (M' b j) (P a)⁻¹`.
    simpa [M', ← basis, mul_assoc, -coe_units_inv, -GeneralLinearGroup.val_map_apply] using
      congr((P b).toRat.1 * $same j * (P a).toRat⁻¹.1).symm
  exact ⟨b, hb, γ, hγ, near.mono (by small), conj⟩

/-- **Commuting with the marks keeps the slice.** A rational automorphism `α` that commutes with the
marks of a slice maps the slice onto itself. -/
theorem IsMarkedSlice.image_slice_eq {M X α} (hM : D.IsMarkedSlice U y M X)
    (hα : α ∈ D.rationalGroup) (commute : ∀ j, Commute α.1 (M j)) :
    α • D.slice U y = D.slice U y := by
  -- It maps `U`, the range of the projection, onto itself. It fixes a point `c` of `y + U_ℝ`, as it
  -- commutes with `ad c`, and `α y - y = α (y - c) - (y - c)`.
  have keeps : U.map α.1.mulVecLin = U := by
    rw [← hM.nondegenerateOn_killing.range_orthogonalProj, ← LinearMap.range_comp, ← mulVecLin_mul,
      ← LieLattice.proj, ← hM.proj_eq, commute, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 α.isUnit)
  obtain ⟨c, congruent, ad_mem⟩ := hM.exists_ad_mem
  have central : Commute (α.1.map (↑)) (D.ad ℝ c) := Commute.span_right (Set.forall_mem_image.2 <|
    Set.forall_mem_range.2 fun j ↦ (commute j).map (Rat.castHom ℝ).mapMatrix) _ ad_mem
  have fixed : α • c = c := D.isKilling.ad_injective ℝ <|
    hα.isUnit.mul_right_cancel ((hα.isHom c).symm.trans central)
  have moved : α • y - c ∈ U.realSpan := by
    rw [← keeps, ← fixed, U.realSpan_map]
    exact ⟨_, congruent, map_sub _ y _⟩
  refine (hα.image_slice hM.1).trans ?_
  rw [keeps]
  exact slice_eq_of_sub_mem (by simpa using! sub_mem moved congruent)

/-- The `b`-thick points of a slice. For the modular group they form the upper half plane without
discs at the cusps. -/
abbrev thickPart (D : HermitianDatum n) (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) (b : ℝ) :
    Set (Fin n → ℝ) := {x ∈ D.slice U y | D.IsThick b x}

/-- **Finite nets.** Let the slice `X ∩ (y + U_ℝ)` be small (`IsSmallSlice`): the discriminant of
the lattice and the size of its marks are at most the term `τ s` of a fast growing sequence, and the
rank satisfies `3 ^ n ≤ τ.dim s`. Call a point thick if nonzero integral
vectors have squared Hodge norm at least `1 / τ s` there. There is a set `S` of at most
`τ (s + 20) [D.aut : Γ]` thick points of the slice with this property: for each thick point `x` of
the slice, some `γ ∈ Γ` that keeps the slice moves `x` near a point `p` of `S`, in that the Hodge
norms agree up to `τ (s + 10)`. -/
theorem IsSmallSlice.exists_net (bound : D.IsSmallSlice U y τ s) (Γ : Subgroup D.aut)
    [Γ.FiniteIndex] :
    ∃ S : Finset (Fin n → ℝ), ↑S ⊆ D.thickPart U y (τ s) ∧
      S.card ≤ τ (s + 20) * Γ.index ∧ ∀ x ∈ D.thickPart U y (τ s),
        ∃ γ ∈ Γ ⊓ MulAction.stabilizer D.aut (D.slice U y), ∃ p ∈ S,
          D.HodgeNormsComparable (τ (s + 10)) (γ • x) p := by
  have ⟨disc, M, hM⟩ := bound
  obtain ⟨S, subset, card_le, net⟩ := exists_net_of_mark (A := D.thickPart U y (τ s)) disc Γ
    id (fun _ => M) (fun x hx => hx.2) (fun _ _ => hM.den_le)
    fun x hx => (hM.of_mem_slice hx.1).norm_le
  refine ⟨S, subset, card_le, fun x hx => ?_⟩
  -- As `γ` commutes with the marks, it keeps the slice.
  obtain ⟨p, hp, γ, hγ, near, commute⟩ := net x hx
  have image : γ • D.slice U y = D.slice U y := by
    simpa using! hM.image_slice_eq (α := γ.1.toRat) (toRat_mem_rationalGroup_iff.2 γ.2) commute
  exact ⟨γ, ⟨hγ, image⟩, p, hp, near⟩

end HermitianDatum

