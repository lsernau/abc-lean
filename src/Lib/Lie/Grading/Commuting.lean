import Lib.Lie.Grading.Basic
import Lib.LinearAlgebra.Spectrum.Integer

/-!
# Commuting gradings of a Lie algebra

This file diagonalises commuting gradings of a Lie algebra simultaneously and bounds their number.
Here `𝔤 = Fⁿ` is the Lie algebra over a field `F` with the integer structure constants `L`. A
*grading* is an element `h` such that `ad h` is diagonalisable with integer eigenvalues, its
*degrees*; the eigenspace for `k` is the part of degree `k`.

For commuting gradings `h`, the maps `ad h` are diagonal in one basis
(`exists_forall_ad_eq_conjDiagonal`). So integer combinations of them are gradings
(`isBoundedGrading_sum`), and each vector is a sum of common eigenvectors
(`exists_sum_eq_of_commute`). If the Killing form is nondegenerate, then `h` is determined by the
diagonal entries of `ad h`, so pairwise commuting gradings of `𝔤_ℂ` with degrees in `[-c, c]` number
at most `(2 c + 1) ^ n` (`IsKilling.exists_finset_isBoundedGrading_card_le`). This bounds the number
of cocharacters of a torus with bounded weights on `𝔤` (`Lib.Hermitian.SpecialPoint.SplittingField`)
and is used for reduction theory in `Lib.Hermitian.ArithmeticGroup.Reduction`.
-/

open Matrix Submodule

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {F : Type} [Field F]

/-- If the `g t` are commuting gradings with degrees in `S`, then all `ad (g t)` are diagonal in one
basis, the columns of a matrix `P`: they are of the form `P diag(d) P⁻¹` (`conjDiagonal`). The
eigenvalue of `ad (g t)` on the `i`-th column is an integer `w i t ∈ S`. -/
theorem exists_forall_ad_eq_conjDiagonal {τ : Type} {S : Set ℤ} {g : τ → Fin n → F}
    (commute : ∀ t t', ⁅g t, g t'⁆ = 0) (graded : ∀ t, L.IsGradingElement (g t) S) :
    ∃ (P : GL (Fin n) F) (w : Fin n → τ → ℤ),
      (∀ i t, w i t ∈ S) ∧ ∀ t, L.ad F (g t) = conjDiagonal P (w · t) :=
  exists_forall_eq_conjDiagonal_intCast (commute_ad_of_lie_eq_zero <| commute · ·)
    (graded · |>.isDiagonalizable)

/-- If all `ad (g i)` are diagonal in one basis `P`, then so is `ad` of a linear combination of the
`g i`, and its entries are the same combinations of the entries. -/
theorem ad_sum_smul_eq_conjDiagonal {ι : Type} [Fintype ι] {g d : ι → Fin n → F} {P}
    (eq : ∀ i, L.ad F (g i) = conjDiagonal P (d i)) (c : ι → F) :
    L.ad F (∑ i, c i • g i) = conjDiagonal P fun j ↦ ∑ i, c i * d i j := by
  have entries : (fun j ↦ ∑ i, c i * d i j) = ∑ i, c i • d i := by
    ext j
    simp
  simp only [entries, map_sum, map_smul, eq]

/-- A linear combination of commuting gradings with degrees in `[-c, c]`, with integer coefficients
`k i`, is a grading with degrees in `[-d, d]` for every natural number `d ≥ ∑ |k i| c`. -/
theorem isBoundedGrading_sum {ι : Type} [Fintype ι] {c d : ℕ} {k : ι → ℤ}
    {g : ι → Fin n → F} (commute : ∀ i j, ⁅g i, g j⁆ = 0)
    (grading : ∀ i, L.IsBoundedGrading c (g i)) (sum_le : ∑ i, |k i| * c ≤ d) :
    L.IsBoundedGrading d (∑ i, k i • g i) := by
  -- All `ad (g i)` are diagonal in one basis `P`, with entries `w j i`, and so is the combination.
  obtain ⟨P, w, le, eq⟩ := exists_forall_ad_eq_conjDiagonal commute grading
  have diagonal : L.ad F (∑ i, k i • g i) = conjDiagonal P fun j ↦ (∑ i, k i * w j i : ℤ) := by
    simpa [Int.cast_smul_eq_zsmul] using ad_sum_smul_eq_conjDiagonal eq (k ·)
  refine isGradingElement_of_ad_eq diagonal fun j ↦ abs_le.1 ?_
  grw [Finset.abs_sum_le_sum_abs]
  simp_rw [abs_mul]
  grw [abs_le.2 (le j _), sum_le]

/-- The difference of two commuting gradings with degrees in `[-c, c]` is a grading with degrees in
`[-2 c, 2 c]`. -/
theorem IsBoundedGrading.sub {c : ℕ} {ν ν' : Fin n → F}
    (graded : L.IsBoundedGrading c ν) (graded' : L.IsBoundedGrading c ν') (commute : ⁅ν, ν'⁆ = 0) :
    L.IsBoundedGrading (2 * c) (ν - ν') := by
  simpa [sub_eq_add_neg] using isBoundedGrading_sum (g := ![ν, ν']) (k := ![1, -1])
    (by simp [commute, lie_eq_zero_comm.1 commute]) (Fin.forall_fin_two.2 ⟨graded, graded'⟩)
    (by simp [two_mul])

/-- Let the `H k` be commuting gradings, with degrees in any set `S`. Each vector is a finite sum of
common eigenvectors `a μ` of the `ad (H k)`, indexed by their families `μ` of integer eigenvalues:
`[H k, a μ] = μ k • a μ` for all `k`. -/
theorem exists_sum_eq_of_commute {ι : Type} {H : ι → Fin n → F} (commute : ∀ k l, ⁅H k, H l⁆ = 0)
    {S} (graded : ∀ k, L.IsGradingElement (H k) S) (v) : ∃ a : (ι → ℤ) →₀ Fin n → F,
      (∀ μ k, a μ ∈ L.degreePart (H k) (μ k)) ∧ ∑ μ ∈ a.support, a μ = v := by
  -- The matrices `ad (H k)` are diagonal in one basis, the columns of `P`.
  obtain ⟨P, μ, -, eq⟩ := exists_forall_ad_eq_conjDiagonal commute graded
  obtain ⟨c, rfl⟩ := mulVec_surjective_iff_isUnit.2 P.isUnit v
  have column (i) : P.1.col i ∈ ⨅ k, L.degreePart (H k) (μ i k) := by
    simp only [mem_iInf, mem_degreePart, ← L.ad_mulVec, eq, conjDiagonal_mulVec_col, implies_true]
  have mem : ∑ i, c i • P.1.col i ∈ ⨆ μ : ι → ℤ, ⨅ k, L.degreePart (H k) (μ k) :=
    sum_mem fun i _ => smul_mem _ _ (mem_iSup_of_mem (μ i) (column i))
  simpa only [mem_iSup_iff_exists_finsupp, mem_iInf, mulVec_eq_sum, op_smul_eq_smul] using! mem

/-- If the Killing form is nondegenerate, a set `S` of pairwise commuting elements of `𝔤_ℂ`
contains at most `(2 c + 1) ^ n` gradings with degrees between `-c` and `c`. -/
theorem IsKilling.exists_finset_isBoundedGrading_card_le (hL : L.IsKilling)
    {S : Set (Fin n → ℂ)} (commute : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) (c : ℕ) :
    ∃ 𝒮 : Finset (Fin n → ℂ), 𝒮.card ≤ (2 * c + 1) ^ n ∧
      ∀ {a}, a ∈ 𝒮 ↔ a ∈ S ∧ L.IsBoundedGrading c a := by
  -- For these gradings `a`, the maps `ad a` are diagonal in one basis. As `ad` is injective, `a` is
  -- determined by the `n` diagonal entries `w i a`, which are integers between `-c` and `c`.
  let T := {a ∈ S | L.IsBoundedGrading c a}
  obtain ⟨P, w, le, eq⟩ := L.exists_forall_ad_eq_conjDiagonal (g := fun a : T ↦ a.1)
    (fun ⟨a, ha, _⟩ ⟨b, hb, _⟩ ↦ commute a ha b hb) fun ⟨_, _, graded⟩ ↦ graded
  have diagonal : Function.Injective fun a i ↦ w i a := fun a b same ↦
    Subtype.ext (hL.ad_injective ℂ (by simp only [eq, congrFun same]))
  obtain ⟨𝒮, all : (𝒮 : Set T) = .univ, card_le⟩ :=
    diagonal.injOn.exists_finset_card_le_of_abs_le fun a _ i ↦ abs_le.2 (le i a)
  exact ⟨𝒮.map (.subtype _), by simpa using card_le, by simp [← Finset.mem_coe, all, T]⟩

end LieLattice
