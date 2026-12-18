import Lib.GeometryOfNumbers.Minkowski
import Lib.LinearAlgebra.Denominator.Projector
import Lib.LinearAlgebra.Small.RationalMatrix

/-!
# Symplectic bases

This file writes an alternating `n × n` matrix `ψ` as `Qᵀ (-J) Q`, the pull-back of the standard
symplectic form `-J`, with control of the entries of `Q`. If `ψ` is integral, `Q` can be taken
integral (`Matrix.exists_eq_transpose_mul_neg_J_mul`, a weak form of Frobenius's normal form). If
`ψ` is rational, the numerators and denominators of `Q` are effectively bounded in terms of `n` and
those of `ψ` (`Matrix.exists_symplectic_basis`). The bound is stated with a *scale*, a rapidly
increasing sequence `σ 0, σ 1, …` (`GrowthScale`), here one in which two steps pay for `σ s ^ σ s`
(`σ.Absorbs id`): if `σ s` bounds `n` and the logarithmic heights of the input, then `σ (s + c)`
bounds those of the output, for a constant `c`. Both results come from one induction: if
`ψ(x, y) = 1`, then subtracting the exterior product of the linear forms `ψ(x, ·)` and `ψ(y, ·)`
lowers the rank by at least two. They are used for polarisations, in
`Lib.Theta.LineBundle.Lefschetz` and `Lib.GradedDatum.Polarization`.

Reference: for the normal form, without the bounds, Frobenius, Theorie der linearen Formen mit
ganzen Coefficienten, J. reine angew. Math. 86, 1879; cf. Lang, Algebra; Birkenhake, Lange, Complex
Abelian Varieties, 2004.
-/

open Module Submodule

namespace Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {σ : GrowthScale}
    {s : ℕ}

/-- The matrix of the alternating form `p ∧ q`. -/
local notation:70 p:71 " ∧ᵥ " q:71 => vecMulVec p q - vecMulVec q p

omit [Fintype κ] [DecidableEq κ] in
/-- The pull-back of the standard symplectic form by the matrix with the rows `V i` and `U i` is the
sum of the forms `V i ∧ U i`. -/
theorem transpose_fromRows_mul_neg_J_mul {R : Type} [CommRing R] (V U : Matrix ι κ R) :
    (fromRows V U)ᵀ * -J ι R * fromRows V U = ∑ i, (V i ∧ᵥ U i) := by
  ext a b
  simp [J, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply, neg_add_eq_sub]

/-! ### Splitting off planes -/

section Planes

omit [DecidableEq κ]

variable {K : Type} [Field K]

/-- Over a field of characteristic zero, if `ψ` is alternating and `ψ(x, y) = 1`, subtracting
`ψ(x, ·) ∧ ψ(y, ·)` lowers its rank by at least two. -/
theorem rank_sub_add_two_le [CharZero K] {ψ : Matrix κ κ K} (skew : ψᵀ = -ψ) {x y : κ → K}
    (one : x ᵥ* ψ ⬝ᵥ y = 1) :
    (ψ - (x ᵥ* ψ ∧ᵥ y ᵥ* ψ)).rank + 2 ≤ ψ.rank := by
  -- The rows of the new form lie in the row space `R` of `ψ`, and vanish at `y` and at `x`.
  have swap (z w) : z ᵥ* ψ ⬝ᵥ w = -(w ᵥ* ψ ⬝ᵥ z) := by
    rw [← mulVec_transpose, skew, neg_mulVec, neg_dotProduct, dotProduct_comm, dotProduct_mulVec]
  have alt (z) : z ᵥ* ψ ⬝ᵥ z = 0 := CharZero.eq_neg_self_iff.1 (swap z z)
  let R := ψᵀ.mulVecLin.range
  have row (z) : z ᵥ* ψ ∈ R := ⟨z, mulVec_transpose ..⟩
  let zero (z : κ → K) := ((dotProductBilin K K).flip z).ker
  have le : (ψ - (x ᵥ* ψ ∧ᵥ y ᵥ* ψ))ᵀ.mulVecLin.range ≤ R ⊓ zero y ⊓ zero x := by
    rintro _ ⟨w, rfl⟩
    simpa [zero, vecMulVec_mulVec, alt, one, swap y x, swap w] using
      sub_mem (row w) (sub_mem (R.smul_mem _ (row y)) (R.smul_mem _ (row x)))
  -- The first condition excludes `ψ(x, ·)`, and the second then excludes `ψ(y, ·)`.
  have first : R ⊓ zero y < R := inf_lt_left.2 fun le ↦ by simpa [zero, one] using le (row x)
  have second : R ⊓ zero y ⊓ zero x < R ⊓ zero y :=
    inf_lt_left.2 fun le ↦ by simpa [zero, swap y x, one] using le ⟨row y, alt y⟩
  rw [← rank_transpose, ← ψ.rank_transpose]
  exact (finrank_lt_finrank_of_lt first).trans_le' (finrank_lt_finrank_of_lt (le.trans_lt second))

/-- **Splitting off planes.** Let `0 ∈ T 0 ⊆ T 1 ⊆ …` be sets of linear forms on `R ^ κ`, and take
ranks over the field `K`, along `c : R → K`. By `split`, for each level `j` a plane `p ∧ q` splits
off every nonzero alternating form `φ` with rows in `T j`: the set `T (j + 1)` holds `p`, `q` and
the rows of `φ - p ∧ q`, whose rank is lower by at least two. Then an alternating form `ψ` of rank
at most `2 g + 1` with rows in `T k` is a sum of `g` exterior products `V i ∧ U i` of members of
`T (k + g)`. -/
theorem exists_eq_sum_wedge_of_split {R : Type} [CommRing R] (c : R →+* K)
    {T : ℕ → Set (κ → R)} (mono : Monotone T) (zero : 0 ∈ T 0)
    {ψ : Matrix κ κ R} (skew : ψᵀ = -ψ) {k g : ℕ} (rows : ∀ a, ψ a ∈ T k)
    (rank_le : (ψ.map c).rank ≤ 2 * g + 1)
    (split : ∀ j, ∀ φ ≠ 0, φᵀ = -φ → (∀ a, φ a ∈ T j) →
      ∃ p ∈ T (j + 1), ∃ q ∈ T (j + 1),
        (∀ a, (φ - (p ∧ᵥ q)) a ∈ T (j + 1)) ∧
        ((φ - (p ∧ᵥ q)).map c).rank + 2 ≤ (φ.map c).rank) :
    ∃ V U : Fin g → κ → R, ψ = ∑ i, (V i ∧ᵥ U i) ∧ ∀ i, V i ∈ T (k + g) ∧ U i ∈ T (k + g) := by
  induction g using Nat.strong_induction_on generalizing ψ k with | ind g ih
  obtain rfl | ne := eq_or_ne ψ 0
  · exact ⟨0, 0, by simp [mono (Nat.zero_le _) zero]⟩
  -- Split off a plane `p ∧ q`. The rest has lower rank.
  obtain ⟨p, hp, q, hq, rest, lower⟩ := split k ψ ne skew rows
  have skew' : (ψ - (p ∧ᵥ q))ᵀ = -(ψ - (p ∧ᵥ q)) := by
    simp [skew]
    abel
  obtain ⟨g, rfl⟩ : ∃ g', g = 1 + g' := ⟨g - 1, by omega⟩
  obtain ⟨V, U, sum_eq, mem⟩ := ih g (by omega) skew' rest (by omega)
  rw [← add_assoc, add_comm 1]
  exact ⟨vecCons p V, vecCons q U, by simp [Fin.sum_univ_succ, ← sum_eq, -Finset.sum_sub_distrib],
    Fin.cases ⟨mono le_self_add hp, mono le_self_add hq⟩ mem⟩

end Planes

/-! ### Normal forms -/

/-- **A weak form of Frobenius's normal form.** Let `ι` have `g` elements. An integral alternating
form of rank at most `2 g + 1` is the pull-back, by an integer matrix, of the standard symplectic
form of rank `2 g`. The matrix need not be square or invertible. -/
theorem exists_eq_transpose_mul_neg_J_mul {ψ : Matrix κ κ ℤ} (skew : ψᵀ = -ψ)
    (rank_le : (ψ.map ((↑) : ℤ → ℝ)).rank ≤ 2 * Fintype.card ι + 1) :
    ∃ Q : Matrix (ι ⊕ ι) κ ℤ, ψ = Qᵀ * -J ι ℤ * Q := by
  -- A plane splits off each nonzero alternating form `φ`: a nonzero row is a multiple `d p` of an
  -- integral form `p` that takes the value `1` at an integral vector `y`. Split off `p ∧ φ(y, ·)`.
  let c := Int.castRingHom ℝ
  have split (φ : Matrix κ κ ℤ) (ne : φ ≠ 0) (skew : φᵀ = -φ) :
      ∃ p q, ((φ - (p ∧ᵥ q)).map c).rank + 2 ≤ (φ.map c).rank := by
    obtain ⟨a, row_ne⟩ := Function.ne_iff.1 ne
    obtain ⟨d, d_ne, p, y, eq : φ a = d • p, one : p ⬝ᵥ y = 1⟩ :=
      Int.exists_eq_smul_dotProduct_eq_one row_ne
    let x : κ → ℝ := Pi.single a (d : ℝ)⁻¹
    let Φ := φ.map c
    have quotient : x ᵥ* Φ = (↑) ∘ p := funext (by simp [x, Φ, eq, d_ne])
    have rest : (φ - (p ∧ᵥ y ᵥ* φ)).map c = Φ - (x ᵥ* Φ ∧ᵥ ((↑) ∘ y) ᵥ* Φ) := by
      ext
      simp [quotient, Φ, vecMulVec_apply, vecMul, dotProduct]
    refine ⟨p, y ᵥ* φ, rest ▸ rank_sub_add_two_le ?_ ?_⟩
    · rw [← transpose_map, skew, Matrix.map_neg _ c.map_neg]
    · simpa [quotient, dotProduct] using congr(($one : ℝ))
  -- The factors of the planes are the rows of `Q`.
  obtain ⟨V, U, rfl, -⟩ := exists_eq_sum_wedge_of_split c (T := ⊤) (k := 0) monotone_const
    trivial skew (by simp) rank_le (by simpa using split)
  let e := Fintype.equivFin ι
  exact ⟨fromRows (V ∘ e) (U ∘ e),
    (e.sum_comp _).symm.trans (transpose_fromRows_mul_neg_J_mul ..).symm⟩

/-- **Symplectic coordinates of bounded height.** A rational alternating matrix `ψ` is `Qᵀ (-J) Q`,
for the standard symplectic matrix `J` with `2 g ≤ rank ψ` rows and a rational `Q` of bounded
height. The rows of `Q` are the coordinates for a symplectic basis modulo the kernel of `ψ`.

The bounds are terms of an increasing sequence `σ` (`GrowthScale`), which by `hσ` grows so fast that
`σ s ^ σ s ≤ σ (s + 2)` for all `s`. If the number of rows of `ψ` and the logarithmic heights of its
entries (`RatSizeLE`) are at most `σ s`, then so is `g`, and the logarithmic heights of the entries
of `Q` are at most `σ (s + 250)`. So the bound can be a tower of exponentials of fixed height; `250`
is generous. -/
theorem exists_symplectic_basis (hσ : σ.Absorbs id) {ψ : Matrix κ κ ℚ} (card : Fintype.card κ ≤ σ s)
    (skew : ψᵀ = -ψ) (small : ψ.RatSizeLE (σ s)) : ∃ g ≤ σ s, 2 * g ≤ ψ.rank ∧
      ∃ Q : Matrix (Fin g ⊕ Fin g) κ ℚ, ψ = Qᵀ * -J (Fin g) ℚ * Q ∧ Q.RatSizeLE (σ (s + 250)) := by
  -- Split off `g = ⌊rank ψ / 2⌋` planes. Let `ρ` be a slow scale whose first `60 g` steps fit
  -- between two terms of `σ`. After `k` planes all entries have size at most `ρ (60 k)`.
  let g := ψ.rank / 2
  have g_le : g ≤ σ s := by grind [rank_le_card_width ψ]
  obtain ⟨ρ, start, stop⟩ :
      ∃ ρ : GrowthScale, (∀ k, σ s ≤ ρ k) ∧ ∀ k ≤ 60 * g, ρ k ≤ σ (s + 250) :=
    GrowthScale.exists_growthScale_le_size (by small)
  let T (k) := {p : κ → ℚ | ∀ b, p b ∈ Size.smallPolyRoots (ρ (60 * k)) ∅}
  have mono : Monotone T := fun _ _ le _ hp b ↦ Size.mem_smallPolyRoots_of_le (hp b) (by omega)
  obtain ⟨V, U, sum_eq, mem⟩ : ∃ V U : Fin g → κ → ℚ,
      ψ = ∑ i, (V i ∧ᵥ U i) ∧ ∀ i, V i ∈ T (0 + g) ∧ U i ∈ T (0 + g) := by
    refine exists_eq_sum_wedge_of_split (.id ℚ) mono (fun _ ↦ Size.zero_mem_smallPolyRoots) skew
      (small.mono (start _)) (by simp; omega) fun k φ ne skew rows ↦ ?_
    obtain ⟨a, c, entry_ne⟩ : ∃ a c, φ a c ≠ 0 := by simpa [← ext_iff] using ne
    -- The plane is `p ∧ φ(c, ·)` for `p = φ(x, ·)`, where `x = e_a / φ a c` has `φ(x, e_c) = 1`.
    let p (b) := (φ a c)⁻¹ * φ a b
    have lower : (φ - (p ∧ᵥ φ c)).rank + 2 ≤ φ.rank := by
      simpa only [single_vecMul, one_smul] using! rank_sub_add_two_le skew
        (x := Pi.single a (φ a c)⁻¹) (y := Pi.single c 1) (by simp [entry_ne])
    -- Thirty steps of `ρ` pay for the division, and thirty more for subtracting the plane.
    replace rows : φ.RatSizeLE (ρ (60 * k)) := rows
    have p_mem (b) : (φ a c)⁻¹ * φ a b ∈ Size.smallPolyRoots (ρ (60 * k + 30)) ∅ := by
      small [Size.inv_mem_smallPolyRoots (rows a c)]
    refine ⟨p, fun b ↦ Size.mem_smallPolyRoots_of_le (p_mem b) (by omega), φ c,
      mono k.le_succ (rows c), fun b b' ↦ ?_, lower⟩
    show φ b b' - (p b * φ c b' - φ c b * p b') ∈ Size.smallPolyRoots (ρ (60 * k + 60)) ∅
    small
  -- The factors of the planes are the rows of `Q`.
  exact ⟨g, g_le, by omega, fromRows V U, sum_eq.trans (transpose_fromRows_mul_neg_J_mul ..).symm,
    .mono (Sum.forall.2 (forall_and.1 mem)) (stop _ (by omega))⟩

end Matrix
