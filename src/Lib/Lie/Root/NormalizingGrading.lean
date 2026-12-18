import Lib.Lie.Root.SubalgebraRoots
import Lib.Lie.Norm.IntegralTorus

/-!
# Gradings that normalise a semisimple subalgebra

This file replaces a semisimple element that normalises a semisimple subalgebra by an element of
that subalgebra whose adjoint action has bounded integer eigenvalues. Let `𝔤 = ℂⁿ` be the
complexification of a Lie algebra `L` on `ℤⁿ` (`LieLattice`). A subalgebra `V` is called
*semisimple* if it is spanned by its brackets and the Killing form of `𝔤` is nondegenerate on it. A
*grading* is an element `g` such that `ad g` is diagonalisable with integer eigenvalues, its
*degrees*.

If a grading normalises `V`, then `(9 n)!` times its Killing-orthogonal projection to `V` is again a
grading (`isBoundedGrading_factorial_smul_proj`), because the projection is a coweight of `V` for a
suitable Chevalley basis. The main result follows (`IsSemisimpleSubalgebra.exists_inf_kerAd_eq`):
let `𝔤` be semisimple, let `V` lie in a second semisimple subalgebra `E`, and let the centraliser of
`V` in `E` be zero. Then a semisimple element that normalises `V` and `E` has the same centraliser
in `E` as a grading in `V` whose degrees are bounded in terms of `n` only. The results are used in
`New.Period.GaloisImage.Envelope`, `New.Period.Denominator` and `New.Period.Translates`.
-/

open Matrix Submodule

namespace LieLattice

variable {n c : ℕ} {L : LieLattice n} {V : Submodule ℂ (Fin n → ℂ)} {g ν x : Fin n → ℂ}

variable (hV : L.IsSemisimpleSubalgebra V)
include hV

/-- Let `ν` be a grading with degrees in `{-1, 0, 1}` that normalises the semisimple subalgebra `V`
and does not centralise it. Then `V` contains a nonzero element of degree `-1`. -/
theorem IsSemisimpleSubalgebra.inf_degreePart_ne_bot (short : L.IsBoundedGrading 1 ν)
    (normal : ν ∈ V.normalizer) (moves : ν ∉ V.centralizer) : V ⊓ L.degreePart ν (-1) ≠ ⊥ := by
  obtain ⟨j, neg, x, hx, ne⟩ := hV.exists_neg_mem_degreePart (le_top.trans short.ge) normal moves
  obtain rfl : j = -1 := by grind [short.mem_of_mem_degreePart ne hx.2]
  exact (Submodule.ne_bot_iff _).2 ⟨x, hx, ne⟩

/-- Let the grading `g` have degrees in `[-c, c]` and normalise the semisimple subalgebra `V`. Then
`(9 n)!` times its Killing-orthogonal projection to `V` is a grading of all of `𝔤`, with degrees of
absolute value at most `2 n² (9 n)! c`. The factorial clears the denominators of the eigenvalues of
the projection outside `V`. -/
theorem IsSemisimpleSubalgebra.isBoundedGrading_factorial_smul_proj
    (grading : L.IsBoundedGrading c g) (normal : g ∈ V.normalizer) :
    L.IsBoundedGrading (2 * n ^ 2 * (9 * n).factorial * c) ((9 * n).factorial • L.proj V *ᵥ g) := by
  -- For a suitable Chevalley basis of `V`, the projection is a coweight `η`. The values of the
  -- roots on it are degrees of `g`.
  have acts : g - L.proj V *ᵥ g ∈ V.centralizer := hV.sub_proj_mem_centralizer normal
  obtain ⟨F, η, eq⟩ := hV.exists_eq_coweight (orthogonalProj_mem g) grading acts
  rw [eq] at acts ⊢
  exact F.isBoundedGrading_factorial_smul (Frame.abs_degree_le grading acts)

/-- **A grading in place of a semisimple element.** Let the Killing form of `𝔤` be nondegenerate,
let `V ≤ E` be semisimple subalgebras, and let the centraliser of `V` in `E` be zero. If `x`
normalises `V` and `E` and `ad x` is semisimple, then some grading `η ∈ V` has the same centraliser
in `E` as `x`. Its degrees have absolute value at most `2 n² (9 n)! 8ⁿ`. -/
theorem IsSemisimpleSubalgebra.exists_inf_kerAd_eq (hL : L.IsKilling) {E}
    (hE : L.IsSemisimpleSubalgebra E) (le : V ≤ E) (free : Disjoint E V.centralizer)
    (normal : x ∈ V.normalizer ⊓ E.normalizer)
    (semisimple : Module.End.IsSemisimple (L.ad ℂ x).mulVecLin) : ∃ η ∈ V,
      L.IsBoundedGrading (2 * n ^ 2 * (9 * n).factorial * 8 ^ n) η ∧
        E ⊓ L.kerAd η = E ⊓ L.kerAd x := by
  -- Take a grading `g` such that `ad g` and `ad x` generate the same algebra of matrices, and let
  -- `p` be its projection to `V`.
  obtain ⟨g, graded, adjoin_eq, ker_eq : L.kerAd g = L.kerAd x⟩ :=
    hL.exists_isBoundedGrading semisimple
  have keeps {W : Submodule ℂ _} (hW : x ∈ W.normalizer) : g ∈ W.normalizer :=
    mulVec_mem_of_mem_adjoin_singleton (adjoin_eq.le (by simp)) hW
  let p := L.proj V *ᵥ g
  have mem : p ∈ V := orthogonalProj_mem g
  -- The element `g` acts on `E` as some `e ∈ E`. Then `e - p` commutes with `V`, so is zero.
  obtain ⟨e, he, acts : g - e ∈ E.centralizer⟩ := hE.exists_sub_mem_centralizer (keeps normal.2)
  have rest : g - p ∈ V.centralizer := hV.sub_proj_mem_centralizer (keeps normal.1)
  have commutes : e - p ∈ V.centralizer := by
    simpa using sub_mem rest (centralizer_antitone le acts)
  obtain rfl : e = p := sub_eq_zero.1 (free.le_bot ⟨sub_mem he (le mem), commutes⟩)
  -- A multiple of `p` is a grading.
  refine ⟨_, nsmul_mem mem _, hV.isBoundedGrading_factorial_smul_proj graded (keeps normal.1),
    Submodule.ext fun z ↦ and_congr_right fun hz ↦ ?_⟩
  simp [← ker_eq, lie_eq_of_sub_mem_centralizer acts hz, Nat.factorial_ne_zero, p, -nsmul_eq_mul]

end LieLattice
