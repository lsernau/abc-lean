import Lib.Lie.Automorphism.FixedVectors
import Lib.Lie.Norm.TraceForm

/-!
# Eigenvalues of the two commuting parts of a short grading

The folder `ShortGrading` is the Lie algebra behind the bound for Galois orbits. A *grading* is an
element `h` with `ad h` diagonalisable with integer eigenvalues, the *degrees*; it is *short* if
these are among `-1, 0, 1`, as for the Hodge cocharacter of a Shimura datum. Shortness bounds the
eigenvalues of the pieces into which such a grading is cut (this file, read by `NonzeroDegreeIdeal`
and `CartanCentralizer`). `WeylInvariant` and `CartanCentralizer` prove the main theorem: a Cartan
subalgebra of a subalgebra that is large in a suitable sense has a commutative centraliser.

Here the Lie algebra is `ℂⁿ`, with integer structure constants `L`. Let the short grading `ν` act on
the semisimple subalgebra `V` as `a ∈ V`, so that the two parts `a` and `ν - a` commute. An integer
eigenvalue `j ≠ 0` of `ad (ν - a)` is the mean of the degrees of `ν` on its eigenspace, so it equals
them all, and `ad a` has only the eigenvalue zero there. Hence a vector of integer degree `k ≠ 0`
for `a` commutes with `ν - a` (`IsSemisimpleSubalgebra.degreePart_le_kerAd`).
-/

open Matrix Submodule

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {ν a : Fin n → ℂ} {V : Submodule ℂ (Fin n → ℂ)} {k : ℤ}

namespace IsSemisimpleSubalgebra

variable (hV : L.IsSemisimpleSubalgebra V) (short : L.IsBoundedGrading 1 ν)
  (normal : ν ∈ V.normalizer)
include hV short normal

/-- Let `ad ν` be diagonalisable with eigenvalues among `-1, 0, 1`, let `ν` normalise the semisimple
subalgebra `V`, and let `a` be the projection of `ν` to `V` that is orthogonal for the Killing form
(`LieLattice.proj`). Then each element that normalises `V` is a sum of eigenvectors of `ad a` with
integer eigenvalues (`degrees` for the set of all integers). -/
theorem normalizer_le_degrees_proj : V.normalizer ≤ L.degrees (L.proj V *ᵥ ν) .univ := by
  -- The projection acts on `V` as `ν`, and kills the centraliser of `V`.
  set a := L.proj V *ᵥ ν
  have on_V : V ≤ L.degrees a .univ := by
    refine short.le_of_forall_mem_degreePart normal fun j x hx degree ↦
      mem_degrees_of_subset (S := {j}) ?_
    rw [mem_degreePart, ← lie_eq_of_sub_mem_centralizer (hV.sub_proj_mem_centralizer normal) hx,
      mem_degreePart.1 degree]
  have kills : V.centralizer ≤ L.degrees a .univ := fun _ central ↦ mem_degrees_of_subset <|
    mem_degreePart_zero.2 (mem_centralizer_iff.1 central a (orthogonalProj_mem ν))
  exact (normalizer_eq_sup_centralizer hV.nondegenerate hV.ad_mem).trans_le (sup_le on_V kills)

omit normal in
open scoped ComplexOrder in
/-- Let a short grading `ν` act on a semisimple subalgebra `V` as the element `a ∈ V`, its
orthogonal projection to `V`. Then a vector of integer degree `k ≠ 0` for `a` commutes with `ν - a`.
This fails for other eigenvalues: in `𝔰𝔩₃` take `ν = diag (2, -1, -1) / 3` and its projection
`a = diag (1, -1, 0) / 2` to the upper left `𝔰𝔩₂`. The matrix `E₁₃` has the eigenvalue `1 / 2` for
both `a` and `ν - a`. -/
theorem degreePart_le_kerAd (mem : a ∈ V) (acts : ν - a ∈ V.centralizer) (ne : k ≠ 0) :
    L.degreePart a k ≤ L.kerAd (ν - a) := by
  -- As `ν` commutes with `a`, we may take `x ≠ 0` of some degree `j + k` for `ν`, so of degree `j`
  -- for `ν - a`. Then `j` is the mean of the eigenvalues `s` of `ad ν` on this degree.
  have commute : ν ∈ L.degreePart a 0 := by
    simpa [mem_degreePart] using mem_centralizer_iff.1 acts a mem
  refine short.le_of_forall_mem_degreePart (fun _ ↦ lie_mem_degrees commute)
    fun i x hx degree ↦ ?_
  obtain rfl | x_ne := eq_or_ne x 0
  · exact zero_mem _
  obtain ⟨j, rfl⟩ := add_right_surjective k i
  have rest : ⁅ν - a, x⁆ = (j : ℂ) • x := by simp_all [mem_degreePart, add_smul]
  obtain ⟨s, -, sum, eigenvalue, mem_of_eigen⟩ :=
    hV.exists_eigenvalues_sum_eq mem acts x_ne rest
  -- Each of them is a degree `l ∈ {-1, 0, 1}`, so `j (j - l) ≥ 0`.
  have sign (μ) (hμ : μ ∈ s) : 0 ≤ j * (j - μ) := by
    obtain ⟨l, small, rfl⟩ := short.isDiagonalizable.spectrum_subset (eigenvalue μ hμ)
    norm_cast
    obtain rfl | rfl | rfl : l = -1 ∨ l = 0 ∨ l = 1 := by grind
    all_goals nlinarith [Int.le_self_sq j, Int.le_self_sq (-j)]
  -- These numbers sum to zero, so vanish. As `j + k ∈ s`, we get `j = 0`.
  have vanish : ∀ t ∈ s.map fun μ : ℂ ↦ j * (j - μ), t = 0 :=
    Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (by simpa using sign)
      (by rw [Multiset.sum_map_mul_left, Multiset.sum_map_sub]; simp [sum])
  have degree_mem : ↑(j + k) ∈ s := mem_of_eigen _ (mem_degreePart.1 degree)
  obtain rfl : j = 0 := by simpa [ne] using vanish _ (s.mem_map_of_mem _ degree_mem)
  simpa using rest

end IsSemisimpleSubalgebra

end LieLattice

