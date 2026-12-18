import Lib.Chevalley.Basic
import Lib.Lie.Grading.Basic
import Lib.LinearAlgebra.Subspace.Chain

/-!
# The filtration of a grading

This file studies the filtration of a Lie algebra by the degrees of a grading. Here `𝔤 = Kⁿ` is the
Lie algebra over a field of characteristic zero with the integer structure constants `L`, and `h` is
a grading: `ad h` is diagonalisable with integer eigenvalues, the degrees. The parts of degree at
least `j` form a descending filtration (`degreeGE`); the opposite one is that of `-h`. For
semisimple `𝔤`, the part of degree at least `0` is a parabolic subalgebra.

An element of positive degree raises this finite filtration, so it is nilpotent
(`IsGradingElement.isNilpotent_ad_of_mem_degreeGE_one`). If the Killing form is nondegenerate, the
orthogonal complement of the part with degrees in `S` is the part with degrees outside `-S`
(`IsGradingElement.killingPerp_degrees`). Both are used for the conjugacy of gradings.
-/

open Matrix

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

/-- The part of degree at least `j`: the sum of the eigenspaces of `ad h` for the integers `k ≥ j`.
For a grading of a semisimple algebra it is a parabolic subalgebra if `j = 0`, and its nilradical if
`j = 1`. -/
abbrev degreeGE (h : Fin n → K) (j : ℤ) : Submodule K (Fin n → K) := L.degrees h (.Ici j)

variable {L} {c : ℕ} {h y : Fin n → K} {j : ℤ} {S T U : Set ℤ}

/-- `ad h` maps the part of nonnegative degree into the part of positive degree. -/
theorem lie_mem_degreeGE_one (hy : y ∈ L.degreeGE h 0) : ⁅h, y⁆ ∈ L.degreeGE h 1 := by
  simpa using lie_sub_smul_mem_degrees (T := .Ici 1) hy 0

/-- The element `h` has degree zero, so it has degrees in every set that contains `0`. -/
theorem self_mem_degrees (zero : 0 ∈ S := by simp) : h ∈ L.degrees h S :=
  mem_degrees_of_subset self_mem_degreePart_zero

variable [CharZero K]

/-- For a grading with degrees at most `c`, the part of degree at least `j` is zero if `j > c`. -/
theorem IsBoundedGrading.degreeGE_eq_bot (hh : L.IsBoundedGrading c h) (lt : c < j) :
    L.degreeGE h j = ⊥ :=
  bot_unique fun _ hy ↦ eq_zero_of_mem_degrees hy (hh.ge trivial)

/-- The map `ad h` is onto on the part with degrees in `S`, if `0 ∉ S`. -/
theorem degrees_le_map_ad (zero : 0 ∉ S := by simp) :
    L.degrees h S ≤ (L.degrees h S).map (L.ad K h).mulVecLin := by
  -- It multiplies a vector of degree `k` by `k ≠ 0`.
  refine degrees_le.2 fun k hk x hx ↦ ?_
  have ne : (k : K) ≠ 0 := Int.cast_ne_zero.2 (ne_of_mem_of_not_mem hk zero)
  exact (Submodule.smul_mem_iff _ ne).1 ⟨x, mem_degrees_of_subset hx, mem_degreePart.1 hx⟩

/-- The parts with degrees in `S` and in `T` meet in the part with degrees in `S ∩ T`. -/
theorem degrees_inter : L.degrees h (S ∩ T) = L.degrees h S ⊓ L.degrees h T := by
  -- Split off the degrees in `S \ T`, and apply the modular law.
  have split : L.degrees h S = L.degrees h (S ∩ T) ⊔ L.degrees h (S \ T) := by
    simp only [degrees, ← iSup_union, Set.inter_union_sdiff]
  rw [split, sup_inf_assoc_of_le _ (degrees_mono Set.inter_subset_right),
    Disjoint.eq_bot disjoint_degrees, sup_bot_eq]

namespace IsGradingElement

variable (hh : L.IsGradingElement h U)
include hh

omit [CharZero K] in
/-- The parts with degrees in `S` and outside `S` span the Lie algebra. -/
theorem codisjoint_degrees_compl (S : Set ℤ) : Codisjoint (L.degrees h S) (L.degrees h Sᶜ) := by
  rw [codisjoint_iff, degrees, degrees, ← iSup_union, Set.union_compl_self]
  exact hh.univ

/-- If the Killing form is nondegenerate, the orthogonal complement of the part with degrees in `S`
is the part with degrees in `T`, the complement of `-S`. -/
theorem killingPerp_degrees (hL : L.IsKilling) (iff : ∀ j, j ∈ T ↔ -j ∉ S := by grind) :
    L.killingPerp (L.degrees h S) = L.degrees h T := by
  have le : L.degrees h T ≤ L.killingPerp (L.degrees h S) :=
    fun x hx ↦ mem_killingPerp.2 fun y hy ↦ killing_eq_zero_of_mem_degrees hy hx
  -- By the modular law it is enough that the complement has no vector `b ≠ 0` with degrees outside
  -- `T`. Such a vector is orthogonal to everything.
  suffices Disjoint (L.degrees h Tᶜ) (L.killingPerp (L.degrees h S)) from
    ((le_iff_eq_of_codisjoint_of_disjoint (hh.codisjoint_degrees_compl T) this).1 le).symm
  refine Submodule.disjoint_def.2 fun b hb perp ↦
    eq_of_forall_killing_eq (hL.isUnit_killing K) fun w ↦ ?_
  obtain ⟨y, z, hy, hz, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 (hh.codisjoint_degrees_compl S) w
  simp [mem_killingPerp.1 perp y hy, killing_eq_zero_of_mem_degrees hz hb]

/-- A matrix that raises the filtration by degrees is nilpotent. -/
theorem isNilpotent_of_mulVec_mem_degreeGE {A : Matrix (Fin n) (Fin n) K}
    (raises : ∀ k : ℤ, ∀ x ∈ L.degreeGE h k, A *ᵥ x ∈ L.degreeGE h (k + 1)) : IsNilpotent A := by
  obtain ⟨c, hh⟩ := hh.exists_isBoundedGrading
  -- The filtration runs from the degree `c + 1`, where it is zero, down to the degree `-c`.
  exact isNilpotent_of_mulVec_mem (F := fun k ↦ L.degreeGE h (c + 1 - k)) (N := 2 * c + 1)
    (hh.degreeGE_eq_bot (by simp)) (top_unique fun x _ ↦ hh.mem_degrees x)
    fun _ _ hx ↦ mem_degrees_of_subset (raises _ _ hx)

/-- If `y` has positive degree for a grading, then `ad y` is nilpotent. -/
theorem isNilpotent_ad_of_mem_degreeGE_one (hy : y ∈ L.degreeGE h 1) : IsNilpotent (L.ad K y) :=
  hh.isNilpotent_of_mulVec_mem_degreeGE fun _ _ => lie_mem_degrees hy

end IsGradingElement

/-- For a grading with degrees at most `c`, the part of degree at least `c` is the part of degree
`c`. -/
theorem IsBoundedGrading.degreeGE_eq_degreePart (hh : L.IsBoundedGrading c h) :
    L.degreeGE h c = L.degreePart h c := by
  rw [← inf_top_eq (L.degreeGE h c), ← hh, ← degrees_inter]
  exact congrArg _ (by grind)

end LieLattice
