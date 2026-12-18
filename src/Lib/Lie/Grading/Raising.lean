import Lib.Lie.Automorphism.ElementaryGroup
import Lib.Lie.Grading.Filtration
import Lib.LinearAlgebra.Spectrum.Integer
import Lib.Hermitian.Slice.Direction
import Lib.Definable.Basic

/-!
# The gradings with a given filtration

This file compares a grading with the elements that differ from it in positive degrees. Here
`𝔤 = Kⁿ` is the Lie algebra over a field of characteristic zero with the integer structure constants
`L`, and `h` is a grading: `ad h` is diagonalisable with integer eigenvalues, the degrees. Its
filtration consists of the sums `𝔤_{≥ j}` of the degrees `≥ j`.

Every element of `h + 𝔤_{≥ 1}` is conjugate to `h` under the unipotent radical, the group generated
by the `exp (ad y)` with `y ∈ 𝔤_{≥ 1}` (`IsGradingElement.exists_mulVec_eq_add`): as `ad h` is
invertible in each positive degree, exponentials remove the components one degree at a time. So
these elements are gradings with the same filtration as `h`. This is used for the conjugacy of
gradings and in `Lib.Lie.Nilpotent.BorelTits`.
-/

open Matrix

namespace LieLattice.IsGradingElement

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {h m : Fin n → K}
  {S : Set ℤ} (graded : L.IsGradingElement h S)
include graded

/-- If `m` has positive degree for the grading `h`, then `h + m = u h` for a product `u` of
exponentials of elements of positive degree. -/
theorem exists_mulVec_eq_add (hm : m ∈ L.degreeGE h 1) :
    ∃ u ∈ L.elementaryGroup (L.degreeGE h 1), u.1 *ᵥ h = h + m := by
  -- Filter by the degree. The map `ad h` is onto on the positive degrees.
  obtain ⟨c, bounded⟩ := graded.exists_isBoundedGrading
  let F (d : ℕ) := L.degreeGE h (d + 1)
  have anti : Antitone F := fun _ _ _ ↦ degrees_mono (by grind)
  have bot : F c = ⊥ := bounded.degreeGE_eq_bot (by simp)
  have nilpotent (y) (hy : y ∈ F 0) : L.ad K y ^ n = 0 :=
    ad_pow_eq_zero (graded.isNilpotent_ad_of_mem_degreeGE_one hy)
  have raises (y) (hy : y ∈ F 0) (d w) (hw : w ∈ F d) : ⁅y, w⁆ ∈ F (d + 1) := lie_mem_degrees hy hw
  have onto : F 0 ≤ (F 0).map (L.ad K h).mulVecLin := degrees_le_map_ad
  -- Successive approximation along the filtration now gives `u`.
  exact exists_mem_elementaryGroup_mulVec_eq_add (F := F) (by simp [Nat.factorial_ne_zero])
    anti bot nilpotent raises onto hm

/-- Adding an element of positive degree to a grading gives a grading with the same degrees. -/
theorem add (hm : m ∈ L.degreeGE h 1) : L.IsGradingElement (h + m) S := by
  obtain ⟨u, hu, eq⟩ := graded.exists_mulVec_eq_add hm
  exact eq ▸ graded.map (elementaryGroup_le_autGroup hu)

/-- Adding an element of positive degree to a grading does not change its filtration. -/
theorem degreeGE_add (hm : m ∈ L.degreeGE h 1) (j : ℤ) :
    L.degreeGE (h + m) j = L.degreeGE h j := by
  obtain ⟨u, hu, eq⟩ := graded.exists_mulVec_eq_add hm
  rw [← eq, degreeGE, ← map_degrees (elementaryGroup_le_autGroup hu)]
  exact map_eq_of_mem_elementaryGroup hu fun _ ha _ hw ↦ lie_mem_degrees ha hw

end LieLattice.IsGradingElement
