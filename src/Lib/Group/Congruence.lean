import Lib.Group.IndexBound

/-!
# Congruence subgroups

Let `ρ` be a representation of a group by integral `n × n` matrices. The principal congruence
subgroup of level `N` (`MonoidHom.congruenceSubgroup`) is the kernel of the reduction of `ρ` modulo
`N`. For `N > 0` it has index at most `N ^ n ^ 2` (`index_congruenceSubgroup_mem_Icc`).

As in Mathlib, `Γ.relIndex A` is the index of `Γ ∩ A` in `A`, and is `0` if that is infinite. The
result is used for arithmetic groups.
-/

open Matrix

namespace Subgroup

instance {G : Type*} [Group G] {H K : Subgroup G} [H.FiniteIndex] : H.IsFiniteRelIndex K :=
  isFiniteRelIndex_of_finiteIndex

/-- The index of `H ∩ K` in `K` is at most the index of `H`, if that is finite. -/
theorem relIndex_le_index {G : Type*} [Group G] {H K : Subgroup G} [H.FiniteIndex] :
    H.relIndex K ≤ H.index :=
  (relIndex_le_of_le_right le_top (by simpa using index_ne_zero)).trans_eq (relIndex_top_right H)

end Subgroup

/-- An integer matrix that is `1` modulo `N'` is `1` modulo every divisor `N` of `N'`. -/
theorem Matrix.map_intCast_eq_one_of_dvd {ι : Type} [DecidableEq ι] {g : Matrix ι ι ℤ} {N N' : ℕ}
    (dvd : N ∣ N') (level : g.map (Int.cast : ℤ → ZMod N') = 1) :
    g.map (Int.cast : ℤ → ZMod N) = 1 := by
  simpa [Function.comp_def, -ZMod.castHom_apply] using
    congr(($level).map (ZMod.castHom dvd (ZMod N)))

namespace MonoidHom

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι ℤ} {N N' : ℕ}

variable (ρ N) in
/-- The principal congruence subgroup of level `N` for a representation `ρ` by integral matrices:
the elements `γ` such that `ρ γ` is congruent to the identity modulo `N`. -/
def congruenceSubgroup : Subgroup G :=
  ((Int.castRingHom (ZMod N)).mapMatrix.toMonoidHom.comp ρ).ker

instance : (ρ.congruenceSubgroup N).Normal := normal_ker _

theorem mem_congruenceSubgroup_iff {γ : G} :
    γ ∈ ρ.congruenceSubgroup N ↔ ∀ i j, (N : ℤ) ∣ (ρ γ - 1) i j := by
  simp [congruenceSubgroup, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Matrix.ext_iff, sub_eq_zero,
    Matrix.one_apply]

/-- If `N ∣ N'`, the congruence subgroup of level `N'` lies in that of level `N`. -/
theorem congruenceSubgroup_anti (dvd : N ∣ N') : ρ.congruenceSubgroup N' ≤ ρ.congruenceSubgroup N :=
  fun _ ↦ map_intCast_eq_one_of_dvd dvd

/-- The principal congruence subgroup of level `N > 0` has finite index, at most the number of
matrices modulo `N`. -/
theorem index_congruenceSubgroup_mem_Icc (pos : 0 < N) :
    (ρ.congruenceSubgroup N).index ∈ Set.Icc 1 (N ^ Fintype.card ι ^ 2) := by
  have : NeZero N := ⟨pos.ne'⟩
  have count : Nat.card (Matrix ι ι (ZMod N)) = N ^ Fintype.card ι ^ 2 := by
    simp [Matrix, ← pow_mul, sq]
  rw [← count]
  exact Subgroup.index_mem_Icc_of_fibers (fun γ ↦ (ρ γ).map (↑)) fun _ _ same ↦ (eq_iff _).1 same

instance [NeZero N] : (ρ.congruenceSubgroup N).FiniteIndex :=
  ⟨Nat.ne_zero_iff_zero_lt.2 (index_congruenceSubgroup_mem_Icc (NeZero.pos N)).1⟩

end MonoidHom
