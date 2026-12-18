import Lib.Hermitian.Adele.ProfiniteMatrix
import Lib.Lie.Lattice.StructureConstants
import Lib.Hermitian.Adele.Level
import Lib.NumberField.Adelic.Matrix

/-!
# Lie lattices of the same genus

This file shows that the translate of a Lie lattice by an adelic automorphism is a Lie lattice of no
larger discriminant. A Lie lattice `L` is a Lie algebra structure on `ℤⁿ`, and its discriminant is
the determinant of its Killing form, here nonzero. Let `a` be an automorphism of `L` over the finite
adeles.

Then the lattice `a⁻¹ ℤ̂ⁿ ∩ ℚⁿ` has a basis `β`, and it is a Lie lattice whose discriminant is at
most that of `L` in absolute value (`LieLattice.IsKilling.exists_isHom_det_le`). The reason is that
the structure constants in the basis `β` are those in the basis `a β ∈ GLₙ(ℤ̂)`, so lie in `ℤ`. This
is used for the finiteness of the class number in `Lib.Hermitian.Adele.ClassNumber`.
-/

open Matrix FiniteAdele

/-- Let `L` have a nondegenerate Killing form, and let `a` be an automorphism of `L` over the finite
adeles. Then some `β ∈ GLₙ(ℚ)` with `a β ∈ GLₙ(ℤ̂)` is a homomorphism over `ℚ` to `L` from a Lie
lattice whose Killing form has a determinant at most that of `L` in absolute value. -/
theorem LieLattice.IsKilling.exists_isHom_det_le {n : ℕ} {L : LieLattice n} (hL : L.IsKilling)
    {a} (aut : a ∈ L.autGroup FiniteAdele) :
    ∃ β : GL (Fin n) ℚ, a * β.toAdelic ∈ FiniteAdele.congruenceSubgroup _ 1 ∧ ∃ L' : LieLattice n,
      L'.IsHom L β.1 ∧ (L'.killing ℤ).det.natAbs ≤ (L.killing ℤ).det.natAbs := by
  -- Let `a β = u` be integral. As `a` fixes the table of `L`, the tables in the bases `β` and `u`
  -- agree. So they come from one table `c` over `ℤ`, which defines `L'`.
  obtain ⟨u, β, integral : u.map ofProfinite = a * β.toAdelic⟩ := a.exists_mul_map_ofRat_eq
  have same : (β⁻¹ • L.table ℚ).map ofRat = (u⁻¹ • L.table ProfiniteInt).map ofProfinite := by
    simp only [StructureConstants.map_smul, map_table, map_inv, integral, _root_.mul_inv_rev,
      mul_smul, smul_table_eq_iff.2 (inv_mem aut)]
  choose c rational profinite using fun a i j ↦
    exists_intCast_of_ofRat_eq_ofProfinite (congrFun₃ same a i j)
  have table : β • StructureConstants.map c (Int.castRingHom ℚ) = L.table ℚ :=
    smul_eq_iff_eq_inv_smul β |>.2 (funext₃ rational).symm
  obtain ⟨L', rfl, hom⟩ := exists_isHom_of_intCast
    ((linearIndependent_cols_of_isUnit β.isUnit).restrict_scalars' ℤ)
    (StructureConstants.smul_eq_iff.1 table)
  -- The discriminant of `L'` divides that of `L` in `ℤ̂`.
  have table' : u⁻¹ • L.table ProfiniteInt = L'.table _ := funext₃ profinite
  have ratio : u⁻¹.1.det ^ 2 * (L'.killing ℤ).det = (L.killing ℤ).det := by
    simpa only [killing_table, det_killing_eq_intCast _ ProfiniteInt] using
      StructureConstants.det_sq_mul_det_killing table'
  exact ⟨β, integral.subst (map_ofProfinite_mem_congruenceSubgroup_one u), L', hom,
    Int.natAbs_le_of_dvd_ne_zero (ProfiniteInt.intCast_dvd_iff.1 (Dvd.intro_left _ ratio)) hL⟩
