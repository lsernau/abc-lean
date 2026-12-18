import Lib.Lie.Automorphism.InnerGroup
import Lib.Lie.Norm.Basic
import Lib.Lie.Nilpotent.Morozov

/-!
# Subalgebras on which the Killing form is nondegenerate

The ambient Lie algebra `Kⁿ` has integer structure constants, and `K` has characteristic zero. Let
its Killing form be nondegenerate, also on the subspace `V`, and let the semisimple element `a`
normalise `V`. Then the form is nondegenerate on the centraliser of `a` in `V`
(`IsKilling.nondegenerateOn_inf_kerAd`). For a subalgebra `V` this centraliser is then reductive, by
`reductive_of_nondegenerateOn` of `Lib.Lie.Subalgebra.Semisimple`. An element that normalises a
semisimple subalgebra, has integer degrees on it and does not centralise it has a negative degree
there (`IsSemisimpleSubalgebra.exists_neg_mem_degreePart`).

Reference: Bourbaki, Groupes et algèbres de Lie, I §6.4.
-/

open Matrix Submodule

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K]
  {V : Submodule K (Fin n → K)} {a : Fin n → K}

/-- `a` centralises `V` if and only if `V` lies in the part of degree zero for `a`. -/
theorem mem_centralizer_iff_le_degreePart : a ∈ V.centralizer ↔ V ≤ L.degreePart a 0 := by
  simp [mem_transporter', IsConcreteLE.le_iff, mem_degreePart]

variable [CharZero K]

/-- A semisimple subalgebra with degrees `≥ 0` for `a` has no nonzero vector of degrees `≥ 1`, as
such a vector is orthogonal to it. -/
theorem IsSemisimpleSubalgebra.disjoint_degreeGE_one (hV : L.IsSemisimpleSubalgebra V)
    (nonneg : V ≤ L.degreeGE a 0) : Disjoint V (L.degreeGE a 1) :=
  hV.nondegenerate.mono_right fun _ hx ↦
    mem_killingPerp.2 fun _ hy ↦ killing_eq_zero_of_mem_degrees (nonneg hy) hx

omit [CharZero K] in
/-- If `a` normalises `V`, the projection onto `V` keeps the degrees for `a`. -/
theorem proj_mem_degrees (normal : a ∈ V.normalizer) {S x} (hx : x ∈ L.degrees a S) :
    L.proj V *ᵥ x ∈ V ⊓ L.degrees a S :=
  ⟨orthogonalProj_mem x, mulVec_mem_degrees (commute_ad_proj normal).symm hx⟩

/-- Let `a` normalise the semisimple subalgebra `V`, with integer degrees on it. If `a` does not
commute with `V`, a negative degree occurs in `V`. -/
theorem IsSemisimpleSubalgebra.exists_neg_mem_degreePart (hV : L.IsSemisimpleSubalgebra V) {S}
    (graded : V ≤ L.degrees a S) (normal : a ∈ V.normalizer) (moves : a ∉ V.centralizer) :
    ∃ j < 0, ∃ x ∈ V ⊓ L.degreePart a j, x ≠ 0 := by
  -- Otherwise the projection onto `V` kills the negative degrees and keeps the others.
  contrapose! moves with none
  have parts : L.degrees a S ≤ (L.degreeGE a 0).comap (L.proj V).mulVecLin := by
    refine degrees_le.2 fun j _ x hx ↦ ?_
    obtain neg | nonneg := lt_or_ge j 0
    · simp [none j neg _ (proj_mem_degrees normal hx)]
    · exact mem_degrees_of_subset (proj_mem_degrees normal hx).2
  -- So `V` has degrees `≥ 0`, and `[a, V]` has degrees `≥ 1`.
  have nonneg : V ≤ L.degreeGE a 0 := fun x hx ↦ by
    simpa [hV.nondegenerate.orthogonalProj_eq_self_iff.2 hx] using parts (graded hx)
  exact fun x hx ↦
    (hV.disjoint_degreeGE_one nonneg).le_bot ⟨normal x hx, lie_mem_degreeGE_one (nonneg hx)⟩

variable (hL : L.IsKilling)
include hL

/-- Let the Killing form be nondegenerate, and let the semisimple element `a` normalise `V`. If the
form is nondegenerate on `V`, then it is so on the centraliser of `a` in `V`. -/
theorem IsKilling.nondegenerateOn_inf_kerAd (hV : (L.killing K).NondegenerateOn V)
    (semisimple : Module.End.IsSemisimple (L.ad K a).mulVecLin) (normal : a ∈ V.normalizer) :
    (L.killing K).NondegenerateOn (V ⊓ L.kerAd a) := disjoint_def.2 fun y hy perp ↦ by
  -- A vector `y` of the radical is orthogonal to each `b` that commutes with `a`, as it is to the
  -- projection of `b` to `V`. So it lies in the range of `ad a`.
  obtain ⟨w, rfl⟩ := exists_lie_eq_of_killing_eq_zero (e := a) hL fun b hb ↦ by
    rw [killing_comm, ← hV.dotProduct_orthogonalProj hy.1, killing_comm]
    exact mem_killingPerp.1 perp _ (proj_mem_inf_kerAd normal hb)
  simpa using semisimple.apply_eq_zero_of_apply_apply (v := w) (by simpa using hy.2)

end LieLattice
