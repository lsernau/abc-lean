import Lib.StableReduction.Stability.LogCanonical

/-!
# Semistable models

This file describes the points of the special fibre of a semistable model of a marked curve. Let `L`
be a function field in one variable over an algebraically closed field `K`, `M` a normal model over
a valuation ring `W` of `K`, and `T` a finite set of places, the marks. A branch is a place of the
function field of a component of the special fibre. The model is semistable (`IsSemistable`) if at
every closed point the dualising sheaf `ω(T)` has a generator that is, at each valuation ring
centred there, an integral multiple of some `du / u`.

Then a node lies on exactly two branches (`IsSemistable.branchesAt_eq`), the marks
specialise to smooth points (`IsSemistable.notMem_nodes`), and the model is also
semistable for any subset of the marks (`IsSemistable.mono`). The first two facts come from
`Lib.StableReduction.Stability.LogCanonical`; for the third, the differential of a uniformiser is a
generator at a point whose mark is dropped. A generator is chosen at each point (`dualisingForm`).
The results are used in `Lib.StableReduction.Stability.Dualising`.
-/

open IsLocalRing Module FunctionField

namespace Curve.Model

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]
  [IsFunctionField K L] {M : Model W L} {T T' : Finset (Place K L)} {b b' : Branch W L}

variable (M T) in
/-- A model has finitely many special points. -/
theorem finite_specialPoints : (M.specialPoints T).Finite :=
  M.finite_nodes.union (T.finite_toSet.image _)

variable (M T) in
/-- A chosen differential that generates the logarithmic dualising sheaf `ω(T)` at the point `p`. It
is arbitrary if there is no generator. -/
noncomputable def dualisingForm (p : Subalgebra W L) : Ω[L⁄K] :=
  Classical.epsilon (M.IsDualisingGeneratorAt T p)

variable (M) in
/-- The function `x` is a uniformiser of the branches at the closed point with local ring `p`: it
has a simple zero on each branch of the special fibre through the point. It is not asked to lie in
`p`. At a node `u v = c` an example is `u + v`. -/
def IsBranchUniformizer (p : Subalgebra W L) (x : L) : Prop :=
  ∀ b ∈ M.branchesAt p, b.ord x = 1

namespace IsSemistable

variable (hM : M.IsSemistable T)
include hM

/-- On a semistable model the chosen form generates `ω(T)` at the point under any branch `b`, even
if the Gauss point of `b` is not a component. -/
theorem isDualisingGeneratorAt_dualisingForm (b : Branch W L) :
    M.IsDualisingGeneratorAt T (M.point b) (M.dualisingForm T (M.point b)) := by
  obtain ⟨c, hc, same⟩ := M.branchesAt_nonempty b
  exact Classical.epsilon_spec (same ▸ hM.exists_isDualisingGeneratorAt c hc)

/-- On a semistable model the chosen form generates `ω(T)` at the specialisation of any place. -/
theorem isDualisingGeneratorAt_sp (Q : Place K L) :
    M.IsDualisingGeneratorAt T (M.sp Q) (M.dualisingForm T (M.sp Q)) :=
  have ⟨b, _, point_eq⟩ := M.exists_point_eq_sp Q
  point_eq ▸ hM.isDualisingGeneratorAt_dualisingForm b

/-- At every point of a semistable model the reductions of the local sections of `ω(T)` have at most
simple poles on the branches. -/
theorem sectionsHaveSimplePoles (b : Branch W L) : M.SectionsHaveSimplePoles T (M.point b) :=
  (hM.isDualisingGeneratorAt_dualisingForm b).sectionsHaveSimplePoles

/-- On a semistable model, two distinct branches through a point are all the branches through it. -/
theorem branchesAt_eq (hb : b.1 ∈ M.components)
    (hb' : b' ∈ M.branchesAt (M.point b)) (ne : b' ≠ b) :
    M.branchesAt (M.point b) = {b, b'} :=
  have ⟨_, hθ⟩ := hM.exists_isDualisingGeneratorAt b hb
  (hθ.branchesAt_subset hb hb' (.inr ne)).antisymm (Set.pair_subset ⟨hb, rfl⟩ hb')

/-- At most two branches pass through a point of a semistable model. -/
theorem ncard_branchesAt_le_two (p : Subalgebra W L) : (M.branchesAt p).ncard ≤ 2 := by
  obtain single | ⟨c, hc, b, ⟨hb, rfl⟩, ne⟩ := (M.branchesAt p).subsingleton_or_nontrivial
  · exact ((Set.ncard_le_one single.finite).2 single).trans one_le_two
  · rw [hM.branchesAt_eq hb hc ne, Set.ncard_pair ne.symm]

/-- On a semistable model the marks specialise to smooth points. -/
theorem notMem_nodes {p} (marked : p ∈ M.sp '' T) : p ∉ M.nodes := by
  rintro ⟨c, hc, b, ⟨hb, rfl⟩, ne⟩
  obtain ⟨θ, hθ⟩ := hM.exists_isDualisingGeneratorAt b hb
  exact ne (by simpa using hθ.branchesAt_subset hb ⟨hb, rfl⟩ (.inl marked) hc)

/-- At every point `p` of a semistable model some regular function has zeros of given orders
`r > 0` on the branches through `p` and vanishes at the marks specialising to `p`. If no branch
passes through `p`, take zero. -/
theorem exists_ord_eq_vanishing_on_marks (p : Subalgebra W L) {r : Branch W L → ℤ}
    (pos : ∀ c, 0 < r c) :
    ∃ x ∈ p, (∀ c ∈ M.branchesAt p, c.ord x = r c) ∧ ∀ Q ∈ T, M.sp Q = p → Q.1 x < 1 := by
  obtain empty | ⟨b, -, rfl⟩ := (M.branchesAt p).eq_empty_or_nonempty
  · exact ⟨0, zero_mem p, by simp [empty]⟩
  · exact (hM.sectionsHaveSimplePoles b).exists_ord_eq_vanishing_on_marks pos

/-- At every point of a semistable model the local ring holds a uniformiser of the branches. -/
theorem exists_isBranchUniformizer (p : Subalgebra W L) : ∃ x : p, M.IsBranchUniformizer p x :=
  have ⟨x, mem, simple, _⟩ := hM.exists_ord_eq_vanishing_on_marks p fun _ ↦ one_pos
  ⟨⟨x, mem⟩, simple⟩

/-- **A semistable model stays semistable with fewer marks**: if it is semistable for `T`, it is so
for every subset of `T`. -/
theorem mono (subset : T' ⊆ T) : M.IsSemistable T' := by
  -- The generator changes only at the smooth points that lose their mark.
  refine ⟨fun b hb ↦ ?_⟩
  by_cases! lost : ∃ Q ∈ T, M.sp Q = M.point b ∧ Q ∉ T'
  · -- The point lies under a disc whose centre `P` is the only mark, so no mark is left.
    obtain ⟨Q, hQ, sp_eq, lost⟩ := lost
    obtain ⟨u, P, disc, centre⟩ := (hM.sectionsHaveSimplePoles b).exists_isResidueDisc hb
      (hM.notMem_nodes ⟨Q, hQ, sp_eq⟩)
    exact ⟨_, disc.isDualisingGeneratorAt fun ⟨R, hR, near⟩ ↦
      lost (by rwa [centre Q hQ sp_eq, ← centre R (subset hR) near])⟩
  · -- The places of `T` and of `T'` through the point are the same, so the generator stays.
    obtain ⟨θ, hθ⟩ := hM.exists_isDualisingGeneratorAt b hb
    refine ⟨θ, { hθ with ordForm_eq Q hQ := ?_ }⟩
    grind [hθ.ordForm_eq Q hQ, sp_eq_point_iff.2 hQ, Divisor.ofSet_coe_apply]

/-- A semistable model is nodal, that is, semistable for the empty set of marks. -/
theorem isNodal : M.IsNodal := hM.mono T.empty_subset

end IsSemistable

end Curve.Model
