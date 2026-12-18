import Lib.StableReduction.Models.Tree
import Lib.StableReduction.Stability.Dualising

/-!
# Stable reduction of tame covers of the line

This file proves the stable reduction theorem for curves with a tame map to the line, and so for all
curves in residue characteristic zero. Here `L / K` is a function field of one variable of genus
`g`, `K` is algebraically closed with a valuation ring `W`, and `T` is a finite set of marked
places. A normal model over `W` is semistable if the logarithmic dualising sheaf `ω(T)` has a
generator at each closed point (`IsDualisingGeneratorAt`), and stable if also `ω(T)` has positive
degree on each component. A nonconstant `x ∈ L` is tame if `[L : K(x)]!` is a unit of `W`.

If some `x` is tame and `2g - 2 + #T > 0`, there is a stable model (`exists_isStable_of_tame`). Let
the `b i` include the finite branch values of `x` and its finite values on `T`. The model of their
tree (`IsBranchSet.treeModel`) is semistable for the places above the `b i` and above infinity, as
some `dx / (x - b i)` generates at each point. So it is semistable for their subset `T`.
Contracting a component where `ω(T)` has degree at most zero preserves semistability, so a minimal
semistable model is stable. It is used in `Families.Atlas` and in `Lib.CurveFamily`.

Reference: Temkin, Stable modification of relative curves, 2010, Thm 1.5; Arzdorf, Wewers, arXiv
1211.4624, §1.3, Thm 2.10; Deligne, Mumford, Publ. Math. IHÉS 36, 1969.
-/

open IsLocalRing FunctionField Module IntermediateField

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K}
  [Field L] [Algebra K L] [IsFunctionField K L]

/-! ### Semistable reduction -/

namespace IsBranchSet

variable {x : L} {σ : Type*} [Finite σ] {b : σ → K}

/-- The places above the `b i` and above infinity: the zeros and poles of the `x - b i`. -/
def marks (_ : IsBranchSet x b) : Finset (Place K L) :=
  (Set.finite_iUnion fun i ↦ (div K (x - algebraMap K L (b i))).support.finite_toSet).toFinset

variable (hb : IsBranchSet x b)

omit [IsAlgClosed K] in
theorem mem_marks {Q : Place K L} : Q ∈ hb.marks ↔ ∃ i, Q.ord (x - algebraMap K L (b i)) ≠ 0 := by
  simp [marks]

variable [Nontrivial σ] (tame : W.valuation (finrank K⟮x⟯ L).factorial = 1)
include tame

/-- Let `[L : K(x)]!` be a unit of `W`, and mark the places above infinity and above the values
`b l`, which include the branch values of `x`. At a point `p` of their model (`treeModel`) where
`b i` is nearest, so that all `(x - b i) / (x - b l)` lie in `p`, the form `dx / (x - b i)`
generates the logarithmic dualising sheaf. -/
theorem isDualisingGeneratorAt {p : Subalgebra W L} {i : σ}
    (nearest : ∀ l, (x - algebraMap K L (b i)) / (x - algebraMap K L (b l)) ∈ p) :
    (hb.treeModel W).IsDualisingGeneratorAt hb.marks p
      ((x - algebraMap K L (b i))⁻¹ • diff K x) := by
  classical
  have := NeZero.mk (W.ne_zero_of_valuation_eq_one tame)
  have hx := hb.transcendental
  have dx_ne := hx.diff_ne_zero
  set z := x - algebraMap K L (b i)
  have ne : z ≠ 0 := sub_algebraMap_ne_zero_of_transcendental hx _
  have log (U) : IsIntegralLogForm U (z⁻¹ • diff K x) :=
    ⟨1, one_mem U, z, by simp [z, diff_sub_algebraMap]⟩
  refine ⟨smul_ne_zero (inv_ne_zero ne) dx_ne, fun Q hQ ↦ ?orders, fun V hV on ↦ ?norms,
    fun U _ ↦ log U⟩
  case orders =>
    simp only [Q.ordForm_smul (inv_ne_zero ne) dx_ne, Q.1.ord_inv]
    by_cases zero : Q.ord z = 0
    · -- If `z` is a unit at `Q`, then `x(Q)` is no `b l`. So `Q` is unmarked and unramified.
      obtain ⟨finite, other⟩ := (Q.ord_sub_algebraMap_eq_zero_iff hx _).1 zero
      have off (l) (above : Q ∈ fibre K x (b l)) : False :=
        other (hb.eq_of_div_mem above (hQ (nearest l)) ▸ above)
      have unmarked : Q ∉ hb.marks := by
        simpa [hb.mem_marks, Q.ord_sub_algebraMap_eq_zero_iff hx, finite] using off
      have unramified : Q.ordForm (diff K x) = 0 := hb.ordForm_diff_eq_zero finite off
      simp [zero, unmarked, unramified]
    · -- Otherwise `Q` is marked, and differentiating lowers the order by one, by tameness.
      rw [Q.ordForm_diff_of_tame zero, neg_add_eq_sub, sub_sub_cancel_left]
      simp [hb.mem_marks.2 ⟨i, zero⟩]
  case norms =>
    -- At a vertex through the point `|z|` is at most the radius, which is at most `|dx|`.
    obtain ⟨j, l, gauss⟩ := hb.mem_treeModel_components.1 hV
    have size : V.norm z ≤ V.formNorm (diff K x) := by
      grw [gauss.norm_le_of_div_mem (on (nearest j))]
      simpa [tame] using gauss.factorial_mul_le_formNorm dx_ne
    refine (log _).formNorm_le_one.antisymm ?_
    rwa [V.formNorm_smul, map_inv₀, one_le_inv_mul₀ (V.norm.pos_iff.2 ne)]

/-- If `x` is tame, the model of the tree is semistable for the places above the `b i` and above
infinity. -/
theorem isSemistable_treeModel : (hb.treeModel W).IsSemistable hb.marks := ⟨fun c _ ↦
  have ⟨_, nearest⟩ := hb.exists_nearest W c.ring
  ⟨_, hb.isDualisingGeneratorAt tame nearest⟩⟩

end IsBranchSet

/-- **Semistable reduction** of a tame cover of the line. If `[L : K(x)]!` is a unit of `W` for some
nonconstant `x`, then for every finite set `T` of marked places there is a semistable model. -/
theorem exists_isSemistable {x : L} (hx : Transcendental K x)
    (tame : W.valuation (finrank K⟮x⟯ L).factorial = 1)
    (T : Finset (Place K L)) : ∃ M : Model W L, M.IsSemistable T := by
  -- Take the tree of a branch set that contains the finite values of `x` at `T`.
  classical
  obtain ⟨_, b, hb, -, values⟩ := exists_isBranchSet hx (T.image (·.value x))
  have marked : T ⊆ hb.marks := fun Q hQ ↦ by
    obtain ⟨i, eq⟩ := values (Finset.mem_image_of_mem _ hQ)
    exact hb.mem_marks.2 ⟨i, eq ▸ Q.ord_sub_value_ne_zero hx⟩
  exact ⟨_, (hb.isSemistable_treeModel tame).mono marked⟩

/-! ### Contracting a component -/

namespace Model

variable {M M' : Model W L} {T : Finset (Place K L)} {V : ConstantReduction W L} {b c : Branch W L}
  {θ η : Ω[L⁄K]}

/-- **The nodes of a contraction come from nodes.** Let the nodal model `M'` arise from the nodal
model `M` by contractions. Above each node `p` of `M'` lies a node `q` of `M`: the places above `q`
lie above `p`, and the generator of `ω` on `M'` at `p` generates `ω` on `M` at `q`. -/
theorem IsNodal.exists_mem_nodes_of_subset (hM' : M'.IsNodal) (hM : M.IsNodal)
    (le : M'.components ⊆ M.components) {p} (node : p ∈ M'.nodes) : ∃ q ∈ M.nodes, ∀ Q,
      M.sp Q = q → M'.sp Q = p ∧
        M.IsDualisingGeneratorAt ∅ (M.sp Q) (M'.dualisingForm ∅ (M'.sp Q)) := by
  -- Take the point `q` under a branch `b` through the node. The generator `θ` is a section on `M`,
  -- and it has a residue on `b`. So it generates at `q`.
  obtain ⟨b, hb, rfl⟩ := node.nonempty
  let θ := M'.dualisingForm ∅ (M'.point b)
  have hθ : M'.IsDualisingGeneratorAt ∅ (M'.point b) θ := hM'.isDualisingGeneratorAt_dualisingForm b
  have above : M'.point b ≤ M.point b := localRing_mono le _
  have generates : M.IsDualisingGeneratorAt ∅ (M.point b) θ :=
    (hM.isDualisingGeneratorAt_dualisingForm b).of_res_ne_zero (le hb)
      (hθ.isDualisingSectionAt above) (hθ.res_ne_zero hb (.inl node))
  -- It has a pole on `b`, and a generator has poles only at nodes.
  have pole : b.2.ordForm (b.1.redForm θ) = -1 := (hθ.mem_nodes_iff hb).1 node
  refine ⟨M.point b, (generates.mem_nodes_iff (le hb)).2 pole, fun Q hQ ↦ ?_⟩
  have hQ' : M'.sp Q = M'.point b := sp_eq_point_iff.2 (.trans above (sp_eq_point_iff.1 hQ))
  exact ⟨hQ', by rwa [hQ, hQ']⟩

variable [DecidableEq (ConstantReduction W L)] (contracted : M'.components = M.components.erase V)
include contracted

/-- Let `M'` arise from `M` by contracting `V`. A section of `ω(T)` at a point `p'` of `M'` that has
no pole along `V` is a section at every point `p` of `M` above. -/
theorem IsDualisingSectionAt.of_contraction {p p' : Subalgebra W L}
    (hη : M'.IsDualisingSectionAt T p' η) (integral : V.formNorm η ≤ 1) (above : p' ≤ p) :
    M.IsDualisingSectionAt T p η where
  formNorm_le_one V' hV' on := by
    obtain rfl | other := eq_or_ne V' V
    · exact integral
    · exact hη.formNorm_le_one V' (by simp [*]) (.trans above on)
  le_ordForm Q hQ := hη.le_ordForm Q (.trans above hQ)

namespace IsSemistable

variable (hM : M.IsSemistable T) (hV : V ∈ M.components) (nonpos : M.logDegree T V ≤ 0)
include hM hV nonpos

/-- Let `M` be semistable, with `ω(T)` of degree at most zero on the contracted component `V`. Let
`M'.point b`, the point under the branch `b`, be the image of `V`: its local ring lies in that of
`V`. If some section `η` of `ω(T)` at this point does not vanish along `V`, that is, has norm at
least one there (`formNorm`; a pole is allowed), then `ω(T)` has a generator at the point. -/
theorem exists_isDualisingGeneratorAt_of_one_le_formNorm
    (centre : (M'.point b : Set L) ⊆ V.ring) (hη : M'.IsDualisingSectionAt T (M'.point b) η)
    (large : 1 ≤ V.formNorm η) : ∃ θ, M'.IsDualisingGeneratorAt T (M'.point b) θ := by
  -- A multiple `θ = a η` with `a ∈ W` has norm one on `V`.
  obtain ⟨a, size⟩ := W.valuation_surjective (V.formNorm η)⁻¹
  lift a to W using W.mem_of_valuation_le_one a (size.trans_le (inv_le_one_of_one_le₀ large))
  let θ := algebraMap K L a • η
  have hθ : M'.IsDualisingSectionAt T (M'.point b) θ := hη.smul (algebraMap_mem _ a)
  have one : V.formNorm θ = 1 := by
    rw [V.formNorm_smul, V.norm_algebraMap, size, inv_mul_cancel₀ (one_pos.trans_le large).ne']
  -- The points of `V` lie above the image. The form is a section there, so it generates.
  have le : M'.components ⊆ M.components := by grind
  have above (P) := calc M'.point b
    _ ≤ M'.localRing V.ring := localRing_le_of_subset centre
    _ ≤ M'.point ⟨V, P⟩ := localRing_le_of_subset (localRing_subset_branch (by simp [contracted]) P)
    _ ≤ M.point ⟨V, P⟩ := localRing_mono le _
  have regular (P θ') (h : M.IsDualisingGeneratorAt T (M.point ⟨V, P⟩) θ') :
      formRatio θ θ' ∈ M.point ⟨V, P⟩ :=
    h.formRatio_mem (hθ.of_contraction contracted one.le (above P))
  have generates (P) : M.IsDualisingGeneratorAt T (M.point ⟨V, P⟩) θ := by
    obtain ⟨θ', h⟩ := hM.exists_isDualisingGeneratorAt ⟨V, P⟩ hV
    refine h.of_isUnitIn ?_
    simpa using hM.isUnitIn_of_logDegree_nonpos (y := 1) (n := 1) hV nonpos (by simpa) (by simpa) h
  -- Each valuation ring that contains the image contains one of these points.
  have near {U : ValuationSubring L} (hU : (M'.point b : Set L) ⊆ U) :
      ∃ P, (M.point ⟨V, P⟩ : Set L) ⊆ U := exists_point_subset_of_contraction contracted centre hU
  exact ⟨θ,
    { ne_zero := V.ne_zero_of_formNorm_eq_one one
      ordForm_eq Q hQ := (near hQ).elim (generates · |>.ordForm_eq Q)
      formNorm_eq_one V' hV' on := (near on).elim (generates · |>.formNorm_eq_one V' (le hV'))
      isIntegralLogForm U hU := (near hU).elim (generates · |>.isIntegralLogForm U) }⟩

/-- **Contraction of an unstable component.** If `M` is semistable and `ω(T)` has degree at most
zero on its component `V`, then the model `M'` obtained by contracting `V` is semistable. -/
theorem of_logDegree_nonpos : M'.IsSemistable T := by
  have le : M'.components ⊆ M.components := by grind
  refine ⟨fun b hb ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := hM.exists_isDualisingGeneratorAt b (le hb)
  obtain off | on := em' ((M.point b : Set L) ⊆ V.ring)
  · -- A point off `V` does not change.
    have same : M'.point b = M.point b := localRing_eq_of_contraction contracted b.liesOver off
    rw [same]
    exact ⟨θ, { hθ with formNorm_eq_one V' hV' := hθ.formNorm_eq_one V' (le hV') }⟩
  by_cases! size : ∃ η, M'.IsDualisingSectionAt T (M'.point b) η ∧ 1 ≤ V.formNorm η
  · obtain ⟨η, hη, large⟩ := size
    exact hM.exists_isDualisingGeneratorAt_of_one_le_formNorm contracted hV nonpos
      (.trans (localRing_mono le _) on) hη large
  -- Otherwise all sections at the image of `V` vanish along `V`. So they are sections at the points
  -- of `M` above, and they have simple poles.
  have above {η} (hη : M'.IsDualisingSectionAt T (M'.point b) η) {c}
      (same : M'.point c = M'.point b) : M.IsDualisingSectionAt T (M.point c) η :=
    hη.of_contraction contracted (size η hη).le (same.ge.trans (localRing_mono le _))
  have simple : M'.SectionsHaveSimplePoles T (M'.point b) := fun η hη c hc ↦
    hM.sectionsHaveSimplePoles c η (above hη hc.2) c ⟨le hc.1, rfl⟩
  -- The point is not special: a section with a residue on `b` would generate where `b` meets `V`.
  have ordinary : M'.point b ∉ M'.specialPoints T := fun special ↦ by
    obtain ⟨η, hη, residue⟩ := exists_isDualisingSectionAt_res_ne_zero hb special
    have generates := hθ.of_res_ne_zero (le hb) (above hη rfl) residue
    exact (size η hη).ne (generates.formNorm_eq_one V hV on)
  -- So it lies under a disc, where `du` generates.
  obtain ⟨u, _, disc, -⟩ := simple.exists_isResidueDisc hb (mt .inl ordinary)
  exact ⟨_, disc.isDualisingGeneratorAt (mt .inr ordinary)⟩

end IsSemistable

end Model

variable (T : Finset (Place K L)) (hg : 2 < 2 * genus K L + T.card)
include hg

/-- **Contraction to a stable model.** If `2g - 2 + #T > 0`, then some of the components of a
semistable model form a stable model. -/
theorem Model.IsSemistable.exists_isStable {N : Model W L} (hN : N.IsSemistable T) :
    ∃ M : Model W L, M.IsStable T ∧ M.components ⊆ N.components := by
  -- Take a minimal semistable model. A component `V` of degree at most zero is not the only one, as
  -- the total degree is positive. So it could be contracted.
  classical
  obtain ⟨M, ⟨hM, le⟩, minimal⟩ := exists_minimalFor_of_wellFoundedLT
    (fun M : Model W L ↦ M.IsSemistable T ∧ M.components ⊆ N.components)
    Model.components ⟨N, hN, subset_rfl⟩
  refine ⟨M, ⟨hM, fun V hV ↦ not_le.1 fun nonpos ↦ ?_⟩, le⟩
  have nonempty : (M.components.erase V).Nonempty := by
    refine Finset.nonempty_of_sum_ne_zero (f := M.logDegree T) ?_
    rw [Finset.sum_erase_eq_sub hV, hM.sum_logDegree]
    omega
  have smaller : (Model.ofFinset _ nonempty).IsSemistable T := hM.of_logDegree_nonpos rfl hV nonpos
  have subset := M.components.erase_subset V
  simpa using minimal ⟨smaller, subset.trans le⟩ subset hV

/-- **Stable reduction** of a tame cover of the line. If `2g - 2 + #T > 0` and `[L : K(x)]!` is a
unit of `W` for some nonconstant `x`, then the curve with the marked places `T` has a stable model
over `W`. -/
theorem exists_isStable_of_tame {x : L} (hx : Transcendental K x)
    (tame : W.valuation (finrank K⟮x⟯ L).factorial = 1) : ∃ M : Model W L, M.IsStable T :=
  have ⟨_, hN⟩ := exists_isSemistable hx tame T
  (hN.exists_isStable T hg).imp fun _ ↦ And.left

variable (W) in
/-- **Stable reduction** in residue characteristic zero. If `2g - 2 + #T > 0`, then the curve with
the marked places `T` has a stable model over `W`. -/
theorem exists_isStable [CharZero (ResidueField W)] : ∃ M : Model W L, M.IsStable T := by
  obtain ⟨x, hx⟩ := IsFunctionField.exists_isSeparating (k := K) (K := L)
  exact exists_isStable_of_tame T hg hx.transcendental
    (W.valuation_natCast_eq_one (Nat.factorial_ne_zero _))

end Curve
