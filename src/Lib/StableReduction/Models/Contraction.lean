import Lib.StableReduction.Models.Differential

/-!
# Contracting components of a model

This file contracts any proper subset of the components of the special fibre of a model. `L / K` is
a function field in one variable, `K` is algebraically closed, and `M` is a normal model of `L / K`
over a valuation ring `W` of `K`. Components are recorded as constant reductions (valuation rings of
`L` over `W` with transcendental residue extension), and closed points by their local rings.

Every finite nonempty set of constant reductions is the set of components of a model
(`Model.ofFinset`). For one of them take a function with a pole only above a general point; it
reduces to a pole of the same order, so by the fundamental inequality the function has no other
Gauss point. If the valuation ring of every branch contains one of two functions (they have no
common pole, even on the special fibre), then their sum has the Gauss points of its terms
(`isGauss_add`), so the constant reductions can be added one at a time (`exists_mem_iff_isGauss`).
In particular the Gauss points of finitely many functions, not all constant, form a model
(`Model.ofFamily`). Contracting components changes no point that lies off them
(`Model.localRing_eq_of_forall_mem`). This is how `Stability.Existence` makes a semistable model
stable. It also shows that a residue disc is one on the model of its Gauss point alone
(`IsResidueDisc.model`).

Reference: Green, Recent results in the theory of constant reductions, JTNB 1991, Thm 2.1 (from
Green, Matignon, Pop, On valued function fields II, 1990) and 7.1, Contraction Lemma.
-/

open FunctionField IsLocalRing WithZero

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]

/-! ### The model with given components -/

variable [IsFunctionField K L] {M : Model W L} {b : Branch W L}

namespace Model

/-- Each constant reduction `V` is the only Gauss point of some function. -/
theorem _root_.Curve.ConstantReduction.exists_eq_iff_isGauss (V : ConstantReduction W L) :
    ∃ f, ∀ V', V' = V ↔ V'.IsGauss f := by
  -- Take a residue disc above a point `P` of `V`, and `f = u ^ (-k) + ⋯` with no pole but its
  -- centre `Q`. Its reduction has a pole of the same order.
  obtain ⟨M, hV⟩ := V.exists_model_mem_components
  obtain ⟨P, a, Q, disc⟩ :=
    (eventually_exists_isResidueDisc hV V.isSeparating_red_separatingLift).exists
  let k := 2 * genus K L + 1
  obtain ⟨f, integral, monic⟩ := disc.exists_isMonic (k := k) (by omega)
  have pole : P.ord (V.red f) = -k :=
    ((P.isExpansionAlong_expansion ..).order_map _).symm.trans
      ((disc.startsWith_redExpansion monic integral).order_eq one_ne_zero)
  have gauss : V.IsGauss f := P.transcendental_of_ord_ne_zero (by omega)
  -- This pole uses up the degree `k` of `f`.
  have degree : (poles K f).deg ≤ (poles (ResidueField W) (V.red f)).deg := by
    rw [deg_poles_eq_finrank, deg_poles_eq_finrank, monic.finrank_eq Q.deg_eq_one]
    simpa [pole] using P.abs_ord_le_finrank (V.red f)
  -- So a further Gauss point `V'` would contradict the fundamental inequality.
  refine ⟨f, fun V' ↦ ⟨(· ▸ gauss), fun gauss' ↦ by_contra fun ne ↦ ?_⟩⟩
  classical
  have le : ∑ U ∈ {V', V}, (poles (ResidueField W) (U.red f)).deg ≤ (poles K f).deg :=
    sum_deg_poles_red_le gauss.transcendental (by simp [*])
  rw [Finset.sum_pair ne] at le
  linarith [deg_poles_pos gauss']

/-- The model whose only component is the constant reduction `V`. -/
@[simps]
def _root_.Curve.ConstantReduction.model (V : ConstantReduction W L) : Model W L where
  components := {V}
  components_nonempty := by simp
  exists_mem_components_iff := by simpa using V.exists_eq_iff_isGauss

/-- On the model of `V` a valuation ring that contains `W` contains the local ring at some place of
the residue field of `V`. -/
theorem _root_.Curve.ConstantReduction.exists_point_subset (V : ConstantReduction W L)
    {U : ValuationSubring L} (hU : U.IsOver W) :
    ∃ P, (V.model.point ⟨V, P⟩ : Set L) ⊆ U := by
  obtain ⟨⟨_, P⟩, mem, subset⟩ := V.model.exists_point_subset hU
  obtain rfl := Finset.mem_singleton.1 mem
  exact ⟨P, subset⟩

/-- Let two functions have no common pole: the valuation ring of each branch contains one of them.
Then the Gauss points of their sum are those of the two functions. -/
theorem _root_.Curve.isGauss_add {p q : L} (cover : ∀ b : Branch W L, p ∈ b.ring ∨ q ∈ b.ring)
    {V : ConstantReduction W L} : V.IsGauss (p + q) ↔ V.IsGauss p ∨ V.IsGauss q := by
  -- One term is regular at a branch. So the sum is integral on the component with a pole at the
  -- branch if and only if the other term is.
  have pole (b : Branch W L) : p + q ∈ b.1.ring ∧ p + q ∉ b.ring ↔
      p ∈ b.1.ring ∧ p ∉ b.ring ∨ q ∈ b.1.ring ∧ q ∉ b.ring := by
    obtain mem | mem := cover b <;>
      simp [add_mem_cancel_left, add_mem_cancel_right, mem, b.ring_le_component_ring mem]
  simpa [V.isGauss_iff_exists_notMem, exists_or] using exists_congr (pole ⟨V, ·⟩)

/-- Any finite nonempty set `S` of constant reductions is the set of Gauss points of a function `s`,
that is, of the constant reductions at which `s` has transcendental residue. -/
theorem _root_.Curve.exists_mem_iff_isGauss {S : Finset (ConstantReduction W L)} (hS : S.Nonempty) :
    ∃ s, ∀ V, V ∈ S ↔ V.IsGauss s := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton V => exact V.model.exists_mem_components_iff
  | cons V S _ hS ih =>
  -- Let `p` have the Gauss points `S` and be integral at `V`. On the model `M` of `V` it is regular
  -- at almost all points.
  obtain ⟨p, integral, hp⟩ := (mk S hS ih).exists_mem_isNormalizationAlong V.ring
  let M := V.model
  have finite : {P | p ∉ M.point ⟨V, P⟩}.Finite :=
    eventually_mem_point (by simp [M]) (localRing_subset V.liesOver integral)
  -- Let `q` have the only Gauss point `V` and be regular at the remaining points.
  obtain ⟨q, hq, no_pole⟩ := M.exists_isNormalizationAlong_mem_point (finite.image (⟨V, ·⟩))
  have regular (P) : q ∈ M.point ⟨V, P⟩ ∨ p ∈ M.point ⟨V, P⟩ :=
    or_iff_not_imp_right.2 fun pole ↦ no_pole _ ⟨P, pole, rfl⟩
  -- Each branch is centred at a point of `M`, so there is no common pole. Take the sum.
  have cover (b : Branch W L) : q ∈ b.ring ∨ p ∈ b.ring := by
    obtain ⟨P, subset⟩ := V.exists_point_subset b.liesOver.algebraMap_mem
    exact (regular P).imp (subset ·) (subset ·)
  exact ⟨q + p, by simp [isGauss_add cover, ← hp.mem_components_iff, ← hq.mem_components_iff, M]⟩

/-- **Contraction.** The model whose components are a given finite nonempty set of constant
reductions. It arises from a larger model by contracting all other components. -/
@[simps]
def ofFinset (S : Finset (ConstantReduction W L)) (nonempty : S.Nonempty) : Model W L where
  components := S
  components_nonempty := nonempty
  exists_mem_components_iff := exists_mem_iff_isGauss nonempty

variable (W) in
/-- The model of finitely many functions `f i`, not all constant: its components are the Gauss
points of the `f i`. It is the normalisation in `L` of the closure of their image in a product of
lines over `W`. -/
def ofFamily {ι : Type*} [Finite ι] (f : ι → L) (nonconstant : ∃ i, Transcendental K (f i)) :
    Model W L :=
  ofFinset (Set.finite_iUnion fun i ↦ finite_setOf_isGauss (f i)).toFinset <| by
    simpa using! nonconstant.imp fun _ ↦ exists_isGauss W

@[simp]
theorem mem_ofFamily_components {ι : Type*} [Finite ι] {f : ι → L} {nonconstant}
    {V : ConstantReduction W L} :
    V ∈ (ofFamily W f nonconstant).components ↔ ∃ i, V.IsGauss (f i) := by
  simp [ofFamily]

/-- On the model of the functions `f i`, each of them is regular at the centre of every valuation
ring that contains it. -/
theorem mem_localRing_ofFamily {ι : Type*} [Finite ι] {f : ι → L} {nonconstant}
    {U : ValuationSubring L} (i : ι) (mem : f i ∈ U) :
    f i ∈ (ofFamily W f nonconstant).localRing U :=
  mem_localRing_of_mem_morphisms (fun _ gauss ↦ mem_ofFamily_components.2 ⟨i, gauss⟩) mem

/-! ### The points of a contraction -/

variable {M' : Model W L} {U : ValuationSubring L} {V : ConstantReduction W L}
  {f u : L} {Q : Place K L}

section Subset

variable (le : M'.components ⊆ M.components)
include le

omit [IsAlgClosed K] [IsFunctionField K L] in
/-- If the components of `M'` are among those of `M`, then at the centre of each valuation ring the
local ring of `M'` is contained in that of `M`. -/
theorem localRing_mono (U : ValuationSubring L) : M'.localRing U ≤ M.localRing U :=
  have generators : ↑U ∩ M'.morphisms ⊆ M.localRing U :=
    fun _ ⟨mem, hg⟩ ↦ mem_localRing_of_mem_morphisms (fun V gauss ↦ le (hg V gauss)) mem
  localAt_le_localAt (integralOver_le generators)

/-- Let the components of `M'` be among those of `M`. The centre of a valuation ring over `W` does
not change if all components through it are kept. -/
theorem localRing_eq_of_forall_mem (hU : U.LiesOver W)
    (kept : ∀ V ∈ M.components, (M.localRing U : Set L) ⊆ V.ring → V ∈ M'.components) :
    M'.localRing U = M.localRing U :=
  -- Apply Zariski's main theorem. A kept component that dominates the image is equal to it.
  have ge : M.localRing U ≤ M'.localRing U :=
    (M.localRing_le_or_exists_dominates hU (dominates_localRing hU)).elim id
      fun ⟨V, hV, through, dominates⟩ ↦
        through.trans (coe_localRing_eq (kept V hV through) dominates).ge
  (localRing_mono le U).antisymm ge

end Subset

section Contraction

variable [DecidableEq (ConstantReduction W L)] (contracted : M'.components = M.components.erase V)
include contracted

/-- Let `M'` arise from `M` by contracting the component `V`. A point off `V` does not change. -/
theorem localRing_eq_of_contraction (hU : U.LiesOver W) (off : ¬(M.localRing U : Set L) ⊆ V.ring) :
    M'.localRing U = M.localRing U :=
  -- The components through the point are not `V`, so they are kept.
  localRing_eq_of_forall_mem (by grind) hU fun V' hV' through ↦ by grind

/-- Let `M'` arise from `M` by contracting the component `V` to a closed point, so that `V` contains
the local ring of this point. A valuation ring that contains this local ring contains the local ring
of `M` at some point of `V`. -/
theorem exists_point_subset_of_contraction (image : (M'.point b : Set L) ⊆ V.ring)
    (hU : (M'.point b : Set L) ⊆ U) : ∃ P, (M.point ⟨V, P⟩ : Set L) ⊆ U := by
  -- Pass to a smaller ring `T` that is centred at the point. Its centre on `M` lies on `V`, since
  -- otherwise it does not change.
  obtain ⟨T, smaller, hT, same⟩ := exists_le_localRing_eq b.liesOver hU
  have through : (M.localRing T : Set L) ⊆ V.ring := by_contra fun off ↦
    off (by rwa [← localRing_eq_of_contraction contracted hT off, same])
  obtain ⟨P, below⟩ := exists_point_subset_of_localRing_subset hT through
  exact ⟨P, below.trans smaller⟩

end Contraction

/-! ### Residue discs on the model of their Gauss point -/

/-- Each place specialises to a place of the residue field of `V`, on the model of `V`. -/
theorem _root_.Curve.ConstantReduction.exists_sp_eq (V : ConstantReduction W L) (Q : Place K L) :
    ∃ P, V.model.sp Q = V.model.point ⟨V, P⟩ :=
  (V.exists_point_subset fun a ↦ Q.algebraMap_mem_ring a).imp fun _ ↦ sp_eq_point_iff.2

/-- **The maximum principle** off a residue disc. On the model of the Gauss point of `b`, let `Q` be
the centre of a residue disc above `b`. A function that is integral at the Gauss point and has no
pole off `Q` is regular at the closed point under every other branch of this Gauss point. -/
theorem IsResidueDisc.mem_point_of_ne (h : b.1.model.IsResidueDisc b u Q)
    (regular : f ∈ Q.affineRing) (integral : f ∈ b.1.ring) {P} (ne : P ≠ b.2) :
    f ∈ b.1.model.point ⟨b.1, P⟩ := by
  refine mem_point_iff.2 ⟨fun a ha ↦ by rwa [Finset.mem_singleton.1 ha.1],
    fun R hR ↦ regular R ?_⟩
  -- The centre does not lie above this point, as only `b` passes through the point under the disc.
  rintro rfl
  have eq : ⟨b.1, P⟩ = b := h.branchesAt_eq.le ⟨h.mem_components, hR.symm.trans h.sp_eq⟩
  exact ne (eq_of_heq (Sigma.mk.inj eq).2)

/-- Let the places above the branch `b` form a residue disc on `M`. On the model whose only
component is that of `b` the same places lie above `b`. -/
theorem IsResidueDisc.sp_model_iff (h : M.IsResidueDisc b u Q) {P : Place K L} :
    b.1.model.sp P = b.1.model.point b ↔ M.sp P = M.point b := by
  -- No other component passes through the point, so it does not change.
  have same : b.1.model.point b = M.point b :=
    localRing_eq_of_forall_mem (by simpa using h.mem_components) b.liesOver
      (forall_of_forall_branchesAt (b := b) (by simp [h.branchesAt_eq]))
  rw [sp_eq_point_iff, sp_eq_point_iff, same]

/-- **A residue disc belongs to its Gauss point**: it is a residue disc on the model of this Gauss
point too. -/
theorem IsResidueDisc.model (h : M.IsResidueDisc b u Q) : b.1.model.IsResidueDisc b u Q where
  mem_components := by simp
  isUnitIn_of_mem _ hc := Finset.mem_singleton.1 hc.1 ▸ h.isUnitIn
  -- The same places lie above the point, so the divisor of `u` there is the same.
  divAt_eq := by
    classical
    rw [← h.divAt_eq]
    exact Finsupp.ext fun _ ↦ if_congr h.sp_model_iff rfl rfl

end Model

end Curve
