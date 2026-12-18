import Lib.Curve.Pointed.Punctured
import Lib.StableReduction.Models.LocalRing

/-!
# Closed points of a model and Hartogs' lemma

This file describes the closed points of the special fibre of a model and the functions regular at
them. `L / K` is a function field in one variable, `K` is algebraically closed, and `M` is a normal
model of `L / K` over a valuation ring `W` of `K`. A point is recorded by its local ring. A branch
is a component with a place of its residue field. The formal fibre of a point is the set of places
that specialise to it.

A function that vanishes at a valuation ring lying over `W` vanishes along a component or at a place
through its centre (`Model.exists_valuation_lt_one`, the principal ideal theorem). So every
valuation ring that contains `W` contains the local ring of the closed point under a branch
(`Model.exists_point_subset`), and a function is regular at a closed point if and only if it has no
pole along the components through it or on its formal fibre (Hartogs' lemma, `Model.mem_point_iff`).
Formal fibres are nonempty (`Model.exists_sp_eq_point`), values on them (`Model.evalAt`) reduce to
the value at the point and are bounded by the norms along the components
(`Model.exists_valuation_value_le`), and almost all points have one branch. `Models.Connected` and
`Models.LagrangeBasis` use this.

Reference: Green, Matignon, Pop, On valued function fields III, 1992 (via Green, JTNB 1991, 7.1),
cf. II, 1990; Temkin, Stable modification of relative curves, 2010, §4.2.
-/

open IsLocalRing Module FunctionField IntermediateField Polynomial

noncomputable section

/-! ### The centres of valuation rings -/

namespace Curve

variable {K L : Type*} [Field K] {W : ValuationSubring K} [Field L] [Algebra K L]
    [IsFunctionField K L]

namespace Model

variable {M : Model W L} {f x : L} {U U' : ValuationSubring L} {b b' : Branch W L} {Q : Place K L}
  {V : ConstantReduction W L}

variable [IsAlgClosed K]

variable (M) in
/-- **The principal ideal theorem** (cf. Krull): a function on a model has no isolated zero. If `x`
vanishes at a valuation ring `U` over `W`, then it vanishes along a component or, if `x ≠ 0`, at a
place through the centre of `U`. -/
theorem exists_valuation_lt_one (hU : U.LiesOver W) (small : U.valuation x < 1) :
    (∃ V ∈ M.components, (M.localRing U : Set L) ⊆ V.ring ∧ V.ring.valuation x < 1) ∨
      x ≠ 0 ∧ ∃ Q : Place K L, (M.localRing U : Set L) ⊆ Q.ring ∧
        Q.ring.valuation x < 1 := by
  -- Let `B` be the local ring at `U` of the integral closure `A` of `W[x]`. Along a component that
  -- dominates it `x` vanishes. Else it contains the local ring of `M`, by Zariski's main theorem.
  let A := integralOver W {x}
  let B := localAt A U
  have hB : Dominates U B := dominates_localAt (hU.integralOver_subset (U.nonunits_subset small))
  have x_mem : x ∈ B := le_localAt A U (subset_integralOver rfl)
  obtain ⟨V, hV, through, dominates⟩ | (regular : M.localRing U ≤ B) :=
    (M.localRing_le_or_exists_dominates hU hB).symm
  · exact .inl ⟨V, hV, through, dominates.valuation_lt_one_of_subset hB.subset x_mem small⟩
  -- So `x` is not constant: otherwise the members of `A` would have no poles, so those of `B`
  -- would be constant. Now go down.
  have hx : Transcendental K x := fun algebraic ↦ by
    have constant : (A : Set L) ⊆ algebraicClosure K L := fun a ha ↦
      mem_algebraicClosure_iff.2 <| isAlgebraic_iff_valuation_le_one.2 fun Q ↦
        Q.integralOver_subset (isAlgebraic_iff_valuation_le_one.1 algebraic Q) ha
    obtain ⟨f, mem, hf⟩ := M.exists_mem_isNormalizationAlong U
    exact hf.transcendental <| mem_algebraicClosure_iff.1 <|
      localAt_subset constant (fun _ hσ _ ↦ inv_mem (constant hσ)) (regular mem)
  obtain ⟨Q, through, zero⟩ := exists_place_valuation_lt_one hx hU small
  exact .inr ⟨hx.ne_zero, Q, .trans regular through, zero⟩

variable (M) in
/-- The centre of a valuation ring over `W` lies on a component of the special fibre. -/
theorem exists_localRing_subset (hU : U.LiesOver W) :
    ∃ V ∈ M.components, (M.localRing U : Set L) ⊆ V.ring := by
  simpa using M.exists_valuation_lt_one (x := 0) hU

/-- If the centre of a valuation ring `U` over `W` lies on the component `V`, then `U` contains the
local ring of the closed point under some place `P` of the residue field of `V`. -/
theorem exists_point_subset_of_localRing_subset (hU : U.LiesOver W)
    (through : (M.localRing U : Set L) ⊆ V.ring) : ∃ P, (M.point ⟨V, P⟩ : Set L) ⊆ U := by
  -- The composite `T` of `V` and some valuation ring `A` of its residue field dominates the local
  -- ring, so it has the centre of `U`. As `A` contains the constants, it contains the ring of a
  -- place.
  obtain ⟨A, dominates⟩ := (dominates_localRing hU).exists_composite through
  set T := V.ring.place.composite A
  obtain ⟨above, centre⟩ := localRing_eq_of_dominates hU dominates
  have constants (a : W) : algebraMap _ V.Residue (residue W a) ∈ A :=
    V.red_algebraMap a ▸ (above.algebraMap_mem a).2
  obtain ⟨P, le⟩ := exists_place_ring_le_valuationSubring A (residue_surjective.forall.2 constants)
  have inside : (M.point ⟨V, P⟩ : Set L) ⊆ T := fun x hx ↦ (point_subset_ring _ hx).imp_right (le ·)
  exact ⟨P, calc _ ⊆ (M.localRing T : Set L) := localRing_le_of_subset inside
    _ ⊆ U := centre ▸ localRing_subset hU⟩

/-- A component whose ring contains the local ring of a closed point has a branch through this
point. So it has each property that the components of these branches have. -/
theorem forall_of_forall_branchesAt {p : ConstantReduction W L → Prop}
    (branches : ∀ c ∈ M.branchesAt (M.point b), p c.1) :
    ∀ V ∈ M.components, (M.point b : Set L) ⊆ V.ring → p V := fun V hV through ↦
  have ⟨P, below⟩ := exists_point_subset_of_localRing_subset b.liesOver through
  branches ⟨V, P⟩ ⟨hV, point_eq_of_subset below⟩

variable (M) in
/-- Properness: a valuation ring that contains `W` contains the local ring of a closed point. -/
theorem exists_point_subset (hU : U.IsOver W) :
    ∃ b : Branch W L, b.1 ∈ M.components ∧ (M.point b : Set L) ⊆ U := by
  obtain ⟨U', le, hU'⟩ := ValuationSubring.exists_liesOver_le hU
  obtain ⟨V, hV, through⟩ := M.exists_localRing_subset hU'
  obtain ⟨P, below⟩ := exists_point_subset_of_localRing_subset hU' through
  exact ⟨⟨V, P⟩, hV, below.trans le⟩

variable (M b) in
/-- The closed point under any branch `b` lies on a branch of a component of `M`, even if `b` itself
does not belong to a component of `M`. -/
theorem branchesAt_nonempty : (M.branchesAt (M.point b)).Nonempty :=
  have ⟨c, hc, subset⟩ := M.exists_point_subset b.liesOver.algebraMap_mem
  ⟨c, hc, point_eq_of_subset subset⟩

/-! ### Values and places at a closed point -/

/-- The value at `Q` of a function regular at the specialisation of `Q` lies in `W`. -/
theorem value_mem_of_mem_sp (hx : x ∈ M.sp Q) : Q.value x ∈ W :=
  (Q.mem_compositeRing_iff.1 (localRing_subset Q.liesOver_compositeRing hx)).2

/-- The valuation ring of a place `Q` contains the local ring of `M` at the specialisation of
`Q`. -/
theorem sp_subset_ring (Q : Place K L) : (M.sp Q : Set L) ⊆ Q.ring :=
  (localRing_subset Q.liesOver_compositeRing).trans Q.compositeRing_le

/-- A place specialises to a closed point if and only if its valuation ring contains the local ring
of this point. -/
theorem sp_eq_point_iff : M.sp Q = M.point b ↔ (M.point b : Set L) ⊆ Q.ring := by
  refine ⟨(· ▸ sp_subset_ring Q), fun hQ ↦ ?_⟩
  -- Some ring over `W` inside that of `Q` is centred at the point. It is the composite with `W`.
  obtain ⟨T, le, isOver, centre⟩ := exists_le_localRing_eq b.liesOver hQ
  rwa [Q.eq_compositeRing_of_le le isOver] at centre

variable (M Q) in
/-- Every place specialises to the closed point under a branch of a component. -/
theorem exists_point_eq_sp : ∃ b : Branch W L, b.1 ∈ M.components ∧ M.point b = M.sp Q :=
  (M.exists_point_subset fun a ↦ Q.algebraMap_mem_ring a).imp fun _ ↦
    .imp_right fun subset ↦ (sp_eq_point_iff.2 subset).symm

/-! ### Hartogs' lemma -/

/-- **Hartogs' lemma**: a function is regular at the centre of a valuation ring over `W` if it is
integral along the components through this centre and regular at the places through it. -/
theorem mem_localRing_of_no_poles (hU' : U'.LiesOver W)
    (vertical : ∀ V ∈ M.components, (M.localRing U' : Set L) ⊆ V.ring → x ∈ V.ring)
    (horizontal : ∀ Q : Place K L, (M.localRing U' : Set L) ⊆ Q.ring →
      x ∈ Q.ring) : x ∈ M.localRing U' := by
  -- The local ring is normal, so it suffices that `x` has no pole at a ring `T` with this centre.
  refine integralOver_le subset_rfl
    (isIntegral_adjoin_iff_forall_valuationSubring.2 fun U _ subset ↦ ?_)
  obtain ⟨T, le, hT, centre⟩ := exists_le_localRing_eq hU' subset
  refine le (by_contra fun pole : x ∉ T ↦ ?_)
  have ne : x ≠ 0 := (ne_of_mem_of_not_mem T.zero_mem pole).symm
  have pole_iff {R : ValuationSubring L} : R.valuation x⁻¹ < 1 ↔ x ∉ R :=
    R.inv_mem_nonunits_iff.trans (or_iff_right ne)
  -- Else `1 / x` vanishes along a component or at a place through the centre, where `x` has no
  -- pole.
  rw [← centre] at vertical horizontal
  obtain ⟨V, hV, through, zero⟩ | ⟨-, Q, through, zero⟩ :=
    M.exists_valuation_lt_one hT (pole_iff.2 pole)
  · exact pole_iff.1 zero (vertical V hV through)
  · exact pole_iff.1 zero (horizontal Q through)

/-- **Hartogs' lemma** at a closed point: a function is regular there if and only if it is a local
section of the zero divisor, that is, integral along all components through the point and regular at
all places of its formal fibre. -/
theorem mem_point_iff : x ∈ M.point b ↔ M.IsLocalSection 0 (M.point b) x :=
  ⟨fun hx ↦ ⟨fun _ hb' ↦ mem_ring_of_mem_point hb' hx, fun _ hQ ↦ sp_eq_point_iff.1 hQ hx⟩,
    fun hx ↦ mem_localRing_of_no_poles b.liesOver (forall_of_forall_branchesAt hx.integral)
      fun Q hQ ↦ hx.le Q (sp_eq_point_iff.2 hQ)⟩

/-! ### The formal fibre of a closed point -/

/-- A function that is regular at a closed point and vanishes at a place of its formal fibre
vanishes at the closed point. -/
theorem valuation_lt_one_of_sp_eq (sp_eq : M.sp Q = M.point b) (hx : x ∈ M.point b)
    (zero : Q.1 x < 1) : b.ring.valuation x < 1 :=
  (dominates_localRing b.liesOver).valuation_lt_one_of_subset (sp_eq_point_iff.1 sp_eq) hx
    (Q.valuation_ring_lt_one_iff.2 zero)

/-- If a function is regular at the closed point under `b` and vanishes at a place above it, then
its reduction vanishes at `b`. -/
theorem redValuation_lt_one_of_sp_eq (sp_eq : M.sp Q = M.point b) (hx : x ∈ M.point b)
    (zero : Q.1 x < 1) : b.redValuation x < 1 :=
  (b.valuation_lt_one_iff.1 (valuation_lt_one_of_sp_eq sp_eq hx zero)).2

/-- A finite morphism `M → ℙ¹_W` is regular at the specialisations of its zeros. -/
theorem IsNormalizationAlong.mem_sp (hf : M.IsNormalizationAlong f) (zero : Q.1 f < 1) :
    f ∈ M.sp Q :=
  hf.mem_localRing (Q.mem_of_valuation_lt_one Q.compositeRing_le zero)

/-- Let `f` be a finite morphism `M → ℙ¹_W` and `a ∈ W`. Then `f - a` vanishes at a closed point if
and only if some place where `f = a` specialises to this point. -/
theorem IsNormalizationAlong.valuation_sub_lt_one_iff (hf : M.IsNormalizationAlong f) {a : W} :
    b.ring.valuation (f - algebraMap W L a) < 1 ↔ M.point b ∈ M.sp '' fibre K f a := by
  replace hf := hf.sub_algebraMap a
  refine ⟨fun vanishes ↦ ?_, fun ⟨Q, zero, sp_eq⟩ ↦
    valuation_lt_one_of_sp_eq sp_eq (sp_eq.le (hf.mem_sp zero)) zero⟩
  -- It vanishes on no component, so it vanishes at a place through the point.
  obtain ⟨V, hV, -, small⟩ | ⟨-, Q, through, zero⟩ := M.exists_valuation_lt_one b.liesOver vanishes
  · exact absurd ((hf.mem_components_iff.1 hV).isUnitIn.valuation_eq_one subset_rfl) small.ne
  · exact ⟨Q, Q.valuation_ring_lt_one_iff.1 zero, sp_eq_point_iff.2 through⟩

/-- Every closed point of the special fibre is the specialisation of a place. -/
theorem exists_sp_eq_point (M : Model W L) (b : Branch W L) : ∃ Q, M.sp Q = M.point b := by
  -- If `M` is the normalisation along `f` and `a` lifts the value of `f`, then `f - a` vanishes at
  -- the point.
  obtain ⟨f, regular, hf⟩ := M.exists_mem_isNormalizationAlong b.ring
  obtain ⟨a, vanishes⟩ := b.exists_valuation_sub_lt_one (point_subset_ring b regular)
  exact Set.image_subset_range _ _ (hf.valuation_sub_lt_one_iff.1 vanishes)

/-- Evaluation at a place `Q` above a closed point, as a homomorphism from the local ring `p` of
the point to `W`. -/
def evalAt {p} (hQ : M.sp Q = p) : p →ₐ[W] W :=
  Q.evalOn W fun g ↦ localRing_subset Q.liesOver_compositeRing (hQ.ge g.2)

theorem coe_evalAt {p} (hQ : M.sp Q = p) (g : p) : (evalAt hQ g : K) = Q.value (g : L) := rfl

/-- A unit at a closed point has a unit value at each place above the point. -/
theorem valuation_value_eq_one {p} (hQ : M.sp Q = p) {x : L} (hx : IsUnitIn p x) :
    W.valuation (Q.value x) = 1 :=
  (W.valuation_eq_one_iff _).1 ((isUnitIn_iff_isUnit (a := ⟨x, hx.mem⟩).1 hx).map (evalAt hQ))

/-- A function minus its value at a place above a closed point vanishes at this place. -/
theorem valuation_sub_evalAt_lt_one {p} (hQ : M.sp Q = p) (g : p) :
    Q.1 (g - algebraMap W L (evalAt hQ g)) < 1 :=
  Q.mem_fibre_value Q.deg_eq_one (sp_subset_ring Q (hQ.ge g.2))

/-- The value of a function at a place above a closed point reduces to its value at the point. -/
theorem residue_evalAt (hQ : M.sp Q = M.point b) (g : M.point b) :
    residue W (evalAt hQ g) = b.value g :=
  (b.valuation_sub_lt_one_iff (point_subset_ring b g.2) _).1 <| valuation_lt_one_of_sp_eq hQ
    (sub_mem g.2 (algebraMap_mem ..)) (valuation_sub_evalAt_lt_one hQ g)

/-- If two places specialise to one point, a function that is regular there has congruent values
at them. -/
theorem valuation_value_sub_lt_one {P : Place K L} (same : M.sp P = M.sp Q)
    (mem : x ∈ M.sp P) : W.valuation (P.value x - Q.value x) < 1 := by
  -- Both values reduce to the value at a branch `c` through the point.
  obtain ⟨c, -, eq⟩ := M.exists_point_eq_sp P
  rw [← coe_evalAt eq.symm ⟨x, eq.ge mem⟩, ← coe_evalAt (eq.trans same).symm ⟨x, eq.ge mem⟩,
    ← W.residue_eq_iff_valuation_sub_lt_one, residue_evalAt, residue_evalAt]

/-- A function regular at a closed point has the same value at all branches centred there. -/
theorem value_eq_of_point_eq (h : M.point b = M.point b') (hx : x ∈ M.point b) :
    b.value x = b'.value x :=
  -- Both values are the residue of the value of `x` at a place `Q` above the point.
  have ⟨_, hQ⟩ := M.exists_sp_eq_point b
  (residue_evalAt hQ ⟨x, hx⟩).symm.trans (residue_evalAt (hQ.trans h) ⟨x, h.le hx⟩)

/-- The value of `g` at a place above a closed point is in the maximal ideal if and only if `g`
vanishes on a given branch centred at the point. -/
theorem evalAt_mem_maximalIdeal_iff {p} (hQ : M.sp Q = p) (hb : M.point b = p) {g : p} :
    evalAt hQ g ∈ maximalIdeal W ↔ b.ring.valuation (g : L) < 1 := by
  subst hb
  rw [← residue_eq_zero_iff, residue_evalAt, b.value_eq_zero_iff (point_subset_ring b g.2)]

variable (M) in
/-- **The maximum principle on a formal fibre.** Let `x` have no pole at the places that specialise
to the same point as `Q`. Then `|x(Q)|` is at most the norm of `x` along some component through this
point. -/
theorem exists_valuation_value_le (regular : ∀ P, M.sp P = M.sp Q → x ∈ P.ring) :
    ∃ V ∈ M.components, (M.sp Q : Set L) ⊆ V.ring ∧ W.valuation (Q.value x) ≤ V.norm x := by
  -- Take the component `V` through the point along which `x` is largest.
  obtain ⟨b, hb, eq⟩ := M.exists_point_eq_sp Q
  rw [← eq] at regular ⊢
  obtain ⟨V, ⟨hV, through⟩, largest⟩ := Set.exists_max_image _ (·.norm x)
    (M.components.finite_toSet.sep ((M.point b : Set L) ⊆ ·.ring))
    ⟨b.1, hb, point_subset_component b⟩
  refine ⟨V, hV, through, ?_⟩
  obtain rfl | ne := eq_or_ne x 0
  · simp
  -- Let the constant `c` have this size. By Hartogs' lemma `x / c` is regular at the point, so its
  -- value at `Q` lies in `W`.
  obtain ⟨c, size⟩ := W.valuation_surjective (V.norm x)
  have mem : c⁻¹ • x ∈ M.point b := mem_localRing_of_no_poles b.liesOver
    (fun U hU on ↦ U.inv_smul_mem_ring ((largest U ⟨hU, on⟩).trans size.ge))
    fun P hP ↦ (P.valuation_smul_le ..).trans (regular P (sp_eq_point_iff.2 hP))
  have integral : W.valuation (Q.value (c⁻¹ • x)) ≤ 1 :=
    (W.valuation_le_one_iff _).2 (value_mem_of_mem_sp (eq.le mem))
  simpa [size, inv_mul_le_one₀ (V.norm.pos_iff.2 ne)] using integral

variable (M Q) in
/-- The model is the normalisation along a function that vanishes at a given place. -/
theorem exists_isNormalizationAlong_valuation_lt_one :
    ∃ f, M.IsNormalizationAlong f ∧ Q.1 f < 1 := by
  -- Subtracting the value at `Q` does not change the Gauss points.
  obtain ⟨f, mem, hf⟩ := M.exists_mem_isNormalizationAlong (Q.compositeRing W)
  exact ⟨f - algebraMap W L (evalAt rfl ⟨f, mem⟩), hf.sub_algebraMap _,
    valuation_sub_evalAt_lt_one rfl ⟨f, mem⟩⟩

/-! ### General points -/

variable (M) in
/-- Only finitely many branches pass through a point. -/
theorem finite_branchesAt (p : Subalgebra W L) : (M.branchesAt p).Finite := by
  -- Let `M` be the normalisation along an `f` that is regular at the point. It has one value on all
  -- branches through the point, and on each component its fibres are finite.
  obtain empty | ⟨b, -, rfl⟩ := (M.branchesAt p).eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨f, regular : f ∈ M.point b, hf⟩ := M.exists_mem_isNormalizationAlong b.ring
  have finite :
      {c : Branch W L | c.1 ∈ M.components ∧ c.2 ∈ fibre _ (c.1.red f) (b.value f)}.Finite :=
    M.components.finite_toSet.sigma fun _ hV ↦ finite_fibre (hf.mem_components_iff.1 hV) _
  refine finite.subset fun c ⟨hc, same⟩ ↦ ⟨hc, ?_⟩
  rw [value_eq_of_point_eq same.symm regular]
  exact c.2.mem_fibre_value c.2.deg_eq_one (redValuation_le_one_of_mem_point (same.ge regular))

variable (M) in
/-- There are functions `y V` on the components with prescribed orders `r` on the branches through
the point `p`. -/
theorem exists_forall_ord_eq (p : Subalgebra W L) (r : Branch W L → ℤ) :
    ∃ y : ∀ V : ConstantReduction W L, V.Residue, ∀ b ∈ M.branchesAt p, b.2.ord (y b.1) = r b := by
  choose y order using fun V : ConstantReduction W L ↦ exists_ord_eq
    ((M.finite_branchesAt p).preimage (f := Sigma.mk V) sigma_mk_injective.injOn) (r ⟨V, ·⟩)
  exact ⟨y, fun b hb ↦ order _ _ hb⟩

/-- Finitely many places of a component have their closed point in a given finite set. -/
theorem finite_setOf_point_mem {B : Set (Subalgebra W L)} (hB : B.Finite) (hV : V ∈ M.components) :
    {P | M.point ⟨V, P⟩ ∈ B}.Finite :=
  hB.preimage' fun p _ ↦
    ((M.finite_branchesAt p).preimage sigma_mk_injective.injOn).subset fun _ eq ↦ ⟨hV, eq⟩

theorem eventually_point_notMem (hV : V ∈ M.components) {B : Set (Subalgebra W L)} (hB : B.Finite) :
    ∀ᶠ P in Filter.cofinite, M.point ⟨V, P⟩ ∉ B :=
  (finite_setOf_point_mem hB hV).eventually_cofinite_notMem

/-- A property of all but finitely many places of `L` is true on the whole formal fibre of all but
finitely many points of a component. -/
theorem eventually_forall_sp_eq (hV : V ∈ M.components) {p : Place K L → Prop}
    (hp : ∀ᶠ Q in Filter.cofinite, p Q) :
    ∀ᶠ P in Filter.cofinite, ∀ Q, M.sp Q = M.point ⟨V, P⟩ → p Q :=
  (eventually_point_notMem hV (Set.Finite.image M.sp hp)).mono
    fun _ off Q sp_eq ↦ by_contra fun fails ↦ off ⟨Q, fails, sp_eq⟩

/-- Through all but finitely many points of a component there passes exactly one branch. -/
theorem eventually_branchesAt_eq (hV : V ∈ M.components) :
    ∀ᶠ P in Filter.cofinite, M.branchesAt (M.point ⟨V, P⟩) = {⟨V, P⟩} := by
  -- Extend a function `g` on `V` by zero to the other components. By Hartogs' lemma a lift is
  -- regular at almost all points, so the extension has one value on the branches through them.
  classical
  have values (g) : ∀ᶠ P in Filter.cofinite, ∀ c ∈ M.branchesAt (M.point ⟨V, P⟩),
      P.value g = c.2.value (Pi.single (M := ConstantReduction.Residue) V g c.1) := by
    obtain ⟨x, lifts⟩ := M.exists_forall_red_eq (Pi.single V g)
    filter_upwards [eventually_forall_sp_eq hV (eventually_valuation_le_one K x)]
      with P no_pole c hc
    have regular : x ∈ M.point ⟨V, P⟩ := mem_point_iff.2 ⟨fun a ha ↦ (lifts _ ha.1).1, no_pole⟩
    simpa [Branch.value, lifts V hV, lifts _ hc.1] using value_eq_of_point_eq hc.2.symm regular
  -- Apply this to `1` and to generators of the functions regular off a place `R` of `V`.
  obtain ⟨R⟩ : Nonempty (Place (ResidueField W) V.Residue) := inferInstance
  obtain ⟨G, generate⟩ := Algebra.FiniteType.out (R := ResidueField W) (A := R.affineRing)
  filter_upwards [eventually_point_notMem hV (Set.finite_singleton (M.point ⟨V, R⟩)), values 1,
    G.eventually_all.2 fun g _ ↦ values g] with P off one generators
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hV, rfl⟩, fun ⟨V', P'⟩ through ↦ ?_⟩
  -- On a branch of another component the extension of `1` would have the value `0`.
  obtain rfl : V' = V := by
    by_contra ne
    simpa [ne] using one _ through
  -- The generators have the same values at `P` and `P'`, so these places are equal.
  have finite {Q} (same : M.point ⟨V', Q⟩ = M.point ⟨V', P⟩) : Q ≠ R :=
    fun eq ↦ off (by simp [← eq, same])
  have value_eq (g) (hg : g ∈ G) : P.value g = P'.value g := by
    simpa using generators g hg _ through
  have characters : Place.character ⟨P, finite rfl⟩ = Place.character ⟨P', finite through.2⟩ :=
    AlgHom.ext_of_adjoin_eq_top generate value_eq
  rw [Subtype.mk.inj (Place.character_injective characters)]

/-- A function that is integral along a component is regular at all but finitely many of its
points. -/
theorem eventually_mem_point (hV : V ∈ M.components) (hx : x ∈ V.ring) :
    ∀ᶠ P in Filter.cofinite, x ∈ M.point ⟨V, P⟩ := by
  filter_upwards [eventually_branchesAt_eq hV,
    eventually_forall_sp_eq hV (eventually_valuation_le_one K x)] with P single no_pole
  exact mem_point_iff.2 ⟨by simpa [single] using hx, no_pole⟩

/-- At every place `Q` above all but finitely many points of a component, the function `x` is
regular and `|x(Q)|` is the norm of `x` along this component. -/
theorem eventually_valuation_value_eq (hV : V ∈ M.components) (x : L) : ∀ᶠ P in Filter.cofinite,
    ∀ Q, M.sp Q = M.point ⟨V, P⟩ → x ∈ Q.ring ∧ W.valuation (Q.value x) = V.norm x := by
  -- Write `x = c u` with a unit `u` of `V`. It is a unit at almost all points.
  obtain ⟨c, u, hu, rfl⟩ := V.exists_eq_smul x
  filter_upwards [eventually_mem_point hV hu.mem, eventually_mem_point hV hu.inv_mem]
    with P regular inv_regular Q hQ
  have finite : u ∈ Q.ring := sp_eq_point_iff.1 hQ regular
  have size : W.valuation (Q.value u) = 1 :=
    valuation_value_eq_one hQ ⟨hu.ne_zero, regular, inv_regular⟩
  exact ⟨(Q.valuation_smul_le ..).trans finite, by simp [V.norm_smul, V.norm_eq_one_iff.2 hu, size]⟩

variable (M) in
/-- A model has finitely many nodes. -/
theorem finite_nodes : M.nodes.Finite := by
  -- Almost every branch is the only one through its point.
  refine ((M.components.finite_toSet.sigma fun _ ↦ eventually_branchesAt_eq).image M.point).subset
    fun p node ↦ ?_
  obtain ⟨b, hb, rfl⟩ := node.nonempty
  exact ⟨b, ⟨hb, node.ne_singleton⟩, rfl⟩

end Model

end Curve
