import Lib.StableReduction.Models.Degree

/-!
# The residue disc above a smooth point

This file studies coordinates on the formal fibre of a smooth point of a model, the set of places
that specialise to it. Classically this fibre is an open disc; the isomorphism is not stated here.
`L / K` is a function field in one variable, `K` is algebraically closed, and `M` is a normal model
of `L / K` over a valuation ring `W` of `K`. A branch `b` is a component of the special fibre with a
place of its residue field.

In the statements a point is called smooth if it is not in `M.nodes`, that is, if it has only one
branch; this alone does not exclude a cusp. Let the closed point under `b` be smooth in this sense,
and let `u` be regular there with a reduction that has a simple zero. By a count of degrees `u` has
exactly one zero `Q` in the formal fibre
(`Model.exists_isResidueDisc`); we call `u` the coordinate and `Q` the centre of this residue disc.
Conversely the point under such a disc is smooth (`Model.IsResidueDisc.smooth`).
By Hartogs' lemma a regular function is a constant plus a regular multiple of `u`. If the reduction
of `z` on a component has non-zero differential, then at almost all of its points some `z - a` is a
coordinate (`Model.eventually_exists_isResidueDisc`). `Models.Disc` studies expansions in `u`.

Reference: Bosch, Lütkebohmert, Stable reduction and uniformization of abelian varieties I, 1985,
Prop. 2.2.
-/

open IsLocalRing Module FunctionField IntermediateField Polynomial

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K}
  [Field L] [Algebra K L] [IsFunctionField K L]

namespace Model

variable {M : Model W L} {b : Branch W L} {V : ConstantReduction W L} {x z : L}

/-! ### Coordinates at a smooth point -/

variable (M) in
/-- The places that specialise to the closed point under the branch `b` form a *residue disc* with
the coordinate `u`: it is a unit along the components through the point, has no pole at these places
and has only one zero, a simple one at the centre `Q`. The simplest example is the open disc
`|u| < 1` above the origin of the special fibre of `ℙ¹_W`. It follows that `b` is the only branch
through the point (`branchesAt_eq`) and that the reduction of `u` has a simple zero there
(`simple`). -/
structure IsResidueDisc (b : Branch W L) (u : L) (Q : Place K L) : Prop where
  mem_components : b.1 ∈ M.components
  /-- The coordinate is a unit along each component through the point. -/
  isUnitIn_of_mem : ∀ c ∈ M.branchesAt (M.point b), IsUnitIn c.1.ring u
  /-- Above the point the coordinate has no pole and only one zero, a simple one at the centre. -/
  divAt_eq : M.divAt (M.point b) u = .single Q 1

variable {P Q : Place K L} {u : L}

/-- Above a smooth point, a unit along the component has as many zeros, less poles, as the order of
its reduction on the branch. -/
theorem deg_divAt_of_notMem_nodes (hb : b.1 ∈ M.components) (smooth : M.point b ∉ M.nodes)
    (unit : IsUnitIn b.1.ring x) : (M.divAt (M.point b) x).deg = b.ord x := by
  have single : M.branchesAt (M.point b) = {b} := branchesAt_eq_singleton hb smooth
  rw [deg_divAt (by simpa [single]), single, finsum_mem_singleton]

/-- If the closed point under `b` is smooth, `u` is regular at this point, and the reduction of `u`
has a simple zero at `b`, then `u` is the coordinate of a residue disc above `b`. -/
theorem exists_isResidueDisc (hb : b.1 ∈ M.components) (smooth : M.point b ∉ M.nodes)
    (hu : u ∈ M.point b) (hord : b.ord u = 1) : ∃ Q, M.IsResidueDisc b u Q := by
  -- The zeros of `u` in the formal fibre form an effective divisor of degree `1`.
  have unit : IsUnitIn b.1.ring u := b.isUnitIn_of_ord_ne_zero (by simp [hord])
  have deg_eq : (M.divAt (M.point b) u).deg = 1 :=
    (deg_divAt_of_notMem_nodes hb smooth unit).trans hord
  obtain ⟨Q, -, zeros⟩ := Divisor.exists_eq_single_of_deg_eq_one (divAt_nonneg hu) deg_eq
  exact ⟨Q, hb, by simpa [branchesAt_eq_singleton hb smooth], zeros⟩

namespace IsResidueDisc

variable (h : M.IsResidueDisc b u Q)
include h

/-- The centre specialises to the closed point under `b`. -/
theorem sp_eq : M.sp Q = M.point b := sp_eq_of_divAt_ne_zero (x := u) (by simp [h.divAt_eq])

theorem ord_eq_single (P) (hP : M.sp P = M.point b) : P.ord u = Finsupp.single Q 1 P := by
  rw [← divAt_apply hP, h.divAt_eq]

theorem ord_eq_one : Q.ord u = 1 := by simp [h.ord_eq_single Q h.sp_eq]

theorem diff_ne_zero : diff K u ≠ 0 := Q.diff_ne_zero_of_ord_eq_one h.ord_eq_one

/-- The coordinate vanishes at the centre. -/
theorem valuation_lt_one : Q.1 u < 1 := Q.valuation_lt_one_of_ord_pos h.ord_eq_one.ge

/-- The coordinate is a unit along the component of `b`. -/
theorem isUnitIn : IsUnitIn b.1.ring u := h.isUnitIn_of_mem b ⟨h.mem_components, rfl⟩

/-- The coordinate is regular at the closed point under `b`, by Hartogs' lemma. -/
theorem mem : u ∈ M.point b := by
  classical
  exact mem_point_iff.2 ⟨fun c hc ↦ (h.isUnitIn_of_mem c hc).mem,
    fun P hP ↦ P.valuation_le_one_iff.2 (by grind [h.ord_eq_single P hP])⟩

/-- The orders of the reductions of the coordinate on the branches through the point add up to one,
the number of its zeros in the disc. -/
theorem finsum_ord : ∑ᶠ c ∈ M.branchesAt (M.point b), c.ord u = 1 := by
  simp [← deg_divAt h.isUnitIn_of_mem, h.divAt_eq, Q.deg_eq_one]

/-- **The point under a residue disc is smooth**, in the sense that it is no node: only one branch
passes through it. -/
theorem smooth : M.point b ∉ M.nodes := by
  -- The coordinate vanishes at the point, so it has a zero on each branch. There is only one zero.
  have pos (c) (hc : c ∈ M.branchesAt (M.point b)) : 0 < c.ord u :=
    (c.2.valuation_lt_one_iff (c.1.red_ne_zero_iff.2 (h.isUnitIn_of_mem c hc))).1 <|
      redValuation_lt_one_of_sp_eq (h.sp_eq.trans hc.2.symm) (hc.2.ge h.mem) h.valuation_lt_one
  let S := (M.finite_branchesAt (M.point b)).toFinset
  have few : S.card • (1 : ℤ) ≤ ∑ c ∈ S, c.ord u := S.card_nsmul_le_sum _ 1 (by simpa [S])
  rw [← finsum_mem_eq_finite_toFinset_sum, h.finsum_ord] at few
  simpa [S, nodes, Finset.card_le_one_iff_subsingleton] using few

/-- The branch `b` is the only one through its closed point. -/
theorem branchesAt_eq : M.branchesAt (M.point b) = {b} :=
  branchesAt_eq_singleton h.mem_components h.smooth

/-- **Hartogs' lemma** on a disc: a function that is integral along the component of `b` and has no
pole on the disc is regular at the closed point under `b`. -/
theorem mem_point (vertical : x ∈ b.1.ring)
    (horizontal : ∀ P, M.sp P = M.point b → x ∈ P.ring) : x ∈ M.point b :=
  mem_point_iff.2 ⟨by simpa [h.branchesAt_eq], horizontal⟩

/-- The reduction of the coordinate has a simple zero at `b`. -/
theorem simple : b.ord u = 1 := by simpa [h.branchesAt_eq] using h.finsum_ord

theorem ne_of_sp_ne (hP : M.sp P ≠ M.point b) : P ≠ Q :=
  ne_of_apply_ne M.sp (hP.trans_eq h.sp_eq.symm)

/-- A place of the disc at which the coordinate vanishes is the centre. -/
theorem eq_of_valuation_lt_one (hP : M.sp P = M.point b) (zero : P.1 u < 1) : P = Q := by
  by_contra ne
  simp [P.valuation_lt_one_iff h.isUnitIn.ne_zero, h.ord_eq_single P hP, ne] at zero

end IsResidueDisc

/-- Let the closed point under `b` be smooth, let `Q` be a place above this point, and
let `z` be regular there. If the differential of the reduction of `z` does not vanish at `b`, then
`z - z(Q)` is the coordinate of a residue disc with the centre `Q`. -/
theorem isResidueDisc_sub_value (hb : b.1 ∈ M.components) (smooth : M.point b ∉ M.nodes)
    (hz : z ∈ M.point b) (sp_eq : M.sp Q = M.point b) (ne : diff (ResidueField W) (b.1.red z) ≠ 0)
    (unramified : b.2.ordForm (diff (ResidueField W) (b.1.red z)) = 0) :
    M.IsResidueDisc b (z - algebraMap K L (Q.value z)) Q := by
  let a := evalAt sp_eq ⟨z, hz⟩
  have zero : Q.1 (z - algebraMap W L a) < 1 := valuation_sub_evalAt_lt_one sp_eq ⟨z, hz⟩
  have mem : z - algebraMap W L a ∈ M.point b := sub_mem hz (algebraMap_mem _ a)
  -- The reduction `t` of `z - z(Q)` vanishes at `b` and `dt` does not.
  let t := b.1.red (z - algebraMap W L a)
  have diff_eq : diff (ResidueField W) t = diff _ (b.1.red z) := by
    simp only [t, b.1.red_sub_algebraMap (point_subset_component b hz), diff_sub_algebraMap]
  have simple : b.2.ord t = 1 := b.2.ord_eq_one_of_ordForm_diff_eq_zero
    (diff_eq.trans_ne ne) (redValuation_lt_one_of_sp_eq sp_eq mem zero) (by rwa [diff_eq])
  -- So `z - z(Q)` is a coordinate, and its only zero is `Q`.
  obtain ⟨_, disc⟩ := exists_isResidueDisc hb smooth mem simple
  rwa [← disc.eq_of_valuation_lt_one sp_eq zero] at disc

namespace IsResidueDisc

variable (h : M.IsResidueDisc b u Q)
include h

/-- The differential of the coordinate has neither a zero nor a pole in the disc. -/
theorem ordForm_diff (hP : M.sp P = M.point b) : P.ordForm (diff K u) = 0 := by
  have disc : M.IsResidueDisc b (u - algebraMap K L (P.value u)) P :=
    isResidueDisc_sub_value h.mem_components h.smooth h.mem hP
      (b.2.diff_ne_zero_of_ord_eq_one h.simple) (b.2.ordForm_diff_of_ord_eq_one h.simple)
  simpa [diff_sub_algebraMap] using P.ordForm_diff_of_ord_eq_one disc.ord_eq_one

/-- Let `x` be integral along the component of `b`, with no pole on the disc off the centre and a
pole of order at most `n` at the centre. Then `u ^ n * x` is regular at the closed point under
`b`. -/
theorem zpow_mul_mem_point {n : ℤ} (integral : x ∈ b.1.ring)
    (regular : ∀ P ≠ Q, M.sp P = M.point b → x ∈ P.ring) (pole : Q.1 x ≤ .exp n) :
    u ^ n * x ∈ M.point b := by
  -- Apply Hartogs' lemma: `u` is a unit along the component and at the other places.
  have ne : u ≠ 0 := h.isUnitIn.ne_zero
  refine h.mem_point (mul_mem (h.isUnitIn.zpow n).mem integral) fun P hP ↦ ?_
  rw [P.mem_ring_iff, map_mul, map_zpow₀, P.valuation_eq_exp_neg_ord ne, h.ord_eq_single P hP]
  obtain rfl | other := eq_or_ne P Q
  · -- At the centre the zero of order `n` cancels the pole.
    grw [pole]
    simp [← WithZero.exp_zsmul, ← WithZero.exp_add]
  · simpa [other] using! regular P other hP

/-- **Division** by the coordinate: a function that is regular at the closed point under `b` is
`w + u g` with `w ∈ W` and `g` regular at this point. -/
theorem exists_eq_algebraMap_add_coord_mul (hx : x ∈ M.point b) :
    ∃ w : W, ∃ g ∈ M.point b, x = algebraMap W L w + u * g := by
  -- Take `w = x(Q)`, so that `x - w` vanishes at the centre.
  let w := evalAt h.sp_eq ⟨x, hx⟩
  have zero : Q.1 (x - algebraMap W L w) < 1 := valuation_sub_evalAt_lt_one h.sp_eq ⟨x, hx⟩
  have mem : x - algebraMap W L w ∈ M.point b := sub_mem hx (algebraMap_mem _ w)
  have quotient : u ^ (-1 : ℤ) * (x - algebraMap W L w) ∈ M.point b :=
    h.zpow_mul_mem_point (point_subset_component b mem)
      (fun _ _ hP ↦ sp_eq_point_iff.1 hP mem) (Q.valuation_le_exp_neg_one zero)
  exact ⟨w, _, quotient, by simp [h.isUnitIn.ne_zero]⟩

end IsResidueDisc

/-! ### General points of a component -/

/-- Let `z` have a separating reduction on the component `V`. Then above all but finitely many
points of `V` there is a residue disc with the coordinate `z - a` for some `a ∈ W`. -/
theorem eventually_exists_isResidueDisc (hV : V ∈ M.components)
    (hz : IsSeparating (ResidueField W) (V.red z)) :
    ∀ᶠ P in Filter.cofinite, ∃ a Q, M.IsResidueDisc ⟨V, P⟩ (z - algebraMap W L a) Q := by
  filter_upwards [eventually_point_notMem hV M.finite_nodes, eventually_mem_point hV hz.mem_ring,
    eventually_ordForm_diff_eq_zero (V.red z)] with P smooth regular unramified
  obtain ⟨Q, sp_eq⟩ := M.exists_sp_eq_point ⟨V, P⟩
  exact ⟨evalAt sp_eq ⟨z, regular⟩, Q,
    isResidueDisc_sub_value hV smooth regular sp_eq hz.diff_ne_zero unramified⟩

end Model

end Curve

