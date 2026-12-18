import Lib.StableReduction.Models.Duality

/-!
# Log canonical points have at most two branches

This file shows that a point of a model of a curve at which the dualising sheaf has a logarithmic
generator lies on at most two branches of the special fibre. Let `L` be a function field in one
variable over an algebraically closed field `K`, and `M` a normal model over a valuation ring `W` of
`K`. A branch is a place of the function field of a component of the special fibre; `M.point b` is
the closed point under the branch `b`. The places in the finite set `T` are the marks, and `ω(T)` is
the dualising sheaf with simple poles along them.

Suppose that `ω(T)` has a generator at a point that is, at every valuation ring centred there, an
integral multiple of some `du / u` (`IsDualisingGeneratorAt`). Then at most two branches pass
through the point, and only one if a mark specialises to it
(`IsDualisingGeneratorAt.branchesAt_subset`). For by duality some section of `ω(T)` at the point
(`IsDualisingSectionAt`) has a residue on one given branch and none off a second. It is then a
logarithmic generator, and such a generator has a residue on every branch through a special point.
The results are used in `Lib.StableReduction.Stability.Semistable`.

Reference: Kollár, *Singularities of the Minimal Model Program*, 2013 (semi-log-canonical curves are
nodal); Serre, *Groupes algébriques et corps de classes*, 1959 (Rosenlicht differentials).
-/

open IsLocalRing Module FunctionField WithZero

namespace Curve

open ConstantReduction

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]
  [IsFunctionField K L] {M : Model W L} {T : Finset (Place K L)} {b c : Branch W L}
  {p : Subalgebra W L} {f u x : L} {θ η : Ω[L⁄K]}
  {s : ∀ V : ConstantReduction W L, V.Residue}

/-! ### Logarithmically integral forms on a branch -/

/-- A form `a dx / x` with `a` in the valuation ring of the branch `b` reduces, on the component of
`b`, to a form with at most a simple pole at `b`. -/
theorem IsIntegralLogForm.neg_one_le_ordForm (hθ : IsIntegralLogForm b.ring θ) :
    -1 ≤ b.2.ordForm (b.1.redForm θ) := by
  -- It is `a dx / x`. For `x = c u` with a constant `c` and a unit `u` the form `dx / x` reduces to
  -- `dū / ū`.
  obtain ⟨a, ha, x, rfl⟩ := hθ
  obtain ⟨mem, le_one⟩ := b.mem_ring_iff.1 ha
  have simple : -1 ≤ b.2.ordForm (b.1.redForm (x⁻¹ • diff K x)) := by
    obtain ⟨c, u, unit, rfl⟩ := b.1.exists_eq_smul x
    obtain rfl | c_ne := eq_or_ne c 0
    · simp
    simpa [smul_inv₀, smul_comm _ c, c_ne, redForm_inv_smul_diff unit] using
      Place.neg_one_le_ordForm_inv_smul_diff _
  rw [redForm_smul mem (b.1.formNorm_inv_smul_diff_le_one x)]
  exact b.2.le_ordForm_smul le_one (by simp) simple

/-! ### Sections of `ω(T)` at a point -/

namespace Model

variable (M T p) in
/-- The differential `η` is a section of the dualising sheaf `ω(T)` at the closed point `p`: it has
no pole along the components through `p`, and among the places through `p` it has at most simple
poles at the marks and no pole at the others. -/
structure IsDualisingSectionAt (η : Ω[L⁄K]) : Prop where
  formNorm_le_one : ∀ V ∈ M.components, (p : Set L) ⊆ V.ring → V.formNorm η ≤ 1
  le_ordForm (Q : Place K L) : (p : Set L) ⊆ Q.ring → -Divisor.ofSet T Q ≤ Q.ordForm η

/-- A regular multiple of a section of `ω(T)` is a section. -/
theorem IsDualisingSectionAt.smul (hη : M.IsDualisingSectionAt T p η) (hx : x ∈ p) :
    M.IsDualisingSectionAt T p (x • η) where
  formNorm_le_one V hV on := formNorm_smul_le_one (on hx) (hη.formNorm_le_one V hV on)
  le_ordForm Q hQ :=
    Q.le_ordForm_smul (hQ hx) (neg_nonpos.2 (Divisor.ofSet_nonneg Q)) (hη.le_ordForm Q hQ)

/-- Let `f` be separating on every component. If `x` is a local section of `div df + T`, then `x df`
is a section of `ω(T)`. -/
theorem IsLocalSection.isDualisingSectionAt (hf : M.IsSeparatingOnComponents f)
    (hx : M.IsLocalSection (divForm (diff K f) + .ofSet T) (M.point b) x) :
    M.IsDualisingSectionAt T (M.point b) (x • diff K f) where
  formNorm_le_one := forall_of_forall_branchesAt fun c hc ↦
    formNorm_smul_le_one (hx.integral c hc) (hf _ hc.1).formNorm_diff.le
  le_ordForm Q hQ := by
    rw [Q.neg_le_ordForm_smul_iff hf.diff_ne_zero (Divisor.ofSet_nonneg Q)]
    simpa using hx.le Q (sp_eq_point_iff.2 hQ)

open Classical in
/-- **Sections with prescribed residues.** Let `b` and `c` be branches through one point. Assume
that some mark specialises to the point, or that `c ≠ b`. Then the reduction of some section of
`ω(T)` at the point has the residue `1` on `b`, the residue `-1` on `c` if `c ≠ b`, and no residue
on the other branches through the point. -/
theorem exists_isDualisingSectionAt_res_eq (hb : b.1 ∈ M.components)
    (hc : c ∈ M.branchesAt (M.point b)) (special : M.point b ∈ M.sp '' T ∨ c ≠ b) :
    ∃ η, M.IsDualisingSectionAt T (M.point b) η ∧ ∀ a ∈ M.branchesAt (M.point b),
      a.2.res (a.1.redForm η) = if a = b then 1 else if a = c then -1 else 0 := by
  -- Let `u` have the orders `ρ = 1, -1, 0` on the branches. The form `s df = du / u` lifts by
  -- duality.
  obtain ⟨f, hf⟩ := M.exists_isSeparatingOnComponents
  let ρ (a) : ℤ := if a = b then 1 else if a = c then -1 else 0
  obtain ⟨u, order⟩ := M.exists_forall_ord_eq (M.point b) ρ
  let s (V) := formRatio ((u V)⁻¹ • diff (ResidueField W) (u V)) (diff _ (V.red f))
  have residue {a} (ha : a ∈ M.branchesAt (M.point b)) {g} (hg : g ∈ M.point b) :
      a.2.res (a.1.red g • s a.1 • diff _ (a.1.red f)) = b.value g * ρ a := by
    have regular : a.redValuation g ≤ 1 := redValuation_le_one_of_mem_point (ha.2.ge hg)
    rw [formRatio_smul_cancel (hf _ ha.1).diff_ne_zero, a.2.res_smul_inv_smul_diff regular,
      ← order a ha, value_eq_of_point_eq ha.2.symm hg, Branch.value]
  suffices lifts : M.IsReductionOfSectionAt (divForm (diff K f) + .ofSet T) (M.point b) s by
    obtain ⟨x, hx, red_eq⟩ := lifts
    refine ⟨_, hx.isDualisingSectionAt hf, fun a ha ↦ ?_⟩
    rw [redForm_smul_diff (hx.integral a ha) (hf _ ha.1).mem_ring, red_eq a ha]
    simpa [Branch.value, ρ] using residue ha (one_mem _)
  -- A local section `g` of `O(-T)` vanishes at a marked point, and otherwise the `ρ` add up to
  -- zero.
  refine isReductionOfSectionAt_of_isOrthogonalAt hf fun g hg ↦ ?_
  have mem : g ∈ M.point b := hg.mem_point (by simp)
  have product : b.value g * ∑ᶠ a ∈ M.branchesAt (M.point b), (ρ a : ResidueField W) = 0 := by
    obtain ⟨Q, hQ : Q ∈ T, sp_eq⟩ | ne := special
    · have vanishes : b.redValuation g < 1 :=
        redValuation_lt_one_of_sp_eq sp_eq mem (hg.valuation_lt_one sp_eq (by simp [hQ]))
      rw [Branch.value, b.2.value_eq_zero vanishes, zero_mul]
    · have sum_eq : ∑ᶠ a ∈ M.branchesAt (M.point b), (ρ a : ResidueField W) = ρ b + ρ c := by
        rw [finsum_mem_eq_finite_toFinset_sum _ (M.finite_branchesAt _)]
        exact Finset.sum_eq_add_of_mem b c (by simpa [branchesAt]) (by simpa) ne.symm
          fun a _ other ↦ by simp [ρ, other]
      rw [sum_eq]
      simp [ρ, ne]
  rw [← product, pairingAt, residueAt_apply, mul_finsum_mem]
  exact finsum_mem_congr rfl fun a ha ↦ residue ha mem

/-- On a branch through a special point the reduction of some section of `ω(T)` has a residue. -/
theorem exists_isDualisingSectionAt_res_ne_zero (hb : b.1 ∈ M.components)
    (special : M.point b ∈ M.specialPoints T) :
    ∃ η, M.IsDualisingSectionAt T (M.point b) η ∧ b.2.res (b.1.redForm η) ≠ 0 := by
  obtain ⟨c, hc, second⟩ : ∃ c ∈ M.branchesAt (M.point b), M.point b ∈ M.sp '' T ∨ c ≠ b :=
    special.elim (fun node ↦ (node.exists_ne b).imp fun _ ↦ .imp_right .inr)
      fun marked ↦ ⟨b, ⟨hb, rfl⟩, .inl marked⟩
  obtain ⟨η, hη, residue⟩ := exists_isDualisingSectionAt_res_eq hb hc second
  exact ⟨η, hη, by simp [residue b ⟨hb, rfl⟩]⟩

/-! ### Points at which the sections have simple poles -/

variable (M T p) in
/-- The reductions of all sections of `ω(T)` at `p` have at most simple poles on the branches
through `p`. This holds at an unmarked ordinary double point of the special fibre and fails at a
cusp. -/
def SectionsHaveSimplePoles : Prop :=
  ∀ η, M.IsDualisingSectionAt T p η → ∀ b ∈ M.branchesAt p, -1 ≤ b.2.ordForm (b.1.redForm η)

namespace SectionsHaveSimplePoles

variable (h : M.SectionsHaveSimplePoles T (M.point b))
include h

/-- Let the sections of `ω(T)` have at most simple poles at a point, as at an unmarked ordinary
double point. A family `s` of functions on the components that vanishes on the branches through the
point is the reduction of a local section of `O(-T)`: a function that is regular at the point and
zero at the marks above it. -/
theorem isReductionOfSectionAt (zero : ∀ c ∈ M.branchesAt (M.point b), c.2.1 (s c.1) < 1) :
    M.IsReductionOfSectionAt (-.ofSet T) (M.point b) s := by
  -- By duality it suffices that `s y df` has no residue for a local section `y df` of `ω(T)`. On
  -- each branch the zero of `s` cancels the pole of `y df`.
  obtain ⟨f, hf⟩ := M.exists_isSeparatingOnComponents
  refine isReductionOfSectionAt_of_isOrthogonalAt hf fun y hy ↦ ?_
  rw [sub_neg_eq_add] at hy
  refine residueAt_apply.trans (finsum_mem_of_eqOn_zero fun c hc ↦ ?_)
  have simple := h _ (hy.isDualisingSectionAt hf) c hc
  calc c.2.res (c.1.red y • s c.1 • diff _ (c.1.red f))
      = c.2.value (s c.1) * c.2.res (c.1.redForm (y • diff K f)) := by
        rw [smul_comm, ← redForm_smul_diff (hy.integral c hc) (hf _ hc.1).mem_ring,
          c.2.res_smul_of_simple_pole c.2.deg_eq_one (zero c hc).le simple]
    _ = 0 := by rw [c.2.value_eq_zero (zero c hc), zero_mul]

/-- Let the sections of `ω(T)` have simple poles at a point, and let the function `z V` vanish on
the branches of `V` through the point, for each component `V`. Then one local section `g` of `O(-T)`
has `|z V - g| < 1` along all components `V` through the point. -/
theorem exists_norm_sub_lt_one {z : ConstantReduction W L → L}
    (zero : ∀ c ∈ M.branchesAt (M.point b), c.ring.valuation (z c.1) < 1) :
    ∃ g, M.IsLocalSection (-.ofSet T) (M.point b) g ∧
      ∀ c ∈ M.branchesAt (M.point b), c.1.norm (z c.1 - g) < 1 := by
  -- Lift the reductions of the `z V`, which vanish on the branches, to one local section `g`.
  replace zero (c : Branch W L) (hc) : z c.1 ∈ c.1.ring ∧ c.redValuation (z c.1) < 1 :=
    c.valuation_lt_one_iff.1 (zero c hc)
  obtain ⟨g, hg, red_eq⟩ : M.IsReductionOfSectionAt _ _ fun V ↦ V.red (z V) :=
    h.isReductionOfSectionAt fun c hc ↦ (zero c hc).2
  refine ⟨g, hg, fun c hc ↦ ?_⟩
  -- Integral functions with the same reduction differ by a function of norm less than one.
  rw [← c.1.red_eq_red_iff (zero c hc).1 (hg.integral c hc), red_eq c hc]

/-- If the sections of `ω(T)` have simple poles at a point, then some function regular at the point
has zeros of given orders `r > 0` on the branches through it and vanishes at the marks specialising
to it. -/
theorem exists_ord_eq_vanishing_on_marks {r : Branch W L → ℤ} (pos : ∀ c, 0 < r c) :
    ∃ x ∈ M.point b, (∀ c ∈ M.branchesAt (M.point b), c.ord x = r c) ∧
      ∀ Q ∈ T, M.sp Q = M.point b → Q.1 x < 1 := by
  -- Lift functions `y V` on the components that have these zeros.
  classical
  obtain ⟨y, order⟩ := M.exists_forall_ord_eq (M.point b) r
  have vanishes (c) (hc : c ∈ M.branchesAt (M.point b)) : c.2.1 (y c.1) < 1 :=
    c.2.valuation_lt_one_of_ord_pos ((pos c).trans_eq (order c hc).symm)
  obtain ⟨x, hx, red_eq⟩ := h.isReductionOfSectionAt vanishes
  exact ⟨x, hx.mem_point (by simp), fun c hc ↦ by rw [Branch.ord, red_eq c hc, order c hc],
    fun Q hQ near ↦ hx.valuation_lt_one near (by simp [hQ])⟩

/-- If the sections of `ω(T)` have simple poles at a point with one branch, then the point lies
under a residue disc, on which no mark but the centre lies. -/
theorem exists_isResidueDisc (hb : b.1 ∈ M.components) (smooth : M.point b ∉ M.nodes) :
    ∃ u Q, M.IsResidueDisc b u Q ∧ ∀ R ∈ T, M.sp R = M.point b → R = Q :=
  have ⟨u, mem, simple, zero⟩ := h.exists_ord_eq_vanishing_on_marks fun _ ↦ one_pos
  have ⟨Q, disc⟩ := Model.exists_isResidueDisc hb smooth mem (simple b ⟨hb, rfl⟩)
  ⟨u, Q, disc, fun R hR near ↦ disc.eq_of_valuation_lt_one near (zero R hR near)⟩

end SectionsHaveSimplePoles

/-! ### Generators -/

/-- Let `u` be regular at an unmarked point. If `du` has norm one on the components through the
point and no zero at the places above it, then it generates `ω(T)` there. -/
theorem isDualisingGeneratorAt_diff (hu : u ∈ M.point b)
    (norm : ∀ c ∈ M.branchesAt (M.point b), c.1.formNorm (diff K u) = 1)
    (order : ∀ Q, M.sp Q = M.point b → Q.ordForm (diff K u) = 0)
    (unmarked : M.point b ∉ M.sp '' T) : M.IsDualisingGeneratorAt T (M.point b) (diff K u) :=
  have ne : diff K u ≠ 0 :=
    (M.branchesAt_nonempty b).elim fun c hc ↦ ne_zero_of_formNorm_eq_one (norm c hc)
  { ne_zero := ne
    ordForm_eq Q through := by
      have sp_eq : M.sp Q = M.point b := sp_eq_point_iff.2 through
      simpa [order Q sp_eq] using fun mem : Q ∈ T ↦ unmarked ⟨Q, mem, sp_eq⟩
    formNorm_eq_one := forall_of_forall_branchesAt norm
    -- Write `du = u (du / u)`.
    isIntegralLogForm _ hU := ⟨u, hU hu, u, (smul_inv_smul₀ (ne_zero_of_diff_ne_zero ne) _).symm⟩ }

/-- On a residue disc without marks the differential of the coordinate generates `ω(T)`. -/
theorem IsResidueDisc.isDualisingGeneratorAt {Q} (h : M.IsResidueDisc b u Q)
    (unmarked : M.point b ∉ M.sp '' T) : M.IsDualisingGeneratorAt T (M.point b) (diff K u) :=
  isDualisingGeneratorAt_diff h.mem
    (by simp [h.branchesAt_eq, (b.isSeparating_red h.simple).formNorm_diff])
    (fun _ ↦ h.ordForm_diff) unmarked

/-- **Hartogs' lemma for forms.** Let `θ` generate `ω(T)` at the centre of `U`. Let the form `y ηⁿ`
have norm at most one on the components through this point, and among the places through it poles
only on `T`, of order at most `n`. Then the coefficient `y (η / θ)ⁿ` is regular at the point. -/
theorem IsDualisingGeneratorAt.mul_formRatio_pow_mem {U : ValuationSubring L} {y : L} {n : ℕ}
    (hθ : M.IsDualisingGeneratorAt T (M.localRing U) θ) (hU : U.LiesOver W)
    (integral : ∀ V ∈ M.components,
      (M.localRing U : Set L) ⊆ V.ring → V.norm y * V.formNorm η ^ n ≤ 1)
    (poles : ∀ Q : Place K L, (M.localRing U : Set L) ⊆ Q.ring →
      Q.1 y ≤ exp ((n • (divForm η + .ofSet T) :) Q)) :
    y * formRatio η θ ^ n ∈ M.localRing U := by
  refine mem_localRing_of_no_poles hU (fun V hV on ↦ ?_) fun Q hQ ↦ ?_
  · -- On a component `θ` has norm one, so the coefficient has the norm of the form.
    simpa [← V.norm_le_one_iff, V.norm_formRatio (hθ.formNorm_eq_one V hV on)]
      using integral V hV on
  · -- At a mark the simple pole of `θ` cancels that of the form.
    grw [Q.mem_ring_iff, map_mul, map_pow, poles Q hQ, Q.valuation_formRatio_le hθ.ne_zero,
      hθ.ordForm_eq Q hQ, ← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
    -- The exponents `n (ord η + T)` and `n (-T - ord η)` add up to zero.
    simp [mul_sub, add_comm]

namespace IsDualisingGeneratorAt

/-- A logarithmic generator of `ω(T)` at a point `p'` is a section on every model, at each point
above `p'`. -/
theorem isDualisingSectionAt {M' : Model W L} {p' : Subalgebra W L}
    (hθ : M'.IsDualisingGeneratorAt T p' θ) (above : p' ≤ p) : M.IsDualisingSectionAt T p θ where
  formNorm_le_one _ _ on := (hθ.isIntegralLogForm _ (.trans above on)).formNorm_le_one
  le_ordForm Q on := (hθ.ordForm_eq Q (.trans above on)).ge

variable (hθ : M.IsDualisingGeneratorAt T (M.point b) θ)
include hθ

theorem formNorm_eq_one_of_mem (hc : c ∈ M.branchesAt (M.point b)) : c.1.formNorm θ = 1 :=
  hθ.formNorm_eq_one c.1 hc.1 fun _ ↦ mem_ring_of_mem_point hc

/-- Every section of `ω(T)` is a regular multiple of the generator. -/
theorem formRatio_mem (hη : M.IsDualisingSectionAt T (M.point b) η) :
    formRatio η θ ∈ M.point b := by
  -- This is Hartogs' lemma for the form `1 η¹`.
  have mem : 1 * formRatio η θ ^ 1 ∈ M.point b := hθ.mul_formRatio_pow_mem b.liesOver
    (fun V hV on ↦ by simpa using hη.formNorm_le_one V hV on)
    fun Q hQ ↦ by simpa [← exp_add, neg_le_iff_add_nonneg] using hη.le_ordForm Q hQ
  simpa using mem

/-- A form whose ratio to a generator is a unit is a generator. -/
theorem of_isUnitIn (unit : IsUnitIn (M.point b) (formRatio η θ)) :
    M.IsDualisingGeneratorAt T (M.point b) η := by
  have ne : η ≠ 0 := (formRatio_eq_zero_iff hθ.ne_zero).not.1 unit.ne_zero
  -- The ratio is a unit of each valuation ring that contains the point.
  refine ⟨ne, fun Q hQ ↦ ?_, fun V hV on ↦ ?_, fun U hU ↦ ?_⟩
  · have order : Q.ord (formRatio η θ) = 0 := Q.ord_eq_zero_of_isUnitIn (unit.mono hQ)
    rwa [Q.ord_formRatio ne hθ.ne_zero, sub_eq_zero, hθ.ordForm_eq Q hQ] at order
  · rw [← norm_formRatio (hθ.formNorm_eq_one V hV on), V.norm_eq_one_iff.2 (unit.mono on)]
  · simpa [formRatio_smul_cancel hθ.ne_zero] using (hθ.isIntegralLogForm U hU).smul (hU unit.mem)

/-- Where `ω(T)` has a logarithmic generator, the reductions of its sections have at most simple
poles on the branches. -/
theorem sectionsHaveSimplePoles : M.SectionsHaveSimplePoles T (M.point b) := fun η hη c hc ↦ by
  have subset := hc.2 ▸ point_subset_ring c
  rw [← formRatio_smul_cancel hθ.ne_zero η]
  exact ((hθ.isIntegralLogForm _ subset).smul (subset (hθ.formRatio_mem hη))).neg_one_le_ordForm

/-- The residues of a section `η` on the branches through the point are those of the generator `θ`
times the value of `η / θ` at the point. -/
theorem res_redForm (hη : M.IsDualisingSectionAt T (M.point b) η)
    (hc : c ∈ M.branchesAt (M.point b)) :
    c.2.res (c.1.redForm η) = b.value (formRatio η θ) * c.2.res (c.1.redForm θ) := by
  have subset := hc.2 ▸ point_subset_ring c
  have mem := hθ.formRatio_mem hη
  obtain ⟨integral, regular⟩ := c.mem_ring_iff.1 (subset mem)
  have simple := (hθ.isIntegralLogForm _ subset).neg_one_le_ordForm
  calc c.2.res (c.1.redForm η) = c.2.res (c.1.red (formRatio η θ) • c.1.redForm θ) := by
        rw [← redForm_smul integral (hθ.formNorm_eq_one_of_mem hc).le,
          formRatio_smul_cancel hθ.ne_zero]
    _ = c.value (formRatio η θ) * c.2.res (c.1.redForm θ) :=
        c.2.res_smul_of_simple_pole c.2.deg_eq_one regular simple
    _ = _ := by rw [value_eq_of_point_eq hc.2.symm mem]

variable (hb : b.1 ∈ M.components)
include hb

/-- If `ω(T)` has a logarithmic generator at a point, then every section with a nonzero residue on a
branch there is a logarithmic generator. -/
theorem of_res_ne_zero (hη : M.IsDualisingSectionAt T (M.point b) η)
    (residue : b.2.res (b.1.redForm η) ≠ 0) : M.IsDualisingGeneratorAt T (M.point b) η := by
  rw [hθ.res_redForm hη ⟨hb, rfl⟩] at residue
  exact hθ.of_isUnitIn
    (isUnitIn_of_value_ne_zero (hθ.formRatio_mem hη) (left_ne_zero_of_mul residue))

/-- A logarithmic generator of `ω(T)` has a nonzero residue on a branch through a special point,
since some section has. -/
theorem res_ne_zero (special : M.point b ∈ M.specialPoints T) : b.2.res (b.1.redForm θ) ≠ 0 := by
  obtain ⟨η, hη, residue⟩ := exists_isDualisingSectionAt_res_ne_zero hb special
  rw [hθ.res_redForm hη ⟨hb, rfl⟩] at residue
  exact right_ne_zero_of_mul residue

/-- **Log canonical points have at most two branches.** Let `ω(T)` have a logarithmic generator at a
point, and let `b` and `c` be branches through it, with `b` marked or `c ≠ b`. Then there is no
other branch through the point. So there are at most two, and only one at a marked point. -/
theorem branchesAt_subset (hc : c ∈ M.branchesAt (M.point b))
    (special : M.point b ∈ M.sp '' T ∨ c ≠ b) :
    M.branchesAt (M.point b) ⊆ {b, c} := fun a ha ↦ by_contra fun other ↦ by
  -- The section with residues only on `b` and `c` generates, so it has a residue on a further
  -- branch.
  obtain ⟨ne_b, ne_c⟩ : a ≠ b ∧ a ≠ c := not_or.1 other
  obtain ⟨η, hη, residue⟩ := exists_isDualisingSectionAt_res_eq hb hc special
  have generates : M.IsDualisingGeneratorAt T (M.point a) η :=
    ha.2 ▸ hθ.of_res_ne_zero hb hη (by simp [residue b ⟨hb, rfl⟩])
  have node : M.point a ∈ M.nodes := ⟨a, ⟨ha.1, rfl⟩, b, ⟨hb, ha.2.symm⟩, ne_b⟩
  exact generates.res_ne_zero ha.1 (.inl node) (by simp [residue a ha, ne_b, ne_c])

end IsDualisingGeneratorAt

end Model

end Curve
