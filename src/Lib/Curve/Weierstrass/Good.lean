import Lib.Curve.Pointed.Embedding
import Lib.Curve.Weierstrass.Disc
import Lib.StableReduction.Stability.Disc

/-!
# Good reduction of pointed curves

This file gives a criterion for good reduction by Weierstrass equations, like the unit discriminant
of an elliptic curve. Let `L / K` be a function field of genus `g` over an algebraically closed
field with a valuation ring `W`. The pointed curve `D` has a place (the centre), with a uniformiser
`t`, and `n` marked places, `2 g + n ≥ 2`. A function is *monic* of order `k` if it is
`t ^ (-k) + ⋯` at the centre and has no other pole. A Weierstrass form (`IsWeierstrassForm`) is a
list of monic functions `f k`; its coordinates are the coefficients of their equations and their
values at the marks. A *good model* (`IsSmoothModel`) has one component, is smooth, separates the
centre and the marks, and has the local coordinate `t` at the centre; by definition the residue
characteristic is zero or exceeds `baseOrder g ^ 2`. Its special fibre has genus `g`
(`IsSmoothModel.isOfGenus_reduction`), and no residue disc about the centre without marks is larger
than its own (`IsSmoothModel.one_le_valuation`). A *certificate* (`IsCertificate`) is a list of
coordinates that are integral for the `f k`, `k ≥ 2 g`, and satisfy the Jacobian criterion after
reduction: one function separates the marks, and the critical points of two plane models. It asks
the same of the residue characteristic.

A good model for some coordinate `u = t + ⋯` exists if and
only if a certificate does (`IsSmoothModel.exists_isCertificate`,
`IsWeierstrassForm.exists_isSmoothModel`). A certificate is the lift of a general form of the
special fibre; conversely two of its functions give a local coordinate at each point of a
model. This is used to recognise good reduction from the coordinates of a curve.

Reference: Deuring, Reduktion algebraischer Funktionenkörper nach Primdivisoren des
Konstantenkörpers, 1942.
-/

open IsLocalRing LaurentSeries PointedCurve Weierstrass WithZero
open Finsupp (single)

namespace PointedCurve

variable {K : Type} [Field K] {g n : ℕ} (W : ValuationSubring K) (z : WeierstrassCoord g n → K)

/-- The critical values of the base function on one of two plane models, chosen by `l = 0, 1`. With
`q = baseOrder g`, the coordinates `z` contain the coefficients of the equation `G(y, a) = 0` of
`a = f (q - 1 - l)` over the base function `y = f q`; its index is `spaceRow g l`. Read it as an
equation of `y` over `a` (`IsRoot.swap`). These are the values of `y` at the solutions in `K` where
`∂G / ∂y` vanishes. Over the other values of `y` the plane curve is smooth, with the coordinate
`a`. -/
def criticalValues (l : Fin 2) : Set K :=
  Prod.snd '' criticalPoints (-(z ∘ .coeff (spaceRow g l)) ∘ Term.swap)

/-- A certificate of good reduction, for the coordinates `z` of a Weierstrass form: they are
integral in the orders `k ≥ 2 g`, and after reduction the base function separates the marks, and
also the critical points of two plane models; the residue characteristic is zero or large. It
imitates an integral Weierstrass equation of an elliptic curve with a unit discriminant. -/
structure IsCertificate : Prop where
  /-- The coefficients of the equations of the `f k`, `k ≥ 2 g`, and their values at the marks lie
  in `W`. -/
  integral (p : High g n) : z p ∈ W
  /-- The values of the base function at two marks are incongruent modulo the maximal ideal. -/
  marks {i j : Fin n} : i ≠ j → 1 ≤ W.valuation (z (spaceValue g 0 i) - z (spaceValue g 0 j))
  /-- So are its values at a critical point of one plane model and at one of the other. -/
  apart : ∀ a ∈ criticalValues z 0, ∀ b ∈ criticalValues z 1, 1 ≤ W.valuation (a - b)
  /-- The residue characteristic is zero or exceeds `baseOrder g ^ 2`. -/
  tame : IsUnit (weightMultiple g : W)

end PointedCurve

namespace Curve

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [IsFunctionField K L]
    {W : ValuationSubring K}
  {g n k q : ℕ} {D : Pointed K L n} {t u a y : L} {f : ℕ → L} {z : WeierstrassCoord g n → K}
  {M : Model W L} {c : Branch W L}

local notation "κ" => ResidueField W

omit [IsAlgClosed K] [IsFunctionField K L] in
/-- An integral equation between integral functions reduces. -/
theorem ConstantReduction.isRoot_red {V : ConstantReduction W L} (hy : y ∈ V.ring) (ha : a ∈ V.ring)
    {e : Term q k → W} (root : IsRoot (W.subtype ∘ e) y a) :
    IsRoot (residue W ∘ e) (V.red y) (V.red a) := by
  have integral : IsRoot e (⟨y, hy⟩ : V.ring) ⟨a, ha⟩ :=
    .of_map (e := W.subtype) (φ := V.ring.subtype) (fun _ ↦ rfl) Subtype.val_injective root
  simpa only [V.red_of_mem hy, V.red_of_mem ha] using!
    integral.map (φ := residue V.ring) fun _ ↦ rfl

/-- **Reduction keeps the dimension** (Deuring). Let the integral members of `L(E)` reduce at the
Gauss point `V` into `L(E')`, for a divisor `E'` of the residue field with `ℓ(E') = ℓ(E)`. Then each
member of `L(E')` is such a reduction. -/
theorem ConstantReduction.exists_red_eq_of_ell_eq {V : ConstantReduction W L} {E : Divisor K L}
    {E' : Divisor κ V.Residue} (dim : E'.ell = E.ell)
    (into : ∀ a ∈ E.sections, a ∈ V.ring → V.red a ∈ E'.sections) {b} (hb : b ∈ E'.sections) :
    ∃ a ∈ E.sections, a ∈ V.ring ∧ V.red a = b := by
  -- On the model whose only component is `V`, some `ℓ(E)` members `e j` have independent
  -- reductions. These span `L(E')`.
  obtain ⟨e, he, independent⟩ := V.model.exists_linearIndependent_red E
  have integral {a} (ha : a ∈ V.model.sections E) : a ∈ V.ring :=
    (Model.mem_sections.1 ha).2 V (by simp)
  replace independent : LinearIndependent κ fun j ↦ V.red (e j) :=
    independent.map' (LinearEquiv.piUnique κ fun U : ({V} : Finset _) ↦ U.1.Residue).toLinearMap
      (LinearEquiv.ker _)
  have spans : Submodule.span κ (.range fun j ↦ V.red (e j)) = E'.sections :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j ↦ into _ (he j).1 (integral (he j))))
      (by simpa [finrank_span_eq_card independent] using! dim.symm)
  -- Write `b` as a combination of the reductions, and lift the coefficients to `W`.
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 (spans.ge hb)
  obtain ⟨a, ha, red_eq⟩ := Model.exists_red_eq_sum he c
  exact ⟨a, ha.1, integral ha, red_eq V (by simp)⟩

/-- **The genus does not drop** (good reduction in the sense of Deuring). If each point of the
special fibre of a Gauss point `V` lies under a residue disc, its residue field has the genus of
`L`. -/
theorem ConstantReduction.genus_eq_of_isResidueDisc (V : ConstantReduction W L)
    (disc : ∀ P, ∃ u Q, V.model.IsResidueDisc ⟨V, P⟩ u Q) : V.genus = Curve.genus K L := by
  -- The differentials of the coordinates generate the dualising sheaf, and there is no node. So
  -- this sheaf has the degree `2 g_V - 2`.
  choose a Q disc using disc
  have smooth (P) : V.model.point ⟨V, P⟩ ∉ V.model.nodes := (disc P).smooth
  have nodal : V.model.IsNodal := ⟨by
    rintro ⟨V', P⟩ mem
    obtain rfl : V' = V := Finset.mem_singleton.1 mem
    exact ⟨diff K (a P), (disc P).isDualisingGeneratorAt (by simp)⟩⟩
  have degree : (2 * V.genus - 2 : ℤ) = 2 * Curve.genus K L - 2 := by
    simpa [Model.logDegree, smooth] using nodal.sum_logDegree
  omega

namespace Pointed

/-! ### Good models -/

variable (g D t c) in
/-- Good reduction of a pointed curve of genus `g` (`IsOfGenus`) with a tangent vector, at the Gauss
point `c.1`. The model of this Gauss point is smooth: each point of its special fibre lies under a
residue disc. The centre and the marks have distinct specialisations, and the residue disc of the
centre, above the point `c`, has the coordinate `t`. The residue characteristic is zero or exceeds
`baseOrder g ^ 2`. Such a model is called good. -/
structure IsSmoothModel : Prop extends D.IsTangentDisc t t c, D.IsOfGenus g where
  /-- The places above each point of the special fibre form a residue disc. -/
  exists_isResidueDisc (P) : ∃ u Q, c.1.model.IsResidueDisc ⟨c.1, P⟩ u Q
  /-- The marks have distinct specialisations. -/
  sp_injective : (c.1.model.sp ∘ D.marked).Injective
  /-- The residue characteristic is zero or exceeds `baseOrder g ^ 2`. -/
  isUnit_weightMultiple : IsUnit (weightMultiple g : W)

/-- Let `weightMultiple g` be a unit in `W`. The model of a tangent disc is good (`IsSmoothModel`)
for the coordinate `u` of the disc if any two marks give incongruent values to some integral
function with no pole off the centre, and the other points of the special fibre lie under residue
discs too. -/
theorem IsTangentDisc.isSmoothModel (h : D.IsTangentDisc t u c) (curve : D.IsOfGenus g)
    (unit : IsUnit (weightMultiple g : W))
    (separates : ∀ i j, i ≠ j → ∃ a ∈ D.centre.affineRing, a ∈ c.1.ring ∧
      1 ≤ W.valuation ((D.marked i).value a - (D.marked j).value a))
    (discs : ∀ P ≠ c.2, ∃ u Q, c.1.model.IsResidueDisc ⟨c.1, P⟩ u Q) :
    IsSmoothModel g D u c :=
  { h, curve with
    sp_injective i j same := by_contra fun ne ↦ by
      -- At two marks above one point an integral function has congruent values.
      obtain ⟨a, regular, integral, apart⟩ := separates i j ne
      exact apart.not_gt
        (Model.valuation_value_sub_lt_one same (h.mem_sp_marked regular integral i))
    isTangent := Place.isTangent_refl h.isTangent.symm.ne_zero
    exists_isResidueDisc P := by
      obtain rfl | ne := eq_or_ne P c.2
      · exact ⟨u, _, h.toIsResidueDisc⟩
      · exact discs P ne
    isUnit_weightMultiple := unit }

namespace IsSmoothModel

variable (h : IsSmoothModel g D t c)
include h

/-- The special fibre of a good model as a pointed curve over the residue field: its centre and its
marks are the specialisations of those of `D`. -/
noncomputable def reduction : Pointed κ c.1.Residue n where
  centre := c.2
  marked i := (c.1.exists_sp_eq (D.marked i)).choose
  deg_centre := c.2.deg_eq_one
  deg_marked _ := Place.deg_eq_one _
  marked_ne i eq := h.sp_ne i ((c.1.exists_sp_eq _).choose_spec.trans (by rw [eq]))
  injective i j eq := h.sp_injective <| (c.1.exists_sp_eq _).choose_spec.trans <|
    congr(c.1.model.point ⟨c.1, $eq⟩).trans (c.1.exists_sp_eq _).choose_spec.symm

theorem sp_marked (i : Fin n) :
    c.1.model.sp (D.marked i) = c.1.model.point ⟨c.1, h.reduction.marked i⟩ :=
  (c.1.exists_sp_eq (D.marked i)).choose_spec

/-- The special fibre has genus `g`. -/
theorem isOfGenus_reduction : h.reduction.IsOfGenus g where
  genus_eq := (c.1.genus_eq_of_isResidueDisc h.exists_isResidueDisc).trans h.genus_eq
  two_le := h.two_le
  weightMultiple_ne_zero := by simpa using (h.isUnit_weightMultiple.map (residue W)).ne_zero

/-- **Monic functions lift.** For `k ≥ 2 g`, a function `t ^ (-k) + ⋯` on the special fibre with no
other pole is the reduction of an integral function of the same kind. -/
theorem exists_isMonic_red_eq (hk : 2 * g ≤ k) {b} (hb : c.2.IsMonic (c.1.red t) k b) :
    ∃ a ∈ c.1.ring, D.centre.IsMonic t k a ∧ c.1.red a = b := by
  -- Fix an integral monic function `e`. The monic functions are `e + L(E)` on the curve, and
  -- `red e + L(E')` on the special fibre. Both spaces have the dimension `k - g`.
  obtain ⟨e, e_mem, monic⟩ := h.exists_isMonic (h.genus_eq ▸ hk)
  let E : Divisor K L := single D.centre (k - 1)
  let E' : Divisor κ c.1.Residue := single c.2 (k - 1)
  have generic {a} (ha : a ∈ E.sections) : D.centre.IsMonic t k (e + a) :=
    monic.isMonic_iff_sub_mem.2 (by rwa [add_sub_cancel_left])
  have special {b} (hb : c.2.IsMonic (c.1.red t) k b) : b - c.1.red e ∈ E'.sections :=
    (h.isMonic_red monic e_mem).isMonic_iff_sub_mem.1 hb
  have same : (E'.ell : ℤ) = E.ell := by
    grind [Place.ell_single_of_le D.deg_centre, Place.ell_single_of_le c.2.deg_eq_one, h.genus_eq,
      h.isOfGenus_reduction.genus_eq]
  -- Monic functions reduce to monic functions. So `L(E)` reduces into `L(E')`, and hence onto it.
  have into (a) (ha : a ∈ E.sections) (integral : a ∈ c.1.ring) : c.1.red a ∈ E'.sections := by
    simpa [c.1.red.map_add e_mem integral] using
      special (h.isMonic_red (generic ha) (add_mem e_mem integral))
  obtain ⟨a, ha, integral, eq : c.1.red a = b - c.1.red e⟩ :=
    c.1.exists_red_eq_of_ell_eq (Nat.cast_injective same) into (special hb)
  exact ⟨e + a, add_mem e_mem integral, generic ha, by
    rw [c.1.red.map_add e_mem integral, eq, add_sub_cancel]⟩

/-- **Values at the marks reduce.** Let a function have no pole off the centre, be integral on the
good model, and have the value `w ∈ W` at a mark. Then its reduction has the residue of `w` as its
value at the corresponding mark of the special fibre. -/
theorem marked_mem_fibre_red (regular : a ∈ D.centre.affineRing) (integral : a ∈ c.1.ring)
    {i} {w : W} (value : D.marked i ∈ fibre K a w) :
    h.reduction.marked i ∈ fibre κ (c.1.red a) (residue W w) := by
  -- The function `a - w` is regular at the point under the mark and vanishes at the mark.
  have mem := h.mem_point_of_ne regular integral (h.reduction.marked_ne i)
  rw [mem_fibre, ← c.1.red_sub_algebraMap integral]
  exact Model.redValuation_lt_one_of_sp_eq (h.sp_marked i) (sub_mem mem (algebraMap_mem _ w)) value

/-- **Weierstrass forms lift.** Let the functions `f' k = t ^ (-k) + ⋯` be a Weierstrass form of the
special fibre of a good model, with the coordinates `z'`. Then the curve has a form `f` whose
coordinates `z p` in the pole orders `k ≥ 2 g` (`High`) are integral and reduce to `z' p`. These are
the coefficients of the equation of `f k` and its values at the marked places. -/
theorem exists_isWeierstrassForm {f' z'}
    (form : h.reduction.IsWeierstrassForm (g := g) (c.1.red t) f' z') :
    ∃ (f : _) (z : WeierstrassCoord g n → K) (mem : ∀ p : High g n, z p ∈ W),
      D.IsWeierstrassForm t f z ∧ ∀ p : High g n, residue W ⟨z p, mem p⟩ = z' p := by
  -- Lift the members `f' k` with `k ≥ 2 g`, and take a form that contains the lifts `a k`.
  choose! a mem monic red_eq using fun k hk (high : 2 * g ≤ k) ↦
    h.exists_isMonic_red_eq high (form.monic k hk (form.mem_poleOrders high))
  obtain ⟨f, z, lift, same⟩ := h.toIsOfGenus.exists_isWeierstrassForm h.ord_eq_one a
  have lifts {k} (hk : k ∈ Set.Ioc 0 (baseOrder g)) (high : 2 * g ≤ k) :
      D.centre.IsMonic t k (f k) ∧ f k ∈ c.1.ring ∧ c.1.red (f k) = f' k := by grind
  have ⟨_, base_mem, base_red⟩ := lifts baseOrder_mem_Ioc (by grind [lt_baseOrder g])
  -- The lifts are integral, hence so are their coordinates.
  have coord_mem (p : High g n) : z p ∈ W :=
    have ⟨_, integral, _⟩ := lifts p.1.poleOrder_mem p.2
    h.coord_mem lift base_mem _ integral
  refine ⟨f, z, coord_mem, lift, fun p ↦ ?_⟩
  obtain ⟨member, integral, red⟩ := lifts p.1.poleOrder_mem p.2
  obtain ⟨⟨k, term⟩ | ⟨k, i⟩, high⟩ := p
  · -- The equation of `f k` reduces to an equation of `f' k`, and there is only one.
    let e (s) : W := ⟨z (.coeff k s), coord_mem ⟨.coeff k s, high⟩⟩
    have reduced : IsRoot (residue W ∘ e) (f' (baseOrder g)) (f' k) := by
      simpa only [base_red, red] using!
        c.1.isRoot_red (e := e) base_mem integral (lift.isRoot k member.mem_poleOrders)
    exact congrFun ((form.pairAt k (form.mem_poleOrders high)).coeff_eq reduced) term
  · -- The value at the mark reduces to a value of `f' k`, and there is only one.
    let w : W := ⟨z (.value k i), coord_mem ⟨.value k i, high⟩⟩
    have reduced : h.reduction.marked i ∈ fibre κ (f' k) (residue W w) := by
      simpa only [red] using! h.marked_mem_fibre_red (w := w) member.regular integral
        (lift.mem_fibre k i member.mem_poleOrders)
    exact fibre.unique reduced (form.mem_fibre k i (form.mem_poleOrders high))

variable {c' : Branch W L}

/-- **The disc of a good model is the largest.** Let the centre lie in a second residue disc without
marks. If a function has no pole off the centre and is integral at the Gauss point of
this disc, then it is integral at that of the good model. This uses `2 g + n ≥ 2`. -/
theorem mem_ring_of_isTangentDisc {t'} (h' : D.IsTangentDisc t' u c')
    (regular : a ∈ D.centre.affineRing) (integral : a ∈ c'.1.ring) : a ∈ c.1.ring := by
  -- Otherwise the Gauss points differ, and the first lies in the second disc by the maximum
  -- principle.
  by_contra notMem
  have ne : c.1 ≠ c'.1 := fun eq ↦ notMem (by rwa [eq])
  obtain ⟨P', inside⟩ := c'.1.exists_point_subset c.1.liesOver.algebraMap_mem
  obtain rfl : P' = c'.2 :=
    by_contra fun off ↦ notMem (inside (h'.mem_point_of_ne regular integral off))
  -- In turn the second lies in the disc above some point `b` of the good model.
  obtain ⟨b, above⟩ := c.1.exists_point_subset c'.1.liesOver.algebraMap_mem
  obtain ⟨_, _, disc⟩ := h.exists_isResidueDisc b
  -- Some form `η ≠ 0` has its poles at marks outside this disc.
  obtain ⟨η, η_ne, no_pole⟩ : ∃ η ≠ (0 : Ω[L⁄K]), ∀ P : Place K L,
      P ∉ Set.range D.marked ∨ c.1.model.sp P = c.1.model.point ⟨c.1, b⟩ → 0 ≤ P.ordForm η := by
    by_cases line : regularForms K L = ⊥
    · -- A line has two marks, so one lies outside. Take `dy` for a `y` with its only pole there.
      have : Nontrivial (Fin n) :=
        Fin.nontrivial_iff_two_le.2 (by grind [h.two_le, h.genus_eq, genus, finrank_bot])
      obtain ⟨i, outside⟩ := h.sp_injective.exists_ne (c.1.model.point ⟨c.1, b⟩)
      obtain ⟨y, mem, hy, -⟩ := (D.marked i).exists_isSeparating_mem_affineRing
      exact ⟨diff K y, hy.diff_ne_zero, fun P off ↦ P.ordForm_diff_nonneg (mem P (by grind))⟩
    · -- Otherwise take a regular form.
      obtain ⟨η, mem, η_ne⟩ := (regularForms K L).ne_bot_iff.1 line
      exact ⟨η, η_ne, fun P _ ↦ mem_regularForms_iff.1 mem P⟩
  -- It has no pole on either disc, so each of its two norms is smaller than the other.
  have lt : c.1.formNorm η < c'.1.formNorm η := h'.formNorm_lt inside ne η_ne
    fun P hP ↦ no_pole P (.inl fun ⟨i, eq⟩ ↦ h'.sp_ne i (by rwa [eq]))
  exact lt.not_gt <| disc.formNorm_lt (c := ⟨c.1, b⟩) above ne.symm η_ne
    fun P hP ↦ no_pole P (.inr hP)

/-- Let the disc of the good model have the coordinate `t`. If the centre lies in a
residue disc without marks and with a coordinate `μ t + ⋯`, then `|μ| ≥ 1`. -/
theorem one_le_valuation {μ : K} (h' : D.IsTangentDisc (μ • t) u c') : 1 ≤ W.valuation μ := by
  -- Some `e = (μ t) ^ (-k) + ⋯` is integral on both discs. So its expansion along `t` has integral
  -- coefficients, and the first of them is `μ ^ (-k)`.
  have ne : μ ≠ 0 := left_ne_zero_of_smul h'.isTangent.ne_zero
  obtain ⟨e, integral, he⟩ := h'.exists_isMonic (k := 2 * g + 1) (by simp [h.genus_eq])
  obtain ⟨-, coeff_mem, -⟩ :=
    h.mem_functionsOver he.regular (h.mem_ring_of_isTangentDisc h' he.regular integral)
  have along : D.centre.IsExpansionAlong (μ⁻¹ • μ • t) h.expansion := by
    simpa [ne] using h.isExpansionAlong
  have leading : μ⁻¹ ^ (2 * g + 1) ∈ W := (he.startsWith_smul along).2 ▸ coeff_mem _
  simpa [← W.valuation_le_one_iff, inv_le_one₀, zero_lt_iff, ne, one_le_pow_iff] using leading

/-- **Integral forms reduce to forms.** If all coordinates `z` of a Weierstrass form lie in `W`,
then their residues are the coordinates of a Weierstrass form of the special fibre. -/
theorem exists_isWeierstrassForm_residue {z : WeierstrassCoord g n → W}
    (form : D.IsWeierstrassForm t f (W.subtype ∘ z)) :
    ∃ f', h.reduction.IsWeierstrassForm (c.1.red t) f' (residue W ∘ z) := by
  -- The base function is integral on the disc of the form, so on the good model. The other members
  -- are integral over it.
  obtain ⟨_, _, own, base⟩ := form.exists_isTangentDisc fun p ↦ (z p).2
  replace base : f (baseOrder g) ∈ c.1.ring :=
    h.mem_ring_of_isTangentDisc own form.monic_base.regular base
  have mem {k} (hk : k ∈ Set.Ioc 0 (baseOrder g)) (pole : k ∈ D.centre.poleOrders) :
      f k ∈ c.1.ring := by
    obtain rfl | lt := hk.2.eq_or_lt
    · exact base
    · exact (form.pairAt ⟨k, hk.1, lt⟩ pole).mem_ring (fun _ ↦ (z _).2) base
  -- They reduce to monic functions of the same orders, so the gaps stay the same.
  have curve := h.isOfGenus_reduction
  have monic {k} (hk : k ∈ Set.Ioc 0 (baseOrder g)) (pole : k ∈ D.centre.poleOrders) :
      c.2.IsMonic (c.1.red t) k (c.1.red (f k)) :=
    h.isMonic_red (form.monic k hk pole) (mem hk pole)
  have same : h.reduction.centre.poleOrders = D.centre.poleOrders :=
    h.toIsOfGenus.poleOrders_eq curve fun _ hk pole ↦ (monic hk pole).mem_poleOrders
  -- So the reductions are a form: equations and values reduce, and the rows of the gaps stay zero.
  exact ⟨(c.1.red <| f ·), { curve with
    monic k hk pole := monic hk (same.le pole)
    isRoot k pole := c.1.isRoot_red base (mem (Set.Ioo_subset_Ioc_self k.2) (same.le pole))
      (form.isRoot k (same.le pole))
    mem_fibre k i pole := h.marked_mem_fibre_red (form.monic k k.2 (same.le pole)).regular
      (mem k.2 (same.le pole)) (form.mem_fibre k i (same.le pole))
    eq_zero p gap := by
      have zero : z p = 0 := Subtype.ext (form.eq_zero p (by rwa [← same]))
      simp [zero] }⟩

end IsSmoothModel

/-! ### A criterion -/

local notation "E" z:arg l:arg => -(z ∘ WeierstrassCoord.coeff (spaceRow g l)) ∘ Term.swap

/-- Let `q` be the order of the base function. It takes at most `k q` values at the critical points
of its equation over the member of the order `k = spaceRow g l`. -/
theorem IsWeierstrassForm.encard_criticalValues_le (form : D.IsWeierstrassForm t f z) (l) :
    (criticalValues z l).encard ≤ spaceRow g l * baseOrder g :=
  (Set.encard_image_le ..).trans <| (form.pair l).swap.encard_criticalPoints_le
    (isUnit_spaceRow form.weightMultiple_ne_zero.isUnit l).ne_zero

/-- **General forms.** Let `2 g + n ≥ 2`, and let the characteristic be zero or exceed
`baseOrder g ^ 2` (`IsOfGenus`). For each uniformiser `t` at the centre there is a Weierstrass form
whose base function `y`, of pole order `baseOrder g`, takes distinct values at the marks, and over
each value of `y` one of the two plane models is smooth (`criticalValues`). -/
theorem IsOfGenus.exists_general_form (h : D.IsOfGenus g) (ht : D.centre.ord t = 1) :
    ∃ (f : _) (z : WeierstrassCoord g n → K), D.IsWeierstrassForm t f z ∧
      (fun i : Fin n ↦ z (spaceValue g 0 i)).Injective ∧
        Disjoint (criticalValues z 0) (criticalValues z 1) := by
  -- Take a general function `y` of order `q`, any function `a` of order `q - 1`, and a function `b`
  -- of order `q - 2` that is general for the critical points of the equation `e` of `y` over `a`.
  have lt := lt_baseOrder g
  obtain ⟨y, hy, distinct, -⟩ := Place.exists_isMonic_injOn (k := baseOrder g) ht
    (by grind [h.genus_eq]) (Set.finite_range D.marked) (by simp [D.marked_ne])
  have avoid (l) {S : Set K} (finite : S.Finite) := hy.exists_forall_criticalPoints_notMem lt.pos
    (by simpa [h.genus_eq] using (baseOrder_sub_mem l.succ).1) (coprime_baseOrder (spaceRow g l))
    finite
  obtain ⟨a, e, pair, -⟩ := avoid 0 Set.finite_empty
  have finite : (criticalPoints e).Finite := Set.finite_of_encard_le_coe <| mod_cast
    pair.encard_criticalPoints_le (isUnit_spaceRow h.weightMultiple_ne_zero.isUnit 0).ne_zero
  obtain ⟨b, d, pair', general⟩ := avoid 1 (finite.image Prod.snd)
  have ha : D.centre.IsMonic t (baseOrder g - 1) a := pair.isMonic_fst
  have hb : D.centre.IsMonic t (baseOrder g - 2) b := pair'.isMonic_fst
  -- Some form contains them.
  obtain ⟨f, z, form, same⟩ := h.exists_isWeierstrassForm ht
    fun k ↦ if k = baseOrder g - 1 then a else if k = baseOrder g - 2 then b else y
  obtain ⟨rfl, rfl, rfl⟩ :
      f (baseOrder g) = y ∧ f (baseOrder g - 1) = a ∧ f (baseOrder g - 2) = b := by grind
  obtain rfl : e = E z 0 := (form.pair 0).swap.coeff_eq pair.isRoot
  obtain rfl : d = E z 1 := (form.pair 1).swap.coeff_eq pair'.isRoot
  -- By their choice `y` separates the marks, and has other values at the critical points of `d`.
  refine ⟨f, z, form, fun i j eq ↦ ?marks, ?apart⟩
  case marks =>
    exact D.injective
      (distinct ⟨i, rfl⟩ ⟨j, rfl⟩ (by simpa only [← form.value_eq_spaceValue] using! eq))
  case apart => exact Set.disjoint_right.2 (Set.forall_mem_image.2 general)

/-- **Good reduction gives a certificate.** If a pointed curve has a good model over `W`
(`IsSmoothModel`), then in some Weierstrass form the coordinates of the `f k` with `k ≥ 2 g` are
integral, and their residues satisfy the Jacobian criterion (`IsCertificate`). -/
theorem IsSmoothModel.exists_isCertificate (h : IsSmoothModel g D t c) :
    ∃ (f : _) (z : WeierstrassCoord g n → K), D.IsWeierstrassForm t f z ∧ IsCertificate W z := by
  -- Lift a general form `z'` of the special fibre to a form `z`. Numbers with distinct residues
  -- differ by a unit.
  obtain ⟨f', z', reduced, marks, apart⟩ :=
    h.isOfGenus_reduction.exists_general_form (t := c.1.red t) h.simple
  obtain ⟨f, z, integral, form, reduces⟩ := h.exists_isWeierstrassForm reduced
  have unit {a b : W} (ne : residue W a ≠ residue W b) : 1 ≤ W.valuation (a - b) :=
    not_lt.1 (mt W.residue_eq_iff_valuation_sub_lt_one.2 ne)
  refine ⟨f, z, form, integral, fun {i j} ne ↦ ?marks, fun a ha b hb ↦ ?apart,
    h.isUnit_weightMultiple⟩
  case marks =>
    exact unit (a := ⟨_, integral (spaceValue g 0 i)⟩) (b := ⟨_, integral (spaceValue g 0 j)⟩)
      (by simpa only [reduces (spaceValue g 0 _)] using marks.ne ne)
  case apart =>
    -- Critical values lie in `W` and reduce to critical values of `z'`. So `a` and `b` have
    -- distinct residues.
    have reduce (l) : ∀ y ∈ criticalValues z l,
        ∃ w : W, w = y ∧ residue W w ∈ criticalValues z' l := by
      rintro _ ⟨⟨a, y⟩, mem, rfl⟩
      let e (p) : W := -⟨_, integral (spaceCoeff l (Term.swap p))⟩
      have residue_eq : residue W ∘ e = E z' l :=
        funext fun p ↦ by simp [e, reduces (spaceCoeff l _)]
      obtain ⟨_, w, -, eq, reduced⟩ := exists_residue_mem_criticalPoints (c := e)
        (isUnit_spaceRow h.isUnit_weightMultiple l) mem
      exact ⟨w, eq, _, by rwa [residue_eq] at reduced, rfl⟩
    obtain ⟨a, rfl, first⟩ := reduce 0 a ha
    obtain ⟨b, rfl, second⟩ := reduce 1 b hb
    exact unit (apart.ne_of_mem first second)

/-- **Criterion for good reduction.** If the coordinates of a Weierstrass form are a certificate
over `W` (`IsCertificate`), the pointed curve has a good model (`IsSmoothModel`) with a coordinate
`u = t + ⋯`. -/
theorem IsWeierstrassForm.exists_isSmoothModel (form : D.IsWeierstrassForm t f z)
    (certificate : IsCertificate W z) :
    ∃ u, D.centre.IsTangent t u ∧ ∃ c : Branch W L, IsSmoothModel g D u c := by
  -- Take the disc of the form. The base function `y` separates the marks.
  obtain ⟨integral, marks, apart, unit⟩ := certificate
  obtain ⟨c, u, h, base⟩ := form.exists_isTangentDisc integral
  let M := c.1.model
  let y := f (baseOrder g)
  have separates (i j) (ne : i ≠ j) :
      1 ≤ W.valuation ((D.marked i).value y - (D.marked j).value y) := by
    simpa only [← form.value_eq_spaceValue] using! marks ne
  refine ⟨u, h.isTangent, c, h.isSmoothModel form.toIsOfGenus unit
    (fun i j ne ↦ ⟨y, form.monic_base.regular, base, separates i j ne⟩) fun P ne ↦ ?_⟩
  -- At places above one point `b` the values of `y` are congruent. So one of the two plane models
  -- has no critical point above `b`.
  let b : Branch W L := ⟨c.1, P⟩
  obtain ⟨l, smooth⟩ : ∃ l, ∀ Q, M.sp Q = M.point b → Q.value y ∉ criticalValues z l := by
    by_contra! critical
    obtain ⟨Q, hQ, first⟩ := critical 0
    obtain ⟨R, hR, second⟩ := critical 1
    have congruent : W.valuation (Q.value y - R.value y) < 1 :=
      M.valuation_value_sub_lt_one (hQ.trans hR.symm)
        (hQ.ge (h.mem_point_of_ne form.monic_base.regular base ne))
    exact congruent.not_ge (apart _ first _ second)
  -- Jacobian criterion: the function `a = f (q - 1 - l)` is integral, and its order is invertible.
  -- So `da` has norm one.
  let a := f (spaceRow g l)
  have pair : D.centre.IsWeierstrassPair t a y (E z l) := (form.pair l).swap
  have monic := pair.isMonic_fst
  have mem : a ∈ c.1.ring := (form.pair l).mem_ring (integral <| spaceCoeff l ·) base
  have order : IsUnit (spaceRow g l : W) := isUnit_spaceRow unit l
  have at_point : a ∈ M.point b := h.mem_point_of_ne monic.regular mem ne
  have parameter : IsSeparating κ (c.1.red a) :=
    (h.isMonic_red monic mem).isSeparating (by simpa using (order.map (residue W)).ne_zero)
  have norm (d) (hd : d ∈ M.branchesAt (M.point b)) : d.1.formNorm (diff K a) = 1 := by
    rw [Finset.mem_singleton.1 hd.1, parameter.formNorm_diff]
  -- A zero of `da` would be a critical point. So `a` is a coordinate above `b`.
  have no_zero (R) (above : M.sp R = M.point b) : R.ordForm (diff K a) = 0 :=
    by_contra fun zero ↦ smooth R above ⟨_, pair.value_mem_criticalPoints
      (monic.ne_of_mem pair.pos_fst (M.sp_eq_point_iff.1 above at_point)) zero, rfl⟩
  obtain ⟨Q, sp_eq⟩ := M.exists_sp_eq_point b
  exact ⟨_, Q, M.isResidueDisc_sub (c := b) h.mem_components at_point norm no_zero sp_eq⟩

end Pointed

end Curve
