import Lib.CommAlg.SubringNhds
import Lib.StableReduction.Charts.Existence
import Lib.StableReduction.Stability.LogSection

/-!
# Polarised charts of a marked curve

This file provides the affine charts of a family of stable curves. Let `L / K` be a function field
of one variable, `K` algebraically closed of characteristic zero, `R → K` a ring of constants, `T` a
finite set of places (the marks) and `ω(T)` the dualising sheaf with simple poles on `T`. A plane
chart (`PlaneChart`) is a ring `R[φ, z, 1 / denom]` with an equation `G(φ, z) = 0` that is monic in
`z`; its logarithmic form is `logForm = dφ / (φ G_Y)`. Sections of powers of `ω(T)` are described by
valuations, as logarithmic sections (`IsLogSection`). A chart is polarised
(`PlaneChart.IsPolarised`) if it is nodal, has its marks on `φ = 0`, and its coordinates are ratios
of such sections to one without zeros on the chart.

Over a valuation ring of residue characteristic zero the powers of `logForm` divide all logarithmic
sections, in particular those of another chart (`PlaneChart.IsPolarised.mul_mem_ring`). The reason
is Euler's lemma, by which `f` is a polynomial in `φ` and `z` if `f dφ / G_Y` is regular where
`φ` is finite, with coefficients in the valuation ring if also `f / G_Y` is integral at the Gauss
points of `φ`. As `ω(T)` is ample (`Model.IsStable.exists_generator_isLogSection`), a stable model
in residue characteristic
zero is covered by polarised charts (`Model.IsStable.exists_isPolarised`). `Families.Atlas` chooses
finitely many of them.

Reference: Deligne, Mumford, The irreducibility of the space of curves of given genus, 1969, Thm
1.2; Knudsen 1983; Temkin, Stable modification of relative curves, 2010, Thm 1.1.
-/

open IsLocalRing Module FunctionField WithZero Polynomial
open scoped Polynomial.Bivariate

noncomputable section

namespace Curve

variable {K L : Type} [Field K] {W : ValuationSubring K} [Field L] [Algebra K L] {M : Model W L}
  {R : Type} [CommRing R]

/-! ### Plane charts -/

section Chart

variable {G : K[X][Y]} {x y : L} [Algebra R L]

/-- If the coefficients of `G` lie in `W`, they lie in every subring of `K` that contains a certain
finite subset of `W`. -/
theorem eventually_mem_lifts (G_mem : G ∈ lifts (mapRingHom (algebraMap W K))) :
    ∀ᶠ R : Subring K in W.toSubring.zariskiNhds, G ∈ lifts (mapRingHom (algebraMap R K)) := by
  -- Only finitely many elements of `K` occur as coefficients.
  have coefficients (S : Subring K) :
      G ∈ lifts (mapRingHom (algebraMap S K)) ↔ ∀ f ∈ G.coeffs, ∀ a ∈ f.coeffs, a ∈ S := by
    simp [lifts_iff_coeffs_subset_range, Set.subset_def, ← mem_lifts, Algebra.algebraMap_ofSubring]
  simp only [coefficients, Filter.eventually_all_finset]
  exact fun f hf a ha ↦ Subring.eventually_mem ((coefficients _).1 G_mem f hf a ha)

namespace IsMonicPlaneModel

variable (hG : IsMonicPlaneModel G x y)

/-- The differential `dx / (x G_Y)`, which generates the logarithmic dualising sheaf `ω(T)` of the
plane curve `G(x, y) = 0` when the marked divisor `T` is `x = 0`. -/
def logForm : Ω[L⁄K] := x⁻¹ • hG.form

theorem logForm_ne_zero [CharZero K] : hG.logForm ≠ 0 :=
  smul_ne_zero (inv_ne_zero hG.transcendental.ne_zero) hG.form_ne_zero

/-- The logarithmic forms of two plane models have the ratio of the forms `dx / G_Y`, times the
inverse ratio of the first coordinates. -/
theorem formRatio_logForm [CharZero K] [IsFunctionField K L] {G' : K[X][Y]} {x' y' : L}
    (hG' : IsMonicPlaneModel G' x' y') :
    formRatio hG.logForm hG'.logForm = x' / x * formRatio hG.form hG'.form := by
  rw [← formRatio_div_formRatio hG'.logForm_ne_zero hG'.form_ne_zero, logForm, logForm,
    formRatio_smul_left, formRatio_smul_self hG'.form_ne_zero, div_inv_eq_mul]
  ring

end IsMonicPlaneModel

variable (K L) in
/-- An affine chart of the curve with function field `L`: the open part `denom ≠ 0` of a plane model
`G(φ, z) = 0` of `L` that is monic in `z`. -/
structure PlaneChart where
  /-- The first coordinate. -/
  φ : L
  /-- The second coordinate, in which the equation is monic. -/
  z : L
  /-- The equation of the curve, with `X` standing for `φ` and `Y` for `z`. -/
  G : K[X][Y]
  /-- The chart is the locus where this function is invertible. `IsPolarised` asks it to be a
  polynomial in `φ` and `z`. -/
  denom : L
  /-- The chart is not empty. -/
  denom_ne_zero : denom ≠ 0
  model : IsMonicPlaneModel G φ z

namespace PlaneChart

variable (c : PlaneChart K L)

/-- The homogeneous coordinates `(1 : 1 / denom : φ : z)` of the chart, which is a closed curve in
the standard affine chart `X₀ ≠ 0` of `ℙ³`. -/
def coord : Fin 4 → L := ![1, c.denom⁻¹, c.φ, c.z]

@[simp] theorem coord_zero : c.coord 0 = 1 := rfl

variable (R) in
/-- The ring `R[φ, z, 1 / denom]` of the chart: the plane curve with `denom` inverted. -/
def ring : Subalgebra R L := Algebra.adjoin R (.range c.coord)

variable {c}

/-- The coordinate `1` is not needed to generate the ring of the chart. -/
theorem ring_eq : c.ring R = Algebra.adjoin R {c.denom⁻¹, c.φ, c.z} := by
  simp only [ring, coord, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Algebra.adjoin_insert_one]

theorem adjoin_le_ring : Algebra.adjoin R {c.φ, c.z} ≤ c.ring R :=
  Algebra.adjoin_mono (Set.pair_subset ⟨2, rfl⟩ ⟨3, rfl⟩)

theorem φ_mem_ring : c.φ ∈ c.ring R := Algebra.subset_adjoin ⟨2, rfl⟩

end PlaneChart

end Chart

/-! ### Polarised charts -/

variable {c c' : PlaneChart K L} [Algebra R K] {T : Finset (Place K L)} {b : Branch W L}
  {Q : Place K L} {G : K[X][Y]} {x y e e' f : L} {ω θ : Ω[L⁄K]} {k n : ℕ}
  [IsFunctionField K L] [IsAlgClosed K]

namespace PlaneChart

variable [Algebra R L] [IsScalarTower R K L]

variable (c R T) in
/-- The plane chart is *polarised* over `R` for the marks `T`, like a standard affine chart of an
embedding in projective space by a power of `ω(T)`. It is a nodal curve with its marks on `φ = 0`.
The *polarising section* `e · logForm ^ k` of `ω(T) ^ k` has no zero on it, and its coordinates are
ratios of other sections (`IsLogSection`) to this one. -/
structure IsPolarised (k : ℕ) (e : L) : Prop where
  /-- The coefficients of `G` lie in `R`. -/
  G_mem : c.G ∈ lifts (mapRingHom (algebraMap R K))
  /-- The function that is inverted on the chart is a polynomial in `φ` and `z` over `R`. -/
  denom_mem : c.denom ∈ Algebra.adjoin R {c.φ, c.z}
  /-- On the chart `G_Y` is coprime to `φ` times the Hessian. So at a zero of `G_Y` neither `φ` nor
  the Hessian vanishes. -/
  nodal : IsCoprime
    (⟨c.model.derivY, adjoin_le_ring (c.model.derivY_mem_and_hessian_mem G_mem).1⟩ : c.ring R)
    (⟨c.φ, φ_mem_ring⟩ *
      ⟨c.model.hessian, adjoin_le_ring (c.model.derivY_mem_and_hessian_mem G_mem).2⟩)
  /-- The first coordinate vanishes at every mark. -/
  vanishes : ∀ Q ∈ T, Q.1 c.φ < 1
  /-- The polarising section has a positive degree. -/
  degree_ne_zero : k ≠ 0
  /-- The polarising section has no zero on the chart. -/
  isUnitIn_coeff : IsUnitIn (c.ring R) e
  /-- The products of the polarising section with the coordinates are logarithmic sections. -/
  isLogSection i : IsLogSection R T c.model.logForm k (e * c.coord i)

namespace IsPolarised

/-- **Spreading out.** Let the marked curve have a semistable model over the valuation ring `W`. For
a chart polarised over `W` there is a finite subset of `W` such that the chart is polarised over
every subring of `K` that contains this subset. -/
theorem eventually (hc : c.IsPolarised W T k e) (hM : M.IsSemistable T) :
    ∀ᶠ R : Subring K in W.toSubring.zariskiNhds, c.IsPolarised R T k e := by
  -- By the maximum principle the sections stay logarithmic.
  have sections (i) : ∀ᶠ R : Subring K in W.toSubring.zariskiNhds,
      IsLogSection R T c.model.logForm k (e * c.coord i) :=
    hM.eventually_isLogSection (hc.isLogSection i).mem_sections
      fun V _ ↦ (hc.isLogSection i).norm_le_one W Subtype.property V
  -- The other conditions involve finitely many coefficients: those of `G`, of the denominator, of
  -- `e` and `1 / e`, and of the multipliers `α`, `β` that show that the chart is nodal.
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, nodal⟩ := hc.nodal
  obtain ⟨ne, mem, inv_mem⟩ := hc.isUnitIn_coeff
  filter_upwards [eventually_mem_lifts hc.G_mem, Subring.eventually_mem_adjoin hc.denom_mem,
    Subring.eventually_mem_adjoin hα, Subring.eventually_mem_adjoin hβ,
    Subring.eventually_mem_adjoin mem, Subring.eventually_mem_adjoin inv_mem,
    Filter.eventually_all.2 sections] with R G_mem denom_mem hα hβ mem inv_mem
  exact .mk G_mem denom_mem ⟨⟨α, hα⟩, ⟨β, hβ⟩, Subtype.ext congr($nodal)⟩
    hc.vanishes hc.degree_ne_zero ⟨ne, mem, inv_mem⟩

variable (hc : c.IsPolarised R T k e)
include hc

/-- A power of the polarising section polarises the chart too. -/
theorem pow (hn : n ≠ 0) : c.IsPolarised R T (k * n) (e ^ n) :=
  { hc with
    degree_ne_zero := mul_ne_zero hc.degree_ne_zero hn
    isUnitIn_coeff := hc.isUnitIn_coeff.pow n
    isLogSection i := by
      induction n, hn.pos using Nat.le_induction with
      | base => simpa using hc.isLogSection i
      | succ n pos ih =>
        simpa [mul_add_one, pow_succ, mul_right_comm] using
          (ih (by omega)).mul (hc.isLogSection 0) }

variable [FaithfulSMul R K]

/-- The generic fibre `K ⊗[R] c.ring R` of a polarised chart embeds in `L`. -/
theorem injective_liftEquiv : Function.Injective (AlgHom.liftEquiv R K _ L (c.ring R).val) :=
  c.model.injective_liftEquiv hc.G_mem c.denom_ne_zero ring_eq hc.denom_mem

/-- A polarised chart is flat over its ring of constants `R`, if `R → K` is injective. -/
theorem flat : Module.Flat R (c.ring R) :=
  c.model.flat hc.G_mem c.denom_ne_zero ring_eq hc.denom_mem

/-- The derivation `y ↦ dy / form`, where `form = dφ / G_Y`, maps the ring of a polarised chart to
itself. It is the Jacobian determinant against the equations of the curve, so that `form` generates
the dualising module, and the curve is nodal (`IsNodal`). -/
theorem exists_derivation_isNodal [CharZero K] : ∃ δ : Derivation R (c.ring R) (c.ring R),
    IsNodal δ ∧ ∀ y : c.ring R, diff K y.1 = (δ y).1 • c.model.form := by
  -- The plane model has such a derivation, as `G_Y` and the Hessian generate the unit ideal.
  obtain ⟨α, β, one⟩ := hc.nodal.of_mul_right_right
  replace one : α * c.model.derivY + β * c.model.hessian = 1 := congr($one)
  exact c.model.exists_isNodal hc.G_mem c.denom_ne_zero ring_eq hc.denom_mem 0 α β
    (by simpa using one)

end IsPolarised

end PlaneChart

/-! ### Division of logarithmic sections -/

namespace IsMonicPlaneModel

variable [CharZero K] (hG : IsMonicPlaneModel G x y) (vanishes : ∀ Q ∈ T, Q.1 x < 1) (hn : n ≠ 0)
include vanishes hn

open Classical in
/-- Let `x` vanish on `T`, and let `f · logFormⁿ` be a logarithmic section with `n > 0`, where
`logForm = form / x` and `form = dx / G_Y`. At a place `Q` where `x` is regular, `f · form` has no
pole, and `x` divides `f` if `Q ∉ T`. -/
theorem valuation_le_of_isLogSection (hf : IsLogSection R T hG.logForm n f)
    (hQ : Q.1 x ≤ 1) : 0 ≤ Q.ordForm (f • hG.form) ∧ (Q ∉ T → Q.1 f ≤ Q.1 x) := by
  -- The order `a` of `logForm` as a section of `ω(T)` is at most that of `form`, which has no zero.
  have ne := hG.transcendental.ne_zero
  let a := -Q.ord x + Q.ordForm hG.form + if Q ∈ T then 1 else 0
  have le : a ≤ Q.ordForm hG.form := by
    grind [Q.valuation_lt_one_iff ne, Q.valuation_le_one_iff.1 hQ]
  have nonpos : Q.ordForm hG.form ≤ 0 := hG.ordForm_form_nonpos hQ
  have bound : Q.1 f ≤ exp a :=
    calc Q.1 f ≤ exp (n • a) := by
          simpa [a, logForm, Q.ordForm_smul, ne, hG.form_ne_zero, Finsupp.single_apply,
            mul_add, -exp_add] using hf.mem_sections Q
      _ ≤ exp a := exp_le_exp.2 (by nlinarith [hn.pos, nsmul_eq_mul n a]) -- as `a ≤ 0`
  refine ⟨(Q.ordForm_smul_nonneg_iff hG.form_ne_zero).2 (bound.trans (exp_le_exp.2 le)),
    fun unmarked ↦ ?_⟩
  grw [bound, Q.valuation_eq_exp_neg_ord ne, exp_le_exp]
  simpa [a, unmarked]

/-- **The powers of the logarithmic form divide all sections.** Let `G(x, y) = 0` be a plane model
of `L`, monic in `y` and defined over a valuation ring `W` of residue characteristic zero, and let
`x` vanish on the marks `T`. If `f · logFormⁿ` is a section of `ω(T)ⁿ` over `W` (`IsLogSection`) and
`n > 0`, then `f ∈ W[x, y]`. -/
theorem mem_adjoin_of_isLogSection [CharZero (ResidueField W)]
    (G_mem : G ∈ lifts (mapRingHom (algebraMap W K)))
    (hf : IsLogSection W T hG.logForm n f) : f ∈ Algebra.adjoin W {x, y} := by
  -- By Euler's lemma it is enough that `f dx / G_Y` is regular where `x` is finite, and that
  -- `f / G_Y` is integral at each Gauss point `V` of `x`.
  refine hG.mem_adjoin_of_smul_form_regular
    (fun Q hQ ↦ (hG.valuation_le_of_isLogSection vanishes hn hf hQ).1) G_mem fun V hV ↦ ?_
  -- At `V` the norm of `logForm` is that of `1 / G_Y`, which is at least one.
  have norm_eq : V.formNorm hG.logForm = (V.norm hG.derivY)⁻¹ := by
    simp [logForm, form, V.formNorm_smul, V.norm_eq_one_iff.2 hV.isUnitIn,
      hV.isSeparating_red.formNorm_diff]
  have integral : hG.derivY ∈ V.ring := V.liesOver.integralOver_subset hV.mem_ring
    (hG.adjoin_le_integralOver G_mem (hG.derivY_mem_and_hessian_mem G_mem).1)
  have one_le : 1 ≤ V.formNorm hG.logForm := norm_eq ▸
    (one_le_inv₀ (V.norm.pos_iff.2 hG.derivY_ne_zero)).2
      (V.norm_le_one_iff.2 integral)
  refine V.norm_le_one_iff.1 ?_
  calc V.norm (f / hG.derivY) = V.norm f * V.formNorm hG.logForm := by
        rw [map_div₀, norm_eq, div_eq_mul_inv]
    _ ≤ V.norm f * V.formNorm hG.logForm ^ n := by grw [← le_self_pow one_le hn]
    _ ≤ 1 := hf.norm_le_one W Subtype.property V

end IsMonicPlaneModel

namespace PlaneChart.IsPolarised

variable [CharZero K]

/-- **Polarised charts agree.** Let `c` and `c'` be polarised in the same degree `k` over a
valuation ring `W` of residue characteristic zero. Then the products of the polarising section of
`c'` with the coordinates of `c'` are regular multiples of the `k`-th power of the logarithmic form
of `c` on `c`. -/
theorem mul_mem_ring [CharZero (ResidueField W)] (hc : c.IsPolarised W T k e)
    (hc' : c'.IsPolarised W T k e') (i : Fin 4) :
    e' * formRatio c'.model.logForm c.model.logForm ^ k * c'.coord i ∈ c.ring W := by
  -- The powers of the logarithmic form of `c` divide the logarithmic sections of `c'`.
  rw [mul_right_comm]
  exact adjoin_le_ring <|
    c.model.mem_adjoin_of_isLogSection hc.vanishes hc.degree_ne_zero hc.G_mem <|
      (hc'.isLogSection i).mul_formRatio_pow c.model.logForm_ne_zero

variable [Algebra R L] [IsScalarTower R K L] (hc : c.IsPolarised R T k e)
include hc

/-- For a polarised chart, a `K`-subalgebra of `L` that contains the ring of the chart contains the
integral closure of `K[φ]`, where `φ` is the first coordinate. So the generic fibre of the chart is
normal. -/
theorem integralOver_le {B : Subalgebra K L} (subset : (c.ring R : Set L) ⊆ B) :
    integralOver K {c.φ} ≤ B := by
  -- The form `e y · form` is regular where `φ` is, so `e y` is a polynomial in `φ` and `z`.
  intro y hy
  have pair : {c.φ, c.z} ⊆ (B : Set L) :=
    .trans (.trans Algebra.subset_adjoin adjoin_le_ring) subset
  have regular (Q : Place K L) (hQ : Q.1 c.φ ≤ 1) : 0 ≤ Q.ordForm (e • c.model.form) := by
    simpa using (c.model.valuation_le_of_isLogSection
      hc.vanishes hc.degree_ne_zero (hc.isLogSection 0) hQ).1
  have polynomial : e * y ∈ B := c.model.mem_of_smul_form_regular (subset := pair) fun Q hQ ↦ by
    rw [mul_comm, mul_smul]
    exact Q.le_ordForm_smul (Q.integralOver_subset hQ hy) le_rfl (regular Q hQ)
  exact (hc.isUnitIn_coeff.mono subset).mem_of_mul_mem polynomial

/-- Let `Q` be a place at which all functions of a polarised chart are regular. Then `φ` vanishes at
`Q` if and only if `Q` is a mark. -/
theorem valuation_φ_lt_one_iff (hQ : (c.ring R : Set L) ⊆ Q.ring) : Q.1 c.φ < 1 ↔ Q ∈ T := by
  -- Off `T` it divides the unit `e`.
  refine ⟨fun zero ↦ by_contra fun unmarked ↦ zero.not_ge ?_, hc.vanishes Q⟩
  have unit : Q.1 e = 1 := Q.isUnitIn_ring_iff.1 (hc.isUnitIn_coeff.mono hQ)
  simpa [unit] using (c.model.valuation_le_of_isLogSection hc.vanishes hc.degree_ne_zero
    (hc.isLogSection 0) zero.le).2 unmarked

end PlaneChart.IsPolarised

/-! ### The polarisation of a stable model -/

namespace Model

open Classical in
/-- Let `b` be a branch (a place of a component of the special fibre) of a semistable model `M`.
There is a finite morphism `x : M → ℙ¹_W` vanishing on `T` such that, for some `a ∈ W`, the function
`x - a` has simple zeros on the branches through the point of `b` and vanishes at no other node. The
reduction of `x` has order one at `b` if a mark specialises to its point, and order zero otherwise.
This `x` will be the first coordinate of a plane chart at the point. -/
theorem IsSemistable.exists_ord_sub_eq_one (hM : M.IsSemistable T) (hb : b.1 ∈ M.components) :
    ∃ (x : L) (a : W), M.IsNormalizationAlong x ∧ (∀ Q ∈ T, Q.1 x < 1) ∧
      M.IsBranchUniformizer (M.point b) (x - algebraMap W L a) ∧
      M.sp '' fibre K x a ∩ M.nodes ⊆ {M.point b} ∧
      b.redValuation x = exp (if M.point b ∈ M.sp '' T then -1 else 0) := by
  -- Prescribe the value `a` at our point, zero at the marked points and `a + 1` at the other nodes.
  let a : W := if M.point b ∈ M.sp '' T then 0 else 1
  let v (p) : W := if p ∈ M.sp '' T then 0 else if p = M.point b then 1 else a + 1
  obtain ⟨x, cut, value⟩ := hM.exists_isNormalizationAlong_uniformizer_at
    ((M.finite_specialPoints T).insert (M.point b)) v
  have simple : M.IsBranchUniformizer (M.point b) (x - algebraMap W L a) := by
    simpa only [v, ite_true] using (value _ (.inl rfl)).1
  have nodes : M.sp '' fibre K x a ∩ M.nodes ⊆ {M.point b} := fun p ⟨hp, node⟩ ↦ by
    -- At another node `x - a` and `x - (a + 1)` would vanish, hence their difference `1`.
    obtain ⟨c, hc, rfl⟩ := node.nonempty
    by_contra ne : M.point c ≠ M.point b
    have zero : c.ring.valuation (x - algebraMap W L a) < 1 := cut.valuation_sub_lt_one_iff.2 hp
    have other : c.ord (x - algebraMap W L (a + 1)) = 1 := by
      simpa only [v, ne, mt hM.notMem_nodes (not_not.2 node), ite_false] using
        (value _ (.inr (.inl node))).1 c ⟨hc, rfl⟩
    simpa using c.ring.valuation.map_sub_lt zero (c.valuation_lt_one_of_ord_pos other.ge)
  have marks (Q) (hQ : Q ∈ T) : Q.1 x < 1 := by
    have marked : M.sp Q ∈ M.sp '' T := ⟨Q, hQ, rfl⟩
    have zero : v (M.sp Q) = 0 := ite_eq_left marked
    simpa [zero] using (value _ (.inr (.inr marked))).2 Q hQ rfl
  refine ⟨x, a, cut, marks, simple, nodes, ?_⟩
  specialize simple b ⟨hb, rfl⟩
  split_ifs with marked
  · exact b.2.valuation_eq_exp_neg_one_of_ord_eq_one (by simpa [a, marked] using! simple)
  · simpa [← b.valuation_eq_one_iff] using
      b.valuation_eq_one_of_ord_sub_one (by simpa [a, marked] using! simple.ge)

namespace IsStable

variable (hM : M.IsStable T) (hb : b.1 ∈ M.components)
include hM hb

local notation "θ" a:max => M.dualisingForm T (M.point a)

open Classical in
/-- **The logarithmic form of a plane model generates `ω(T)`.** Consider a branch `b` (a place of a
component of the special fibre) on which some `x - a` has a simple zero. Suppose that on `b` the
order of `x` is one at a mark and zero otherwise, and that of `G_Y` is one at a node and zero
otherwise. Then the ratio of `dx / (x G_Y)` to the chosen generator `θ b` of `ω(T)` is a unit on
`b`. -/
theorem valuation_formRatio_logForm_eq_one (hG : IsMonicPlaneModel G x y) {a : W}
    (simple : b.ord (x - algebraMap W L a) = 1)
    (x_eq : b.redValuation x = exp (if M.point b ∈ M.sp '' T then -1 else 0))
    (derivY_eq : b.redValuation hG.derivY = exp (if M.point b ∈ M.nodes then -1 else 0)) :
    b.ring.valuation (formRatio hG.logForm (θ b)) = 1 := by
  -- The function `dx / θ` has a simple zero if the point is marked or a node, and it is not both.
  have hθ := hM.isDualisingGeneratorAt_dualisingForm b
  have ratio : b.redValuation (formRatio (diff K x) (θ b)) =
      exp (if M.point b ∈ M.specialPoints T then -1 else 0) := by
    simpa [hθ.ordForm_redForm hb, diff_sub_algebraMap] using hθ.redValuation_formRatio hb simple
  -- Orders on the branch subtract in a quotient.
  rw [b.valuation_eq_one_iff, IsMonicPlaneModel.logForm, IsMonicPlaneModel.form,
    formRatio_smul_left, formRatio_smul_left, inv_mul_eq_div, inv_mul_eq_div,
    b.redValuation_div (b.redValuation_div ratio derivY_eq) x_eq]
  by_cases marked : M.point b ∈ M.sp '' T
  · simp [specialPoints, marked, hM.notMem_nodes marked]
  · simp [specialPoints, marked]

/-- **Powers of a section clear poles.** Let `x` be a finite morphism from a stable model to `ℙ¹_W`
that is regular at the point under the branch `b`. Then some `ω(T)ᵏ` has a global section `s = e ωᵏ`
(`IsLogSection`) that generates it along `b`, such that for each `g` integral over `W[x]` the
product `sⁿ g` is a global section for all large `n`. -/
theorem exists_generator_isLogSection (cut : M.IsNormalizationAlong x)
    (regular : x ∈ M.point b) (hω : ω ≠ 0) :
    ∃ k ≠ 0, ∃ e : L, b.ring.valuation (e * formRatio ω (θ b) ^ k) = 1 ∧
      IsLogSection W T ω k e ∧ ∀ g ∈ integralOver W {x},
        ∀ᶠ n in .atTop, IsLogSection W T ω (k * n) (e ^ n * g) := by
  -- The divisor `D` of `ω(T)` has positive degrees, so it is ample. Take a section `ζ dfᵏ` of
  -- `k D - H`, where `H` is the divisor of poles of `x`, which misses the point.
  classical
  obtain ⟨f, hf⟩ := M.exists_isSeparatingOnComponents
  let D := hM.dualisingDivisor hf
  let H := CartierDivisor.poles cut
  have pos (V) (hV : V ∈ M.components) : 0 < (D.special V).deg :=
    (hM.logDegree_pos V hV).trans_eq (hM.deg_dualisingDivisor_special hf hV).symm
  obtain ⟨k, hk, ζ, hζ, value⟩ := hM.exists_section_ord_sub_eq pos ((-1 : ℤ) • H)
    (Set.finite_singleton (M.point b)) 1 fun _ ↦ one_pos
  have misses : H.gen (M.point b) = 1 := ite_eq_left regular
  have generates : b.ring.valuation (ζ / D.gen (M.point b) ^ k) = 1 :=
    b.valuation_eq_one_of_ord_sub_one (by simpa [misses] using! (value _ rfl b ⟨hb, rfl⟩).1.ge)
  -- Write it as `e ωᵏ`; the local generator of `D` is `θ / df`.
  let e := ζ * formRatio (diff K f) ω ^ k
  have local_eq : e * formRatio ω (θ b) ^ k = ζ / D.gen (M.point b) ^ k := by
    rw [hM.mul_formRatio_pow_eq_div_gen hf, mul_assoc, ← mul_pow, formRatio_mul_formRatio hω]
    simp [D, formRatio_self hf.diff_ne_zero]
  -- If `g` is a section of `n H`, then `ζⁿ g` is a section of `k n D`.
  have log {n : ℕ} {g} (poles_le : g ∈ (n • poles K x).sections)
      (integral : ∀ V ∈ M.components, g ∈ V.ring) :
      IsLogSection W T ω (k * n) (e ^ n * g) := by
    obtain ⟨ζ_poles, ζ_integral⟩ := mem_sections.1 hζ
    have product : IsLogSection W T (diff K f) (k * n) (ζ ^ n * g) := by
      refine hM.isLogSection ?_ fun V hV ↦ ?_
      · simpa [D, H, CartierDivisor.poles, mul_smul, smul_comm n] using
          Divisor.mul_mem_sections (Divisor.pow_mem_sections ζ_poles n) poles_le
      · rw [(hf V hV).formNorm_diff, one_pow, mul_one, V.norm_le_one_iff]
        exact mul_mem (pow_mem (ζ_integral V hV) n) (integral V hV)
    convert product.mul_formRatio_pow hω using 1
    ring
  -- This applies to `1` with `n = 1`, and to each integral `g` with all large `n`.
  have one_mem : 1 ∈ (1 • poles K x).sections := pow_zero x ▸ pow_mem_sections_poles x zero_le_one
  refine ⟨k, hk, e, by rwa [local_eq],
    by simpa using log one_mem (by simp), fun g hg ↦ ?_⟩
  filter_upwards [eventually_mem_sections_smul_poles
    fun (Q : Place K L) hQ ↦ Q.integralOver_subset hQ hg] with n poles_le
  exact log poles_le
    fun V hV ↦ V.liesOver.integralOver_subset (cut.mem_components_iff.1 hV).mem_ring hg

/-- **A stable model is covered by polarised charts.** If the residue field of `W` has
characteristic zero, then each closed point of the special fibre of a stable model lies on a nodal
plane curve `W[φ, z, 1 / denom]` that is the non-vanishing locus of a section of a power of `ω(T)`
(`IsPolarised`): its coordinates are regular at the point. -/
theorem exists_isPolarised [CharZero K] [CharZero (ResidueField W)] :
    ∃ (c : PlaneChart K L) (k : ℕ) (e : L),
      c.IsPolarised W T k e ∧ .range c.coord ⊆ (M.point b : Set L) := by
  -- Take an equation `x` of `T` near the point as the first coordinate of a plane model
  -- `G(x, y) = 0`, with ring `B = W[x, y]`.
  classical
  obtain ⟨x, a, cut : M.IsNormalizationAlong x, vanishes : ∀ Q ∈ T, Q.1 x < 1, simple, nodes,
    x_eq : b.redValuation x = exp (if M.point b ∈ M.sp '' T then -1 else 0)⟩ :=
    hM.exists_ord_sub_eq_one hb
  obtain ⟨y, G, hG, G_mem, derivY_eq, hessian_eq⟩ :=
    hM.isNodal.exists_isMonicPlaneModel hb simple cut nodes
  specialize simple b ⟨hb, rfl⟩
  let B := Algebra.adjoin W {x, y}
  have regular : x ∈ M.point b := cut.mem_localRing
    (b.liesOver.mem_of_valuation_sub_lt_one (b.valuation_lt_one_of_ord_pos simple.ge))
  have integral : B ≤ integralOver W {x} := hG.adjoin_le_integralOver G_mem
  have near : B ≤ M.point b :=
    integral.trans (integralOver_le (B := M.localRing _) (Set.singleton_subset_iff.2 regular))
  obtain ⟨derivY_mem, hessian_mem⟩ := hG.derivY_mem_and_hessian_mem G_mem
  -- At a smooth point `G_Y` is a unit, and at a node `x` times the Hessian is. Let `h` be this
  -- unit.
  obtain ⟨h, h_mem, h_unit, h_eq⟩ : ∃ h ∈ B, IsUnitIn (M.point b) h ∧
      (h = hG.derivY ∨ h = x * hG.hessian) := by
    by_cases node : M.point b ∈ M.nodes
    · have unmarked : M.point b ∉ M.sp '' T := fun marked ↦ hM.notMem_nodes marked node
      have x_unit : IsUnitIn (M.point b) x :=
        isUnitIn_of_redValuation_eq_one regular (by simp [x_eq, unmarked])
      have hessian_unit : IsUnitIn (M.point b) hG.hessian :=
        isUnitIn_of_redValuation_eq_one (near hessian_mem) (hessian_eq node)
      exact ⟨_, mul_mem (Algebra.subset_adjoin (.inl rfl)) hessian_mem, x_unit.mul hessian_unit,
        .inr rfl⟩
    · exact ⟨_, derivY_mem, isUnitIn_of_redValuation_eq_one (near derivY_mem)
        (derivY_eq.trans (by simp [node])), .inl rfl⟩
  -- By ampleness some section `e · logFormᵏ` generates at the point. By Euler's lemma `e` is a
  -- polynomial. It is a unit, and the denominator of the chart is `d = e h`.
  obtain ⟨k, hk, e, generates, e_log, log⟩ :=
    hM.exists_generator_isLogSection hb cut regular hG.logForm_ne_zero
  have e_mem : e ∈ B := hG.mem_adjoin_of_isLogSection vanishes hk G_mem e_log
  have e_unit : IsUnitIn (M.point b) e := (isUnitIn_point_iff (near e_mem)).2 <| by
    simpa [hM.valuation_formRatio_logForm_eq_one hb hG simple x_eq derivY_eq] using generates
  let d := e * h
  have d_unit : IsUnitIn (M.point b) d := e_unit.mul h_unit
  -- Some power `eⁿ` clears the poles of the products `d`, `1`, `d x`, `d y` of `d` with the
  -- coordinates. Polarise by the section with the coefficient `eⁿ d`, of degree `k n`; it is a unit
  -- where `d` is inverted.
  let c : PlaneChart K L :=
    { φ := x, z := y, G, denom := d, denom_ne_zero := d_unit.ne_zero, model := hG }
  have d_mem : d ∈ B := mul_mem e_mem h_mem
  have cleared : ∀ i, d * c.coord i ∈ B := by
    simp [Fin.forall_fin_succ, PlaneChart.coord, c, B, d_unit.ne_zero, mul_mem d_mem, d_mem,
      Algebra.mem_adjoin_of_mem]
  obtain ⟨n, hn, log⟩ := ((Filter.eventually_ne_atTop 0).and
    (Filter.eventually_all.2 fun i ↦ log _ (integral (cleared i)))).exists
  have le : B ≤ c.ring W := c.adjoin_le_ring
  have unit : IsUnitIn (c.ring W) d :=
    ⟨d_unit.ne_zero, le d_mem, Algebra.subset_adjoin ⟨1, rfl⟩⟩
  obtain ⟨e_factor, h_factor⟩ := (IsUnitIn.mul_iff (le e_mem) (le h_mem)).1 unit
  have polarised : c.IsPolarised W T (k * n) (e ^ n * d) :=
    { G_mem, vanishes
      denom_mem := d_mem
      nodal := by
        -- One of the two is the unit `h`, so it divides `1`.
        obtain rfl | rfl := h_eq
        · exact isCoprime_one_left.of_isCoprime_of_dvd_left (isUnitIn_iff_isUnit.1 h_factor).dvd
        · exact isCoprime_one_right.of_isCoprime_of_dvd_right (isUnitIn_iff_isUnit.1 h_factor).dvd
      degree_ne_zero := mul_ne_zero hk hn
      isUnitIn_coeff := (e_factor.pow _).mul unit
      isLogSection i := mul_assoc _ d _ ▸ log i }
  exact ⟨c, _, _, polarised, fun _ ⟨i, eq⟩ ↦ d_unit.mem_of_mul_mem (near (eq ▸ cleared i))⟩

end IsStable

end Model

end Curve
