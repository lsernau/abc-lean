import Lib.NodalModel.Sections
import Lib.NodalModel.Stable
import Lib.NormedLattice.Descent
import Lib.NumberField.Place.AbsoluteValue
import Lib.NumberField.Place.ValuationRing
import Lib.NumberField.Galois.Inertia
import New.Curves.CanonicalClass.NodeValue.StableModel

/-!
# Points above the nodes of a nodal scheme

This is the main file of `NodeValue`: it bounds a rational linear
functional on quadratic differentials by their values near the nodes. `NumberField.LocalBound`
applies this to `p` times a Kodaira–Spencer class. Let `C` be a smooth curve over a number field
`F`, `l` a prime with uniformiser `ϖ`, `v` an absolute value above `l` on an algebraic closure `k`,
with valuation ring `O`, and `𝒳` a proper nodal model of `C`. A form is *integral* (`canonicalBall`)
if it is a section of a power of `ω` on `𝒳` over `O`; this does not depend on the model. The points
that reduce to a node `X Y = ϖ ^ m` form an annulus, with two points `Q^± : X = Y = ±ϖ ^ (m / 2)` in
its middle. Inertia fixes or swaps them, so the sum of the values at `Q^±` is an unramified
substitute for twice the value at the node (`NodePointPair`).

**Main result** (`exists_boundedByDeepPairs`): let `C` have genus at least two, let `l ∤ 2`, and let
`ξ` be a functional defined over `F`, with `|ξ η| ≤ 1` for integral `η` and `|ξ η| < 1` if `η` also
vanishes at all nodes of the special fibre. Then the nodes of a stable model `M` over `O` are
matched with distinct nodes of `𝒳`. For each there are two places of depth `-log |ϖ ^ (m / 2)|` on
`M`, and each integral `η` has `|ξ η| ≤ |ϖ|`, or `|ξ η| ≤ |η (Q)|` at one of these places. In the
proof `M` is a contraction of the base change `N` of `𝒳` to `O`, a normal model, and the places are
the pairs `Q^±`. Modulo `ϖ` the functional `ξ` vanishes where all the sums do, so it is a
combination of these. If `𝒳` is stable, so is `N`, and the `Q⁺` lie above distinct points of `N`; so
a bound for depths bounds the total thickness (`sum_thickness_le`, for `Main`).
-/

open CategoryTheory AlgebraicGeometry Module Real NumberField IsDedekindDomain IsLocalRing Curve
  NormedLattice FunctionField
open NodalModel (IsModel IsStable)

noncomputable section

namespace CanonicalClass

variable {F k K : Type} [Field F] [Field k] [Field K] [Algebra k K] {v : AbsoluteValue k ℝ}
  {C : SmoothCurve F} [Algebra C.field K] {x : C.field}
  {R : Type} [CommRing R] [Algebra R F] [IsFractionRing R F] [Algebra R C.field]
  [IsScalarTower R F C.field] {𝔭 : Ideal R} [𝔭.IsPrime]
  {𝒳 : Scheme.{0}} {i : C.X ⟶ 𝒳} {f : 𝒳 ⟶ Spec (.of R)} {model : IsModel C f i}

local notation "x'" => algebraMap C.field K x
local notation:max "val(" Q ", " z ")" => Curve.Place.value Q (algebraMap _ K z)

section Chart

variable {hv : IsNonarchimedean v} [Algebra R (v.valuationSubring hv)] [IsAlgClosed k]
  [IsFunctionField k K] [Algebra R K] [IsScalarTower R C.field K]
  [IsScalarTower R (v.valuationSubring hv) K] [Algebra F k] (h : IsConstantExtension F C.field k K)
  [Algebra F K] [IsScalarTower F k K] [IsScalarTower F C.field K] [IsDedekindDomain R]
  (red : v.valuationSubring hv →ₐ[R] AlgebraicClosure 𝔭.ResidueField) [IsLocalHom red.toRingHom]

local notation "O" => AbsoluteValue.valuationSubring v hv
local notation "N" => IsModel.modelOver O model h

/-! ### Places above a geometric node

Let `𝒳` be a model over a ring `R` with fraction field `F`, and `K` the function field of `C` over
`k`. A geometric node `y : Node f 𝔭` above the prime `𝔭` is étale locally `X Y = ϖ ^ m`, with the
thickness `m = y.1.2`. It is a point `y.1.1` with values in the algebraic closure of the residue
field of `𝔭`, which the local map `red` makes the residue field of `O`. The scheme `𝒳` provides the
nodes, their thicknesses and rationality. Two places specialise to one point of its base change `N`
to `O` (`modelOver`) if and only if they have the same reduction on `𝒳`
(`sp_eq_iff_reduction_eq`). -/

/-- **The nodes of the base change are geometric nodes.** For each node `p` of the base change `N`
there is a geometric node `y` of `𝒳` such that a place lies above `p` if and only if its reduction
is the geometric point `y.1.1` of `y`. -/
theorem exists_node_of_mem_nodes {p} (node : p ∈ (N).nodes) :
    ∃ y : Node f 𝔭, ∀ Q, (N).sp Q = p ↔ model.reduction red Q = y.1.1 := by
  -- Take a branch `b` through the node, a place `Q` above it and a chart `c` around it. The
  -- generator `θ` has norm one and a simple pole on `b`.
  obtain ⟨b, hb, rfl⟩ := node.nonempty
  obtain ⟨Q, hQ⟩ := (N).exists_sp_eq_point b
  obtain ⟨c, chart⟩ := model.exists_liesOver (Q.liesOver_compositeRing (W := O))
  let θ := c.formOver k K
  have generates : (N).IsDualisingGeneratorAt ∅ ((N).point b) θ :=
    hQ ▸ c.isDualisingGeneratorAt h Q.liesOver_compositeRing chart
  have one : b.1.formNorm θ = 1 := generates.formNorm_eq_one_of_mem ⟨hb, rfl⟩
  have pole : b.2.ordForm (b.1.redForm θ) = -1 := (generates.mem_nodes_iff hb).1 node
  -- So all `dz / θ` vanish at `b`, and have small values at `Q`.
  have small (z : c.ring) : Q.evalOn R chart (c.derivation z) ∈ maximalIdeal O := by
    have regular (z : c.ring) : algebraMap _ K z ∈ (N).point b :=
      hQ.le (c.mem_localRing h Q.liesOver_compositeRing chart z)
    have vanishes :=
      b.valuation_formRatio_diff_lt_one one pole (Model.point_subset_ring b (regular z))
    rw [(c.isTangentField h).diff_eq, formRatio_smul_self generates.ne_zero] at vanishes
    exact (Model.evalAt_mem_maximalIdeal_iff hQ rfl (g := ⟨_, regular _⟩)).2 vanishes
  -- Hence `Q` reduces to a singular point of the chart, which is a geometric node.
  obtain ⟨y, hy⟩ : ∃ y : Node f 𝔭, y.1.1 = c.toAffineChart.point (red.comp (Q.evalOn R chart)) :=
    model.exists_node_of_singular _ c.isNodal fun z ↦ by
      simpa using map_nonunit red.toRingHom _ (small z)
  refine ⟨y, fun Q' ↦ ?_⟩
  rw [← hQ, model.sp_eq_iff_reduction_eq red h, c.reduction_eq red chart, hy]

/-! ### Pairs of points on a chart

Local bounds read depths and values on a stable model `M` over `O`, since only stable models can be
compared with those of another curve. It arises from `N` by contracting components. This section
studies one pair `P` on its affine chart of `𝒳` and then passes to `M`. Notation:
* `x` is a fixed nonconstant function on `C` and `x'` its image in `K`; a function `η` stands for
  the form `η (dx)ⁿ`;
* `θ` is the generator of `ω` on the chart, whose `derivation` is `z ↦ dz/θ`; at a node `X Y = γ²`
  with `θ = dX/X` it maps `X` to `X` and `Y` to `-Y`;
* `val(Q, z)` is the value at the place `Q` of the function `z` of the chart;
* `ℓ j η` is the value of `a` at the place `Q j`, where `η (dx)ⁿ = a θⁿ` (`Place.formValue`). -/

variable {y : Node f 𝔭} {D : ℝ} {n : ℕ} {η : K}

variable (K model y D) in
/-- A pair of points at the geometric node `y`: two places `Q^±` of `K` on a nodal chart that reduce
to `y`, such that all `dz/θ` have size at most `exp (-D)` at both and inertia fixes the sum of the
two values of a function. The example is `X = Y = ±γ` in the middle of the annulus above a node
`X Y = γ²`, with `|γ| = exp (-D)`. The sum of the two values serves as a rational substitute for
twice the value at the node. -/
structure NodePointPair where
  /-- The chart, with the generator `θ` of `ω`. -/
  chart : model.NodalChart
  /-- The two places; `Q true` is `Q⁺`. -/
  Q : Bool → Curve.Place k K
  /-- The values at `Q j` of the functions of the chart lie in `O`. -/
  isOver (j) : ((Q j).compositeRing O).IsOver chart.ring
  /-- Both places reduce to the node. -/
  reduces (j) : model.reduction red (Q j) = y.1.1
  /-- The values of all `dz/θ` have size at most `exp (-D)`. -/
  deep (j z) : v (val(Q j, chart.derivation z)) ≤ exp (-D)
  /-- The inertia group of `O` over `F` fixes the sum of the two values. -/
  fixed (z : chart.ring) : val(Q true, z) + val(Q false, z) ∈ (O).inertiaField F

namespace NodePointPair

variable {red} (P : NodePointPair K model red y D) {j : Bool}
  (hη : η ∈ canonicalBall (v.valuationSubring hv) (algebraMap _ K x) n)

local notation:max "ℓ " j:max => Curve.Place.formValue (P.Q j) (P.chart.formOver k K) x' n

include h

omit [IsDedekindDomain R] [IsLocalHom red.toRingHom] in
/-- If `z` is regular on the chart, inertia fixes the sum of the two values of the form `z θⁿ`. -/
theorem formValue_add_mem_inertiaField {φ} (hφ : P.chart.coeff x n φ ∈ P.chart.ring) :
    ℓ true (algebraMap _ K φ) + ℓ false (algebraMap _ K φ) ∈ (O).inertiaField F := by
  have value (j) : ℓ j (algebraMap _ K φ) = val(P.Q j, P.chart.coeff x n φ) :=
    congrArg (P.Q j).value (P.chart.algebraMap_coeff h).symm
  rw [value, value]
  exact P.fixed ⟨_, hφ⟩

include hη in
/-- In odd residue characteristic, if the sum of the two values of an integral form has size below
one, then so has the value at `Q⁺`. -/
theorem abs_formValue_lt_one (two : v 2 = 1) (small : v (ℓ true η + ℓ false η) < 1) :
    v (ℓ true η) < 1 := by
  -- The two places lie above one point of `N`, where the coefficient `a` of the form is regular.
  have same : (N).sp (P.Q true) = (N).sp (P.Q false) :=
    (model.sp_eq_iff_reduction_eq red h).2 ((P.reduces true).trans (P.reduces false).symm)
  let a := η * formRatio (diff k x') (P.chart.formOver k K) ^ n
  have regular : a ∈ (N).sp (P.Q true) :=
    P.chart.mul_formRatio_pow_mem h hη (P.Q true).liesOver_compositeRing (P.isOver true)
  -- So the two values are close. Their sum and their difference add up to twice the first.
  have close : v (ℓ true η - ℓ false η) < 1 :=
    v.valuation_lt_one_iff.1 (Model.valuation_value_sub_lt_one same regular)
  calc v (ℓ true η) = v ((ℓ true η + ℓ false η) + (ℓ true η - ℓ false η)) := by
        simp [← two_mul, two]
    _ < 1 := hv.abs_add_lt small close

/-! Now let `M` be a model whose local generator `θ'` of `ω` below `Q j` generates `ω` on `N`
too. -/

variable {M : Model (v.valuationSubring hv) K}
  (generates : (model.modelOver (v.valuationSubring hv) h).IsDualisingGeneratorAt ∅
    ((model.modelOver _ h).sp (P.Q j)) (M.dualisingForm ∅ (M.sp (P.Q j))))
include generates
omit [IsLocalHom red.toRingHom]

/-- The ratio `θ / θ'` of the two generators is a unit on `N`. -/
theorem isUnitIn_formRatio : IsUnitIn ((N).sp (P.Q j))
    (formRatio (P.chart.formOver k K) (M.dualisingForm ∅ (M.sp (P.Q j)))) := by
  obtain ⟨b, -, eq⟩ := (N).exists_point_eq_sp (P.Q j)
  have chart : (N).IsDualisingGeneratorAt ∅ ((N).sp (P.Q j)) (P.chart.formOver k K) :=
    P.chart.isDualisingGeneratorAt h (P.Q j).liesOver_compositeRing (P.isOver j)
  rw [← eq] at chart generates ⊢
  exact chart.isUnitIn_formRatio generates

include hη in
/-- The value of an integral form at `Q j` has the same size against the generator `θ'` of `ω` on
`M` (`valueAt`) and against the generator `θ` on the chart (`ℓ j`). -/
theorem abs_valueAt_eq_abs_formValue : v (M.valueAt (P.Q j) x' n η) = v (ℓ j η) := by
  -- Write the form as `a θⁿ = a' θ'ⁿ`. Then `a' = rⁿ a`, where `a` is regular on `N` and
  -- `r = θ / θ'` is a unit.
  let r := formRatio (P.chart.formOver k K) (M.dualisingForm ∅ (M.sp (P.Q j)))
  have unit : IsUnitIn ((N).sp (P.Q j)) r := P.isUnitIn_formRatio h generates
  have regular : η * formRatio (diff k x') (P.chart.formOver k K) ^ n ∈ (N).sp (P.Q j) :=
    P.chart.mul_formRatio_pow_mem h hη (P.Q j).liesOver_compositeRing (P.isOver j)
  have product : M.valueAt (P.Q j) x' n η = (P.Q j).value r ^ n * ℓ j η :=
    Place.formValue_eq_mul (P.chart.isTangentField h).ne_zero
      (Model.sp_subset_ring _ unit.mem) (Model.sp_subset_ring _ regular)
  have one : v ((P.Q j).value r) = 1 :=
    v.valuation_eq_one_iff.1 ((N).valuation_value_eq_one rfl unit)
  rw [product, map_mul, map_pow, one, one_pow, one_mul]

/-- If `M` arises from `N` by contractions, then the depth `D` that the pair has on the chart holds
on `M`: `|dg / θ'| ≤ exp (-D)` at `Q j` for all `g` in its local ring. -/
theorem isDeepAt (le : M.components ⊆ (N).components) : M.IsDeepAt (P.Q j) D := by
  -- The functions on `N` with a small value at `Q j` form an ideal `J`. It holds the singular
  -- ideal, which the `dz / θ` generate.
  intro g hg
  have above := (P.Q j).liesOver_compositeRing (W := O)
  have chart := P.isOver j
  let I := (v.toValuation hv).leIdeal (.mk _ (exp_nonneg (-D)))
  let J := Submodule.map (Algebra.linearMap _ K) (I.comap ((N).evalAt (Q := P.Q j) rfl))
  have singular : .span _ (.range fun z ↦ algebraMap _ K (P.chart.derivation z)) ≤ J :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun z ↦
      ⟨⟨_, P.chart.mem_localRing h above chart _⟩, P.deep j z, rfl⟩
  -- As `g` is regular on `N`, the singular ideal holds `dg / θ`. So `J` holds `dg / θ` and
  -- `dg / θ' = (θ / θ') (dg / θ)`.
  have on_chart : formRatio (diff k g) (P.chart.formOver k K) ∈ J :=
    singular (P.chart.formRatio_diff_mem h above chart (Model.localRing_mono le _ hg))
  have on_model : formRatio (diff k g) (M.dualisingForm ∅ (M.sp (P.Q j))) ∈ J := by
    rw [← formRatio_mul_formRatio (P.chart.isTangentField h).ne_zero, mul_comm]
    exact J.smul_mem ⟨_, (P.isUnitIn_formRatio h generates).mem⟩ on_chart
  obtain ⟨r, small : v ((P.Q j).value r.1) ≤ exp (-D), eq : r.1 = _⟩ := on_model
  rwa [eq] at small

end NodePointPair

end Chart

/-! ### The pairs above the prime `l`

Here `step` is `-log |ϖ|`. -/

variable [NumberField F] [Algebra F k] {l : HeightOneSpectrum (𝓞 F)} [IsFunctionField k K]
  (h : IsConstantExtension F C.field k K) (hv : v.LiesOver (Place.finite l).abs)
  (hx : Transcendental F x)

local notation "O" => AbsoluteValue.valuationSubring v (AbsoluteValue.LiesOver.isNonarchimedean hv)
local notation "step" => Place.valueGroupStep (Place.finite l)

section BaseChange

/-! Let `𝔭` be the prime of `R` below `v`. -/

variable [Algebra R (v.valuationSubring hv.isNonarchimedean)] [Algebra R k] [IsScalarTower R F k]
  [IsScalarTower R (v.valuationSubring hv.isNonarchimedean) k]
  (centre : ∀ r, r ∈ 𝔭 ↔ v (algebraMap R k r) < 1)
include centre

omit [Algebra R F] [IsFractionRing R F] [IsScalarTower R F k] in
/-- The residue field of `O` is algebraic over that of `𝔭`. So it embeds in the algebraic closure
in which the geometric nodes have their values, and `O` has a local map to this field. -/
theorem exists_isLocalHom [Algebra.IsAlgebraic F k] :
    ∃ red : O →ₐ[R] AlgebraicClosure 𝔭.ResidueField, IsLocalHom red.toRingHom := by
  -- The map from `R` to the residue field of `O` has the kernel `𝔭`. This gives an embedding `σ`.
  obtain ⟨σ⟩ : Nonempty (𝔭.ResidueField →ₐ[R] ResidueField O) := by
    refine 𝔭.nonempty_algHom_of_ker_eq (Ideal.ext fun r ↦ ?_)
    rw [centre, IsScalarTower.algebraMap_apply R O k]
    exact ((O).residue_eq_zero_iff_valuation_lt_one _).trans v.valuation_lt_one_iff
  -- The extension `σ` is algebraic, as `k` consists of algebraic numbers.
  algebraize [σ.toRingHom]
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : Algebra.IsAlgebraic ℚ k := .trans ℚ F k
  have := (O).isAlgebraic_residueField 𝔭.ResidueField
  -- So the residue field of `O` embeds in the algebraic closure. A map of fields is local.
  let τ : ResidueField O →ₐ[𝔭.ResidueField] AlgebraicClosure 𝔭.ResidueField := IsAlgClosed.lift
  exact ⟨(τ.restrictScalars R).comp (IsScalarTower.toAlgHom ..),
    RingHom.isLocalHom_comp τ.toRingHom (residue O)⟩

variable [IsAlgClosed k] [Algebra R K] [IsScalarTower R C.field K]
  [IsScalarTower R (v.valuationSubring hv.isNonarchimedean) K]

variable (model) in
include h in
/-- **The pair above a node.** Let the geometric node `y` be étale locally `X Y = ϖ ^ m`, and let
`|ϖ| = exp (-step)`. Then `y` has a `NodePointPair` of depth `m * step / 2`: all `dz / θ` have size
at most `|ϖ| ^ (m / 2)` at both of its points. The proof takes the points `Q^± : X = Y = ±γ` with
`γ² = ϖ ^ m`. -/
theorem nonempty_nodePointPair (red : O →ₐ[R] AlgebraicClosure 𝔭.ResidueField)
    [IsLocalHom red.toRingHom] (y : Node f 𝔭) :
    Nonempty (NodePointPair K model red y (y.1.2 * step / 2)) := by
  -- The node is a point `ρ` of a chart `c`. Lift it to the points `χ j` above `X = Y = ±γ`, where
  -- `γ² = ϖ ^ m`. They are singular modulo `γ`, and inertia permutes them.
  set m := y.1.2
  obtain ⟨c, mem⟩ := model.exists_mem_opens y.centre
  obtain ⟨ρ, point_eq, ϖ, hϖ, node : IsNodeAt (RingHom.ker ρ) (ϖ ^ m)⟩ :=
    y.exists_point_eq c.toAffineChart (c.isAffineChart.range_fromSpec.ge mem)
  have coe_eq (r : R) : algebraMap R O r = algebraMap F k (algebraMap R F r) :=
    (IsScalarTower.algebraMap_apply R O k r).symm.trans (IsScalarTower.algebraMap_apply R F k r)
  obtain ⟨γ, χ, hγ : γ * γ = algebraMap R O (ϖ ^ m),
      above : ∀ j z, red (χ j z) = ρ z,
      singular : ∀ j, ∀ t ∈ singularIdeal c.derivation, γ ∣ χ j t,
      permutes : ∀ g : O →ₐ[R] O, red.comp g = red →
        ∀ z, g (χ true z + χ false z) = χ true z + χ false z⟩ :=
    node.exists_two_lifts_singular_mod_sqrt c.isNodal red
  -- As `ϖ` lies in `𝔭`, it has size at most `exp (-step)`. This bounds `γ`.
  have uniformiser : v (algebraMap R O ϖ) ≤ exp (-step) := by
    rw [centre, IsScalarTower.algebraMap_apply R F k, hv.apply] at hϖ
    grw [coe_eq, hv.apply, Place.abs_le_exp_neg_valueGroupStep _ hϖ]
  have square : v γ ^ 2 ≤ exp (-(m * step)) :=
    calc v γ ^ 2 = v (algebraMap R O ϖ) ^ m := by simpa [sq] using congr(v $hγ)
      _ ≤ exp (-(m * step)) := by grw [uniformiser, ← exp_nat_mul, mul_neg]
  have small : v γ ≤ exp (-(m * step / 2)) := by
    rw [← neg_div, exp_half]
    exact le_sqrt_of_sq_le square
  -- Each `χ j` is the evaluation at a place `Q j`.
  have evaluation (j) : ∃ Q, ∀ z, Q ∈ fibre k (algebraMap _ K z) (χ j z) :=
    h.exists_place_of_algHom (j := c.ring.val) Subtype.val_injective
      ((IsScalarTower.toAlgHom R O k).comp (χ j))
  choose Q close using evaluation
  have value (j) (z : c.ring) : val(Q j, z) = χ j z :=
    fibre.value_eq (close j z)
  have isOver (j) : ((Q j).compositeRing O).IsOver c.ring := fun z ↦
    (Q j).mem_compositeRing_iff.2 ⟨fibre.valuation_le_one (close j z), value j z ▸ (χ j z).2⟩
  refine ⟨c, Q, isOver, fun j ↦ ?reduces, fun j z ↦ ?deep, fun z g ↦ ?fixed⟩
  case reduces =>
    have evaluation : (Q j).evalOn R (isOver j) = χ j := AlgHom.ext fun z ↦ Subtype.ext (value j z)
    rw [c.reduction_eq red (isOver j), evaluation, ← point_eq]
    exact congrArg _ (AlgHom.ext (above j))
  case deep =>
    obtain ⟨a, eq : χ j (c.derivation z) = γ * a⟩ := singular j _ Ideal.mem_span_range_self
    calc v (val(Q j, c.derivation z)) = v γ * v a := by simp [value, eq]
      _ ≤ _ := by grw [small, show v a ≤ 1 from a.2, mul_one]
  case fixed =>
    -- An element `g` of inertia acts on `O` and trivially on its residue field.
    have maps (a) (ha : a ∈ O) : g.1 a ∈ O := ((O).smul_mem_iff_of_mem_inertia g.2).2 ha
    let g' : O →ₐ[R] O := ⟨g.1.toRingHom.restrict O O maps, fun r ↦ Subtype.ext (by simp [coe_eq])⟩
    have keeps : red.comp g' = red :=
      AlgHom.ext fun a ↦ ((O).map_eq_iff_valuation_sub_lt_one red.toRingHom).2 (g.2 a a.2)
    rw [value, value]
    exact congrArg Subtype.val (permutes g' keeps z)

end BaseChange

/-! ### Values of sections at the pairs -/

variable [IsAlgClosed k]
include h hv

/-- **A bound for depths bounds the thickness of a stable scheme.** Let the model over the integers
of `F` be stable, with geometric nodes `X Y = ϖ ^ m` over `l`, and put `step = -log |ϖ|`. A place
above a node has depth `D` if `|X|, |Y| ≤ exp (-D)` there. Suppose that `∑ 2 D ≤ δ` for each family
of places above distinct nodes of a stable model over `O` (`BoundsDepths`). Then the total
thickness `∑ m step` of the nodes is at most `δ`. -/
theorem sum_thickness_le [Algebra.IsAlgebraic F k] {f : 𝒳 ⟶ Spec (.of (𝓞 F))}
    (stable : IsStable C f i) {δ : ℝ}
    (bounds : ∀ N : Model O K, N.IsStable ∅ → N.BoundsDepths δ) :
    (∑ᶠ y : Node f l.asIdeal, (y.1.2 : ℝ)) * step ≤ δ := by
  -- The base change `N` is stable. Apply the bound to the first points of the pairs.
  have isOver : (O).IsOver (𝓞 F) := fun r ↦
    hv.apply_le_one_iff_valuation_le_one.2 (l.valuation_le_one r)
  obtain ⟨_, _, _⟩ := h.exists_isScalarTower
  obtain ⟨_, _, _, _⟩ := isOver.exists_algebra F K C.field
  have model := stable.1
  have hN := IsModel.isStable_modelOver O stable h
  set N := model.modelOver O h
  have centre (r) : r ∈ l.asIdeal ↔ v (algebraMap _ k r) < 1 := hv.apply_lt_one_iff_mem.symm
  obtain ⟨red, _⟩ := exists_isLocalHom hv centre
  have pair (y) := (nonempty_nodePointPair model h hv centre red y).some
  -- Places above one point of `N` have the same reduction, so they belong to the same node.
  have distinct : Function.Injective fun y ↦ N.sp ((pair y).Q true) := fun y y' same ↦ by
    refine model.node_ext ?_
    rw [← (pair y).reduces true, ← (pair y').reduces true]
    exact (model.sp_eq_iff_reduction_eq red h).1 same
  have := @Fintype.ofFinite _ (model.finite_node_at l.asIdeal)
  have depth_pos (y : Node f l.asIdeal) : 0 < y.1.2 * step / 2 :=
    half_pos (mul_pos (mod_cast pos_of_isThick y.isThick) (Place.valueGroupStep_finite_pos l))
  calc _ = ∑ y : Node f l.asIdeal, 2 * (y.1.2 * step / 2) := by
        simp [finsum_eq_sum_of_fintype, Finset.sum_mul, mul_div_cancel₀]
    _ ≤ δ := bounds N hN _ _ distinct fun y ↦
      ⟨depth_pos y, (pair y).isDeepAt h (hN.isDualisingGeneratorAt_sp _) subset_rfl⟩

variable [IsAlgClosure F k]

omit h [IsAlgClosed k] in
/-- A number fixed by inertia and of size below one has size at most `|ϖ| = exp (-step)`, since it
has the size of a number of `F`. -/
theorem abs_le_of_mem_inertiaField {a : k} (fixed : a ∈ (O).inertiaField F)
    (small : v a < 1) : v a ≤ exp (-step) := by
  obtain ⟨c, hc⟩ :=
    (O).exists_valuation_eq_of_mem_inertiaField (AlgEquiv.isLocallyConstant_smul F) fixed
  rw [← AbsoluteValue.valuation_eq_valuation_iff.1 hc, hv.apply] at small ⊢
  exact Place.abs_le_exp_neg_valueGroupStep _ small

include hx in
/-- **Rational functionals are bounded by values near the nodes.** Let the curve `C` have genus
at least two (`hg`), so that it has a stable model, and let `f` be a nodal model at a prime
`l ∤ 2` (`two`) with uniformiser `ϖ`. A quadratic differential is integral (`canonicalBall`) if it
is a section of `ω²` over `O`. Let the `ξ a` be linear functionals defined over `F`, with
`|ξ a η| ≤ 1` for integral `η`, and `|ξ a η| < 1` if also the reductions of `η` have no double pole.
Then there are a stable model `M` over `O` and distinct nodes `y p : X Y = ϖ ^ m` of `f`, one for
each node `p` of `M`, with the following property.
For each `p` there are two places above one point of `M` where all `|dg / θ'| ≤ |ϖ| ^ (m / 2)`, for
a local generator `θ'` of `ω` on `M` (the proof takes the pair `Q^±` at `y p`); and each integral
`η = c θ'²` has `|ξ a η| ≤ |ϖ| = exp (-step)`, or `|ξ a η| ≤ |c (Q)|` at one of these places `Q`.
The last three arguments of `BoundedByDeepPairs` are `log |ϖ|`, the logarithm of the factor `1` of
`|c (Q)|`, and the numbers `-log |ϖ| ^ (m / 2)`. -/
theorem exists_boundedByDeepPairs (two : v 2 = 1) (hg : 2 ≤ genus k K)
    {f : 𝒳 ⟶ Spec (.of l.valuationRing)}
    (model : IsModel C f i) {κ : Type} {ξ : κ → K →ₗ[k] k}
    (integral : ∀ a, ∀ η ∈ canonicalBall O x' 2, v (ξ a η) ≤ 1)
    (rational : ∀ a φ (γ : Gal(k/F)), γ (ξ a (algebraMap C.field K φ)) = ξ a (algebraMap _ K φ))
    (strict : ∀ a, ∀ η ∈ canonicalBall O x' 2, HasNoPoleOfOrder O x' 2 η → v (ξ a η) < 1) :
    ∃ (M : Model O K) (y : M.nodes → Node f (maximalIdeal _)), M.IsStable ∅ ∧ y.Injective ∧
      M.BoundedByDeepPairs x' ξ (-step) 0 fun p ↦ (y p).1.2 * step / 2 := by
  -- The unit ball is spanned by the set `S` of the sections of `ω²` on the model.
  let R := l.valuationRing
  have nonarch := hv.isNonarchimedean
  have isOver : (O).IsOver R := fun r ↦ hv.apply_le_one_iff_valuation_le_one.2 r.2
  obtain ⟨_, _, _⟩ := h.exists_isScalarTower
  obtain ⟨_, _, _, _⟩ := isOver.exists_algebra F K C.field
  let S := algebraMap C.field K '' model.globalSectionCoeffs x 2
  have ball_eq : canonicalBall O x' 2 = Submodule.span O S := model.canonicalBall_eq 2 hx h
  have in_ball : S ⊆ canonicalBall O x' 2 := ball_eq ▸ Submodule.subset_span
  -- Take a pair of points above each geometric node.
  have centre (c : R) : c ∈ maximalIdeal R ↔ v (algebraMap R k c) < 1 :=
    (Valuation.mem_maximalIdeal_iff ..).trans hv.apply_lt_one_iff_valuation_lt_one.symm
  obtain ⟨red, _⟩ := exists_isLocalHom hv centre
  have pair (y) : NodePointPair K model red y (y.1.2 * step / 2) :=
    (nonempty_nodePointPair model h hv centre red y).some
  -- Contract the base change `N` of the model to a stable model `M`. Above each node `p` of `M`
  -- lies a node `q` of `N`, where the generator of `M` generates. It is a geometric node `y p`,
  -- so the pair `P p` of `y p` lies above it.
  let N := model.modelOver O h
  have hN : N.IsNodal := model.isNodal_modelOver O h
  obtain ⟨M, hM, le⟩ := hN.exists_isStable ∅ (by grind)
  have above (p : M.nodes) : ∃ y, ∀ j, M.sp ((pair y).Q j) = p ∧ N.IsDualisingGeneratorAt ∅
      (N.sp ((pair y).Q j)) (M.dualisingForm ∅ (M.sp ((pair y).Q j))) := by
    obtain ⟨q, node, hq⟩ := hM.isNodal.exists_mem_nodes_of_subset hN le p.2
    obtain ⟨y, hy⟩ := exists_node_of_mem_nodes h red node
    exact ⟨y, fun j ↦ hq _ ((hy _).2 ((pair y).reduces j))⟩
  choose y sp_eq generates using above
  let P (p) := pair (y p)
  have injective : y.Injective := fun p p' eq ↦ Subtype.ext <| by
    rw [← sp_eq p true, eq, sp_eq]
  have deep (p) : M.IsDeepPair _ (P p).Q :=
    ⟨fun j ↦ (P p).isDeepAt h (generates p j) le, by rw [sp_eq, sp_eq]⟩
  refine ⟨M, y, hM, injective, fun p ↦ (P p).Q, fun p _ ↦ deep p, fun a η hη ↦ ?_⟩
  -- Let `ℓ p j` be the values of forms at the two points, read on the chart.
  let ℓ (p j) := ((P p).Q j).formValue ((P p).chart.formOver k K) x' 2
  let sum (p) := ℓ p true + ℓ p false
  have size {η} (hη : η ∈ canonicalBall O x' 2) (p j) :
      v (M.valueAt ((P p).Q j) x' 2 η) = v (ℓ p j η) :=
    (P p).abs_valueAt_eq_abs_formValue h hη (generates p j)
  -- Where all the sums are small, the form vanishes at the nodes of `M`, so `ξ a` is small.
  have small (η) (hη : η ∈ canonicalBall O x' 2) (sum_lt : ∀ p, v (sum p η) < 1) : v (ξ a η) < 1 :=
    have vanishes (p) : v (M.valueAt ((P p).Q true) x' 2 η) < 1 :=
      (size hη p true).trans_lt ((P p).abs_formValue_lt_one h hη two (sum_lt p))
    strict a η hη <| hM.isNodal.hasNoPoleOfOrder two_ne_zero hη
      fun p hp ↦ ⟨_, sp_eq ⟨p, hp⟩ true, vanishes _⟩
  -- The values of the sums and of `ξ a` on `S` are integers fixed by inertia.
  let A := ((O).inertiaField F).toSubfield
  have sum_mem (p) : ∀ η ∈ S, sum p η ∈ A ∧ v (sum p η) ≤ 1 := by
    intro η hη
    have le_one (j) : v (ℓ p j η) ≤ 1 :=
      (size (in_ball hη) p j).ge.trans (hM.isNodal.abs_valueAt_le_one _ (in_ball hη))
    obtain ⟨φ, hφ, rfl⟩ := hη
    exact ⟨(P p).formValue_add_mem_inertiaField h (model.mem_globalSectionCoeffs.1 hφ _),
      nonarch.abs_add_le (le_one true) (le_one false)⟩
  have ξ_mem : ∀ η ∈ S, ξ a η ∈ A ∧ v (ξ a η) ≤ 1 := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨fun γ ↦ rational a φ γ.1, integral a _ (in_ball ⟨φ, hφ, rfl⟩)⟩
  -- So `ξ a η` is bounded by `|ϖ|` or by one of the sums, and then by one of its two terms.
  have := M.finite_nodes.to_subtype
  have bound : v (ξ a η) ≤ exp (-step) ∨ ∃ p, v (ξ a η) ≤ v (sum p η) :=
    abs_le_or_exists_abs_le_of_gap nonarch (fun _ ↦ abs_le_of_mem_inertiaField hv) ξ_mem sum_mem
      (fun η hη ↦ small η (ball_eq.ge hη)) (ball_eq.le hη)
  simp only [exp_zero, one_mul, size hη]
  refine bound.imp_right fun ⟨p, le⟩ ↦ ⟨p, ?_⟩
  by_contra! lt
  exact le.not_gt (nonarch.abs_add_lt (lt true) (lt false))

end CanonicalClass
