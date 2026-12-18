import Lib.Curve.VectorField.LogarithmicForm
import Lib.LaurentSeries.Basic
import Lib.Valuation.LocalAt
import Lib.StableReduction.Stability.Disc
import New.Curves.SharpMordell.Family.Descent
import New.Curves.SharpMordell.Family.Gauge

/-!
# The cotangent line and the least radius

This file is the local step in the proof that the disc height is a Weil height up to `O(1)`
(`Family.WeilHeight`): the cotangent line at a point measures the largest disc about it that has no
mark. Let `Φ` be a `WeilFamily`: nodal curves `X → T` with an étale divisor `Z` (the marks), `ω(Z)`
relatively ample, and linear systems `s`, `r` that differ by `ω(Z) ^ k`. Let `D` be a smooth fibre
over an algebraically closed field, with a chosen point off `Z`, the *centre*, and a uniformiser `t`
there. Along a valuation ring `W ⊇ ℚ` the centre specialises to a point of `X`, which may be a node
or lie on `Z`. A generator of `ω(Z)` at that point equals `λ dt` at the centre. For example, let the
centre be `w = c`, close to a mark `w = 0`, and `t = w - c`. The generator is `dw / w`, so
`λ = 1 / c`, and the largest disc without the mark is `|t| < |c| = 1 / |λ|`.

A *radius* is a number `ν` such that `|t| < 1 / |ν|` is, to first order, a residue disc without
marks (`IsRadius`). Main result (`IsCoordinate.exists_isGauge`): the radii are the `ν` with
`max |a i| ≤ |ν| ^ k max |b j|`, for suitable homogeneous coordinates `a`, `b` of the images of the
centre under `s`, `r`. The proof takes those given by `dt`, for which the inequality says that
`|λ| ≤ |ν|`. No such disc is larger than `1 / |λ|`, by ampleness and the maximum principle; and the
function with the largest derivative along the dual vector field gives a disc of this size.
-/

open SmoothCurve
open CategoryTheory AlgebraicGeometry CommRingCat
open IsLocalRing (ResidueField closedPoint)
open Curve (Place IsIntegralLogForm IsTangentField diff formRatio)
open PointedCurve
open AlgebraicGeometry.Scheme (localRing)

noncomputable section

namespace SharpMordell

/-! ### Frames

All relative differentials are written as multiples of one rational differential `θ = Φ.θ`. At a
point `y` the form `(Φ.log y) θ` generates `ω(Z)`, the differentials with simple poles along `Z`. On
a chart `U` at `y` (`NodalChart`) it is dual to the vector field `e δ`, where `e = U.equation` is an
equation of `Z` and `δ = U.δ`. At the node `u v = c` these are `du / u` and `u ∂/∂u - v ∂/∂v`. A
*frame* of a linear system `s` at a point (`IsFrame`) is a function `u` such that all `u * s i` are
regular there and one is a unit: a local trivialisation of its line bundle. -/

/-- A frame times a unit is a frame. -/
theorem isFrame_mul {X : Scheme.{0}} [IsIntegral X] {y : X} {m : ℕ} {s : Fin m → X.functionField}
    {u c} (hu : IsFrame y s u) (hc : IsUnitIn (localRing y) c) : IsFrame y s (u * c) := by
  simp only [IsFrame, mul_right_comm u c]
  exact ⟨fun j ↦ mul_mem (hu.1 j) hc.mem, hu.2.imp fun _ unit ↦ IsUnitIn.mul unit hc⟩

/-- **The largest homogeneous coordinate of a point has the size of a transition function.** Let the
point `p` specialise to `z` along the valuation ring `W`. Let `u` trivialise the linear system `s`
at `p` (`IsFrame`: all `u * s l` are regular and one is a unit), and let `v` do so at `z`. Then
the value of `u / v` at `p` has the size of the largest of the values of the `u * s l`. -/
theorem maxValue_evalAt {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    {p : Spec (.of K) ⟶ X} {W : ValuationSubring K} {z : X} (hz : IsCentre p W z) {m : ℕ}
    {s : Fin m → X.functionField} {u v} (hu : IsFrame (p (closedPoint K)) s u)
    (hv : IsFrame z s v) :
    maxValue W.valuation (evalAt p <| u * s ·) = W.valuation (evalAt p (u / v)) := by
  -- The function `v` is a frame at `p` too. The values of the `v * s l` are integral, and one of
  -- them is a unit.
  have frame : IsFrame (p (closedPoint K)) s v := hz.specializes.mem_open isOpen_setOf_isFrame hv
  obtain ⟨regular, l, unit : IsUnitIn _ (v * s l)⟩ := hv
  have integral (i) : W.valuation (evalAt p (v * s i)) ≤ 1 :=
    W.valuation_le_one ⟨_, hz.evalAt_mem (regular i)⟩
  have value_unit : W.valuation (evalAt p (v * s l)) = 1 :=
    (hz.valuation_evalAt_eq_one_iff unit.mem).2 unit
  have largest : maxValue W.valuation (evalAt p <| v * s ·) = 1 :=
    (maxValue_eq_of_forall_le fun i ↦ (integral i).trans value_unit.ge).trans value_unit
  -- Multiply by the value of `u / v`.
  have proportional : (evalAt p <| u * s ·) = evalAt p (u / v) • (evalAt p <| v * s ·) :=
    funext (evalAt_mul_of_isFrame hu frame)
  rw [proportional, maxValue_smul, largest, mul_one]

namespace PointedFibre

variable {K : Type} [Field K] {n : ℕ} {Φ : WeilFamily} (D : PointedFibre Φ.toPointedFamily K n)
  {W : ValuationSubring K} {O : ValuationSubring D.C.field} {y z : Φ.X}

/-! ### A coordinate along the fibre

For a rational function `f` of the family, `ρ f` is its restriction to the fibre and `σ f` its value
at the centre, where these exist. The points of `X` below the generic point and the centre of the
fibre are `η` and `q`. The name `IsCentre p W z` has another sense: the point `p` specialises to `z`
along the valuation ring `W`. -/

local notation "ρ" => evalAt (Fibre.generic (toFibre D))
local notation "σ" => evalAt (Fibre.image (toFibre D) (x D))
local notation "η" => Fibre.generic (toFibre D) (closedPoint _)
local notation "q" => Fibre.image (toFibre D) (x D) (closedPoint _)

/-- A *coordinate* at the centre is a function `f` of the family whose relative differential `β θ`
generates `ω(Z)` there. Here `θ` is the fixed rational differential of the family. -/
structure IsCoordinate (f β : Φ.X.functionField) : Prop where
  /-- The function is regular at the centre. -/
  mem : f ∈ localRing q
  /-- Its relative differential is `β θ`. -/
  D_eq : KaehlerDifferential.D (Base Φ.π) _ f = β • Φ.θ
  /-- The form `β θ` generates `ω(Z)` at the centre. -/
  generates : IsUnitIn (localRing q) (β / Φ.log q)
  /-- On the fibre, `f` minus its value at the centre has a simple zero there. -/
  ord_eq : D.x.place.ord (D.difference D.x f) = 1

/-- **Each smooth fibre over a perfect field has a coordinate `f` at its centre**, with
`df = β θ`. -/
theorem exists_isCoordinate [PerfectField K] : ∃ f β, D.IsCoordinate f β := by
  -- On a chart `V` at the centre the equation `e` of `Z` and some `δ b` are units. Take `f = b`.
  obtain ⟨V : NodalChart _ q, b, hb : q ∈ _⟩ := D.exists_chart_mem_basicOpen D.x.centre
  have off : q ∈ Φ.X.basicOpen V.equation := (V.mem_basicOpen_equation_iff V.mem).2 fun mem ↦
    (D.preimage_eq.le mem).elim fun j eq ↦ D.ne j (Point.centre_injective eq)
  exact ⟨V.germ b, V.germ (V.δ b * V.equation) * Φ.log q, {
    mem := germ_mem_localRing V.mem b
    D_eq := by simpa only [map_mul, mul_smul] using! V.D_germ b
    generates := by
      rw [mul_div_cancel_right₀ _ (log_ne_zero q), isUnitIn_germ_iff V.mem, Φ.X.basicOpen_mul]
      exact ⟨hb, off⟩
    ord_eq := D.ord_sub_eq_one hb }⟩

namespace IsCoordinate

variable {D} {f β : Φ.X.functionField} (h : D.IsCoordinate f β) {a : K}
include h

local notation "t" => Fibre.difference (toFibre D) (x D) f

/-- **The generator of `ω(Z)` on the fibre.** Let `θ` be the fixed differential of the family, `f` a
coordinate with `df = β θ`, and `t = f - f(x)` on the fibre. Let the generic point of the fibre
specialise to `y`, where `ω(Z)` has the generator `ℓ θ`, `ℓ = Φ.log y`. On the fibre this generator
is `ρ (ℓ / β) dt`, with `ρ` the restriction. Take a chart at `y`, with the equation `e` of `Z` and
the vector field `δ`. Then `da = e (δ a) ρ (ℓ / β) dt` for each section `a` (`IsTangentField`). -/
theorem isTangentField (hy : η ⤳ y) (U : NodalChart Φ.toPointedFamily y) :
    IsTangentField Γ(Φ.T, U.baseOpens) (sectionValueHom (U.le_preimage hy)) (U.equation * U.δ ·)
      (ρ (Φ.log y / β) • diff K t) := by
  -- On the family `da = e (δ a) ℓ θ` and `df = β θ`, so `da = e (δ a) (ℓ / β) df`. Restrict
  -- this to the fibre. The other conditions hold as for the vector field `δ` of the chart.
  have hη : η ∈ U.opens := U.le_preimage hy trivial
  have generic : η ⤳ q := D.generic_specializes D.x
  have ratio : IsUnitIn (localRing η) (Φ.log y / β) := isUnitIn_log_div h.generates generic hy
  have β_ne : β ≠ 0 := (div_ne_zero_iff.1 ratio.ne_zero).2
  have df_ne : KaehlerDifferential.D (Base Φ.π) _ f ≠ 0 := h.D_eq ▸ smul_ne_zero β_ne Φ.ne
  have family (a) : KaehlerDifferential.D (Base Φ.π) _ (U.germ a) =
      (U.germ (U.equation * U.δ a) * (Φ.log y / β)) • KaehlerDifferential.D (Base Φ.π) _ f := by
    rw [U.D_germ, h.D_eq, smul_smul, smul_smul, mul_assoc, div_mul_cancel₀ _ β_ne, map_mul,
      mul_left_comm, mul_assoc]
  have regular (a) : U.germ a ∈ localRing η := germ_mem_localRing hη a
  have dt : diff K t = diff K (ρ f) := by simp
  have fibre (a) :
      diff K (ρ (U.germ a)) = ρ (U.germ (U.equation * U.δ a)) • ρ (Φ.log y / β) • diff K t := by
    rw [dt, ← mul_smul, ← (isRingHomOn_evalAt D.generic).map_mul (regular _) ratio.mem]
    exact D.diff_evalAt_eq_smul (localRing_le_of_specializes generic h.mem) (regular a)
      (mul_mem (regular _) ratio.mem) df_ne (family a)
  obtain ⟨ω, field⟩ := D.exists_isTangentField (U.le_preimage hy)
  exact { field with
    smul_D a b := by simp only [mul_smul, field.smul_D a]
    diff_eq a := by simpa only [evalAt_germ hη] using! fibre a }

/-- **The generator of `ω(Z)` is logarithmic.** Let `f` be a coordinate with `df = β θ`, and
`t = f - f(x)`. Let the generic point of the fibre specialise to `y` along a valuation ring `O`. The
generator `(Φ.log y) θ` of `ω(Z)` restricts to the form `(Φ.log y / β) dt` on the fibre. This form
is `c dv / v`, for some function `v` and some `c` in `O` (`IsIntegralLogForm`). -/
theorem isIntegralLogForm_log (hy : IsCentre D.generic O y) :
    IsIntegralLogForm O (ρ (Φ.log y / β) • diff K t) := by
  -- The form is dual to `e δ` on a chart, so it is enough to find a section `b` with
  -- `|b| ≤ |e δ b|`. Off `Z` the chart is nodal, so there is one. On `Z` the equation `e` will do,
  -- since its zeros are simple.
  obtain ⟨U⟩ := exists_chart y
  have field := h.isTangentField hy.specializes U
  set τ := sectionValueHom (U.le_preimage hy.specializes)
  -- Some `b₀` has `db₀ ≠ 0` on the fibre, and `db₀` is `e δ b₀` times the form.
  obtain ⟨b₀, db_ne : diff K (τ b₀) ≠ 0⟩ := field.exists_diff_ne_zero
  obtain ⟨equation_ne, δ_ne⟩ : τ U.equation ≠ 0 ∧ τ (U.δ b₀) ≠ 0 := by
    simpa using left_ne_zero_of_smul ((field.diff_eq b₀).symm.trans_ne db_ne)
  have unit {a} (ha : y ∈ Φ.X.basicOpen a) : O.valuation (τ a) = 1 :=
    (hy.mem_basicOpen_iff U.mem a).1 ha
  obtain ⟨b, ne, le⟩ : ∃ b, τ (U.δ b) ≠ 0 ∧
      O.valuation (τ b) ≤ O.valuation (τ U.equation) * O.valuation (τ (U.δ b)) := by
    obtain (off : O.valuation (τ U.equation) = 1) |
        (simple : O.valuation (τ (U.δ U.equation)) = 1) :=
      U.mem_basicOpen_equation_or_δ.imp unit unit
    · -- Off `Z`: `|e| = 1`, and some `b` has `|b| ≤ |δ b|`.
      simpa [off] using
        U.isNodal.exists_valuation_le_valuation_derivation O τ (hy.sectionValue_mem U.mem) δ_ne
    · -- On `Z`: `|δ e| = 1`, so take `b = e`.
      exact ⟨U.equation, O.ne_zero_of_valuation_eq_one simple, by simp [simple]⟩
  exact Curve.isIntegralLogForm_of_valuation_le (field.diff_eq b) (by simp [equation_ne, ne])
    (by simpa using le)

/-- At a place of the fibre that is not a mark, with the point `y` in the family, the generator of
`ω(Z)` at `y` restricts to a form with no zero or pole. The field `K` is perfect, so that the
differential of a uniformiser generates at the place. -/
theorem ordForm_log_eq_zero [PerfectField K] {P : Place K D.C.field}
    (hP : P ∉ Set.range D.pointed.marked) (hy : IsCentre D.generic P.ring y) :
    P.ordForm (ρ (Φ.log y / β) • diff K t) = 0 := by
  obtain ⟨U⟩ := exists_chart y
  have regular := hy.sectionValue_mem U.mem
  obtain ⟨b, unit⟩ :=
    (D.exists_isUnitIn_iff_notMem_marked (U.le_preimage hy.specializes) regular).2 hP
  exact (h.isTangentField hy.specializes U).ordForm_eq_zero regular unit

/-- **Changing the generator of `ω(Z)`.** A section `s θ ^ m` of `ω(Z) ^ m` at a point `y` has the
coefficient `s / ℓ ^ m` for the generator `ℓ θ` there, `ℓ = Φ.log y`, and the coefficient
`s / β ^ m` for the generator `β θ = dt` at the centre. Let the point `p` specialise to both, and
let the first be regular at `p`. Then so is the second, and its value is that of the first times
that of `(ℓ / β) ^ m`. -/
theorem evalAt_coeff_eq_mul_pow {E : Type} [Field E] {p : Spec (.of E) ⟶ Φ.X} {s} {m : ℕ}
    (hp : p (closedPoint E) ⤳ q) (hy : p (closedPoint E) ⤳ y)
    (regular : s / Φ.log y ^ m ∈ localRing (p (closedPoint E))) :
    s / β ^ m ∈ localRing (p (closedPoint E)) ∧
      evalAt p (s / β ^ m) = evalAt p (s / Φ.log y ^ m) * evalAt p (Φ.log y / β) ^ m := by
  have ratio := isUnitIn_log_div h.generates hp hy
  have eq : s / β ^ m = s / Φ.log y ^ m * (Φ.log y / β) ^ m := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero m (log_ne_zero y))]
  rw [eq, (isRingHomOn_evalAt p).map_mul regular (ratio.pow m).mem,
    (isRingHomOn_evalAt p).map_pow ratio.mem]
  exact ⟨mul_mem regular (ratio.pow m).mem, rfl⟩

/-! ### Discs around the centre

The number `λ` of the head is `σ (Φ.log z / β)`. The next two theorems show that it is the least
radius, in terms of residue discs (`IsTangentDisc`). The definition `IsRadius` asks instead for
integral Weierstrass equations; the two agree by `isRadius_iff_exists_isTangentDisc`. -/

variable [IsAlgClosed K] (hz : IsCentre (D.image D.x) W z)
include hz

/-- **A disc without marks has size at most `1 / |λ|`.** Let the chosen point `x` of the fibre
specialise along the valuation ring `W` to a point `z`. At `x` the generator `(Φ.log z) θ` of `ω(Z)`
equals `λ dt`, where `λ` is the value `σ (Φ.log z / β)` at `x`, because `dt = β θ`. Suppose that the
fibre extends to a curve over `W` on which the points with the same reduction `c` as `x` include no
marked point and form a disc with a coordinate `u = a t + ⋯` (`IsTangentDisc`). Then `|λ| ≤ |a|`. -/
theorem valuation_le_of_isTangentDisc {u} {c : Curve.Branch W D.C.field}
    (disc : D.pointed.IsTangentDisc (a • t) u c) :
    W.valuation (σ (Φ.log z / β)) ≤ W.valuation a := by
  -- Ampleness gives a section `s θ ^ m` of `ω(Z) ^ m` that generates at `z`. Its restriction is
  -- `φ (dt) ^ m`. Along a valuation ring above `W` it is an integral multiple of the generator.
  obtain ⟨m, hm, B, s, hB, unit : IsUnitIn _ _, hs⟩ := Φ.ample ⊤ z trivial
  let φ := ρ (s / β ^ m)
  have exists_eq (O : ValuationSubring D.C.field) (hO : W ≤ O.comap (algebraMap K _)) :
      ∃ y, IsCentre D.generic O y ∧ ∃ e ∈ O, φ = e * ρ (Φ.log y / β) ^ m := by
    obtain ⟨y, hy, specializes⟩ : ∃ y, IsCentre D.generic O y ∧ Φ.π y ⤳ Φ.π z :=
      (hz.comp Φ.π).exists_specializes_of_le (by rw [D.image_comp, D.generic_comp]) hO
    have regular : s / Φ.log y ^ m ∈ localRing y := (hs y (specializes.mem_open B.isOpen hB)).1
    exact ⟨y, hy, _, hy.evalAt_mem regular, (h.evalAt_coeff_eq_mul_pow (D.generic_specializes D.x)
      hy.specializes (localRing_le_of_specializes hy.specializes regular)).2⟩
  -- So it is regular off `Z`.
  have dt_ne := D.x.place.diff_ne_zero_of_ord_eq_one h.ord_eq
  have regular (P) (hP : P ∉ Set.range D.pointed.marked) :
      P.1 φ ≤ .exp (m * P.ordForm (diff K t)) := by
    obtain ⟨y, hy, e, he : P.1 e ≤ 1, s_eq⟩ := exists_eq P.ring fun a _ ↦ P.algebraMap_mem_ring a
    have generator := (P.ordForm_smul_nonneg_iff dt_ne).1 (h.ordForm_log_eq_zero hP hy).ge
    grw [s_eq, map_mul, map_pow, he, generator, one_mul, ← WithZero.exp_nsmul, nsmul_eq_mul]
  -- It is logarithmically integral on the boundary, so by the maximum principle its value is
  -- integral.
  have boundary : c.1.norm φ * c.1.formNorm (diff K t) ^ m ≤ 1 := by
    obtain ⟨y, hy, e, he, s_eq⟩ := exists_eq c.1.ring c.1.liesOver.ge
    grw [s_eq, map_mul, map_pow, mul_assoc, ← mul_pow, ← c.1.formNorm_smul,
      c.1.norm_le_one_iff.2 he, (h.isIntegralLogForm_log hy).formNorm_le_one, one_pow, one_mul]
  obtain ⟨w, integral, eq⟩ : ∃ w ∈ W, D.x.place.value φ = a ^ m * w :=
    disc.exists_value_eq_pow_mul regular boundary
  -- This value is a unit times `λ ^ m`.
  obtain ⟨mem, value⟩ := h.evalAt_coeff_eq_mul_pow specializes_rfl hz.specializes
    (localRing_le_of_specializes hz.specializes unit.mem)
  rw [← pow_le_pow_iff_left₀ zero_le zero_le hm.ne']
  calc W.valuation (σ (Φ.log z / β)) ^ m = W.valuation (σ (s / β ^ m)) := by
        rw [value, map_mul, map_pow, (hz.valuation_evalAt_eq_one_iff unit.mem).2 unit, one_mul]
    _ = W.valuation (a ^ m * w) := by rw [← D.x.value_evalAt mem, eq]
    _ ≤ W.valuation a ^ m := by grw [map_mul, map_pow, W.valuation_le_one ⟨w, integral⟩, mul_one]

/-- **There is a disc without marks of size `1 / |λ|`.** Let the chosen point `x` specialise to `z`
along a valuation ring `W` of residue characteristic zero. Let `f` be a coordinate with `df = β θ`,
and `t = f - f(x)`. At `x` the generator `(Φ.log z) θ` of `ω(Z)` equals `λ dt`, where `λ` is the
value `σ (Φ.log z / β)` at `x`. Then the fibre extends to a curve over `W` on which the points with
the same reduction `c` as `x` form a disc. This disc contains no marked point, and it has a
coordinate `u` with `du = λ dt` at `x` (`IsTangentDisc`). -/
theorem exists_isTangentDisc [CharZero (ResidueField W)] :
    ∃ (u : _) (c : Curve.Branch W D.C.field),
    D.pointed.IsTangentDisc (σ (Φ.log z / β) • t) u c := by
  -- On a chart `U` at `z` take the disc of the field `δ` dual to the generator `θ` of `ω(Z)`.
  -- It vanishes only at the marks, so its disc has none; and `du = θ = λ dt` at the centre.
  obtain ⟨U⟩ := exists_chart z
  have generic : η ⤳ z := (D.generic_specializes D.x).trans hz.specializes
  let δ (g) := U.equation * U.δ g
  let θ := ρ (Φ.log z / β) • diff K t
  -- A section `g` of the chart restricts to a function `τ g` on the fibre, whose value `ξ g` at the
  -- centre lies in `W`.
  let τ : Γ(Φ.X, U.opens) →+* D.C.field := sectionValueHom (U.le_preimage generic)
  have field : IsTangentField Γ(Φ.T, U.baseOpens) τ δ θ := h.isTangentField generic U
  have hq := U.le_preimage hz.specializes
  let ξ : Γ(Φ.X, U.opens) →+* W := (sectionValueHom hq).codRestrict W (hz.sectionValue_mem U.mem)
  have value : ∀ g, D.x.place ∈ Curve.fibre K (τ g) (ξ g) :=
    D.x.mem_fibre_sectionValue (hq trivial)
  -- On the chart the zeros of `δ` are the marks. So the centre is no zero.
  have zeros {P : Place K D.C.field} (regular : ∀ g, τ g ∈ P.ring) :
      (∃ g, IsUnitIn P.ring (τ (δ g))) ↔ P ∉ Set.range D.pointed.marked :=
    D.exists_isUnitIn_iff_notMem_marked _ regular
  have regular (g) : τ g ∈ D.x.place.ring := Curve.fibre.valuation_le_one (value g)
  have unmarked : D.x.place ∉ Set.range D.pointed.marked := fun ⟨j, eq⟩ ↦ D.pointed.marked_ne j eq
  have nonzero : ∃ g, IsUnitIn D.x.place.ring (τ (δ g)) := (zeros regular).2 unmarked
  -- The chart is finitely presented over the base, so `δ` has a disc about the centre, on a model
  -- `M`, with a coordinate `u`.
  have := U.isNodal.isDualising.finitePresentation
  obtain ⟨M, c, u, disc : M.IsResidueDisc c u D.x.place,
      value_one : D.x.place ∈ Curve.fibre K (formRatio (diff K u) θ) 1,
      on_disc : ∀ Q, M.sp Q = M.point c → (∀ g, τ g ∈ Q.ring) ∧ ∃ g, IsUnitIn Q.ring (τ (δ g))⟩ :=
    field.exists_isResidueDisc (ξ := ξ) value nonzero
  -- On its disc the sections are regular and `δ` has no zero, so there is no mark.
  have sp_ne (j) : M.sp (D.pointed.marked j) ≠ M.point c := fun same ↦ by
    obtain ⟨regular, no_zero⟩ := on_disc (D.pointed.marked j) same
    exact (zeros regular).1 no_zero ⟨j, rfl⟩
  -- At the centre `du / θ` has the value one and `θ / dt` the value `λ`, so `du / dt` has the
  -- value `λ`.
  have value_ratio : D.x.place ∈ Curve.fibre K (ρ (Φ.log z / β)) (σ (Φ.log z / β)) :=
    D.x.mem_fibre_pullback (isUnitIn_log_div h.generates specializes_rfl hz.specializes).mem
  have chain_rule := calc Curve.derivation K t u
    _ = formRatio (diff K u) θ * formRatio θ (diff K t) :=
        (Curve.formRatio_mul_formRatio field.ne_zero ..).symm
    _ = formRatio (diff K u) θ * ρ (Φ.log z / β) := by
        rw [Curve.formRatio_smul_self (D.x.place.diff_ne_zero_of_ord_eq_one h.ord_eq)]
  have slope : D.x.place ∈ Curve.fibre K (Curve.derivation K t u) (σ (Φ.log z / β)) := by
    simpa only [chain_rule, one_mul] using Curve.mul_mem_fibre value_one value_ratio
  have isTangent : D.x.place.IsTangent (σ (Φ.log z / β) • t) u :=
    (Place.isTangent_smul_iff h.ord_eq disc.ord_eq_one).2 slope
  exact ⟨u, c, disc.isTangentDisc (D := D.pointed) isTangent sp_ne⟩

omit hz

/-- **The linear systems of the family measure the least radius.** Let `x` be the coordinate vector
of the normal Weierstrass form (`IsNormalForm`) of the fibre for `t`, which is `f` minus its value
at the centre. The images of the centre under the linear systems `s`, `r` of the family have
homogeneous coordinates `a`, `b` (`IsImage`) that are a *gauge* for `x` (`IsGauge`): at each
valuation ring of residue characteristic zero, `ν` is a radius (`IsRadius`) if and only if
`max |a i| ≤ |ν| ^ k max |b j|`. Here `k = Φ.k` is the power of `ω(Z)` by which `s`, `r` differ. -/
theorem exists_isGauge {g : ℕ} {x : WeierstrassCoord g n → K}
    (normal : D.pointed.IsNormalForm t x) :
    ∃ a b, IsImage (D.image D.x) Φ.s a ∧ IsImage (D.image D.x) Φ.r b ∧ IsGauge Φ.k x a b := by
  -- At the centre `β θ` generates `ω(Z)`, so there are frames `w / β ^ k` and `w`.
  obtain ⟨u, hs, hr⟩ := Φ.presentation q
  set w := u * Φ.log q ^ Φ.k
  replace hs : IsFrame q Φ.s (w / β ^ Φ.k) := by
    simpa only [div_pow, ← mul_div_assoc] using isFrame_mul hs (h.generates.div_symm.pow Φ.k)
  refine ⟨_, _, isImage_iff.2 ⟨_, hs, rfl⟩, isImage_iff.2 ⟨_, hr, rfl⟩, fun W _ ν ↦ ?_⟩
  -- Let the centre specialise at `W` to a point `z`, with the generator `ℓ θ` and the frames `v`
  -- and `v ℓ ^ k`. The largest coordinates have the sizes of the two transition functions.
  obtain ⟨z, hz⟩ := exists_isCentre_of_ratCast_mem (Φ.π ≫ Φ.b) (D.image D.x) W.ratCast_mem
  let ℓ := Φ.log z
  obtain ⟨v, frame_s, frame_r⟩ := Φ.presentation z
  have s_eq := maxValue_evalAt hz hs frame_s
  have r_eq := maxValue_evalAt hz hr frame_r
  have unit : IsUnitIn (localRing q) (w / (v * ℓ ^ Φ.k)) :=
    isUnitIn_div_of_isFrame hr (hz.specializes.mem_open isOpen_setOf_isFrame frame_r)
  set B := W.valuation (σ (w / (v * ℓ ^ Φ.k)))
  -- These are the coefficients of `(w / v) θ ^ k` for the two generators of `ω(Z)`, so they differ
  -- by the `k`-th power of the value `λ` of `ℓ / β`.
  have transition : σ (w / β ^ Φ.k / v) = σ (ℓ / β) ^ Φ.k * σ (w / (v * ℓ ^ Φ.k)) := by
    rw [← div_div] at unit ⊢
    rw [div_right_comm, mul_comm]
    exact (h.evalAt_coeff_eq_mul_pow specializes_rfl hz.specializes unit.mem).2
  have B_pos : 0 < B := W.valuation.pos_iff.2 (evalAt_ne_zero_iff.2 unit)
  -- So the inequality says that `|λ| ≤ |ν|`. The number `λ` is a least radius, since radii
  -- correspond to discs.
  suffices IsRadius x W ν ↔ W.valuation (σ (ℓ / β)) ≤ W.valuation ν by
    rwa [s_eq, r_eq, transition, map_mul, map_pow, mul_le_mul_iff_left₀ B_pos,
      pow_le_pow_iff_left₀ zero_le zero_le Φ.pos.ne']
  refine ⟨fun radius ↦ ?_, IsRadius.mono ?_⟩
  · obtain ⟨_, _, disc⟩ := (isRadius_iff_exists_isTangentDisc normal).1 radius
    exact h.valuation_le_of_isTangentDisc hz disc
  · exact (isRadius_iff_exists_isTangentDisc normal).2 (h.exists_isTangentDisc hz)

end IsCoordinate

end PointedFibre

end SharpMordell
