import Lib.CurveFamily.Pointed.SmoothFibre
import Lib.Curve.Pointed.Splitting
import Lib.Curve.VectorField.TangentField

/-!
# Smooth pointed fibres of a family of nodal curves

The sharp Mordell inequality is proved for the disc height, which is defined on each curve alone;
the folder `Family` shows that it is a Weil height up to `O(1)`, and this file defines the fibres on
which the two are compared. One reads `Fibre`, `Descent`, `Gauge`, `CotangentLine`, `Limit` and
`WeilHeight` (the comparison in one family), then `Complete` (finitely many families contain all
curves of a given type).

Let `Φ` be a `PointedFamily`: a proper family `π : X ⟶ T` of nodal curves with connected geometric
fibres and integral total space over a proper `ℚ`-scheme, with a divisor `Z ⊆ X` that is étale over
`T`. A *pointed fibre* (`PointedFibre`) is a smooth fibre (`Fibre`) with a rational point `x` off
`Z`, the *centre*, and distinct rational points `y j`, the *marks*, that exhaust `Z` on it. The
lemmas pass between points of `X` and places of a fibre (for `Limit`), and restrict differentials
and the vector field of a chart to the fibre (for `CotangentLine`).
-/

open SmoothCurve
open CategoryTheory AlgebraicGeometry CommRingCat
open Curve (Place Pointed IsTangentField diff)
open IsLocalRing (closedPoint)
open AlgebraicGeometry.Scheme (localRing)

noncomputable section

namespace SharpMordell

/-- The algebraic closure of `ℚ`. -/
scoped notation "ℚ̄" => AlgebraicClosure ℚ

variable {Φ : PointedFamily} {K : Type} [Field K] {n : ℕ} {y : Φ.X}

instance [IsAlgClosed K] (C : SmoothCurve K) : Infinite C.Point := .of_surjective _ place_surjective

instance : IsNoetherian Φ.T := Φ.b.isNoetherian_source

instance : IsNoetherian Φ.X := Φ.π.isNoetherian_source

/-! ### Fibres

In the comments *the centre* is always the chosen point `D.x`, and `D.x.place` is its place. Two
other names use the word differently. For any rational point `p` of a curve, `p.centre` is the
closed point of the scheme below `p`. And `IsCentre p W z` says that the point `p` *specialises* to
`z` along the valuation ring `W`. -/

namespace Fibre

variable (D : Fibre Φ K)

/-- The generic point of the fibre, as a point of `X` with values in the function field of the
fibre. Evaluation at it restricts functions on `X` to the fibre. -/
abbrev generic : Spec (.of D.C.field) ⟶ Φ.X := D.C.generic ≫ D.toFamily

/-- A rational point of the fibre as a `K`-point of the total space `X`. -/
abbrev image (x : D.C.Point) : Spec (.of K) ⟶ Φ.X := x.1 ≫ D.toFamily

/-- The function `f - f(x)` on the fibre, for a rational function `f` on `X`. -/
abbrev difference (x : D.C.Point) (f : Φ.X.functionField) : D.C.field :=
  evalAt D.generic f - algebraMap K _ (evalAt (D.image x) f)

theorem generic_comp : D.generic ≫ Φ.π = Spec.algebraMap K _ ≫ D.base := by
  rw [Category.assoc, D.isPullback.w, reassoc_of% D.C.generic_hom]

theorem image_comp (x : D.C.Point) : D.image x ≫ Φ.π = D.base :=
  D.isPullback.bijOn_comp.mapsTo trivial

/-- Rational points of a fibre with the same image in the family are equal. -/
theorem image_inj {x x' : D.C.Point} : D.image x = D.image x' ↔ x = x' :=
  D.isPullback.bijOn_comp.injOn.eq_iff trivial trivial

/-- The generic point of the fibre specialises to each rational point. -/
theorem generic_specializes (x : D.C.Point) : D.generic (closedPoint _) ⤳ D.toFamily x.centre :=
  (D.C.isModel.apply_closedPoint_specializes x.centre).map D.toFamily.continuous

/-- A point of `X` above the base point of a fibre is the image of a rational point of the fibre. -/
theorem exists_image_eq {p} (above : p ≫ Φ.π = D.base) : ∃ x, D.image x = p :=
  (D.isPullback.bijOn_comp.surjOn above).imp fun _ ↦ And.right

/-! ### Charts on a fibre

The family has a fixed rational relative differential `θ = Φ.θ`, of which all others are multiples.
At a point `y` the form `ℓ θ`, with `ℓ = Φ.log y`, generates `ω(Z)`, the relative differentials with
simple poles along `Z`. A *chart* `U` at `y` (`NodalChart`) is an affine neighbourhood with an
equation `e = U.equation` of `Z` and the vector field `δ = U.δ` dual to the generator `e ℓ θ` of
`ω`. So `da = (δ a) e ℓ θ` for each section `a` of the chart, and `U.germ a` is `a` as a rational
function. At the node `u v = c` one has `e = 1`, `ℓ θ = du / u` and `δ = u ∂/∂u - v ∂/∂v`.

A chart *meets* the fibre if it contains the generic point, `hU : ⊤ ≤ D.generic ⁻¹ᵁ U.opens`. The
restriction of a section to the fibre is its value at that point (`sectionValueHom hU`). -/

section Chart

variable {U : NodalChart Φ y} {x : D.C.Point}

/-- For a section `a` of a chart that contains `x`, the function `a - a(x)` on the fibre. -/
theorem difference_germ (hx : D.toFamily x.centre ∈ U.opens) (a) : D.difference x (U.germ a) =
    sectionValue D.generic U.opens a - algebraMap K _ (sectionValue (D.image x) U.opens a) := by
  rw [difference, evalAt_germ ((D.generic_specializes x).mem_open U.opens.isOpen hx),
    evalAt_germ hx]

open KaehlerDifferential in
/-- If a chart `U` (`NodalChart`) meets the fibre, its derivation `δ` along the fibres is dual to
some differential `ω` of the fibre: `da = δ a • ω` for all sections `a` (`IsTangentField`). -/
theorem exists_isTangentField (hU : ⊤ ≤ D.generic ⁻¹ᵁ U.opens) :
    ∃ ω : Ω[D.C.field⁄K], IsTangentField Γ(Φ.T, U.baseOpens) (sectionValueHom hU) U.δ ω := by
  -- The functions of the base restrict to constants, their values `e s` at the base point.
  have mem : D.generic (closedPoint _) ∈ U.opens := hU trivial
  let A := Γ(Φ.T, U.baseOpens)
  let B := Γ(Φ.X, U.opens)
  let τ : B →+* D.C.field := sectionValueHom hU
  have inside : ⊤ ≤ D.base ⁻¹ᵁ U.baseOpens := by
    rw [le_preimage_iff_closedPoint_mem, ← apply_eq_apply_closedPoint D.isPullback]
    exact U.le mem
  let e : A →+* K := sectionValueHom inside
  have he (s : A) : algebraMap K _ (e s) = τ (algebraMap A B s) :=
    calc _ = sectionValue (Spec.algebraMap K _ ≫ D.base) U.baseOpens s :=
          (sectionValue_specMap_comp inside _ s).symm
      _ = sectionValue (D.generic ≫ Φ.π) U.baseOpens s := by rw [D.generic_comp]
      _ = _ := by rw [U.algebraMap_eq, ← sectionValue_appLE hU _ U.le, sectionValueHom_apply]
  algebraize [τ, e, τ.comp (algebraMap A B)]
  have : IsScalarTower A K D.C.field := .of_algebraMap_eq fun s ↦ (he s).symm
  -- As the fibre is smooth, some `δ b` is not zero on it. All `da` are proportional to `db`.
  obtain ⟨b, hb⟩ := D.exists_mem_basicOpen U mem
  have ne : τ (U.δ b) ≠ 0 := (sectionValue_ne_zero_iff D.generic _).2 hb
  have dual : Curve.IsDualising U.δ := U.isNodal.isDualising
  have proportional (a) : diff K (τ a) = τ (U.δ a) • (τ (U.δ b))⁻¹ • diff K (τ b) :=
    dual.D_eq_smul K ne a
  -- The fibre is the pullback of `X`, so the sections of the chart generate its function field.
  have generate : IntermediateField.adjoin K (Set.range τ) = ⊤ :=
    D.C.adjoin_range_eq_top D.isPullback (specMap_sectionValueHom_comp_fromSpec U.isAffineOpen hU)
  have := dual.finitePresentation
  exact ⟨(τ (U.δ b))⁻¹ • diff K (τ b), {
    constant s := ⟨e s, he s⟩
    essFiniteType := inferInstance
    adjoin_eq_top := generate
    smul_D := dual.smul_comm _
    diff_eq := proportional }⟩

/-- **Restriction to the fibre commutes with `d`.** Let `f`, `g` and `γ` be regular at the generic
point of the fibre. If `dg = γ df` on the family and `df ≠ 0`, then the same equation holds for
their restrictions to the fibre. -/
theorem diff_evalAt_eq_smul {f g γ : Φ.X.functionField}
    (hf : f ∈ localRing (D.generic (closedPoint _)))
    (hg : g ∈ localRing (D.generic (closedPoint _)))
    (hγ : γ ∈ localRing (D.generic (closedPoint _)))
    (ne : KaehlerDifferential.D (Base Φ.π) _ f ≠ 0)
    (eq : KaehlerDifferential.D (Base Φ.π) _ g = γ • KaehlerDifferential.D (Base Φ.π) _ f) :
    diff K (evalAt D.generic g) = evalAt D.generic γ • diff K (evalAt D.generic f) := by
  -- Let `f` and `g` be the sections `a` and `b` of a chart. Then `δ b = γ δ a`.
  obtain ⟨U, a, b, rfl, rfl⟩ := exists_chart_germ_eq hf hg
  have coeff : U.germ (U.δ b) = γ * U.germ (U.δ a) := by
    simp only [U.D_germ] at ne eq
    exact smul_left_injective _ (right_ne_zero_of_smul ne) (eq.trans (mul_smul ..).symm)
  -- On the fibre `da = (δ a) ω` and `db = (δ b) ω`.
  obtain ⟨ω, field⟩ := D.exists_isTangentField (U.le_preimage specializes_rfl)
  have diff_eq (c) :
      diff K (evalAt D.generic (U.germ c)) = evalAt D.generic (U.germ (U.δ c)) • ω := by
    simpa only [evalAt_germ U.mem] using! field.diff_eq c
  rw [diff_eq, diff_eq, coeff, ← mul_smul,
    (isRingHomOn_evalAt D.generic).map_mul hγ (germ_mem_localRing U.mem _)]

/-- If `δ b` does not vanish at a rational point `x` of the fibre, for a section `b` of a chart,
then `b - b(x)` is a uniformiser at `x`. -/
theorem ord_sub_eq_one [PerfectField K] {b} (hb : D.toFamily x.centre ∈ Φ.X.basicOpen (U.δ b)) :
    x.place.ord (D.difference x (U.germ b)) = 1 := by
  -- Apply the Jacobian criterion to the tangent field of the chart, with the values at `x`.
  have hx : D.toFamily x.centre ∈ U.opens := Φ.X.basicOpen_le _ hb
  obtain ⟨ω, field⟩ := D.exists_isTangentField
    (le_preimage_iff_closedPoint_mem.2 ((D.generic_specializes x).mem_open U.opens.isOpen hx))
  rw [D.difference_germ hx]
  exact field.ord_sub_eq_one (x.mem_fibre_sectionValue hx) ((sectionValue_ne_zero_iff ..).2 hb)

/-- Some function `f` on the family is regular at `x` and not constant on the fibre. -/
theorem exists_difference_ne_zero [PerfectField K] (x : D.C.Point) :
    ∃ f ∈ localRing (D.toFamily x.centre), D.difference x f ≠ 0 :=
  have ⟨U, b, hb⟩ := D.exists_chart_mem_basicOpen x.centre
  ⟨_, germ_mem_localRing U.mem b, fun zero ↦ by simpa [zero] using D.ord_sub_eq_one hb⟩

/-- The functions of the family determine the place of a point of a fibre over an algebraically
closed field. Let `v` be a valuation of the function field of the fibre that is at most one on the
constants. If `v (f - f(x)) < 1` for each function `f` on the family that is regular at `x`, then
`v` is equivalent to the place of `x`. -/
theorem isEquiv_of_forall_valuation_difference_lt_one [IsAlgClosed K] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation D.C.field Γ}
    (constants : ∀ a, v (algebraMap K _ a) ≤ 1)
    (near : ∀ f ∈ localRing (D.toFamily x.centre), v (D.difference x f) < 1) :
    x.place.1.IsEquiv v := by
  -- Some `f - f(x)` is not zero, so `v` is equivalent to the place of a point `x'`.
  obtain ⟨f, hf, ne⟩ := D.exists_difference_ne_zero x
  have proper : v.valuationSubring ≠ ⊤ :=
    fun top ↦ v.valuationSubring_eq_top_iff.1 top ⟨_, v.ne_zero_iff.2 ne, (near f hf).ne⟩
  obtain ⟨x', eq : x'.place.ring = v.valuationSubring⟩ :=
    place_surjective.exists.1 ((Curve.eq_top_or_exists_ring_eq _ constants).resolve_left proper)
  have equiv : x'.place.1.IsEquiv v := (Valuation.isEquiv_iff_valuationSubring ..).2 eq
  -- The sections of a chart at `x` have at the place of `x'` their values at `x`.
  obtain ⟨U⟩ := exists_chart (D.toFamily x.centre)
  have value (a) : x'.place ∈
      Curve.fibre K (sectionValue D.generic U.opens a) (sectionValue (D.image x) U.opens a) := by
    rw [Curve.mem_fibre, ← D.difference_germ U.mem, equiv.lt_one_iff_lt_one]
    exact near _ (germ_mem_localRing U.mem a)
  -- So `x'` lies in the chart. This is affine, so a point is determined by its values.
  have mem : D.toFamily x'.centre ∈ U.opens :=
    (x'.isCentre_place.comp _).mem_of_sectionValue_mem U.isAffineOpen
      (U.le_preimage (D.generic_specializes x)) (Curve.fibre.valuation_le_one <| value ·)
  have same : D.image x = D.image x' := eq_of_sectionValue_eq U.isAffineOpen
    (U.le_preimage specializes_rfl) (le_preimage_iff_closedPoint_mem.2 mem) fun a ↦ by
      rw [← Curve.fibre.value_eq (value a), Curve.fibre.value_eq (x'.mem_fibre_sectionValue mem a)]
  rwa [D.image_inj.1 same]

end Chart

end Fibre

/-! ### Pointed fibres -/

variable (Φ K n) in
/-- A smooth fibre of `Φ` with a rational point `x` off the divisor `Z` (the centre) and distinct
rational points `y j` (the marks) that are all the points of `Z` on the fibre. These are the pointed
curves whose Weil height the family defines. -/
structure PointedFibre extends Fibre Φ K where
  /-- The centre: a rational point off `Z`, written `∞` in Weierstrass equations. -/
  x : C.Point
  /-- The marks: rational points that exhaust `Z` on the fibre. -/
  y : Fin n → C.Point
  /-- The points of the curve on `Z` are the marks. -/
  preimage_eq : toFamily ⁻¹' Set.range Φ.z = Set.range fun j ↦ (y j).centre
  /-- No mark is the centre. -/
  ne (j : Fin n) : y j ≠ x
  /-- The marks are distinct. -/
  injective : y.Injective

namespace PointedFibre

variable (D : PointedFibre Φ K n)

/-- The function field of the fibre with the place of the centre and the places of the marks, the
setting of Weierstrass forms (`Curve.Pointed`). -/
abbrev pointed : Pointed K D.C.field n := D.x.pointed D.ne D.injective

/-- The vector field dual to the generator of `ω(Z)` vanishes exactly at the marks. On a chart this
field is `e δ`, for the equation `e` of `Z`. Let all sections of the chart be regular at the place
`P` of the fibre. Then some `e δ b` is a unit at `P` if and only if `P` is not a mark. -/
theorem exists_isUnitIn_iff_notMem_marked {U : NodalChart Φ y} {P : Place K D.C.field}
    (hU : ⊤ ≤ D.generic ⁻¹ᵁ U.opens) (regular : ∀ a, sectionValueHom hU a ∈ P.ring) :
    (∃ b, IsUnitIn P.ring (sectionValueHom hU (U.equation * U.δ b))) ↔
      P ∉ Set.range D.pointed.marked := by
  -- The point `z` of `P` lies in the chart. Some `δ b` does not vanish there, as the fibre is
  -- smooth, and `e` vanishes there if and only if `z` lies on `Z`.
  let z := D.toFamily (D.C.point P)
  have hz : IsCentre D.generic P.ring z := (D.C.isCentre_point P).comp _
  have mem : z ∈ U.opens := hz.mem_of_sectionValue_mem U.isAffineOpen hU regular
  have smooth : ∃ b, z ∈ Φ.X.basicOpen (U.δ b) := D.exists_mem_basicOpen U mem
  calc _ ↔ ∃ b, z ∈ Φ.X.basicOpen (U.equation * U.δ b) := by
        simp only [hz.mem_basicOpen_iff mem, P.ring.valuation_eq_one_iff_isUnitIn,
          sectionValueHom_apply]
    _ ↔ z ∈ Φ.X.basicOpen U.equation := by simp [smooth]
    _ ↔ z ∉ Set.range Φ.z := U.mem_basicOpen_equation_iff mem
    _ ↔ P ∉ Set.range D.pointed.marked := by
      rw [← Set.mem_preimage, D.preimage_eq]
      exact point_mem_range_centre_iff.not

end PointedFibre

end SharpMordell
