import Lib.Curve.Scheme.BaseChange
import Lib.Curve.VectorField.TangentField
import Lib.Curve.Weierstrass.Good
import Lib.NodalModel.BaseChange

/-!
# Good reduction from smooth schemes

This file deduces good reduction of a curve with marked points, in the language of valuations on its
function field (`Pointed.IsSmoothModel`), from a smooth proper model given as a scheme.

Let a curve `C` of genus `g` over a field `K` of characteristic zero have a smooth proper model over
a valuation ring `O`, on which a set `T` of points extends to a closed subscheme étale over `O`
(`HasEtaleReduction`). Extend `O` to a valuation ring `W` of an algebraically closed field `Ω`, and
take on the base change of `C` to `Ω` a base point and `n` other distinct points, all above `T`,
with `2 g + n ≥ 2`. If the residue characteristic is zero or exceeds an explicit bound in terms of
`g`, then the marked curve has good reduction over `W` (`HasEtaleReduction.exists_isSmoothModel`).
Indeed on some normal model with one component (in the proof, a component of the special fibre over
`W`) each point of the special fibre lies under a residue disc, and one function is a coordinate of
the disc with its zero at any point of it above `T`
(`HasEtaleReduction.exists_forall_isResidueDisc`); the proof takes an equation of the subscheme on
an affine chart. A coordinate has only one zero on the disc, so the points specialise to distinct
points.

The discs come from the Jacobian criterion on a model (`IsTangentField.isResidueDisc`): the
differential of a coordinate has norm one on the components and no zero above the point. The theorem
`exists_isSmoothModel` is used in `New.Curves.SharpMordell`.

Reference: Green, Roquette, An introduction to Deuring's theory of constant reductions, 2021, §5;
Liu, Algebraic Geometry and Arithmetic Curves, 2002, ch. 10.
-/

open IsLocalRing PointedCurve

/-! ### Smooth rings of functions -/

namespace Curve

open FunctionField

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [IsFunctionField K L]
  {W : ValuationSubring K} {M : Model W L} {p : Branch W L} {Q : Place K L}

namespace IsTangentField

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {ρ : B →+* L} {δ : B → B}
  {θ : Ω[L⁄K]} (h : IsTangentField A ρ δ θ)
include h

/-- **The differential of a coordinate has norm one.** Let `K` be algebraically closed and `δ` a
tangent field on `B` (`IsTangentField`): `B` generates `L / K`, all derivations of `B` over `A` are
proportional to `δ`, and `df = δ f • θ` on the fibre. Let the valuation ring of the Gauss point `V`
(`ConstantReduction`) contain the image of `B`, and let `δ b` be a unit of it, so that the curve is
smooth at the centre of `V` with the coordinate `b`. Let some `g ∈ B` have a transcendental residue
at `V`, so that this centre is a component of the special fibre and not a closed point. Then `db`
has norm one at `V`. -/
theorem formNorm_diff_eq_one {V : ConstantReduction W L} (regular : ∀ f, ρ f ∈ V.ring) {b g : B}
    (unit : IsUnitIn V.ring (ρ (δ b))) (gauss : V.IsGauss (ρ g)) :
    V.formNorm (diff K (ρ b)) = 1 := by
  -- The members of `A` are constants in `V`, so they lie in `W`. By the Jacobian criterion the
  -- local ring of `W[B]` is normal, so it is the ring of `V`.
  have base (a) : ρ (algebraMap A B a) ∈ (algebraMap W L).range := by
    obtain ⟨c, eq⟩ := h.constant a
    have mem : algebraMap K L c ∈ V.ring := eq ▸ regular _
    exact ⟨⟨c, V.liesOver.le mem⟩, eq⟩
  have subset := (adjoin_subset_iff V.liesOver.algebraMap_mem).2 (Set.range_subset_iff.2 regular)
  have chart := h.isLocalCoordinates_localAt_adjoin unit base
  have := chart.isFractionRing
  have := chart.isIntegrallyClosed
  have is_local : (localAt (Algebra.adjoin W (.range ρ)) V.ring : Set L) = V.ring :=
    gauss.coe_eq_ring (dominates_localAt subset) (subset_localAt_adjoin ⟨g, rfl⟩)
  -- Hence the field `d / db` keeps this ring, so `1 = |db / db| ≤ |db|`.
  have one := derivation_self (h.diff_ne_zero unit.ne_zero)
  have keeps (z) (hz : z ∈ V.ring) : derivation K (ρ b) z ∈ V.ring := is_local.le <|
    chart.derivation_apply_mem_of_forall_apply_mem _ (by simp [one]) z (is_local.ge hz)
  exact (V.formNorm_diff_le_one (regular b)).antisymm
    (by simpa [one] using V.norm_apply_le_formNorm keeps (ρ b))

/-- **The Jacobian criterion on a model.** Let `K` be algebraically closed, let a ring `B` over the
constants `A` generate `L / K` through `ρ`, and let `δ` be a tangent field of it: all derivations of
`B` over `A` are proportional to `δ`, and `df = δ f • θ` (`IsTangentField`). Let the members of `B`
be regular at a point `p` of the special fibre, and let `δ a` be a unit there. On each component
through `p` let some member of `B` have a nonconstant reduction. Then the places that specialise to
`p` form a residue disc with the coordinate `a - a(Q)`, for any one `Q` of them. -/
theorem isResidueDisc (hp : p.1 ∈ M.components)
    (regular : ∀ f, ρ f ∈ M.point p) {a : B} (unit : IsUnitIn (M.point p) (ρ (δ a)))
    (gauss : ∀ c ∈ M.branchesAt (M.point p), ∃ g, c.1.IsGauss (ρ g)) (sp_eq : M.sp Q = M.point p) :
    M.IsResidueDisc p (ρ a - algebraMap K L (Q.value (ρ a))) Q := by
  -- The form `da` has norm one.
  have norm (c) (hc : c ∈ M.branchesAt (M.point p)) : c.1.formNorm (diff K (ρ a)) = 1 :=
    have subset : (M.point p : Set L) ⊆ c.1.ring := fun _ ↦ M.mem_ring_of_mem_point hc
    (gauss c hc).elim fun _ ↦ h.formNorm_diff_eq_one (subset <| regular ·) (unit.mono subset)
  -- It has no zero or pole above `p`.
  have order (P) (hP : M.sp P = M.point p) : P.ordForm (diff K (ρ a)) = 0 :=
    have subset : (M.point p : Set L) ⊆ P.ring := Model.sp_eq_point_iff.1 hP
    h.ordForm_diff_eq_zero (subset <| regular ·) (unit.mono subset)
  exact M.isResidueDisc_sub hp (regular a) norm order sp_eq

end IsTangentField

end Curve

/-! ### Smooth proper schemes -/

namespace SmoothCurve.HasEtaleReduction

open CategoryTheory CommRingCat AlgebraicGeometry Curve

variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  {C : SmoothCurve K} {C' : SmoothCurve Ω} {p : C'.X ⟶ C.X} {T : Set C.X}
  {O : ValuationSubring K} {W : ValuationSubring Ω}
  (good : C.HasEtaleReduction T O) (hp : IsBaseChange p) (hW : W.LiesOver O)
include good hW

/-- **A smooth proper model gives a reduction that is covered by residue discs.** Let `C` have a
smooth proper model over `O` on which `T` extends to an étale closed subscheme, and let `C'` be the
base change of `C` to `Ω`. There is a valuation ring `V` of the function field of `C'` (a Gauss
point) such that, on the normal model over `W` whose only component is `V`, the places above each
point `P` of the special fibre form a residue disc. Moreover one function `a` on `C` is a coordinate
of this disc with its zero at `Q`, for each place `Q` of the disc above `T`; so there is at most one
such place. -/
theorem exists_forall_isResidueDisc : ∃ V : ConstantReduction W C'.field, ∀ P,
    (∃ u Q, V.model.IsResidueDisc ⟨V, P⟩ u Q) ∧
    ∃ a, ∀ Q, p (C'.point Q) ∈ T → V.model.sp Q = V.model.point ⟨V, P⟩ →
      V.model.IsResidueDisc ⟨V, P⟩ (hp.fieldMap a) Q := by
  -- Let `f : 𝒳 → Spec O` be the model, with generic fibre `i : C → 𝒳`, and `z : Z → 𝒳` the
  -- subscheme. The function field `E` of `C'` is a constant field extension of `L`, that of `C`.
  obtain ⟨𝒳, Z, f, i, z, _, _, fibre, _, _, marked⟩ := good
  let L := C.field
  let E := C'.field
  obtain ⟨_, halg⟩ : ∃ _ : Algebra L E, algebraMap L E = hp.fieldMap :=
    ⟨hp.fieldMap.toAlgebra, rfl⟩
  have h : IsConstantExtension K L Ω E := halg ▸ hp.isConstantExtension
  obtain ⟨_, _, tower⟩ := h.exists_isScalarTower
  -- As `W` lies over `O`, it is an algebra over `O`, compatibly with the maps to `E`.
  have isOver : W.IsOver O := fun a ↦ hW.ge a.2
  obtain ⟨_, -, _ : IsScalarTower O W E, -⟩ := isOver.exists_algebra K E L
  rw [← halg]
  -- A smooth model is nodal, so it has a model `M` over `W`.
  have model : NodalModel.IsModel C f i := .of_smooth fibre
  let M := model.modelOver W h
  -- Take a component `V` of `M`, and a point `b` on it. Some chart `c` is regular at `b`, some
  -- equation `a` of `Z` has a unit `δ a` there, and no component through `b` is contracted.
  obtain ⟨V, hV⟩ := M.components_nonempty
  refine ⟨V, fun P ↦ ?_⟩
  let b : Branch W E := ⟨V, P⟩
  obtain ⟨c, hc⟩ := model.exists_liesOver b.liesOver
  obtain ⟨a, one, vanishes⟩ := c.exists_equation_of_formallyUnramified hc z
  have regular (a : c.ring) : algebraMap _ E a ∈ M.point b := c.mem_localRing h b.liesOver hc a
  have unit : IsUnitIn (M.point b) (algebraMap _ E (c.derivation a)) :=
    (Model.isUnitIn_point_iff (regular _)).2 one
  have gauss (e) (he : e ∈ M.branchesAt (M.point b)) :
      ∃ z : c.ring, e.1.IsGauss (algebraMap _ E z) :=
    model.exists_isGauss c.isAffineChart he.1 (M.mem_ring_of_mem_point he <| regular ·)
  -- By the Jacobian criterion `a - a(Q)` is a coordinate for each place `Q` above `b`.
  have disc {Q} (above : M.sp Q = M.point b) :
      M.IsResidueDisc b (algebraMap L E a - algebraMap Ω E (Q.value (algebraMap L E a))) Q :=
    (c.isTangentField h).isResidueDisc hV regular unit gauss above
  obtain ⟨Q₀, above₀⟩ := M.exists_sp_eq_point b
  refine ⟨⟨_, _, (disc above₀).model⟩, a, fun Q hQ above ↦ ?_⟩
  -- The place `Q` restricts to a valuation ring of `L` whose centre on `C` lies below the point of
  -- `Q`. This centre lies in `T`, so its image in `𝒳` is a point `z w` of `Z`.
  obtain ⟨w, hw : z w = i (p (C'.point Q))⟩ := marked.ge hQ
  have centre : IsCentre (C.generic ≫ i) (Q.ring.comap (algebraMap L E)) (z w) := by
    simpa only [hw, halg] using (isCentre_comap hp.generic_comp (C'.isCentre_point Q)).comp i
  -- A place above `b` is centred in the chart, where `a` vanishes on `Z`.
  rw [(disc above₀).sp_model_iff] at above
  have on_chart : Q.ring.IsOver c.ring := fun a ↦ Model.sp_eq_point_iff.1 above (regular a)
  have zero : Q.value (algebraMap L E a) = 0 :=
    Q.value_eq_zero <| Q.valuation_ring_lt_one_iff.1 <|
      (Q.ring.valuation_comap_lt_one_iff _).1 (vanishes w _ centre on_chart)
  simpa only [zero, map_zero, sub_zero] using (disc above).model

/-- **Good reduction from a smooth proper model.** Let `C` have a smooth proper model over `O` on
which `T` extends to an étale closed subscheme. On the base change `C'` of `C` to `Ω`, of genus `g`,
let `D` consist of a base point and `n` other distinct points, all above `T`, with `2 g + n ≥ 2`
(`IsOfGenus`). Let the residue characteristic not divide `weightMultiple g`, a factorial that
depends only on `g`. Then the marked curve has good reduction over `W`, and the residue disc of the
base point has as coordinate a function `a` on `C` that vanishes there. -/
theorem exists_isSmoothModel {g n} {D : Pointed Ω C'.field n} (curve : D.IsOfGenus g)
    (centre : p (C'.point D.centre) ∈ T) (marked : ∀ l, p (C'.point (D.marked l)) ∈ T)
    (unit : IsUnit (weightMultiple g : W)) :
    ∃ a b, D.IsSmoothModel g (hp.fieldMap a) (b : Branch W C'.field) := by
  obtain ⟨V, discs⟩ := good.exists_forall_isResidueDisc hp hW
  choose discs a centred using discs
  -- A coordinate has one zero on its disc, so the places above `T` lie in distinct discs.
  have injOn : Set.InjOn V.model.sp {Q | p (C'.point Q) ∈ T} := by
    intro Q hQ R hR same
    obtain ⟨P, above⟩ := V.exists_sp_eq R
    have zero := (centred P Q hQ (same.trans above)).valuation_lt_one
    exact (centred P R hR above).eq_of_valuation_lt_one (same.trans above) zero
  -- Take the disc of the base point.
  obtain ⟨P, above⟩ := V.exists_sp_eq D.centre
  have disc := centred P _ centre above
  exact ⟨a P, ⟨V, P⟩, { curve with
    toIsResidueDisc := disc
    isTangent := Place.isTangent_refl disc.isUnitIn.ne_zero
    sp_ne l := above ▸ injOn.ne (marked l) centre (D.marked_ne l)
    exists_isResidueDisc := discs
    sp_injective k l same := D.injective (injOn (marked k) (marked l) same)
    isUnit_weightMultiple := unit }⟩

end SmoothCurve.HasEtaleReduction
