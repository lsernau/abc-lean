import Definitions.Curve.Family
import Lib.CommAlg.Etale.Coordinates
import Lib.NodalModel.Basic
import Lib.Scheme.LimitPoint
import Lib.Scheme.Model

/-!
# Charts of a family of pointed nodal curves

This file provides affine charts of a family of nodal curves with marked points. Let `Φ` be a proper
family `π : X → T` of nodal curves over a proper `ℚ`-scheme, with `X` integral, and with a *marked
divisor* `Z` that is étale over `T`. It comes with a nonzero rational relative differential `θ`, and
for each point `y` with a function `Φ.log y` such that `Φ.log y • θ` generates `ω(Z)` at `y`, where
`ω` is the dualising sheaf; write `ℓ = Φ.log y`. A *nodal chart* at `y` (`NodalChart`) is an affine
neighbourhood with an equation `e` of `Z` and the derivation `δ` dual to the generator `e ℓ θ` of
`ω`. Each neighbourhood of a point contains a chart (`exists_chart_le`), and `e` has at most a
simple zero at `y` (`NodalChart.mem_basicOpen_equation_or_δ`): a common zero of `e` and `δ e` would
be a point where `Z` is ramified. The charts are used in `Lib.CurveFamily.Pointed.SmoothFibre` and
`New.Curves.SharpMordell.Family.CotangentLine`.

Reference: Deligne, Mumford, The irreducibility of the space of curves of given genus, 1969, §1;
Mumford, Stability of projective varieties, 1977, proof of Thm 5.10; Knudsen, 1983.
-/

open SmoothCurve
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme (localRing)

noncomputable section

namespace SharpMordell

instance {Φ : NodalFamily} : Φ.T.IsSeparated := Φ.b.isSeparated_source

instance {Φ : NodalFamily} : Φ.X.IsSeparated := Φ.π.isSeparated_source

variable {Φ : PointedFamily} {y z : Φ.X}

/-! ### The given generators -/

/-- The given generator `Φ.log y • θ` of `ω(Z)` at `y` also generates at each point that specialises
to `y`. -/
theorem isUnitIn_log_div_log (h : z ⤳ y) : IsUnitIn (localRing z) (Φ.log y / Φ.log z) := by
  -- Near `y` one form `(c / e) θ` generates `ω(Z)` everywhere; compare it with the two given ones.
  obtain ⟨V, c, hV, -, unit_c⟩ := Φ.chart y
  obtain ⟨U, generic, e, hU, -, unit_e⟩ := Φ.equation y
  let ℓ := c / Φ.X.presheaf.germ U _ generic e
  have generates {x} (hx : x ⤳ y) : IsUnitIn (localRing x) (ℓ / Φ.log x) := by
    rw [PointedFamily.log, div_div_div_comm]
    exact IsUnitIn.div (unit_c x (hx.mem_open V.isOpen hV)) (unit_e x (hx.mem_open U.1.isOpen hU))
  exact ((generates specializes_rfl).mono (localRing_le_of_specializes h)).div_symm.div_trans
    (generates h)

theorem log_ne_zero (y : Φ.X) : Φ.log y ≠ 0 :=
  (div_ne_zero_iff.1 (isUnitIn_log_div_log specializes_rfl).ne_zero).1

/-- Let `β • θ` generate `ω(Z)` at `y`. At a point `p` that specialises to both `y` and `z`, the
given generator at `z` is a unit multiple of it. -/
theorem isUnitIn_log_div {p : Φ.X} {β} (generates : IsUnitIn (localRing y) (β / Φ.log y))
    (hy : p ⤳ y) (hz : p ⤳ z) : IsUnitIn (localRing p) (Φ.log z / β) := by
  -- Both `Φ.log y` and `Φ.log z` generate at `p`, so their quotient is a unit.
  have given : IsUnitIn (localRing p) (Φ.log z / Φ.log y) :=
    (isUnitIn_log_div_log hz).div_trans (isUnitIn_log_div_log hy).div_symm
  exact given.div_trans (generates.mono (localRing_le_of_specializes hy)).div_symm

/-- **An equation of the marked divisor that compares two generators.** At `y` the family gives the
generator `Φ.c y • θ` of the dualising sheaf `ω` and the generator `Φ.log y • θ` of `ω(Z)`. Let
`c θ` be any generator of `ω` there. Then on arbitrarily small affine neighbourhoods of `y` the
marked divisor `Z` has an equation `e` with `c = e * Φ.log y`. -/
theorem exists_divisor_equation {O : Φ.X.Opens} (hO : y ∈ O) {c}
    (generates : IsUnitIn (localRing y) (c / Φ.c y)) :
    ∃ (W : Φ.X.Opens) (affine : IsAffineOpen W) (hy : y ∈ W) (e : Γ(Φ.X, W)),
      W ≤ O ∧ Φ.z.ker.ideal ⟨W, affine⟩ = .span {e} ∧
        Φ.X.presheaf.germ _ _ (genericPoint_mem hy) e * Φ.log y = c := by
  -- Near `y` the family gives some equation `e`, and `c / Φ.log y / e` is a unit `u`. Take `u e`.
  obtain ⟨U, generic, e, hU, ideal_eq, unit_e⟩ := Φ.equation y
  have unit : IsUnitIn (localRing y) (c / Φ.log y / Φ.X.presheaf.germ U _ generic e) := by
    rw [div_right_comm, PointedFamily.log, div_div_div_comm]
    exact generates.div (unit_e y hU)
  obtain ⟨_, -, mem, u, u_eq⟩ := mem_localRing_iff.1 unit.mem
  have hu : y ∈ Φ.X.basicOpen u := by rwa [← u_eq, isUnitIn_germ_iff mem] at unit
  -- Take an affine open set `W` on which `e` is defined and `u` is invertible.
  obtain ⟨W, affine, hy, le : W ≤ _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := O ⊓ U ⊓ Φ.X.basicOpen u) ⟨⟨hO, hU⟩, hu⟩
  obtain ⟨⟨le_O, le_U⟩, le_u⟩ := (le_inf_iff.1 le).imp_left le_inf_iff.1
  have invertible : IsUnit (u |_ Φ.X.basicOpen u |_ W) :=
    (Φ.X.toRingedSpace.isUnit_res_basicOpen u).map _
  refine ⟨W, affine, hy, (u |_ Φ.X.basicOpen u |_ W) * (e |_ W), le_O, ?_, ?_⟩
  · rw [Ideal.span_singleton_mul_left_unit invertible, ← Φ.z.ker.map_ideal (U := ⟨W, affine⟩) le_U,
      ideal_eq, Ideal.map_span, Set.image_singleton]
    rfl
  · have e_ne := (div_ne_zero_iff.1 (unit_e y hU).1).1
    simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, u_eq, e_ne, log_ne_zero]

/-! ### Nodal charts -/

/-- A nodal chart at `y`: an affine neighbourhood of `y` over an affine open set of the base, with
an equation `e` of the marked divisor `Z` and the derivation `δ` dual to the generator
`e • Φ.log y • θ` of the dualising sheaf `ω`. The models are the node `u v = t`, with `e = 1` and
`δ = u ∂/∂u - v ∂/∂v`, and the marked line, with `e = u` and `δ = d/du`; in both `ω(Z)` has the
generator `du / u`. -/
structure NodalChart (Φ : PointedFamily) (y : Φ.X) where
  /-- The open set of the family. -/
  opens : Φ.X.Opens
  /-- The open set of the base. -/
  baseOpens : Φ.T.Opens
  /-- The open set of the family lies above the open set of the base. -/
  le : opens ≤ Φ.π ⁻¹ᵁ baseOpens
  mem : y ∈ opens
  isAffineOpen : IsAffineOpen opens
  isAffineOpen_base : IsAffineOpen baseOpens
  /-- The ring of the chart as an algebra over the ring of the base. -/
  [algebra : Algebra Γ(Φ.T, baseOpens) Γ(Φ.X, opens)]
  /-- This algebra structure is given by pulling back along `π`. -/
  algebraMap_eq : algebraMap Γ(Φ.T, baseOpens) Γ(Φ.X, opens) = (Φ.π.appLE _ _ le).hom
  /-- An equation of the marked divisor. -/
  equation : Γ(Φ.X, opens)
  /-- The equation generates the ideal of the marked divisor. -/
  ideal_eq : Φ.z.ker.ideal ⟨opens, isAffineOpen⟩ = .span {equation}
  /-- The derivation dual to the generator of the dualising sheaf. -/
  δ : Derivation Γ(Φ.T, baseOpens) Γ(Φ.X, opens) Γ(Φ.X, opens)
  /-- The chart is a complete intersection over the base with the Jacobian derivation `δ`, and its
  geometric fibres have at worst ordinary double points. -/
  isNodal : Curve.IsNodal δ
  /-- On sections, `da = δ a • e ℓ θ`, where `e` is the equation and `ℓ = Φ.log y`. -/
  D_germ (a : Γ(Φ.X, opens)) :
    KaehlerDifferential.D (Base Φ.π) Φ.X.functionField
        (Φ.X.presheaf.germ _ _ (genericPoint_mem mem) a) =
      (Φ.X.presheaf.germ _ _ (genericPoint_mem mem) (δ a) : Φ.X.functionField) •
        (Φ.X.presheaf.germ _ _ (genericPoint_mem mem) equation * Φ.log y) • Φ.θ

attribute [instance] NodalChart.algebra

/-- Each neighbourhood of a point contains a nodal chart. -/
theorem exists_chart_le {O : Φ.X.Opens} (hO : y ∈ O) : ∃ U : NodalChart Φ y, U.opens ≤ O := by
  -- The family gives a generator `c θ` of `ω` on some `V`. Pass to an affine open set `W ≤ V` on
  -- which `c / Φ.log y` is an equation `e` of `Z`. The derivation `δ` extends to `W`.
  obtain ⟨V, c, hV, ⟨B, le, _, affine_V, affine_base, δ, jacobian, unramified, dual⟩, unit_c⟩ :=
    Φ.chart y
  obtain ⟨W, affine, hy, e, le_inf, ideal_eq, rfl⟩ :=
    exists_divisor_equation (O := O ⊓ V) ⟨hO, hV⟩ (unit_c y hV)
  obtain ⟨le_O, le_V⟩ := le_inf_iff.1 le_inf
  -- The restriction `φ` from `V` to `W` is an étale map of algebras over the ring of `B`. So `W` is
  -- nodal, and the relation `da = δ a • c θ`, with `c = e * Φ.log y`, passes to it.
  algebraize [(Φ.π.appLE B V le).hom, (Φ.π.appLE B W (le_V.trans le)).hom]
  let germ : Γ(Φ.X, W) →+* Φ.X.functionField := (Φ.X.presheaf.germ W _ (genericPoint_mem hy)).hom
  have nodal : Curve.IsNodal δ := ⟨.of_presentation jacobian, unramified⟩
  let φ : Γ(Φ.X, V) →ₐ[Γ(Φ.T, B)] Γ(Φ.X, W) :=
    ⟨(Φ.X.presheaf.map (homOfLE le_V).op).hom, fun a ↦ congr($(Φ.π.appLE_map le _) a)⟩
  have etale : φ.toRingHom.Etale := by
    simpa [Scheme.Hom.appLE] using! Scheme.Hom.etale_appLE (𝟙 _) affine_V affine le_V
  obtain ⟨δ', nodal', dual' :
      ∀ a, KaehlerDifferential.D _ _ (germ a) = germ (δ' a) • (germ e * Φ.log y) • Φ.θ⟩ :=
    nodal.exists_dual_of_etale Γ(Φ.T, B) etale (k := Base Φ.π) germ
      fun b ↦ by simpa [germ, φ] using! dual b
  exact ⟨{
    opens := W
    baseOpens := B
    le := le_V.trans le
    mem := hy
    isAffineOpen := affine
    isAffineOpen_base := affine_base
    algebraMap_eq := rfl
    equation := e
    ideal_eq := ideal_eq
    δ := δ'
    isNodal := nodal'
    D_germ := dual' }, le_O⟩

/-- There is a nodal chart at every point. -/
theorem exists_chart (y : Φ.X) : Nonempty (NodalChart Φ y) :=
  (exists_chart_le (O := ⊤) trivial).nonempty

namespace NodalChart

variable (C : NodalChart Φ y)

/-- A chart at `y` contains each point with values in a field that specialises to `y`. -/
theorem le_preimage {L : Type} [Field L] {p : Spec (.of L) ⟶ Φ.X}
    (h : p (IsLocalRing.closedPoint L) ⤳ y) : ⊤ ≤ p ⁻¹ᵁ C.opens :=
  le_preimage_iff_closedPoint_mem.2 (h.mem_open C.opens.isOpen C.mem)

/-- The map that regards a section over the chart as a rational function on the family. -/
abbrev germ : Γ(Φ.X, C.opens) →+* Φ.X.functionField :=
  (Φ.X.presheaf.germ _ _ (genericPoint_mem C.mem)).hom

/-- On a chart, the equation is nonzero exactly at the points off the marked divisor. -/
theorem mem_basicOpen_equation_iff (hz : z ∈ C.opens) :
    z ∈ Φ.X.basicOpen C.equation ↔ z ∉ Set.range Φ.z := by
  have support : Set.range Φ.z = Φ.z.ker.support := by
    rw [Φ.z.support_ker, Φ.z.isClosedEmbedding.isClosed_range.closure_eq]
  have zeros : z ∈ Φ.z.ker.support ↔ z ∈ Φ.X.zeroLocus {C.equation} := by
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨_, C.isAffineOpen⟩) hz, C.ideal_eq,
      Scheme.zeroLocus_span]
  simp [support, zeros]

/-- **The marked divisor has simple zeros along the fibres.** The equation `e` of the marked divisor
`Z` or its derivative `δ e` along the fibre does not vanish at the point `y` of the chart. -/
theorem mem_basicOpen_equation_or_δ :
    y ∈ Φ.X.basicOpen C.equation ∨ y ∈ Φ.X.basicOpen (C.δ C.equation) := by
  -- On the chart `Z` is étale over the base, so `e` and `δ e` have no common zero.
  have etale : ((Φ.z.app C.opens).hom.comp
      (algebraMap Γ(Φ.T, C.baseOpens) Γ(Φ.X, C.opens))).Etale := by
    have composite := (Φ.z ≫ Φ.π).etale_appLE C.isAffineOpen_base
      (C.isAffineOpen.preimage Φ.z) (Φ.z.preimage_mono C.le)
    rwa [← Φ.z.appLE_comp_appLE Φ.π _ _ _ C.le le_rfl, Φ.z.appLE_eq_app, CommRingCat.hom_comp,
      ← C.algebraMap_eq] at composite
  have coprime : IsCoprime C.equation (C.δ C.equation) :=
    (C.isNodal.isDualising.etale_iff_isCoprime (Φ.z.app_surjective _ C.isAffineOpen)
      ((Φ.z.ker_apply _).symm.trans C.ideal_eq)).1 etale
  simpa only [← Φ.X.evaluation_ne_zero_iff_mem_basicOpen y C.mem] using
    (coprime.map (Φ.X.evaluation C.opens y C.mem).hom).ne_zero_or_ne_zero

end NodalChart

/-- Two functions that are regular at a point are sections of one nodal chart there. -/
theorem exists_chart_germ_eq {f g} (hf : f ∈ localRing y) (hg : g ∈ localRing y) :
    ∃ (U : NodalChart Φ y) (a b : Γ(Φ.X, U.opens)), U.germ a = f ∧ U.germ b = g := by
  obtain ⟨V, -, hV, a, rfl⟩ := mem_localRing_iff.1 hf
  obtain ⟨W, -, hW, b, rfl⟩ := mem_localRing_iff.1 hg
  obtain ⟨U, le⟩ := exists_chart_le (O := V ⊓ W) ⟨hV, hW⟩
  exact ⟨U, _, _, Φ.X.presheaf.germ_res_apply (homOfLE (le.trans inf_le_left)) _ _ a,
    Φ.X.presheaf.germ_res_apply (homOfLE (le.trans inf_le_right)) _ _ b⟩

end SharpMordell
