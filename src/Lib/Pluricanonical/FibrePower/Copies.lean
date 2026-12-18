import Lib.Elimination.Arithmetic.Shadow
import Lib.Elimination.Coordinates.Frame
import Lib.Pluricanonical.SmallForms
import Lib.Birational.Canonical
import Lib.Elimination.Derivation.SmallRelations

/-!
# Spreading out a variety of general type

This file shows that the generic fibre of a family with bounded equations is of general type if a
sufficiently general fibre is.

The variety has function field `R / K`, and the generic fibre has function field `R₀ / K₀` and
an affine model `Y`, in characteristic zero. Passing to the fibre is a *specialization* `f`, a
ring homomorphism from a subring of `R₀` to `R`. Bounds are terms of a rapidly growing sequence `σ`;
numerals as in `σ (s + 2400)` only leave room for the estimates. A function has *level* `s`, or is
*small*, if it is a root of a polynomial of degree and logarithmic height at most `σ s` over a
transcendence basis and finitely many chosen constants.

We call `R` a *general member* of the family if `f` is defined on all small functions, maps the
coordinates to small coordinates of `R` and the chosen constants of `K₀` onto those of `K`, and
takes each small element of `K` as its value at a small element of `K₀` (`HasGeneralMember`;
`IsSmallModel.exists_hasGeneralMember` gives such families). Then each small function of `R` has a
unique small preimage, its *lift*. Lifting preserves derivatives and integral dependence. So small
regular pluricanonical forms of weight `m ≤ σ s` lift to regular ones, and `R₀` inherits a big
`m`-canonical system (`HasGeneralMember.hasBigPluricanonicalSystem`) and geometric irreducibility
(`HasGeneralMember.isIntegrallyClosedIn`). This is used in
`New.GeneralType.UniformBounds.SpreadOutFamily`. For the identity as `f` it says that a small form
that is regular on `R₀ / K₀` is also regular at each valuation ring that contains the small
constants (`IsSmallModel.mem_formsAt`, used in
`New.Faltings.Shafarevich.GeneralType.GaloisDescent`).
-/

open IntermediateField Set Size Function

namespace FunctionField.AffineModel

variable {K R K₀ R₀ ν : Type} [Field K] [Field R] [Algebra K R] [Field K₀]
  {𝔠₀ : Finset K₀} [Field R₀] [Algebra K₀ R₀] [Finite ν] {σ : GrowthScale} {s r m : ℕ}
  {Y : AffineModel K₀ R₀ ν 𝔠₀} {f : Specialization R₀ R} {𝔠 : Finset K} {a : R₀}

variable (Y σ s f 𝔠) in
/-- The function field `R / K` is a general member of the family whose generic member is `R₀ / K₀`:
it is the fibre of the model `Y` of level `s` at a specialization `f` that is defined on all
functions of level `s + 3000`, and the small constants of `K` come from `K₀`. A function has *level*
`r`, or is *small*, if it has an equation of degree and logarithmic height at most `σ r` over the
transcendence basis and the chosen constants, which are `𝔠₀` for `R₀` and `𝔠` for `R`. The offsets
`2400 < 3000` leave room for the estimates below. For example, `K₀` and `K` are algebraically
closed, `Y` is a hypersurface with indeterminate coefficients, and `f` replaces these by elements of
`K` that satisfy no small polynomial relation. -/
structure HasGeneralMember : Prop extends Y.IsGenericAtLevel σ s (s + 3000) f where
  /-- The values of the coordinates generate `R` over `K`. -/
  adjoin_eq_top : adjoin K (range (f ∘ Y.x)) = ⊤
  /-- The values of the transcendence basis of `Y` are one of `R / K`. -/
  basis : IsTranscendenceBasis K (f ∘ Y.parameters)
  /-- These values are coordinates of level `s` of `R / K`. -/
  small : IsSmallModel (𝔠 := 𝔠) ⟨Y.n, f ∘ Y.x, Y.basisIndex, adjoin_eq_top, basis⟩ σ s
  /-- The constants of `K` are exactly the values of those of `K₀`. -/
  image_eq : f '' (algebraMap K₀ R₀ '' 𝔠₀) = algebraMap K R '' 𝔠
  /-- Each element of `K` of level `s + 2400` is the value of such an element of `K₀`. -/
  roots_subset_image : algebraMap K R '' smallPolyRoots (σ (s + 2400)) 𝔠 ⊆
    f '' (Y.smallFunctions σ (s + 2400) ∩ range (algebraMap K₀ R₀))

namespace HasGeneralMember

variable (h : Y.HasGeneralMember σ s f 𝔠)

/-- The values at `f` of the coordinates of `Y`, as an affine model of `R / K`. -/
abbrev affineModel : AffineModel K R ν 𝔠 :=
  ⟨Y.n, f ∘ Y.x, Y.basisIndex, h.adjoin_eq_top, h.basis⟩

include h

/-- Geometric irreducibility passes to the generic member: if `K` is algebraically closed in `R`,
then `K₀` is algebraically closed in `R₀`. -/
theorem isIntegrallyClosedIn [CharZero K₀] (hσ : σ.Absorbs (ack 4)) [IsIntegrallyClosedIn K R] :
    IsIntegrallyClosedIn K₀ R₀ := by
  -- An algebraic function is a regular form of weight zero, so a combination of small ones `g`.
  refine isIntegrallyClosedIn_iff.2 ⟨RingHom.injective _, fun {a} ha ↦ Submodule.mem_one.1 ?_⟩
  have form : a ∈ pluriforms K₀ Y.parameters 0 :=
    fun O hO _ _ ↦ by simpa using hO.isOver.mem_of_isIntegral ha
  refine Submodule.span_le.2 ?_ ((h.span_pluriforms_inter_smallFunctions hσ zero_le).ge form)
  rintro g ⟨regular, small⟩
  -- Such a `g` has no poles, so it is algebraic over `K₀`.
  have integral : IsIntegral K₀ g := isIntegral_iff_forall_mem_valuationSubring.2 fun O hO ↦ by
    obtain ⟨_, -, -, divides⟩ := h.exists_forall_div_jacobian_pow_mem hσ hO
    simpa using divides 0 g regular
  -- Its value is a small root over `K`, so it is an element `b` of `K`, and `b` is small.
  have value_root : f g ∈ smallPolyRoots (σ (s + 1467)) (algebraMap K R '' 𝔠) := by
    simpa [h.image_eq] using h.map_mem_smallPolyRoots_of_isAlgebraic (empty_subset _) small
      (integral.isAlgebraic.tower_top _)
  obtain ⟨b, eq : algebraMap K R b = f g⟩ :=
    smallPolyRoots_range_subset (smallPolyRoots_mono le_rfl (image_subset_range ..) value_root)
  have b_root : b ∈ smallPolyRoots (σ (s + 1467)) 𝔠 := by
    rwa [← map_mem_smallPolyRoots_iff (algebraMap K R).injective, eq]
  -- So `b` is also the value of a small element of `K₀`, and `f` is injective on small functions.
  have lift : f g ∈ f '' (Y.smallFunctions σ (s + 2400) ∩ range (algebraMap K₀ R₀)) :=
    h.roots_subset_image ⟨b, by small, eq⟩
  exact Submodule.mem_one.2
    (h.generic.injOn.mem_of_mem_image inter_subset_left (by small) lift).2

variable [CharZero K]

/-- **Small functions lift.** *Level* `r` means an equation of degree and logarithmic height at most
`σ r`. For `r ≤ s + 2300`, the functions of level `r` of `R` are the values at `f` of the functions
of level `r` of `R₀`. -/
theorem image_smallFunctions (hr : r ≤ s + 2300 := by omega) :
    f '' Y.smallFunctions σ r = h.affineModel.smallFunctions σ r := by
  -- A small function has level `r` if and only if its value has. So it is enough to find a small
  -- lift.
  have level_iff {a} (ha : a ∈ Y.smallFunctions σ (s + 2430)) :
      f a ∈ h.affineModel.smallFunctions σ r ↔ a ∈ Y.smallFunctions σ r := by
    rw [← h.map_mem_smallPolyRoots_iff (fun _ ↦ mem_smallPolyRoots_of_mem) ha, image_union,
      h.image_eq, ← range_comp]
    rfl
  refine subset_antisymm (forall_mem_image.2 fun a ha ↦ (level_iff (by small)).2 ha) fun b hb ↦ ?_
  -- The small constants and the coordinates are values of small functions `G`.
  have absorbs := h.absorbs
  let G := Y.smallFunctions σ (s + 2400)
  have values : algebraMap K R '' smallPolyRoots (σ (s + 2400)) 𝔠 ∪ range (f ∘ Y.x) ⊆ f '' G :=
    union_subset (h.roots_subset_image.trans (image_mono inter_subset_left))
      (range_subset_iff.2 fun i ↦ mem_image_of_mem f (by small [h.x_mem i]))
  -- The function `b` is a small quotient in them, so the value of a small quotient `a` in `G`.
  have level := h.small.mono (s.le_add_right 2300)
  have family : IsSmallFamily σ (s + 2307) (𝔠 : Set K) (insert b (range (f ∘ Y.x))) :=
    level.isSmallFamily absorbs
      (insert_subset (smallFunctions_mono hr hb) (range_subset_iff.2 level.x_mem))
  have quotient : b ∈ smallFractions (σ (s + 2400)) (f '' G) := smallFractions_mono (by small)
    values (family.mem_smallFractions absorbs (h.adjoin_eq_top.ge trivial))
  obtain ⟨a, ha, rfl⟩ := (f.image_smallFractions (h.isGenericUpTo subset_rfl)).ge quotient
  have a_small : a ∈ Y.smallFunctions σ (s + 2430) :=
    mem_smallPolyRoots_of_subset_smallPolyRoots absorbs
      (mem_smallPolyRoots_of_mem_smallFractions ha) subset_rfl
  exact ⟨a, (level_iff a_small).1 hb, rfl⟩

/-- Membership in a valuation ring `U` of the generic fibre `R₀` can be deduced from membership in
one valuation ring `O` of the fibre `R`, for functions with bounded equations. Precisely, there is
`O ⊇ K` such that `f a ∈ O` implies `a ∈ U` for every `a` with an equation of degree and logarithmic
height at most `σ (s + 2200)` over the transcendence basis and the chosen constants. The ring `U` is
assumed to contain the elements of `K₀` with such equations bounded by `σ (s + 2400)`, which are the
lifts of constants in `HasGeneralMember`; the `200` steps of the sequence of bounds `σ` pay for a
division and for an equation of integral dependence. This transfers the regularity of forms from `R`
to `R₀`. -/
theorem exists_valuationSubring_mem_of_map_mem {U : ValuationSubring R₀}
    (hU : Y.smallFunctions σ (s + 2400) ∩ range (algebraMap K₀ R₀) ⊆ U) :
    ∃ O : ValuationSubring R, O.IsOver K ∧
      ∀ ⦃a⦄, a ∈ Y.smallFunctions σ (s + 2200) → f a ∈ O → a ∈ U := by
  -- Order the small functions `W` by their valuations at `U`. The quotient of a smaller by a larger
  -- one is among the small members `S` of `U`.
  let W := Y.smallFunctions σ (s + 2200)
  let S := Y.smallFunctions σ (s + 2210) ∩ U
  have div_mem (b) (hb : b ∈ W) (c) (hc : c ∈ W) (le : U.valuation c ≤ U.valuation b) :
      f c / f b ∈ f '' S :=
    ⟨c / b, ⟨div_mem_smallPolyRoots hc hb, U.div_mem_of_valuation_le le⟩, h.map_div hc hb⟩
  -- So some ring `O` contains only those values `f a` that are integral over `K[f S]`.
  obtain ⟨O, hO, -, integral⟩ :=
    Y.finite_smallFunctions.exists_valuationSubring_isIntegral_of_mem K div_mem
  refine ⟨O, hO, fun a ha mem ↦ (U.mem_or_inv_mem a).elim id fun inv_mem ↦ ?_⟩
  -- We may assume that `U` contains `a⁻¹`. Then `f a` is a small polynomial in `f S` and constants.
  let C := algebraMap K R '' smallPolyRoots (σ (s + 2400)) 𝔠
  have members : insert (f a) (f '' S) ⊆ h.affineModel.smallFunctions σ (s + 2210) := by
    rw [← image_insert_eq, ← h.image_smallFunctions]
    exact image_mono (insert_subset (by small) inter_subset_left)
  have inverse : (f a)⁻¹ ∈ f '' S := ⟨a⁻¹, ⟨by small, inv_mem⟩, h.map_inv ha⟩
  have family := h.small.isSmallFamily h.absorbs members
  have polynomial : f a ∈ smallPolyValues (σ (s + 2261)) (C ∪ f '' S) :=
    family.mem_smallPolyValues_smallPolyRoots_of_isIntegral h.absorbs inverse (integral a ha mem)
  -- All these are values of small functions `G` in `U`.
  let G := Y.smallFunctions σ (s + 2400) ∩ U
  have values : C ∪ f '' S ⊆ f '' G :=
    union_subset (h.roots_subset_image.trans (image_mono (subset_inter inter_subset_left hU)))
      (image_mono (inter_subset_inter_left _ (by small)))
  -- So the polynomial has a lift in `U`, and lifts are unique.
  have lift : f a ∈ f '' smallPolyValues (σ (s + 2400)) G := by
    rw [f.image_smallPolyValues fun _ (ha : _ ∈ G) ↦ h.mem_domain ha.1]
    exact smallPolyValues_mono (by small) values polynomial
  exact smallPolyValues_subset_subring inter_subset_right <| h.generic.injOn.mem_of_mem_image
    (smallPolyValues_subset_smallPolyRoots h.absorbs inter_subset_left) (by small) lift

variable [CharZero K₀]

/-- Passing to the fibre commutes with partial derivatives. Let `a` have an equation of degree and
logarithmic height at most `σ (s + 2300)`, a bound below the one up to which `f` is defined. Then
the value at `f` of a partial derivative of `a` is the partial derivative of the value `f a`. -/
theorem map_derivation_apply (ha : a ∈ Y.smallFunctions σ (s + 2300)) (j) :
    f (Y.D j a) = h.affineModel.D j (f a) := by
  -- Let `p` list `a` and the parameters. The derivatives of their values are tangent to the
  -- relations over the constants, so the chain rule applies.
  have : CharZero R := Algebra.charZero_of_charZero K R
  set D : Fin Y.n → Derivation K R R := h.affineModel.D
  have dual (l) : D j ((f ∘ Y.parameters) l) = if j = l then 1 else 0 :=
    h.affineModel.basis.1.partials_apply j l
  let p (o : Option (Fin Y.n)) : R₀ := o.elim a Y.parameters
  have tangent : D j ∘ f ∘ p ∈ relationTangentSpace (σ (s + 2302)) (f ∘ p)
      (f '' (algebraMap K₀ R₀ '' 𝔠₀)) :=
    (D j).comp_mem_relationTangentSpace (by simp [h.image_eq]) _
  have chain_rule : D j (f a) = ∑ l, D j ((f ∘ Y.parameters) l) * f (Y.D l a) :=
    Y.basis.apply_eq_sum_of_mem_relationTangentSpace (e := some) (a := none) rfl
      (fun _ ↦ (h.mem_domain ·)) tangent ha
  simp [chain_rule, dual, -comp_apply]

/-- For functions of level `s + 2300`, the value of the Jacobian is the Jacobian of the values. -/
theorem map_jacobian {u : Fin Y.n → R₀} (hu : ∀ l, u l ∈ Y.smallFunctions σ (s + 2300)) :
    f (jacobian Y.D u) = jacobian h.affineModel.D (f ∘ u) := by
  have mem (i j) : Y.D j (u i) ∈ f.domain :=
    h.mem_domain (Y.basis.apply_mem_smallPolyRoots (hu i) j)
  exact (f.map_det mem).trans
    (congrArg _ (Matrix.ext fun i j ↦ h.map_derivation_apply (hu i) j))

/-- **Lifts of regular forms are regular.** A function has *level* `r` if it has an equation of
degree and logarithmic height at most `σ r`; here `σ` grows fast enough for effective resolution of
singularities (`hσ`), and `m ≤ σ s`. Let `z` be the transcendence basis of the model `Y`, and let
`f a (d (f z))^m` be a regular form on the fibre `R / K`. Let the valuation ring `U` of `R₀` contain
the elements of `K₀` that serve as lifts of constants, those of level `s + 2400`. If `a` has level
`s + 1450`, the level of the forms that span all forms, then `a (dz)^m` is regular at `U`
(`formsAt`). -/
theorem mem_formsAt {U : ValuationSubring R₀}
    (hU : Y.smallFunctions σ (s + 2400) ∩ range (algebraMap K₀ R₀) ⊆ U)
    (hσ : σ.Absorbs (ack 4)) (hm : m ≤ σ s) (ha : a ∈ Y.smallFunctions σ (s + 1450))
    (form : f a ∈ pluriforms K (f ∘ Y.parameters) m) :
    a ∈ formsAt K₀ ∅ U Y.parameters m := by
  obtain ⟨O, hO, shadow⟩ := h.exists_valuationSubring_mem_of_map_mem hU
  -- At the ring `O` that corresponds to `U` the form is a regular multiple of `(dv)^m`, for small
  -- `v` in `O`. Their lifts `u` serve at `U`.
  let D := h.affineModel.D
  obtain ⟨v, small, ne : jacobian D v ≠ 0, divides⟩ :=
    h.small.exists_forall_div_jacobian_pow_mem hσ hO
  have regular : f a / jacobian D v ^ m ∈ O := divides m _ form
  choose u u_small eq using fun l ↦ (h.image_smallFunctions (by omega)).ge (small l).1
  obtain rfl : f ∘ u = v := funext eq
  have J_small := (h.mono le_self_add).jacobian_mem_smallFunctions h.absorbs u_small
  have value : f (jacobian Y.D u) = jacobian D (f ∘ u) := h.map_jacobian (by small)
  have J_ne : jacobian Y.D u ≠ 0 := fun zero ↦ ne (by simp [← value, zero])
  have coefficient : a / jacobian Y.D u ^ m ∈ U := by
    refine shadow (by small) ?_
    rwa [h.map_div ha (r' := s + 1200) (by small), h.map_pow J_small, value]
  -- So the form is an element of `U` times `(du)^m`, for functions `u` in `U`.
  have mem (l) : u l ∈ U := shadow (by small) (small l).2
  simpa [J_ne] using mul_jacobian_pow_mem_formsAt (m := m) Y.basis coefficient mem

open Pointwise in
/-- **Bigness passes to the generic member.** Let `R / K` be a general member (`HasGeneralMember`)
of a family with generic member `R₀ / K₀`, whose equations have degree and logarithmic height at
most `σ s`, for a sequence `σ` that absorbs Ackermann's function `ack 4` (`Absorbs`). If the
`m`-canonical map of `R / K` is generically finite for some `m ≤ σ s`, then so is that of
`R₀ / K₀`. -/
theorem hasBigPluricanonicalSystem (hσ : σ.Absorbs (ack 4))
    (big : HasBigPluricanonicalSystem K R m) (hm : m ≤ σ s) :
    HasBigPluricanonicalSystem K₀ R₀ m := by
  -- The small forms of `R` span all forms, and their lifts are among the small forms `V` of `R₀`.
  let V := ↑(pluriforms K₀ Y.parameters m) ∩ Y.smallFunctions σ (s + 1450)
  have spans : pluriforms K (f ∘ Y.parameters) m ≤ Submodule.span K (f '' V) := by
    refine (h.small.span_pluriforms_inter_smallFunctions hσ hm).ge.trans
      (Submodule.span_mono fun b ⟨form, small⟩ ↦ ?_)
    obtain ⟨a, ha, rfl⟩ := (h.image_smallFunctions (by omega)).ge small
    refine ⟨a, ⟨fun U hU ↦ ?_, ha⟩, rfl⟩
    exact h.mem_formsAt (inter_subset_right.trans (range_subset_iff.2 hU.isOver)) hσ hm ha form
  -- So `R` is algebraic over the ratios of the values of `V`.
  have := big.isAlgebraic h.basis
  have algebraic : Algebra.IsAlgebraic (fieldOfRatios K (f '' V)) R :=
    isAlgebraic_of_le ((fieldOfRatios_mono spans).trans_eq fieldOfRatios_span)
  -- The values of some ratios `u i = a i / b i` are then a transcendence basis of `R`.
  obtain ⟨v, basis, mem⟩ := h.basis.exists_forall_mem (f '' V / f '' V)
  simp only [mem_div, exists_mem_image] at mem
  choose a ha b hb eq using mem
  let u (i) := a i / b i
  obtain rfl : f ∘ u = v := funext fun i ↦ (h.map_div (ha i).2 (hb i).2).trans (eq i)
  have small (i) : u i ∈ Y.smallFunctions σ (s + 2300) := by small [(ha i).2, (hb i).2]
  -- Their Jacobian is not zero, as its value is not. So the `u` are a transcendence basis of `R₀`.
  have value_ne : f (jacobian Y.D u) ≠ 0 :=
    h.map_jacobian small ▸ (h.basis.jacobian_ne_zero_iff _).2 basis
  have lift_basis : IsTranscendenceBasis K₀ u :=
    (Y.basis.jacobian_ne_zero_iff u).1 fun zero ↦ value_ne (by simp [zero])
  exact .of_forall_mem Y.fg Y.basis lift_basis fun i ↦ div_mem_fieldOfRatios (ha i).1 (hb i).1

end HasGeneralMember

/-- **Small regular forms are regular over the small constants.** Let `a (dx)^m` be a regular
pluricanonical form on `R₀ / K₀` of weight `m ≤ σ s` with `a` of level `s + 1450`. It is also
regular at each valuation ring `U` that contains the elements of `K₀` of level `s + 2400`: its
values on the vector fields that preserve `U` lie in `U`. -/
theorem IsSmallModel.mem_formsAt [CharZero K₀] (hY : Y.IsSmallModel σ s) (hσ : σ.Absorbs (ack 4))
    (hm : m ≤ σ s) {U : ValuationSubring R₀}
    (hU : Y.smallFunctions σ (s + 2400) ∩ range (algebraMap K₀ R₀) ⊆ U)
    (form : a ∈ pluriforms K₀ Y.parameters m) (ha : a ∈ Y.smallFunctions σ (s + 1450)) :
    a ∈ formsAt K₀ ∅ U Y.parameters m :=
  -- The model `Y` is a general member of itself, with the identity as specialization.
  have member : Y.HasGeneralMember σ s (.ofRingHom (.id R₀)) 𝔠₀ :=
    ⟨⟨hY, hσ.id_of_ack, fun _ _ ↦ trivial⟩, Y.adjoin_x, Y.basis, hY, image_id _,
      (subset_inter image_smallPolyRoots_subset (image_subset_range ..)).trans (image_id _).ge⟩
  member.mem_formsAt hU hσ hm ha form

/-- **Spreading out.** If the small constants of a variety are values at a point `v` of a base, then
the variety is the general member above `v` of a family over this base. *Level* `s`
means an equation of degree and logarithmic height at most `σ s`, for a sequence `σ` that grows fast
(`Absorbs`). Let `Z` be an affine model of level `s` of `R / K`, indexed by `ν`, over the constants
`𝔠`. Let `t ≥ s + 3000`, let the specialization `v` from `K₀` to `K` be defined on the elements of
level `t + 121` over a set `B` (`tame`), and let the values of `B` include the elements of level
`s + 2400` over `𝔠` (`onto`). Then there are lifts `𝔠₀ ⊆ B` of the constants, a function field
`R₀ / K₀`, a model `Y` of it of level `s` over `𝔠₀`, and an extension `f` of `v` to `R₀` that is
defined up to level `t` and sends the coordinates of `Y` to those of `Z`. So `R / K` is the fibre of
`Y` at a general point (`HasGeneralMember`, whose offsets are `2400` and `3000`); spreading out
costs `121` levels. -/
theorem IsSmallModel.exists_hasGeneralMember [CharZero K₀] {Z : AffineModel K R ν 𝔠}
    (hZ : Z.IsSmallModel σ s) (hσ : σ.Absorbs id) {t : ℕ} (le : s + 3000 ≤ t)
    {B : Set K₀} {v : Specialization K₀ K} (tame : v.IsGenericUpTo (σ (t + 121)) B)
    (onto : smallPolyRoots (σ (s + 2400)) 𝔠 ⊆ v '' B) :
    ∃ 𝔠₀ : Finset K₀, ↑𝔠₀ ⊆ B ∧ v '' 𝔠₀ = 𝔠 ∧
      ∃ (R₀ : Type) (_ : Field R₀) (_ : Algebra K₀ R₀)
        (Y : AffineModel K₀ R₀ ν 𝔠₀) (f : Specialization R₀ R),
        Y.IsGenericAtLevel σ s t f ∧ f.LiesOver v ∧ f ∘ Y.x = Z.x ∧
          Y.HasGeneralMember σ s f 𝔠 := by
  -- Lift the constants, and then the generic point `x`, whose parameters `x ∘ T` have no relation
  -- at all. The model `Y` has `x` as the values of its coordinates and the same parameters `T`.
  classical
  obtain ⟨n, x, T, top, basis⟩ := Z
  obtain ⟨𝔠₀, subset : (𝔠₀ : Set K₀) ⊆ B, injective : InjOn v 𝔠₀, lifts : 𝔠₀.image v = 𝔠⟩ :=
    𝔠.exists_subset_injOn_image_eq_of_surjOn B fun _ hc ↦ onto (mem_smallPolyRoots_of_mem hc)
  have image : v '' 𝔠₀ = 𝔠 := by rw [← lifts, Finset.coe_image]
  have few : Nat.card ν + 𝔠₀.card ≤ σ.dim s := by
    simpa only [← lifts, Finset.card_image_of_injOn injective] using hZ.dim_le
  have root (i) : x i ∈ smallPolyRoots (σ s) (algebraMap K R '' (v '' 𝔠₀) ∪ range (x ∘ T)) :=
    image ▸ hZ.x_mem i
  have free : ¬ HasSmallRelation (σ (t + 120)) (algebraMap K R '' (v '' 𝔠₀)) (x ∘ T) :=
    (·.not_algebraicIndependent (image_subset_range ..) basis.1)
  obtain ⟨R₀, _, _, Y, f, generic : Y.IsGenericAtLevel σ s t f, above : f.LiesOver v,
      rfl : f ∘ Y.x = x, rfl : Y.n = n, rfl : Y.basisIndex = T⟩ :=
    exists_isGenericAtLevel_liesOver hσ (tame.mono le_rfl subset) few root free
  refine ⟨𝔠₀, subset, image, R₀, _, _, Y, f, generic, above, rfl, {
    generic with
    basis
    generic := generic.generic.mono (σ.mono le) le_rfl
    adjoin_eq_top := top
    small := hZ
    image_eq := by rw [above.image (subset.trans tame.subset), image]
    roots_subset_image := ?_ }⟩
  -- A small root over `𝔠` is the value of some `b` in `B`, and its equation lifts to `b`.
  rintro _ ⟨a, root, rfl⟩
  obtain ⟨b, mem : b ∈ B, rfl : v b = a⟩ := onto root
  have lift : b ∈ smallPolyRoots (σ (s + 2400)) 𝔠₀ :=
    tame.mem_smallPolyRoots_of_map_mem_smallPolyRoots (insert_subset mem subset) (by rwa [image])
  exact ⟨algebraMap K₀ R₀ b, ⟨image_smallPolyRoots_subset ⟨b, lift, rfl⟩, b, rfl⟩,
    (above b (tame.subset mem)).2⟩

end FunctionField.AffineModel
