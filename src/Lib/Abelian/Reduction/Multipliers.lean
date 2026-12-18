import Lib.Abelian.Reduction.SmoothPlace
import Lib.Abelian.Points
import Lib.Abelian.Form.TopDegree

/-!
# The multipliers of a Néron or proper model

This file describes the integral top forms on a Néron model in terms of the function field alone.
Let `A` be an abelian variety over a number field `L`, `ω` a rational differential form of top
degree on it, and `𝒩` a smooth model of `A` over `𝓞 L`. The *multipliers* of `𝒩` are the `c` in `L`
such that `c ω` is regular at every point of `𝒩`. A *smooth place* is a valuation ring of the
function field that is essentially smooth over `𝓞 L`, and the *smooth multipliers* are the `c` such
that `c ω` is regular at every smooth place.

For a Néron or proper model the two sets are equal (`multipliers_eq_smoothMultipliers`): a pole on
`𝒩` shows at a smooth place, and every smooth place dominates a local ring of such a model. So a
bound for the Faltings height over `L`, defined by smooth multipliers, bounds the height computed on
these models over `𝓞 L`.

Reference: Bosch, Lütkebohmert and Raynaud, *Néron Models*, 1990, 1.2, Def. 1; cf. 4.3.
-/

open CategoryTheory CommRingCat AlgebraicGeometry NumberField IsDedekindDomain FunctionField
open Algebra.TensorProduct (includeRight)
open scoped TensorProduct

noncomputable section

namespace AbelianVariety.SmoothModel

variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
  (𝒩 : SmoothModel A (𝓞 L))
  {g : ℕ} {x : Fin g → A.functionField}

/-! ### The local rings of a smooth model -/

instance : Smooth 𝒩.hom := 𝒩.smooth

/-- The generic point of `A`, as a point of the model with values in the function field. -/
def functionFieldPoint : Spec (.of A.functionField) ⟶ 𝒩.left :=
  A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic

omit [NumberField L] in
/-- A smooth model of `A` is an integral scheme in which the generic point of `A` is schematically
dense, so its local rings are subrings of the function field of `A` (`IsModel`). -/
theorem isModel : IsModel 𝒩.hom 𝒩.functionFieldPoint :=
  A.isModel_functionField.of_isPullback 𝒩.isPullback

/-- The map from the generic point to the model is surjective on stalks, because `L` is a
localisation of `𝓞 L`. -/
instance : SurjectiveOnStalks 𝒩.functionFieldPoint :=
  surjectiveOnStalks_comp_of_isPullback 𝒩.isPullback

omit [NumberField L] in
/-- The two descriptions of the local ring at `z` inside the function field agree: by germs on the
generic fibre, and by values at the generic point. -/
theorem localRing_eq_stalk (z : 𝒩.left) : 𝒩.localRing z = 𝒩.isModel.stalk z := by
  -- Both sets consist of the sections near `z`, as elements of the function field.
  ext f
  rw [SetLike.mem_coe, 𝒩.isModel.mem_stalk]
  constructor
  · rintro ⟨U, hz, _, s, rfl⟩
    exact ⟨U, hz, s, sectionValue_fromSpecStalk_comp 𝒩.generic _ s⟩
  · rintro ⟨U, hz, s, rfl⟩
    have generic_mem : Nonempty (𝒩.generic ⁻¹ᵁ U) :=
      ⟨⟨_, 𝒩.isModel.top_le_preimage_of_mem hz (Set.mem_univ (IsLocalRing.closedPoint _))⟩⟩
    exact ⟨U, hz, generic_mem, s, sectionValue_fromSpecStalk_comp 𝒩.generic _ s⟩

/-! ### Centres of smooth places on a Néron model -/

omit [NumberField L] in
/-- **The Néron mapping property for a smooth algebra.** If `B` is a smooth `𝓞 L`-algebra, then
each point `φ` of `A` over `L` with values in `L ⊗ B` extends to a point of a Néron model with
values in `B`. -/
theorem exists_comp_eq_of_isNeron (h𝒩 : 𝒩.IsNeron) {B : Type} [CommRing B] [Algebra (𝓞 L) B]
    [Algebra.Smooth (𝓞 L) B] {φ}
    (over_L : φ ≫ A.toOver.hom = Spec.algebraMap L (L ⊗[𝓞 L] B)) :
    ∃ f, Spec.map (ofHom includeRight.toRingHom) ≫ f = φ ≫ 𝒩.generic := by
  have smooth : Smooth (Spec.algebraMap (𝓞 L) B) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›)
  have fibre := (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_tensorProduct (𝓞 L) L B)).flip
  obtain ⟨f, ⟨-, extends_φ⟩, -⟩ := h𝒩 _ _ _ _ _ smooth fibre φ over_L
  exact ⟨f, extends_φ⟩

/-- Every smooth place `O`, that is, valuation ring of the function field that is essentially smooth
over `𝓞 L`, has a *centre* on a Néron model: the generic point extends to a point of the model with
values in `O`, and the centre is the image of the closed point. -/
theorem exists_isCentre_of_isNeron (h𝒩 : 𝒩.IsNeron) {O : Subalgebra (𝓞 L) A.functionField}
    (hO : IsSmoothPlace L O) : ∃ z, IsCentre 𝒩.functionFieldPoint ⟨O.toSubring, hO.1⟩ z := by
  -- The ring `V' = L · O` has a centre on `A`, so it contains the ring `R` of an affine open set.
  obtain ⟨total, _, _⟩ := hO
  let V : ValuationSubring A.functionField := ⟨O.toSubring, total⟩
  have model := A.isModel_functionField
  obtain ⟨V', constants : V'.IsOver L, scale⟩ := V.exists_isOver_forall_div_mem L
  obtain ⟨y, centre⟩ := model.exists_isCentre_of_isOver constants
  obtain ⟨U, R, mem, chart⟩ := model.exists_isAffineChart y
  obtain ⟨S, generates⟩ := R.fg_iff_finiteType.2 chart.toAffineChart.finiteType
  -- A smooth subalgebra `B` of `O` contains the generators `S` of `R` divided by a constant `a`.
  obtain ⟨a, ne, a_mem : ∀ s : S, s.1 / algebraMap L _ a ∈ O⟩ := scale _ fun s : S ↦
    chart.isOver_of_isCentre centre mem ⟨s, generates.le (Algebra.subset_adjoin s.2)⟩
  let b (s : S) : O := ⟨_, a_mem s⟩
  have : IsLocalRing O := inferInstanceAs (IsLocalRing V)
  obtain ⟨B, smooth, mem_B⟩ := Algebra.exists_smooth_subalgebra (𝓞 L) O (Set.finite_range b)
  -- So `L ⊗ B` embeds in the function field, with `R` in its image.
  let i : L ⊗[𝓞 L] B →ₐ[L] A.functionField := AlgHom.liftEquiv _ L _ _ (O.val.comp B.val)
  have injective : Function.Injective i :=
    IsLocalizedModule.injective_of_map_eq (nonZeroDivisors (𝓞 L)) (TensorProduct.mk (𝓞 L) L B 1)
      (g := i.toLinearMap.restrictScalars (𝓞 L)) fun h ↦ congrArg _ (by simpa [i] using h)
  have le : R ≤ i.range := generates.ge.trans <| Algebra.adjoin_le fun s hs ↦
    ⟨a ⊗ₜ ⟨b ⟨s, hs⟩, mem_B ⟨_, rfl⟩⟩, by simp [i, b, Algebra.smul_def, mul_div_cancel₀ _ ne]⟩
  -- Hence the generic point comes from a point `φ` over `L` with values in `L ⊗ B`.
  obtain ⟨ψ, hψ⟩ := AlgHom.exists_comp_eq_of_forall_mem_range injective R.val fun r ↦ le r.2
  let φ := chart.toAffineChart.point ψ
  have on_A : Spec.map (ofHom i.toRingHom) ≫ φ = A.toOver.left.fromSpecStalk _ := by
    have inclusion : i.toRingHom.comp ψ.toRingHom = algebraMap R _ := RingHom.ext hψ
    rw [← chart.specMap_algebraMap_fromSpec, Spec.algebraMap, ← inclusion]
    exact (Spec.map_comp_assoc ..).symm
  -- On the model the generic point is defined over `B`. As `O` contains `B`, it has a centre in the
  -- image.
  obtain ⟨f, hf⟩ := 𝒩.exists_comp_eq_of_isNeron h𝒩 (chart.toAffineChart.point_comp ψ)
  have generic : Spec.map (ofHom (i.toRingHom.comp includeRight.toRingHom)) ≫ f =
      𝒩.functionFieldPoint := by
    rw [ofHom_comp, Spec.map_comp_assoc, hf, reassoc_of% on_A, functionFieldPoint]
  obtain ⟨z, -, centre⟩ := exists_isCentre_mem_range (W := V) generic fun b ↦ by simp [i, V]
  exact ⟨z, centre⟩

/-! ### Multipliers -/

/-- If `c ω` is regular at every smooth place, then it is regular on every smooth model. The
transcendence basis `x` only says that the degree `g` of `ω` is the dimension of `A`. -/
theorem smoothMultipliers_subset (hx : IsTranscendenceBasis L x)
    (ω : ⋀[A.functionField]^g Ω[A.functionField⁄L]) :
    smoothMultipliers L ω ⊆ 𝒩.multipliers ω := by
  intro c hc z
  obtain ⟨T, chart⟩ :=
    exists_isLocalCoordinates_of_formallySmooth (𝒩.isModel.stalk z) hx.trdeg_eq_fintypeCard
  rw [localRing_eq_stalk]
  exact chart.regularOn_of_forall_isSmoothPlace hc

/-- **The multipliers of a Néron or proper model.** On a smooth model that is a Néron model or
proper, a constant multiple of a top form `ω` is regular if and only if it is regular at every
smooth place. The transcendence basis `x` only says that `g` is the dimension of `A`. -/
theorem multipliers_eq_smoothMultipliers (h𝒩 : 𝒩.IsNeron ∨ IsProper 𝒩.hom)
    (hx : IsTranscendenceBasis L x) (ω : ⋀[A.functionField]^g Ω[A.functionField⁄L]) :
    𝒩.multipliers ω = smoothMultipliers L ω := by
  refine subset_antisymm (fun c hc O hO ↦ ?_) (𝒩.smoothMultipliers_subset hx ω)
  obtain ⟨z, centre⟩ : ∃ z, IsCentre 𝒩.functionFieldPoint ⟨O.toSubring, hO.1⟩ z := by
    rcases h𝒩 with neron | proper
    · exact 𝒩.exists_isCentre_of_isNeron neron hO
    · exact 𝒩.isModel.exists_isCentre_of_isOver O.algebraMap_mem
  refine RegularOn.mono ?_ (hc z)
  rw [localRing_eq_stalk]
  exact (𝒩.isModel.dominates_stalk centre).subset

end AbelianVariety.SmoothModel

end
