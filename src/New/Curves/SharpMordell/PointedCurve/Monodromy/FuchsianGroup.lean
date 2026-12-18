import Lib.Complex.Uniformization.Kernel
import Lib.Complex.Uniformization.Radius
import New.Curves.SharpMordell.PointedCurve.Radius

/-!
# The Fuchsian groups of a family of pointed curves

This file is the analysis behind `Monodromy.Main`: it describes how the uniformising group of
a pointed curve moves in families and in degenerations. Let `x` be the normal form of a complex
pointed curve, `2 g + n ≥ 2` (see the glossary in `PointedCurve.Defs`). Without its centre and marks
the curve is `ℍ / Γ`, where the tangent vector normalises `Γ ⊆ SL(2, ℝ)` so that the centre is the
cusp `∞` of width one (`CurveOf.fuchsianGroup`). A *cluster point* of a family of groups is a matrix
that is a limit of their elements.

**Results.** With good reduction the groups vary continuously (`isContinuousFamily_fuchsianGroup`).
Along an arc on which `1` is the least radius they have countably many cluster points
(`IsLeastRadiusAt.countable_clusterPoints_fuchsianGroup`). The reason, inside the proof, is that
only finitely many limit groups occur: each is countable and uniformises one limit curve less
finitely many points. One may picture this curve as the component of the degenerate curve that
carries the centre.

For the proof, a family `x i` with an ultrafilter is one curve over the ultrapower of `ℂ`
(`classOf`), where the bounded families form a valuation ring (`finiteNumbers`). If embedded unit
discs without marks have the parameters `μ i t + ⋯`, then `μ` is a radius there
(`isRadius_of_containsDisc`). The family *does not collapse* if `1` is below all radii
(`IsBelowRadii`): such `μ i` do not tend to zero, so the discs stay bounded as measured by `t`.
Nodes may still form. The line with the centre `∞` and the marks `0` and `d i → 0` collapses.
Without collapse, and if Weierstrass forms converge (`limitForms`), the uniformisations converge, by
a kernel theorem like Carathéodory's (`Uniformization.Kernel`). A family along an arc is one curve
over the field of germs, which embeds in the ultrapowers.
-/

open Complex Curve Curve.Place Filter IsLocalRing LaurentSeries Matrix.SpecialLinearGroup
  meromorphicGerms PointedCurve Set Size Subgroup Topology Ultrafilter Ultraproduct Weierstrass
open UpperHalfPlane (deckGroup deckGroup_eq_conj_smul)
open scoped LaurentSeries MatrixGroups Pointwise Real UpperHalfPlane

noncomputable section

variable {g n : ℕ}

/-!
### Two plane models

Convergence of curves is read in the plane. One plane model may have singular points, near which it
does not describe the curve; a second model covers these. The marks are the complex points
`D.character j` of the curve without its centre.
-/

namespace Curve.Pointed

variable {L : Type} [Field L] [Algebra ℂ L] [IsFunctionField ℂ L] {D : Pointed ℂ L n} {t : L} {f}
  {z : WeierstrassCoord g n → ℂ}

/-- The marks are distinct complex points of the curve without its centre. -/
theorem injective_character : D.character.Injective := fun _ _ eq ↦
  D.injective (Subtype.mk.inj (character_injective eq))

/-- A Weierstrass form `z` gives two plane models `(c, a 0)` and `(c, a 1)`. Their equations are the
rows `spaceRow` of `z`, and the images of the marks in the plane are its entries `spaceValue`.
Smoothness is not claimed here. Two models are taken because for a form that is a certificate
(`IsCertificate`) one of them is smooth over each value of `c`. -/
theorem IsWeierstrassForm.exists_planeModels (form : D.IsWeierstrassForm t f z) :
    ∃ (c : D.centre.affineRing) (a : Fin 2 → D.centre.affineRing), ∀ l,
      D.centre.IsWeierstrassPair t c (a l) (z ∘ .coeff (spaceRow g l)) ∧
      ∀ j, AffinePoint.toPlane c (a l) (D.character j) =
        (z (spaceValue g 0 j), z (spaceValue g l.succ j)) :=
  -- The function `c` has the order `q = baseOrder g`, which is prime to the orders `q - 1`, `q - 2`
  -- of the two `a l`.
  ⟨⟨_, form.monic_base.regular⟩, fun l ↦ ⟨_, (form.pair l).isMonic_snd.regular⟩, fun l ↦
    ⟨form.pair l, fun j ↦
      Prod.ext (form.value_eq_spaceValue 0 j) (form.value_eq_spaceValue l.succ j)⟩⟩

end Curve.Pointed

namespace PointedCurve

/-! ### Families along an ultrafilter: discs, radii and limits -/

open Pointed

variable {ι : Type} {𝒰 : Ultrafilter ι} {x : WeierstrassCoord g n → ι → ℂ}
    (C : ∀ i, CurveOf (x · i))

variable (𝒰 x) in
/-- The limits `z₀` of vectors `z i` that are Weierstrass forms of the points `x i` for almost all
`i`. The limit is taken in the coordinates for pole orders from `2 g` on. -/
def limitForms : Set (WeierstrassCoord g n → ℂ) := {z₀ | ∃ z : WeierstrassCoord g n → ι → ℂ,
  (∀ᶠ i in 𝒰, (z · i) ∈ forms (x · i)) ∧ ∀ p : High g n, Tendsto (z p) 𝒰 (𝓝 (z₀ p))}

/-- Let `z₀` be a limit of Weierstrass forms (`limitForms`), and let `q = baseOrder g`. A form lists
the coefficients of the equation of `f (q - 1)` over `f q` (the row `spaceRow g 0`) and the values
of `f q` and `f (q - 1)` at the mark `j` (`spaceValue g 0 j`, `spaceValue g 1 j`). For `z₀` these
two values solve this equation. -/
theorem isRoot_of_mem_limitForms {z₀} (mem : z₀ ∈ limitForms 𝒰 x) (j : Fin n) :
    IsRoot (z₀ ∘ .coeff (spaceRow g 0)) (z₀ (spaceValue g 0 j)) (z₀ (spaceValue g 1 j)) := by
  -- It is enough that almost all `z i` have this property.
  obtain ⟨z, hz, lim⟩ := mem
  refine .of_tendsto (tendsto_pi_nhds.2 fun p ↦ lim (spaceCoeff 0 p))
    (lim (spaceValue g 0 j)) (lim (spaceValue g 1 j)) ?_
  -- For a form `z i` the marks are points of the model.
  filter_upwards [hz] with i hi
  obtain ⟨_, _, form⟩ := hi ℂ (.id ℂ)
  obtain ⟨c, a, models⟩ := form.exists_planeModels
  exact (models 0).1.isRoot_iff.2 ⟨_, (models 0).2 j⟩

/-- **The scale of an embedded disc is a radius.** On the curves `C i` let embedded unit discs
without marks have the parameters `μ i * t + ⋯` at the centre; `μ i` is the *scale* of the disc.
Then on the curve over the ultrapower the uniformiser `μ t` has a Weierstrass form whose
coordinates, in the pole orders from `2 g` on, are classes of bounded families (`IsRadius` at
`finiteNumbers`). -/
theorem isRadius_of_containsDisc {μ : ι → ℂ}
    (discs : ∀ i, ContainsDisc (range (C i).D.character)ᶜ (μ i • (C i).t)) :
    IsRadius (𝒰.classOf ∘ x) (𝒰.finiteNumbers (K := fun _ ↦ ℂ)) (𝒰.classOf μ) := by
  -- In each order from `3 g` on there are monic functions whose expansions converge and that are
  -- uniformly bounded outside the discs, so at the marks. Use the orders from `3 g + 1` on.
  choose F κ hF unmarked using discs
  refine isRadius_classOf_of_isMonic C ⟨3 * g + 1, by grind [lt_baseOrder g]⟩ (by grind)
    (hF · |>.toIsExpansionAlong) fun l hl ↦ ?_
  have large (i) : 3 * genus ℂ (C i).F ≤ l := by grind [(C i).isNormalForm.genus_eq]
  obtain ⟨a, monic, ⟨M, bounded⟩, _, lim⟩ := exists_isMonic_tendstoOnDisc hF large 𝒰
  have value_le (j i) : ‖(C i).D.character j (a i)‖ ≤ M :=
    bounded i _ fun mem ↦ unmarked i mem ⟨j, rfl⟩
  exact ⟨(a ·), monic, fun m ↦ 𝒰.classOf_mem_finiteNumbers.2 ⟨_, lim.tendsto_coeff m⟩,
    fun j ↦ classOf_mem_finiteNumbers_iff_norm_le.2 ⟨M, .of_forall (value_le j)⟩⟩

/-- If the family does not collapse, that is, if `1` is below all radii at the ring of bounded
families, then the scales `μ i` of embedded unit discs without marks do not tend to zero. -/
theorem IsBelowRadii.not_tendsto (below : IsBelowRadii (𝒰.classOf ∘ x) 𝒰.finiteNumbers 1)
    {μ : ι → ℂ} (discs : ∀ i, ContainsDisc (range (C i).D.character)ᶜ (μ i • (C i).t)) :
    ¬Tendsto μ 𝒰 (𝓝 0) := by
  simpa [← valuation_classOf_lt_one_iff] using
    below.valuation_le_of_isRadius (isRadius_of_containsDisc C discs)

namespace CurveOf

variable {x : WeierstrassCoord g n → ℂ} (C : CurveOf x)

/-- A complex curve of genus `g` with `n` marks, `2 g + n ≥ 2`, has a uniformisation. -/
theorem exists_isUniformization : ∃ F, IsUniformization C.t F (range C.D.character)ᶜ := by
  -- Otherwise it has discs whose scales tend to zero, so an infinitesimal radius over an
  -- ultrapower.
  refine (exists_isUniformization_or_containsDisc C.isNormalForm.ord_eq
    (by simpa using finite_range _)).resolve_right fun large ↦ ?_
  obtain ⟨μ, discs, shrink⟩ := mem_closure_iff_seq_limit.1 large
  let 𝒰 := hyperfilter ℕ
  -- But a constant curve has good reduction.
  have good : IsGoodAt (𝒰.classOf ∘ fun p _ ↦ x p) 𝒰.finiteNumbers :=
    C.isNormalForm.isModuliPoint.isGoodAt (ρ := 𝒰.classOf.comp (Pi.constRingHom ℕ ℂ))
      fun c ↦ classOf_mem_finiteNumbers.2 ⟨c, tendsto_const_nhds⟩
  exact good.isBelowRadii_one.not_tendsto (fun _ ↦ C) discs
    (shrink.mono_left Nat.hyperfilter_le_atTop)

/-- The universal covering of a complex pointed curve, punctured at its centre and marks. The centre
corresponds to the cusp `∞`, fixed by `τ ↦ τ + 1`, and the uniformiser is a positive multiple of
`exp (2 π i τ)` to first order. -/
def cover : ℍ → C.D.centre.AffinePoint := C.exists_isUniformization.choose

theorem isUniformization : IsUniformization C.t C.cover (range C.D.character)ᶜ :=
  C.exists_isUniformization.choose_spec

/-- The *Fuchsian group* of a complex pointed curve: the deck group of its universal covering. -/
abbrev fuchsianGroup : Subgroup SL(2, ℝ) := deckGroup C.cover

/-- Multiplying the tangent vector by `exp ζ` conjugates the Fuchsian group by the translation by
`-im ζ / (2 π)`. -/
theorem fuchsianGroup_scale (ζ : ℂ) : (C.scale (exp_ne_zero ζ)).fuchsianGroup =
    MulAut.conj (translation (-ζ.im / (2 * π))) • C.fuchsianGroup := by
  -- By uniqueness the covering of the rescaled curve is a translate of that of `C`.
  calc (C.scale _).fuchsianGroup = deckGroup (C.cover <| translation (ζ.im / (2 * π)) • ·) :=
        congrArg deckGroup
          ((C.scale _).isUniformization.unique (C.isUniformization.inv_exp_smul ζ))
    _ = _ := deckGroup_eq_conj_smul (by simp [neg_div])

end CurveOf

/-- **Convergent equations give convergent curves.** Let `z₀` be a limit of Weierstrass forms of the
curves `C i`, let `1` be below all radii of the family (`below`: no collapse), and let `O` be a
place of a field `L` over `ℂ`. There are functions `c' i` on the `C i` with this property, for both
`l = 0` and `l = 1`. Let `(c, a)` be a plane model at `O` (`IsWeierstrassPair`) whose equation is
the row `spaceRow g l` of `z₀`, and let the points `m j` have the images in the plane that `z₀`
lists (`spaceValue`). Then the `C i` have plane models `(c' i, a' i)` whose equations `e' i` and
marks tend to these, and the scales of embedded discs without marks do not tend to zero
(`IsLimitCurve`). -/
theorem exists_isLimitCurve (below : IsBelowRadii (𝒰.classOf ∘ x) 𝒰.finiteNumbers 1)
    {z₀ : WeierstrassCoord g n → ℂ} (mem : z₀ ∈ limitForms 𝒰 x) {L : Type} [Field L] [Algebra ℂ L]
    (O : Place ℂ L) :
    ∃ c', ∀ (l : Fin 2) {t} {c a : O.affineRing} {m : Fin n → O.AffinePoint},
      O.IsWeierstrassPair t c a (z₀ ∘ .coeff (spaceRow g l)) →
      (∀ j, (m j).toPlane c a = (z₀ (spaceValue g 0 j), z₀ (spaceValue g l.succ j))) →
      ∃ a' e', IsLimitCurve t c a (z₀ ∘ .coeff (spaceRow g l)) 𝒰
        (C · |>.t) c' a' e' (C · |>.D.character) m (C · |>.cover) := by
  -- Almost all `z i` are forms. Otherwise take the normal form.
  classical
  obtain ⟨z, hz, lim⟩ := mem
  let w (i) := if (z · i) ∈ forms (x · i) then (z · i) else (x · i)
  have hw (i) : w i ∈ forms (x · i) := ite_mem.2 ⟨id, fun _ ↦ (C i).isNormalForm.isModuliPoint⟩
  choose f form using fun i ↦
    exists_isWeierstrassForm_of_mem_forms (hw i) (C i).isNormalForm.exists_form
  have tendsto (p : High g n) : Tendsto (w · p) 𝒰 (𝓝 (z₀ p)) :=
    (lim p).congr' (hz.mono (by simp +contextual [w]))
  -- Take the plane models of the forms `w i`. The coefficients of their equations and the values at
  -- the marks are coordinates of `w i`, so they converge.
  choose c' a' pairs marks using fun i ↦ (form i).exists_planeModels
  refine ⟨c', fun l t c a m pair values ↦ ⟨(a' · l), (w · ∘ .coeff (spaceRow g l)), ?_⟩⟩
  exact { pair with
    pairs := (pairs · l)
    isUniformization i := (C i).isUniformization
    tendsto := tendsto_pi_nhds.2 fun p ↦ tendsto (spaceCoeff l p)
    marks j := by
      simpa only [TendstoPlane, values, marks] using!
        (tendsto (spaceValue g 0 j)).prodMk_nhds (tendsto (spaceValue g l.succ j))
    not_tendsto := below.not_tendsto C }

/-- **The limit without degeneration.** Let `1` be below all radii of the family (`below`), and let
all Weierstrass forms of the curve `C₀` be limits of forms of the `C i`. Then the cluster points of
the Fuchsian groups of the `C i` form the group of `C₀`. If `R i → ∞`, almost all these groups are
generated by their elements that move `√-1` by a hyperbolic distance at most `R i`
(`IsGeneratedWithin`). -/
theorem clusterPoints_eq_of_forms_subset (below : IsBelowRadii (𝒰.classOf ∘ x) 𝒰.finiteNumbers 1)
    {y : WeierstrassCoord g n → ℂ} (subset : forms y ⊆ limitForms 𝒰 x) (C₀ : CurveOf y) :
    clusterPoints (C · |>.fuchsianGroup) 𝒰 = C₀.fuchsianGroup ∧
      ∀ R : ι → ℝ, Tendsto R 𝒰 atTop → ∀ᶠ i in 𝒰, (C i).fuchsianGroup.IsGeneratedWithin (R i) := by
  -- Take a general form `z₀` of `C₀`: its two plane models have no critical points on one fibre.
  obtain ⟨_, z₀, form, -, apart⟩ := C₀.isNormalForm.exists_general_form C₀.isNormalForm.ord_eq
  have mem : z₀ ∈ forms y := mem_forms_of_isWeierstrassForm C₀.isNormalForm form
  -- In both models the curves tend to `C₀`. Read the models as `(a l, c)`; in both the
  -- uniformisations tend to one map `F`.
  choose c a pair values using form.exists_planeModels
  obtain ⟨c', limit⟩ := exists_isLimitCurve C below (subset mem) C₀.D.centre
  choose a' e' curve using fun l ↦ limit l (pair l) (values l)
  obtain ⟨F, hF⟩ := (curve 0).swap.exists_isLimitMap
  obtain ⟨uniformizes, cluster⟩ := (hF (curve 0).swap).clusterPoints_eq
  -- The map `F` omits exactly the marks, so it uniformises `C₀`.
  obtain ⟨range_eq : range F = (range C₀.D.character)ᶜ, generated⟩ :=
    (hF (curve 0).swap).range_eq_of_criticalPoints Curve.Pointed.injective_character
      (hF (curve 1).swap) apart
  obtain rfl : C₀.cover = F := C₀.isUniformization.unique (by rwa [← range_eq])
  exact ⟨cluster, generated⟩

/-! ### Good reduction, and the first main result -/

section Good

/-- **Weierstrass forms of the special fibre are limits.** Over the ultrapower, let the pointed
curve with the normal form `(x i)` have a smooth model over the valuation ring of the bounded
families, whose residue field is `ℂ`. Let `y` be the coordinates of a Weierstrass form of its
special fibre. Then each form of `y` is a limit of forms of the `x i`. -/
theorem forms_subset_limitForms_of_reduction {C : CurveOf (𝒰.classOf ∘ x)}
    {b : Branch 𝒰.finiteNumbers C.F} (model : C.D.IsSmoothModel g C.t b) {y}
    (special : ∃ f, model.reduction.IsWeierstrassForm (b.1.red C.t) f (𝒰.toResidueField ∘ y)) :
    forms y ⊆ limitForms 𝒰 x := fun z₀ hz₀ ↦ by
  -- The special fibre has a form with the coordinates `z₀`. It lifts to a form `(z i)`.
  obtain ⟨_, reduced⟩ := exists_isWeierstrassForm_of_mem_forms (map_mem_forms _ hz₀) special
  obtain ⟨f, z, _, form : C.D.IsWeierstrassForm C.t f z, reduces⟩ :=
    model.exists_isWeierstrassForm reduced
  obtain ⟨z, rfl⟩ := (classOf_surjective 𝒰).comp_left z
  -- By Łoś's theorem almost all `z i` are forms, and residues are limits.
  exact ⟨z, classOf_mem_forms_iff.1 (mem_forms_of_isWeierstrassForm C.isNormalForm form),
    fun p ↦ (residue_eq_iff rfl).1 (reduces p)⟩

variable (good : IsGoodAt (𝒰.classOf ∘ x) 𝒰.finiteNumbers)
include good

/-- Let the curve over the ultrapower have good reduction. If `R i → ∞`, almost all groups of the
`C i` are generated by their elements that move `√-1` by at most `R i`. -/
theorem IsGoodAt.eventually_isGeneratedWithin {R : ι → ℝ} (large : Tendsto R 𝒰 atTop) :
    ∀ᶠ i in 𝒰, (C i).fuchsianGroup.IsGeneratedWithin (R i) := by
  -- Take the normal form of the special fibre. Its coordinates are residues of complex numbers.
  obtain ⟨C', b, model⟩ := good _ (.id _) 𝒰.finiteNumbers rfl
  have := charZero_of_injective_ringHom 𝒰.toResidueField.injective
  obtain ⟨y, normal⟩ :=
    model.isOfGenus_reduction.exists_isNormalForm (t := b.1.red C'.t) model.simple
  obtain ⟨y, rfl : 𝒰.toResidueField ∘ y = _⟩ := toResidueField_bijective.2.comp_left y
  -- So the special fibre is a complex curve `C₀`, and the `C i` tend to it.
  have point : IsModuliPoint y := mem_forms_of_map _ normal.isModuliPoint
  obtain ⟨C₀, -⟩ := point ℂ (.id ℂ)
  have subset : forms y ⊆ limitForms 𝒰 x :=
    forms_subset_limitForms_of_reduction model normal.exists_form
  exact (clusterPoints_eq_of_forms_subset C good.isBelowRadii_one subset C₀).2 R large

/-- Let the curve over the ultrapower have good reduction, and let the normal forms `x i` tend to
the normal form `y` of a curve `C₀`. Then the cluster points of the groups of the `C i` form the
group of `C₀`. -/
theorem IsGoodAt.clusterPoints_eq {y} (lim : ∀ p, Tendsto (x p) 𝒰 (𝓝 (y p))) (C₀ : CurveOf y) :
    clusterPoints (C · |>.fuchsianGroup) 𝒰 = C₀.fuchsianGroup := by
  -- The normal form is integral, and it reduces to `y`.
  obtain ⟨C', b, model⟩ := good _ (.id _) 𝒰.finiteNumbers rfl
  let X (p) : 𝒰.finiteNumbers := ⟨_, classOf_mem_finiteNumbers.2 ⟨_, lim p⟩⟩
  have reduces : residue _ ∘ X = 𝒰.toResidueField ∘ y :=
    funext fun p ↦ (residue_eq_iff rfl).2 (lim p)
  have special : ∃ f, model.reduction.IsWeierstrassForm (b.1.red C'.t) f (residue _ ∘ X) :=
    C'.isNormalForm.exists_form.elim fun _ form ↦ model.exists_isWeierstrassForm_residue form
  -- So all forms of `y` are limits.
  have subset : forms y ⊆ limitForms 𝒰 x :=
    forms_subset_limitForms_of_reduction model (by rwa [← reduces])
  exact (clusterPoints_eq_of_forms_subset C good.isBelowRadii_one subset C₀).1

end Good

variable (x) in
/-- The family `x i` has good reduction along the filter `l`: each of its ultrapowers along `l` has
good reduction at the ring of bounded families. So the curves stay in a compact part of the moduli
space. -/
def IsGoodAlong (l : Filter ι) : Prop := ∀ ⦃κ : Type⦄ ⦃𝒰 : Ultrafilter κ⦄ ⦃f : κ → ι⦄,
  Tendsto f 𝒰 l → IsGoodAt (𝒰.classOf ∘ (x · ∘ f)) 𝒰.finiteNumbers

/-- With good reduction along `l` the groups of the curves `C i` have generators of bounded size. -/
theorem IsGoodAlong.exists_isGeneratedWithin {l : Filter ι} (good : IsGoodAlong x l) :
    ∃ R, ∀ᶠ i in l, (C i).fuchsianGroup.IsGeneratedWithin R := by
  -- Let the index `i` and the bound `R` vary together.
  have both : ∀ᶠ q in atTop ×ˢ l, (C q.2).fuchsianGroup.IsGeneratedWithin q.1 :=
    mem_iff_ultrafilter.2 fun 𝒰 le ↦
      (good (tendsto_snd.mono_left le)).eventually_isGeneratedWithin (fun q : ℝ × ι ↦ C q.2)
        (tendsto_fst.mono_left le)
  exact both.curry.exists

/-- **The groups vary continuously** (the first main result). Let the normal forms `x i` of the
pointed curves `C i` depend continuously on a point `i` of a space, with good reduction near each
point (`IsGoodAlong`). Then their Fuchsian groups form a continuous family (`IsContinuousFamily`):
the group at a point consists of the limits of elements of nearby groups, and these have generators
of bounded size. -/
theorem isContinuousFamily_fuchsianGroup [TopologicalSpace ι] (continuous : ∀ p, Continuous (x p))
    (good : ∀ i, IsGoodAlong x (𝓝 i)) : IsContinuousFamily (C · |>.fuchsianGroup) := by
  -- Along each ultrafilter `𝒰 → i` the cluster points form the group at `i`.
  have limit {i} {𝒰 : Ultrafilter ι} (le : ↑𝒰 ≤ 𝓝 i) :
      clusterPoints (C · |>.fuchsianGroup) 𝒰 = (C i).fuchsianGroup :=
    have good : IsGoodAt (𝒰.classOf ∘ x) 𝒰.finiteNumbers := good i (f := id) le
    good.clusterPoints_eq C (fun p ↦ (continuous p).continuousAt.mono_left le) (C i)
  refine {
    hasWidthOneCusp i := (C i).isUniformization.hasWidthOneCusp
    exists_isGeneratedWithin i := (good i).exists_isGeneratedWithin C
    clusterPoints_subset i γ cluster := ?_
    eventually_meets {i γ O} mem hO := mem_iff_ultrafilter.2 fun 𝒰 le ↦ ?_ }
  · -- A cluster point is one along some such ultrafilter.
    obtain ⟨𝒰, le, cluster⟩ := exists_ultrafilter_of_mem_clusterPoints cluster
    exact (limit le).le cluster
  · -- An element `γ` is a cluster point along each `𝒰`, so the groups meet its neighbourhood `O`.
    have meets : ∃ᶠ q in ↑𝒰 ×ˢ 𝓝 γ, q.2 ∈ (C q.1).fuchsianGroup ∧ q.2 ∈ O :=
      ((limit le).ge mem).and_eventually (tendsto_snd hO)
    exact frequently_iff_eventually.1 (tendsto_fst.frequently (meets.mono fun q h ↦ ⟨q.2, h⟩))

/-- **One limit equation gives countably many cluster points.** Along each ultrafilter finer than
`l` let `z₀` be a limit of Weierstrass forms of the curves `C i`, and let no radius tend to zero.
Then the Fuchsian groups of the curves have countably many cluster points, one of which has a
positive lower left entry and so moves `∞`. -/
theorem countable_clusterPoints_fuchsianGroup {l : Filter ι} [l.NeBot]
    {z₀ : WeierstrassCoord g n → ℂ} (converge : ∀ 𝒰 : Ultrafilter ι, ↑𝒰 ≤ l →
      IsBelowRadii (𝒰.classOf ∘ x) 𝒰.finiteNumbers 1 ∧ z₀ ∈ limitForms 𝒰 x) :
    (clusterPoints (C · |>.fuchsianGroup) l).Countable ∧
      ∃ γ ∈ clusterPoints (C · |>.fuchsianGroup) l, 0 < γ 1 0 := by
  -- Let `(c, a)` be a plane model with one of the equations `z₀`. The limits of the values at the
  -- marks solve it, so they are the values at points `m j`.
  let k := spaceRow g 0
  obtain ⟨L, _, _, _, O, t, c, a, pair⟩ := Curve.exists_isWeierstrassPair
    (mod_cast (prime_baseOrder g).ne_zero) k.2.1 (coprime_baseOrder k) (z₀ ∘ .coeff k)
  lift c to O.affineRing using pair.isMonic_fst.regular
  lift a to O.affineRing using pair.isMonic_snd.regular
  obtain ⟨𝒰₀, le₀⟩ := Ultrafilter.exists_le l
  choose m values using fun j ↦
    pair.isRoot_iff.1 (isRoot_of_mem_limitForms (converge 𝒰₀ le₀).2 j)
  -- Each limit is the deck group of a map `F` that uniformises its image. This contains the set `G`
  -- with a finite complement.
  set G := {P : O.AffinePoint | P.IsSimple c a (z₀ ∘ .coeff k) ∧ P ∉ range m}
  have cofinite : Gᶜ.Finite := pair.finite_compl (finite_range _)
  let S := {F | G ⊆ range F ∧ IsUniformization t F (range F)}
  have limit (𝒰 : Ultrafilter ι) (le : ↑𝒰 ≤ l) :
      ∃ F ∈ S, clusterPoints (C · |>.fuchsianGroup) 𝒰 = deckGroup F := by
    obtain ⟨below, mem⟩ := converge 𝒰 le
    obtain ⟨c', limit⟩ := exists_isLimitCurve C below mem O
    obtain ⟨a', e', curve⟩ := limit 0 pair values
    obtain ⟨F, hF⟩ := curve.exists_isLimitMap
    exact ⟨F, and_assoc.2 ⟨(hF curve).subset_range, (hF curve).clusterPoints_eq⟩⟩
  constructor
  · -- Only finitely many images occur. They determine the maps, whose groups are countable.
    have finite : S.Finite := cofinite.powerset.of_injOn (f := (range · |>.compl))
      (fun _ hF ↦ compl_subset_compl.2 hF.1)
      fun _ hF _ ⟨_, hF'⟩ eq ↦ hF.2.unique (by rwa [compl_injective eq])
    refine (finite.countable.biUnion fun _ hF ↦ hF.2.hasWidthOneCusp.countable).mono fun γ hγ ↦ ?_
    obtain ⟨𝒰, le, mem⟩ := exists_ultrafilter_of_mem_clusterPoints hγ
    obtain ⟨F, hF, cluster⟩ := limit 𝒰 le
    exact mem_biUnion hF (cluster.le mem)
  · obtain ⟨F, ⟨subset, hF⟩, cluster⟩ := limit 𝒰₀ le₀
    obtain ⟨γ, mem, pos⟩ := hF.exists_lowerLeft_pos (cofinite.subset (compl_subset_compl.2 subset))
    exact ⟨γ, (cluster.ge mem).filter_mono (prod_mono_left _ le₀), pos⟩

/-! ### Curves given by a germ

Let `ξ` be a normal form over the field of meromorphic germs in `s`. Let the normal forms of the
curves `C i` be its values (the sums of its series) at numbers `s i → 0`. -/

section Germ

variable {ξ : WeierstrassCoord g n → meromorphicGerms} {l : Filter ι} {s : ι → ℂ}
  (hs : Tendsto s l (𝓝[≠] 0)) (hx : ∀ p, x p =ᶠ[l] (ξ p).val.eval ∘ s)
include hs hx

/-- If the germ `ξ` has good reduction, then so has the family of its values at the `s i → 0`. -/
theorem IsGoodAt.isGoodAlong (good : IsGoodAt ξ holomorphic) : IsGoodAlong x l := by
  intro _ 𝒰 f hf
  -- Evaluation at the `s i` embeds the germs in the ultrapower. It sends `ξ` to the class of `x`.
  obtain ⟨ρ, above, hρ⟩ := exists_ringHom_ultrapower (hs.comp hf)
  have ξ_eq : 𝒰.classOf ∘ (x · ∘ f) = ρ ∘ ξ :=
    funext fun p ↦ by simpa [hρ, classOf_eq_iff] using! hf (hx p)
  exact ξ_eq ▸ .map (by rwa [above])

/-- **The limits of the Fuchsian groups along a germ** (the second main result). Let the curves
`C i` be the values at `s i → 0` of a curve `ξ` over the germs, and let `1` be a least radius of
`ξ`: it has a holomorphic Weierstrass form, and no uniformiser `a t` with `a (0) = 0` has one, even
after an extension. Then their Fuchsian groups have countably many cluster points (limits of
elements), one of which has a positive lower left entry. -/
theorem IsLeastRadiusAt.countable_clusterPoints_fuchsianGroup [l.NeBot]
    (least : IsLeastRadiusAt ξ holomorphic 1) : (clusterPoints (C · |>.fuchsianGroup) l).Countable ∧
      ∃ γ ∈ clusterPoints (C · |>.fuchsianGroup) l, 0 < γ 1 0 := by
  -- Along each ultrafilter the family does not collapse, and the value at zero of a holomorphic
  -- form `z`, whose series have the sums `ζ`, is a limit of forms.
  obtain ⟨⟨z, hz, integral⟩, below⟩ := least
  let ζ (p) := (z p).val.eval
  let z₀ (p) := (z p).val.coeff 0
  refine PointedCurve.countable_clusterPoints_fuchsianGroup C (z₀ := z₀) fun 𝒰 le ↦ ?_
  -- Evaluation `ρ` at the `s i` sends `ξ` and `z` to the classes of `x` and of the values of `ζ`.
  obtain ⟨ρ, above : 𝒰.finiteNumbers.comap ρ = holomorphic, hρ⟩ :=
    exists_ringHom_ultrapower (hs.mono_left le)
  have ξ_eq : 𝒰.classOf ∘ x = ρ ∘ ξ := funext fun p ↦ by simpa [hρ, classOf_eq_iff] using! le (hx p)
  have z_eq : 𝒰.classOf ∘ (ζ · ∘ s) = ρ ∘ z := funext fun p ↦ (hρ _).symm
  have form : 𝒰.classOf ∘ (ζ · ∘ s) ∈ forms (𝒰.classOf ∘ x) := by
    simpa [ξ_eq, z_eq] using map_mem_forms ρ hz
  have lim (p : High g n) : Tendsto (ζ p ∘ s) 𝒰 (𝓝 (z₀ p)) :=
    ((hasSumNearZero_val (z p)).tendsto_coeff_zero (mem_holomorphic_iff.1 (integral p))).comp
      (hs.mono_left le)
  replace below : IsBelowRadii (ρ ∘ ξ) 𝒰.finiteNumbers (ρ 1) := .map (by rwa [above])
  -- By Łoś's theorem almost all values of `ζ` are forms, so `z₀` is a limit of forms.
  exact ⟨by rwa [ξ_eq, ← map_one ρ], _, classOf_mem_forms_iff.1 form, lim⟩

end Germ

end PointedCurve
