import Lib.Curve.Scheme.Descent
import Lib.Height.Absolute
import New.Curves.SharpMordell.Family.Fibre

/-!
# The Weil height of a pair, read over `ℚ̄`

The Weil height of a pair (`WeilFamily.IsHeight`) asks for a fibre of a family over a number field,
while `Family.WeilHeight` and `Family.Complete` work over `ℚ̄`; this file
passes between the two. A *pair* `P` over a number field `F` (`Pair`) is a smooth proper curve with
a rational point `x` and a reduced divisor `Δ` off `x`. A *Weil family* `Φ` (`WeilFamily`) is a
proper family `π : X ⟶ T` of nodal curves with an étale divisor `Z` and two base-point free linear
systems, that is, maps `s`, `r` of `X` to projective spaces, whose line bundles differ by
`ω(Z) ^ Φ.k`. The Weil height for `ω(Z)` of an algebraic point `p` of `X` is
`(h(s(p)) - h(r(p))) / Φ.k`, with `h` the absolute height (`weilHeight`). A *marked fibre* is a
fibre with the points of `Z` on it.

There are two results, both known. If `P` has the height `w`, then over `ℚ̄` it is a marked fibre
on which `x` has the Weil height `w` (`exists_eq_weilHeight_of_isHeight`), by base change.
Conversely, a pair that is a marked fibre over `ℚ̄` has a height
(`exists_isHeight_of_algEquiv`): the map to `X` is defined over a number field, and being a fibre
(`IsPullback`) descends along a faithfully flat map (`Lib.Curve.Scheme.Descent`).
-/

open SmoothCurve CategoryTheory AlgebraicGeometry
open Limits hiding IsImage
open CommRingCat Module NumberField
open IsLocalRing (closedPoint)
open AlgebraicGeometry.Scheme (localRing)

namespace SharpMordell

variable {F E : Type} [Field F] [Field E] {n : ℕ}

/-! ### The Weil height of a point

A linear system `s` on `X` is a tuple of rational functions, which gives a map to projective space.
`IsImage p s a` says that `a` are homogeneous coordinates of the image `s(p)` of the point `p`. A
*frame* `u` at a point (`IsFrame`) makes all `u * s i` regular there and one a unit. -/

section Image

variable {X : Scheme.{0}} [IsIntegral X] {p : Spec (.of E) ⟶ X} {s : Fin n → X.functionField}
  {a a' : Fin n → E} {u v : X.functionField}

/-- A frame at a point is a frame at all points near it. -/
theorem isOpen_setOf_isFrame : IsOpen {y : X | IsFrame y s u} := by
  simp only [IsFrame, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  exact (isOpen_iInter_of_finite fun _ ↦ isOpen_setOf_mem_localRing _).inter
    (isOpen_iUnion fun _ ↦ isOpen_setOf_isUnitIn _)

/-- Two frames at a point differ by a unit, the transition function. -/
theorem isUnitIn_div_of_isFrame {y : X} (hu : IsFrame y s u) (hv : IsFrame y s v) :
    IsUnitIn (localRing y) (u / v) := by
  -- If `v * s l` is a unit, then `u / v = (u * s l) / (v * s l)` is regular. So is `v / u`.
  have regular {u v} (hu : IsFrame y s u) (hv : IsFrame y s v) : v ≠ 0 ∧ u / v ∈ localRing y := by
    obtain ⟨l, unit : IsUnitIn _ (v * s l)⟩ := hv.2
    obtain ⟨v_ne, s_ne⟩ := mul_ne_zero_iff.1 unit.ne_zero
    rw [← mul_div_mul_right u v s_ne]
    exact ⟨v_ne, mul_mem (hu.1 l) unit.inv_mem⟩
  exact ⟨div_ne_zero (regular hv hu).1 (regular hu hv).1, (regular hu hv).2,
    inv_div u v ▸ (regular hv hu).2⟩

/-- The values of a linear system in two frames differ by the value of the transition function. -/
theorem evalAt_mul_of_isFrame (hu : IsFrame (p (closedPoint E)) s u)
    (hv : IsFrame (p (closedPoint E)) s v) (j) :
    evalAt p (u * s j) = evalAt p (u / v) * evalAt p (v * s j) := by
  have unit := isUnitIn_div_of_isFrame hu hv
  rw [← (isRingHomOn_evalAt p).map_mul unit.mem (hv.1 j), ← mul_assoc,
    div_mul_cancel₀ _ (div_ne_zero_iff.1 unit.ne_zero).2]

/-- Homogeneous coordinates of the image of `p` under `s` are the values of the `u * s i` for a
frame `u` at `p`. -/
theorem isImage_iff :
    IsImage p s a ↔ ∃ u, IsFrame (p (closedPoint E)) s u ∧ a = (evalAt p <| u * s ·) := by
  simp only [IsImage, value_iff_mem_localRing_and_evalAt_eq, forall_and, ← funext_iff]
  constructor
  · rintro ⟨ne, u, regular, rfl⟩
    obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
    exact ⟨u, ⟨regular, i, evalAt_ne_zero_iff.1 ne⟩, rfl⟩
  · rintro ⟨u, ⟨regular, i, unit⟩, rfl⟩
    exact ⟨Function.ne_iff.2 ⟨i, evalAt_ne_zero_iff.2 unit⟩, u, regular, rfl⟩

/-- Homogeneous coordinates of the image of a point under a linear system remain so over a larger
field. -/
theorem isImage_specMap_comp (ha : IsImage p s a) {k : Type} [Field k] (φ : E →+* k) :
    IsImage (Spec.map (ofHom φ) ≫ p) s (φ ∘ a) :=
  ⟨by simpa [funext_iff] using ha.1, ha.2.imp fun _ value i ↦ value_specMap_comp φ (value i)⟩

/-- Two vectors of homogeneous coordinates of the same image have the same height. -/
theorem absLogHeight_eq_of_isImage [CharZero E] (ha : IsImage p s a) (ha' : IsImage p s a') :
    absLogHeight a' = absLogHeight a := by
  -- They are the values in two frames, so they are proportional.
  obtain ⟨u, hu, rfl⟩ := isImage_iff.1 ha
  obtain ⟨v, hv, rfl⟩ := isImage_iff.1 ha'
  have unit := isUnitIn_div_of_isFrame hv hu
  simp only [evalAt_mul_of_isFrame hv hu]
  exact absLogHeight_const_mul _ (evalAt_ne_zero_iff.2 unit)

end Image

section Height

variable {Φ : WeilFamily} [CharZero E] {p : Spec (.of E) ⟶ Φ.X} {a : Fin Φ.ν → E} {b : Fin Φ.ν' → E}

variable (Φ p) in
/-- The Weil height for `ω(Z)` of a point `p` of the total space of a Weil family with algebraic
values: the absolute height of its image under the linear system `s` minus that of its image under
`r`, divided by `Φ.k`, since the two systems differ by `ω(Z) ^ Φ.k`. The definition chooses
homogeneous coordinates of the images; the value does not depend on them (`weilHeight_eq`). -/
noncomputable def weilHeight : ℝ :=
  (Φ.k : ℝ)⁻¹ * (absLogHeight (Classical.epsilon (IsImage p Φ.s)) -
    absLogHeight (Classical.epsilon (IsImage p Φ.r)))

/-- The Weil height can be computed from any homogeneous coordinates of the two images. -/
theorem weilHeight_eq (ha : IsImage p Φ.s a) (hb : IsImage p Φ.r b) :
    weilHeight Φ p = (Φ.k : ℝ)⁻¹ * (absLogHeight a - absLogHeight b) := by
  rw [weilHeight, absLogHeight_eq_of_isImage ha (Classical.epsilon_spec ⟨a, ha⟩),
    absLogHeight_eq_of_isImage hb (Classical.epsilon_spec ⟨b, hb⟩)]

end Height

/-! ### Between a number field and `ℚ̄` -/

variable [NumberField F] {P : Pair F}

instance [Algebra F ℚ̄] : Algebra.IsAlgebraic F ℚ̄ := .tower_top (K := ℚ) F

variable (P) in
/-- A pair over a number field `F` splits over `ℚ̄`, for some embedding of `F`. -/
theorem exists_split_algebraicClosure : ∃ _ : Algebra F ℚ̄, Nonempty (P.Split ℚ̄ P.degree) :=
  let : Algebra F ℚ̄ := (IsAlgClosed.lift : F →ₐ[ℚ] _).toAlgebra
  ⟨this, P.nonempty_split _⟩

variable [Algebra F ℚ̄] (τ : P.Split ℚ̄ n) {Φ : WeilFamily}

/-- **The height of a pair is a Weil height on a geometric fibre.** Let `τ` be a splitting of the
pair `P = (C, x, Δ)` over `ℚ̄`, and `Φ` a Weil family with the divisor of marks `Z`. The definition
`WeilFamily.IsHeight` says that over some number field `C` is a fibre
of `Φ` on which `Z` cuts out `Δ`, and computes `w` from the images of `x` there. Then the curve of
`τ` is such a fibre over `ℚ̄`, and `w` is the Weil height of the image of `x` in the total space. -/
theorem exists_eq_weilHeight_of_isHeight {w : ℝ} (hw : Φ.IsHeight P w) :
    ∃ t i, IsPullback i τ.C.hom Φ.π t ∧
      (i ⁻¹' Set.range Φ.z = Set.range fun j ↦ (τ.y j).centre) ∧ w = weilHeight Φ (τ.x.1 ≫ i) := by
  -- Embed the number field `E` in `ℚ̄` and take the base change of the fibre.
  obtain ⟨E, _, _, _, C, p, x, t, i, a, b, change, above, fibre, marked, ha, hb, rfl⟩ := hw
  let ε : E →ₐ[F] ℚ̄ := IsAlgClosed.lift
  let := ε.toAlgebra
  have : IsScalarTower F E ℚ̄ := .of_algHom ε
  obtain ⟨q, hq, q_p, point⟩ := τ.exists_isBaseChange change above
  refine ⟨_, q ≫ i, hq.paste_horiz fibre,
    by simp [← τ.divisor, ← q_p, Set.preimage_comp, marked], ?_⟩
  -- The absolute height is the height relative to `E` divided by the degree.
  rw [reassoc_of% point, weilHeight_eq (isImage_specMap_comp ha _) (isImage_specMap_comp hb _)]
  simp only [Function.comp_def, absLogHeight_map, absLogHeight_eq_logHeight_div_finrank]
  ring

/-- **A pair that is a geometric fibre has a height.** Let `P` be a curve over a number field with a
point `x` and a reduced divisor `Δ`, and `τ` its base change to `ℚ̄`. Let `D` be a smooth fibre
over `ℚ̄` of the family `Φ` that meets its divisor `Z` in the points `y j`. If an isomorphism `e` of
function fields takes the places of the `y j` to those of the points of `Δ` on `τ`, then `P` is such
a fibre over a number field. So the linear systems `Φ.s`, `Φ.r` of the family give `x` a Weil height
`w` (`WeilFamily.IsHeight`). -/
theorem exists_isHeight_of_algEquiv (D : Fibre Φ.toPointedFamily ℚ̄) {y : Fin n → D.C.Point}
    (marks : D.toFamily ⁻¹' Set.range Φ.z = Set.range fun j ↦ (y j).centre)
    (e : D.C.field ≃ₐ[ℚ̄] τ.C.field) (same : ∀ j a, (τ.y j).place.1 (e a) = (y j).place.1 a) :
    ∃ w, Φ.IsHeight P w := by
  -- By the isomorphism `f` of the curves given by `e`, the curve of `τ` is a marked fibre too.
  obtain ⟨C, t, i, fibre⟩ := D
  obtain ⟨f, _, f_hom : f ≫ C.hom = τ.C.hom, points⟩ := exists_isIso_of_algEquiv e
  have image (j) : f (τ.y j).centre = (y j).centre := points _ _ (same j)
  replace fibre : IsPullback (f ≫ i) τ.C.hom Φ.π t := by
    simpa [f_hom] using fibre.isIso_comp f
  replace marks : (f ≫ i) ⁻¹' Set.range Φ.z = τ.p ⁻¹' P.Δ := by
    simp [τ.divisor, marks, Set.preimage_comp, ← image, Set.range_comp' f,
      Set.preimage_image_eq _ f.injective]
  -- Its map to `X` comes from a map `i₀` on a splitting `σ` over a large number field `E`.
  obtain rfl : n = P.degree := τ.eq_degree
  obtain ⟨c, descends⟩ := τ.change.exists_finset_forall_comp_eq (Φ.π ≫ Φ.b) (f ≫ i)
  obtain ⟨E, _, large, ⟨σ⟩⟩ : ∃ E : IntermediateField F ℚ̄,
      NumberField E ∧ ↑c ⊆ (E : Set ℚ̄) ∧ Nonempty (P.Split E P.degree) :=
    P.exists_numberField_split F c.finite_toSet
  obtain ⟨q, hq, q_p : q ≫ σ.p = τ.p, point : τ.x.1 ≫ q = Spec.algebraMap E ℚ̄ ≫ σ.x.1⟩ :=
    τ.exists_isBaseChange σ.change σ.point
  obtain ⟨i₀, factors : q ≫ i₀ = f ≫ i⟩ := descends E large hq σ.change q_p
  -- The point `t` lies below `x`, so it comes from an `E`-point `t₀`. The fibre over `t₀` is `σ.C`,
  -- by descent along `q`.
  rw [← factors] at fibre marks
  let t₀ := σ.x.1 ≫ i₀ ≫ Φ.π
  obtain rfl : Spec.algebraMap E ℚ̄ ≫ t₀ = t := by
    simpa [reassoc_of% point, reassoc_of% τ.x.2] using τ.x.1 ≫= fibre.w
  have fibre₀ : IsPullback i₀ σ.C.hom Φ.π t₀ := isPullback_of_faithfullyFlat hq fibre
  -- The marks descend along the surjection `q`.
  have marks₀ : i₀ ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ :=
    hq.surjective.preimage_injective (by simpa [← q_p, Set.preimage_comp] using marks)
  -- The point has images `a` and `b` under the two linear systems, which have frames everywhere.
  obtain ⟨a, b, ha, hb⟩ : ∃ a b, IsImage (σ.x.1 ≫ i₀) Φ.s a ∧ IsImage (σ.x.1 ≫ i₀) Φ.r b :=
    have ⟨_, frame_s, frame_r⟩ := Φ.presentation (i₀ σ.x.centre)
    ⟨_, _, isImage_iff.2 ⟨_, frame_s, rfl⟩, isImage_iff.2 ⟨_, frame_r, rfl⟩⟩
  exact ⟨_, E, inferInstance, inferInstance, inferInstance, σ.C, σ.p, σ.x, t₀, i₀, a, b, σ.change,
    σ.point, fibre₀, marks₀, ha, hb, rfl⟩

end SharpMordell
