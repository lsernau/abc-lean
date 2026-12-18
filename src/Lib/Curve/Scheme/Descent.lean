import Lib.Curve.Scheme.BaseChange
import Lib.Scheme.LimitPoint

/-!
# Descent of maps from a curve to a smaller field

This file provides two standard tools for descending a fibre of a family of curves from an algebraic
closure to a number field. Let `C` be a smooth proper curve over a field `F` of characteristic zero,
and `C'` its base change to an extension `k` of `F`.

First, a map from `C'` to a proper `ℚ`-scheme is defined over every intermediate field that contains
a certain finite subset of `k` (`IsBaseChange.exists_finset_forall_comp_eq`). Indeed, at the generic
point the map is given by finitely many rational functions, these involve finitely many constants,
and a rational map from a smooth curve to a proper scheme is a morphism. Second, a square of schemes
is cartesian if it becomes so after a faithfully flat, quasi-compact base change
(`isPullback_of_faithfullyFlat`). Both are used in `New.Curves.SharpMordell.Family.Descent`.
-/

open CategoryTheory AlgebraicGeometry Limits CommRingCat
open AlgebraicGeometry.Scheme (constants)

/-- **Being a fibre product descends.** Let `q : Y' ⟶ Y` be the base change along `s : Y ⟶ S` of a
faithfully flat, quasi-compact map `u : S' ⟶ S`, and let `i : Y ⟶ X` and `t : S ⟶ T` be any maps. If
`q ≫ i` makes `Y'` the base change of `π : X ⟶ T` along `u ≫ t`, then `i` makes `Y` the base change
of `π` along `t`. -/
theorem AlgebraicGeometry.isPullback_of_faithfullyFlat {Y' Y X S' S T : Scheme.{0}} {q : Y' ⟶ Y}
    {π : X ⟶ T} {u : S' ⟶ S} [Surjective u] [Flat u] [QuasiCompact u] {s s' i t}
    (left : IsPullback q s' s u) (outer : IsPullback (q ≫ i) s' π (u ≫ t)) :
    IsPullback i s π t := by
  -- The map `u` is a covering for the fpqc topology, in which schemes are sheaves. So it is enough
  -- that the square is cartesian after base change along `u`, which replaces `Y` by `Y'`.
  refine (Precoverage.ZeroHypercover.isPullback_of_forall_isPullback s i t π
    (.singleton u u.singleton_mem_fpqcPrecoverage) fun _ ↦ .flip ?_).flip
  simpa using! outer.isIso_comp left.isoPullback.inv

/-- **A point is defined over the field of its coordinates.** Let `Y` be a scheme locally of finite
type over `ℚ`, and `q` a point of `Y` with values in a field `L`. There is a finite set `s ⊆ L` such
that, for each embedding of a field `E` in `L` whose image contains `s`, the point `q` comes from a
point with values in `E`. -/
theorem AlgebraicGeometry.exists_finset_forall_lift_of_subset_range {Y : Scheme.{0}}
    (t : Y ⟶ Spec (.of ℚ)) [LocallyOfFiniteType t] {L : Type} [Field L] (q : Spec (.of L) ⟶ Y) :
    ∃ s : Finset L, ∀ {E : Type} [Field E] {e : E →+* L}, ↑s ⊆ Set.range e →
      ∃ p, Spec.map (ofHom e) ≫ p = q := by
  -- The point is given by a map `φ` from the ring of a chart. Take the images of its generators.
  classical
  obtain ⟨c, mem⟩ := Curve.exists_affineChart t (q (IsLocalRing.closedPoint L))
  obtain ⟨φ, rfl⟩ := exists_eq_specMap_comp c.ι q mem
  obtain ⟨s, generates⟩ := c.finiteType
  refine ⟨s.image φ, fun {E} _ e subset ↦ ?_⟩
  have defined (a) : φ a ∈ e.fieldRange := φ.apply_mem_of_mem_adjoin (generates.ge trivial)
    (fun r ↦ ⟨r, by simp [← RingHom.comp_apply]⟩)
    fun a ha ↦ subset (Finset.mem_image_of_mem _ ha)
  exact exists_specMap_comp_eq rfl e.injective defined

open SmoothCurve IntermediateField in
/-- **A map from a curve is defined over a finitely generated extension.** Let `p : C' ⟶ C` be the
base change of a curve from a field `F` of characteristic zero to an extension `k`, and `i` a map
from `C'` to a proper `ℚ`-scheme. There is a finite set `c ⊆ k` with the following property. If an
intermediate field `E` contains `c`, and `p` is a composite `C' ⟶ C₀ ⟶ C` of base changes with `C₀`
a curve over `E`, then `i` factors through `C' ⟶ C₀`. -/
theorem SmoothCurve.IsBaseChange.exists_finset_forall_comp_eq
    {F k : Type} [Field F] [CharZero F] [Field k] [Algebra F k] {C : SmoothCurve F}
    {C' : SmoothCurve k} {p : C'.X ⟶ C.X} (hp : IsBaseChange p) {X} (b : X ⟶ Spec (.of ℚ))
    [IsProper b] (i : C'.X ⟶ X) :
    ∃ c : Finset k, ∀ E : IntermediateField F k, (c : Set k) ⊆ E →
      ∀ {C₀ : SmoothCurve E} {q : C'.X ⟶ C₀.X} {p₀}, IsBaseChange q → IsBaseChange p₀ →
        q ≫ p₀ = p → ∃ i₀, q ≫ i₀ = i := by
  -- The image of the generic point is defined over each subfield that contains a finite set `s` of
  -- functions on `C'`. These are rational in the functions on `C` and in a finite set `c` of
  -- constants.
  obtain ⟨s, lift⟩ := exists_finset_forall_lift_of_subset_range b (C'.generic ≫ i)
  algebraize [hp.fieldMap]
  obtain ⟨c, generates⟩ : ∃ c : Finset k,
      adjoin C.field s ≤ ⨆ a ∈ c, C.field⟮algebraMap k C'.field a⟯ :=
    (adjoin_finset_isCompactElement s).exists_finset_of_le_iSup _ <| by
      simp [← adjoin_iUnion, hp.isConstantExtension.symm.adjoin_eq_top]
  use c
  rintro E subset C₀ q p₀ hq hp₀ rfl
  -- So they are functions on `C₀`, and the image of the generic point comes from a point `ξ` with
  -- values in the function field of `C₀`.
  let R : IntermediateField C.field C'.field := hq.fieldMap.fieldRange.toIntermediateField fun a ↦
    ⟨hp₀.fieldMap a, (hq.fieldMap_comp hp₀ a).symm⟩
  have constants (a) (ha : a ∈ c) : C.field⟮algebraMap k C'.field a⟯ ≤ R :=
    adjoin_simple_le_iff.2 ⟨_, hq.fieldMap_algebraMap ⟨a, subset ha⟩⟩
  obtain ⟨ξ, hξ : Spec.map (ofHom hq.fieldMap) ≫ ξ = C'.generic ≫ i⟩ :=
    lift (adjoin_le_iff.1 (generates.trans (iSup₂_le constants)))
  -- The point `ξ` lies on the base change of `X` to `E`, which is proper, so it extends to a map
  -- `g` from the smooth curve `C₀`.
  let β := Spec.algebraMap ℚ E
  have over_rat : ξ ≫ b = Spec.algebraMap E C₀.field ≫ β := hom_ext_spec_rat ..
  obtain ⟨g, hg, -⟩ := C₀.exists_generic_comp_eq (pullback.lift_snd _ _ over_rat)
  have := b.isSeparated_source
  exact ⟨g ≫ pullback.fst b β, C'.isModel.hom_ext_of_isSeparated <| by
    simp [← hξ, reassoc_of% hq.generic_comp, reassoc_of% hg]⟩
