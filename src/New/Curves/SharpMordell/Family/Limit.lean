import Lib.Curve.Extension.Isomorphism
import New.Curves.SharpMordell.Family.Fibre
import New.Curves.SharpMordell.PointedCurve.Defs

/-!
# Limits of the fibres of a family

This file proves Łoś's theorem for the fibres of a family of curves, the tool for the compactness
arguments of `Family.Complete` and `Family.WeilHeight`. Let `𝒰` be an ultrafilter, to which "almost
all" refers, and `K` the ultrapower of the algebraic closure `ℚ̄` of `ℚ`. An element of `K` is the
class of a sequence, whose members are its *terms*; likewise `ℚ̄`-points of a Noetherian scheme
have a `K`-point as their *limit* (`limitPoint`). Let `Φ` be a
family `X ⟶ T` of nodal curves with a divisor `Z` of marked points. Let `E i` be smooth fibres
(`Fibre`) over `ℚ̄`, and `D` the fibre over `K` above the limit of their base points. Points
of the `E i` have limits on `D`, and each point of `D` is such a limit. So pointed fibres
(`PointedFibre`) have a limit (`PointedFibre.exists_limit`) and are limits
(`PointedFibre.exists_terms`).

A *normal form* (`IsNormalForm`) of a curve with a chosen point, the *centre*, and marked points
imitates `y² = x³ + a x + b`: functions with poles only at the centre, whose equations and values
at the marks give a vector of coordinates. Main result (`PointedFibre.eventually_isNormalForm`):
the terms of the coordinates of a normal form of `D` are those of a normal form of almost all `E i`,
if centres and marks tend to those of `D`. Idea: the function field of `D` embeds in the
ultraproduct of those of the `E i`, and limits of points give limits of places. The result is known.

Reference: Łoś's theorem; cf. Schoutens, The Use of Ultraproducts in Commutative Algebra, 2010.
-/

open Filter Ultrafilter Ultraproduct PointedCurve Weierstrass

open Curve in
/-- **One plane equation determines the genus.** Let `z` be the normal form of some curve of genus
`g`, and let `q = baseOrder g`. On a pointed curve `D` let monic functions of the orders `q` and
`q - 1` satisfy the equation that `z` prescribes. Then `D` has the genus `g`, since the two curves
are isomorphic. -/
theorem PointedCurve.IsModuliPoint.isOfGenus {k L : Type} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] [IsFunctionField k L] {g n : ℕ} {z : WeierstrassCoord g n → k}
    (hz : IsModuliPoint z)
    {D : Pointed k L n} {t y f} (isMonic_fst : D.centre.IsMonic t (baseOrder g) y)
    (isMonic_snd : D.centre.IsMonic t (spaceRow g 0) f)
    (isRoot : IsRoot (z ∘ .coeff (spaceRow g 0)) y f) : D.IsOfGenus g := by
  obtain ⟨_, _, form⟩ := hz k (.id k)
  obtain ⟨_, iso, -⟩ := (form.pair 0).exists_algEquiv
    { form.pair 0 with deg_eq := D.deg_centre, isMonic_fst, isMonic_snd, isRoot }
  exact { form.toIsOfGenus with genus_eq := iso.genus_eq.trans form.genus_eq }

open SmoothCurve CategoryTheory AlgebraicGeometry CommRingCat
open IsLocalRing (closedPoint)
open AlgebraicGeometry.Scheme (localRing)

namespace SharpMordell.Fibre

variable {Φ : PointedFamily} {ι : Type} {𝒰 : Ultrafilter ι}
  {E : ι → Fibre Φ ℚ̄} {D : Fibre Φ (𝒰.Product fun _ ↦ ℚ̄)}
  {w w' : ∀ i, (E i).C.Point} {x x' : D.C.Point}
  {φ : D.C.field →ₐ[𝒰.Product fun _ ↦ ℚ̄] 𝒰.Product fun i ↦ (E i).C.field}

local notation "K" => 𝒰.Product fun _ ↦ ℚ̄
local notation "L" => 𝒰.Product fun i ↦ SmoothCurve.field (C (E i))

/-! ### Limits of points

For a smooth fibre `D`, the curve is `D.C` and its map to `X` is `D.toFamily`; the divisor `Z` is
the range of `Φ.z`. As points of `X`, a rational point `p` of the curve is `D.image p` and the
generic point is `D.generic`; `D.difference p f` is the function `f - f(p)` on the curve. Below,
`x`, `x'` and `w i` are rational points, and `x.centre` is the closed point of the scheme below
`x`. -/

variable (w x) in
/-- The points `w i` of the fibres `E i` tend to the point `x` of the fibre `D` over the ultrapower:
in the total space, `x` is the limit of the `w i`. -/
def Tendsto : Prop := D.image x = limitPoint 𝒰 fun i ↦ (E i).image (w i)

namespace Tendsto

variable (h : Tendsto w x)
include h

/-- Two limits are equal if and only if almost all terms are. -/
theorem eq_iff (h' : Tendsto w' x') : x = x' ↔ ∀ᶠ i in 𝒰, w i = w' i := by
  rw [← D.image_inj, h, h', limitPoint_eq_iff (Φ.π ≫ Φ.b)]
  simp only [image_inj]

/-- Two limits are distinct if and only if almost all terms are. -/
theorem ne_iff (h' : Tendsto w' x') : x ≠ x' ↔ ∀ᶠ i in 𝒰, w i ≠ w' i :=
  (h.eq_iff h').not.trans Ultrafilter.eventually_not.symm

omit h in
/-- Finitely many limits are distinct if and only if their terms are, at almost all indices. -/
theorem injective_iff {J} [Finite J] {v : J → ∀ i, (E i).C.Point} {y : J → D.C.Point}
    (h : ∀ j, Tendsto (v j) (y j)) : y.Injective ↔ ∀ᶠ i in 𝒰, (v · i).Injective := by
  simp only [Function.Injective, (h _).eq_iff (h _), eventually_all, eventually_imp,
    eventually_const]

/-- The limit lies in an open set if and only if almost all terms do. -/
theorem mem_iff (V : Φ.X.Opens) :
    D.toFamily x.centre ∈ V ↔ ∀ᶠ i in 𝒰, (E i).toFamily (w i).centre ∈ V :=
  congr($h (closedPoint _) ∈ V).to_iff.trans limitPoint_mem_iff

/-- The point of `T` below `D` is the limit of the points of `T` below the `E i`. -/
theorem base_eq : D.base = limitPoint 𝒰 fun i ↦ (E i).base := by
  simp only [← D.image_comp x, ← (E _).image_comp (w _), show D.image x = _ from h, limitPoint_comp]

end Tendsto

/-! ### The fibre over a limit

Now let the point of `T` below `D` be the limit of the points below the `E i`. -/

section Base

variable (base_eq : D.base = limitPoint 𝒰 fun i ↦ (E i).base)
include base_eq

/-- Points of the fibres `E i` have a limit on `D`. -/
theorem exists_limit (w : ∀ i, (E i).C.Point) : ∃ x : D.C.Point, Tendsto w x :=
  D.exists_image_eq (by simp only [← limitPoint_comp, image_comp, base_eq])

/-- Each point of `D` is a limit of points of the fibres `E i`. -/
theorem exists_terms (x : D.C.Point) : ∃ w : ∀ i, (E i).C.Point, Tendsto w x := by
  -- It is a limit of points `p i` of `X`, almost all of which lie on `E i`.
  obtain ⟨p, hp⟩ := exists_limitPoint_eq (Φ.π ≫ Φ.b) (D.image x)
  have above : ∀ᶠ i in 𝒰, p i ≫ Φ.π = (E i).base := by
    rw [← limitPoint_eq_iff Φ.b, limitPoint_comp, hp, image_comp, base_eq]
  obtain ⟨w, hw⟩ := skolem.1 (above.mono fun i ↦ (E i).exists_image_eq)
  exact ⟨w, by rwa [Tendsto, ← hp, eq_comm, limitPoint_eq_iff (Φ.π ≫ Φ.b)]⟩

/-- **The marks pass between a limit and its terms.** Let the points `y j` of the fibre `D` over the
ultrapower be the limits (`Tendsto`) of points `v j i` of the fibres `E i`. Then the divisor `Z` of
the family meets `D` exactly in the `y j` if and only if it meets almost all `E i` exactly in the
`v j i`. -/
theorem preimage_eq_iff {n} {v : Fin n → ∀ i, (E i).C.Point} {y : Fin n → D.C.Point}
    (marks : ∀ j, Tendsto (v j) (y j)) :
    D.toFamily ⁻¹' Set.range Φ.z = Set.range (fun j ↦ (y j).centre) ↔
      ∀ᶠ i in 𝒰, (E i).toFamily ⁻¹' Set.range Φ.z = Set.range fun j ↦ (v j i).centre := by
  -- Both sides say that each rational point lies on the closed set `Z` just when it is a mark.
  let Z := Set.range Φ.z
  have closed : IsClosed (Set.range Φ.z) := Φ.z.isClosedEmbedding.isClosed_range
  simp only [eq_range_centre_iff (closed.preimage (Scheme.Hom.continuous _))]
  simp only [Set.ext_iff, eventually_forall_iff_forall_pi_eventually]
  change (∀ x : D.C.Point, D.toFamily x.centre ∈ Z ↔ ∃ j, y j = x) ↔
    ∀ w : ∀ i, (E i).C.Point, ∀ᶠ i in 𝒰, (E i).toFamily (w i).centre ∈ Z ↔ ∃ j, v j i = w i
  -- A limit lies on `Z`, or is a mark, if and only if almost all terms do. For an ultrafilter
  -- "almost all" commutes with the connectives.
  have on_Z {w x} (h : Tendsto w x) :
      D.toFamily x.centre ∈ Z ↔ ∀ᶠ i in 𝒰, (E i).toFamily (w i).centre ∈ Z :=
    congr($h (closedPoint _) ∈ Z).to_iff.trans (limitPoint_mem_iff_of_isClosed closed)
  have transfer {w x} (h : Tendsto w x) : (D.toFamily x.centre ∈ Z ↔ ∃ j, y j = x) ↔
      ∀ᶠ i in 𝒰, (E i).toFamily (w i).centre ∈ Z ↔ ∃ j, v j i = w i := by
    simp only [on_Z h, (marks _).eq_iff h, iff_def (b := ∃ _, _), eventually_and, eventually_imp,
      Ultrafilter.eventually_exists_iff]
  refine ⟨fun on_limit w ↦ ?_, fun on_terms x ↦ ?_⟩
  · -- Each family of points has a limit.
    obtain ⟨x, h⟩ := exists_limit base_eq w
    exact (transfer h).1 (on_limit x)
  · -- Each point is a limit.
    obtain ⟨w, h⟩ := exists_terms base_eq x
    exact (transfer h).2 (on_terms w)

/-- The function field of `D` has a `K`-embedding `φ` in the ultraproduct `L` of those of the `E i`,
which takes the restriction to `D` of each rational function on `X` to the class of its restrictions
to the `E i`. -/
theorem exists_algHom : ∃ φ : D.C.field →ₐ[K] L,
    ∀ f, φ (evalAt D.generic f) = 𝒰.classOf fun i ↦ evalAt (E i).generic f := by
  -- The limit of the generic points of the `E i` is an `L`-point `r` of `D`.
  obtain ⟨r, r_comp, r_hom⟩ := D.isPullback.exists_lift (limitPoint 𝒰 fun i ↦ (E i).generic)
    (Spec.algebraMap K L)
    (by simp only [← limitPoint_comp, generic_comp, limitPoint_map, base_eq])
  obtain ⟨q, rfl⟩ | ⟨φ, rfl⟩ := exists_point_or_exists_algHom r_hom
  · -- If it were a rational point, a limit of points `p i`, some generic point would be `p i`.
    obtain ⟨p, limit : q.1 ≫ _ = _⟩ := exists_terms base_eq q
    have terms : ∀ᶠ i in 𝒰, Spec.algebraMap ℚ̄ _ ≫ (E i).image (p i) = (E i).generic := by
      rw [← limitPoint_eq_iff (Φ.π ≫ Φ.b), limitPoint_map, ← limit,
        ← r_comp, Category.assoc]
    obtain ⟨i, eq⟩ := terms.exists
    -- Then each `f - f(p i)` would vanish on `E i`.
    obtain ⟨f, -, ne⟩ := (E i).exists_difference_ne_zero (p i)
    exact absurd (by rw [difference, ← eq, evalAt_specMap_comp, sub_self]) ne
  · -- So it is the generic point of `D`, read in `L` by an embedding `φ`.
    exact ⟨φ, fun f ↦ by
      rw [← evalAt_limitPoint, ← r_comp, Category.assoc, evalAt_specMap_comp]
      rfl⟩

end Base

/-- The fibre over a limit of points of `T` is smooth if and only if the fibres over almost all
terms are, since the smooth fibres lie over an open set. -/
theorem exists_base_eq_limitPoint_iff {t : ι → (Spec (.of ℚ̄) ⟶ Φ.T)} :
    (∃ D : Fibre Φ K, D.base = limitPoint 𝒰 t) ↔ ∀ᶠ i in 𝒰, ∃ E : Fibre Φ ℚ̄, E.base = t i := by
  obtain ⟨V, hV⟩ := exists_opens_mem_iff Φ
  simpa only [← hV] using limitPoint_mem_iff

variable (𝒰) in
/-- **Pointed fibres have a limit.** The limits of the centres and the marks of pointed fibres `E i`
over `ℚ̄` are the centre and the marks of a pointed fibre over the ultrapower. -/
theorem _root_.SharpMordell.PointedFibre.exists_limit {n} (E : ι → PointedFibre Φ ℚ̄ n) :
    ∃ D : PointedFibre Φ K n,
      Tendsto (fun i ↦ (E i).x) D.x ∧ ∀ j, Tendsto (fun i ↦ (E i).y j) (D.y j) := by
  obtain ⟨D, base_eq⟩ :=
    (exists_base_eq_limitPoint_iff (𝒰 := 𝒰)).2 (.of_forall fun i ↦ ⟨(E i).toFibre, rfl⟩)
  choose limit tendsto using Fibre.exists_limit base_eq
  exact ⟨{ D with
    x := limit fun i ↦ (E i).x
    y j := limit fun i ↦ (E i).y j
    preimage_eq := (preimage_eq_iff base_eq fun _ ↦ tendsto _).2 (.of_forall (E · |>.preimage_eq))
    ne j := ((tendsto _).ne_iff (tendsto _)).2 (.of_forall fun i ↦ (E i).ne j)
    injective := (Tendsto.injective_iff fun _ ↦ tendsto _).2 (.of_forall (E · |>.injective)) },
    tendsto _, fun _ ↦ tendsto _⟩

/-- **Pointed fibres are limits.** Let `D` be a pointed fibre with `n` marks over the ultrapower `K`
of `ℚ̄`. Then there are pointed fibres `E i` over `ℚ̄` whose centres and marks have the centre and
the marks of `D` as their limits along `𝒰` (`Tendsto`). This is the converse of
`PointedFibre.exists_limit`. -/
theorem _root_.SharpMordell.PointedFibre.exists_terms {n} (D : PointedFibre Φ K n) :
    ∃ E : ι → PointedFibre Φ ℚ̄ n,
      Tendsto (fun i ↦ (E i).x) D.x ∧ ∀ j, Tendsto (fun i ↦ (E i).y j) (D.y j) := by
  -- The fibre lies above a limit of base points of fibres `E i`, and its points `p` have terms
  -- `w p`.
  obtain ⟨t, ht⟩ := exists_limitPoint_eq Φ.b D.base
  obtain ⟨E, above⟩ := (exists_base_eq_limitPoint_iff.1 ⟨_, ht.symm⟩).choice
  have base_eq : D.base = limitPoint 𝒰 fun i ↦ (E i).base := by
    rwa [← ht, eq_comm, limitPoint_eq_iff Φ.b]
  choose w tendsto using Fibre.exists_terms base_eq
  -- The terms of the centre and the marks make almost all `E i` pointed fibres.
  have ne (j) : ∀ᶠ i in 𝒰, w (D.y j) i ≠ w D.x i := ((tendsto _).ne_iff (tendsto _)).1 (D.ne j)
  have distinct : ∀ᶠ i in 𝒰, (fun j ↦ w (D.y j) i).Injective :=
    (Tendsto.injective_iff fun _ ↦ tendsto _).1 D.injective
  have pointed : ∀ᶠ i in 𝒰, ∃ E' : PointedFibre Φ ℚ̄ n,
      (E i).image (w D.x i) = E'.image E'.x ∧
        ∀ j, (E i).image (w (D.y j) i) = E'.image (E'.y j) := by
    filter_upwards [(preimage_eq_iff base_eq fun _ ↦ tendsto _).1 D.preimage_eq,
      eventually_all.2 ne, distinct] with i marks ne distinct
    exact ⟨⟨E i, _, _, marks, ne, distinct⟩, rfl, fun _ ↦ rfl⟩
  -- Replace the other `E i` by any pointed fibres. This does not change the limits.
  obtain ⟨E', same⟩ := pointed.choice
  refine ⟨E', ?_, fun j ↦ ?_⟩ <;> rw [Tendsto, tendsto, limitPoint_eq_iff (Φ.π ≫ Φ.b)]
  · exact same.mono fun _ ↦ (·.1)
  · exact same.mono fun _ ↦ (·.2 j)

/-! ### Limits of places -/

namespace Tendsto

variable (h : Tendsto w x)
include h

variable (generic : ∀ f, φ (evalAt D.generic f) = 𝒰.classOf fun i ↦ evalAt (E i).generic f)
include generic

/-- Let `w i` tend to `x`, and let `φ` embed the function field of `D` in the ultraproduct of those
of the `E i` as in `exists_algHom`. For a rational function `f` on `X`, `φ` maps the restriction of
`f - f(x)` to `D` to the class of the restrictions of `f - f(w i)` to the `E i`. These functions
determine the place of `x` and give uniformisers there. -/
theorem map_difference (f) : φ (D.difference x f) = 𝒰.classOf fun i ↦ (E i).difference (w i) f := by
  -- The hypothesis on `φ` gives the image of `f`. The value `f(x)` is taken at a limit point.
  have constant : evalAt (D.image x) f = 𝒰.classOf fun i ↦ evalAt ((E i).image (w i)) f := by
    rw [h, evalAt_limitPoint]
  rw [difference, map_sub, φ.commutes, generic, constant]
  rfl

/-- **A limit of points is a limit of places.** Let the points `w i` of the fibres `E i` tend to the
point `x` of the fibre `D`, and let `φ` embed the function field of `D` in the ultraproduct of those
of the `E i` as in `exists_algHom`. Then an inequality between two functions at the place of `x`
holds if and only if it holds for almost all their terms at the places of the `w i`. -/
theorem valuation_le_iff {f g b c} (hb : φ f = 𝒰.classOf b) (hc : φ g = 𝒰.classOf c) :
    x.place.1 f ≤ x.place.1 g ↔ ∀ᶠ i in 𝒰, (w i).place.1 (b i) ≤ (w i).place.1 (c i) := by
  -- For the limit `V` of the valuations at the `w i` the claim is Łoś's theorem. So it is enough
  -- that `V` restricts to the place of `x`.
  let V := (𝒰.ultraproductSubring fun i ↦ (w i).place.ring).valuation
  have le_iff (b c) :
      V (𝒰.classOf b) ≤ V (𝒰.classOf c) ↔ ∀ᶠ i in 𝒰, (w i).place.1 (b i) ≤ (w i).place.1 (c i) :=
    valuation_classOf_le_iff fun i ↦ (w i).place.1
  have lt_one_iff (b) : V (𝒰.classOf b) < 1 ↔ ∀ᶠ i in 𝒰, (w i).place.1 (b i) < 1 := by
    simpa [← Ultrafilter.eventually_not] using (le_iff 1 b).not
  -- The constants are integral, as their terms are.
  have constants (c) : V (φ (algebraMap K _ (𝒰.classOf c))) ≤ 1 := by
    simpa using! le_iff (fun i ↦ algebraMap ℚ̄ _ (c i)) 1
  -- Each `f - f(x)` vanishes, as its terms do at the `w i`.
  have vanishes (f) (hf : f ∈ localRing (D.toFamily x.centre)) : V (φ (D.difference x f)) < 1 := by
    rw [h.map_difference generic, lt_one_iff]
    filter_upwards [(h.mem_iff ⟨_, isOpen_setOf_mem_localRing f⟩).1 hf] with i regular
    exact Curve.mem_fibre.1 ((w i).mem_fibre_pullback regular)
  rw [← le_iff, ← hb, ← hc]
  exact D.isEquiv_of_forall_valuation_difference_lt_one (v := V.comap φ.toRingHom)
    ((classOf_surjective 𝒰).forall.2 constants) vanishes f g

/-- **Uniformisers pass to the terms.** Let `φ t` be the class of the family `a i`. If `t` is a
uniformiser at the limit `x`, then almost all `a i` are uniformisers at `w i`. -/
theorem ord_eq_one {t a} (ha : φ t = 𝒰.classOf a) (ht : x.place.ord t = 1) :
    ∀ᶠ i in 𝒰, (w i).place.ord (a i) = 1 := by
  -- A section `s` of a chart gives a uniformiser `s - s(x)` whose terms are uniformisers. It has
  -- the same size as `t`, so its terms have the same size as those of `t`.
  obtain ⟨U, s, hs⟩ := D.exists_chart_mem_basicOpen x.centre
  have terms := h.map_difference generic (U.germ s)
  have same : x.place.1 t = x.place.1 (D.difference x (U.germ s)) := by
    simp [x.place.valuation_eq_exp_neg_one_of_ord_eq_one, ht, D.ord_sub_eq_one hs]
  filter_upwards [(h.mem_iff _).1 hs, (h.valuation_le_iff generic ha terms).1 same.le,
    (h.valuation_le_iff generic terms ha).1 same.ge] with i hs le ge
  exact ((w i).place.1.ord_congr (le.antisymm ge)).trans ((E i).ord_sub_eq_one hs)

/-- **Values pass to the terms.** Let `φ f` be the class of the family `b i`. If `f` has the class
of the family `c i` as its value at the limit `x`, then almost all `b i` have the value `c i` at
`w i`. -/
theorem mem_fibre {f b c} (hb : φ f = 𝒰.classOf b)
    (mem : x.place ∈ Curve.fibre K f (𝒰.classOf c)) :
    ∀ᶠ i in 𝒰, (w i).place ∈ Curve.fibre ℚ̄ (b i) (c i) := by
  have terms : φ (f - algebraMap K _ (𝒰.classOf c)) =
      𝒰.classOf (b - fun i ↦ algebraMap _ _ (c i)) := by simp [hb]
  -- The valuation of `f - c` is not at least that of `1`, and neither are those of most terms.
  have not_le : ¬ x.place.1 1 ≤ x.place.1 (f - algebraMap K _ (𝒰.classOf c)) := by
    simpa using Curve.mem_fibre.1 mem
  rw [h.valuation_le_iff generic (b := 1) (map_one φ) terms, ← Ultrafilter.eventually_not] at not_le
  exact not_le.mono fun i hi ↦ Curve.mem_fibre.2 (by simpa using hi)

/-- **The shape of a pole passes to the terms.** Let `φ t` and `φ f` be the classes of the families
`a i` and `b i`. Let `f` be *monic* at the limit `x` of the `w i`: it is `t ^ (-l) + ⋯` at `x` and
has no other pole. Then almost all `b i` are `(a i) ^ (-l) + ⋯` at `w i` and have no other pole. -/
theorem isMonic {t f a b l} (ha : φ t = 𝒰.classOf a) (hb : φ f = 𝒰.classOf b)
    (monic : x.place.IsMonic t l f) : ∀ᶠ i in 𝒰, (w i).place.IsMonic (a i) l (b i) := by
  -- Other poles `p i` would have a limit `q`, which would be another pole of `f`.
  have regular : ∀ᶠ i in 𝒰, ∀ p ≠ w i, p.place.1 (b i) ≤ 1 := by
    refine eventually_forall_iff_forall_pi_eventually.2 fun p ↦ eventually_imp.2 fun differ ↦ ?_
    obtain ⟨q, limit : Tendsto p q⟩ := exists_limit h.base_eq p
    have ne : q.place ≠ x.place := Point.place_injective.ne ((limit.ne_iff h).2 differ)
    simpa [monic.regular _ ne] using limit.valuation_le_iff generic (g := 1) (c := 1) hb (by simp)
  -- The order of `t` and the value `1` of `f t ^ l` pass to the terms.
  have product : φ (f * t ^ l) = 𝒰.classOf (b * a ^ l) := by simp [ha, hb]
  filter_upwards [h.ord_eq_one generic ha monic.ord_eq, regular,
    h.mem_fibre generic (c := 1) product (by simpa using monic.leading)] with i one regular leading
  exact ⟨one, place_surjective.forall.2 fun p ne ↦ regular p (mt (congrArg _) ne), leading⟩

omit generic in
/-- Let points `w i` of the fibres `E i` tend to a point `x` of `D`. If the curve `D` has genus
zero, so do almost all `E i`. -/
theorem genus_eq_zero (line : Curve.genus K D.C.field = 0) :
    ∀ᶠ i in 𝒰, Curve.genus ℚ̄ (E i).C.field = 0 := by
  -- A function with one simple pole at `x` passes to the terms.
  have pole : 1 ∈ x.place.poleOrders := x.place.mem_poleOrders_of_le x.deg_place (by omega)
  obtain ⟨u, monic⟩ : ∃ u, x.place.IsMonic x.place.uniformizer 1 u :=
    x.place.exists_isMonic x.deg_place x.place.ord_uniformizer pole
  -- Let `r a` be terms of the function `a`.
  obtain ⟨φ, generic⟩ := exists_algHom h.base_eq
  choose r hr using fun a ↦ classOf_surjective 𝒰 (φ a)
  have terms : ∀ᶠ i in 𝒰, (w i).place.IsMonic (r x.place.uniformizer i) 1 (r u i) :=
    h.isMonic generic (hr _).symm (hr u).symm monic
  exact terms.mono fun i term ↦
    (w i).place.genus_eq_zero_of_one_mem_poleOrders (w i).deg_place term.mem_poleOrders

end Tendsto

/-- **Łoś's theorem for fibres.** Let `D` be a pointed fibre over the ultrapower `K` of `ℚ̄`, whose
centre and marks are the limits (`Tendsto`) of those of pointed fibres `E i` over `ℚ̄`. Take a
normal Weierstrass form of `D` (`IsNormalForm`), and let the sequences `z` represent its coordinates
in `K`. Then for almost all `i` the terms `z · i` are the coordinates of a normal form of `E i`. -/
theorem _root_.SharpMordell.PointedFibre.eventually_isNormalForm {n} {D : PointedFibre Φ K n}
    {E : ι → PointedFibre Φ ℚ̄ n} (centre : Tendsto (fun i ↦ (E i).x) D.x)
    (marks : ∀ j, Tendsto (fun i ↦ (E i).y j) (D.y j)) {g t} {z : WeierstrassCoord g n → ι → ℚ̄}
    (normal : D.pointed.IsNormalForm t (𝒰.classOf ∘ z)) :
    ∀ᶠ i in 𝒰, ∃ t', (E i).pointed.IsNormalForm t' (z · i) := by
  -- Let `r a` be terms of the function `a`. The members of the form have monic terms, which
  -- satisfy the terms of their equations and have the terms of their values. Zero has zero terms.
  obtain ⟨f, form⟩ := normal.exists_form
  obtain ⟨φ, generic⟩ := exists_algHom centre.base_eq
  choose r hr using fun a ↦ classOf_surjective 𝒰 (φ a)
  let Γ := D.x.place.poleOrders
  have monic (l : Set.Ioc 0 (baseOrder g)) (pole : l.1 ∈ Γ) :
      ∀ᶠ i in 𝒰, (E i).x.place.IsMonic (r t i) l (r (f l) i) :=
    centre.isMonic generic (hr t).symm (hr _).symm (form.monic l l.2 pole)
  have root (l : equationOrders g) (pole : l.1 ∈ Γ) :
      ∀ᶠ i in 𝒰, IsRoot ((z · i) ∘ .coeff l) (r (f (baseOrder g)) i) (r (f l) i) := by
    -- The equation is polynomial, and sums and products of classes are formed term by term.
    have image : IsRoot ((𝒰.classOf ∘ z) ∘ .coeff l) (φ (f (baseOrder g))) (φ (f l)) :=
      (form.isRoot l pole).algHom φ
    simpa [IsRoot, Term.monomial, Algebra.smul_def, ← hr, ← map_mul, ← map_pow, ← map_sum,
      ← map_add, classOf_eq_iff] using image
  have value (l : Set.Ioc 0 (baseOrder g)) (j) (pole : l.1 ∈ Γ) :
      ∀ᶠ i in 𝒰, ((E i).y j).place ∈ Curve.fibre ℚ̄ (r (f l) i) (z (.value l j) i) :=
    (marks j).mem_fibre generic (hr _).symm (form.mem_fibre l j pole)
  have zero (p) (eq : 𝒰.classOf (z p) = 0) : ∀ᶠ i in 𝒰, z p i = 0 := classOf_eq_iff.1 eq
  -- The class of the `z i` is the coordinate vector of a normal form, so almost all `z i` are.
  have point : ∀ᶠ i in 𝒰, IsModuliPoint (z · i) := classOf_mem_forms_iff.1 normal.isModuliPoint
  -- These are finitely many conditions. Fix an `i` at which all hold.
  simp only [← eventually_all] at monic root value zero
  filter_upwards [monic, root, value, zero, point] with i monic_i root_i value_i zero_i point_i
  let D' := (E i).pointed
  have monic' : ∀ l ∈ Set.Ioc 0 (baseOrder g), l ∈ Γ → D'.centre.IsMonic (r t i) l (r (f l) i) :=
    Subtype.forall.1 monic_i
  -- The pointed curve `D'` of `E i` has the genus `g`, by the plane equation between the functions
  -- of the orders `q` and `q - 1`.
  have high (m : Fin 3) : baseOrder g - m ∈ Γ := normal.baseOrder_sub_mem_poleOrders m
  have genus : D'.IsOfGenus g :=
    point_i.isOfGenus (monic' _ baseOrder_mem_Ioc (high 0))
      (monic' _ (Set.Ioo_subset_Ioc_self (spaceRow g 0).2) (high 1)) (root_i _ (high 1))
  -- The pole orders of `D` are pole orders of `D'`, and both have `g` gaps. So the terms are a form
  -- of `D'`, and the coordinates that have to vanish are the same as for `D`.
  have gaps : D'.centre.poleOrders = Γ :=
    normal.poleOrders_eq genus fun l hl pole ↦ (monic' l hl pole).mem_poleOrders
  have form' : D'.IsWeierstrassForm (r t i) (fun l ↦ r (f l) i) (z · i) :=
    { genus with
      monic := gaps ▸ monic'
      isRoot := gaps ▸ root_i
      mem_fibre := gaps ▸ value_i
      eq_zero := gaps ▸ fun p gap ↦ zero_i p (form.eq_zero p gap) }
  exact ⟨r t i, normal.of_isWeierstrassForm form' gaps zero_i⟩

end SharpMordell.Fibre
