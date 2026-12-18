import Lib.Chevalley.Hodge.Displacement
import Lib.Chevalley.Hodge.DirectFactor
import New.Period.IntegralModel.Frobenius.ExtremalNeighbour

/-!
# The canonical quotient at the generic point modulo `p`

This file shows that the generic point of the special fibre is ordinary: exactly one branch of the
Hecke correspondence `μ(p)` has the Jacobian of a lift of Frobenius there, as an ordinary elliptic
curve has one canonical subgroup.
`T` is the tower of congruence covers of a Shimura variety of dimension `N`, with coordinates of
weight `k` and Hodge cocharacter `μ`, and `p` is a split prime of good reduction.
Symmetries (Hecke maps times deck maps) act on the vertices `G(ℚ_p) / G(ℤ_p)`, with base vertex `o`.
At a point, `|x|` is the largest valuation of a coordinate of the translate at the vertex `x`. At
an integral point a vertex `z = g o` and a neighbour `x = g μ(p)⁻¹ o` are *parent* and *child* if
`|z| = |p| ^ (N k) |x|`, the Jacobian of a lift of Frobenius (`IsExtremalNeighbour`). A *Gauss
point* reduces to the generic point modulo `p`. A symmetry is *integral away from `p`* if at each
other prime it is integral and `1` modulo the lowest level (`integralAwayGroup`).

Bounds at the Gauss points with a given child hold at all points with that child
(`IsExtremalNeighbour.maximum_principle`). The base point of the domain, a special point, has a
child, so a Gauss point `ξ` has one. That child is again a Gauss point, so it is conjugate to `ξ`:
some symmetry keeps the valuation at `ξ` and moves `o` to a parent (an *extremal isometry*,
`exists_isExtremalIsometry_of_isGaussPlace`). By a count the conjugates of the child under inertia
fill a big cell (`bigCell`), an affine space of `p ^ N` neighbours, and the cell determines the
parent (`HasParent.unique`). Hence bounds also pass to all points with a given parent
(`IsExtremalNeighbour.isDivisibleAt_of_parent`). Read in `HasseForm`, `Differential`, `Congruence`
and `Ordinary`.

Reference: Madapusi, Youcis, On canonicity for integral models of Shimura varieties with
hyperspecial level, 2026, Rem 7.4.4, Thm 7.4.5(1), proof of Lemma 7.4.10; Bakker, Shankar,
Tsimerman, arXiv 2405.12392, 2024, Thm 1.5.
-/

open Matrix MulAction

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {Ω : Type} [Field Ω] {O : ValuationSubring Ω}
  {ξ : T.Point Ω} {κ β : T.Symmetry}

variable (T p) in
open Pointwise in
/-- The **isometries** of a place `V` of the function field: the symmetries that are integral away
from `p` and keep `V`. At a Gauss place they preserve the valuation and the relation of parent and
child. -/
abbrev isometryGroup (V : ValuationSubring T.FunctionField) : Subgroup T.Symmetry :=
  T.integralAwayGroup p ⊓ MulAction.stabilizer T.Symmetry (V : Set T.FunctionField)

theorem placeInertia_le_isometryGroup {V} : T.placeInertia V ≤ T.isometryGroup p V :=
  inf_le_inf deckGroup_le_integralAwayGroup V.inertia_le_stabilizer

namespace SplitPrime

open CongruenceTower.SplitFrame

variable [T.GoodReduction v] (e : T.SplitPrime v) {x y z z' : e.Vertex p}

/-- Let `ψ` be integral away from `p`, and let the deck map `κ` fix the vertex `ψ o`. Then `ψ⁻¹ κ ψ`
is integral and `1` modulo the lowest level at all primes, so again a deck map. -/
theorem conj_mem_deckGroup {ψ} (hκ : κ ∈ T.deckGroup)
    (hψ : ψ ∈ T.integralAwayGroup p) (fixes : κ • ψ • e.baseVertex = ψ • e.baseVertex) :
    ψ⁻¹ * κ * ψ ∈ T.deckGroup := by
  rw [mul_assoc]
  exact e.inv_mul_mem_deckGroup hψ
    (mul_mem (deckGroup_le_integralAwayGroup hκ) hψ) (by rwa [mul_smul])

variable {e} in
/-- Let `β` be integral away from `p`. If `β o` is a parent of `o` at the point `ξ`, then `β⁻¹ o` is
a child of `o` at `ξ β`. -/
theorem IsExtremalNeighbour.child_translate
    (parent : e.IsExtremalNeighbour O ξ (β • e.baseVertex) e.baseVertex)
    (hβ : β ∈ T.integralAwayGroup p) :
    e.IsExtremalNeighbour O (ξ.translate β) e.baseVertex (β⁻¹ • e.baseVertex) :=
  (translate_iff hβ).2 (by simpa)

/-! ### Gauss points -/

variable {O : ValuationSubring T.FunctionField} {J : T.WronskianChart}

/-- The valuation ring `O` of the function field is a Gauss place (it lies over the generic point
modulo `p`) at which the vertex `z` is the parent of the base vertex `o`: at the generic point
the Hecke map from `o` to `z` has the Jacobian of a lift of Frobenius. For modular curves: `O` lies
over the component of `X₀(p)` modulo `p` on which `z` is the quotient by the canonical subgroup. -/
structure HasParent (O : ValuationSubring T.FunctionField) (z : e.Vertex p) : Prop where
  /-- The place lies over the generic point modulo `p`. -/
  isGauss : T.IsGaussPlace v O
  /-- The vertex is a parent of `o` at the generic point of each chart. -/
  onChart (J : T.WronskianChart) : e.IsExtremalNeighbour O J.ξ z e.baseVertex

variable {e} in
/-- One chart is enough, as the generic points of the charts are multiples of each other. -/
theorem HasParent.of_chart (chart : T.IsGaussPlace v O)
    (parent : e.IsExtremalNeighbour O J.ξ z e.baseVertex) : e.HasParent O z :=
  ⟨chart, fun I ↦ (IsExtremalNeighbour.comap_iff (f := .id _) (I.isMultiple_ξ J)).2 parent⟩

variable {e} in
/-- The parent lies above `o`. -/
theorem HasParent.mem_neighborsBelow (parent : e.HasParent O z) :
    e.baseVertex ∈ e.neighborsBelow z :=
  (parent.onChart (Classical.arbitrary _)).mem_neighborsBelow

/-- An **extremal isometry** of a Gauss place `O`: a symmetry `β`, integral away from `p`, that
keeps `O` and moves the base vertex `o` to its parent, so that each `βⁱ⁺¹ o` is a parent of `βⁱ o`.
The model is a Frobenius element. -/
structure IsExtremalIsometry (O : ValuationSubring T.FunctionField) (β : T.Symmetry) : Prop
    extends e.HasParent O (β • e.baseVertex) where
  /-- The symmetry keeps the place and is integral away from `p`. -/
  mem_isometryGroup : β ∈ T.isometryGroup p O

variable {e} in
/-- Let `κ` be integral away from `p`. Then `z` is a parent of `x` at the place `κ⁻¹ O` if and only
if `κ z` is one of `κ x` at `O`. -/
theorem IsExtremalNeighbour.comap_smul_iff (hκ : κ ∈ T.integralAwayGroup p) :
    e.IsExtremalNeighbour (O.comap (MulSemiringAction.toRingHom _ _ κ)) J.ξ z x ↔
      e.IsExtremalNeighbour O J.ξ (κ • z) (κ • x) :=
  (comap_iff (J.isMarking_ξ κ)).trans (translate_iff hκ)

variable {e} in
/-- An isometry of a place maps a parent and its child to a parent and its child. -/
theorem IsExtremalNeighbour.smul_of_mem_isometryGroup (h : e.IsExtremalNeighbour O J.ξ z x)
    (hκ : κ ∈ T.isometryGroup p O) : e.IsExtremalNeighbour O J.ξ (κ • z) (κ • x) := by
  have same : O.comap (MulSemiringAction.toRingHom _ _ κ) = O :=
    SetLike.ext (MulAction.mem_stabilizer_set.1 hκ.2)
  rw [← same] at h
  exact (comap_smul_iff hκ.1).1 h

variable {e} (J) in
/-- For an extremal isometry `β` of a Gauss place, `β⁻¹ o` is a child of `o`. -/
theorem IsExtremalIsometry.child (h : e.IsExtremalIsometry O β) :
    e.IsExtremalNeighbour O J.ξ e.baseVertex (β⁻¹ • e.baseVertex) := by
  simpa using (h.onChart J).smul_of_mem_isometryGroup (inv_mem h.mem_isometryGroup)

variable {e} in
/-- An extremal isometry of a Gauss place multiplies the size of each form of degree `j` by
`|p| ^ (N k j)`, for `N` the dimension and `k` the weight. -/
theorem IsExtremalIsometry.valuation_apply_smul (h : e.IsExtremalIsometry O β) {j F}
    (hF : IsHomogeneous j F) :
    O.valuation (J.ξ (β • F)) = O.valuation p ^ (D.dim * T.weight * j) * O.valuation (J.ξ F) := by
  -- The point `ξ β` is a multiple `c` of the image of `ξ` under the isometry `β`.
  have chart := h.isGauss
  obtain ⟨away, keeps⟩ := h.mem_isometryGroup
  obtain ⟨c, -, scale⟩ := (J.isMarking_ξ β).symm
  have size {j F} (hF : IsHomogeneous j F) :
      O.valuation (J.ξ (β • F)) = O.valuation c ^ j * O.valuation (J.ξ F) := by
    simpa [chart.valuation_smul keeps] using congr(O.valuation $(scale j F hF))
  -- So the norm of the parent `β o` is `|c|`.
  have norm : J.ξ.norm O (β • T.coord) = O.valuation c * J.ξ.norm O := by
    simpa [Point.norm, maxValue, size (isHomogeneous_coord _)] using
      maxValue_smul O.valuation c (J.ξ <| T.coord ·)
  have factor : O.valuation c = O.valuation p ^ (D.dim * T.weight) := by
    simpa [e.coordAt_smul_baseVertex away, norm, chart.norm_eq] using (h.onChart J).norm_eq
  rw [size hF, factor, pow_mul _ _ j]

variable {e} in
/-- In some integral frame `a` the component at `p` of an extremal isometry `β` of a Gauss place
lies in `μ(p) M(ℤ_p)`, because the parent `β o` and the child `β⁻¹ o` are opposite. So the vertices
`βⁱ o` lie on the line `a μ(p)ⁱ o`. -/
theorem IsExtremalIsometry.exists_frame (h : e.IsExtremalIsometry O β) :
    ∃ a ∈ e.padicIntegralGroup p,
      a⁻¹ * e.localComponent β * a * e.stepDown p ∈ e.padicIntegralLevi p := by
  obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
  have opposite : β⁻¹ • e.baseVertex ∈ e.bigCell e.baseVertex (β • e.baseVertex) :=
    (h.onChart J).mem_bigCell (h.child J)
  simp only [smul_mk, mul_one, map_inv] at opposite
  exact e.exists_conj_mem_levi_of_inv_mem_bigCell e.isLargeCharacteristic opposite

variable {O' : ValuationSubring Ω} {η : T.Point Ω} {F : T.formRing} (chart : T.IsGaussPlace v O)

section

include chart

variable {e} in
/-- **Maximum principle.** Let `x` be a child of `o` at the point `η` (the Hecke map from `x` to `o`
has the Jacobian of a lift of Frobenius), and `F` a form of degree `j`. Let `p ^ a` divide the
conjugate `κ F` at the Gauss point `ξ` (`IsDivisibleAt`), for each deck map `κ` such that `κ x` is a
child there. Then `p ^ a` divides `F` at `η`. For modular curves: `η` reduces into one component
only of `X₀(p)` modulo `p`. -/
theorem IsExtremalNeighbour.maximum_principle (child : e.IsExtremalNeighbour O' η e.baseVertex x)
    {j a : ℕ} (hF : IsHomogeneous j F)
    (le : ∀ κ ∈ T.deckGroup, e.IsExtremalNeighbour O J.ξ e.baseVertex (κ • x) →
      J.ξ.IsDivisibleAt p O a j (κ • F)) : η.IsDivisibleAt p O' a j F := by
  -- Write `F = p ^ a E`, and let `p ^ i` be the denominator of `E`. A scaled coordinate `s` of the
  -- child is a unit at `η`, so it is enough that some `s ^ m E` is integral.
  obtain ⟨E, hE, rfl⟩ := hF.exists_eq_natCast_mul (m := p ^ a) (NeZero.ne _)
  obtain ⟨i, mem⟩ := exists_pow_mul_mem_allIntegralForms (v := v) E
  obtain ⟨b, largest⟩ := η.exists_valuation_coord_eq_norm O' (e.scaledCoordAt x)
  set s := e.scaledCoordAt x b
  have unit : O'.valuation (η s) = η.norm O' := by
    rw [largest, e.norm_scaledCoordAt, ← child.norm_eq, coordAt_baseVertex]
  obtain ⟨m, small⟩ := chart.exists_pow_le J s i
  have degree : IsHomogeneous (m + j) (s ^ m * E) :=
    .mul (by simpa using e.isHomogeneous_scaledCoordAt.pow m) hE
  have := η.charZero
  suffices s ^ m * E ∈ T.allIntegralForms v by
    simpa [Point.IsDivisibleAt, unit, pow_add, Point.norm_ne_zero, zero_lt_iff, NeZero.ne p] using
      child.valuation_le_norm_pow degree this
  -- The conjugate `κ s` is a scaled coordinate at `κ x`, and these are integral.
  refine chart.mem_allIntegralForms_of_smul (J := J) degree fun κ hκ ↦ ?_
  have below : κ • x ∈ e.neighborsBelow e.baseVertex :=
    e.smul_baseVertex_of_mem hκ ▸ smul_mem_neighborsBelow_iff.2 child.mem_neighborsBelow
  have size : O.valuation (J.ξ (κ • s)) ≤ J.ξ.norm O (e.scaledCoordAt (κ • x)) :=
    e.smul_scaledCoordAt hκ ▸ Point.valuation_coord_le_norm b _
  have integral : J.ξ.norm O (e.scaledCoordAt (κ • x)) ≤ 1 := Point.norm_le_iff.2 fun _ ↦
    chart.valuation_le_one (e.scaledCoordAt_mem_allIntegralForms below)
  rw [smul_mul', smul_pow', map_mul, map_mul, map_pow, map_pow]
  obtain one | lt := integral.eq_or_lt
  · -- At equality `κ x` is a child, so `κ E` is integral by hypothesis.
    have here : e.IsExtremalNeighbour O J.ξ e.baseVertex (κ • x) := ⟨chart.isIntegralOver, below,
      by rw [← e.norm_scaledCoordAt, one, coordAt_baseVertex, chart.norm_eq]⟩
    grw [size, one, one_pow, one_mul]
    simpa [Point.IsDivisibleAt, chart.norm_eq, zero_lt_iff, NeZero.ne p] using le κ hκ here
  · -- Otherwise `κ s` is small, and its power clears the denominator of `κ E`.
    grw [small κ hκ (size.trans_lt lt)]
    simpa using chart.valuation_le_one (smul_mem_allIntegralForms hκ mem)

/-- At a Gauss point, one over the generic point modulo `p`, the base vertex has a child (an
extremal neighbour below it), since it has one at a translate of the base point. -/
theorem exists_isExtremalNeighbour_baseVertex :
    ∃ y, e.IsExtremalNeighbour O J.ξ e.baseVertex y := by
  -- Otherwise the maximum principle shows that `p` divides `1`.
  by_contra! none
  have child := e.isExtremalNeighbour_basePoint.child_translate e.torusHecke_mem
  have le := child.maximum_principle chart isHomogeneous_one (a := 1) fun _ _ ↦ (none _).elim
  exact child.valuation_prime_lt_one.not_ge (by simpa [Point.IsDivisibleAt] using le)

variable {e} in
/-- Let `ψ` be integral away from `p`, and let `ψ o` be a child of the base vertex `o` (an extremal
neighbour below it) at the Gauss place `O`. Then `ψ⁻¹ O` is a Gauss place too, and `p ^ N`, for `N`
the dimension, divides the index of the stabiliser of `ψ o` in the inertia group of `O`, that is,
the number of conjugates of `ψ o` under inertia. -/
theorem IsExtremalNeighbour.isGaussPlace_comap {ψ}
    (child : e.IsExtremalNeighbour O J.ξ e.baseVertex (ψ • e.baseVertex))
    (hψ : ψ ∈ T.integralAwayGroup p) :
    T.IsGaussPlace v (O.comap (MulSemiringAction.toRingHom _ _ ψ)) ∧
      p ^ D.dim ∣ (MulAction.stabilizer (T.placeInertia O) (ψ • e.baseVertex)).index := by
  -- The different: if `p ^ (a + 1)` does not divide this number, then `|p| ^ (a k) |ξ ψ| ≤ 1` for
  -- the weight `k`, and `ψ⁻¹ O` is a Gauss place at equality. A child has equality for `a = N`.
  have bound {a} few := pow_mul_norm_le_one_of_not_dvd_index (a := a) (J := J) chart
    (e.coordAt_smul_baseVertex hψ ▸ e.not_dvd_index_stabilizer_coordAt few)
  have equality : O.valuation p ^ (D.dim * T.weight) * (J.ξ.translate ψ).norm O = 1 := by
    simpa [e.norm_coordAt_smul hψ, chart.norm_eq] using child.norm_eq.symm
  constructor
  · -- The conjugates lie below `o`, so they are few, and the case of equality applies.
    exact (bound (e.not_dvd_index_stabilizer_of_mem_below child.mem_neighborsBelow)).2 equality
  · -- Otherwise the bound holds for `a = N - 1`, against the equality.
    by_contra few
    obtain ⟨a, dim⟩ : ∃ a : ℕ, D.dim = a + 1 :=
      Nat.exists_eq_add_one_of_ne_zero fun zero ↦ few (by simp [zero])
    have different : O.valuation p ^ (a * T.weight) * (J.ξ.translate ψ).norm O ≤ 1 :=
      (bound (by rwa [← dim])).1
    refine (pow_lt_one₀ zero_le chart.lt T.weight_pos.ne').not_ge ?_
    grw [← equality, dim, add_one_mul, pow_add, mul_right_comm, different, one_mul]

variable {e} in
/-- **A child is conjugate to the Gauss point.** Let `ψ` be integral away from `p`, and let `ψ o` be
a child of `o` (an extremal neighbour below it) at the Gauss place `O`. Then for some deck map `κ`
the symmetry `κ ψ⁻¹` is an extremal isometry: it keeps `O` and moves `o` to a parent. -/
theorem IsExtremalNeighbour.exists_isExtremalIsometry {ψ}
    (child : e.IsExtremalNeighbour O J.ξ e.baseVertex (ψ • e.baseVertex))
    (hψ : ψ ∈ T.integralAwayGroup p) :
    ∃ κ ∈ T.deckGroup, e.IsExtremalIsometry O (κ * ψ⁻¹) := by
  -- The Gauss place `ψ⁻¹ O` is a conjugate `κ⁻¹ O`, so `κ ψ⁻¹` keeps `O`.
  obtain ⟨κ, hκ, same⟩ :=
    chart.exists_comap_eq (child.isGaussPlace_comap chart hψ).1
  have keeps (a) : (κ * ψ⁻¹) • a ∈ O ↔ a ∈ O := by
    simpa [mul_smul] using SetLike.ext_iff.1 same (ψ⁻¹ • a)
  have mem : κ * ψ⁻¹ ∈ T.isometryGroup p O :=
    ⟨Subgroup.mul_mem _ (deckGroup_le_integralAwayGroup hκ) (inv_mem hψ),
      mem_stabilizer_set.2 keeps⟩
  -- It takes `o` and its child `ψ o` to `κ ψ⁻¹ o` and `o`.
  refine ⟨κ, hκ, .of_chart (J := J) chart ?_, mem⟩
  simpa [mul_smul, e.smul_baseVertex_of_mem hκ] using child.smul_of_mem_isometryGroup mem

/-- **The generic point is conjugate to its canonical quotient.** At a place of the function field
over the generic point modulo `p` some symmetry keeps the valuation and moves `o` to a parent
(`IsExtremalIsometry`). -/
theorem exists_isExtremalIsometry_of_isGaussPlace : ∃ β, e.IsExtremalIsometry O β := by
  obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
  obtain ⟨y, child⟩ := e.exists_isExtremalNeighbour_baseVertex (J := J) chart
  obtain ⟨⟨ψ, hψ⟩, rfl : ψ • _ = y⟩ := child.mem_orbit_iff.1 (mem_orbit_self _)
  obtain ⟨κ, -, h⟩ := child.exists_isExtremalIsometry chart hψ
  exact ⟨_, h⟩

end

section

variable {e}

/-- At a Gauss point the conjugates of a child of `o` under inertia are exactly the big
cell opposite to a parent `z`: they are children, so lie in the cell, and there are at least `p ^ N`
of them. -/
theorem HasParent.orbit_eq_bigCell (parent : e.HasParent O z)
    (child : e.IsExtremalNeighbour O J.ξ e.baseVertex y) :
    orbit (T.placeInertia O) y = e.bigCell e.baseVertex z := by
  have finite : (e.bigCell e.baseVertex z).Finite :=
    e.isLargeCharacteristic.finite_bigCell
  have subset : orbit (T.placeInertia O) y ⊆ e.bigCell e.baseVertex z := by
    rintro _ ⟨⟨κ, hκ⟩, rfl : κ • y = _⟩
    exact (parent.onChart J).mem_bigCell (e.smul_baseVertex_of_mem hκ.1 ▸
      child.smul_of_mem_isometryGroup (placeInertia_le_isometryGroup hκ))
  have many : p ^ D.dim ≤ (orbit (T.placeInertia O) y).ncard := by
    obtain ⟨⟨ψ, hψ⟩, rfl : ψ • _ = y⟩ := child.mem_orbit_iff.1 (mem_orbit_self _)
    refine Nat.le_of_dvd ((Set.ncard_pos (finite.subset subset)).2 (nonempty_orbit _)) ?_
    simpa [index_stabilizer] using (child.isGaussPlace_comap parent.isGauss hψ).2
  exact Set.eq_of_subset_of_ncard_le subset
    (by rwa [e.isLargeCharacteristic.ncard_bigCell parent.mem_neighborsBelow]) finite

/-- **The parent is unique** at a Gauss point: the big cell opposite any parent is the orbit of a
child under inertia, and the cell determines the parent. -/
theorem HasParent.unique (h : e.HasParent O z) (h' : e.HasParent O z') : z = z' := by
  obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
  obtain ⟨y, child⟩ := e.exists_isExtremalNeighbour_baseVertex (J := J) h.isGauss
  have cells : e.bigCell e.baseVertex z' = e.bigCell e.baseVertex z := by
    rw [← h.orbit_eq_bigCell child, h'.orbit_eq_bigCell child]
  exact e.isLargeCharacteristic.eq_of_bigCell_subset h.mem_neighborsBelow h'.mem_neighborsBelow
    cells.le

/-- Inertia at a Gauss point fixes the parent of `o`, since it moves it to a parent. -/
theorem HasParent.smul_eq_of_mem_placeInertia (parent : e.HasParent O z)
    (hκ : κ ∈ T.placeInertia O) : κ • z = z := by
  refine .symm (parent.unique ⟨parent.isGauss, fun J ↦ ?_⟩)
  simpa only [e.smul_baseVertex_of_mem hκ.1] using
    (parent.onChart J).smul_of_mem_isometryGroup (placeInertia_le_isometryGroup hκ)

/-- At a Gauss point the first coordinate of the parent of `o`, divided by `p ^ (N k)`, has
valuation `1`. -/
theorem HasParent.valuation_dividedCoordAt (parent : e.HasParent O z) :
    O.valuation (J.ξ (e.dividedCoordAt z (J 0))) = 1 := by
  -- The parent is `β o` for an extremal isometry `β`; it scales `ξ θ_(J 0) = 1` by `|p| ^ (N k)`.
  obtain ⟨β, h⟩ := e.exists_isExtremalIsometry_of_isGaussPlace parent.isGauss
  have size : O.valuation (J.ξ (β • T.coord (J 0))) = O.valuation p ^ (D.dim * T.weight) := by
    simp [h.valuation_apply_smul (isHomogeneous_coord _)]
  simp [parent.unique h.toHasParent, e.coordAt_smul_baseVertex h.mem_isometryGroup.1, size,
    NeZero.ne p]

/-- If `β` is integral away from `p` and `β o` is the parent at a Gauss point, the Jacobian
determinant of `β` has the size of `p ^ N`. -/
theorem HasParent.valuation_det_jacobian (parent : e.HasParent O (β • e.baseVertex))
    (hβ : β ∈ T.integralAwayGroup p) :
    O.valuation (jacobian J J β).det = O.valuation p ^ D.dim := by
  -- Its `k`-th power is the norm of the translate, which reduces into the same chart.
  have norm : (J.ξ.translate β).norm O = O.valuation p ^ (D.dim * T.weight) := by
    simpa [e.norm_coordAt_smul hβ, parent.isGauss.norm_eq] using (parent.onChart J).norm_eq
  have largest : O.valuation (J.ξ (β • T.coord (J 0))) = (J.ξ.translate β).norm O := by
    simpa [norm, div_eq_one_iff_eq, NeZero.ne p, e.coordAt_smul_baseVertex hβ] using
      parent.valuation_dividedCoordAt (J := J)
  rw [← pow_left_inj₀ zero_le zero_le T.weight_pos.ne',
    ← parent.isGauss.norm_translate_eq largest, norm, pow_mul]

end

/-- Let `β` be integral away from `p`. At the generic point of a chart the affine coordinates
at the vertex `β o` are the images under `β` of those at `o`. -/
theorem apply_dividedCoordAt_eq_mul (hβ : β ∈ T.integralAwayGroup p) (b) :
    J.ξ (e.dividedCoordAt (β • e.baseVertex) b) =
      J.ξ (e.dividedCoordAt (β • e.baseVertex) (J 0)) * β • J.ξ (T.coord b) := by
  -- The coordinates at `β o` are the `β θ_b`, and `β (θ_b / θ₀) = β θ_b / β θ₀`.
  have product : J.ξ (β • T.coord b) = J.ξ (β • T.coord (J 0)) * β • J.ξ (T.coord b) := by
    simpa [mul_comm] using
      (J.smul_ξ_mul J β (isHomogeneous_coord b)).symm
  -- Divide both sides by `p ^ (N k)`.
  simp only [apply_dividedCoordAt, e.coordAt_smul_baseVertex hβ, Pi.smul_apply]
  rw [product, mul_div_right_comm]

variable {e} (parent : e.IsExtremalNeighbour O' η z e.baseVertex)
include chart parent

/-- **Maximum principle for a parent.** Let `z` be a parent of `o` at the point `η` (the Hecke map
from `o` to `z` has the Jacobian of a lift of Frobenius), and `F` a form of degree `j`. Let `p ^ a`
divide the conjugate `κ F` at the Gauss point `ξ`, for each deck map `κ` such that `κ z` is
the parent there. Then `p ^ a` divides `F` at `η`. -/
theorem IsExtremalNeighbour.isDivisibleAt_of_parent {j a : ℕ} (hF : IsHomogeneous j F)
    (le : ∀ κ ∈ T.deckGroup, e.HasParent O (κ • z) → J.ξ.IsDivisibleAt p O a j (κ • F)) :
    η.IsDivisibleAt p O' a j F := by
  -- For `z = β o` the point `η β` has the child `x = β⁻¹ o`. Move `F` to a form `E` of the same
  -- size there.
  obtain ⟨⟨β, hβ⟩, rfl : β • _ = z⟩ := parent.mem_orbit_iff.2 (mem_orbit_self _)
  let x := β⁻¹ • e.baseVertex
  let k := D.dim * T.weight
  let E := p ^ (k * j) * β⁻¹ • F
  have child : e.IsExtremalNeighbour O' (η.translate β) e.baseVertex x := parent.child_translate hβ
  have norm : (η.translate β).norm O' ^ j = O'.valuation p ^ (k * j) * η.norm O' ^ j := by
    rw [← e.coordAt_baseVertex, ← e.norm_coordAt_smul hβ, parent.norm_eq, mul_pow, ← pow_mul]
  -- If `p ^ a` divides `E` at `η β`, then `p ^ (a + k j)` divides `p ^ (k j) F` at `η`.
  suffices (η.translate β).IsDivisibleAt p O' a j E from .of_pow_mul (b := k * j)
    (by simpa [E, Point.IsDivisibleAt, norm, pow_add, mul_assoc] using this)
  -- Let `κ x = κ β⁻¹ o` be a child. An extremal isometry `ι β κ⁻¹` leads to the parent `ι z`, and
  -- it takes `κ β⁻¹ F` to `ι F`.
  refine child.maximum_principle chart (J := J) ((hF.smul β⁻¹).natCast_pow_mul p _)
    fun κ hκ here ↦ ?_
  rw [← mul_smul] at here
  obtain ⟨ι, hι, h⟩ := here.exists_isExtremalIsometry chart
    (mul_mem (deckGroup_le_integralAwayGroup hκ) (inv_mem hβ))
  calc O.valuation (J.ξ (κ • E)) = O.valuation (J.ξ (ι • F)) := by
        simpa [E, mul_smul] using (h.valuation_apply_smul (hF.smul (κ * β⁻¹))).symm
    _ ≤ _ := le ι hι (by simpa [mul_smul, e.smul_baseVertex_of_mem (inv_mem hκ)] using h.1)

/-- **Vanishing modulo `p` passes from the Gauss point `ξ` to a point `η` with the parent `z`.** Let
the coordinates of `η` be integral with `θ_(J 0) = 1`, and `F` a sum of forms. Let the conjugate
`κ F` vanish modulo the place at `ξ`, for each deck map `κ` such that `κ z` is the parent
of `o` there. Then `F` vanishes modulo the place at `η`. This carries polynomial relations between a
point and its parent to special points (`Frobenius.Congruence`). -/
theorem IsExtremalNeighbour.valuation_lt_one_of_parent (one : η (T.coord (J 0)) = 1)
    (integral : ∀ i, η (T.coord i) ∈ O')
    (lt : ∀ κ ∈ T.deckGroup, e.HasParent O (κ • z) → O.valuation (J.ξ (κ • F)) < 1) :
    O'.valuation (η F) < 1 := by
  -- Make `F` a homogeneous form `G`. Then `p` divides a power of `G` at `ξ`, hence at `η`.
  obtain ⟨j, G, hG, agree⟩ :=
    (eventually_exists_isHomogeneous_apply_eq (isHomogeneous_coord (J 0)) F).exists
  have same (κ) (hκ : κ ∈ T.deckGroup) : J.ξ (κ • F) = J.ξ (κ • G) :=
    agree (J.ξ.translate κ).toRingHom (by simp [smul_coord_of_mem_deckGroup hκ])
  obtain ⟨m, small⟩ := chart.exists_pow_le J G 1
  have power : η.IsDivisibleAt p O' 1 (j * m) (G ^ m) :=
    parent.isDivisibleAt_of_parent chart (J := J) (hG.pow m) fun κ hκ here ↦ by
      simpa [Point.IsDivisibleAt, chart.norm_eq] using
        small κ hκ (by simpa [same κ hκ] using lt κ hκ here)
  refine lt_of_pow_lt_pow_left₀ m zero_le ?_
  grw [Point.IsDivisibleAt, Point.norm_le_one_iff.2 integral, one_pow, mul_one, pow_one] at power
  simpa [agree η.toRingHom one] using power.trans_lt parent.valuation_prime_lt_one

end SplitPrime

end HermitianDatum.CongruenceTower
