import New.Period.IntegralModel.Frobenius.Congruence

/-!
# Gauss places are canonical lifts

This file shows that over the generic point of the special fibre of a tower of Shimura varieties
Frobenius is a branch of a Hecke correspondence at `p` (a known result), as for the canonical lift
of Serre–Tate theory.

Setting: `T` is the tower of congruence covers of a locally symmetric variety of dimension `N`, `θ`
the coordinates (forms of weight `k`) of its lowest model, `p` a split prime (`SplitPrime`: large,
of good reduction, with the Lie algebra and the Hodge cocharacter `μ` split over `ℤ_p`, and with
further conditions at a CM base point, which `Main` lists). A point `ξ` maps the forms of all levels
to a valued field over `p`; a Gauss point lies over the generic point of the special fibre. A
symmetry `β` (Hecke map times deck map) in `integralAwayGroup` moves an integral point `ξ` to its
parent if it has type `μ(p)` at `p` and `|ξβθ| = |p| ^ (N k) |ξθ|`, the extreme allowed by the
different (`IsExtremalNeighbour`). If `β` keeps a Gauss place and does this to its generic point,
it is an extremal isometry (`IsExtremalIsometry`).

A Gauss place of the function field is a canonical lift (`IsCanonicalLift`): some symmetry raises
its residues to the `p`-th power and moves the generic point to its parent
(`exists_isCanonicalLift`). Idea: `Frobenius.Congruence` gives the `p`-th power on the
coordinates `θ`; as the tower is Galois, a deck map extends it to all functions. Inertia lies in
the group that these symmetries generate (`placeInertia_le`). The sources lift a given ordinary
point over a perfect field; this file only recognises canonical lifts.
Used in `Ordinary`, `Rigidity`, `Main`, `Display` and `Crystalline`.

Reference: Madapusi, Youcis, On canonicity for integral models of Shimura varieties with
hyperspecial level, 2026, Thm 7.4.21, Rem 7.4.13; Bakker, Shankar, Tsimerman, arXiv 2405.12392,
2024, Prop 8.4, Def 8.5.
-/

open IsLocalRing MulSemiringAction

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {O : ValuationSubring T.FunctionField}
  {J : T.WronskianChart} {β κ : T.Symmetry} {b : T.baseModel.κ}

namespace SplitPrime

variable [T.GoodReduction v] {e : T.SplitPrime v}

/-- **Frobenius on the lowest level.** Let `O` lie over the generic point modulo `p`, and let `β`
keep `O` and have the Jacobian of a lift of Frobenius there (`IsExtremalIsometry`). Then
`β a ≡ a ^ p` modulo `O` for each function `a ∈ O` on the lowest model, that is, fixed by the deck
maps. -/
theorem IsExtremalIsometry.valuation_smul_sub_pow_lt_of_fixed (h : e.IsExtremalIsometry O β)
    (a : FixedPoints.subfield T.deckGroup T.FunctionField) (mem : a.1 ∈ O) :
    O.valuation (β • a.1 - a ^ p) < 1 := by
  -- The congruence says that two ring maps `x`, `y` to the residue field agree.
  have chart := h.isGauss
  have := O.charP_residueField Fact.out chart.lt
  have keeps (a) : a ∈ O → β • a ∈ O := (MulAction.mem_stabilizer_set.1 h.mem_isometryGroup.2 a).2
  let x := (residue O).comp (smulHom β keeps)
  let y := (frobenius _ p).comp (residue O)
  have eq_iff {f : O} : x f = y f ↔ O.valuation (β • f.1 - f ^ p) < 1 :=
    O.residue_eq_iff_valuation_sub_lt_one (b := f ^ p)
  -- They agree on the constants, which are natural numbers modulo `p`, and on the coordinates, by
  -- the congruence relation, so on the ring of a chart.
  obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
  let ι : J.chartRing v →+* O := Subring.inclusion chart.chartRing_le
  have const (c : T.baseRing v) : x (ι (algebraMap _ _ c)) = y (ι (algebraMap _ _ c)) := by
    obtain ⟨m, d, eq⟩ := PadicPlace.integers.exists_dvd_sub e.mem_range_ofPadic c
    simp [eq_add_of_sub_eq' eq]
  have agree (f) : x (ι f) = y (ι f) := J.mem_of_coordinate_mem
    ((x.comp ι).eqLocus (y.comp ι)) const
    (fun i ↦ eq_iff.2 (h.valuation_smul_sub_pow_lt i)) f
  -- So they agree on the quotient `a = f / g`, where `g` is a unit of `O`.
  obtain ⟨f, g, not_dvd, eq : a * g.1 = f⟩ := chart.exists_mul_eq_of_mem J a mem
  have product : ⟨a, mem⟩ * ι g = ι f := Subtype.ext eq
  have unit : O.valuation (ι g) = 1 := chart.valuation_eq_one not_dvd
  have ne : y (ι g) ≠ 0 := by simp [y, O.residue_eq_zero_iff_valuation_lt_one, unit]
  refine (eq_iff (f := ⟨a, mem⟩)).1 (mul_right_cancel₀ ne ?_)
  rw [← map_mul y, ← agree g, ← map_mul x, product, agree f]

variable (e O β) in
/-- The place `O` of the function field is a **canonical lift** and `β` a *Frobenius element* of
it: `O` lies over the generic point modulo `p`; the symmetry `β` is integral away from `p`, has
`β a ≡ a ^ p` for `a ∈ O`, and moves the base vertex `o` (`baseVertex`, in the frame of the split
prime `e`) to its parent, the neighbour with the Jacobian of a lift of Frobenius
(`IsExtremalIsometry`). This imitates the Serre–Tate canonical lift of the generic ordinary abelian
variety, whose Frobenius conjugate is its quotient by the canonical subgroup. Each such place has a
Frobenius element (`exists_isCanonicalLift`). -/
structure IsCanonicalLift : Prop extends e.IsExtremalIsometry O β where
  /-- The symmetry raises residues to the `p`-th power. -/
  isFrobenius : O.IsFrobenius p β

/-- Let `β` be an extremal isometry of a Gauss place and `δ` a deck map, which fixes `o`. If `β δ`
raises residues to the `p`-th power, it is a Frobenius element. -/
theorem IsExtremalIsometry.isCanonicalLift_mul (h : e.IsExtremalIsometry O β) {δ}
    (deck : δ ∈ T.deckGroup) (isFrobenius : O.IsFrobenius p (β * δ)) :
    e.IsCanonicalLift O (β * δ) :=
  { toHasParent := by simpa only [mul_smul, e.smul_baseVertex_of_mem deck] using h.1
    mem_isometryGroup := ⟨mul_mem h.mem_isometryGroup.1 (deckGroup_le_integralAwayGroup deck),
      isFrobenius.mem_stabilizer⟩
    isFrobenius }

/-- Frobenius may be changed by inertia. So each element `κ` of the inertia group is a quotient of
two Frobenius elements, `β` and `β κ`. -/
theorem IsCanonicalLift.mul (h : e.IsCanonicalLift O β) (hκ : κ ∈ T.placeInertia O) :
    e.IsCanonicalLift O (β * κ) :=
  h.isCanonicalLift_mul hκ.1
    (by simpa using h.isFrobenius.mul (ValuationSubring.isFrobenius_one_iff.2 hκ.2))

variable (e)

/-- **At the generic point modulo `p` Frobenius is a branch of the Hecke correspondence.** For a
place of the function field over that point there is a symmetry `β` that raises its residues to the
`p`-th power and moves `o` to its parent (`IsExtremalNeighbour`). So the place is a canonical lift
(`IsCanonicalLift`), with `β` as the automorphism of its field. -/
theorem exists_isCanonicalLift (chart : T.IsGaussPlace v O) : ∃ β, e.IsCanonicalLift O β := by
  -- An extremal isometry `β` is the `p`-th power on the lowest level. As the tower is Galois, `β κ`
  -- is the `p`-th power on all residues, for some deck map `κ`.
  obtain ⟨β, h⟩ := e.exists_isExtremalIsometry_of_isGaussPlace chart
  have := O.charP_residueField Fact.out chart.lt
  obtain ⟨⟨κ, hκ⟩, power : ∀ a ∈ O, O.valuation (β • κ • a - a ^ p) < 1⟩ :=
    O.exists_valuation_smul_sub_pow_lt_one (FunctionField.isLocallyConstant_smul (H := T.deckGroup))
      (add_pow_char · · p) (toRingHom _ _ β) (.id _) h.valuation_smul_sub_pow_lt_of_fixed
  exact ⟨β * κ, h.isCanonicalLift_mul hκ (by simpa only [← mul_smul] using! power)⟩

/-- **Inertia lies in the group that the Frobenius elements generate.** The inertia group of a
Gauss place lies in every subgroup `N` that holds its Frobenius elements. -/
theorem placeInertia_le (chart : T.IsGaussPlace v O) {N : Subgroup T.Symmetry}
    (mem : ∀ β, e.IsCanonicalLift O β → β ∈ N) : T.placeInertia O ≤ N := by
  -- For `κ` in the inertia group, both `β` and `β κ` are Frobenius elements.
  intro κ hκ
  obtain ⟨β, lift⟩ := e.exists_isCanonicalLift chart
  exact (mul_mem_cancel_left (mem β lift)).1 (mem _ (lift.mul hκ))

variable {e} in
/-- **An inverse of the Hasse form modulo `p`.** At a Gauss place let `z` be the parent of the base
vertex (the analogue of the quotient by the canonical subgroup). Fix the coordinate `θ_(J 0)` that
is nonzero on the chart `J`, and make forms into functions by dividing by its powers (`J.ξ`). Let
`a` be this coordinate at `z` over `p ^ (N k)`, for the dimension `N` and the weight `k`, and `w`
the Hasse form (`hasseForm`), a product over the `p ^ N` neighbours opposite `z`. Then
`w ^ p * a ^ p ^ N ≡ 1` modulo the place. This makes the substitute for the Hasse invariant a unit
modulo `p` in the ring of `Frobenius.Ordinary`. -/
theorem HasParent.valuation_hasseForm_pow_mul_sub_lt {z} (parent : e.HasParent O z) :
    O.valuation
      (J.ξ (e.hasseForm (J 0) z) ^ p * J.ξ (e.dividedCoordAt z (J 0)) ^ p ^ D.dim - 1) < 1 := by
  -- Each factor `s` of `w` belongs to a child `φ⁻¹ o`, for a Frobenius element
  -- `φ`, as the children are conjugate under inertia. Now `φ s * a = 1`, so `s ^ p a ≡ 1`.
  set a := J.ξ (e.dividedCoordAt z (J 0))
  have unit : O.valuation a = 1 := parent.valuation_dividedCoordAt
  have factor (y) (hy : y ∈ e.bigCell e.baseVertex z) :
      O.valuation (J.ξ (e.scaledCoordAt y (J 0)) ^ p * a - 1) < 1 := by
    obtain ⟨φ, lift, rfl⟩ : ∃ φ, e.IsCanonicalLift O φ ∧ φ⁻¹ • e.baseVertex = y := by
      obtain ⟨φ, lift⟩ := e.exists_isCanonicalLift parent.isGauss
      obtain ⟨ι, eq⟩ := (parent.orbit_eq_bigCell (lift.child J)).ge hy
      exact ⟨_, lift.mul (inv_mem ι.2), by simpa [mul_smul] using! eq⟩
    set s := J.ξ (e.scaledCoordAt (φ⁻¹ • e.baseVertex) (J 0))
    have away := lift.mem_isometryGroup.1
    have integral : s ∈ O := O.mem_of_valuation_le_one _ <| lift.isGauss.valuation_le_one
      (e.scaledCoordAt_mem_allIntegralForms (e.bigCell_subset_neighborsBelow hy))
    -- The parent is `φ o`, and `φ` takes the form of `s` to `p ^ (N k) θ₀`.
    have a_eq : a = J.ξ (φ • T.coord (J 0)) / p ^ (D.dim * T.weight) := by
      simp [a, parent.unique lift.toHasParent, e.coordAt_smul_baseVertex away]
    have image : φ • s * J.ξ (φ • T.coord (J 0)) = p ^ (D.dim * T.weight) := by
      simpa [s, scaledCoordAt, e.smul_coordAt away] using J.smul_ξ_mul J φ
        (e.isHomogeneous_scaledCoordAt (x := φ⁻¹ • e.baseVertex) (b := J 0))
    have inverse : φ • s * a = 1 := by simp [a_eq, ← mul_div_assoc, image, NeZero.ne p]
    rw [← inverse, ← sub_mul, map_mul, unit, mul_one, O.valuation.map_sub_swap]
    exact lift.isFrobenius s integral
  -- Multiply these `p ^ N` congruences.
  simpa [hasseForm, Finset.prod_mul_distrib, Finset.prod_pow,
    e.isLargeCharacteristic.ncard_bigCell parent.mem_neighborsBelow] using
    O.valuation.map_prod_sub_prod_lt fun y hy ↦ ⟨factor y (Set.mem_toFinset.1 hy), by simp⟩

end SplitPrime

end HermitianDatum.CongruenceTower
