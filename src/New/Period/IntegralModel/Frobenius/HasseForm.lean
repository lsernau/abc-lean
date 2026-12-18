import Lib.Valuation.Congruence
import New.Period.IntegralModel.Frobenius.GenericPoint

/-!
# Hasse forms

This file builds a substitute for the Hasse invariant, and expresses the Hecke correspondence at `p`
modulo `p` by forms of the lowest level and of bounded degree.

Setting: `T` is the tower of congruence covers of a Shimura variety of dimension `N`, and `θ` are
modular forms of weight `k` that embed its lowest level projectively; `p` is a large split prime of
good reduction, with the conditions of `SplitPrime` at the base point, and `q = p ^ N`. A vertex `x`
is a lattice class in `G(ℚ_p) / G(ℤ_p)`, `o` the standard one, `θ_x` the Hecke translate of `θ`. For
`x` a neighbour below `z`, always `|p| ^ (N k) |θ_x| ≤ |θ_z|` at an integral point over `p`; at
equality `z` is the parent (the quotient by the canonical subgroup) and `x` a child
(`IsExtremalNeighbour`). A Gauss point lies over the generic point modulo `p`.

The Hasse form of a vertex `z` above `o` (`hasseForm`) is the product of the integral forms
`p ^ (N k) θ_y` over the `q` vertices `y` below `o` that are opposite to `z`, for one coordinate
`θ`. For the coordinate that defines the chart it is a unit at a Gauss point if `z` is the parent,
the `y` being the children, and highly divisible by `p` otherwise. Deck maps permute the `z`, so
traces under them descend to the lowest level, and they reduce to the term of the parent
(`MulAction.exists_trace`). The trace of the Hasse form of the parent replaces the Hasse invariant
(`Frobenius.Ordinary`), and forms of degree `O(p q)` give the `q`-th powers of the coordinates of
the parent, up to one unit (`exists_valuation_sub_lt`, for `Frobenius.Congruence`).
-/

noncomputable section

/-- The trace `t` of an element `a` with a finite orbit is invariant, and congruent to `a` modulo
each subgroup that contains the other conjugates. -/
theorem MulAction.exists_trace {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] {a : A}
    (finite : (orbit G a).Finite) : ∃ t, (∀ g : G, g • t = t) ∧
      ∀ I : AddSubgroup A, (∀ g : G, g • a ≠ a → g • a ∈ I) → t - a ∈ I := by
  classical
  obtain ⟨s, hs⟩ := finite.exists_finset
  refine ⟨∑ b ∈ s, b, fun g ↦ ?_, fun I others ↦ ?_⟩
  · -- `g` permutes the orbit `s`.
    exact Finset.smul_sum.trans <|
      Finset.sum_equiv (toPerm g) (by simp [hs, ← orbit_eq_iff]) fun _ _ ↦ rfl
  · -- The terms other than `a` lie in `I`.
    rw [← s.sum_erase_eq_sub (f := fun b ↦ b) ((hs a).2 (mem_orbit_self a))]
    refine sum_mem fun b hb ↦ ?_
    obtain ⟨g, rfl⟩ := (hs b).1 (s.mem_of_mem_erase hb)
    exact others g (s.ne_of_mem_erase hb)

namespace HermitianDatum.CongruenceTower.SplitPrime

open CongruenceTower.SplitFrame

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {κ β : T.Symmetry} {b : T.baseModel.κ} [T.GoodReduction v]
  (e : T.SplitPrime v) {x z : e.Vertex p}

/-- `deckGroup` preserves the set of the vertices `g μ(p) o`, `g ∈ G(ℤ_p)`, above the base vertex
`o`: the branches of the Hecke correspondence of `μ(p)`, for modular curves the `p + 1` subgroups of
order `p`. -/
theorem baseVertex_mem_neighborsBelow_smul (hκ : κ ∈ T.deckGroup)
    (hz : e.baseVertex ∈ e.neighborsBelow z) : e.baseVertex ∈ e.neighborsBelow (κ • z) := by
  rwa [← smul_mem_neighborsBelow_iff (ψ := κ), e.smul_baseVertex_of_mem hκ] at hz

/-- The big cell opposite `z` among the neighbours below `x` is finite. -/
instance : Fintype (e.bigCell x z) := e.isLargeCharacteristic.finite_bigCell.fintype

variable (b z) in
/-- The **Hasse form** of a vertex `z` above the base vertex `o`: the product of the scaled
coordinates `p ^ (N k) θ_b` (`scaledCoordAt`) over the big cell opposite `z`, the `q` neighbours
below `o` that are opposite to `z`. It imitates the Hasse invariant: if `θ_b` defines the chart, it
is a unit at a Gauss point for the parent, the analogue of the quotient by the canonical subgroup of
an ordinary elliptic curve. -/
def hasseForm : T.formRing := ∏ y ∈ (e.bigCell e.baseVertex z).toFinset, e.scaledCoordAt y b

/-- A deck map (an element of the Galois group of the tower over the coordinate ring)
takes the Hasse form of `z` to that of `κ z`. -/
theorem smul_hasseForm (hκ : κ ∈ T.deckGroup) :
    κ • e.hasseForm b z = e.hasseForm b (κ • z) :=
  Finset.smul_prod'.trans <| Finset.prod_equiv (MulAction.toPerm κ)
    (by simp [← smul_mem_bigCell_iff (ψ := κ) (z := z), e.smul_baseVertex_of_mem hκ])
    fun _ _ ↦ e.smul_scaledCoordAt hκ

/-- The Hasse form of a vertex above `o` has degree `q`, that is, weight `k q`. -/
theorem isHomogeneous_hasseForm (hz : e.baseVertex ∈ e.neighborsBelow z) :
    IsHomogeneous (p ^ D.dim) (e.hasseForm b z) := by
  rw [← e.isLargeCharacteristic.ncard_bigCell hz, Set.ncard_eq_toFinset_card',
    Finset.card_eq_sum_ones]
  exact SetLike.prod_mem_graded _ _ _ fun _ _ ↦ e.isHomogeneous_scaledCoordAt

/-- Hasse forms are integral over the coordinate ring, as products of scaled coordinates of
neighbours below the base vertex. -/
theorem hasseForm_mem : e.hasseForm b z ∈ T.allIntegralForms v :=
  prod_mem fun _ hy ↦ e.scaledCoordAt_mem_allIntegralForms
    (e.bigCell_subset_neighborsBelow (by simpa using hy))

/-! ### Values at a Gauss point -/

variable {e} {O : ValuationSubring T.FunctionField} {J : T.WronskianChart}

/-- At a Gauss point the Hasse form (`hasseForm`) of the parent of `o`, the analogue of the quotient
by the canonical subgroup, is a unit, if it is made from the coordinate `J 0` that defines the
chart. -/
theorem HasParent.valuation_hasseForm (parent : e.HasParent O z) :
    O.valuation (J.ξ (e.hasseForm (J 0) z)) = 1 := by
  -- The factor of the child `x = β⁻¹ o` is a unit. The others are its conjugates under inertia.
  have chart := parent.isGauss
  obtain ⟨β, h⟩ := e.exists_isExtremalIsometry_of_isGaussPlace chart
  let x := β⁻¹ • e.baseVertex
  have unit : O.valuation (J.ξ (e.scaledCoordAt x (J 0))) = 1 := by
    simpa [x, scaledCoordAt, e.smul_coordAt h.mem_isometryGroup.1] using
      (h.valuation_apply_smul (J := J) (e.isHomogeneous_coordAt (x := x) (b := J 0))).symm
  rw [hasseForm, map_prod, map_prod]
  refine Finset.prod_eq_one fun y hy ↦ ?_
  obtain ⟨⟨ι, deck, inertial⟩, rfl : ι • x = y⟩ :=
    (parent.orbit_eq_bigCell (h.child J)).ge (Set.mem_toFinset.1 hy)
  rw [← e.smul_scaledCoordAt deck, ← J.smul_ξ deck,
    chart.valuation_smul (O.inertia_le_stabilizer inertial), unit]

section

variable {z'} (parent : e.HasParent O z')
  (hz : e.baseVertex ∈ e.neighborsBelow z) (ne : z ≠ z')
include parent hz ne

/-- At a Gauss point let `z'` be the parent of the base vertex `o` (the analogue of the quotient by
the canonical subgroup), and `z ≠ z'` another vertex above `o`. Then `p ^ c` divides the Hasse form
of `z` there, for some `c ≥ q / (n p)`, where `q = p ^ N`, `N` is the dimension of the variety and
`n` that of the Lie algebra. -/
theorem HasParent.exists_valuation_hasseForm_le :
    ∃ c : ℕ, p ^ D.dim ≤ n * p * c ∧ O.valuation (J.ξ (e.hasseForm b z)) ≤ O.valuation p ^ c := by
  -- At least `q / (n p)` of the factors belong to vertices outside the cell of the parent.
  classical
  let C := (e.bigCell e.baseVertex z \ e.bigCell e.baseVertex z').toFinset
  have small (y) (hy : y ∈ C) : O.valuation (J.ξ (e.scaledCoordAt y b)) ≤ O.valuation p := by
    obtain ⟨inside, outside⟩ := Set.mem_toFinset.1 hy
    grw [Point.valuation_coord_le_norm b (e.scaledCoordAt y), e.norm_scaledCoordAt]
    simpa [parent.isGauss.norm_eq] using
      (parent.onChart J).pow_mul_norm_le_of_notMem_bigCell
        ⟨e.bigCell_subset_neighborsBelow inside, outside⟩
  have many : p ^ D.dim ≤ n * p * C.card := by
    rw [← Set.ncard_eq_toFinset_card']
    exact e.isLargeCharacteristic.pow_le_mul_ncard_bigCell_diff parent.mem_neighborsBelow hz ne
  refine ⟨C.card, many, .trans ?_ (C.prod_le_pow_card _ _ small)⟩
  rw [hasseForm, map_prod, map_prod]
  exact Finset.prod_le_prod_of_subset_of_le_one (Set.toFinset_mono Set.sdiff_subset) fun y hy _ ↦
    parent.isGauss.valuation_le_one <| e.scaledCoordAt_mem_allIntegralForms
      (e.bigCell_subset_neighborsBelow (Set.mem_toFinset.1 hy))

/-- At a Gauss point `p` divides the Hasse form of each vertex above `o` other than the parent. -/
theorem HasParent.valuation_hasseForm_le :
    O.valuation (J.ξ (e.hasseForm b z)) ≤ O.valuation p :=
  have ⟨c, many, le⟩ := parent.exists_valuation_hasseForm_le hz ne
  le.trans <| pow_le_of_le_one zero_le parent.isGauss.lt.le
    (by rintro rfl; simp [NeZero.ne p] at many)

/-- **The Hasse form cancels the poles of the divided coordinates.** Let the vertex `z` above `o`
differ from the parent (extremal neighbour) at a Gauss point. Let `n = dim 𝔤`, `q = p ^ N` and
`c = 2 N k`, for the dimension `N` and the weight `k`. A power `m ≥ n p (c + 1)` of the Hasse form
of `z` is divisible by `p ^ ((c + 1) q)`, and `p ^ c` clears the pole of `θ_z / p ^ (N k)`. So the
product of this power with `(θ_z / p ^ (N k)) ^ q` vanishes modulo the place. -/
theorem HasParent.valuation_hasseForm_pow_mul_lt (i) {m : ℕ}
    (hm : n * p * (2 * (D.dim * T.weight) + 1) ≤ m) :
    O.valuation (J.ξ (e.hasseForm b z ^ m * e.dividedCoordAt z i ^ p ^ D.dim)) < 1 := by
  -- The multiple `p ^ (N k) θ_z` is integral, as there are few vertices above `o`.
  set c := 2 * (D.dim * T.weight)
  have integral : p ^ (D.dim * T.weight) * e.coordAt z i ∈ T.allIntegralForms v :=
    e.pow_mul_coordAt_mem_allIntegralForms fun _ ↦ MulAction.not_dvd_index_stabilizer
      (fun ⟨_, hκ, _⟩ ↦ e.baseVertex_mem_neighborsBelow_smul hκ hz)
      e.isLargeCharacteristic.encard_above_lt
  have pole : O.valuation p ^ c * O.valuation (J.ξ (e.dividedCoordAt z i)) ≤ 1 := by
    simpa [c, two_mul, pow_add, mul_assoc, mul_div_cancel₀, NeZero.ne p] using
      parent.isGauss.valuation_le_one integral
  obtain ⟨d, many : p ^ D.dim ≤ n * p * d, small : _ ≤ O.valuation p ^ d⟩ :=
    parent.exists_valuation_hasseForm_le (b := b) hz ne
  have exponent : 1 + c * p ^ D.dim ≤ d * m := by
    nlinarith [NeZero.pos (p ^ D.dim), Nat.mul_le_mul_left d hm]
  have lt := parent.isGauss.lt
  set s := O.valuation (J.ξ (e.dividedCoordAt z i))
  calc _ ≤ O.valuation p ^ (d * m) * s ^ p ^ D.dim := by
        grw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, small, ← pow_mul]
    _ ≤ O.valuation p * (O.valuation p ^ c * s) ^ p ^ D.dim := by
        grw [pow_le_pow_of_le_one zero_le lt.le exponent, pow_add, pow_one, pow_mul, mul_assoc,
          mul_pow]
    _ < 1 := by grw [pole, one_pow, mul_one, lt]

end

/-- **The coordinates of the parent are given by forms of low degree.** Let the symmetry `β`,
integral away from `p`, keep the valuation at a Gauss point and move `o` to the parent
(`IsExtremalIsometry`), and let `t` be the affine coordinates.
There are forms `Y` of the lowest level and of degree `(n (2 N k + 1) + 1) p q`, for the dimension
`N`, the weight `k`, `q = p ^ N` and `n = dim 𝔤`, such that `Y_0 ≠ 0` and
`Y_i / Y_0 ≡ (β t_i) ^ q` modulo the place. -/
theorem IsExtremalIsometry.exists_valuation_sub_lt (h : e.IsExtremalIsometry O β) :
    ∃ Y : T.κ → T.formRing,
      (∀ i, IsHomogeneous ((n * (2 * (D.dim * T.weight) + 1) + 1) * p ^ (D.dim + 1)) (Y i)) ∧
      (∀ i, ∀ κ ∈ T.deckGroup, κ • Y i = Y i) ∧ J.ξ (Y (J 0)) ≠ 0 ∧
      ∀ i, O.valuation (J.ξ (Y i) / J.ξ (Y (J 0)) - (β • J.ξ (T.coord i)) ^ p ^ D.dim) < 1 := by
  -- Deck maps permute the forms `F i y` like the vertices `y` above `o`.
  let q := p ^ D.dim
  obtain ⟨m, m_eq⟩ : ∃ m : ℕ, (n * (2 * (D.dim * T.weight) + 1) + 1) * p = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (by simp [NeZero.ne p])
  let F (i y) := e.hasseForm (J 0) y ^ m * e.dividedCoordAt y i ^ q
  let z := β • e.baseVertex
  have moved (i) (κ : T.deckGroup) : κ • F i z = F i (κ.1 • z) := by
    simp [F, Subgroup.smul_def, e.smul_hasseForm κ.2, e.smul_dividedCoordAt κ.2]
  have above (κ : T.deckGroup) : e.baseVertex ∈ e.neighborsBelow (κ.1 • z) :=
    e.baseVertex_mem_neighborsBelow_smul κ.2 h.mem_neighborsBelow
  -- Let `Y i` be the trace of the form of the parent `z`. It has the degree `q (m + 1)` of its
  -- terms.
  choose Y fixed trace using fun i ↦ MulAction.exists_trace (finite_orbit_deckGroup (F i z))
  have degree (i) : IsHomogeneous (q * (m + 1)) (Y i) := by
    have term : IsHomogeneous (q * (m + 1)) (F i z) := by
      simpa only [mul_add_one q, one_mul] using ((e.isHomogeneous_hasseForm
        h.mem_neighborsBelow).pow _).mul (e.isHomogeneous_dividedCoordAt.pow q)
    simpa using add_mem term (trace i (homogeneousForms ..).toAddSubgroup fun κ _ ↦ term.smul κ.1)
  -- The term of `z` is `t ^ q u`, with the integers `t = β t_i` and a unit `u`. The other terms are
  -- small.
  let t (i) := β • J.ξ (T.coord i)
  let u := J.ξ (F (J 0) z)
  have unit : O.valuation u = 1 := by
    simp [u, F, z, h.valuation_hasseForm, h.valuation_dividedCoordAt, -apply_dividedCoordAt]
  have close (i) : O.valuation (J.ξ (Y i) - t i ^ q * u) < 1 := by
    have term : t i ^ q * u = J.ξ (F i z) := by
      simp only [u, F, map_mul, map_pow]
      rw [e.apply_dividedCoordAt_eq_mul h.mem_isometryGroup.1 i]
      ring
    -- The elements of valuation less than one form an additive subgroup.
    rw [term, ← map_sub]
    refine trace i ((O.valuation.ltAddSubgroup 1).comap J.ξ.toRingHom) fun κ moves ↦ ?_
    rw [moved] at moves ⊢
    exact h.valuation_hasseForm_pow_mul_lt (above κ) (mt (congrArg (F i)) moves) i
      (by linarith [NeZero.pos p])
  have first : O.valuation (J.ξ (Y (J 0)) - u) < 1 := by
    simpa [t, J.ξ_coord] using close (J 0)
  have ne : J.ξ (Y (J 0)) ≠ 0 := fun zero ↦ by simp [zero, unit] at first
  refine ⟨Y, by rwa [pow_succ', ← mul_assoc, m_eq, mul_comm], fun i κ hκ ↦ fixed i ⟨κ, hκ⟩, ne,
    fun i ↦ ?_⟩
  have integral : O.valuation (t i) ≤ 1 := by
    simpa [t, h.isGauss.valuation_smul h.mem_isometryGroup.2] using h.isGauss.coord_mem i
  exact O.valuation.map_sub_lt_one_of_map_mul_sub_mul_lt_one
    (by simpa using pow_le_one' integral q) unit first (by simpa [ne] using close i)

end HermitianDatum.CongruenceTower.SplitPrime
