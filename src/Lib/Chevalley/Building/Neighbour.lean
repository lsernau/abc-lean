import Lib.Chevalley.Building.PadicGroup
import Lib.Chevalley.Hodge.BigCellComplement

/-!
# Neighbours of a vertex in the building, and their big cells

This file counts the neighbours of a vertex in the Bruhat–Tits building of a split group `G` over
`ℚ_p`. It is given by a minuscule Chevalley lattice `H`: a split Lie algebra over `ℤ` with a
cocharacter `μ` on which all roots take the values `0, ± 1`. Here `n` is the dimension of `G`, `d`
that of the flag variety `G / P` of `μ`, and `p` exceeds `H.characteristicBound`. Vertices are
cosets `g o`, where the origin `o` is `G(ℤ_p)`. If `g o = x`, then `g μ(p)⁻¹ o` is a neighbour below
`x`, `g μ(p) o` is a neighbour above `x`, and two neighbours that arise in this way from one `g` are
called opposite. The big cell of a neighbour `z` above `x` consists of the neighbours below `x` that
are opposite to `z`.

Reduction modulo `p` embeds the neighbours below `x` in the flag variety `G(𝔽_p) / P(𝔽_p)`
(`exists_injOn_flag`) and maps big cells onto big cells (`image_bigCell`), so the counts of
`Hodge.BigCellComplement` apply. A big cell has `p ^ d` points (`ncard_bigCell`), and fewer than
`p ^ d` neighbours below `x` lie outside it (`encard_diff_bigCell_lt`). Of two big cells at `x`,
each has at least `p ^ d / (n p)` points outside the other (`pow_le_mul_ncard_bigCell_diff`). These
counts are used in `New.Period.IntegralModel.Frobenius`.
-/

open Matrix PadicInt ChevalleyLattice

noncomputable section

variable {n d : ℕ} {H : MinusculeChevalleyLattice n d} {p : ℕ} [Fact p.Prime]
    {x z z' : H.Vertex p}
  {g : GL (Fin n) ℚ_[p]} {k k' : GL (Fin n) ℤ_[p]}

/-! ### Neighbours and cells -/

namespace MinusculeChevalleyLattice

variable (H p) in
/-- The step down: the element `μ(p)⁻¹` of `G(ℚ_p)`, for `μ` the Hodge cocharacter. It carries the
origin of the building to a neighbouring vertex. -/
abbrev stepDown : GL (Fin n) ℚ_[p] := H.cocharacterAtPrime p (-H.μ)

variable (H x) in
/-- The neighbours below the vertex `x`: the vertices `g μ(p)⁻¹ o` for the `g` with `g o = x`, where
`o` is the origin. They form the image of `x` under the Hecke correspondence of `μ(p)⁻¹`; for `PGL₂`
they are the `p + 1` neighbours of `x` in the tree. -/
def neighborsBelow : Set (H.Vertex p) :=
  {y | ∃ g : GL (Fin n) ℚ_[p], ↑g = x ∧ ↑(g * H.stepDown p) = y}

variable (H x z) in
/-- The big cell: the neighbours below `x` that are opposite to the neighbour `z` above `x`, that
is, the vertices `g μ(p)⁻¹ o` with `g o = x` and `g μ(p) o = z`. For `PGL₂` these are the neighbours
of `x` other than `z`. The set is empty if `z` is not a neighbour above `x`. -/
def bigCell : Set (H.Vertex p) :=
  {y | ∃ g : GL (Fin n) ℚ_[p], ↑g = x ∧ ↑(g * (H.stepDown p)⁻¹) = z ∧ ↑(g * H.stepDown p) = y}

/-- The step down `μ(p)⁻¹` commutes with the Levi subgroup of `μ`. -/
theorem commute_stepDown (hg : g ∈ H.levi ℚ_[p] H.μ) : Commute (H.stepDown p) g :=
  commute_cocharacter_of_mem_gradedAut (by rwa [levi, AddSubgroup.perp_neg]) _

/-- The vertex `x` is a neighbour below `z` if and only if `x = g o` and `z = g μ(p) o` for some
`g`. -/
theorem mem_neighborsBelow_iff : x ∈ H.neighborsBelow z ↔ ∃ g :
    GL (Fin n) ℚ_[p], ↑g = x ∧ ↑(g * (H.stepDown p)⁻¹) = z := by
  constructor <;> rintro ⟨g, rfl, rfl⟩ <;> exact ⟨_, rfl, by simp⟩

theorem bigCell_subset_neighborsBelow :
    H.bigCell x z ⊆ H.neighborsBelow x := fun _ ⟨g, hx, _, hy⟩ ↦ ⟨g, hx, hy⟩

/-- Two matrices that define the same vertex differ on the right by an element of `G(ℤ_p)`. -/
theorem Vertex.exists_eq_mul {a : GL (Fin n) ℚ_[p]} (same : (↑a : H.Vertex p) = ↑g) :
    ∃ k ∈ H.conjClassStabilizer ℤ_[p], a = g * k.rationalize :=
  have ⟨k, hk, eq⟩ : g⁻¹ * a ∈ H.padicIntegralGroup p := QuotientGroup.eq.1 same.symm
  ⟨k, hk, (mul_eq_of_eq_inv_mul eq).symm⟩

end MinusculeChevalleyLattice

namespace ChevalleyLattice.IsLargeCharacteristic

open MinusculeChevalleyLattice

variable (good : H.IsLargeCharacteristic ℤ_[p])
include good

/-! ### Stabilisers -/

/-- Let `ν` be minuscule, for example `± μ`, and `k ∈ G(ℤ_p)`. The neighbours `g ν(p)⁻¹ o` and
`g k ν(p)⁻¹ o` of `g o` are equal if and only if `k` preserves the filtration of `ν` modulo `p`. -/
theorem mk_eq_mk_mul_iff {ν} (hν : ν ∈ H.minuscule) (hk : k ∈ H.conjClassStabilizer ℤ_[p]) :
    (QuotientGroup.mk (g * (H.cocharacterAtPrime p ν)⁻¹) : H.Vertex p) =
      QuotientGroup.mk (g * k.rationalize * (H.cocharacterAtPrime p ν)⁻¹) ↔
        k.map toZMod ∈ H.parabolic (ZMod p) ν := by
  -- Both say that the conjugate of `k` by `c = ν(p)` is integral.
  set c : GL _ ℚ_[p] := H.cocharacterAtPrime p ν
  calc _ ↔ c * k.rationalize * c⁻¹ ∈ H.padicIntegralGroup p := by simp [QuotientGroup.eq, mul_assoc]
    _ ↔ H.MapsFiltration ν ν k (.span {↑p}) :=
        good.cocharacter_conj_mem_map_iff hν hν hk (IsFractionRing.injective ..) (by simp)
    _ ↔ k ∈ H.parabolic _ ν (.span {↑p}) := (and_iff_right hk.1).symm
    _ ↔ _ := (map_mem_parabolic_iff (ker_toZMod.trans maximalIdeal_eq_span_p) hk.1).symm

/-- The neighbours below `g o` embed in the flag variety `G(𝔽_p) / P(𝔽_p)`: for `k, k' ∈ G(ℤ_p)`,
the vertices `g k μ(p)⁻¹ o` and `g k' μ(p)⁻¹ o` are equal if and only if `k` and `k'` give the same
flag modulo `p`. -/
theorem mk_mul_stepDown_eq_iff (hk : k ∈ H.conjClassStabilizer ℤ_[p])
    (hk' : k' ∈ H.conjClassStabilizer ℤ_[p]) :
    (↑(g * k.rationalize * H.stepDown p) : H.Vertex p) = ↑(g * k'.rationalize * H.stepDown p) ↔
      (k.map toZMod : H.Flag (ZMod p)) = k'.map toZMod := by
  -- Both say that `k⁻¹ k'` preserves the filtration of `μ` modulo `p`.
  have hu := mul_mem (inv_mem hk) hk'
  calc _ ↔ (k⁻¹ * k').map toZMod ∈ H.parabolic (ZMod p) H.μ := by
        simpa [cocharacter_neg, mul_assoc] using
          good.mk_eq_mk_mul_iff (g := g * k.rationalize) H.mem_minuscule hu
    _ ↔ (k⁻¹ * k').map toZMod ∈ H.triangularMod H.μ ⊥ := and_iff_right (H.map_mem_autGroup _ hu.1)
    _ ↔ _ := by rw [QuotientGroup.eq, map_mul, map_inv]

/-! ### Reduction to the flag variety -/

/-- There is a map from vertices to flags over `𝔽_p` that is injective on the neighbours below `g o`
and takes `g k μ(p)⁻¹ o` to the flag of `k` modulo `p`, for `k ∈ G(ℤ_p)`. -/
theorem exists_injOn_flag (g : GL (Fin n) ℚ_[p]) : ∃ φ : H.Vertex p → H.Flag (ZMod p),
    (H.neighborsBelow ↑g).InjOn φ ∧ ∀ k ∈ H.conjClassStabilizer ℤ_[p],
      φ ↑(g * k.rationalize * H.stepDown p) = k.map toZMod := by
  let G := H.conjClassStabilizer ℤ_[p]
  let vertex (k : G) : H.Vertex p := ↑(g * k.1.rationalize * H.stepDown p)
  let flag (k : G) : H.Flag (ZMod p) := k.1.map toZMod
  obtain ⟨φ, factors⟩ : ∃ φ, flag = φ ∘ vertex :=
    (Function.factorsThrough_iff _).1 fun k k' ↦ (good.mk_mul_stepDown_eq_iff k.2 k'.2).1
  have value (k) (hk : k ∈ G) : φ ↑(g * k.rationalize * H.stepDown p) = k.map toZMod :=
    (congrFun factors ⟨k, hk⟩).symm
  refine ⟨φ, ?_, value⟩
  rintro _ ⟨a, same, rfl⟩ _ ⟨a', same', rfl⟩ eq
  obtain ⟨k, hk, rfl⟩ := Vertex.exists_eq_mul same
  obtain ⟨k', hk', rfl⟩ := Vertex.exists_eq_mul same'
  rwa [value k hk, value k' hk', ← good.mk_mul_stepDown_eq_iff hk hk'] at eq

/-- **Big cells reduce to big cells.** Let `φ` take each neighbour `g k μ(p)⁻¹ o` to the flag of
`c k` modulo `p`. Then it maps the big cell of `g μ(p) o` onto the translate by `c` of the big cell
of the flag variety over `𝔽_p`. -/
theorem image_bigCell {φ : H.Vertex p → H.Flag (ZMod p)} {c}
    (value : ∀ k ∈ H.conjClassStabilizer ℤ_[p],
      φ ↑(g * k.rationalize * H.stepDown p) = ↑(c * k.map toZMod)) :
    φ '' H.bigCell ↑g ↑(g * (H.stepDown p)⁻¹) = H.flagCell c := by
  refine subset_antisymm ?_ (Set.range_subset_iff.2 fun Y ↦ ?_)
  · -- An element `k` that fixes `μ(p) o` preserves the opposite filtration modulo `p`, so it is
    -- `exp (Z) m` with `m` in the Levi subgroup.
    rintro _ ⟨_, ⟨a, same, fixed, rfl⟩, rfl⟩
    obtain ⟨k, hk, rfl⟩ := Vertex.exists_eq_mul same
    obtain ⟨Z, m, levi, eq : H.translation Z * m = k.map toZMod⟩ :=
      exists_translation_mul_eq (good.map toZMod)
        ((good.mk_eq_mk_mul_iff H.opposite.mem_minuscule hk).1 fixed.symm)
    use Z
    rw [value k hk, ← eq, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ (levi_le_parabolic levi).2]
  · -- The exponential `k` of a lift of `Y` to `ℤ_p` fixes `o` and `μ(p) o`.
    let k : GL (Fin n) ℤ_[p] := H.translation (ZMod.cast ∘ Y)
    have hk : k ∈ H.conjClassStabilizer ℤ_[p] := translation_mem_classStabilizer
    have reduction : k.map toZMod = H.translation Y := by
      simp [k, map_translation good, Function.comp_def, ZMod.ringHom_map_cast]
    have fixed : (↑(g * (H.stepDown p)⁻¹) : H.Vertex p) = ↑(g * k.rationalize * (H.stepDown p)⁻¹) :=
      (good.mk_eq_mk_mul_iff H.opposite.mem_minuscule hk).2
        (map_mem_parabolic _ translation_mem_parabolic_neg)
    refine ⟨_, ⟨_, QuotientGroup.mk_mul_of_mem g ⟨k, hk, rfl⟩, fixed.symm, rfl⟩, ?_⟩
    rw [value k hk, reduction]

/-! ### Counting neighbours -/

/-- A vertex has fewer than `2 p ^ d` neighbours below it. -/
theorem encard_neighborsBelow_lt_two_mul : (H.neighborsBelow x).encard < (2 * p ^ d : ℕ) := by
  -- They embed in the set of the flags `k P` over `𝔽_p`, for `k ∈ G(𝔽_p)`.
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨φ, injective, value⟩ := good.exists_injOn_flag g
  have maps :
      (H.neighborsBelow ↑g).MapsTo φ (QuotientGroup.mk '' H.conjClassStabilizer (ZMod p)) := by
    rintro _ ⟨a, same, rfl⟩
    obtain ⟨k, hk, rfl⟩ := Vertex.exists_eq_mul same
    exact ⟨_, map_mem_classStabilizer toZMod hk, (value k hk).symm⟩
  grw [Set.encard_le_encard_of_injOn maps injective, ← (Set.toFinite _).cast_ncard_eq, Nat.cast_lt]
  simpa using ncard_flags_lt (H := H) (good.map toZMod)

/-- A vertex has fewer than `p ^ (d + 1)` neighbours below it. -/
theorem encard_neighborsBelow_lt : (H.neighborsBelow x).encard < (p ^ (d + 1) : ℕ) := by
  grw [good.encard_neighborsBelow_lt_two_mul, pow_succ', (Fact.out : p.Prime).two_le]

/-- A vertex `x` has fewer than `p ^ (d + 1)` neighbours above it, that is, vertices `z` with `x`
below `z`. -/
theorem encard_above_lt : {z | x ∈ H.neighborsBelow z}.encard < (p ^ (d + 1) : ℕ) := by
  -- They are neighbours below for `-μ`, which has the same vertices and the inverse step down.
  have same : H.opposite.padicIntegralGroup p = H.padicIntegralGroup p :=
    congrArg Subgroup.mapRat opposite_conjClassStabilizer
  let e := Subgroup.quotientEquivOfEq same
  have subset : {z | x ∈ H.neighborsBelow z} ⊆ e '' H.opposite.neighborsBelow (e.symm x) := by
    intro z hz
    obtain ⟨g, rfl, rfl⟩ := mem_neighborsBelow_iff.1 hz
    rw [← cocharacter_neg]
    exact ⟨_, ⟨g, rfl, rfl⟩, rfl⟩
  grw [subset, Set.encard_image_le]
  exact encard_neighborsBelow_lt good

theorem finite_bigCell : (H.bigCell x z).Finite :=
  (Set.finite_of_encard_le_coe good.encard_neighborsBelow_lt.le).subset
    bigCell_subset_neighborsBelow

/-- The big cell of a neighbour `z` above `x` has `p ^ d` points. -/
theorem ncard_bigCell (hz : x ∈ H.neighborsBelow z) : (H.bigCell x z).ncard = p ^ d := by
  obtain ⟨g, rfl, rfl⟩ := mem_neighborsBelow_iff.1 hz
  obtain ⟨φ, injective, value⟩ := good.exists_injOn_flag g
  rw [← (injective.mono bigCell_subset_neighborsBelow).ncard_image,
    good.image_bigCell (c := 1) (by simpa only [one_mul]),
    Set.ncard_range_of_injective (mk_mul_translation_injective (good.map toZMod) 1)]
  simp

/-- **Most neighbours lie in the big cell**: for a neighbour `z` above `x`, fewer than `p ^ d` of
the neighbours below `x` are not opposite to `z`. -/
theorem encard_diff_bigCell_lt (hz : x ∈ H.neighborsBelow z) :
    (H.neighborsBelow x \ H.bigCell x z).encard < (p ^ d : ℕ) := by
  refine lt_of_add_lt_add_right (a := (H.bigCell x z).encard) ?_
  rw [Set.encard_sdiff_add_encard_of_subset bigCell_subset_neighborsBelow,
    ← good.finite_bigCell.cast_ncard_eq, good.ncard_bigCell hz, ← Nat.cast_add, ← two_mul]
  exact good.encard_neighborsBelow_lt_two_mul

variable (hz : x ∈ H.neighborsBelow z) (hz' : x ∈ H.neighborsBelow z')
include hz hz'

/-- **Two big cells differ in many points**: for distinct neighbours `z` and `z'` above `x`, at
least `p ^ d / (n p)` points of the big cell of `z'` lie outside the big cell of `z`. -/
theorem pow_le_mul_ncard_bigCell_diff (ne : z' ≠ z) :
    p ^ d ≤ n * p * (H.bigCell x z' \ H.bigCell x z).ncard := by
  -- The two cells reduce to the big cell of the flag variety and to its translate by some
  -- `k ∈ G(ℤ_p)` that is not in the opposite parabolic subgroup modulo `p`.
  obtain ⟨g, rfl, z'_eq⟩ := mem_neighborsBelow_iff.1 hz'
  obtain ⟨a, same, z_eq⟩ := mem_neighborsBelow_iff.1 hz
  obtain ⟨k, hk, rfl⟩ := Vertex.exists_eq_mul same
  obtain ⟨φ, -, value⟩ := good.exists_injOn_flag g
  have first : φ '' H.bigCell ↑g z' = H.flagCell 1 := by
    rw [← z'_eq]
    exact good.image_bigCell (by simpa only [one_mul])
  have second : φ '' H.bigCell ↑g z = H.flagCell (k.map toZMod) := by
    rw [← z_eq, ← same]
    exact good.image_bigCell fun u hu ↦ by simpa [mul_assoc] using value _ (mul_mem hk hu)
  have outside : k.map toZMod ∉ H.parabolic (ZMod p) (-H.μ) := by
    rwa [← good.mk_eq_mk_mul_iff (g := g) H.opposite.mem_minuscule hk, z_eq, z'_eq]
  calc p ^ d ≤ n * p * (φ '' H.bigCell ↑g z' \ φ '' H.bigCell ↑g z).ncard := by
        simpa only [Nat.card_zmod, first, second] using
          pow_le_mul_ncard_flagCell_diff (good.map toZMod) (H.map_mem_autGroup _ hk.1) outside
    _ ≤ _ := by
        grw [Set.ncard_le_ncard (Set.subset_image_sdiff ..),
          Set.ncard_image_le good.finite_bigCell.sdiff]

/-- If `z` and `z'` are neighbours above `x` and the big cell of `z'` is contained in that of `z`,
then `z = z'`. -/
theorem eq_of_bigCell_subset (subset : H.bigCell x z' ⊆ H.bigCell x z) : z = z' := by
  by_contra ne
  simpa [Set.sdiff_eq_empty.2 subset,
    NeZero.ne p] using good.pow_le_mul_ncard_bigCell_diff hz hz' (Ne.symm ne)

end ChevalleyLattice.IsLargeCharacteristic
