import Lib.LinearAlgebra.Spectrum.MinimalDegree
import New.Period.IntegralModel.Different
import Lib.Chevalley.Witt.Lattice
import Lib.Chevalley.Hodge.Displacement
import New.Period.IntegralModel.Component

/-!
# The Hecke neighbour of least Jacobian

This file singles out, among the `p`-power Hecke translates of a point, the one that will be its
quotient by the canonical subgroup. `T` is the tower of congruence covers of a Shimura variety of
dimension `N`, with coordinates `θ` of weight `k` on its lowest level and Hodge cocharacter `μ`, and
`v` is a place over a large prime `p` of good reduction that splits the group `G`, a CM base point
and its data (`SplitPrime`; `Frobenius.Main` lists the conditions). The translates are indexed by
*vertices*, cosets of `G(ℤ_p)` in `GL_n(ℚ_p)`; `o` is the coset of `1`, and `g μ(p)⁻¹ o` lies
*below* `g o`. At a point `ξ` over `v` in a valued field, `|x|` is the largest valuation of the
coordinates `θ_x` of the translate at `x`.

Let `ξ` be integral, and `z = ψ o` for a symmetry `ψ` that is *integral away from* `p`, that is,
integral and `1` modulo the level `T.M` at each prime `l ≠ p` (`integralAwayGroup`).
If `x` is below `z`, then `|p| ^ (N k) |x| ≤ |z|` (`pow_mul_norm_le_of_mem_below`), as fewer
than `p ^ (N + 1)` vertices lie below `z` and the logarithmic different divides the degree. At
equality, when the map from `x` to `z` has the Jacobian of a lift of Frobenius, `z` is the
*parent* and `x` a *child* (`IsExtremalNeighbour`).
For an ordinary elliptic curve `E` the orbit of `o` is the tree of
`p`-isogenies, the parent is `E / C` for the canonical subgroup `C`, and the children are the `p`
other quotients. In general (`IsExtremalNeighbour.mem_bigCell`) a child of `o` is opposite to a
parent of `o`: they are `g μ(p)⁻¹ o` and `g μ(p) o` for one `g` with `g o = o`. For if a vertex
below `o` is not opposite the parent, `p ^ (2 N)` does not divide the number of its conjugates over
the parent, so the bound for the composite of the two maps gains a factor `p`
(`IsExtremalNeighbour.pow_mul_norm_le_of_notMem_bigCell`). `Frobenius.GenericPoint` and
`Frobenius.HasseForm` are among the files that use these results.
-/

open Matrix MulAction

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {Ω Ω' : Type} [Field Ω] [Field Ω'] {O : ValuationSubring Ω}
  {ξ : T.Point Ω} {ξ' : T.Point Ω'} {ψ χ κ : T.Symmetry} {a : ℕ} {b : T.κ}

/-! ### The action on the vertices -/

namespace SplitFrame

variable {e : T.SplitFrame v} {x y z : e.Vertex p}

/-- A symmetry acts on a vertex by left multiplication with its component at `p`. -/
theorem smul_mk (g : GL (Fin n) ℚ_[p]) :
    ψ • (↑g : e.Vertex p) = ↑(e.localComponent ψ * g) := rfl

/-- Symmetries preserve the relation 'below': replace `g` in its definition by `ψ g`. -/
@[simp] theorem smul_mem_neighborsBelow_iff :
    ψ • y ∈ e.neighborsBelow (ψ • x) ↔ y ∈ e.neighborsBelow x :=
  (mul_left_surjective (e.localComponent ψ)).exists.trans <| exists_congr fun g ↦ by
    simp only [mul_assoc, ← smul_mk, smul_left_cancel_iff]

/-- Symmetries preserve big cells: replace `g` in their definition by `ψ g`. -/
@[simp] theorem smul_mem_bigCell_iff :
    ψ • y ∈ e.bigCell (ψ • x) (ψ • z) ↔ y ∈ e.bigCell x z :=
  (mul_left_surjective (e.localComponent ψ)).exists.trans <| exists_congr fun g ↦ by
    simp only [mul_assoc, ← smul_mk, smul_left_cancel_iff]

/-- A symmetry fixes the base vertex if and only if its component at `p` lies in `G(ℤ_p)`. -/
theorem smul_baseVertex_eq_iff :
    ψ • e.baseVertex = e.baseVertex ↔ e.localComponent ψ ∈ e.padicIntegralGroup p := by
  simp [smul_mk, QuotientGroup.eq]

end SplitFrame

namespace SplitPrime

open CongruenceTower.SplitFrame

variable [T.GoodReduction v] (e : T.SplitPrime v) {x y z : e.Vertex p}

/-! ### Symmetries that are integral at `p` -/

/-- A symmetry fixes the base vertex if and only if it is integral at `p`. -/
theorem smul_baseVertex_eq_iff_mem_integralGroup :
    ψ • e.baseVertex = e.baseVertex ↔ ψ ∈ T.integralGroup p :=
  smul_baseVertex_eq_iff.trans e.localComponent_mem_padicIntegralGroup_iff

/-- A symmetry that is integral away from `p` fixes the base vertex if and only if it
is a deck map. -/
theorem smul_baseVertex_eq_iff_mem_deckGroup (hκ : κ ∈ T.integralAwayGroup p) :
    κ • e.baseVertex = e.baseVertex ↔ κ ∈ T.deckGroup :=
  e.smul_baseVertex_eq_iff_mem_integralGroup.trans
    ⟨(mem_deckGroup_of_mem_integralGroup · hκ), (deckGroup_le_integralGroup ·)⟩

/-- Let `ψ` be integral at `p`. If the base vertex `o` lies below `χ o`, then it lies
below `ψ⁻¹ χ ψ o`. -/
theorem conj_smul_baseVertex_mem (hψ : ψ ∈ T.integralGroup p)
    (hχ : e.baseVertex ∈ e.neighborsBelow (χ • e.baseVertex)) :
    e.baseVertex ∈ e.neighborsBelow ((ψ⁻¹ * χ * ψ) • e.baseVertex) := by
  rwa [← smul_mem_neighborsBelow_iff (ψ := ψ), mul_smul, mul_smul, smul_inv_smul,
    e.smul_baseVertex_eq_iff_mem_integralGroup.2 hψ]

/-! ### The coordinates at the vertices -/

/-- Two symmetries that are integral away from `p` and move the base vertex to the same vertex
differ by a deck map. -/
theorem inv_mul_mem_deckGroup (hψ : ψ ∈ T.integralAwayGroup p) (hχ : χ ∈ T.integralAwayGroup p)
    (eq : χ • e.baseVertex = ψ • e.baseVertex) : ψ⁻¹ * χ ∈ T.deckGroup :=
  (e.smul_baseVertex_eq_iff_mem_deckGroup (mul_mem (inv_mem hψ) hχ)).1
    (by rw [mul_smul, eq, inv_smul_smul])

/-- The coordinates `θ_x` at the vertex `x`. For `x = ψ o`, with `ψ` in `integralAwayGroup`, they
are the translates `ψ θ` of the projective coordinates `θ` of the lowest level (`baseModel`),
whichever `ψ` is taken (`coordAt_smul_baseVertex`). At the vertices outside this orbit they are
zero. At a point `ξ` their largest valuation is written `|x|`; for `x = ψ o` it is the norm of
`ξ ψ`. -/
def coordAt : e.Vertex p → T.κ → T.formRing :=
  Function.extend (fun ψ : T.integralAwayGroup p ↦ ψ.1 • e.baseVertex) (·.1 • T.coord) 0

variable (x) in
/-- The coordinates vanish outside the orbit of the base vertex. -/
theorem coordAt_eq_zero_or_mem_orbit :
    e.coordAt x = 0 ∨ x ∈ orbit (T.integralAwayGroup p) e.baseVertex :=
  (em _).symm.imp_left (Function.extend_apply' _ _ _)

section

variable (hψ : ψ ∈ T.integralAwayGroup p)
include hψ

/-- If `ψ` is integral away from `p`, the coordinates at `ψ o` are `ψ θ`. -/
theorem coordAt_smul_baseVertex : e.coordAt (ψ • e.baseVertex) = ψ • T.coord := by
  -- Two symmetries that lead to the same vertex differ by a deck map, which fixes `θ`.
  have factors (χ χ' : T.integralAwayGroup p) (eq : χ.1 • e.baseVertex = χ'.1 • e.baseVertex) :
      χ.1 • T.coord = χ'.1 • T.coord := funext fun b ↦ by
    simpa [mul_smul, inv_smul_eq_iff] using!
      smul_coord_of_mem_deckGroup (e.inv_mul_mem_deckGroup χ'.2 χ.2 eq) b
  exact Function.FactorsThrough.extend_apply factors _ ⟨ψ, hψ⟩

/-- A symmetry `ψ` that is integral away from `p` takes `θ_x` to `θ_(ψ x)`. -/
theorem smul_coordAt : ψ • e.coordAt x b = e.coordAt (ψ • x) b := by
  by_cases reached : x ∈ orbit (T.integralAwayGroup p) e.baseVertex
  · obtain ⟨⟨χ, hχ⟩, rfl : χ • _ = x⟩ := reached
    rw [← mul_smul, e.coordAt_smul_baseVertex hχ, e.coordAt_smul_baseVertex (mul_mem hψ hχ),
      mul_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
  · -- Outside the orbit both sides are zero.
    have unreached : ψ • x ∉ orbit (T.integralAwayGroup p) e.baseVertex :=
      mt (by simpa [Subgroup.smul_def] using mem_orbit_of_mem_orbit ⟨ψ, hψ⟩⁻¹ ·) reached
    simp [(e.coordAt_eq_zero_or_mem_orbit x).resolve_right reached,
      (e.coordAt_eq_zero_or_mem_orbit _).resolve_right unreached]

/-- If `ψ` is integral away from `p`, then `|ψ x|` at `ξ` is `|x|` at the translate `ξ ψ`. So
`|ψ o|` is the norm of `ξ ψ`. -/
theorem norm_coordAt_smul :
    ξ.norm O (e.coordAt (ψ • x)) = (ξ.translate ψ).norm O (e.coordAt x) := by
  simp [Point.norm, e.smul_coordAt hψ]

end

@[simp] theorem coordAt_baseVertex : e.coordAt e.baseVertex = T.coord := by
  simpa using e.coordAt_smul_baseVertex (one_mem _)

/-- The vertices of nonzero norm are those in the orbit of the base vertex. -/
theorem norm_coordAt_ne_zero_iff :
    ξ.norm O (e.coordAt x) ≠ 0 ↔ x ∈ orbit (T.integralAwayGroup p) e.baseVertex := by
  refine ⟨fun ne ↦ (e.coordAt_eq_zero_or_mem_orbit x).resolve_left fun zero ↦ ?_, ?_⟩
  · simp [Point.norm, zero, maxValue] at ne
  · rintro ⟨⟨ψ, hψ⟩, rfl : ψ • _ = x⟩
    simpa [e.norm_coordAt_smul hψ] using Point.norm_ne_zero

theorem isHomogeneous_coordAt : IsHomogeneous 1 (e.coordAt x b) := by
  obtain zero | ⟨⟨ψ, hψ⟩, rfl : ψ • _ = x⟩ := e.coordAt_eq_zero_or_mem_orbit x
  · exact zero ▸ zero_mem _
  · exact e.coordAt_smul_baseVertex hψ ▸ (isHomogeneous_coord b).smul ψ

/-- A deck map fixes the base vertex. -/
theorem smul_baseVertex_of_mem (hκ : κ ∈ T.deckGroup) :
    κ • e.baseVertex = e.baseVertex :=
  e.smul_baseVertex_eq_iff_mem_integralGroup.2 (deckGroup_le_integralGroup hκ)

/-- The number of conjugates under inertia of a vertex below `o` is not divisible by `p ^ (N + 1)`.
The reason is that they lie below `o`, so that their number is less than this power. -/
theorem not_dvd_index_stabilizer_of_mem_below {O}
    (hx : x ∈ e.neighborsBelow e.baseVertex) :
    ¬ p ^ (D.dim + 1) ∣ (MulAction.stabilizer (T.placeInertia O) x).index :=
  not_dvd_index_stabilizer
    (fun ⟨κ, hκ, _⟩ ↦ e.smul_baseVertex_of_mem hκ ▸ (smul_mem_neighborsBelow_iff (ψ := κ)).2 hx)
    e.isLargeCharacteristic.encard_neighborsBelow_lt

/-- If `k` does not divide the number of conjugates of a vertex `x` under inertia, it does not
divide that of the coordinates `θ_x`, since what fixes `x` fixes `θ_x`. -/
theorem not_dvd_index_stabilizer_coordAt {O} {k : ℕ}
    (few : ¬ k ∣ (MulAction.stabilizer (T.placeInertia O) x).index) :
    ¬ k ∣ (MulAction.stabilizer (T.placeInertia O) (e.coordAt x)).index :=
  mt (·.trans <| Subgroup.index_dvd_of_le fun ⟨_, inertia⟩ fixes ↦ funext fun b ↦
    (e.smul_coordAt (deckGroup_le_integralAwayGroup inertia.1)).trans
      congr(e.coordAt $fixes b)) few

/-- If `p ^ (a + 1)` does not divide the number of conjugates of a vertex `x` under inertia at any
place of the function field, then `p ^ (a k) θ_x` is integral over the ring of each chart
(`allIntegralForms`), for `k` the weight. -/
theorem pow_mul_coordAt_mem_allIntegralForms
    (few : ∀ O, ¬ p ^ (a + 1) ∣ (MulAction.stabilizer (T.placeInertia O) x).index) :
    p ^ (a * T.weight) * e.coordAt x b ∈ T.allIntegralForms v := by
  replace few (O) := e.not_dvd_index_stabilizer_coordAt (few O)
  obtain zero | ⟨⟨ψ, hψ⟩, rfl : ψ • _ = x⟩ := e.coordAt_eq_zero_or_mem_orbit x
  · simp [zero]
  · rw [e.coordAt_smul_baseVertex hψ] at few ⊢
    simpa using pow_mul_smul_mem_of_not_dvd_index (fun _ ↦ few _)
      (coord_mem_allIntegralForms b) (isHomogeneous_coord b)

/-- Let `p ^ (a + 1)` not divide these numbers of conjugates of `x`, and let `ψ` be
integral away from `p`. Then `|p| ^ (a k) |ψ x| ≤ |ψ o|` at each integral point `ξ`, as the norm of
the translate `ξ ψ` bounds the integral forms of degree one there. -/
theorem pow_mul_norm_coordAt_le (above : ξ.IsIntegralOver v O) (hψ : ψ ∈ T.integralAwayGroup p)
    (few : ∀ V, ¬ p ^ (a + 1) ∣ (MulAction.stabilizer (T.placeInertia V) x).index) :
    O.valuation p ^ (a * T.weight) * ξ.norm O (e.coordAt (ψ • x)) ≤
      ξ.norm O (e.coordAt (ψ • e.baseVertex)) := by
  simp only [e.norm_coordAt_smul hψ, coordAt_baseVertex]
  exact (above.translate _).pow_mul_norm_le (fun _ ↦ e.isHomogeneous_coordAt)
    fun _ ↦ e.pow_mul_coordAt_mem_allIntegralForms few

/-- The scaled coordinate `p ^ (N k) θ_x` with the index `b`: the coordinate at the vertex `x`
(`coordAt`) times `p ^ (N k)`, for `N` the dimension and `k` the weight. For `x` below the base
vertex these are integral forms, and `x` is a child (`IsExtremalNeighbour`) at an integral point
`ξ` exactly if their largest valuation is `|ξ|`. -/
def scaledCoordAt (x : e.Vertex p) (b : T.κ) :
    T.formRing := p ^ (D.dim * T.weight) * e.coordAt x b

theorem isHomogeneous_scaledCoordAt : IsHomogeneous 1 (e.scaledCoordAt x b) :=
  e.isHomogeneous_coordAt.natCast_pow_mul p _

/-- The largest valuation of a scaled coordinate at `x` is `|p| ^ (N k) |x|`. -/
theorem norm_scaledCoordAt : ξ.norm O (e.scaledCoordAt x) =
    O.valuation p ^ (D.dim * T.weight) * ξ.norm O (e.coordAt x) :=
  Point.norm_pow_mul ..

/-- A deck map `κ` takes the scaled coordinates at `x` to those at `κ x`. -/
theorem smul_scaledCoordAt (hκ : κ ∈ T.deckGroup) :
    κ • e.scaledCoordAt x b = e.scaledCoordAt (κ • x) b := by
  simp [scaledCoordAt, e.smul_coordAt (deckGroup_le_integralAwayGroup hκ)]

/-- The scaled coordinates at a vertex below the base vertex are integral forms. -/
theorem scaledCoordAt_mem_allIntegralForms (hx : x ∈ e.neighborsBelow e.baseVertex) :
    e.scaledCoordAt x b ∈ T.allIntegralForms v :=
  e.pow_mul_coordAt_mem_allIntegralForms fun _ ↦ e.not_dvd_index_stabilizer_of_mem_below hx

/-- The divided coordinate `θ_z / p ^ (N k)` with the index `b`: the coordinate at the vertex `z`
(`coordAt`) over `p ^ (N k)`, for `N` the dimension and `k` the weight. At a point `ξ` where `z`
plays the part of the quotient by the canonical subgroup (`IsExtremalNeighbour`), the largest
valuation of these forms is `|ξ|`. -/
def dividedCoordAt (z : e.Vertex p) (b : T.κ) : T.formRing :=
  (p ^ (D.dim * T.weight) : algebraicClosure ℚ ℂ)⁻¹ • e.coordAt z b

@[simp] theorem apply_dividedCoordAt :
    ξ (e.dividedCoordAt z b) = ξ (e.coordAt z b) / p ^ (D.dim * T.weight) := by
  simpa [dividedCoordAt, div_eq_inv_mul] using map_inv_natCast_smul ξ.toRingHom
    (algebraicClosure ℚ ℂ) Ω (p ^ (D.dim * T.weight)) (e.coordAt z b)

theorem isHomogeneous_dividedCoordAt : IsHomogeneous 1 (e.dividedCoordAt z b) :=
  SMulMemClass.smul_mem _ e.isHomogeneous_coordAt

theorem smul_dividedCoordAt (hκ : κ ∈ T.deckGroup) :
    κ • e.dividedCoordAt z b = e.dividedCoordAt (κ • z) b := by
  simpa [dividedCoordAt, ← e.smul_coordAt (deckGroup_le_integralAwayGroup hκ)] using
    map_inv_natCast_smul (MulSemiringAction.toRingHom _ T.formRing κ) (algebraicClosure ℚ ℂ)
      (algebraicClosure ℚ ℂ) (p ^ (D.dim * T.weight)) _

/-- Let `ψ` be integral away from `p`. At an integral point over `v`, if `x` lies below `z = ψ o`,
then `|p| ^ (N k) |x| ≤ |z|`, for `N` the dimension, `k` the weight and `|x|` the largest valuation
of the `θ_x`. This is the bound 'the different divides the degree' for the Hecke map. -/
theorem pow_mul_norm_le_of_mem_below (above : ξ.IsIntegralOver v O)
    (hψ : ψ ∈ T.integralAwayGroup p) (hx : x ∈ e.neighborsBelow (ψ • e.baseVertex)) :
    O.valuation p ^ (D.dim * T.weight) * ξ.norm O (e.coordAt x) ≤
      ξ.norm O (e.coordAt (ψ • e.baseVertex)) := by
  obtain ⟨x, rfl⟩ := MulAction.surjective ψ x
  exact e.pow_mul_norm_coordAt_le above hψ fun _ ↦
    e.not_dvd_index_stabilizer_of_mem_below (smul_mem_neighborsBelow_iff.1 hx)

/-! ### Extremal neighbours -/

/-- At the integral point `ξ` the vertex `z` is a parent and `x` a child: `x` lies below `z` and
`|z| = |p| ^ (N k) |x|`, which is equality in `pow_mul_norm_le_of_mem_below`. So the Hecke
map from `x` to `z` has the least possible Jacobian, that of a lift of Frobenius. For an ordinary
point of a modular curve, `z` is the quotient of `x` by its canonical subgroup. The notion serves on
the orbit of `o`; outside it both norms are zero. -/
@[mk_iff] structure IsExtremalNeighbour (O : ValuationSubring Ω) (ξ : T.Point Ω)
    (z x : e.Vertex p) : Prop extends ξ.IsIntegralOver v O where
  mem_neighborsBelow : x ∈ e.neighborsBelow z
  /-- Equality in the bound of the different. -/
  norm_eq : ξ.norm O (e.coordAt z) = O.valuation p ^ (D.dim * T.weight) * ξ.norm O (e.coordAt x)

namespace IsExtremalNeighbour

variable {e}

/-- Let `ψ` be integral away from `p`. Then `z` is a parent of `x` at the translate `ξ ψ` if and
only if `ψ z` is one of `ψ x` at `ξ`. -/
theorem translate_iff (hψ : ψ ∈ T.integralAwayGroup p) :
    e.IsExtremalNeighbour O (ξ.translate ψ) z x ↔ e.IsExtremalNeighbour O ξ (ψ • z) (ψ • x) := by
  have integral_iff : (ξ.translate ψ).IsIntegralOver v O ↔ ξ.IsIntegralOver v O :=
    ⟨fun h ↦ by simpa [← Point.translate_mul] using h.translate ψ⁻¹, (·.translate ψ)⟩
  simp only [isExtremalNeighbour_iff, integral_iff, smul_mem_neighborsBelow_iff,
    e.norm_coordAt_smul hψ]

/-- The relation does not change if the point is rescaled or its valued field is extended: let `ξ`
be the image of `ξ'` under the map `f` of fields, up to a scalar. -/
theorem comap_iff {f : Ω' →+* Ω} (multiple : ξ.IsMultiple (ξ'.map f)) :
    e.IsExtremalNeighbour (O.comap f) ξ' z x ↔ e.IsExtremalNeighbour O ξ z x := by
  -- The norms of families of forms of degree one compare alike at the two points.
  have le_iff {F G} (hF : ∀ b, IsHomogeneous 1 (F b)) (hG : ∀ b, IsHomogeneous 1 (G b)) :
      ξ'.norm (O.comap f) F ≤ ξ'.norm (O.comap f) G ↔ ξ.norm O F ≤ ξ.norm O G := by
    simp only [Point.norm_le_iff, Point.le_norm_iff, multiple.valuation_comap_le_iff (hF _) (hG _)]
  -- The equation says that the coordinates at `z` and the scaled ones at `x` have the same norm.
  simp only [isExtremalNeighbour_iff, multiple.isIntegralOver_comap_iff, ← norm_scaledCoordAt,
    le_antisymm_iff, le_iff, isHomogeneous_coordAt, isHomogeneous_scaledCoordAt, implies_true]

variable (h : e.IsExtremalNeighbour O ξ z x)
include h

/-- A parent lies in the orbit of the base vertex if and only if its child does. -/
theorem mem_orbit_iff : z ∈ orbit (T.integralAwayGroup p) e.baseVertex ↔
    x ∈ orbit (T.integralAwayGroup p) e.baseVertex := by
  have := ξ.charZero
  simp [← e.norm_coordAt_ne_zero_iff (O := O) (ξ := ξ), h.norm_eq, NeZero.ne p]

omit h in
/-- **Outside the big cell the bound gains a factor `p`.** Let `z = g μ(p) o`, with `g o = o`, be a
parent of `o` at the point `ξ` (`IsExtremalNeighbour`, the analogue of the quotient by the canonical
subgroup). Let `y` be a neighbour below `o` that is not of the form `g μ(p)⁻¹ o` for such a `g`
(`bigCell`). Then `|p| ^ (N k) |y| ≤ |p| |ξ|`, where `|y|` is the largest valuation of a coordinate
at `y`, `N` the dimension and `k` the weight; without the parent the bound is `|ξ|`. -/
theorem pow_mul_norm_le_of_notMem_bigCell (parent : e.IsExtremalNeighbour O ξ z e.baseVertex)
    (hy : y ∈ e.neighborsBelow e.baseVertex \ e.bigCell e.baseVertex z) :
    O.valuation p ^ (D.dim * T.weight) * ξ.norm O (e.coordAt y) ≤ O.valuation p * ξ.norm O := by
  -- Bound `|y|` by `|z|` for the two steps from `y` up to `z` at once, by counting conjugates.
  -- Write `z = ψ o`, and move the vertices `z, o, y` by `ψ⁻¹` to `o, x, w`.
  let o := e.baseVertex
  obtain ⟨⟨ψ, hψ⟩, rfl : ψ • o = z⟩ := parent.mem_orbit_iff.2 (mem_orbit_self o)
  obtain ⟨x, hx : ψ • x = o⟩ := MulAction.surjective ψ o
  obtain ⟨w, rfl : ψ • w = y⟩ := MulAction.surjective ψ y
  have below : x ∈ e.neighborsBelow o :=
    (smul_mem_neighborsBelow_iff (ψ := ψ)).1 (by simpa only [hx] using parent.mem_neighborsBelow)
  have hw : w ∈ e.neighborsBelow x \ e.bigCell x o := by
    rwa [Set.mem_sdiff, ← smul_mem_neighborsBelow_iff (ψ := ψ), ← smul_mem_bigCell_iff (ψ := ψ), hx]
  -- Now `x` has fewer than `p ^ (N + 1)` conjugates, and `w` has fewer than `p ^ N` under the
  -- maps that fix `x`, since these keep it outside the cell. The two numbers multiply.
  have outside (κ) (hκ : κ ∈ T.deckGroup) (fixes : κ • x = x) :
      κ • w ∈ e.neighborsBelow x \ e.bigCell x o := by
    rw [← fixes, ← show κ • o = o from e.smul_baseVertex_of_mem hκ]
    simpa using hw
  have few (V) : ¬ p ^ (D.dim + D.dim) ∣ (MulAction.stabilizer (T.placeInertia V) w).index := by
    let I := T.placeInertia V
    have few_x : ¬ p ^ (D.dim + 1) ∣ (MulAction.stabilizer I x).index :=
      e.not_dvd_index_stabilizer_of_mem_below below
    have few_w : ¬ p ^ D.dim ∣ (MulAction.stabilizer (MulAction.stabilizer I x) w).index :=
      not_dvd_index_stabilizer (fun ⟨⟨κ, hκ, _⟩, fixes⟩ ↦ outside κ hκ fixes)
        (e.isLargeCharacteristic.encard_diff_bigCell_lt below)
    exact not_pow_dvd_index_stabilizer Fact.out few_x few_w
  obtain ⟨a, dim⟩ : ∃ a : ℕ, D.dim = a + 1 :=
    Nat.exists_eq_add_one_of_ne_zero fun zero ↦ few ⊤ (by simp [zero])
  -- So `|p| ^ ((N + a) k) |y| ≤ |z| = |p| ^ (N k) |ξ|` with `a = N - 1`. Cancel `|p| ^ (N k)`.
  have := ξ.charZero
  set s := ξ.norm O (e.coordAt (ψ • w))
  have different : O.valuation p ^ ((D.dim + a) * T.weight) * s ≤
      O.valuation p ^ (D.dim * T.weight) * ξ.norm O := by
    rw [← e.coordAt_baseVertex, ← parent.norm_eq]
    exact e.pow_mul_norm_coordAt_le parent.toIsIntegralOver hψ (by rwa [add_assoc, ← dim])
  have cancelled : O.valuation p ^ (a * T.weight) * s ≤ ξ.norm O := by
    simpa [add_mul, pow_add, mul_assoc, zero_lt_iff, NeZero.ne p] using different
  -- Multiply by `|p| ^ k ≤ |p|`.
  have gain : O.valuation p ^ T.weight ≤ O.valuation p :=
    pow_le_of_le_one zero_le parent.valuation_prime_lt_one.le T.weight_pos.ne'
  calc O.valuation p ^ (D.dim * T.weight) * s
      = O.valuation p ^ T.weight * (O.valuation p ^ (a * T.weight) * s) := by
        rw [dim, add_one_mul, pow_add, mul_right_comm, mul_comm]
    _ ≤ O.valuation p * ξ.norm O := by grw [cancelled, gain]

end IsExtremalNeighbour

variable {e} in
/-- **Children are opposite to parents.** If `z` is a parent and `y` a child of `o`, then `y` lies
in the big cell opposite `z`: some `g` has `g o = o`, `g μ(p) o = z` and `g μ(p)⁻¹ o = y`. -/
theorem IsExtremalNeighbour.mem_bigCell (parent : e.IsExtremalNeighbour O ξ z e.baseVertex)
    (child : e.IsExtremalNeighbour O ξ e.baseVertex y) :
    y ∈ e.bigCell e.baseVertex z := by
  -- Otherwise the bound of the different, an equality at `y`, gains a factor `p`.
  by_contra outside
  have le : ξ.norm O ≤ O.valuation p * ξ.norm O := by
    simpa [← child.norm_eq] using
      parent.pow_mul_norm_le_of_notMem_bigCell ⟨child.mem_neighborsBelow, outside⟩
  exact le.not_gt (mul_lt_of_lt_one_left Point.norm_pos child.valuation_prime_lt_one)

/-! ### The base point and the test points -/

/-- **The parent of a test point.** Let `ψ` be one of the `testMaps` of the split prime, maps
integral at `p` whose translates of the base point detect divisibility by `p`. Let `η` be such a
translate up to a rescaling of the coordinates (`IsMultiple`). Let `β` be the Hecke map of the
reflex norm (`torusHecke μ`), which is `μ(p)` up to a unit at `p` and fixes the base point, and put
`γ = ψ⁻¹ β ψ`; it fixes `η` up to a scalar. At `η`, for the valuation ring `v.ring` of `v` in `ℂ`,
the vertex `γ o` is a parent of the base vertex `o` (`IsExtremalNeighbour`, the analogue of the
quotient by the canonical subgroup). The coordinates at `γ o`, divided by `p ^ (N k)` for `N` the
dimension and `k` the weight, are those of `η` times a unit. -/
theorem exists_parent_test {η : T.Point ℂ} {γ : T.Symmetry} (hψ : ψ ∈ e.testMaps)
    (conj : γ = ψ⁻¹ * e.torusHecke e.μ * ψ) (multiple : (T.basePoint.translate ψ).IsMultiple η) :
    e.IsExtremalNeighbour v.ring η (γ • e.baseVertex) e.baseVertex ∧ ∃ c, v.ring.valuation c = 1 ∧
      ∀ b, η (e.dividedCoordAt (γ • e.baseVertex) b) = c * η (T.coord b) := by
  -- The reflex norm `β` is `μ(p)` up to a unit at `p`. So `β o = μ(p) o` and `γ o` lie above `o`.
  let β := e.torusHecke e.μ
  have below_β : e.baseVertex ∈ e.neighborsBelow (β • e.baseVertex) :=
    e.mem_neighborsBelow_iff.2 ⟨1, rfl, QuotientGroup.eq.2
      (by simpa [β, e.cocharacter_neg] using (e.inv_mul_localComponent_mem e.μ).1)⟩
  have below : e.baseVertex ∈ e.neighborsBelow (γ • e.baseVertex) :=
    conj ▸ e.conj_smul_baseVertex_mem (e.mem_integralGroup_of_mem_test ψ hψ) below_β
  -- At the base point `β` multiplies the forms of degree one by some `c` with `|c| = |p| ^ (N k)`.
  obtain ⟨c, size : v.ring.valuation c = v.ring.valuation p ^ (D.dim * T.weight), scale⟩ :=
    e.exists_basePoint_smul_eq
  have unit : v.ring.valuation (c / p ^ (D.dim * T.weight)) = 1 := by simp [size, NeZero.ne p]
  -- The conjugate `γ` does the same at `η`.
  have step : γ ∈ T.integralAwayGroup p := conj ▸ e.conj_mem e.μ ψ hψ
  have above : η.IsIntegralOver v v.ring := (multiple.isIntegralOver_comap_iff (f := .id ℂ)).2
    (e.isIntegralOver_basePoint.translate ψ)
  obtain ⟨u, -, rescale⟩ := multiple
  have value {F} (hF : IsHomogeneous 1 F) : η F = u * T.basePoint (ψ • F) := by
    simpa using rescale 1 F hF
  have coords (b) : η (γ • T.coord b) = c * η (T.coord b) := by
    have form : IsHomogeneous 1 (T.coord b) := isHomogeneous_coord b
    calc η (γ • T.coord b) = u * T.basePoint (β • ψ • T.coord b) := by
          simpa [conj, mul_smul] using value (form.smul γ)
      _ = c * η (T.coord b) := by rw [scale 1 _ (form.smul ψ), pow_one, value form, mul_left_comm]
  -- So `|γ o| = |p| ^ (N k) |η|`.
  refine ⟨⟨above, below, ?_⟩, c / p ^ (D.dim * T.weight), unit, fun b ↦ ?_⟩
  · rw [e.norm_coordAt_smul step, coordAt_baseVertex, Point.norm_eq_mul coords, size]
  · simp [e.coordAt_smul_baseVertex step, coords, mul_div_right_comm]

/-- **The base point is its own canonical quotient.** Let `β` be the Hecke map of the reflex norm,
which fixes the base point and is `μ(p)` up to a unit at `p`. There `β o` is a parent of the base
vertex `o`, as the base point is the test point for `ψ = 1`. -/
theorem isExtremalNeighbour_basePoint :
    e.IsExtremalNeighbour v.ring T.basePoint (e.torusHecke e.μ • e.baseVertex) e.baseVertex :=
  (e.exists_parent_test e.one_mem_test (by simp) ⟨1, one_ne_zero, by simp⟩).1

end SplitPrime

end HermitianDatum.CongruenceTower
