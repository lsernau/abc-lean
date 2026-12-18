import Lib.Curve.PlaneModel.Degree
import Lib.Curve.Differential.LocalCoordinate
import Lib.Curve.PlaneModel.SmallRelation
import Lib.LinearAlgebra.Subspace.Avoidance

/-!
# Local coordinates of bounded degree and height on a plane curve

This file constructs a function of bounded degree and height that is a local coordinate at given
places, that is, whose differential has neither a zero nor a pole there. Let `G(x, y) = 0` be
a plane model of a function field `Ω` of genus `g` over an algebraically closed field `k` of
characteristic zero. An integer polynomial has *size* `e` if its degree is at most `e` and its
`ℓ¹`-norm at most `2 ^ e`. We assume that `G` has size `δ` in the two variables and a set `S` of
constants.

For `δ²` given places, some quotient of polynomials of size `O(δ⁷)` in `x`, `y` and `S` is a local
coordinate at each of them (`exists_small_forall_localCoordinate`). There are many independent
monomials with few poles, so for each place `P` a quotient `u` of two of their Wronskians is a local
coordinate at `P` (`exists_small_localCoordinate`). For a suitable integer `e`, so is `1 / (u - e)`,
and its poles are simple and avoid the given places (`exists_small_simplePoles`). A combination of
these functions with suitable small integer coefficients is a local coordinate at all the places.
The result is used in `New.Corollaries.Mordell.SmallModel`.
-/

open Curve IntermediateField Module Size WithZero Set

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t s : Ω}

/-! ### Sizes of quotients -/

/-- The inverse of a quotient of size `g` has size `g`. -/
theorem Size.inv_mem_smallFractions {V : Set Ω} {g : ℕ} (ht : t ∈ smallFractions g V) :
    t⁻¹ ∈ smallFractions g V := by
  rw [smallFractions_eq_div] at *
  obtain ⟨p, hp, q, hq, rfl⟩ := ht
  exact ⟨q, hq, p, hp, (inv_div ..).symm⟩

/-- A sum of `n` quotients of size `g` has size `n (g + 1)`. -/
theorem Size.sum_mem_smallFractions {V : Set Ω} {g : ℕ} {ι : Type*} {u : ι → Ω}
    (hu : ∀ i, u i ∈ smallFractions g V) (I : Finset ι) :
    ∑ i ∈ I, u i ∈ smallFractions (I.card * (g + 1)) V := by
  induction I using Finset.cons_induction with
  | empty => exact mem_smallFractions_of_mem_smallPolyValues zero_mem_smallPolyValues
  | cons i I _ ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact smallFractions_mono (by lia) subset_rfl (add_mem_smallFractions (hu i) ih)

/-! ### Local coordinates -/

namespace PlaneModel

/-- The degree of a function with at most simple poles is the number of its poles. -/
theorem finrank_eq_card_support [IsAlgClosed k] [IsFunctionField k Ω]
    (simple : ∀ P : Place k Ω, -1 ≤ P.ord s) : finrank k⟮s⟯ Ω = (poles k s).support.card := by
  have one (P) (hP : P ∈ (poles k s).support) : poles k s P = 1 := by grind [poles_apply]
  zify
  simp [← deg_poles_eq_finrank, Divisor.deg_eq_sum, Place.deg_eq_one, Finset.sum_congr rfl one]

variable [CharZero k] {G : MvPolynomial (Fin 2) k} {x y : Ω} {δ : ℕ} {S : Set k}
  (model : IsPlaneModel G x y)
include model

/-- A derivation of the function field with small values on the generators, for bounding Wronskians.
Let `G` have size `δ` over the set `S` of constants: it comes from an integer polynomial of degree
at most `δ` and `ℓ¹`-norm at most `2 ^ δ` in the two variables and `S`. Then some nonzero derivation
over `k` maps `x`, `y` and `S` to values at `x`, `y`, `S` of integer polynomials of size `2 δ`
(`smallPolyValues`). The proof takes `G_y d/dx`, which maps `x` to `G_y`, `y` to `-G_x` and
constants to zero. -/
theorem exists_derivation_mapsTo_smallPolyValues (hG : G ∈ smallPolysOver δ S (Fin 2)) :
    ∃ D : Derivation k Ω Ω, D ≠ 0 ∧
      MapsTo D (planeGenerators S x y) (smallPolyValues (2 * δ) (planeGenerators S x y)) := by
  have := model.isFunctionField
  have dx := model.transcendental.diff_ne_zero
  have simple := model.aeval_pderiv_ne_zero dx
  let g (l : Fin 2) := (G.pderiv l).aeval ![x, y]
  have small (l) : g l ∈ smallPolyValues (2 * δ) (planeGenerators S x y) :=
    mem_smallPolyValues_iff_exists_aeval.2 ⟨_, two_mul δ ▸ pderiv_mem_smallPolysOver_add hG l, rfl⟩
  let D := g 1 • derivation k x
  have D_x : D x = g 1 := by simp [D, derivation_self dx]
  have D_y : D y = -g 0 := by simp [D, g, model.derivation_eq_neg_pderiv_div_pderiv dx, field]
  refine ⟨D, fun zero ↦ simple (D_x.symm.trans (by simp [zero])), ?_⟩
  rintro _ (⟨c, -, rfl⟩ | ⟨l, rfl⟩)
  · simp [zero_mem_smallPolyValues]
  match l with
  | 0 => exact mem_of_eq_of_mem D_x (small 1)
  | 1 => exact mem_of_eq_of_mem D_y (neg_mem_smallPolyValues (small 0))

variable [IsAlgClosed k]

/-- On a plane curve of degree at most `δ` over an algebraically closed field of characteristic
zero, the differential of a nonconstant quotient `t` of size `n` has at most `2 δ² + 6 n δ` zeros
and poles. -/
theorem card_support_divForm_diff_le {n : ℕ}
    (degree_le : G.totalDegree ≤ δ) (ht : Transcendental k t)
    (t_mem : t ∈ smallFractions n (planeGenerators S x y)) :
    (divForm (diff k t)).support.card ≤ 2 * δ ^ 2 + 6 * n * δ := by
  -- There are at most `2 g + 2 deg t` zeros and `deg t` poles, where `g < δ²` and `deg t ≤ 2 n δ`.
  classical
  have := model.isFunctionField
  have subset : (divForm (diff k t)).support ⊆
      (divForm (diff k t))⁺.support ∪ (poles k t).support := fun P ↦ by
    have regular : 0 ≤ P.ord t → 0 ≤ P.ordForm (diff k t) :=
      fun le ↦ P.ordForm_diff_nonneg (P.valuation_le_one_iff.2 le)
    simp [posPart_def, poles_apply]
    omega
  grw [subset, Finset.card_union_le, card_support_poles_le]
  zify
  grw [Divisor.card_support_le_deg (posPart_nonneg _), deg_posPart_divForm_diff_le ht,
    model.finrank_le_of_mem_smallFractions t_mem, model.genus_lt_totalDegree_sq, degree_le]
  exact mod_cast by linarith

/-- **A small local coordinate at one place.** Let the equation `G(x, y) = 0` of a plane model have
size `δ` in the variables and the constants `S` (degree at most `δ`, `ℓ¹`-norm at most `2 ^ δ`).
At every place `P` there is a local coordinate `u`, a function such that `du` has neither a zero nor
a pole at `P`, which is a quotient of values at `x`, `y`, `S` of integer polynomials of size
`9 δ⁵`. -/
theorem exists_small_localCoordinate (hG : G ∈ smallPolysOver δ S (Fin 2)) (P : Place k Ω) :
    ∃ u ∈ smallFractions (9 * δ ^ 5) (planeGenerators S x y),
      diff k u ≠ 0 ∧ P.ordForm (diff k u) = 0 := by
  -- Take `δ² + 1` independent monomials `μ l` in `L(E)`, where `deg E < 2 δ²`. A quotient of two
  -- of their Wronskians of order `j ≤ δ²` is a local coordinate at `P`.
  have := model.isFunctionField
  have degree_le := totalDegree_le_of_mem_smallPolysOver hG
  obtain ⟨E, -, deg_lt, μ, independent, mem, μ_small⟩ :=
    model.exists_linearIndependent_mem_sections S (δ ^ 2)
  obtain ⟨D, D_ne, hD⟩ := exists_derivation_mapsTo_smallPolyValues model hG
  obtain ⟨_, ⟨j, j_le, a, a', rfl⟩, coordinate⟩ :=
    P.exists_wronskian_div_localCoordinate D_ne independent (range_subset_iff.2 mem)
      (by grw [deg_lt, degree_le, two_mul, Nat.cast_pow])
  -- The entries have degree `δ² + 2 δ³ ≤ 2 ^ (3 δ + 2)`, so size `δ² + δ² (5 δ + 2) ≤ 8 δ³`. The
  -- determinants have size `δ² (8 δ³ + δ²) ≤ 9 δ⁵`.
  have sq_le : δ ^ 2 ≤ δ ^ 3 :=
    Nat.pow_le_pow_right (model.totalDegree_pos.trans_le degree_le) (by omega)
  have cube_le : δ ^ 3 ≤ 2 ^ (3 * δ) := by grw [δ.lt_two_pow_self.le, ← pow_mul']
  have entry (i : Fin j) (l) : D^[i] (μ l) ∈ smallPolyValues (8 * δ ^ 3) (planeGenerators S x y) :=
    smallPolyValues_mono (by grw [i.2.le, j_le]; linarith) subset_rfl <|
      iterate_derivation_mem_smallPolyValues (l := 3 * δ + 2) hD (μ_small l)
        (by grw [i.2.le, j_le, pow_add]; linarith)
  have wronskian (a : Fin j → _) :
      D.iterateWronskian (μ ∘ a) ∈ smallPolyValues (9 * δ ^ 5) (planeGenerators S x y) :=
    det_mem_smallPolyValues_of_le (fun i l ↦ entry i (a l))
      (by grw [Fintype.card_fin, j_le]; linarith [Nat.mul_le_mul_left (δ ^ 2) sq_le])
  exact ⟨_, smallFractions_eq_div.ge ⟨_, wronskian a, _, wronskian a', rfl⟩, coordinate⟩

/-- **Moving the poles.** A function on the plane curve `G(x, y) = 0` has *size* `n` if it is a
quotient of integer polynomials in `x`, `y` and the constants `S`, of degree at most `n` and
`ℓ¹`-norm at most `2 ^ n`. Let `G` have degree at most `δ`, let `t` be nonconstant of size `n`, and
let `Z` be a set of at most `δ²` places. Then some nonconstant `r` of size `2 n + δ + 4` has only
simple poles, none of them on `Z`. At each place of `Z` where `t` is a local coordinate, `r` is a
unit and a local coordinate. -/
theorem exists_small_simplePoles {n : ℕ} (degree_le : G.totalDegree ≤ δ)
    (dt : diff k t ≠ 0) (t_mem : t ∈ smallFractions n (planeGenerators S x y))
    {Z : Finset (Place k Ω)} (card_le : Z.card ≤ δ ^ 2) :
    ∃ r ∈ smallFractions (2 * n + δ + 4) (planeGenerators S x y), Transcendental k r ∧
      (∀ P : Place k Ω, -1 ≤ P.ord r) ∧ (∀ Q ∈ Z, r ∈ Q.ring) ∧
      ∀ Q ∈ Z, Q.ordForm (diff k t) = 0 → Q.ord r = 0 ∧ Q.ordForm (diff k r) = 0 := by
  -- Take `r = 1 / w` for `w = t - e`, where the natural number `e` is no value of `t` on `Z` or on
  -- the set `R` of zeros and poles of `dt`.
  classical
  have := model.isFunctionField
  let R := (divForm (diff k t)).support
  obtain ⟨e, e_le, notMem⟩ := ((R ∪ Z).image (·.value t)).finite_toSet.exists_natCast_notMem
  set w := t - e
  have no_zero (P) (hP : P ∈ R ∪ Z) : P.ord w ≤ 0 := le_of_not_gt fun zero ↦
    have value : P ∈ fibre k t e := by simpa [mem_fibre] using P.valuation_lt_one_of_ord_pos zero
    notMem (Finset.mem_image.2 ⟨P, hP, fibre.value_eq value⟩)
  -- The function `w` is small, as `e ≤ 3 δ² + 6 n δ ≤ 4 (n + δ)² ≤ 2 ^ (n + δ + 3)`.
  have e_le_two_pow : e ≤ 2 ^ (n + δ + 3) := by
    grw [e_le, ncard_coe_finset, Finset.card_image_le, Finset.card_union_le, card_le,
      card_support_divForm_diff_le model degree_le (transcendental_of_diff_ne_zero dt) t_mem]
    nlinarith [(n + δ).sq_le_two_pow_succ, pow_add 2 (n + δ + 1) 2]
  have w_mem : w ∈ smallFractions (2 * n + δ + 4) (planeGenerators S x y) := by
    convert add_mem_smallFractions t_mem <| mem_smallFractions_of_mem_smallPolyValues <|
      neg_mem_smallPolyValues (natCast_mem_smallPolyValues_of_le_two_pow e_le_two_pow) using 2 <;>
    ring
  -- At a zero or a pole of `w`, the form `dt = dw` has one order less. So the zeros are simple.
  have dw : diff k w = diff k t := by simp [w]
  have order (P : Place k Ω) (ne : P.ord w ≠ 0) : P.ordForm (diff k t) = P.ord w - 1 :=
    dw ▸ P.ordForm_diff_of_ord_ne_zero ne
  have simple (P : Place k Ω) : P.ord w ≤ 1 := by grind [order P, no_zero P, divForm_apply]
  rw [← dw] at dt
  refine ⟨w⁻¹, inv_mem_smallFractions w_mem,
    mt IsAlgebraic.inv_iff.1 (transcendental_of_diff_ne_zero dt), by simpa using simple,
    fun Q hQ ↦ Q.valuation_le_one_iff.2 (by simp [no_zero, hQ]), fun Q hQ coordinate ↦ ?_⟩
  -- If `dt` has order zero, then `w` is a unit, and `d(1 / w) = -dt / w²` has order zero.
  have unit : Q.ord w = 0 := by grind [order Q, no_zero Q]
  simp [Q.ordForm_diff_inv dt, dw, coordinate, unit]

/-- **One local coordinate for finitely many places.** An integer polynomial has size `e` if its
degree is at most `e` and its `ℓ¹`-norm at most `2 ^ e`. Let the equation `G(x, y) = 0` of a plane
model have size `δ` in the variables and the constants `S`, and let `Z` be a set of at most `δ²`
places. Then some quotient `v` of values at `x`, `y`, `S` of polynomials of size `32 δ⁷` is a local
coordinate at each place of `Z`. -/
theorem exists_small_forall_localCoordinate (hG : G ∈ smallPolysOver δ S (Fin 2))
    {Z : Finset (Place k Ω)} (card_le : Z.card ≤ δ ^ 2) :
    ∃ v ∈ smallFractions (32 * δ ^ 7) (planeGenerators S x y),
      diff k v ≠ 0 ∧ ∀ Q ∈ Z, Q.ordForm (diff k v) = 0 := by
  have := model.isFunctionField
  have degree_le := totalDegree_le_of_mem_smallPolysOver hG
  have δ_pos := model.totalDegree_pos.trans_le degree_le
  obtain rfl | ⟨P₀, hP₀⟩ := Z.eq_empty_or_nonempty
  · exact ⟨x, coord_mem_smallFractions (by positivity) 0, model.transcendental.diff_ne_zero,
      by simp⟩
  -- Take a local coordinate `u P` at each `P`, and move its poles off `Z`. This gives a local
  -- coordinate `r P` at `P` that is regular on `Z`.
  choose u u_mem du at_self using exists_small_localCoordinate model hG
  choose r r_mem hr _ regular coordinate using
    fun P ↦ exists_small_simplePoles model degree_le (du P) (u_mem P) card_le
  -- For `v = ∑ c P r P` the value of `dv / dr Q` at `Q` is a linear form in `c`, in which `c Q` has
  -- the coefficient one. Avoid the zeros of these forms.
  obtain ⟨c, c_le, nonzero⟩ :=
    Z.exists_nat_sum_mul_ne_zero (fun Q (P : Z) ↦ Q.value (derivation k (r Q) (r P)))
      fun Q hQ ↦ ⟨⟨Q, hQ⟩, by simp [derivation_self (hr Q).diff_ne_zero]⟩
  let v := ∑ P, c P * r P
  have slope (Q) (hQ : Q ∈ Z) : Q.value (derivation k (r Q) v) ≠ 0 := by
    simpa [v, ← nsmul_eq_mul] using nonzero Q hQ
  have dv : diff k v ≠ 0 := diff_ne_zero_of_apply_ne_zero _ (ne_zero_of_map (slope P₀ hP₀))
  refine ⟨v, ?_, dv, fun Q hQ ↦ le_antisymm ?_ ?_⟩
  · -- As `c P ≤ δ²`, each of the `δ²` terms adds `δ² + (18 δ⁵ + δ + 4) + 1 ≤ 25 δ⁵` to the size.
    have term (P : Z) := mul_mem_smallFractions (mem_smallFractions_of_mem_smallPolyValues
      (natCast_mem_smallPolyValues ((c_le P).trans card_le))) (r_mem P)
    refine smallFractions_mono ?_ subset_rfl (sum_mem_smallFractions term _)
    have pow_le (i : ℕ) (le : i ≤ 7 := by omega) : δ ^ i ≤ δ ^ 7 := Nat.pow_le_pow_right δ_pos le
    grw [Finset.card_univ, Fintype.card_coe, card_le]
    linarith [pow_le 2, pow_le 3, pow_le 4]
  · -- As `dv / dr Q` and `dr Q` have no zero at `Q`, neither has `dv`.
    have no_zero : Q.ord (derivation k (r Q) v) ≤ 0 := le_of_not_gt fun zero ↦
      slope Q hQ (Q.value_eq_zero (Q.valuation_lt_one_of_ord_pos zero))
    rwa [Q.ord_derivation (hr Q).diff_ne_zero dv, (coordinate Q Q hQ (at_self Q)).2,
      sub_zero] at no_zero
  · -- The function `v` has no pole on `Z`, so its differential has none.
    exact Q.ordForm_diff_nonneg (Q.ring.sum_mem fun P _ ↦ mul_mem (natCast_mem ..) (regular P Q hQ))

end PlaneModel
