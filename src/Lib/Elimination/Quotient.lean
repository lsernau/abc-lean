import Lib.Elimination.Polynomial.Support

/-!
# Quotients of bounded size

This file bounds the complexity of rational expressions in a set `S` of constants of a commutative
ring. An element has *size* `g` over `S` (`smallPolyValues g S`) if it is the value at constants
of an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`; `smallFractions g S`
is the set of quotients of two such elements, the denominator being a unit.

The polynomials of bounded size in a few such quotients have a common denominator of bounded size
(`exists_mapsTo_mul_smallPolyValues`).

Two families in fields `K` and `K'`, given as a set of pairs, *have the same relations* of size `g`
if the same integer polynomials of size `g` vanish at both (`SameSmallRelations`). The nonzero
values are then units of the ring `K × K'`, so the quotients in this ring are the coordinatewise
quotients (`SameSmallRelations.smallFractions_eq_div`). Both results are used in
`Lib.Definable.Correspond.Basic`.
-/

namespace Size

open MvPolynomial Set Pointwise

variable {R K K' : Type*} [CommRing R] [Field K] [Field K'] {g : ℕ}

/-! ### Operations on small quotients -/

/-- A ring homomorphism that maps `S` into `S'` maps quotients of size `g` over `S` to quotients of
size `g` over `S'`. -/
theorem map_mem_smallFractions {R' : Type*} [CommRing R'] (φ : R →+* R') {S : Set R}
    {S' : Set R'} (hS : MapsTo φ S S') {a : R} (ha : a ∈ smallFractions g S) :
    φ a ∈ smallFractions g S' := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  exact ⟨_, map_mem_smallPolyValues φ hS hp, φ q, map_mem_smallPolyValues φ hS hq, unit.map φ,
    (map_mul ..).symm⟩

/-- Let the nonzero values at `S` of the integer polynomials of size `g` be units, as in a field.
Then `φ` maps the quotients of two such values onto the quotients of two values at `φ '' S`. -/
theorem image_smallFractions {R' : Type*} [CommRing R'] [Nontrivial R'] (φ : R →+* R') {S : Set R}
    (unit : ∀ a ∈ smallPolyValues g S, a ≠ 0 → IsUnit a := by simp) :
    φ '' smallFractions g S = smallFractions g (φ '' S) := by
  refine Subset.antisymm
    (forall_mem_image.2 fun _ ↦ map_mem_smallFractions φ (mapsTo_image ..)) ?_
  -- Numerator and denominator come from `R`, where the denominator is a unit `u`.
  rw [smallFractions, smallFractions, ← image_smallPolyValues]
  rintro e ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, image_unit, eq⟩
  obtain ⟨u, rfl⟩ := unit b hb (ne_zero_of_map image_unit.ne_zero)
  exact ⟨↑u⁻¹ * a, ⟨a, ha, u, hb, u.isUnit, u.mul_inv_cancel_left a⟩,
    image_unit.mul_left_cancel (by rw [eq, ← map_mul, u.mul_inv_cancel_left])⟩

/-- The negative of a quotient of size `g` has size `g`. -/
theorem neg_mem_smallFractions {S : Set R} {a : R} (ha : a ∈ smallFractions g S) :
    -a ∈ smallFractions g S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  exact ⟨-(q * a), neg_mem_smallPolyValues hp, q, hq, unit, mul_neg q a⟩

/-- The sum of two quotients of sizes `g` and `g'` has size `g + g' + 1`. -/
theorem add_mem_smallFractions {S : Set R} {a b : R} {g' : ℕ} (ha : a ∈ smallFractions g S)
    (hb : b ∈ smallFractions g' S) : a + b ∈ smallFractions (g + g' + 1) S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  obtain ⟨_, hp', q', hq', unit', rfl⟩ := hb
  exact ⟨q * a * q' + q * (q' * b), add_mem_smallPolyValues_of_lt
    (mul_mem_smallPolyValues_add hp hq') (mul_mem_smallPolyValues_add hq hp') (by simp),
    q * q', smallPolyValues_mono le_self_add subset_rfl (mul_mem_smallPolyValues_add hq hq'),
    unit.mul unit', by ring⟩

/-- The product of two quotients of sizes `g` and `g'` has size `g + g'`. -/
theorem mul_mem_smallFractions {S : Set R} {a b : R} {g' : ℕ} (ha : a ∈ smallFractions g S)
    (hb : b ∈ smallFractions g' S) : a * b ∈ smallFractions (g + g') S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  obtain ⟨_, hp', q', hq', unit', rfl⟩ := hb
  exact ⟨_, mul_mem_smallPolyValues_add hp hp', _, mul_mem_smallPolyValues_add hq hq',
    unit.mul unit', mul_mul_mul_comm ..⟩

/-- The `n`-th power of a quotient of size `g` has size `n g`. -/
theorem pow_mem_smallFractions {S : Set R} {a : R} (ha : a ∈ smallFractions g S) (n : ℕ) :
    a ^ n ∈ smallFractions (n * g) S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  exact ⟨_, pow_mem_smallPolyValues_mul hp n, _, pow_mem_smallPolyValues_mul hq n,
    unit.pow n, (mul_pow ..).symm⟩

/-- Let the `z i`, `i ∈ I`, be quotients of size `g` over `S`. The elements of size `n` over the
`z i` have a common denominator `d`, a unit, such that `d` and all numerators have size
`n * (#I * g + 1)` over `S`. -/
theorem exists_mapsTo_mul_smallPolyValues {ι : Type*} {I : Finset ι} {z : ι → R} {S : Set R}
    (hz : ∀ i ∈ I, z i ∈ smallFractions g S) (n : ℕ) :
    ∃ d ∈ smallPolyValues (n * (I.card * g + 1)) S, IsUnit d ∧
      MapsTo (d * ·) (smallPolyValues n (z '' I)) (smallPolyValues (n * (I.card * g + 1)) S) := by
  -- Take the `n`-th power of a common denominator `d` of the `z i`.
  obtain ⟨d, small, unit, clears⟩ := exists_common_denom hz le_rfl
  exact ⟨d ^ n, smallPolyValues_mono (by lia) subset_rfl (pow_mem_smallPolyValues_mul small n),
    unit.pow n, fun a ha ↦ pow_mul_mem_smallPolyValues ha small (forall_mem_image.2 clears)⟩

/-! ### Quotients over two families with the same relations -/

namespace SameSmallRelations

variable {S : Set (K × K')} {a : K × K'}

/-- If two families in fields have the same relations of size `g`, a nonzero pair of size `g` over
them has both coordinates nonzero, so it is a unit of `K × K'`. -/
theorem isUnit_of_mem_smallPolyValues_of_ne_zero (h : SameSmallRelations g S)
    (ha : a ∈ Size.smallPolyValues g S) (ne : a ≠ 0) : IsUnit a := by
  have zero_iff : a.1 = 0 ↔ a.2 = 0 := h a ha
  simpa [Prod.isUnit_iff, Prod.ext_iff, zero_iff] using ne

/-- Let `S` be a set of pairs whose first and second coordinates have the same relations of size
`g`, and let `P` be the set of values at `S` of the integer polynomials of size `g`. The quotients
with unit denominator are then all of `P / P`, the coordinatewise quotients of two members of `P`
(with `x / 0 = 0`). -/
theorem smallFractions_eq_div (h : SameSmallRelations g S) :
    smallFractions g S = Size.smallPolyValues g S / Size.smallPolyValues g S := by
  refine Subset.antisymm (fun a ⟨p, hp, q, hq, unit, eq⟩ ↦ ⟨p, hp, q, hq, ?_⟩) ?_
  · simp only [← eq, unit.mul_div_cancel_left]
  -- Conversely, a denominator `q` is either zero, and then `p / q = 0`, or a unit.
  rintro _ ⟨p, hp, q, hq, rfl⟩
  obtain rfl | ne := eq_or_ne q 0
  · exact mem_of_eq_of_mem
      (by ext <;> simp) (mem_smallFractions_of_mem_smallPolyValues zero_mem_smallPolyValues)
  · have unit := h.isUnit_of_mem_smallPolyValues_of_ne_zero hq ne
    exact ⟨p, hp, q, hq, unit, unit.mul_div_cancel p⟩

/-- If two families have the same relations of size `g`, the coordinatewise inverse of a quotient of
size `g` over them is one too (with `0⁻¹ = 0`). -/
theorem inv_mem_smallFractions (h : SameSmallRelations g S) (ha : a ∈ smallFractions g S) :
    a⁻¹ ∈ smallFractions g S := by
  -- A set of the form `P / P` is its own inverse.
  rwa [← mem_inv, h.smallFractions_eq_div, inv_div, ← h.smallFractions_eq_div]

/-- If two families have the same relations of size `g`, one coordinate of a quotient of size `g`
over them is zero if and only if the other is. -/
theorem eq_zero_iff_of_mem_smallFractions (h : SameSmallRelations g S)
    (ha : a ∈ smallFractions g S) :
    a.1 = 0 ↔ a.2 = 0 := by
  obtain ⟨p, hp, q, hq, rfl⟩ := h.smallFractions_eq_div.le ha
  simp [h p hp, h q hq]

/-- If two families have the same relations of size `g`, a ring map `φ` on pairs sends the quotients
of size `g` over them onto the quotients of size `g` over the image. -/
theorem image_smallFractions (h : SameSmallRelations g S) {R' : Type*} [CommRing R'] [Nontrivial R']
    (φ : K × K' →+* R') : φ '' smallFractions g S = smallFractions g (φ '' S) :=
  Size.image_smallFractions φ fun _ ↦ h.isUnit_of_mem_smallPolyValues_of_ne_zero

end SameSmallRelations

end Size
