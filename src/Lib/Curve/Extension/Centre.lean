import Lib.Curve.Divisor.Riemann
import Lib.Field.Adjoin
import Lib.Field.FiniteExtension.TraceDual

/-!
# Places centred at a point

This file compares the places of a function field `K/k` with the points of an affine model and with
the places of a larger function field.

Every rational point of a ring of functions is the evaluation at some place
(`Place.chevalley_exists_mem_fibre`): Chevalley's extension theorem gives a valuation ring centred
at the point, and this contains the ring of a place. Conversely, the values at a place satisfy the
equations of the functions (`Place.specializesOver_of_mem_fibre`). The place is unique if its ring
is the local ring of the model at the point (`Place.eq_of_common_values`). Let `Q` be a place of a
larger function field `E/k'` at which the constants of `K` are regular. If `Q` is a pole of a
function on `K` with no pole off the place `P`, then `Q` lies over `P`
(`Place.isEquiv_comap_of_pole`).

These facts are used to find the places of a constant field extension
(`Lib.Curve.Extension.BaseChange`) and the points of a curve with one place removed
(`Lib.Curve.Pointed.Punctured`).
-/

open WithZero

namespace Curve.Place

variable {k K R : Type*} [Field k] [Field K] [Algebra k K] [CommRing R]

/-! ### Units and local rings -/

/-- The units of the ring of `P` are the functions with no zero or pole at `P`. -/
theorem isUnitIn_ring_iff {P : Place k K} {f : K} : IsUnitIn P.ring f ↔ P.1 f = 1 :=
  P.ring.valuation_eq_one_iff_isUnitIn.symm.trans
    P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm

theorem ord_eq_zero_of_isUnitIn {P : Place k K} {f : K} (hf : IsUnitIn P.ring f) : P.ord f = 0 :=
  (P.1.ord_eq_zero_iff hf.ne_zero).2 (isUnitIn_ring_iff.1 hf)

section LocalRing

open FunctionField

variable {σ : Type*} {P Q : Place k K} {z : σ → K} {p : σ → k} {f : K}
  (hP : ∀ i, P ∈ fibre k (z i) (p i))
include hP

/-- The values `p i` of the functions `z i` at a place satisfy all equations of these functions. -/
theorem specializesOver_of_mem_fibre : SpecializesOver k z p :=
  fun H zero ↦ fibre.unique (P.aeval_mem_fibre hP H) (by simp [mem_fibre, zero])

/-- **A function regular at a point of an affine curve has a value there.** Let each `z i` have the
value `p i ∈ k` at the place `P`; we say that `P` lies over the point `p` of the affine curve
`k[z]`. A function in the local ring of the curve at this point has one and the same value `c ∈ k`
at all places over `p`. -/
theorem exists_common_value (hf : f ∈ localAt (Algebra.adjoin k (.range z)) P.ring) :
    ∃ c, ∀ Q : Place k K, (∀ i, Q ∈ fibre k (z i) (p i)) → Q ∈ fibre k f c := by
  -- Write `f = H(z) / G(z)` with `G(p) ≠ 0`. The value is `H(p) / G(p)`.
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨_, ⟨G, rfl⟩, unit, H, eq : H.aeval z = G.aeval z * f⟩ := hf
  replace unit : P.1 (G.aeval z) = 1 :=
    P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.2 unit
  have ne : G.eval p ≠ 0 :=
    (P.valuation_lt_one_iff_of_mem_fibre (P.aeval_mem_fibre hP G)).not.1 unit.not_lt
  refine ⟨(G.eval p)⁻¹ * H.eval p, fun Q hQ ↦ ?_⟩
  simpa [eq, P.ne_zero_of_valuation_eq unit] using
    mul_mem_fibre (inv_mem_fibre (Q.aeval_mem_fibre hQ G) ne) (Q.aeval_mem_fibre hQ H)

/-- **A normal point lies under only one place.** Let the places `P` and `Q` lie over the same point
`p` of the affine curve `k[z]`. If the local ring of the curve at `p` is the ring of `P`, then
`P = Q`. -/
theorem eq_of_common_values (hQ : ∀ i, Q ∈ fibre k (z i) (p i))
    (normal : (localAt (Algebra.adjoin k (.range z)) P.ring : Set K) = P.ring) : P = Q :=
  eq_of_ring_le fun _ hf ↦
    have ⟨_, value⟩ := exists_common_value hP (normal.ge hf)
    fibre.valuation_le_one (value Q hQ)

end LocalRing

variable [IsFunctionField k K]

/-- **Chevalley's theorem: every rational point of an affine curve comes from a place.** Let `K / k`
be a function field and `R` a `k`-algebra. Let `φ : R → K` and `χ : R → k` be homomorphisms such
that `φ r = 0` implies `χ r = 0`. Then there is a place at which each function `φ r` takes the
value `χ r`. In the typical case `R = k[X, Y]`, the map `φ` substitutes the coordinate functions of
a plane curve, and `χ` evaluates at a point of that curve. -/
theorem chevalley_exists_mem_fibre [Algebra k R] (φ : R →ₐ[k] K) (χ : R →ₐ[k] k)
    (ker_le : RingHom.ker φ ≤ RingHom.ker χ) : ∃ P : Place k K, ∀ r, P ∈ fibre k (φ r) (χ r) := by
  -- A valuation ring `V` that is centred at the kernel contains `k`, hence the ring of a place.
  have prime := RingHom.ker_isPrime χ
  obtain ⟨V, hV⟩ := (RingHom.ker χ).exists_valuationSubring_lt_one_iff φ.toRingHom ker_le
  have close (r) : V.valuation (φ r - algebraMap k K (χ r)) < 1 := by
    simpa using (hV (r - algebraMap k R (χ r))).2
  have constants (c : k) : algebraMap k K c ∈ V := by simpa using (hV (algebraMap k R c)).1
  obtain ⟨P, le⟩ := exists_place_ring_le_valuationSubring V constants
  exact ⟨P, fun r ↦ P.valuation_ring_lt_one_iff.1
    (ValuationSubring.nonunits_le_nonunits.2 le (close r))⟩

/-! ### Places in an extension -/

/-- Let `φ` embed `K` in a function field `E/k'`, and let `Q` be a place of `E` at which the
constants of `K` are regular. Let `f ∈ K` have no pole off `P`. If `Q` is a pole of `φ f`, then `Q`
lies over `P`: its valuation restricts to one equivalent to that of `P`. -/
theorem isEquiv_comap_of_pole {k' E : Type*} [Field k'] [Field E] [Algebra k' E]
    {P : Place k K} {Q : Place k' E} {φ : K →+* E} {f : K}
    (constants : (Q.ring.comap φ).IsOver k) (regular : f ∈ P.affineRing)
    (pole : 1 < Q.1 (φ f)) : (Q.1.comap φ).IsEquiv P.1 := by
  -- The restriction of the ring of `Q` is the ring of a place, which is a pole of `f`.
  have proper : Q.ring.comap φ ≠ ⊤ := fun top ↦ pole.not_ge (top.ge trivial)
  obtain ⟨P', eq⟩ := (eq_top_or_exists_ring_eq _ constants).resolve_left proper
  obtain rfl : P' = P := by_contra fun ne ↦ pole.not_ge (eq.le (regular P' ne))
  exact (Valuation.isEquiv_iff_valuationSubring _ _).2 eq.symm

end Curve.Place
