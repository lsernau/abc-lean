import Lib.Curve.Extension.Integral
import Lib.Elimination.Specialization.Evaluation
import Lib.Elimination.Variety.Component
import Lib.Field.Automorphism.Complex
import Lib.NumberField.Place.LogBound
import Lib.Valuation.LocalAt
import Lib.Elimination.Root.Bound
import Lib.Growth.Exponential
import Lib.Height.Linear
import Lib.Valuation.ZariskiRiemann.Compact

/-!
# Approximating a place of a number field by a valuation ring of a function field

This file transfers inequalities from the valuation rings of a function field `K` to the places of a
number field `F`. Here `B ⊆ K` is a finite algebraically independent set, and `z` evaluates
functions at a point with values in `F` (`Specialization`). A *function of size `g`*
(`Size.smallPolyRoots g B`) is a root of a nonzero polynomial over `ℤ[B]` of total degree at most
`g` and `ℓ¹`-norm at most `2 ^ g`. Sizes are terms `σ s` of a rapidly increasing sequence
(`GrowthScale`).

Let `B` have at most `σ.dim s` elements, and let `z` be defined on all functions of size
`σ (s + 10)`. Then each place `w` of `F` is *approximated* by a valuation ring `O` of `K`
(`exists_approximatesPlace`): for functions `a` of size `σ s`, if `|z a|_w ≤ 1` then `a ∈ O`, and if
`a ∈ O` then `log |z a|_w ≤ |log |N|_w|`, for an integer `N` that depends only on `σ` and `s`. The
ring is chosen so that such an `a ∈ O` is integral over the functions of value at most one. Then it
satisfies an equation of integral dependence of bounded size over them, which bounds its value. So
an inequality `|a| ≤ |b|` between functions of smaller size that is true at all valuation rings
over `ℚ` holds at `w` up to the factor
`exp |log |N|_w|`, which is `1` at primes not dividing `N`; no model over `ℤ` and no hypothesis of
good reduction is needed. This is applied to local heights in Vojta's inequality;
`Lib.Elimination.Coordinates.Shadow` has rings over a field of constants.

Reference: Weil, Arithmetic on algebraic varieties, 1951 (the decomposition theorem).
-/

open Set NumberField Real Size Growth

/-! ### One valuation ring for finitely many functions -/

/-- One valuation ring tests the integrality of finitely many functions `x a`, `a ∈ T`. Let them be
ordered by `ν`, and let `Y` contain the quotient of a smaller one by a larger one; in the
application `Y` consists of the functions whose value at a point has absolute value at most one.
Then some valuation ring contains `k`, `Y` and only those `x a` that are integral over `k[Y]`. -/
theorem Set.Finite.exists_valuationSubring_isIntegral_of_mem (k : Type*) {K ι Γ : Type*} [Field k]
    [Field K] [Algebra k K] [LinearOrder Γ] {T : Set ι} (finite : T.Finite) {x : ι → K} {ν : ι → Γ}
    {Y : Set K} (div_mem : ∀ a ∈ T, ∀ b ∈ T, ν b ≤ ν a → x b / x a ∈ Y) : ∃ O : ValuationSubring K,
      O.IsOver k ∧ Y ⊆ O ∧ ∀ a ∈ T, x a ∈ O → IsIntegral (Algebra.adjoin k Y) (x a) := by
  by_cases! all : ∀ a ∈ T, IsIntegral (Algebra.adjoin k Y) (x a)
  · exact ⟨⊤, fun _ ↦ trivial, subset_univ _, fun a ha _ ↦ all a ha⟩
  -- Take a ring `O` that omits the least function `x b` that is not integral.
  obtain ⟨b, ⟨hb, pole⟩, least⟩ := exists_min_image _ ν (finite.sep _) all
  obtain ⟨O, hO, subset, notMem⟩ : ∃ O : ValuationSubring K, O.IsOver k ∧ Y ⊆ O ∧ x b ∉ O := by
    simpa [isIntegral_adjoin_iff_forall_valuationSubring] using pole
  -- It omits each other one, `x a`, because it contains `x b / x a`.
  refine ⟨O, hO, subset, fun a ha mem ↦ by_contra fun pole ↦ notMem ?_⟩
  have ne : x a ≠ 0 := fun zero ↦ pole (zero ▸ isIntegral_zero)
  simpa [ne] using mul_mem (subset (div_mem a ha b hb (least a ⟨ha, pole⟩))) mem

variable {K F : Type*} [Field K] [Field F] [NumberField F] {σ : GrowthScale} {s : ℕ}

/-! ### The valuation ring that approximates a place -/

namespace FunctionField.Specialization

variable {k : Type*} [Field k] [Algebra k K] {B T : Set K} {L : ℝ} {z : Specialization K F}
  {w : Place F} {O : ValuationSubring K} {a b : K}

/-- If a unit `a` at the point and its inverse have values of absolute value at most `exp L`, then
`|log |z a|_w| ≤ L`. -/
theorem abs_log_abs_le (unit : IsUnitIn z.domain a) (le : w.abs (z a) ≤ exp L)
    (inv_le : w.abs (z a⁻¹) ≤ exp L) : |log (w.abs (z a))| ≤ L := by
  have pos : 0 < w.abs (z a) := w.abs.pos (z.map_ne_zero unit.mem unit.inv_mem unit.ne_zero)
  rw [z.map_inv unit.mem unit.inv_mem, map_inv₀] at inv_le
  rw [← exp_le_exp, exp_abs_log pos]
  exact max_le le inv_le

variable (z k T L w O) in
/-- The valuation ring `O` of the function field `K / k` approximates the place `w` on the set of
functions `T`, with error `L`, at the point `z`: membership in `O` nearly decides whether the value
of a function has absolute value at most `1`. The ring contains `k`, and in the uses `ℚ`, so it does
not lie over `w`: it records the small subvariety into which the point reduces modulo `w`.

Let `K = ℚ(t)`, `z t = a / c ≠ 0` in lowest terms, `w = p`, and let `T` consist of quotients `f / g`
of integer polynomials that are small against `p`. If `p ∣ a`, the local ring at `t = 0` serves with
`L = 0`: for `g(0) ≠ 0` the value of `g` is the unit `g(0)` modulo `p`. If `a / c` modulo `p` is
neither `∞` nor a root of a small polynomial, all values are integral and `O = K`. At small primes
and at infinite places an error remains, as in Weil's decomposition theorem. -/
structure ApproximatesPlace : Prop where
  /-- The ring contains the constants. -/
  isOver : O.IsOver k
  /-- The functions in `T` have values at the point. -/
  subset_domain : T ⊆ z.domain
  /-- A function in `T` whose value has absolute value at most `1` lies in `O`. -/
  mem : ∀ a ∈ T, w.abs (z a) ≤ 1 → a ∈ O
  /-- A function in `T` that lies in `O` has a value of absolute value at most `exp L`. -/
  abs_le : ∀ a ∈ T, a ∈ O → w.abs (z a) ≤ exp L

/-- A bound for the values of integral functions gives a valuation ring that approximates the place
`w`. Let `R(s)` be the roots of size `σ s` over the finite set `B` (`smallPolyRoots`), and let all
of `R(s + 10)`, which holds the quotients of members of `R(s)`, have values under `z` (`tame`). Let
`L ≥ 0`, and suppose `|z a|_w ≤ exp L` whenever `a ∈ R(s + 10)` is integral over `k[Y]` for a set
`Y ⊆ R(s + 10)` with `|z y|_w ≤ 1` on `Y` and `a⁻¹ ∈ Y` (`bound`; the last condition puts `a` itself
in `k[Y]`). Then there is a valuation ring `O ⊇ k` such that, for `a ∈ R(s)`, `|z a|_w ≤ 1` implies
`a ∈ O`, and `a ∈ O` implies `|z a|_w ≤ exp L` (`ApproximatesPlace`). -/
theorem exists_approximatesPlace_of_abs_le (finite : B.Finite)
    (tame : z.IsGenericUpTo (σ (s + 10)) B) (hL : 0 ≤ L)
    (bound : ∀ a Y, insert a Y ⊆ smallPolyRoots (σ (s + 10)) B → a⁻¹ ∈ Y →
      IsIntegral (Algebra.adjoin k Y) a → (∀ y ∈ Y, w.abs (z y) ≤ 1) → w.abs (z a) ≤ exp L) :
    ∃ O, z.ApproximatesPlace k (smallPolyRoots (σ s) B) L w O := by
  -- Let `Y` consist of the functions of size `σ (s + 10)` with values at most `1` at `w`. It
  -- contains the quotient of two functions of size `σ s` if the denominator has the larger value.
  let Y := {y ∈ smallPolyRoots (σ (s + 10)) B | w.abs (z y) ≤ 1}
  have div_mem (a) (ha : a ∈ smallPolyRoots (σ s) B) (c) (hc : c ∈ smallPolyRoots (σ s) B)
      (le : w.abs (z c) ≤ w.abs (z a)) : c / a ∈ Y := by
    refine ⟨div_mem_smallPolyRoots hc ha, ?_⟩
    rw [z.map_div (tame (by small)) (tame (by small)) (tame (by small)), map_div₀]
    exact div_le_one_of_le₀ le (w.abs.nonneg _)
  -- Take a ring whose members of size `σ s` are integral over `k[Y]`.
  obtain ⟨O, hO, subset, integral⟩ :=
    (finite_smallPolyRoots finite).exists_valuationSubring_isIntegral_of_mem k (x := id) div_mem
  refine ⟨O, hO, fun a ha ↦ tame (by small), fun a ha le_one ↦ subset ⟨by small, le_one⟩,
    fun a ha mem ↦ ?_⟩
  -- If the value of such a member is at least `1`, then `Y` contains the inverse.
  obtain le_one | one_le := le_total (w.abs (z a)) 1
  · exact le_one.trans (one_le_exp hL)
  have inverse : a⁻¹ ∈ Y := by
    simpa only [one_div] using div_mem a ha 1 one_mem_smallPolyRoots (by simpa)
  exact bound a Y (insert_subset (by small) (sep_subset ..)) inverse (integral a ha mem)
    fun _ ↦ And.right

/-- **Every place is approximated by a valuation ring.** A function has *size* `g` if it has an
equation of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` over `τ`, an algebraically independent
family with at most `σ.dim s` members. Let the functions of size `σ (s + 10)` have values at the
point `z`. For each place `w`, membership in some valuation ring that contains `ℚ` nearly decides
`|z a|_w ≤ 1` for the functions `a` of size `σ s` (`ApproximatesPlace`). The error is
`|log |G!|_w|`, for any `G ≥ 2 ^ 2 ^ 2 ^ σ (s + 180)`. The tower is a crude bound for the
denominators in the equations of integral dependence among such functions. -/
theorem exists_approximatesPlace [CharZero K] {ι : Type*} [Fintype ι] {τ : ι → K}
    (free : AlgebraicIndependent ℚ τ) (card : Fintype.card ι ≤ σ.dim s)
    (tame : z.IsGenericUpTo (σ (s + 10)) (range τ)) {G : ℕ} (hG : tower 3 (σ (s + 180)) ≤ G)
    (w : Place F) :
    ∃ O, z.ApproximatesPlace ℚ (smallPolyRoots (σ s) (range τ)) |log (w.abs G.factorial)| w O := by
  refine z.exists_approximatesPlace_of_abs_le (finite_range τ) tame (abs_nonneg _)
    fun a Y members inverse integral le_one ↦ ?_
  -- The functions of size `σ (s + 10)` are few on the scale `ρ` of the sizes `2 ^ 2 ^ σ s`, whose
  -- dimensions are `2 ^ σ s`.
  let R := smallPolyRoots (σ (s + 10)) (range τ)
  let ρ := (σ.exp 2).exp 2
  obtain ⟨finite, few⟩ : R.Finite ∧ R.ncard ≤ 2 ^ σ (s + 14) :=
    ncard_smallPolyRoots_le (finite_range τ) (by small)
  have card_le : Fintype.card ι ≤ 2 ^ σ (s + 14) := by small
  have size_le : σ (s + 10) ≤ ρ (s + 14) := (σ.mono (by omega)).trans (le_tower 2 _)
  have family : IsSmallFamily ρ (s + 14) (∅ : Set ℚ) (insert a Y) :=
    (IsSmallFamily.of_algebraicIndependent free card_le finite few
      (smallPolyRoots_mono size_le subset_union_right)).mono le_rfl le_rfl members
  -- So `a` is a rational polynomial of bounded degree in `Y`, and a multiple `n • a` is an integer
  -- polynomial of size `b`. The shifts `40`, `30`, `32` are those of the two lemmas.
  let t := s + 14 + 40
  let b := ρ (t + 32)
  have rational : a ∈ smallPolyValues (ρ t) (algebraMap ℚ K '' univ ∪ Y) :=
    family.mem_smallPolyValues_of_isIntegral inverse integral
  obtain ⟨n, pos, n_le, polynomial⟩ :
      ∃ n > 0, n ≤ 2 ^ ρ (t + 30) ∧ n • a ∈ smallPolyValues b Y := by
    simpa only [nsmul_eq_mul] using family.exists_mul_mem_smallPolyValues le_self_add rational
  -- Evaluate it at the point, where `Y` has values at most `1`.
  obtain ⟨a_mem, Y_subset⟩ := insert_subset_iff.1 (members.trans tame)
  have multiple : z (n • a) = n • z a := map_nsmul z.toRingHom n ⟨a, a_mem⟩
  have value_le : w.abs (z (n • a)) ≤ (2 ^ b : ℕ) ^ w.arch * 1 ^ b :=
    abs_le_of_mem_smallPolyValues w.abs le_rfl (forall_mem_image.2 le_one)
      (z.map_mem_smallPolyValues Y_subset polynomial)
  -- The loss `2 ^ b n` is at most `2 ^ ρ (s + 180) ≤ G`, so it divides `G!`.
  have loss_le : 2 ^ b * n ≤ 2 ^ ρ (s + 180) := by
    unfold b t at *
    small
  calc w.abs (z a) = w.abs (z (n • a)) / w.abs n := by
        rw [multiple]
        simp [pos.ne']
    _ ≤ (2 ^ b : ℕ) ^ w.arch / w.abs n := by grw [value_le, one_pow, mul_one]
    _ ≤ exp |log (w.abs G.factorial)| := w.pow_arch_div_le_exp_abs_log_abs G.factorial_ne_zero
        (Nat.dvd_factorial (by positivity) (loss_le.trans hG))

namespace ApproximatesPlace

/-- Among rings over `k`, approximating a place on a set `T'` depends only on the members in
`T'`. -/
theorem of_inter_eq (h : z.ApproximatesPlace k T L w O) {T'} (subset : T' ⊆ T)
    {V : ValuationSubring K} (hV : V.IsOver k) (twin : T' ∩ V = T' ∩ O) :
    z.ApproximatesPlace k T' L w V where
  isOver := hV
  subset_domain := subset.trans h.subset_domain
  mem a ha le := (twin.ge ⟨ha, h.mem a (subset ha) le⟩).2
  abs_le a ha mem := h.abs_le a (subset ha) (twin.le ⟨ha, mem⟩).2

variable {t : ℕ}

/-- Let `O` approximate `w` with error `L` on the functions of size `σ t`, and let `a` and `b` have
size `σ s`, where `s + 10 ≤ t`. If `a` is a multiple of `b` by an element of `O`, then
`|z a|_w ≤ exp L * |z b|_w`. -/
theorem abs_le_mul_of_valuation_le (h : z.ApproximatesPlace k (smallPolyRoots (σ t) B) L w O)
    (ha : a ∈ smallPolyRoots (σ s) B) (hb : b ∈ smallPolyRoots (σ s) B)
    (le : O.valuation a ≤ O.valuation b)
    (hs : s + 10 ≤ t := by omega) : w.abs (z a) ≤ exp L * w.abs (z b) := by
  have quotient : a / b ∈ smallPolyRoots (σ t) B :=
    mem_smallPolyRoots_of_le (div_mem_smallPolyRoots ha hb) hs
  have a_eq : a / b * b = a := div_mul_cancel_of_imp fun zero ↦ by simpa [zero] using le
  grw [← h.abs_le _ quotient (O.div_mem_of_valuation_le le), ← map_mul,
    ← z.map_mul (h.subset_domain quotient) (h.subset_domain (by small)), a_eq]

/-- Let `O` approximate `w` with error `L` on the functions of size `σ t`. If a function `a` of size
`σ s`, where `s + 10 ≤ t`, is a unit of `O`, then `|log |z a|_w| ≤ L`. -/
theorem abs_log_le_of_valuation_eq_one (h : z.ApproximatesPlace k (smallPolyRoots (σ t) B) L w O)
    (ha : a ∈ smallPolyRoots (σ s) B) (unit : O.valuation a = 1) (hs : s + 10 ≤ t := by omega) :
    |log (w.abs (z a))| ≤ L := by
  have small : a ∈ smallPolyRoots (σ t) B := mem_smallPolyRoots_of_le ha (by omega)
  have inv_small : a⁻¹ ∈ smallPolyRoots (σ t) B :=
    mem_smallPolyRoots_of_le (inv_mem_smallPolyRoots ha) (by omega)
  obtain ⟨ne, mem, inv_mem⟩ := O.valuation_eq_one_iff_isUnitIn.1 unit
  exact abs_log_abs_le ⟨ne, h.subset_domain small, h.subset_domain inv_small⟩
    (h.abs_le a small mem) (h.abs_le a⁻¹ inv_small inv_mem)

end ApproximatesPlace

end FunctionField.Specialization
