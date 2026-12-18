import Lib.NumberField.Place.Limit
import Lib.Valuation.LinearAlgebra.MatrixNorm
import Lib.Valuation.LinearAlgebra.MaxValue
import New.Curves.SharpMordell.PointedCurve.RadiusHeight

/-!
# Comparing the size of discs on a pointed curve with a Weil height

This file is the step from a local formula to a formula for heights, in the proof that the disc
height is a Weil height up to `O(1)` (`Family.WeilHeight`). Take a curve with marked points, a
further point (the centre) and a uniformiser `t` there. Let `x` be its Weierstrass coordinates, like
`(a₄, a₆)` for `Y² = X³ + a₄ X + a₆`. A *radius* at a place (`IsRadius`) is a number `ν` such that
the uniformiser `ν t` has integral Weierstrass equations and values at the marks; without marks the
example has this when `|a₄| ≤ |ν|⁴` and `|a₆| ≤ |ν|⁶`.
Then `|t| < 1 / |ν|` is, to first order, a disc without marks: a small radius means a large disc.
Vectors `a`, `b` are a *gauge* for `x`, with the exponent `k` (`IsGauge`), if at each valuation ring
containing `ℚ` the radii are the `ν` with `max |a i| ≤ |ν| ^ k max |b j|`.

Main result (`IsGauge.eventually_radiiHeightLE`): let sequences `x m`, `a m`, `b m` over `ℚ̄` have
as limits, along a fixed non-principal ultrafilter, a gauge with `k ≠ 0`, and let almost all `a m`
and `b m` be nonzero. Then for almost all `m` the height of `x m` defined by radii
(`RadiiHeightLE`) is `(h(a m) - h(b m)) / k` up to `2 log m!`, with `h` the absolute height. Each
sequence of places has a valuation ring containing `ℚ` as its limit, so by Łoś's theorem the
criterion holds at all places up to the factor `max |m!| |m!|⁻¹`. Here `m!` is just a number that
each fixed integer divides in the end; it is large, but `Family.WeilHeight` turns it into `O(1)` by
contradiction.
-/

open AbsoluteValue Filter Function IsLocalRing NumberField Real Set Ultrafilter.Ultraproduct
open scoped Nat

noncomputable section

variable {K : Type} [Field K] {I J : Type}

local notation "𝒰" => hyperfilter ℕ

/-- **The largest entry of a vector passes to the limit.** Let `w m` be absolute values, and let a
valuation ring `W` of the ultrapower contain the classes of all sequences `d` with `w m (d m) ≤ 1`
for almost all `m`. Let almost all vectors `a m` be nonzero. Then some sequence `α` (in the proof,
one of the entries) has the size of the largest entry for almost all `w m`. Its class is not zero,
and its value at `W` is the largest value of the class of an entry. -/
theorem Ultrafilter.Ultraproduct.exists_largest_entry [Fintype I] {w : ℕ → AbsoluteValue K ℝ}
    {W : ValuationSubring ((𝒰).Product fun _ ↦ K)}
    (mem : ∀ d, (∀ᶠ m in 𝒰, w m (d m) ≤ 1) → (𝒰).classOf d ∈ W)
    {a : I → ℕ → K} (ne : ∀ᶠ m in 𝒰, (a · m) ≠ 0) :
    ∃ α, (∀ᶠ m in 𝒰, w m (α m) = (w m).supNorm (a · m)) ∧ (𝒰).classOf α ≠ 0 ∧
      W.valuation ((𝒰).classOf α) = maxValue W.valuation ((𝒰).classOf ∘ a) := by
  obtain ⟨i, le⟩ : ∃ i, ∀ᶠ m in 𝒰, (w m).supNorm (a · m) ≤ w m (a i m) :=
    (𝒰).eventually_exists_iff.1 <| ne.mono fun m ne ↦
      exists_le_of_le_supNorm (supNorm_pos ne) le_rfl
  have class_ne : (𝒰).classOf (a i) ≠ 0 := classOf_ne_zero_iff.2 <| by
    filter_upwards [ne, le] with m ne le using (w m).pos_iff.1 ((supNorm_pos ne).trans_le le)
  refine ⟨a i, le.mono fun _ ↦ (le_supNorm i).antisymm, class_ne,
    (W.valuation.eq_maxValue_iff (x := _ ∘ a) class_ne).2 fun l ↦ ?_⟩
  -- The quotient of another entry by it lies in `W`.
  have quotient : (𝒰).classOf (a l / a i) ∈ W := mem _ <| le.mono fun m le ↦ by
    simpa using div_le_one_of_le₀ ((le_supNorm l).trans le) (by positivity)
  rwa [map_div' _ classOf_inv, ← W.valuation_le_one_iff] at quotient

namespace PointedCurve

variable {g k n : ℕ}

variable (k) in
/-- The vectors `a`, `b` are a *gauge* for the Weierstrass coordinates `x` of a pointed curve, with
the exponent `k`: at each valuation ring of residue characteristic zero, the radii (`IsRadius`) are
the numbers `ν` with `max |a i| ≤ |ν| ^ k max |b j|`. So `k` times the logarithm of the least radius
is a difference of two local Weil heights. For the elliptic curve `Y² = X³ + a₄ X + a₆` without
marks one can take `k = 12`, `a = (a₄³, a₆²)` and `b = (1)`. -/
def IsGauge [Fintype I] [Fintype J] (x : WeierstrassCoord g n → K) (a : I → K) (b : J → K) : Prop :=
  ∀ (W : ValuationSubring K) [CharZero (ResidueField W)] ν, IsRadius x W ν ↔
    maxValue W.valuation a ≤ W.valuation ν ^ k * maxValue W.valuation b

namespace IsGauge

local notation "ℚ̄" => AlgebraicClosure ℚ

variable [Fintype I] [Fintype J]
  {x : WeierstrassCoord g n → ℕ → ℚ̄} {a : I → ℕ → ℚ̄} {b : J → ℕ → ℚ̄}
  (h : IsGauge k ((𝒰).classOf ∘ x) ((𝒰).classOf ∘ a) ((𝒰).classOf ∘ b)) (hk : k ≠ 0)
  (ha : ∀ᶠ m in 𝒰, (a · m) ≠ 0) (hb : ∀ᶠ m in 𝒰, (b · m) ≠ 0)
include h hk ha hb

/-- **The local formula for the least radius holds at all places, up to the factor
`max |m!| |m!|⁻¹`.** Let `x m` be the Weierstrass coordinates of pointed curves over `ℚ̄` with
uniformisers `t`, and let `a m`, `b m` be vectors, almost all nonzero. A *radius* at a place is a
number `ν` such that the Weierstrass equations for `ν t` have coordinates of size at most one
(`IsRadius` for the unit ball). Assume that for the limits of `x`, `a`, `b` in the ultrapower the
least radius `γ` has `|γ| ^ k = max |a i| / max |b j|` (`IsGauge`), with `k ≠ 0`.

Then the following holds for almost all `m`. At each finite or infinite place, with
`C = max |m!| |m!|⁻¹`, some `γ` obeys this formula, the equations for `γ t` have size at most `C`,
and `|γ / ν| ≤ C` for each radius `ν`. -/
theorem eventually_exists_isRadius :
    ∀ᶠ m in 𝒰, ∀ w : {w : AbsoluteValue ℚ̄ ℝ // w.IsPlace},
      ∃ γ, log (w.1 γ) = (k : ℝ)⁻¹ * (log (w.1.supNorm (a · m)) - log (w.1.supNorm (b · m))) ∧
        IsRadius (x · m) {t | w.1 t ≤ exp |log (w.1 m !)|} γ ∧
        ∀ ν, IsRadius (x · m) {t | w.1 t ≤ 1} ν → w.1 (γ / ν) ≤ exp |log (w.1 m !)| := by
  -- "Almost all" commutes with the connectives and quantifiers. So, given a sequence of places
  -- `w m`, we need a sequence `γ m` such that each of the three claims holds for almost all `m`,
  -- the last one for each sequence `ν m`.
  have : Nonempty {w : AbsoluteValue ℚ̄ ℝ // w.IsPlace} := ⟨⟨_, .infinite Classical.ofNonempty⟩⟩
  simp only [Ultrafilter.eventually_forall_iff_forall_pi_eventually, Ultrafilter.eventually_imp,
    eventually_and, skolem]
  intro w
  -- The places have a valuation ring `W` as their limit. Write `c` for classes.
  obtain ⟨W, _, mem_iff, bounded : ∀ d, (𝒰).classOf d ∈ W →
      ∀ᶠ m in 𝒰, (w m).1 (d m) ≤ exp |log ((w m).1 m !)|⟩ :=
    exists_valuationSubring_of_isPlace fun m ↦ (w m).2
  set c := (𝒰).classOf (R := fun _ ↦ ℚ̄)
  have mem (d) (le : ∀ᶠ m in 𝒰, (w m).1 (d m) ≤ 1) : c d ∈ W := (mem_iff d).2 ⟨1, by simpa⟩
  have c_div (d e) : c (d / e) = c d / c e := by simp [c, div_eq_mul_inv, classOf_inv]
  -- By the gauge a `k`-th root `γ` of the quotient of the largest entries is a least radius at `W`.
  obtain ⟨α, a_eq, -, a_class⟩ := exists_largest_entry mem ha
  obtain ⟨β, b_eq, β_ne, b_class⟩ := exists_largest_entry mem hb
  choose γ root using fun m ↦ IsAlgClosed.exists_pow_nat_eq (α m / β m) hk.bot_lt
  have power : c γ ^ k = c α / c β := by rw [← map_pow, ← c_div, (funext root : γ ^ k = α / β)]
  have least (ν) : IsRadius (c ∘ x) W ν ↔ W.valuation (c γ) ≤ W.valuation ν := by
    rw [h W, ← a_class, ← b_class, ← div_le_iff₀ (W.valuation.pos_iff.2 β_ne), ← map_div₀, ← power,
      map_pow, pow_le_pow_iff_left₀ zero_le zero_le hk]
  refine ⟨γ, ?_, ?_, fun ν radii ↦ ?_⟩
  · -- The size of `γ m`.
    filter_upwards [ha, hb, a_eq, b_eq] with m ha hb a_eq b_eq
    rw [← log_div (supNorm_pos ha).ne' (supNorm_pos hb).ne', ← a_eq, ← b_eq, ← map_div₀, ← root]
    simp [hk]
  · -- The class of `γ` is a radius, so its terms are radii up to `C`.
    exact ((least _).2 le_rfl).eventually bounded
  · -- The class of radii `ν m` is a radius, so that of `γ / ν` lies in `W`.
    refine bounded (γ / ν) ?_
    rw [c_div]
    exact W.div_mem_of_valuation_le ((least _).1 (.classOf mem radii))

/-- **The radii and the Weil height bound each other.** Let `x m` be Weierstrass coordinates and
`a m`, `b m` vectors over `ℚ̄`; limits and "almost all" refer to the non-principal ultrafilter `𝒰`
on `ℕ`. Let
the limits of `a m`, `b m` in the ultrapower be a gauge (`IsGauge`: their largest entries give the
least radius) for the limit of `x m`, with `k ≠ 0`. A *radius* is a number `ν` such that the
uniformiser `ν t` has integral Weierstrass equations and values at the marks. Let `H` be the
absolute height of `a m` minus that of `b m`, divided by `k`. The bound `RadiiHeightLE (x m) c` says
that there is a radius `ν` at each place such that `log |ν|` is at most `c` on average over the
places. Let almost all `a m` and `b m` be nonzero. Then for almost all `m` this bound holds with
`c = H + 2 log m!`, and it holds only if `H - 2 log m! ≤ c`. -/
theorem eventually_radiiHeightLE :
    ∀ᶠ m in 𝒰, ∀ H, H = (k : ℝ)⁻¹ * (absLogHeight (a · m) - absLogHeight (b · m)) →
      H - 2 * log m ! ∈ lowerBounds {h | RadiiHeightLE (x · m) h} ∧
        RadiiHeightLE (x · m) (H + 2 * log m !) := by
  -- Sum the local statement `near` over the places. Its error `ε = |log |m!||` has the degree
  -- `2 log m!`, and `ψ = (log max |a i| - log max |b j|) / k` has the degree `H`.
  filter_upwards [h.eventually_exists_isRadius hk ha hb] with m near H height
  let ε (w : AbsoluteValue ℚ̄ ℝ) := |log (w m !)|
  have error : arithmeticPlaces.DegreeLE ε (2 * log m !) := degreeLE_abs_log_natCast m !
  let ψ (w : AbsoluteValue ℚ̄ ℝ) := (k : ℝ)⁻¹ * (log (w.supNorm (a · m)) - log (w.supNorm (b · m)))
  obtain ⟨upper, lower⟩ : arithmeticPlaces.HasDegree ψ H := by
    have first := hasDegree_log_iSup (x := (a · m)) fun _ _ ↦ Algebra.IsIntegral.isIntegral _
    have second := hasDegree_log_iSup (x := (b · m)) fun _ _ ↦ Algebra.IsIntegral.isIntegral _
    simpa [height] using! (first.add second.neg).const_mul (k : ℝ)⁻¹
  constructor
  · -- Radii `r w` have `ψ ≤ log |r| + ε`. So the degree of `ψ` is at most `h + 2 log m!`, and it is
    -- at least `H`.
    rintro h ⟨r, radius, radii⟩
    have ψ_le (w) (hw : IsPlace w) : ψ w ≤ log (w (r w)) + ε w := by
      obtain ⟨γ, size : log (w γ) = ψ w, radius_γ, least⟩ := near ⟨w, hw⟩
      have ne : r w ≠ 0 := (radius w hw).ne_zero
      simpa [log_div, radius_γ.ne_zero, ne, size, add_comm] using
        log_le_log (by simp [radius_γ.ne_zero, ne]) (least _ (radius w hw))
    exact sub_le_iff_le_add.2 (lower.le ((radii.add error).of_le ψ_le))
  · -- The numbers `γ` are radii up to the error.
    refine radiiHeightLE_of_isRadius m ! upper fun w hw ↦ ?_
    obtain ⟨γ, size : log (w γ) = ψ w, radius, -⟩ := near ⟨w, hw⟩
    exact ⟨γ, radius, size.le⟩

end IsGauge

end PointedCurve
