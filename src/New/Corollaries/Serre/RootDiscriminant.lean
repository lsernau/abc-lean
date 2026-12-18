import Lib.NumberField.Discriminant.Bounds
import New.Corollaries.Serre.Intersection
import New.Corollaries.Serre.SmallIsogenyReflection

/-!
# The root discriminant of the field of definition

This file bounds the discriminant of the field of a curve with small Galois image, one of the terms
of the `abc` inequality in the proof of Serre uniformity (`Serre.Main`). Let `P` be a point of
small image at `p` (`SmallImagePoint`), `λ` the Legendre function and `K = ℚ(λ(P))`. Let `M` be the
bad modulus (`badModulus`) and `H = h(j(P)) + (1 + log p) ^ 5 + log M`. Let `s` count the conjugates
`Q` of `P`, one for each conjugate of `j(P)`, with a *small isogeny*, a cyclic isogeny to `P` of
degree at most `p ^ 2`.

The result (`log_rootDiscr_le`) is that `log |D_K| / [K : ℚ]` is at most a constant times
`([K : ℚ] / k ^ 2 + s / k) H`, plus `(1 + log₂ [K : ℚ]) log M`, for every integer `k > 0` with
`k ^ 8 ≤ p`; for `k ≈ p ^ (1 / 8)` and `p` large against `[K : ℚ]` this is at most `H / 100`
(`Serre.Main`). At a prime of `M`
Hensel's bound for the different applies. Another prime ramifies only if an element of inertia moves
the point `P` of the modular curve `Y(M)` to a point `R` with the same reduction
(`Modular.IsCongruent`). Then `R = X Q` with `X ∈ SL₂(ℤ)`, and the level `M` makes `λ(R) ≠ λ(P)`. By
Hilbert's bound the different divides the product of these `λ(P) - λ(R)`
(`exists_different_dvd_prod_sub`), and `Serre.Intersection` bounds such products. Its function on
`X(p)`, for a gain `g ≤ p ^ (1 / 4)`, has zeros at the `R` of about `g` times the order of its
poles, so `Q` costs `O(H / g)`. Without a small isogeny `g = k ^ 2` is allowed, and with one
`g = k`.
-/

open Modular NumberField IsDedekindDomain.HeightOneSpectrum Real Module
open scoped MatrixGroups

namespace Serre.SmallImagePoint

variable {p : ℕ} [Fact p.Prime] (S : SmallImagePoint p)

open Matrix Finset in
/-- **Congruences with a conjugate that has a small isogeny.** This is the hypothesis on such
conjugates in `hasCommonMultipleOfHeightLE_congruentDifferences`. Let the conjugate `Q` be isogenous
to `P` in degree at most `p ^ 2`, and let `0 < k` and `k ^ 8 ≤ p`. Let the space `W` of matrices
carry a line into a line, as in Dickson's classification (`exists_carriesLine_mem`).
Consider the congruent images `R = X Q` (`IsCongruentIsogeny`) with `X ∈ SL₂(ℤ)` such that `X mod p`
lies in `W`; the `λ P - λ R` form the set `isogenousDifferences Q W 1`. Then there is one algebraic
`η ≠ 0` of height at most `12 * 10 ^ 40 H / k`, with `H` the reference height, such that in every
valuation ring of `ℂ` in which the bad modulus is a unit, every product of distinct `λ P - λ R`
divides `η` (`HasCommonMultipleOfHeightLE`). The `10 ^ 40` is the constant of `Intersection`, and
`12` counts the twelfth roots of unity. The gain `g` is only `k`: besides `g ^ 4 ≤ p`, the bound
used (`hasCommonMultipleOfHeightLE_isogenousDifferences` with `d = W = 1`) asks `g ^ 6 ≤ e` if the
cyclic isogeny has degree `e ≥ p`, and `k ^ 8 ≤ p ≤ e` gives this for `g = k`, not `g = k ^ 2`. -/
theorem HasSmallIsogeny.hasCommonMultipleOfHeightLE {S : SmallImagePoint p} {Q}
    (hQ : S.HasSmallIsogeny Q) {k : ℕ} (hk : 0 < k) (le_p : k ^ 8 ≤ p)
    (W) (carries : CarriesLine W) :
    HasCommonMultipleOfHeightLE S.badModulus (S.isogenousDifferences Q W 1)
      (12 * (10 ^ 40 * S.referenceHeight / k)) := by
  -- The cyclic isogeny `Z` from `Q` to `P` makes `P` a zero of the auxiliary function, whose order
  -- must stay low. If `Z` is invertible modulo `p`, sort the `X` into at most `12` spaces that miss
  -- `Z`, one for each twelfth root of unity (`SmallIsogenyReflection`).
  -- The claim holds with the height `c` for each space `V` that misses `Z`, and for all spaces if
  -- `Z` is singular, as it then has a large degree.
  set c : ℝ := 10 ^ 40 * S.referenceHeight / k
  have c_nonneg : 0 ≤ c := by positivity [S.referenceHeight_nonneg]
  set Z := reduce p (S.isogenyGenerator Q)
  have each {V} (carries : CarriesLine V) (singular : Z ∈ V → Z.det = 0) :
      HasCommonMultipleOfHeightLE S.badModulus (S.isogenousDifferences Q V 1) c := by
    -- Take `d = W = 1` and `g = k`, so that `T = k ^ 2` and `T ^ 4 ≤ p`. Both conditions on the
    -- degree `e` of `Z` come with `p ≤ e`.
    set e := S.isogenyDegree Q
    have pow_le {i} (hi : i ≤ 4) : (k ^ 2) ^ i ≤ p := by grw [hi, ← pow_mul, le_p]
    have sq_le : (k ^ 2) ^ 2 ≤ p := pow_le (by norm_num)
    have of_mem (isogeny : S.IsIsogenous Q) (mem : Z ∈ V) : (k ^ 2) ^ 1 ≤ e :=
      (pow_le (by norm_num)).trans (le_isogenyDegree isogeny (singular mem))
    have of_le (_ : S.IsIsogenous Q) (le : p ≤ e) : (k ^ 2) ^ 3 ≤ e :=
      (pow_le (by norm_num)).trans le
    simpa using S.hasCommonMultipleOfHeightLE_isogenousDifferences (d := 1) (g := k) (W := 1)
      one_pos hk (le_p := by simpa using sq_le) Q carries le_rfl
      (of_mem := by simpa using of_mem) (of_le := by simpa using of_le)
  by_cases! misses : Z ∈ W → Z.det = 0
  · exact (each carries misses).mono (by linarith)
  -- Otherwise `Z ∈ W` is invertible, and the matrices lie in at most `12` spaces that miss `Z`.
  obtain ⟨T, few, spaces, covers⟩ := exists_subspaces_notMem carries misses.1 misses.2
  have parts (V : T) := each (spaces V V.2).1 (absurd · (spaces V V.2).2)
  refine .mono (.of_cover parts ?cover) ?total
  case cover =>
    rintro O unit _ ⟨R, ⟨X, image, det_le, mem⟩, rfl⟩
    have det_eq : X.det = 1 := le_antisymm det_le image.isIsogeny.1
    -- The spaces cover those `X ∈ W` for which the dual of the isogeny `Y = X adj Z` from `P` to
    -- `R` is `B Y`, with `B` of order dividing `12` and without the eigenvalue `1`.
    have twisted : HasTwistedDual (reduce p X * Z.adjugate) :=
      image.hasTwistedDual unit det_eq hQ rfl misses.2
    obtain ⟨V, hV, mem⟩ := covers _ mem (by simp [det_reduce, det_eq]) twisted
    exact ⟨⟨V, hV⟩, R, ⟨X, image, det_le, mem⟩, rfl⟩
  case total =>
    -- The sum of the heights has `#T ≤ 12` terms `c`.
    calc _ = #T * c := by simp
      _ ≤ 12 * c := by grw [few, Nat.cast_ofNat]

open Finset in
/-- **Hilbert's bound for the different.** Let the valuation ring `O` of `ℂ`, in which the bad
modulus `M` is a unit, lie above the prime `v` of `K = ℚ(λ P)`. Then a generator `c` of the
different of `K` at `v` divides in `O` the product of a finite set of differences `λ P - λ R ≠ 0`,
for conjugates `R` of the point `P` of `Y(M)` with the same reduction. -/
theorem exists_different_dvd_prod_sub {O : ValuationSubring ℂ} (unit : O.valuation S.badModulus = 1)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 S.lambdaField)} (hO : O.LiesOver v.valuationRing) :
    ∃ c : S.lambdaField,
      v.ord c = v.differentExponent ℚ ∧ O.DividesProd c (S.congruentDifferences 1 O) := by
  -- Work in the field `L` of the point `P` of `Y(M)`, at the prime `w` below `O`.
  classical
  let K := S.lambdaField
  let L := S.levelField S.badModulus
  let _ : Algebra K L :=
    (IntermediateField.inclusion (S.lambdaField_le S.two_dvd_badModulus)).toAlgebra
  have : IsScalarTower K L ℂ := .of_algebraMap_eq' rfl
  obtain ⟨w, rfl, hw⟩ := hO.exists_under_eq L
  -- The different of `K` divides that of `L`.
  obtain ⟨c, ne, ord_c⟩ := (w.under (𝓞 K)).exists_ord_eq K ((w.under (𝓞 K)).differentExponent ℚ)
  let d := algebraMap K L c
  have ord_le : w.ord d ≤ w.differentExponent ℚ := by
    rw [w.ord_algebraMap, ord_c]
    exact mod_cast w.ramificationIdx_mul_differentExponent_le
  -- The poles of `f(P) / c` at `w` are bounded by the different. So its local trace, the sum over
  -- the set `E` of embeddings above `w`, is integral.
  let E : Finset (L →ₐ[ℚ] ℂ) := {τ | O.comap τ = w.valuationRing}
  have trace (f) : O.valuation (∑ τ : E, τ.1 d⁻¹ * S.levelConjugate τ.1 f) ≤ O.valuation 1 := by
    have integral : w.valuation L (S.value f) ≤ 1 :=
      hw.le (f.2.apply_mem 1 (S.jInvariant_mem unit))
    have pole : w.valuation L (d⁻¹ * S.value f) ≤ .exp (w.differentExponent ℚ : ℤ) := by
      grw [map_mul, integral]
      simpa [w.valuation_eq_exp_neg_ord, d, ne] using ord_le
    have mem : ∑ τ ∈ E, τ (d⁻¹ * S.value f) ∈ O := w.sum_embeddings_above_mem pole
    simpa [← E.sum_coe_sort] using mem
  -- The `τ (f(P))` are the values of `f` at level conjugates of `P`. Isolate the term of `P`. It
  -- belongs to the inclusion `τ₀`, and has the coefficient `1 / c`.
  let τ₀ : E := ⟨L.val, (mem_filter_univ _).2 hw⟩
  have images (τ : E) := S.isIsogenousImage_levelConjugate le_rfl τ.1
  have eq_iff (τ : E) : τ = τ₀ ↔ S.levelConjugate τ.1 = evalAt 1 S.P :=
    Subtype.ext_iff.trans S.eq_val_iff
  have divides : O.DividesProd (1 / (c : ℂ)⁻¹) (S.congruentDifferences 1 O) :=
    dividesProd_of_sum_le unit images eq_iff (c := (·.1 d⁻¹)) (by simpa [d] using ne) trace
  exact ⟨c, ord_c, by rwa [one_div, inv_inv] at divides⟩

/-- **The root discriminant of `K`.** For `0 < k` and `k ^ 8 ≤ p`, the logarithmic root discriminant
is at most `12 * 10 ^ 40 ([K : ℚ] / k ^ 2 + 12 s / k) H + (1 + ⌊log₂ [K : ℚ]⌋) log M`. Here
`K = ℚ(λ P)`, `M` is the bad modulus (`badModulus`), `H = h(j P) + (1 + log p) ^ 5 + log M`, and `s`
counts the conjugates isogenous to `P` in degree at most `p ^ 2`. The outer `12` counts the
lines in Dickson's classification (`exists_carriesLine_mem`), the inner `12` the twelfth roots of
unity; `10 ^ 40` is the constant of `Serre.Intersection`. -/
theorem log_rootDiscr_le {k : ℕ} (hk : 0 < k) (le_p : k ^ 8 ≤ p) :
    log (rootDiscr S.lambdaField) ≤
      12 * 10 ^ 40 * (finrank ℚ S.lambdaField / k ^ 2 + 12 * S.smallIsogenyCount / k) *
        S.referenceHeight +
      (1 + Nat.log 2 (finrank ℚ S.lambdaField)) * log S.badModulus := by
  -- The conjugates of the point `P` of `Y(M)` that are congruent to it are congruent images of
  -- degree one. So their differences `λ P - λ R` divide one number of small height.
  have multiple : HasCommonMultipleOfHeightLE S.badModulus (S.congruentDifferences 1) _ :=
    S.hasCommonMultipleOfHeightLE_congruentDifferences one_pos (pow_pos hk 2) (by simpa [← pow_mul])
      (by positivity [S.referenceHeight_nonneg]) fun _ hQ ↦ hQ.hasCommonMultipleOfHeightLE hk le_p
  -- Hensel's bound: the exponent of the different is at most `e (1 + log₂ [K : ℚ])`.
  let K := S.lambdaField
  have hensel (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      (v.differentExponent ℚ : ℝ) ≤ (1 + Nat.log 2 (finrank ℚ K)) * v.ord (v.p : K) := by
    grw [differentExponent_le_ramificationIdx_mul,
      Nat.log_anti_left one_lt_two (prime_p _).two_le, v.ord_p]
    exact le_of_eq (by push_cast; ring)
  -- Apply the intersection inequality to the different of `K`. At a good prime a generator of the
  -- different divides a product of differences.
  grw [log_rootDiscr_eq_primeAverage,
    multiple.primeAverage_le (by fun_prop) (by positivity) hensel fun v O hO unit _ ↦ ?_]
  · exact le_of_eq (by push_cast; ring)
  obtain ⟨c, ord_eq, divides⟩ := S.exists_different_dvd_prod_sub unit hO
  exact ⟨c, mod_cast ord_eq.ge, divides⟩

end Serre.SmallImagePoint

