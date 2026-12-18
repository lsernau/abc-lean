import Lib.Modular.Galois.Kronecker
import Lib.NumberField.Prime.CoprimeIntegers
import New.Corollaries.Serre.Intersection

/-!
# Frobenius congruences and a lower bound for the height

This file shows, for Serre uniformity, that a curve without CM and with small Galois image modulo a
large prime `p` has large height, a known result in effective form. Let `P` be a point of small
image without CM, central in its isogeny class (`SmallImagePoint`), `λ` the Legendre function,
`K = ℚ(λ P)`, `M` the bad modulus, `H = h(j P) + (1 + log p) ^ 5 + log M`, and `s` the number of
conjugates of `P` isogenous to it in degree at most `p ^ 2`. For `n ≤ p ^ (1 / 4)` the result is
`n ^ 2 ≪ ([K : ℚ] + n s) H` (`sq_le_referenceHeight`). `Serre.Main` takes `n = k ^ 2`, where
`[K : ℚ]` is small against `k ^ 2` and `s` against `k ≈ p ^ (1 / 8)`, and gets `H ≥ 100 k`.

Idea: let `l ≤ n ^ 2` be a prime that does not divide `M`. Modulo `l` some isogeny of degree `l` is
the Frobenius morphism, so `P` is congruent to a Hecke point of a conjugate. In formulas, for a
modular function `f` over `ℤ` of level `M`, Kronecker's congruence `T_l f ≡ f ^ l` and
`Tr x ^ l ≡ Tr x` give `∑ f(x) ≡ ∑ f(x')` modulo `l`. Here `x` runs over the conjugates of the point
`P` of `Y(M)`, and `x'` over their Hecke points. Interpolation isolates the term of `P`, and `l`
divides a product of differences `λ P - λ R` over points `R` with the reduction of `P`
(`dividesProd_prime`). By `Intersection` one number of small height is divisible by all
such `l`, whose logarithms add up to about `n ^ 2`.

Reference: Masser, Wüstholz, Galois properties of division fields of elliptic curves, Bull. LMS 1993
(as cited in Bost, Bourbaki 795, Thm 3.8, and Ţurcaş, arXiv 2612.13015, §1.1).
-/

open UpperHalfPlane Matrix Modular NumberField IsDedekindDomain Finset
  Real Module
open scoped MatrixGroups Classical

namespace Serre.SmallImagePoint

variable {p : ℕ} [Fact p.Prime] (S : SmallImagePoint p) {n : ℕ}

/-! ### Hecke points of the level conjugates

A point of `Y(M)` is a pair `(Y, z)` of a matrix modulo `M` and a point of `ℍ`; a function `f` has
the value `evalAt Y z f` there, and `P` stands for `(1, P)`. This point is defined over a field
`L ⊇ K` (`levelField`), in which `f` has the value `S.value f`. Its images under the embeddings `τ`
of `L` are the *level conjugates*, pairs `(Y, Q)` with `Q` among the conjugates `S.conjugates`.
The *Hecke points* of `(Y, Q)` are the `(B Y, B Q)`, for the `l + 1` Hecke matrices `B` of degree
`l` (`heckeReps l`), with `B Q` written `moebiusAct B Q`. The valuation ring `O` lies above the
prime `l`, and `M` is a unit in it; so `l ∤ M`, and `l` is called good. The bound `d` for degrees
will be `n ^ 2`. -/

section Prime

variable {S} {l d : ℕ} (hl : l.Prime)
include hl

/-- Let `l ≤ p ^ 2` be a good prime. Then no Hecke point of degree `l` of a conjugate has the
invariant `j P`, because the degrees up to `p ^ 2` of the cyclic isogenies from conjugates to `P`
divide the bad modulus. -/
theorem jInvariant_moebiusAct_ne (good : ¬l ∣ S.badModulus) (small : l ≤ p ^ 2) (Q : S.conjugates)
    {B} (hB : B ∈ heckeReps l) : jInvariant (moebiusAct B Q) ≠ jInvariant S.P := fun eq ↦ by
  -- Otherwise the cyclic isogeny from `Q` to `P` has the degree `l`, as a prime has no square
  -- factor.
  have link : IsIsogenousInDegree l (jInvariant Q) (jInvariant S.P) := by
    simpa only [det_of_mem_heckeReps hB, eq] using! (isIsogeny_moebiusAct hB Q).isIsogenousInDegree
  obtain ⟨linked, k, eq⟩ := exists_eq_sq_mul_isogenyDegree link
  obtain rfl : k = 1 := Nat.isUnit_iff.1 (hl.squarefree k ⟨_, by rw [eq, sq]⟩)
  obtain rfl : l = S.isogenyDegree Q := by simpa using eq
  exact good (dvd_of_mul_left_dvd (HasSmallIsogeny.dvd_badModulus ⟨linked, small⟩))

variable {O : ValuationSubring ℂ} (l_lt : O.valuation l < 1) (unit : O.valuation S.badModulus = 1)
include l_lt unit

/-- **The Hecke operator keeps the sum of the conjugates modulo `l`.** Let `O` lie above the good
prime `l`. List the level conjugates of `P`, under the embeddings `τ` of its field, as points `Q τ`
with level structures `Y τ`. The sums of a modular function `f` over `ℤ` over these points and over
their Hecke points of degree `l` are congruent modulo `l O`. -/
theorem valuation_sum_sub_heckeSum_le {Q : (S.levelField S.badModulus →ₐ[ℚ] ℂ) → S.conjugates}
    {Y : _ → MatMod S.badModulus} (conj : ∀ τ, S.levelConjugate τ = evalAt (Y τ) (Q τ)) (f) :
    O.valuation (∑ τ, S.levelConjugate τ f - ∑ τ, ∑ B ∈ heckeReps l,
      evalAt (reduce _ B * Y τ) (moebiusAct B (Q τ)) f) ≤ O.valuation l := by
  -- Both are congruent to the sum of the `l`-th powers, the first because it is a trace.
  have := Fact.mk hl
  let powers := ∑ τ, S.levelConjugate τ f ^ l
  rw [← sub_add_sub_cancel _ powers]
  refine O.valuation.map_add_le ?fermat ?kronecker
  case fermat =>
    exact valuation_sum_sub_sum_pow_le l_lt
      (fun τ ↦ (S.isIsogenousImage_levelConjugate le_rfl τ).apply_mem unit f)
      (trace_eq_sum_embeddings (K := ℚ) ℂ)
  case kronecker =>
    rw [← sum_sub_distrib]
    refine O.valuation.map_sum_le fun τ _ ↦ ?_
    rw [conj]
    exact valuation_pow_sub_heckeSum_le l_lt unit (S.jInvariant_conjugate_mem _ unit) _ f.2

/-- **Kronecker's congruence for points.** Let `O` lie above a prime `l ≤ d` that does not divide
the bad modulus `M`, with `l ≤ p ^ 2`. Then `l` divides the product of a finite set of differences
`λ P - λ R ≠ 0`, for points `R` of `Y(M)` that have the reduction of `P` and are isogenous to
conjugates of `P` in degree at most `d`. Apply the congruence of `valuation_sum_sub_heckeSum_le` to
a product that vanishes at all level conjugates and Hecke points but `P`. Its value at `P` is a unit
times the differences of `λ` at the points congruent to `P`
(`dividesProd_of_sum_le`). -/
theorem dividesProd_prime (le : l ≤ d) (small : l ≤ p ^ 2) :
    O.DividesProd l (S.congruentDifferences d O) := by
  -- The Hecke operator gives a linear congruence modulo `l` between the values of modular functions
  -- at the conjugates of `P` and at their Hecke points. The embedding `τ` carries `P` to the point
  -- `Q τ` with the level structure `Y τ`.
  choose σ Q Y hY conj using S.exists_isGaloisMatrix_of_embedding (N := S.badModulus)
  -- List these points by `inl τ`, and their Hecke points by `inr (τ, B)`, with the signs `1`, `-1`.
  let E := S.levelField S.badModulus →ₐ[ℚ] ℂ
  let x : E ⊕ E × heckeReps l → _ :=
    Sum.elim S.levelConjugate fun (τ, B) ↦ evalAt (reduce _ B * Y τ) (moebiusAct B (Q τ))
  let sign : E ⊕ E × heckeReps l → ℂ := Sum.elim 1 (-1)
  have images : ∀ i, S.IsIsogenousImage d (x i)
    | .inl τ => S.isIsogenousImage_levelConjugate (hl.one_le.trans le) τ
    | .inr (τ, B) => ⟨hY τ, isIsogeny_moebiusAct B.2 _, by simpa [det_of_mem_heckeReps B.2]⟩
  -- Only one of the points is `P`: conjugates have other values, Hecke points another `j`.
  have good : ¬l ∣ S.badModulus := (O.valuation.map_natCast_eq_one_iff hl l_lt).1 unit
  have eq_iff : ∀ i, i = .inl (S.levelField _).val ↔ x i = evalAt 1 S.P
    | .inl τ => by simp [x, S.eq_val_iff]
    | .inr (τ, B) => iff_of_false Sum.inr_ne_inl fun eq ↦
        have j_eq : jInvariant (moebiusAct B (Q τ)) = jInvariant S.P := by
          simpa [x] using congr($eq ⟨_, jFunction_mem_arithmeticForms⟩)
        jInvariant_moebiusAct_ne hl good small (Q τ) B.2 j_eq
  -- The signed sum of the values is divisible by `l`.
  have congruence (f) : O.valuation (∑ i, sign i * x i f) ≤ O.valuation l := by
    have sum_eq : ∑ i, sign i * x i f = ∑ τ, S.levelConjugate τ f -
        ∑ τ, ∑ B ∈ heckeReps l, evalAt (reduce _ B * Y τ) (moebiusAct B (Q τ)) f := by
      simp [sign, x, E, Fintype.sum_prod_type, ← sum_attach (heckeReps l), sub_eq_add_neg]
    rw [sum_eq]
    exact valuation_sum_sub_heckeSum_le hl l_lt unit conj f
  -- Isolate the term of `P`, which has the sign `1`.
  simpa [sign] using dividesProd_of_sum_le unit images eq_iff one_ne_zero congruence

end Prime

/-! ### The lower bound -/

/-- **A small Galois image forces a large height.** Let `P` have no CM and a Galois image modulo `p`
not containing `SL₂(𝔽_p)`, and let it be central: no isogeny of square degree leads to a conjugate
with another `j`-invariant (`SmallImagePoint`). If `100 ≤ n` and `n ^ 4 ≤ p`, then
`n ^ 2 ≤ 10 ^ 43 ([K : ℚ] + n s) H`. Here `K = ℚ(λ P)`, `s` is the number of conjugates isogenous to
`P` in degree at most `p ^ 2`, and `H = h(j P) + (1 + log p) ^ 5 + log M` is the reference
height, where `M` is a multiple of all bad primes (`badModulus`). -/
theorem sq_le_referenceHeight (hn : 100 ≤ n) (hnp : n ^ 4 ≤ p) :
    (n ^ 2 : ℝ) ≤
      10 ^ 43 * S.referenceHeight * (finrank ℚ S.lambdaField + n * S.smallIsogenyCount) := by
  -- By Chebyshev's bound the primorial `N` of `n ^ 2` is large. By Kronecker's congruence its good
  -- primes divide one number of height `O(a H)`, and the bad primes cost only `log M ≤ H`.
  let a : ℝ := finrank ℚ S.lambdaField + n * S.smallIsogenyCount
  let N := primorial (n ^ 2)
  have chebyshev : (n ^ 2 / 10 : ℝ) ≤ log N :=
    calc (n ^ 2 / 10 : ℝ) ≤ Chebyshev.theta (n ^ 2) := Chebyshev.sq_div_ten_le_theta (mod_cast hn)
      _ = log N := by rw [Chebyshev.theta_eq_log_primorial, ← Nat.cast_pow, Nat.floor_natCast]
  -- By `Intersection` a conjugate costs `O(H)`, or `O(n H)` if it has a small isogeny.
  have pos : 0 < n := by omega
  have le_p : (1 ^ 2 * n ^ 2) ^ 2 ≤ p := by simpa [← pow_mul]
  have special (Q) (_ : S.HasSmallIsogeny Q) (V) (carries : CarriesLine V) :
      HasCommonMultipleOfHeightLE S.badModulus (S.isogenousDifferences Q V (n ^ 2))
        (10 ^ 40 * S.referenceHeight * n) := by
    simpa using S.hasCommonMultipleOfHeightLE_isogenousDifferences (pow_pos pos 2) one_pos le_p Q
      carries (W := n) pos
      (fun isogeny _ ↦ by simpa using! Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 isogeny.1.ne'))
      fun _ le ↦ by grw [← le, ← hnp, one_pow, one_mul, ← pow_mul, ← pow_add]
  have multiple : HasCommonMultipleOfHeightLE S.badModulus (S.congruentDifferences (n ^ 2))
      (10 ^ 40 * S.referenceHeight * (12 * a)) := by
    convert S.hasCommonMultipleOfHeightLE_congruentDifferences (pow_pos pos 2) one_pos le_p
      (by positivity [S.referenceHeight_nonneg]) special using 1
    push_cast
    ring
  -- Apply the intersection inequality to the divisor of the squarefree number `N`.
  have ord_le (v : HeightOneSpectrum (𝓞 ℚ)) : (v.ord (N : ℚ) : ℝ) ≤ v.ord (v.p : ℚ) := by
    grw [v.ord_natCast, v.ord_p, (squarefree_primorial _).natFactorization_le_one,
      Nat.cast_one, mul_one]
  have intersection : primeAverage (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ v.ord (N : ℚ)) ≤
      10 ^ 40 * S.referenceHeight * (12 * a) + 1 * log S.badModulus := by
    refine multiple.primeAverage_le (by fun_prop) zero_le_one (by simpa only [one_mul])
      fun v O hO unit pos ↦ ?_
    -- Let `O` be a good place above a prime `l` of `N`. Some element of order at least that of `N`
    -- must divide a product of differences. The prime `l` itself does.
    set l := v.p
    have le : l ≤ n ^ 2 := v.prime_p.dvd_primorial_iff.1 <|
      by_contra fun not_dvd ↦ by simp [N, v.ord_natCast_of_not_dvd not_dvd] at pos
    have small : l ≤ p ^ 2 := by grw [le, ← hnp, ← Nat.le_self_pow four_ne_zero n]
    have divides : O.DividesProd l (S.congruentDifferences (n ^ 2) O) :=
      dividesProd_prime v.prime_p hO.valuation_p_lt_one unit le small
    exact ⟨l, ord_le v, by simpa⟩
  have bad_le : log S.badModulus ≤ S.referenceHeight * a :=
    calc log S.badModulus ≤ S.referenceHeight :=
          le_add_of_nonneg_left (by positivity [absLogHeight₁_nonneg (jInvariant S.P)])
      _ ≤ S.referenceHeight * a := le_mul_of_one_le_right S.referenceHeight_nonneg <|
          le_add_of_le_of_nonneg (mod_cast finrank_pos) (by positivity)
  calc (n ^ 2 : ℝ) ≤ 10 * log N := by linarith only [chebyshev]
    _ ≤ 10 * (10 ^ 40 * S.referenceHeight * (12 * a) + log S.badModulus) := by
        grw [← primeAverage_ord_natCast (K := ℚ) N, intersection, one_mul]
    _ ≤ 10 ^ 43 * S.referenceHeight * a := by
        linarith only [bad_le, log_natCast_nonneg S.badModulus]

end Serre.SmallImagePoint

