import Lib.Chevalley.Building.Valued
import Lib.Padic.Ramification.Witt
import Lib.Valuation.LinearAlgebra.CongruenceSubgroup

/-!
# Tame extensions of the Witt field of a place

This file describes the tamely ramified extensions of the completed maximal unramified extension `K`
of `ℚ_p`. Here `ℂ` is identified with `ℂ_p` by a place `v` with valuation ring `O`, `W ⊆ ℂ` is the
ring of Witt vectors of the residue field, and `K = W[1/p]`, the Witt field, is the fixed field of
inertia.

Let `ϖ` be an `ε`-th root of `p`. If `ε` is prime to `p`, then `K(ϖ)` contains each Galois
extension of `K` whose degree divides `ε` (`smul_eq_of_smul_root_eq`). For each `z` in the maximal
ideal of `K(ϖ)` there is `P` in `X O[X]` with `γ z = P(γ ϖ)` for all `γ` in inertia
(`exists_integral_interpolation`). These fields serve as splitting fields of tori over `ℚ_p` in
`Lib.Chevalley.Torus`.

Reference: Serre, Local Fields, 1979; Lang, Algebraic Number Theory, 2nd ed., 1994.
-/

open IsLocalRing Polynomial MulAction

noncomputable section

/-- If the prime `p` divides `x ^ n`, then `p x` divides `(x + 1) ^ p ^ n - 1`. -/
theorem natCast_mul_dvd_add_one_pow_sub_one {R : Type*} [CommRing R] {p n : ℕ} (prime : p.Prime)
    {x : R} (dvd : ↑p ∣ x ^ n) : p * x ∣ (x + 1) ^ p ^ n - 1 := by
  -- By the binomial theorem this is `x ^ p ^ n + p x r`, and `n < p ^ n`.
  obtain ⟨r, binomial⟩ := exists_add_pow_prime_pow_eq prime x 1 n
  have top : p * x ∣ x ^ p ^ n := (mul_dvd_mul_right dvd x).trans <|
    pow_succ x n ▸ pow_dvd_pow x (Nat.lt_pow_self prime.one_lt)
  simpa [binomial, add_right_comm] using top.add (dvd_mul_right _ r)

/-! ### The valuation ring of the Witt field -/

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)

/-- `p` is a uniformiser of `W`. -/
theorem irreducible_prime : Irreducible (p : v.wittIntegers) := by
  simpa only [map_natCast] using (WittVector.irreducible p).map v.wittIntegersEquiv

variable {v} in
/-- An element `a` of `K` lies in `W` if `|p a| < 1`, as `p` is a uniformiser of `K`. -/
theorem mem_wittIntegers_of_abs_mul_lt_one {a : v.WittField}
    (small : v.abs (v.ofWittField (p * a)) < 1) : a ∈ v.wittIntegers := by
  simpa [wittIntegers, mem_ring_iff, v.isPadic_abs.apply_prime, NeZero.pos] using
    abs_le_of_mem_inertiaField (smul_ofWittField · _) small

variable {v} in
/-- The units of the valuation ring are the numbers of absolute value `1`. -/
theorem residue_ne_zero_iff_abs_eq_one {a : v.ring} : residue _ a ≠ 0 ↔ v.abs a = 1 :=
  residue_eq_zero_iff_abs_lt_one.not.trans (v.mem_ring_iff.1 a.2).not_lt_iff_eq

/-- **Maximum principle.** At some unit of the valuation ring a complex polynomial is at least as
large as at `0`. -/
theorem exists_abs_eval_zero_le (P : ℂ[X]) :
    ∃ x, v.abs x = 1 ∧ v.abs (P.eval 0) ≤ v.abs (P.eval x) := by
  -- `P` is as large as its coefficients where a polynomial `R ≠ 0` over the residue field does not
  -- vanish. That field is infinite, so `R` does not vanish at the nonzero residue of some `x`.
  obtain ⟨R, ne, -, large⟩ := v.ring.maximum_principle (P.toMvPolynomial ())
  obtain ⟨r, unit, off⟩ : ∃ r, (∀ i, r i ≠ 0) ∧ R.eval r ≠ 0 := by
    simpa using mt (MvPolynomial.funext_set (fun _ ↦ {0}ᶜ)
      fun _ ↦ (Set.finite_singleton 0).infinite_compl) ne
  obtain ⟨x, rfl⟩ := residue_surjective.comp_left r
  refine ⟨x (), residue_ne_zero_iff_abs_eq_one.1 (unit ()), ?_⟩
  simpa [← ring_valuation_le_iff, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero] using
    large x off 0

open Filter in
variable {v} in
/-- The powers `a ^ k!` of a unit of the valuation ring are congruent to `1` modulo `p ^ 2` for all
large `k`. -/
theorem eventually_abs_pow_factorial_sub_one_le {a : ℂ} (unit : v.abs a = 1) :
    ∀ᶠ k : ℕ in atTop, v.abs (a ^ k.factorial - 1) ≤ v.abs p ^ 2 := by
  -- The residue of `a` is a root of unity, so some `x = a ^ (1 + m) - 1` is small.
  lift a to v.ring using unit.le
  have prime : p.Prime := Fact.out
  obtain ⟨f, pos, periodic⟩ := v.exists_pow_eq_self (residue _ a)
  obtain ⟨m, eq : p ^ f = 1 + m + 1⟩ :=
    Nat.exists_eq_add_of_lt (Nat.one_lt_pow pos.ne' prime.one_lt)
  let x := a ^ (1 + m) - 1
  have ne : residue _ a ≠ 0 := residue_ne_zero_iff_abs_eq_one.2 unit
  have small : v.abs x < 1 :=
    residue_eq_zero_iff_abs_lt_one.1 (by simpa [x, eq, pow_succ, ne, sub_eq_zero] using periodic)
  -- As `p` divides some `x ^ N`, we have `(x + 1) ^ p ^ N ≡ 1` modulo `p`. A further `p`-th power
  -- gains a factor `p`.
  obtain ⟨N, close : v.abs x ^ N < v.abs p⟩ :=
    exists_pow_lt_of_lt_one (v.abs.pos (NeZero.ne (p : ℂ))) small
  have congruent : ↑p ∣ (x + 1) ^ p ^ N - 1 := dvd_of_mul_right_dvd <|
    natCast_mul_dvd_add_one_pow_sub_one prime (dvd_iff_abs_le.2 (by simpa using close.le))
  have power : (p : v.ring) ^ 2 ∣ a ^ ((1 + m) * p ^ N * p) - 1 := by
    simpa [x, pow_mul] using dvd_sub_pow_of_dvd_sub congruent 1
  filter_upwards [eventually_ge_atTop ((1 + m) * p ^ N * p)] with k le
  simpa using dvd_iff_abs_le.1
    (power.trans (dvd_pow_sub_one_of_dvd (Nat.dvd_factorial (NeZero.pos _) le)))

/-! ### Norms and traces -/

variable {v} {ε : ℕ} {J : Subgroup v.inertia} {z ϖ : ℂ} {γ : v.inertia}

/-- The trace of an element fixed by `J` lies in `K`. -/
theorem sum_out_smul_mem [Fintype (v.inertia ⧸ J)] (hz : z ∈ FixedPoints.subfield J ℂ) :
    ∑ q : v.inertia ⧸ J, q.out • z ∈ v.ofWittField.fieldRange :=
  mem_range_ofWittField fun γ ↦
    Finset.smul_sum.trans (Fintype.sum_equiv (toPerm γ) _ _ (smul_out_smul hz γ))

/-- Let `ϖ ^ ε = p`, and let `J` be a subgroup of inertia whose index divides `ε`. Every nonzero
number fixed by `J` has the absolute value of an integer power of `ϖ`. -/
theorem exists_abs_eq_abs_root_zpow (hϖ : ϖ ^ ε = p) (dvd : J.index ∣ ε)
    (hz : z ∈ FixedPoints.subfield J ℂ) (ne : z ≠ 0) : ∃ r : ℤ, v.abs z = v.abs ϖ ^ r := by
  -- For the index `d`, with `ε = d k`, we have `|z| ^ d = |p| ^ r = (|ϖ| ^ (k r)) ^ d`.
  obtain ⟨k, rfl⟩ := dvd
  have finite : J.FiniteIndex := ⟨left_ne_zero_of_mul (pos_of_pow_eq_prime hϖ).ne'⟩
  obtain ⟨r, order⟩ := exists_abs_pow_index_eq_zpow hz ne
  use k * r
  rw [← pow_left_inj₀ (v.abs.nonneg _) (by positivity) finite.index_ne_zero]
  simp [order, ← hϖ, ← zpow_natCast, ← zpow_mul, mul_comm, mul_assoc]

variable (v) in
/-- For finitely many nonzero complex numbers there is one root `π` of `p` such that each of them
has the absolute value of an integer power of `π`. -/
theorem exists_forall_abs_eq_zpow {ι : Type} [Finite ι] {a : ι → ℂ} (ne : ∀ i, a i ≠ 0) :
    ∃ (e : ℕ) (π : ℂˣ), (π : ℂ) ^ e = p ∧
      ∀ i, ∃ r : ℤ, v.abs (a i) = v.abs π ^ r := by
  -- They have the absolute values of algebraic numbers `y i`, fixed by a subgroup of finite index.
  choose y algebraic close using fun i ↦ v.exists_isIntegral_abs_sub_lt (a i) (v.abs.pos (ne i))
  have same (i) : v.abs (y i) = v.abs (a i) :=
    abs_eq_of_abs_sub_lt ((v.abs.map_sub ..).trans_lt (close i))
  let S (i) := stabilizer v.inertia (y i)
  have finite : (⨅ i, S i).FiniteIndex :=
    Subgroup.finiteIndex_iInf fun i ↦
      finite_orbit_iff.1 ((algebraic i).isAlgebraic.finite_orbit _)
  obtain ⟨π, root⟩ := exists_pow_eq_prime p finite.index_ne_zero
  refine ⟨_, π, root, fun i ↦ ?_⟩
  rw [← same]
  exact exists_abs_eq_abs_root_zpow root dvd_rfl (fun γ ↦ iInf_le S i γ.2) fun zero ↦ by
    simpa [zero, ne] using (same i).symm

/-! ### Tame extensions -/

/-- **Tame extensions lie in `K(ϖ)`.** Let `w` be a homomorphism from inertia to a group of order
`ε` prime to `p`, and let `ϖ ^ ε = p`. An element of inertia that fixes `ϖ` fixes the fixed field of
the kernel of `w` pointwise. -/
theorem smul_eq_of_smul_root_eq {G : Type*} [Group G] {w : v.inertia →* G}
    (hϖ : ϖ ^ Nat.card G = p) (tame : ¬p ∣ Nat.card G) (fixes : γ • ϖ = ϖ)
    (hz : z ∈ FixedPoints.subfield w.ker ℂ) : γ • z = z := by
  -- Otherwise `γ z - z` is a unit `u` times a power of `ϖ`.
  by_contra ne
  set ε := Nat.card G
  have dvd : w.ker.index ∣ ε := Subgroup.index_ker w ▸ w.range.card_subgroup_dvd_card
  obtain ⟨r, size⟩ := exists_abs_eq_abs_root_zpow hϖ dvd
    (sub_mem (smul_mem_fixedPoints_of_normal γ hz) hz) (sub_ne_zero.2 ne)
  let u := (γ • z - z) / ϖ ^ r
  have unit : v.ring.valuation u = 1 := AbsoluteValue.valuation_eq_one_iff.2 <| by
    simp [u, size, zpow_ne_zero, ne_zero_of_pow_eq_prime hϖ]
  -- Its conjugates under the powers of `γ` have the sum zero.
  have moved (k : ℕ) : γ ^ k • u = (γ ^ (k + 1) • z - γ ^ k • z) / ϖ ^ r := by
    have fixed : γ ^ k • ϖ = ϖ := pow_mem (mem_stabilizer_iff.2 fixes) k
    simp only [u, smul_div₀', smul_sub, smul_zpow₀', fixed, pow_succ, mul_smul]
  have zero : ∑ k ∈ Finset.range ε, γ ^ k • u = 0 := by
    have period : γ ^ ε • z = z := hz ⟨γ ^ ε, by simp [ε]⟩
    simp [moved, ← Finset.sum_div, Finset.sum_range_sub (γ ^ · • z), period]
  -- But the number `ε` of terms is a unit, so the sum is a unit.
  rw [← v.ring.valuation.map_natCast_eq_one_iff Fact.out v.valuation_natCast_lt_one] at tame
  have sum_unit : v.ring.valuation (∑ k ∈ Finset.range ε, γ ^ k • u) = 1 :=
    v.ring.valuation_sum_inertia (fun (k : ℕ) _ ↦ (γ ^ k).2.mem_inertia) (by simpa) unit
  simp [zero] at sum_unit

/-- **Integral interpolation.** Let `ϖ` be a root of `p`, and `z` a number of absolute value less
than `1` in `K(ϖ)`, the fixed field of the stabiliser of `ϖ`. There is a polynomial `P` with
integral coefficients and `P(0) = 0` such that `γ z = P(γ ϖ)` for all `γ` in inertia. -/
theorem exists_integral_interpolation (hϖ : ϖ ^ ε = p)
    (hz : z ∈ FixedPoints.subfield (stabilizer v.inertia ϖ) ℂ) (small : v.abs z < 1) :
    ∃ P : v.ring[X], P.eval 0 = 0 ∧ ∀ γ : v.inertia, P.eval₂ v.ring.subtype (γ • ϖ) = γ • z := by
  -- Write `z = ϖ ∑ a i ϖ ^ i` with `a i` in `W`. Inertia fixes the coefficients.
  lift z to v.ring using small.le
  lift ϖ to v.ring using mem_of_pow_eq_prime hϖ
  have root : ϖ ^ ε = p := Subtype.ext hϖ
  obtain ⟨y, fixed, rfl : z = ϖ * y⟩ := exists_eq_root_mul root hz small
  obtain ⟨a, rfl : ∑ i, _ = y⟩ := exists_sum_ofWitt_mul_pow_eq root fixed
  refine ⟨X * ∑ i, C (v.ofWitt (a i)) * X ^ i.1, by simp, fun γ ↦ ?_⟩
  simp [eval₂_finsetSum, Finset.smul_sum, Subgroup.smul_def, γ.2.map_ofWitt]

end PadicPlace
