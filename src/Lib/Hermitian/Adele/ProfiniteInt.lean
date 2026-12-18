import Mathlib

/-!
# The profinite integers

This file defines the ring `ℤ̂` (`ProfiniteInt`) as the product of the rings `ℤ_l` over all primes
`l`, and compares it with the inverse limit of the rings `ℤ / N`.

The Chinese remainder theorem gives a ring homomorphism `reduce N` from `ℤ̂` to `ℤ / N`, whose
kernel is `N ℤ̂` (`reduce_eq_zero_iff_dvd`). The reductions modulo all `N ≥ 1` determine an element
(`ext_reduce`) and are continuous (`continuous_reduce`). The ring is used for the finite adeles and
for level structures.
-/

noncomputable section

theorem Padic.norm_natCast_le_of_dvd {l M M' : ℕ} [Fact l.Prime] (dvd : M ∣ M') :
    ‖(M' : ℚ_[l])‖ ≤ ‖(M : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := dvd
  grw [Nat.cast_mul, norm_mul, IsUltrametricDist.norm_natCast_le_one ℚ_[l] c, mul_one]

namespace PadicInt

variable {l N : ℕ} [Fact l.Prime] {x : ℤ_[l]}

/-- An `l`-adic integer is a multiple of `N ≠ 0` if and only if it vanishes modulo the largest power
of `l` that divides `N`. -/
theorem natCast_dvd_iff (hN : N ≠ 0) : (N : ℤ_[l]) ∣ x ↔ toZModPow (N.factorization l) x = 0 := by
  have unit : IsUnit ((ordCompl[l] N : ℕ) : ℤ_[l]) :=
    isUnit_iff.2 (norm_natCast_eq_one_iff.2 (Nat.coprime_ordCompl Fact.out hN))
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N l]
  rw [Nat.cast_mul, unit.mul_right_dvd, ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton,
    Nat.cast_pow]

/-- In `ℤ_l`, `a` divides `x` if and only if the absolute value of `x` is at most that of `a`. -/
theorem dvd_iff_norm_le {a : ℤ_[l]} : a ∣ x ↔ ‖x‖ ≤ ‖a‖ :=
  (Valuation.integer.integers (NormedField.valuation (K := ℚ_[l]))).dvd_iff_le

end PadicInt

/-- A member `l` of the type of primes is prime, in the form that `ℤ_[l]` and `ℚ_[l]` ask for. -/
instance Nat.Primes.fact_prime (l : Nat.Primes) : Fact l.1.Prime := ⟨l.2⟩

/-- The profinite completion `ℤ̂` of `ℤ`: the product of the rings of `l`-adic integers. No
isomorphism with the inverse limit of the rings `ℤ / N` is proved. -/
abbrev ProfiniteInt : Type := ∀ l : Nat.Primes, ℤ_[l]

namespace ProfiniteInt

variable {N N' : ℕ} [NeZero N] [NeZero N'] {x y : ProfiniteInt}

/-- Reduction modulo `N`, from `ℤ̂` to `ℤ / N`: the `l`-adic component is reduced modulo the largest
power of `l` that divides `N`, and these residues are combined by the Chinese remainder theorem. -/
@[irreducible] def reduce (N : ℕ) [NeZero N] : ProfiniteInt →+* ZMod N :=
  (ZMod.equivPi N (NeZero.ne N)).symm.toRingHom.comp <| RingHom.pi fun l : N.primeFactors ↦
    letI p : Nat.Primes := ⟨l, Nat.prime_of_mem_primeFactors l.2⟩
    (PadicInt.toZModPow (p := p) (N.factorization p)).comp (Pi.evalRingHom _ p)

/-- Two profinite integers are congruent modulo `N` if and only if, for every prime `l`, their
components at `l` are congruent modulo the largest power of `l` that divides `N`. -/
theorem reduce_eq_iff_forall : reduce N x = reduce N y ↔
    ∀ l, (x l).toZModPow (N.factorization l) = (y l).toZModPow (N.factorization l) := by
  rw [reduce]
  refine (ZMod.equivPi N (NeZero.ne N)).symm.injective.eq_iff.trans
    ⟨fun congr l ↦ ?_, fun congr ↦ funext fun l ↦ congr _⟩
  by_cases mem : l.1 ∈ N.primeFactors
  · -- For the prime factors of `N` this is the Chinese remainder theorem.
    exact congrFun congr ⟨l, mem⟩
  · -- For the other primes the condition is a congruence modulo `1`.
    rw [Finsupp.notMem_support_iff.1 mem]
    exact Subsingleton.elim (α := ZMod 1) _ _

/-- The kernel of the reduction modulo `N` is `N ℤ̂`. -/
theorem reduce_eq_zero_iff_dvd : reduce N x = 0 ↔ (N : ProfiniteInt) ∣ x := by
  rw [← map_zero (reduce N), reduce_eq_iff_forall]
  simp [pi_dvd_iff, PadicInt.natCast_dvd_iff (NeZero.ne N)]

/-- Two profinite integers are congruent modulo `N` if and only if they differ by a multiple of
`N`. -/
theorem reduce_eq_iff_exists_add : reduce N x = reduce N y ↔ ∃ w, x = y + N • w := by
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero_iff_dvd]
  simp only [dvd_def, sub_eq_iff_eq_add', nsmul_eq_mul]

/-- An integer divides another in `ℤ̂` if and only if it does so in `ℤ`. -/
theorem intCast_dvd_iff {n m : ℤ} : (n : ProfiniteInt) ∣ m ↔ n ∣ m := by
  -- Up to sign `n` is a natural number `N`, and both sides say that `m` vanishes modulo `N`.
  suffices nat : ∀ N : ℕ, (N : ProfiniteInt) ∣ m ↔ (N : ℤ) ∣ m by
    obtain ⟨N, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [nat]
  intro N
  obtain rfl | ⟨_⟩ := eq_zero_or_neZero N
  · simp
  · rw [← reduce_eq_zero_iff_dvd, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The residue modulo a multiple of `N` determines the residue modulo `N`. -/
theorem castHom_reduce (dvd : N ∣ N') (x : ProfiniteInt) :
    ZMod.castHom dvd (ZMod N) (reduce N' x) = reduce N x := by
  -- Modulo `N'` the element `x` is congruent to a natural number `z`, and both sides are `z`.
  obtain ⟨z, w, rfl⟩ : ∃ (z : ℕ) (w : ProfiniteInt), x = z + N' • w :=
    ⟨(reduce N' x).val, reduce_eq_iff_exists_add.1 (by simp)⟩
  simp [(ZMod.natCast_eq_zero_iff ..).2 dvd, -ZMod.castHom_apply]

/-- Profinite integers that are congruent modulo every `N` are equal. -/
theorem ext_reduce (h : ∀ (N : ℕ) [NeZero N], reduce N x = reduce N y) : x = y :=
  funext fun l ↦ PadicInt.ext_of_toZModPow.1 fun k ↦ by
    have congr := reduce_eq_iff_forall.1 (h (l ^ k)) l
    rwa [Nat.factorization_pow_self l.2] at congr

/-- Reduction modulo `N` is continuous: its kernel `N ℤ̂` is compact and of finite index, so
open. -/
theorem continuous_reduce (N : ℕ) [NeZero N] : Continuous (reduce N) := by
  have closed : IsClosed ((reduce N).toAddMonoidHom.ker : Set ProfiniteInt) := by
    convert (isCompact_range (continuous_const_mul (N : ProfiniteInt))).isClosed
    exact Set.ext fun _ ↦ reduce_eq_zero_iff_dvd.trans (exists_congr fun _ ↦ eq_comm)
  refine continuous_of_continuousAt_zero (reduce N) ?_
  simpa [ContinuousAt] using!
    (AddSubgroup.isOpen_of_isClosed_of_finiteIndex _ closed).mem_nhds (zero_mem _)

end ProfiniteInt
