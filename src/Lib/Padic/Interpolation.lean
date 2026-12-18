import Mathlib

/-!
# Newton interpolation and Skolem's method

This file shows that a polynomial that is `p`-adically small at many well separated points is small
at every point near them (Newton interpolation, `Polynomial.pow_dvd_eval`). Smallness is always
stated as divisibility.

The application is Skolem's method (`Module.End.card_lt_of_mul_pow_dvd`). Let `g = 1 + p² Z` be an
endomorphism of a free `ℤ`-module of rank `n`, and `ψ` a linear form with values in `ℤ_[p]` such
that `ψ x ≠ 0`. By the binomial theorem `ψ (g ^ k x)` is an analytic
function of `k`. So for `s > 2 n`, among exponents `k` that are pairwise incongruent modulo `p ^ a`,
fewer than `s` make it divisible by `p ^ ((a + 2) s) ψ x`.
`New.Shimura.GaloisOrbit.Families.SparseTranslates` uses this.
-/

open Finset Module Polynomial

/-- **Newton interpolation.** Let `F` be a polynomial over a domain. Take `m` nodes `y k`, `k ∈ T`,
that are congruent to `x` modulo `π` and whose pairwise differences divide `c ≠ 0`. If `(c π) ^ m`
divides the value of `F` at every node, then `π ^ m` divides `F(x)`. -/
theorem Polynomial.pow_dvd_eval {A κ : Type} [CommRing A] [IsDomain A] {F : A[X]} {c π x : A}
    (ne : c ≠ 0) {y : κ → A} (near : ∀ k, π ∣ x - y k) {T : Finset κ}
    (apart : (T : Set κ).Pairwise fun k l ↦ y k - y l ∣ c)
    (small : ∀ k ∈ T, (c * π) ^ #T ∣ F.eval (y k)) : π ^ #T ∣ F.eval x := by
  -- Induct on the nodes. The difference quotient `G` at one node `y l` is divisible by one factor
  -- `c` fewer at the other nodes, and `F(x) = F(y l) + (x - y l) G(x)`.
  induction T using Finset.cons_induction generalizing F with
  | empty => simp
  | cons l T notMem ih =>
    obtain ⟨G, factor⟩ := F.X_sub_C_dvd_sub_C_eval (a := y l)
    have quotient (t) : F.eval t - F.eval (y l) = (t - y l) * G.eval t := by
      simpa using congr(($factor).eval t)
    rw [card_cons] at small ⊢
    obtain ⟨first, others⟩ := (forall_mem_cons ..).1 small
    have next (k) (hk : k ∈ T) : (c * π) ^ #T ∣ G.eval (y k) := (mul_dvd_mul_iff_left ne).1 <|
      calc c * (c * π) ^ #T ∣ (c * π) ^ (#T + 1) := ⟨π, by ring⟩
        _ ∣ (y k - y l) * G.eval (y k) := quotient _ ▸ (others k hk).sub first
        _ ∣ c * G.eval (y k) :=
          mul_dvd_mul_right (apart (by simp [hk]) (by simp) (ne_of_mem_of_not_mem hk notMem)) _
    rw [← dvd_sub_left ((pow_dvd_pow_of_dvd (dvd_mul_left π c) _).trans first), quotient, pow_succ']
    exact mul_dvd_mul (near l) (ih (apart.mono (by simp)) next)

variable {p : ℕ} [Fact p.Prime]

/-- An integer that is not a multiple of `p ^ a` divides `p ^ a` in `ℤ_[p]`. -/
theorem PadicInt.intCast_dvd_pow {x : ℤ} {a : ℕ} (not_dvd : ¬ (p : ℤ) ^ a ∣ x) :
    (x : ℤ_[p]) ∣ p ^ a :=
  (ValuationRing.dvd_total ..).resolve_right (mt (pow_p_dvd_int_iff ..).1 not_dvd)

/-- One member of a nonempty family of `p`-adic integers divides all members. -/
theorem PadicInt.exists_forall_dvd {κ : Type} [Nonempty κ] (z : κ → ℤ_[p]) :
    ∃ i, ∀ j, z i ∣ z j :=
  -- Take a member of least valuation.
  let v := IsDiscreteValuationRing.addVal _ ∘ z
  ⟨v.argmin, fun j ↦ IsDiscreteValuationRing.addVal_le_iff_dvd.1 (v.argmin_le j)⟩

/-- The function `p ^ (2 j) (k choose j)` of `k` is a polynomial over `ℤ_[p]` in `p k`. -/
theorem PadicInt.exists_eval_eq_choose (j : ℕ) : ∃ r : ℤ_[p][X], ∀ k : ℕ,
    r.eval ((p : ℤ_[p]) * k) = (p ^ 2) ^ j * k.choose j := by
  -- Multiply `∏ (X - p i)` over `i < j` by the divided power `e = p ^ j / j!`, which is integral.
  let e := (dividedPowers p).dpow j p
  have e_eq : j.factorial * e = p ^ j :=
    (dividedPowers p).factorial_mul_dpow_eq_pow (Ideal.mem_span_singleton_self _)
  refine ⟨C e * (descPochhammer ℤ_[p] j).scaleRoots p, fun k ↦ ?_⟩
  simp only [eval_C_mul, scaleRoots_eval_mul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, descPochhammer_natDegree, Nat.cast_mul]
  linear_combination (k.choose j * p ^ j) * e_eq

variable {V : Type} [AddCommGroup V] {ψ : V →ₗ[ℤ] ℤ_[p]}

/-- A common divisor of the `ψ (T ^ k x)` with `k ≤ deg q` divides `ψ (q(T) x)`. -/
theorem Module.End.dvd_apply_aeval {T : End ℤ V} {x : V} {c : ℤ_[p]} {q : ℤ[X]}
    (dvd : ∀ k ≤ q.natDegree, c ∣ ψ ((T ^ k) x)) : c ∣ ψ (aeval T q x) := by
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  exact dvd_sum fun k hk ↦ dvd_smul_of_dvd _ (dvd k (mem_range_succ_iff.1 hk))

variable [Free ℤ V] [Module.Finite ℤ V]

/-- Let `Z` be an endomorphism of a free `ℤ`-module of rank `n`, and `ψ` a linear form with values
in `ℤ_[p]`. One of the `ψ (Z ^ i x)` with `i ≤ n` divides all `ψ (Z ^ j x)`. -/
theorem Module.End.exists_apply_pow_dvd (Z : End ℤ V) (x : V) :
    ∃ i ≤ finrank ℤ V, ∀ j : ℕ, ψ ((Z ^ i) x) ∣ ψ ((Z ^ j) x) := by
  obtain ⟨i, dvd⟩ := PadicInt.exists_forall_dvd fun i : Set.Iic (finrank ℤ V) ↦ ψ ((Z ^ i.1) x)
  refine ⟨i, i.2, fun j : ℕ ↦ ?_⟩
  -- By Cayley–Hamilton `Z ^ j` is a polynomial in `Z` of degree at most `n`.
  have degree : (X ^ j %ₘ Z.charpoly).natDegree ≤ finrank ℤ V := by
    grw [natDegree_modByMonic_le _ Z.charpoly_monic, Z.charpoly_natDegree]
  rw [Z.pow_eq_aeval_mod_charpoly j]
  exact dvd_apply_aeval fun k le ↦ dvd ⟨k, le.trans degree⟩

/-- **Skolem's method.** Let `g = 1 + p² Z` be an endomorphism of a free `ℤ`-module of rank `n`, let
`ψ x ≠ 0` and `s > 2 n`. A set of exponents `k` that are pairwise incongruent modulo `p ^ a`, and at
which `ψ (g ^ k x)` is a multiple of `p ^ ((a + 2) s) ψ x`, has fewer than `s` members. -/
theorem Module.End.card_lt_of_mul_pow_dvd {Z : End ℤ V} {x : V} (ne : ψ x ≠ 0) {s a : ℕ}
    (lt : 2 * finrank ℤ V < s) {S : Finset ℕ} (apart : (S : Set ℕ).Pairwise (¬ · ≡ · [MOD p ^ a]))
    (small : ∀ k ∈ S, ψ x * p ^ ((a + 2) * s) ∣ ψ (((p ^ 2 • Z + 1) ^ k) x)) : #S < s := by
  -- If not, keep a set `T` of `s` exponents. Some `ε = ψ (Z ^ i x)` with `i ≤ n` divides all
  -- `ψ (Z ^ j x)`. We show that `p ^ s ε` divides every `ψ (g ^ m x)`.
  by_contra! many
  obtain ⟨T, subset, rfl⟩ := exists_subset_card_eq many
  obtain ⟨i, i_le, dvd⟩ := Z.exists_apply_pow_dvd (ψ := ψ) x
  set ε := ψ ((Z ^ i) x)
  have ε_dvd : ε ∣ ψ x := dvd 0
  have ε_ne : ε ≠ 0 := ne_zero_of_dvd_ne_zero ne ε_dvd
  suffices all : ∀ m : ℕ, ε * p ^ #T ∣ ψ (((p ^ 2 • Z + 1) ^ m) x) by
    -- Then it divides `ψ ((g - 1) ^ i x) = p ^ (2 i) ε`, which is absurd.
    have difference : ε * p ^ #T ∣ ψ (aeval (p ^ 2 • Z + 1) ((X - 1 : ℤ[X]) ^ i) x) :=
      dvd_apply_aeval fun m _ ↦ all m
    have pow_dvd : ε * p ^ #T ∣ ε * p ^ (2 * i) := by
      simpa [_root_.smul_pow, -nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← pow_mul, mul_comm]
        using difference
    rw [mul_dvd_mul_iff_left ε_ne, pow_dvd_pow_iff (NeZero.ne _) PadicInt.prime_p.not_isUnit]
      at pow_dvd
    omega
  -- Write `ψ (Z ^ j x) = ε * z j`, and let `r j` have the value `p ^ (2 j) (k choose j)` at `p k`.
  -- By the binomial theorem `ψ (g ^ k x) / ε` is the value at `p k` of `F = ∑ z j r j`, `j ≤ J`,
  -- for all `k ≤ J`. Take `J` above `m` and `T`.
  intro m
  obtain ⟨J, hJ⟩ := (insert m T).exists_le
  choose z hz using dvd
  choose r hr using PadicInt.exists_eval_eq_choose (p := p)
  let F := ∑ j ∈ range (J + 1), C (z j) * r j
  have value (k) (le : k ≤ J) : ψ (((p ^ 2 • Z + 1) ^ k) x) = ε * F.eval ((p : ℤ_[p]) * k) :=
    calc
      _ = ∑ j ∈ range (k + 1), (p ^ 2) ^ j • k.choose j • ψ ((Z ^ j) x) := by
        simp [(Commute.one_right (p ^ 2 • Z)).add_pow, _root_.smul_pow, -nsmul_eq_mul]
      -- The terms with `k < j ≤ J` vanish.
      _ = ∑ j ∈ range (J + 1), (p ^ 2) ^ j • k.choose j • ψ ((Z ^ j) x) :=
        sum_subset (range_mono (Nat.succ_le_succ le))
          (by simp +contextual [Nat.choose_eq_zero_of_lt])
      _ = _ := by simp [F, eval_finsetSum, hr, hz, mul_sum, mul_assoc, mul_comm, mul_left_comm]
  -- It is highly divisible at the nodes `p k`, `k ∈ T`. By Newton interpolation `p ^ s` divides its
  -- value at `p m`.
  have nodes : (T : Set ℕ).Pairwise fun k l ↦ (p * k - p * l : ℤ_[p]) ∣ p ^ (a + 1) :=
    fun k hk l hl ne ↦ by
    have not_dvd : ¬ (p : ℤ) ^ a ∣ k - l :=
      mod_cast Nat.modEq_iff_dvd.not.1 (apart (subset hl) (subset hk) ne.symm)
    simpa [mul_sub, pow_succ'] using mul_dvd_mul_left ↑p (PadicInt.intCast_dvd_pow not_dvd)
  have values (k) (hk : k ∈ T) : ((p : ℤ_[p]) ^ (a + 1) * p) ^ #T ∣ F.eval (p * k : ℤ_[p]) := by
    rw [← mul_dvd_mul_iff_left ε_ne, ← value k (hJ k (by simp [hk])), ← pow_succ, ← pow_mul]
    exact (mul_dvd_mul_right ε_dvd _).trans (small k (subset hk))
  rw [value m (hJ m (by simp))]
  exact mul_dvd_mul_left ε (pow_dvd_eval (NeZero.ne _) (by simp [← mul_sub]) nodes values)
