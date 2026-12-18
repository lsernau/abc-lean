import Lib.Padic.Ring.Completeness

/-!
# Poles of polynomial order

This file measures how well the elements of a ring `B` are approximated `p`-adically by fractions
over a ring `A`, given a map `f : A → B` and `g ∈ A`. The example to have in mind is `A = ℤ_p[t]`
inside the `p`-adic completion `B` of `ℤ_p[t, 1/t]`, with `g = t`.

The ring `RingHom.rangeMod` consists of the elements congruent modulo `p ^ m` to an element of
`f(A)`. An element has *poles of polynomial order along* `g` (`RingHom.polynomialPoles`) if modulo
`p ^ m` it is a fraction with denominator `g ^ P(m)`, for a polynomial `P`. Such poles grow more
slowly than the powers of `p` (`RingHom.exists_mul_lt_pow`). The main result is that a set whose
members have the form `f a * c + p ∑ ε i * t i`, with `t i` in the set again, has poles of
polynomial order if `c` and the `ε i` do (`RingHom.mem_polynomialPoles_of_eq_add_mul_sum`): modulo
`p ^ m` the recursion ends after `m` steps. These notions are used in `Lib.Padic.Dwork` and
`Lib.Padic.Display.Extension`.

Reference: cf. Monsky, Washnitzer, Formal cohomology I, 1968, §1 (weakly complete algebras).
-/

open Polynomial

noncomputable section

variable {p k m : ℕ} {A B : Type} [CommRing A] [CommRing B]

namespace RingHom

variable {f : A →+* B} {g : A} {b c : B}

/-! ### The image modulo a power of `p` -/

variable (p f m) in
/-- The subring `f(A) + p ^ m B` of `B`: the elements that are congruent modulo `p ^ m` to an
element of the image of `f`. -/
def rangeMod : Subring B :=
  ((Ideal.Quotient.mk (.span {(p : B) ^ m})).comp f).range.comap (Ideal.Quotient.mk _)

theorem mem_rangeMod : b ∈ f.rangeMod p m ↔ ∃ a, (p : B) ^ m ∣ b - f a := by
  simp [rangeMod, Ideal.Quotient.eq, Ideal.mem_span_singleton, dvd_sub_comm]

theorem apply_mem_rangeMod (a : A) : f a ∈ f.rangeMod p m := ⟨a, rfl⟩

theorem mem_rangeMod_of_dvd_sub (mem : c ∈ f.rangeMod p m) (dvd : (p : B) ^ m ∣ b - c) :
    b ∈ f.rangeMod p m :=
  mem_rangeMod.2 ((mem_rangeMod.1 mem).imp fun _ close ↦ by simpa using dvd.add close)

/-- Let `f` be a map to a torsion-free ring that is injective modulo `p`. If `p ^ k b` lies in the
image of `f` modulo `p ^ (k + m)`, then `b` lies in it modulo `p ^ m`. -/
theorem IsInjectiveMod.mem_rangeMod_of_pow_mul [NeZero p] [IsAddTorsionFree B]
    (hf : f.IsInjectiveMod p) (mem : p ^ k * b ∈ f.rangeMod p (k + m)) : b ∈ f.rangeMod p m := by
  obtain ⟨a, c, eq⟩ := mem_rangeMod.1 mem
  obtain ⟨a', eq'⟩ : b - p ^ m * c ∈ f.range :=
    hf.mem_range_of_pow_mul_mem (k := k) ⟨a, by linear_combination -eq⟩
  exact mem_rangeMod.2 ⟨a', by simp [eq']⟩

/-! ### Poles of polynomial order -/

/-- If `g ^ k` is a denominator of `b` modulo `p ^ m`, so is every higher power of `g`. -/
theorem pow_mul_mem_rangeMod_of_le {l : ℕ} (mem : f g ^ k * b ∈ f.rangeMod p m) (le : k ≤ l) :
    f g ^ l * b ∈ f.rangeMod p m := by
  rw [← Nat.sub_add_cancel le, pow_add, mul_assoc]
  exact mul_mem (pow_mem (apply_mem_rangeMod g) _) mem

variable (p f g) in
/-- The ring of the elements `b` of `B` with *poles of polynomial order along `g`*: there is a
polynomial `P` such that, for all `m`, the element `f g ^ P(m) * b` lies in the image of `f` modulo
`p ^ m`. An example is `∑ p ^ n / g ^ (n ^ 2)`. The overconvergent functions of Monsky and
Washnitzer, such as `∑ p ^ n / g ^ n`, have a linear `P`. -/
def polynomialPoles : Subring B where
  carrier := {b | ∃ P : ℕ[X], ∀ m : ℕ, f g ^ P.eval m * b ∈ f.rangeMod p m}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by simp
  add_mem' := fun ⟨P, mem⟩ ⟨P', mem'⟩ ↦ ⟨P + P', fun m ↦ by
    rw [mul_add, eval_add]
    exact add_mem (pow_mul_mem_rangeMod_of_le (mem m) le_self_add)
      (pow_mul_mem_rangeMod_of_le (mem' m) le_add_self)⟩
  mul_mem' := fun ⟨P, mem⟩ ⟨P', mem'⟩ ↦ ⟨P + P', fun m ↦ by
    simpa only [eval_add, pow_add, mul_mul_mul_comm] using mul_mem (mem m) (mem' m)⟩

theorem apply_mem_polynomialPoles (a : A) : f a ∈ f.polynomialPoles p g :=
  ⟨0, by simp [apply_mem_rangeMod]⟩

/-- In a commutative square of rings `j ∘ f = f' ∘ i`, the map `j` sends elements with poles of
polynomial order along `g` to elements with poles of polynomial order along `i g`. -/
theorem map_mem_polynomialPoles {A' B' : Type} [CommRing A'] [CommRing B']
    {f' : A' →+* B'} {i : A →+* A'}
    {j : B →+* B'} (comm : j.comp f = f'.comp i) (mem : b ∈ f.polynomialPoles p g) :
    j b ∈ f'.polynomialPoles p (i g) := mem.imp fun P mem m ↦ by
  obtain ⟨a, close⟩ := mem_rangeMod.1 (mem m)
  exact mem_rangeMod.2 ⟨i a, by simpa [← comp_apply f' i, ← comm] using map_dvd j close⟩

/-- Let `f` be a map to a torsion-free ring that is injective modulo `p`. If `p ^ k b` has
poles of polynomial order, so has `b`. -/
theorem IsInjectiveMod.mem_polynomialPoles_of_pow_mul [NeZero p] [IsAddTorsionFree B]
    (hf : f.IsInjectiveMod p) (mem : p ^ k * b ∈ f.polynomialPoles p g) :
    b ∈ f.polynomialPoles p g :=
  have ⟨P, poles⟩ := mem
  ⟨P.comp (C k + X), fun m ↦
    hf.mem_rangeMod_of_pow_mul (by simpa [mul_left_comm] using poles (k + m))⟩

variable {ι : Type} [_root_.Finite ι] {ε : ι → B} (mem : ∀ i, ε i ∈ f.polynomialPoles p g)
include mem

/-- For finitely many elements with poles of polynomial order along `g` there is one polynomial `P`
such that, for all `m`, the power `g ^ P(m)` is a common denominator modulo `p ^ m`. -/
theorem exists_forall_pow_mul_mem :
    ∃ P : ℕ[X], ∀ (m : ℕ) i, f g ^ P.eval m * ε i ∈ f.rangeMod p m := by
  choose P poles using mem
  cases nonempty_fintype ι
  have le (m i) : (P i).eval m ≤ (∑ i, P i).eval m := by
    simpa [eval_finsetSum] using
      Finset.single_le_sum (f := fun i ↦ (P i).eval m) (by simp) (Finset.mem_univ i)
  exact ⟨_, fun m i ↦ pow_mul_mem_rangeMod_of_le (poles i m) (le m i)⟩

omit mem in
/-- For a polynomial `P` and a number `p > 1` there is some `s` with `P(s) < p ^ s`. -/
theorem _root_.Polynomial.exists_eval_lt_pow (P : ℕ[X]) (hp : 1 < p) :
    ∃ s : ℕ, P.eval s < p ^ s := by
  -- The quotient `P(s) / p ^ s` tends to zero, as all `s ^ k / p ^ s` do.
  have decay : Asymptotics.SuperpolynomialDecay .atTop (↑) fun s : ℕ ↦ ((p : ℝ) ^ s)⁻¹ :=
    (tendsto_pow_const_div_const_pow_of_one_lt · (Nat.one_lt_cast.2 hp))
  obtain ⟨s, lt⟩ : ∃ s : ℕ, ↑(P.eval s) / (p : ℝ) ^ s < 1 := by
    simpa using!
      ((decay.polynomial_mul (P.map (Nat.castRingHom ℝ)) 0).eventually_lt_const one_pos).exists
  rw [div_lt_one (by positivity)] at lt
  exact ⟨s, mod_cast lt⟩

/-- **Poles grow more slowly than the powers of `p`.** For finitely many elements with poles of
polynomial order there are `s` and a common denominator `g ^ k` modulo `p ^ (r s + m)` with
`d k < p ^ s`. -/
theorem exists_mul_lt_pow [Fact p.Prime] (d r m : ℕ) :
    ∃ s k : ℕ, d * k < p ^ s ∧ ∀ i, f g ^ k * ε i ∈ f.rangeMod p (r * s + m) := by
  obtain ⟨P, poles⟩ := exists_forall_pow_mul_mem mem
  obtain ⟨s, lt⟩ := (C d * P.comp (C r * X + C m)).exists_eval_lt_pow (Fact.out : p.Prime).one_lt
  exact ⟨s, P.eval (r * s + m), by simpa using lt, poles _⟩

omit [_root_.Finite ι] in
/-- **One factor `p` for each power of the denominator.** Let `c` and finitely many `ε i` have
poles of polynomial order along `g`. Let every member of a set `S` have the form
`f a * c + p ∑ ε i * t i` with `t i ∈ S`. Then the members of `S` have such poles. -/
theorem mem_polynomialPoles_of_eq_add_mul_sum [Fintype ι] (hc : c ∈ f.polynomialPoles p g)
    {S : Set B} (step : ∀ s ∈ S, ∃ (a : A) (t : ι → B), (∀ i, t i ∈ S) ∧
      s = f a * c + p * ∑ i, ε i * t i) (hb : b ∈ S) : b ∈ f.polynomialPoles p g := by
  -- Let `e = g ^ P(m)` clear the poles of `c` and the `ε i` modulo `p ^ m`. Then `e ^ m` clears
  -- those of `S`, because each use of `step` trades a factor `e` for a factor `p`.
  obtain ⟨P, poles⟩ := exists_forall_pow_mul_mem (ε := fun i : Option ι ↦ i.elim c ε) (·.rec hc mem)
  refine ⟨P * X, fun m : ℕ ↦ ?_⟩
  let e := f g ^ P.eval m
  suffices cleared : ∀ j k : ℕ, j + k = m → ∀ s ∈ S, e ^ j * p ^ k * s ∈ f.rangeMod p m by
    simpa [e, pow_mul] using cleared m 0 rfl b hb
  intro j k sum s hs
  induction j generalizing k s with
  | zero => exact mem_rangeMod.2 ⟨0, by simp [← sum]⟩
  | succ j ih =>
    obtain ⟨a, t, ht, rfl⟩ := step s hs
    have expand : e ^ (j + 1) * p ^ k * (f a * c + p * ∑ i, ε i * t i) =
        e * c * f ((g ^ P.eval m) ^ j * p ^ k * a) +
          ∑ i, e * ε i * (e ^ j * p ^ (k + 1) * t i) := by
      simp [e, pow_succ, mul_add, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
    rw [expand]
    exact add_mem (mul_mem (poles m none) (apply_mem_rangeMod _))
      (sum_mem fun i _ ↦ mul_mem (poles m (some i)) (ih (k + 1) (by omega) _ (ht i)))

omit mem in
/-- If `c` and `(1 + p c) b` have poles of polynomial order, so has `b`. -/
theorem mem_polynomialPoles_of_mul (hc : c ∈ f.polynomialPoles p g)
    (mem : (1 + p * c) * b ∈ f.polynomialPoles p g) : b ∈ f.polynomialPoles p g := by
  -- Apply the preceding theorem to `S = {b}`, as `b = (1 + p c) b + p (-c) b`.
  refine mem_polynomialPoles_of_eq_add_mul_sum (fun _ : Unit ↦ neg_mem hc) mem (S := {b}) ?_ rfl
  rintro _ rfl
  exact ⟨1, fun _ ↦ _, fun _ ↦ rfl, by simp [add_mul, mul_assoc]⟩

end RingHom
