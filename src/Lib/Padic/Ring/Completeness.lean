import Lib.Padic.Ring.Basic

/-!
# Criteria for adic completeness

This file gives ways to prove that a commutative ring `A` is `q`-adically complete for an element
`q`. A *`p`-adic ring* is a commutative ring that is `p`-torsion free and `p`-adically complete. A
ring that is complete for an ideal is complete for each member of it that is not a zero divisor
(`IsAdicComplete.span_singleton_of_mem`). Completeness for `q` passes from `A` to `A / f` if
`(q, f)` is a regular sequence (`IsRegular.isAdicComplete_quotient`), and from `A / p` to a `p`-adic
ring `A` if `q` is not a zero divisor (`IsAdicComplete.of_reduction`). Products of `p`-adic rings
and power series rings over them are `p`-adic, and additive equations in `p`-adic rings can be
solved by successive approximation (`AddMonoidHom.mem_range_of_eq_add_mul`).

The proofs use the map `a ↦ (a n - q * a (n + 1))` on sequences (`tailDifference`), which takes the
*tails* `a n = c n + q * c (n + 1) + ⋯` of a series in `q` to its coefficients `c n`. If `q` is not
a zero divisor, this map is bijective exactly when `A` is `q`-adically complete. The results are
used for Fontaine's period rings in `Lib.Padic.Period`, and in `Lib.Padic.Field.Complete`.
-/

variable {p : ℕ} {A S : Type} [CommRing A] [CommRing S] {q : A}

/-- The map that takes a sequence `a` to `n ↦ a n - q * a (n + 1)`. It takes the tails
`a n = c n + q * c (n + 1) + ⋯` of a series in `q` to its coefficients `c n`. -/
def tailDifference (q : A) : (ℕ → A) →ₗ[A] ℕ → A := .id - q • .funLeft A A Nat.succ

@[simp] theorem tailDifference_apply (a : ℕ → A) (n : ℕ) :
    tailDifference q a n = a n - q * a (n + 1) := rfl

theorem RingHom.tailDifference_comp (ρ : A →+* S) (a : ℕ → A) :
    tailDifference (ρ q) (ρ ∘ a) = ρ ∘ tailDifference q a := funext (by simp)

namespace IsAdicComplete

/-- In a ring that is complete for an ideal that contains `q`, the map `a ↦ (a n - q * a (n + 1))`
on sequences is bijective: its inverse sums series in `q`. -/
theorem tailDifference_bijective {I : Ideal A} [IsAdicComplete I A] (mem : q ∈ I) :
    Function.Bijective (tailDifference q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a zero ↦ ?_, fun c ↦ ?_⟩
  · -- As `a n = q * a (n + 1)`, all `a n` vanish.
    refine funext (IsHausdorff.eq_zero_of_mem_mul_span I fun n ↦ ?_)
    rw [show a n = q * a (n + 1) from sub_eq_zero.1 (congrFun zero n)]
    exact Ideal.mul_mem_mul mem Ideal.mem_span_range_self
  · -- The tails `a n = c n + q * a (n + 1)` are the fixed point of a contraction.
    let T (a : ℕ → A) (n) := c n + q * a (n + 1)
    obtain ⟨a, fixed⟩ : ∃ a, T a = a := exists_isFixedPt I fun _ _ m near n ↦ by
      simpa [T, ← mul_sub, pow_succ'] using Ideal.mul_mem_mul mem (near (n + 1))
    exact ⟨a, funext fun n ↦ sub_eq_of_eq_add congr($fixed n).symm⟩

/-- A ring is `q`-adically complete if `q` is not a zero divisor and the map
`a ↦ (a n - q * a (n + 1))` on sequences is bijective. -/
theorem of_tailDifference_bijective (regular : IsRegular q)
    (bijective : Function.Bijective (tailDifference q)) : IsAdicComplete (.span {q}) A := by
  refine .of_pow_dvd (fun a dvd ↦ ?_) fun a cauchy ↦ ?_
  · -- The quotients `a / q ^ n` are the tails of the series `0`.
    choose b hb using dvd
    have zero : b = 0 := (injective_iff_map_eq_zero _).1 bijective.1 b <| funext fun n ↦
      (regular.pow n).left (by simp [mul_sub, ← hb, ← mul_assoc, ← pow_succ])
    simp [hb 0, zero]
  · -- Sum the series of the differences `a n - a (n + 1) = q ^ n * c n`.
    choose c hc using fun n ↦ cauchy n (n + 1) n.le_succ
    obtain ⟨s, rfl⟩ := bijective.2 c
    refine ⟨a 0 - s 0, fun n ↦ ⟨s n, ?_⟩⟩
    induction n with
    | zero => simp
    | succ n ih => linear_combination ih - hc n - q ^ n * tailDifference_apply s n

/-- An `I`-adically complete ring is `q`-adically complete for each `q` in `I` that is not a zero
divisor. -/
theorem span_singleton_of_mem {I : Ideal A} [IsAdicComplete I A] (regular : IsRegular q)
    (mem : q ∈ I) : IsAdicComplete (.span {q}) A :=
  of_tailDifference_bijective regular (tailDifference_bijective mem)

end IsAdicComplete

open IsAdicComplete Ideal

/-- A product of `p`-adic rings is a `p`-adic ring. -/
instance [NeZero p] {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, IsPadicRing p (A i)] :
    IsPadicRing p (∀ i, A i) where
  toIsAdicComplete := .of_tailDifference_bijective (.natCast p) <| ((Equiv.piComm _).bijective.comp
    (.piMap fun i ↦ tailDifference_bijective (mem_span_singleton_self (p : A i)))).comp
      (Equiv.piComm _).bijective

/-- The power series in finitely many variables over a `p`-adic ring form a `p`-adic ring. -/
instance [NeZero p] {σ : Type} [Finite σ] [IsPadicRing p A] : IsPadicRing p (MvPowerSeries σ A) :=
  have : IsAddTorsionFree (MvPowerSeries σ A) := inferInstanceAs (IsAddTorsionFree ((σ →₀ ℕ) → A))
  { toIsAdicComplete := span_singleton_of_mem
      (I := (span {(p : A)}).comap MvPowerSeries.constantCoeff) (.natCast p) (by simp) }

instance [NeZero p] [IsPadicRing p A] : IsPadicRing p (PowerSeries A) :=
  inferInstanceAs (IsPadicRing p (MvPowerSeries Unit A))

/-- Successive approximation. Let `f` be an additive map between `p`-adic rings. If each `y` with
the property `P` is `f x + p z` for some `x` and some `z` with the property `P`, then each such `y`
is a value of `f`. -/
theorem AddMonoidHom.mem_range_of_eq_add_mul [IsPadicRing p A] [IsPadicRing p S] (f : A →+ S)
    {P : S → Prop} (step : ∀ y, P y → ∃ x z, P z ∧ y = f x + p * z) {y : S} (mem : P y) :
    ∃ x, f x = y := by
  -- The remainders `z^[n] y` are the images of the tails `s n` of the series of corrections `x`.
  choose! x z hz eq using step
  have mem (n : ℕ) : P (z^[n] y) := Function.Iterate.rec P mem hz n
  obtain ⟨s, hs⟩ :=
    (tailDifference_bijective (mem_span_singleton_self (p : A))).2 fun n ↦ x (z^[n] y)
  have same : f ∘ s = (z^[·] y) :=
    (tailDifference_bijective (mem_span_singleton_self (p : S))).1 <| funext fun n ↦
    calc f (s n) - p * f (s (n + 1)) = f (tailDifference (p : A) s n) := by simp [← nsmul_eq_mul]
      _ = z^[n] y - p * z^[n + 1] y := by
        rw [hs, Function.iterate_succ_apply', eq_sub_iff_add_eq, ← eq _ (mem n)]
  exact ⟨s 0, congr($same 0)⟩

variable (p) in
/-- For an additive map `L` from a `p`-adic ring to itself and any `y`, the equation
`x = y + p L(x)` has a solution. It is the sum of the geometric series
`y + p L(y) + p ^ 2 L(L(y)) + ⋯`. -/
theorem AddMonoidHom.exists_eq_add_mul [IsPadicRing p A] (L : A →+ A) (y : A) :
    ∃ x, x = y + p * L x := by
  -- The map `f = 1 - p L` is onto modulo `p`, so it is onto by successive approximation.
  let f := .id A - p • L
  have step (z) : z = f z + p * L z := by simp [f]
  obtain ⟨x, rfl⟩ : ∃ x, f x = y := f.mem_range_of_eq_add_mul (p := p) (P := fun _ ↦ True)
    (fun z _ ↦ ⟨z, L z, trivial, step z⟩) trivial
  exact ⟨x, step x⟩

/-- Let `A` be `q`-adically complete, and let `(q, f)` be a regular sequence: `q` is not a zero
divisor, and `f` is not a zero divisor modulo `q`. Let `ρ : A → S` be surjective with the kernel
`(f)`. Then `ρ q` is not a zero divisor in `S`, and `S` is `ρ q`-adically complete. -/
theorem IsRegular.isAdicComplete_quotient [IsAdicComplete (.span {q}) A] (regular : IsRegular q)
    {f : A} (cancel : ∀ a, q ∣ f * a → q ∣ a) {ρ : A →+* S}
    (onto : Function.Surjective ρ) (ker : ∀ a, ρ a = 0 ↔ f ∣ a) :
    IsRegular (ρ q) ∧ IsAdicComplete (.span {ρ q}) S := by
  have swap (a) : f ∣ q * a → f ∣ a := by
    rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := cancel b ⟨a, hb.symm⟩
    exact ⟨c, regular.left (hb.trans (mul_left_comm ..))⟩
  have regular' : IsRegular (ρ q) := by
    rw [← isLeftRegular_iff_isRegular, isLeftRegular_iff_right_eq_zero_of_mul, onto.forall]
    simpa only [← map_mul, ker] using swap
  -- The map `D` from tails to coefficients is bijective on `A` and commutes with `ρ`.
  obtain ⟨injective, surjective⟩ := tailDifference_bijective (mem_span_singleton_self q)
  refine ⟨regular', .of_tailDifference_bijective regular' ⟨?_, ?_⟩⟩
  · -- If `f` divides `D a`, write `D a = f D c`. Then `a = f c`.
    refine (injective_iff_map_eq_zero _).2 (onto.comp_left.forall.2 fun a zero ↦ ?_)
    rw [ρ.tailDifference_comp] at zero
    choose b eq using fun n ↦ (ker _).1 (congrFun zero n)
    obtain ⟨c, rfl⟩ := surjective b
    obtain rfl : a = f • c := injective (by rw [map_smul]; exact funext eq)
    exact funext fun n ↦ (ker _).2 (dvd_mul_right f (c n))
  · exact onto.comp_left.forall.2 <| surjective.forall.2 fun a ↦ ⟨ρ ∘ a, ρ.tailDifference_comp a⟩

/-- Let `A` be a `p`-adic ring, and let `ρ : A → S` be surjective with the kernel `(p)`. If `q` is
not a zero divisor in `A` and `S` is `ρ q`-adically complete, then `A` is `q`-adically complete. -/
theorem IsAdicComplete.of_reduction [NeZero p] [IsPadicRing p A] {ρ : A →+* S}
    (onto : Function.Surjective ρ) (ker : ∀ a, ρ a = 0 ↔ ↑p ∣ a) (regular : IsRegular q)
    [IsAdicComplete (.span {ρ q}) S] : IsAdicComplete (.span {q}) A := by
  -- The map `D` from tails to coefficients is bijective modulo `p`, so it is bijective.
  let D := (tailDifference q).toAddMonoidHom
  obtain ⟨injective, surjective⟩ := tailDifference_bijective (mem_span_singleton_self (ρ q))
  have dvd_iff {a : ℕ → A} : ↑p ∣ a ↔ ρ ∘ a = 0 := by simp [pi_dvd_iff, funext_iff, ker]
  have reflects (a) (dvd : ↑p ∣ D a) : ↑p ∣ a :=
    dvd_iff.2 (injective (by rw [ρ.tailDifference_comp, map_zero]; exact dvd_iff.1 dvd))
  have injective' : Function.Injective D := IsHausdorff.injective_of_dvd_apply
    (by simpa only [nsmul_eq_mul] using map_nsmul D p) (.natCast p) reflects
  have surjective' (c) : ∃ a, D a = c := by
    refine D.mem_range_of_eq_add_mul (p := p) (P := fun _ ↦ True) (fun c _ ↦ ?_) trivial
    obtain ⟨a, ha⟩ := onto.comp_left.exists.1 (surjective (ρ ∘ c))
    obtain ⟨z, hz⟩ : ↑p ∣ c - D a := by
      rw [dvd_iff, map_comp_sub, ← ha, ρ.tailDifference_comp]
      exact sub_self _
    exact ⟨a, z, trivial, eq_add_of_sub_eq' hz⟩
  exact .of_tailDifference_bijective regular ⟨injective', surjective'⟩
