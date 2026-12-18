import Lib.CommAlg.Complete.Approximation
import Lib.CommAlg.IntegralExtension.Basic
import Lib.PowerSeries.Adic

/-!
# `p`-adic rings and nilpotent divided powers

This file collects the basic facts on *`p`-adic rings*, the commutative rings that are torsion
free and `p`-adically complete (`IsPadicRing`), such as `ℤ_p` and `ℤ_p⟦X⟧`. A map of `p`-adic rings
that is injective modulo `p` (`RingHom.IsInjectiveMod`) is injective.

Let `p` be an odd prime and `J` an ideal with `J ^ (p - 2) ⊆ (p)` (`ConvergentDividedPowers`). In a
torsion-free and `J`-adically complete ring, Taylor series over `ℤ_(p)`-algebras converge on `J`;
this is proved in `Lib.Padic.Ring.Polydisc`. A `p`-adic ring is `J`-adically complete if also
`p ∈ J` (`NilpotentDividedPowers`). The other files of `Lib.Padic.Ring` build on this one.

Reference: Berthelot, Ogus, Notes on Crystalline Cohomology, 1978, §3 (divided powers).
-/

variable (p : ℕ) {A B : Type} [CommRing A] [CommRing B]

/-! ### Complete rings -/

/-- A ring map that takes `I` into `J` takes `I ^ m` into `J ^ m`. -/
theorem Ideal.map_mem_pow {I : Ideal A} {J : Ideal B} {f : A →+* B} (le : I ≤ J.comap f) {m : ℕ}
    {a : A} (mem : a ∈ I ^ m) : f a ∈ J ^ m :=
  le_comap_pow f m (pow_right_mono le m mem)

theorem Ideal.mem_span_singleton_pow {π a : A} {n : ℕ} : a ∈ span {π} ^ n ↔ π ^ n ∣ a := by
  rw [span_singleton_pow, mem_span_singleton]

/-- Two elements are congruent modulo the `n`-th power of the ideal `(π)` if and only if `π ^ n`
divides their difference. -/
theorem smodEq_span_singleton_pow_iff {π a b : A} {n : ℕ} :
    a ≡ b [SMOD (Ideal.span {π} ^ n • ⊤ : Ideal A)] ↔ π ^ n ∣ a - b := by
  simp [SModEq.sub_mem, Ideal.mem_span_singleton_pow]

theorem IsHausdorff.eq_zero_of_forall_pow_dvd {π a : A} [IsHausdorff (Ideal.span {π}) A]
    (dvd : ∀ n : ℕ, π ^ n ∣ a) : a = 0 :=
  IsHausdorff.haus' (I := Ideal.span {π}) a fun n ↦ by
    simpa only [smodEq_span_singleton_pow_iff, sub_zero] using dvd n

/-- Two ring maps to a `p`-adically separated ring are equal if they agree on some member of each
residue class modulo `p`. -/
theorem RingHom.ext_of_natCast_dvd_sub {p : ℕ} [IsHausdorff (Ideal.span {(p : B)}) B]
    {f g : A →+* B} (digit : ∀ a, ∃ c, f c = g c ∧ ↑p ∣ a - c) : f = g := by
  -- If `a = c + p b`, the difference at `a` is `p` times the difference at `b`.
  let d (a) := f a - g a
  refine ext fun a ↦ sub_eq_zero.1
    (IsHausdorff.eq_zero_of_mem_mul_span (.span {(p : B)}) (a := d) (fun a ↦ ?_) a)
  obtain ⟨c, same, b, eq⟩ := digit a
  rw [show d a = p * d b by simp [d, sub_eq_iff_eq_add.1 eq, same, mul_sub]]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) Ideal.mem_span_range_self

/-- **Closed image.** Let `π`-adic Cauchy sequences converge in `A`, let `B` be `ρ`-adically
separated, and let `f` embed each `A / π ^ n` in `B / ρ ^ n`. An element that is congruent to an
image modulo every power of `ρ` is an image. -/
theorem RingHom.mem_range_of_forall_pow_dvd_sub {π : A} {ρ b : B} [IsPrecomplete (.span {π}) A]
    [IsHausdorff (.span {ρ}) B] {f : A →+* B} (dvd_iff : ∀ {n : ℕ} {a}, ρ ^ n ∣ f a ↔ π ^ n ∣ a)
    (approx : ∀ n : ℕ, ∃ a, ρ ^ n ∣ b - f a) : b ∈ f.range := by
  -- The approximations `a n` form a Cauchy sequence, and its limit maps to `b`.
  choose a ha using approx
  have cauchy {m n : ℕ} (le : m ≤ n) : π ^ m ∣ a m - a n :=
    dvd_iff.1 (by simpa using ((pow_dvd_pow _ le).trans (ha n)).sub (ha m))
  obtain ⟨c, limit⟩ :=
    IsPrecomplete.prec' (I := .span {π}) a fun le ↦ smodEq_span_singleton_pow_iff.2 (cauchy le)
  have close (n : ℕ) : ρ ^ n ∣ b - f c := by
    simpa using (ha n).add (dvd_iff.2 (smodEq_span_singleton_pow_iff.1 (limit n)))
  exact ⟨c, (sub_eq_zero.1 (IsHausdorff.eq_zero_of_forall_pow_dvd close)).symm⟩

/-- A ring is `π`-adically complete if only `0` is divisible by all powers of `π`, and every
sequence with `π ^ m ∣ a m - a n` for all `m ≤ n` has a limit. -/
theorem IsAdicComplete.of_pow_dvd {π : A} (separated : ∀ a, (∀ n : ℕ, π ^ n ∣ a) → a = 0)
    (converges : ∀ a : ℕ → A, (∀ m n : ℕ, m ≤ n → π ^ m ∣ a m - a n) →
      ∃ c, ∀ n : ℕ, π ^ n ∣ a n - c) : IsAdicComplete (Ideal.span {π}) A where
  haus' a small := separated a (by simpa only [smodEq_span_singleton_pow_iff, sub_zero] using small)
  prec' a cauchy := by
    simpa only [smodEq_span_singleton_pow_iff] using
      converges a fun _ _ le ↦ smodEq_span_singleton_pow_iff.1 (cauchy le)

/-- A ring that is `I`-adically complete is `J`-adically complete if `I ≤ J` and `J ^ n ≤ I` for
some `n`. -/
theorem IsAdicComplete.of_le_of_pow_le {I J : Ideal A} [IsAdicComplete I A] {n : ℕ}
    (le : I ≤ J) (pow_le : J ^ n ≤ I) : IsAdicComplete J A := by
  -- The powers of `I` and those of `J` are cofinal in each other, so the `I`-adic topology is
  -- `J`-adic.
  let : WithIdeal A := ⟨I⟩
  obtain ⟨isOpen, small⟩ := isAdic_iff.1 (show IsAdic I from rfl)
  have adic_J : IsAdic J := isAdic_iff.2
    ⟨fun m ↦ Submodule.isOpen_mono (Ideal.pow_right_mono le m) (isOpen m), fun s hs ↦
      (small s hs).elim fun m subset ↦ ⟨n * m, by grw [pow_mul, pow_le, subset]⟩⟩
  rwa [adic_J.isAdicComplete_iff, ← IsAdic.isAdicComplete_iff (I := I) rfl]

/-- In a `π`-adically complete ring, an element congruent to a unit modulo `π` is a unit. -/
theorem IsAdicComplete.isUnit_of_dvd_sub {π a u : A} [IsAdicComplete (Ideal.span {π}) A]
    (hu : IsUnit u) (dvd : π ∣ a - u) : IsUnit a := by
  have := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson (Ideal.span {π}))
  have congr : Ideal.Quotient.mk (Ideal.span {π}) a = Ideal.Quotient.mk _ u :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 dvd)
  exact isUnit_of_map_unit (Ideal.Quotient.mk (Ideal.span {π})) a (congr ▸ hu.map _)

/-- In a `π`-adically complete ring, an element that is coprime to `π` is a unit. -/
theorem IsAdicComplete.isUnit_of_isCoprime {π a : A} [IsAdicComplete (Ideal.span {π}) A] :
    IsCoprime π a → IsUnit a := fun ⟨u, v, bezout⟩ ↦
  have near : π ∣ v * a - 1 := ⟨-u, by linear_combination bezout⟩
  isUnit_of_mul_isUnit_right (isUnit_of_dvd_sub isUnit_one near)

variable (A) in
/-- In a `p`-adically complete ring a nonzero integer divides a power of `p`, as the numbers prime
to `p` are units. -/
theorem IsAdicComplete.exists_intCast_dvd_pow [Fact p.Prime] [IsAdicComplete (.span {(p : A)}) A]
    {m : ℤ} (hm : m ≠ 0) : ∃ k : ℕ, (m : A) ∣ p ^ k := by
  have prime := (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).irreducible
  obtain ⟨k, m, not_dvd, rfl⟩ := WfDvdMonoid.max_power_factor hm prime
  have coprime : IsCoprime (p : A) m := mod_cast (prime.coprime_iff_not_dvd.2 not_dvd).intCast
  exact ⟨k, by simp [(isUnit_of_isCoprime coprime).mul_right_dvd]⟩

/-! ### `p`-adic rings -/

/-- In a torsion-free ring a nonzero natural number is not a zero divisor. -/
theorem IsRegular.natCast [NeZero p] [IsAddTorsionFree A] : IsRegular (p : A) :=
  isLeftRegular_iff_isRegular.1 fun a b eq ↦
    (AddCommute.all a b).eq_of_nsmul_eq_nsmul (NeZero.ne p) (by simpa using eq)

/-- In a `ℚ`-algebra a nonzero natural number is a unit. -/
theorem IsUnit.natCast [NeZero p] [Algebra ℚ A] : IsUnit (p : A) := by
  simpa using (NeZero.ne (p : ℚ)).isUnit.map (algebraMap ℚ A)

/-- A divisor of an element that is not a zero divisor is not a zero divisor. -/
theorem IsRegular.of_dvd {a b : A} (regular : IsRegular a) (dvd : b ∣ a) : IsRegular b := by
  obtain ⟨c, rfl⟩ := dvd
  exact regular.of_mul_left

/-- A *`p`-adic ring* is a commutative ring that is torsion free and `p`-adically complete.
Examples are `ℤ_p`, the Witt vectors of a perfect field of characteristic `p`, and power series
rings over these. -/
class IsPadicRing (p : semiOutParam ℕ) (A : Type) [CommRing A] : Prop
  extends IsAddTorsionFree A, IsAdicComplete (.span {(p : A)}) A

/-- In a nonzero `p`-adic ring `p` is not a unit: otherwise all powers of `p` divide `1`. -/
instance [IsPadicRing p A] [Nontrivial A] : Fact ¬IsUnit (p : A) :=
  ⟨fun unit ↦ one_ne_zero (IsHausdorff.eq_zero_of_forall_pow_dvd fun n ↦ (unit.pow n).dvd)⟩

/-- The ring `ℤ_p` is torsion free and `p`-adically complete. -/
instance [Fact p.Prime] : IsPadicRing p ℤ_[p] where
  toIsAdicComplete := PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance

variable {p} in
/-- A `p`-adically complete ring without `p`-torsion is a `p`-adic ring. -/
theorem IsPadicRing.of_isRegular [Fact p.Prime] (regular : IsRegular (p : A))
    (complete : IsAdicComplete (.span {(p : A)}) A) : IsPadicRing p A where
  eq_of_nsmul_eq_nsmul_of_addCommute m ne _ _ _ eq := by
    obtain ⟨k, dvd⟩ := IsAdicComplete.exists_intCast_dvd_pow p A (Int.natCast_ne_zero.2 ne)
    exact ((regular.pow k).of_dvd dvd).left (by simpa using eq)

variable {p}

/-! ### Maps that agree modulo an ideal, and maps that are injective modulo `p` -/

/-- The ring homomorphisms `x` and `x'` agree modulo the ideal `J`: they have the same composite
with `A → A / J`. As points of `Spec R` with values in `A`, they have the same reduction. -/
def RingHom.EqModIdeal {R : Type} [CommRing R] (J : Ideal A) (x x' : R →+* A) : Prop :=
  ∀ f, x' f - x f ∈ J

namespace RingHom

variable {R R' : Type} [CommRing R] [CommRing R'] {J : Ideal A} {x x' x'' : R →+* A}

theorem EqModIdeal.refl (x : R →+* A) : EqModIdeal J x x := fun f ↦ by simp

theorem EqModIdeal.symm (h : EqModIdeal J x x') : EqModIdeal J x' x :=
  fun f ↦ by simpa using J.neg_mem (h f)

theorem EqModIdeal.trans (h : EqModIdeal J x x') (h' : EqModIdeal J x' x'') : EqModIdeal J x x'' :=
  fun f ↦ by
  simpa using J.add_mem (h' f) (h f)

/-- Two maps agree modulo the kernel of `π` if and only if they have the same composite with `π`. -/
theorem eqModIdeal_iff_comp_eq {π : A →+* B} (ker : RingHom.ker π = J) :
    EqModIdeal J x x' ↔ π.comp x' = π.comp x := by
  simp only [EqModIdeal, ← ker, sub_mem_ker_iff, RingHom.ext_iff, comp_apply]

end RingHom

section

variable {q : A} {q' : B} {F : Type} [FunLike F A B] {f : F}
  (map_mul : ∀ a, f (q * a) = q' * f a) (regular : IsRegular q')
  (reflects : ∀ a, q' ∣ f a → q ∣ a)
include map_mul regular reflects

/-- Let the map `f` carry multiplication by `q` to multiplication by `q'`, which is not a zero
divisor. If `q` divides `a` whenever `q'` divides `f a`, the same holds for the powers of `q` and
`q'`. -/
theorem pow_dvd_of_pow_dvd_apply {k : ℕ} {a : A} (dvd : q' ^ k ∣ f a) : q ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, rfl⟩ := reflects a ((dvd_pow_self _ k.succ_ne_zero).trans dvd)
    rw [map_mul, pow_succ', regular.left.dvd_cancel_left] at dvd
    exact pow_succ' q k ▸ mul_dvd_mul_left _ (ih dvd)

/-- So `f` is injective, if it is additive and `A` is `q`-adically separated. -/
theorem IsHausdorff.injective_of_dvd_apply [AddMonoidHomClass F A B] [IsHausdorff (.span {q}) A] :
    Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun _ zero ↦ eq_zero_of_forall_pow_dvd fun _ ↦
    pow_dvd_of_pow_dvd_apply map_mul regular reflects (by simp [zero])

end

variable (p) in
/-- The ring homomorphism `f : A → B` is *injective modulo `p`*: the induced map `A / p → B / p` is
injective, that is, `p` divides `f a` only if it divides `a`. -/
def RingHom.IsInjectiveMod (f : A →+* B) : Prop := ∀ a, (p : B) ∣ f a → (p : A) ∣ a

namespace RingHom.IsInjectiveMod

variable [NeZero p] [IsAddTorsionFree B] {f : A →+* B} (hf : f.IsInjectiveMod p)
include hf

/-- A map to a torsion-free ring that is injective modulo `p` is injective modulo every power of
`p`. -/
theorem pow_dvd_iff {k : ℕ} {a : A} : (p : B) ^ k ∣ f a ↔ (p : A) ^ k ∣ a :=
  ⟨pow_dvd_of_pow_dvd_apply (by simp) (.natCast p) hf, (by simpa using map_dvd f ·)⟩

/-- Let `f` be a map to a torsion-free ring that is injective modulo `p`. If `p ^ k b` lies in its
image, so does `b`. -/
theorem mem_range_of_pow_mul_mem {k : ℕ} {b : B} (mem : (p : B) ^ k * b ∈ f.range) :
    b ∈ f.range := by
  obtain ⟨a, ha⟩ := mem
  obtain ⟨c, rfl⟩ := hf.pow_dvd_iff.1 (Dvd.intro _ ha.symm)
  exact ⟨c, ((IsRegular.natCast p).pow k).left (by simpa using ha)⟩

/-- A map of `p`-adic rings that is injective modulo `p` is injective. -/
theorem injective [IsPadicRing p A] : Function.Injective f :=
  IsHausdorff.injective_of_dvd_apply (by simp) (.natCast p) hf

end RingHom.IsInjectiveMod

/-! ### Divided powers -/

variable (p) in
/-- The ideal `J` has *convergent divided powers* if `p` divides all products of `p - 2` elements
of `J`. For an odd prime `p`, in a torsion-free and `J`-adically complete ring, Taylor series over
`ℤ_(p)`-algebras, whose denominators are factorials, then converge on `J`
(`Lib.Padic.Ring.Polydisc`). In a `ℚ`-algebra this holds for every ideal. -/
class ConvergentDividedPowers (J : Ideal A) : Prop where
  /-- A power of `J` lies in `(p)`. With the truncated subtraction of `ℕ`, the exponent is `p - 2`
  for `3 ≤ p`, and `1` for `p = 2`. -/
  pow_le : J ^ (p - 3 + 1) ≤ .span {(p : A)}

/-- In a `ℚ`-algebra every ideal has convergent divided powers, as `p` is a unit. -/
instance [NeZero p] [Algebra ℚ A] (J : Ideal A) : ConvergentDividedPowers p J :=
  ⟨by simp [Ideal.span_singleton_eq_top.2 (IsUnit.natCast p)]⟩

/-- If `J` has convergent divided powers, then `J ^ p ⊆ (p)`. -/
theorem ConvergentDividedPowers.pow_le_span [NeZero p] {J : Ideal A} [ConvergentDividedPowers p J] :
    J ^ p ≤ .span {(p : A)} :=
  (Ideal.pow_le_pow_right (by grind [NeZero.ne p])).trans pow_le

/-- If `J` has convergent divided powers, then `p ^ a` divides the members of `J ^ (p a)`. -/
theorem ConvergentDividedPowers.pow_dvd_of_mem_pow [NeZero p] {J : Ideal A}
    [ConvergentDividedPowers p J] {a : ℕ} {x : A} (mem : x ∈ J ^ (p * a)) : (p : A) ^ a ∣ x := by
  grw [pow_mul, pow_le_span (J := J)] at mem
  exact Ideal.mem_span_singleton_pow.1 mem

variable (p) in
/-- The ideal `J` contains `p`, and `J ^ (p - 2) ⊆ (p)` (for `p = 2`, `J ⊆ (p)`). For an odd prime
`p` this is a sufficient condition for `J` to have topologically nilpotent divided powers: in a
`p`-adic ring, the products of `n` elements of `J` are then divisible by `n!`, with quotients that
tend to zero. The simplest example is `J = (p)`. Below, *nilpotent divided powers* means this
condition. -/
class NilpotentDividedPowers (J : Ideal A) : Prop extends ConvergentDividedPowers p J where
  /-- The ideal contains `p`. -/
  span_le : Ideal.span {(p : A)} ≤ J

namespace NilpotentDividedPowers

open ConvergentDividedPowers

instance : NilpotentDividedPowers p (Ideal.span {(p : A)}) where
  pow_le := Ideal.pow_le_self (Nat.succ_ne_zero _)
  span_le := le_rfl

/-- The ideal `(π)` has nilpotent divided powers if `π ∣ p` and `p ∣ π ^ e` for some
`e ≤ max (p - 2) 1`. -/
theorem span_singleton_of_dvd_of_dvd_pow {π : A} {e : ℕ} (le : e ≤ p - 3 + 1) (dvd : π ∣ p)
    (dvd_pow : ↑p ∣ π ^ e) : NilpotentDividedPowers p (Ideal.span {π}) where
  pow_le := by
    simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
      dvd_pow.trans (pow_dvd_pow π le)
  span_le := Ideal.span_singleton_le_span_singleton.2 dvd

variable (p) (J : Ideal A) [NilpotentDividedPowers p J]

instance (f : A →+* B) : NilpotentDividedPowers p (J.map f) where
  pow_le := by
    simpa [Ideal.map_span, Ideal.map_pow] using Ideal.map_mono (f := f) (pow_le (p := p) (J := J))
  span_le := by simpa [Ideal.map_span] using Ideal.map_mono (f := f) (span_le (p := p) (J := J))

theorem natCast_mem : (p : A) ∈ J := span_le (Ideal.mem_span_singleton_self _)

variable {p J} in
/-- Every ring homomorphism maps the ideal `(p)` into an ideal with nilpotent divided powers. -/
theorem _root_.RingHom.span_natCast_le_comap (f : B →+* A) : Ideal.span {(p : B)} ≤ J.comap f := by
  simpa using natCast_mem p J

/-- A `p`-adic ring is complete for every ideal with nilpotent divided powers. -/
instance isAdicComplete [IsPadicRing p A] : IsAdicComplete J A :=
  .of_le_of_pow_le (span_le (p := p)) pow_le

end NilpotentDividedPowers

/-! ### Fractions and power series -/

/-- A domain embeds in the algebraic closure of its field of fractions. -/
instance [IsDomain A] : FaithfulSMul A (AlgebraicClosure (FractionRing A)) :=
  .trans _ (FractionRing A) _

theorem MvPowerSeries.map_injective {σ : Type} {f : A →+* B} (injective : Function.Injective f) :
    Function.Injective (map (σ := σ) f) :=
  fun _ _ eq ↦ ext fun I ↦ injective congr(coeff I $eq)

/-- A ring map `f` on power series in finitely many variables that is `j` on the constants and sends
the variables into `J` agrees modulo `J` with `F ↦ j (F(0))`. -/
theorem MvPowerSeries.eqModIdeal_comp_constantCoeff {σ : Type} [Fintype σ] {J : Ideal B}
    {j : A →+* B} {f : MvPowerSeries σ A →+* B} (hf : f.comp C = j) (mem : ∀ i, f (X i) ∈ J) :
    RingHom.EqModIdeal J (j.comp constantCoeff) f := by
  have le : idealOfVars σ A ≤ J.comap f := idealOfVars_le_iff.2 mem
  intro F
  have vanish : f (F - C (constantCoeff F)) ∈ J := le (by simp)
  rwa [map_sub, ← RingHom.comp_apply f C, hf] at vanish

/-- If the kernel of `ρ` is `(p)`, the same holds for the map that applies `ρ` to the coefficients
of a power series. -/
theorem MvPowerSeries.ker_map_eq_span {p : ℕ} {σ : Type} {ρ : A →+* B}
    (ker : RingHom.ker ρ = Ideal.span {↑p}) : RingHom.ker (map (σ := σ) ρ) = Ideal.span {↑p} := by
  have fg : (RingHom.ker ρ).FG := ker ▸ Submodule.fg_span_singleton _
  simp [ker_map_of_fg ρ fg, ker, Ideal.map_span]
