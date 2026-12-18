import Lib.Padic.Ring.Rationalization

/-!
# Power series in a fraction

This file constructs the ring `A⟦q / a⟧` of power series in a fraction, a common form of several
rings of `p`-adic analysis. For elements `a` and `q` of a commutative ring `A`, it is the quotient
of `A⟦T⟧` by the relation `a T = q` (`FractionSeries`).

A map `f` from `A` to an `s`-adically complete ring extends to `A⟦q / a⟧` if `f(a) s` divides `f(q)`
(`FractionSeries.lift`). If `q` is not a zero divisor, the ring is `T`-adically complete
(`isRegular_root`). Call a ring *`p`-adic* if it is `p`-adically complete and has no `p`-torsion. If
`A` is `p`-adic and `q` is not a zero divisor modulo `p`, then `A⟦q / p⟧` is `p`-adic
(`isPadicRing`). In both cases completeness passes from `A⟦T⟧` to the quotient, as `a T - q` is not
a zero divisor modulo `T`, respectively `p`.

The construction gives a variant of `A_cris` and the ring `B_dR⁺` (`Lib.Padic.Period.Cris`), the
`p`-adic completion (`Lib.Padic.Ring.Dense`) and rings of functions on annuli
(`Lib.Padic.Ring.AnnulusRing`).
-/

open PowerSeries Ideal.Quotient

noncomputable section

variable {p : ℕ} {A S : Type} [CommRing A] [CommRing S]

instance : IsAdicComplete (.span {(0 : S)}) S := by
  rw [Ideal.span_singleton_zero]
  infer_instance

open nonZeroDivisors in
/-- An element that is not a zero divisor in `A` is not a zero divisor in `A ⊗ ℚ`. -/
theorem IsRegular.rationalization {q : A} (regular : IsRegular q) :
    IsRegular (algebraMap A (Rationalization A) q) := by
  rw [isRegular_iff_mem_nonZeroDivisors] at regular ⊢
  exact IsLocalization.nonZeroDivisors_le_comap (Algebra.algebraMapSubmonoid A ℤ⁰) _ regular

/-- The ring `A⟦q / a⟧` of power series in `T` modulo `a T = q`. Let `q` not be a zero divisor. If
`(a, q)` is a regular sequence, the ring is the `q / a`-adic completion of `A[q / a]`. If `a = 1`,
it is the `q`-adic completion of `A`. -/
def FractionSeries (a q : A) : Type := A⟦X⟧ ⧸ Ideal.span {C a * X - C q}
deriving CommRing, Algebra A

namespace FractionSeries

variable {a q : A}

instance [Algebra ℚ A] : Algebra ℚ (FractionSeries a q) := algebra ℚ

variable (a q) in
/-- The fraction `T = q / a`: the class of the variable, and so a root of `a T - q`. -/
def root : FractionSeries a q := Ideal.Quotient.mk _ X

local notation "ι" => algebraMap A (FractionSeries a q)
local notation "T" => root a q

/-- The defining relation `a T = q`. -/
theorem mul_root : ι a * T = ι q := Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)

/-- For `a = 1` the element `T` is the image of `q`. -/
theorem root_one : root 1 q = algebraMap A _ q := by rw [← mul_root, map_one, one_mul]

/-- Each element of `A⟦q / a⟧` is the sum of an element of `A` and a multiple of `T`. -/
theorem exists_add_eq (b : FractionSeries a q) : ∃ c d, ι c + T * d = b := by
  obtain ⟨g, rfl⟩ := mk_surjective b
  exact ⟨_, Ideal.Quotient.mk _ _,
    (add_comm ..).trans congr(Ideal.Quotient.mk _ $g.eq_X_mul_shift_add_const).symm⟩

/-- If `q` is not a zero divisor in `A`, then `T` is not a zero divisor in `A⟦q / a⟧`, and this ring
is `T`-adically complete. -/
theorem isRegular_root (regular : IsRegular q) :
    IsRegular T ∧ IsAdicComplete (.span {T}) (FractionSeries a q) :=
  (isLeftRegular_iff_isRegular.1 X_mul_injective).isAdicComplete_quotient
    (by simp [X_dvd_iff, regular.left.mul_left_eq_zero_iff]) mk_surjective (eq_zero_iff_dvd _)

/-- A ring map `F` on `A⟦q / a⟧` is injective if `q` and `F(T)` are not zero divisors and, for `c`
in `A`, the element `F(T)` divides `F(c)` only if `q` divides `c`. -/
theorem injective_of_dvd (regular : IsRegular q) {F : FractionSeries a q →+* S}
    (regular' : IsRegular (F T))
    (reflects : ∀ c, F T ∣ F (ι c) → q ∣ c) : Function.Injective F := by
  -- The ring is `T`-adically separated, so it suffices that `F(T) ∣ F(x)` implies `T ∣ x`.
  have : IsAdicComplete (.span {T}) (FractionSeries a q) := (isRegular_root regular).2
  refine IsHausdorff.injective_of_dvd_apply (map_mul F T) regular' fun x dvd ↦ ?_
  -- Write `x = c + T d`. Then `F(T)` divides `F(c)`, so `q = a T` divides `c`.
  obtain ⟨c, d, rfl⟩ := x.exists_add_eq
  have constant : q ∣ c := reflects c (by simpa [dvd_add_left] using dvd)
  have root_dvd : T ∣ ι q := Dvd.intro_left _ mul_root
  exact dvd_add (root_dvd.trans (map_dvd ι constant)) (dvd_mul_right T d)

/-- If `A` is a `p`-adic ring and `q` is not a zero divisor modulo `p`, then `A⟦q / p⟧` is
`p`-adic. -/
theorem isPadicRing [Fact p.Prime] [IsPadicRing p A] (cancel : ∀ c, ↑p ∣ q * c → ↑p ∣ c) :
    IsPadicRing p (FractionSeries (p : A) q) := by
  -- Modulo `p` the relation is `-q`, which is not a zero divisor on any coefficient.
  have dvd_iff {g : A⟦X⟧} : ↑p ∣ g ↔ ∀ α, ↑p ∣ MvPowerSeries.coeff α g := by
    rw [← MvPowerSeries.C_dvd_iff_forall_dvd_coeff, map_natCast]
  have relation (g : A⟦X⟧) (dvd : (p : A⟦X⟧) ∣ (C (p : A) * X - C q) * g) : ↑p ∣ g := by
    have constant : (p : A⟦X⟧) ∣ q • g := by
      rwa [sub_mul, map_natCast, mul_assoc, dvd_sub_right (dvd_mul_right ..),
        ← smul_eq_C_mul] at dvd
    exact dvd_iff.2 fun α ↦ cancel _ (dvd_iff.1 constant α)
  obtain ⟨regular, complete⟩ :=
    (IsRegular.natCast p).isAdicComplete_quotient relation mk_surjective (eq_zero_iff_dvd _)
  exact .of_isRegular regular complete

variable (s : S)

/-- Let `F` and `G` be maps from `A⟦q / a⟧` to an `s`-adically separated ring that agree on `A`. If
`s` divides `F(T)` and `F(a)` is not a zero divisor, then `F = G`. -/
theorem ringHom_ext [IsHausdorff (.span {s}) S] {F G : FractionSeries a q →+* S} (small : s ∣ F T)
    (regular : IsRegular (F (ι a))) (eq : ∀ c, F (ι c) = G (ι c)) : F = G := by
  have same : F (ι a) * F T = F (ι a) * G T := by
    rw [← map_mul, mul_root, eq, eq, ← map_mul, mul_root]
  exact Ideal.Quotient.ringHom_ext <| MvPowerSeries.ringHom_ext_of_isHausdorff (RingHom.ext eq)
    (fun _ ↦ regular.left same) fun _ ↦ Ideal.mem_span_singleton.2 small

variable [IsAdicComplete (.span {s}) S] (f : A →+* S) (small : f a * s ∣ f q)

include small in
/-- Let `f` map `A` to an `s`-adically complete ring, and let `f a * s` divide `f q`. Then `f`
extends to `A⟦q / a⟧`, with a multiple of `s` as the value of `T`. -/
private theorem exists_lift : ∃ F : FractionSeries a q →+* S, (∀ c, F (ι c) = f c) ∧ s ∣ F T := by
  obtain ⟨t, eq⟩ := small
  obtain ⟨F, ⟨rfl, value⟩, -⟩ := MvPowerSeries.existsUnique_eval (σ := Unit) f
    fun _ ↦ Ideal.mem_span_singleton.2 (dvd_mul_right s t)
  replace value : F X = s * t := value ()
  have relation : Ideal.span {C a * X - C q} ≤ RingHom.ker F := by
    simpa [value, sub_eq_zero, mul_assoc] using! eq.symm
  exact ⟨Ideal.Quotient.lift _ F relation, fun _ ↦ rfl, t, value⟩

/-- The extension to `A⟦q / a⟧` of a map `f` to an `s`-adically complete ring, if `f a * s` divides
`f q`. -/
def lift : FractionSeries a q →+* S := (exists_lift s f small).choose

/-- The extension of `f` agrees with `f` on `A`. -/
theorem lift_algebraMap (c) : lift s f small (ι c) = f c := (exists_lift s f small).choose_spec.1 c

/-- The extension of `f` sends `T` to a multiple of `s`. -/
theorem dvd_lift_root : s ∣ lift s f small T := (exists_lift s f small).choose_spec.2

end FractionSeries

-- From here on the ring is used only through the lemmas above.
attribute [irreducible] FractionSeries
