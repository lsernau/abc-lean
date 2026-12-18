import Lib.Padic.Period.Ring

/-!
# An identity theorem for `p`-adic annuli

This file shows that a function on a `p`-adic annulus is determined by its restriction to the outer
boundary, so that identities can be continued from there to the interior. A *`p`-adic ring* is a
commutative ring that is `p`-torsion free and `p`-adically complete. Let `A` be a torsion-free ring,
and let `h`, `α` be elements of `A`, with `α` a divisor of `p` that is nilpotent modulo `p`. The
ring of functions on the annulus `|α| < |h| ≤ 1` is `A⟦α / h⟧ = A⟦T⟧ / (h T - α)`
(`FractionSeries h α`).

Let `f` map `A` to a `p`-adic ring, be injective modulo `α` and make `h` a unit; think of a generic
point of the boundary `|h| = 1`. The main result (`RingHom.exists_annulus`) is that `f` extends to
an embedding of `A⟦α / h⟧`, and that every map to a `p`-adic ring in which `α = h γ` with `γ`
nilpotent modulo `p` (a point with `|α| < |h|`) extends too. The first map is injective because it
is so modulo `T`, whose image is `f(α)` up to a unit. `IsPadicRing.exists_annulus` applies this to a
disc or an annulus through two given points. `New.Period.Display.Spreading` and
`New.Period.Display.CanonicalSubgroup` use the results to continue Hecke correspondences.
-/

open Polynomial FractionSeries IsAdicComplete

variable {p : ℕ} [NeZero p] {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

/-- The identity theorem for the annulus `|α| < |h| ≤ 1`. Let `A` be a torsion-free ring, and let
`α` in `A` divide `p` and be nilpotent modulo `p`. Let `f` and `f'` map `A` to `p`-adic rings.
Suppose that `f` is injective modulo `α` and that `f(h)` is a unit (a generic point of the boundary
`|h| = 1`). Suppose that `f'(α) = f'(h) γ` with `γ` nilpotent modulo `p` (a point with `|α| < |h|`).
Then `A⟦α / h⟧ = A⟦T⟧ / (h T - α)` is a `p`-adic ring, `f` extends to an injective homomorphism `i`
on it, and `f'` extends to a homomorphism `w` on it. -/
theorem RingHom.exists_annulus [IsAddTorsionFree A] [IsPadicRing p B] [IsPadicRing p B']
    {f : A →+* B} {f' : A →+* B'} {α h : A} {γ : B'} {k : ℕ} (saturated : ∀ a, f α ∣ f a → α ∣ a)
    (divides : α ∣ p) (small : ↑p ∣ α ^ k) (unit : IsUnit (f h)) (eq : f' α = f' h * γ)
    (nilpotent : ↑p ∣ γ ^ k) : IsPadicRing p (FractionSeries h α) ∧
      ∃ (i : FractionSeries h α →+* B) (w : FractionSeries h α →+* B'),
        Function.Injective i ∧ i.comp (algebraMap ..) = f ∧ w.comp (algebraMap ..) = f' := by
  -- Series in `f α` and in `γ` converge, so both maps extend. Write `T = α / h`.
  let T := root h α
  have factor {R : Type} [CommRing R] (g : A →+* R) {s} (dvd : g h * s ∣ g α) : s ∣ p :=
    (dvd_of_mul_left_dvd dvd).trans (by simpa using map_dvd g divides)
  have extend {R : Type} [CommRing R] [IsPadicRing p R] (g : A →+* R) {s} (dvd : g h * s ∣ g α)
      (power : ↑p ∣ s ^ k) : ∃ F : FractionSeries h α →+* R, ∀ a, F (algebraMap A _ a) = g a :=
    have : IsAdicComplete (.span {s}) R :=
      .of_le_of_pow_le (Ideal.span_singleton_le_span_singleton.2 (factor g dvd))
        (by rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton])
    ⟨lift s g dvd, lift_algebraMap s g dvd⟩
  obtain ⟨i, hi⟩ := extend f (unit.mul_left_dvd.2 dvd_rfl) (by simpa using map_dvd f small)
  obtain ⟨w, hw⟩ := extend f' eq.symm.dvd nilpotent
  -- The map `i` is injective, as `i T` is `f α` up to a unit.
  have rim : f h * i T = f α := by rw [← hi, ← hi, ← map_mul, mul_root]
  have regular : IsRegular (i T) := (IsRegular.natCast p).of_dvd (factor f rim.dvd)
  have regular_α : IsRegular α := (IsRegular.natCast p).of_dvd divides
  have injective : Function.Injective i := injective_of_dvd regular_α regular
    fun a dvd ↦ saturated a (by rwa [← rim, unit.mul_left_dvd, ← hi])
  -- Hence the ring is torsion free. It is complete for `T`, so for the multiple `p` of `T`.
  have series : IsAdicComplete (.span {T}) (FractionSeries h α) := (isRegular_root regular_α).2
  have free := injective.isAddTorsionFree i.toAddMonoidHom
  have multiple : T ∣ p := factor _ mul_root.dvd
  have adic := span_singleton_of_mem (.natCast p) (Ideal.mem_span_singleton.2 multiple)
  exact ⟨{ toIsAdicComplete := adic }, i, w, injective, ext hi, ext hw⟩

open MvPowerSeries (constantCoeff) in
/-- A disc or an annulus through two points `a` and `b` of a `p`-adic ring `A`. Let `a ^ n` be a
unit, and let `b ^ n γ` divide `p`, with `γ` nilpotent modulo `p`. Then there are a `p`-adic ring
`S`, a homomorphism `κ : A → S` and an element `s` such that `s ^ n` divides `κ(b ^ n γ)`, with two
homomorphisms. The first, `i : S → A⟦X⟧`, is injective, and its constant term is an `A`-algebra map
with `s ↦ a`. The second, `o : S → A`, is an `A`-algebra map with `s ↦ b`. Think of `S` as the
functions of a coordinate `s` on the unit disc (`n = 0`) or on an annulus (`n = 1`), of `i` as the
Taylor expansion at `a`, and of `o` as the value at `b`. -/
theorem IsPadicRing.exists_annulus [IsPadicRing p A] {a b γ : A} {n k : ℕ} (unit : IsUnit (a ^ n))
    (divides : b ^ n * γ ∣ p) (nilpotent : ↑p ∣ γ ^ k) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsPadicRing p S) (κ : A →+* S) (s : S)
      (i : S →+* MvPowerSeries Unit A) (o : S →+* A), s ^ n ∣ κ (b ^ n * γ) ∧ Function.Injective i ∧
        (constantCoeff.comp i).comp κ = .id A ∧ constantCoeff.comp i s = a ∧
          o.comp κ = .id A ∧ o s = b := by
  -- Take `s = a + X` and series in `α / s ^ n` over the ring of polynomials, for `α = b ^ n γ`.
  -- The maps `i` and `o` extend the inclusion `f` in `A⟦X⟧` and the value `g` at `X = b - a`.
  let f := coeToPowerSeries.ringHom (R := A)
  have : IsAddTorsionFree A[X] := (coe_injective A).isAddTorsionFree f.toAddMonoidHom
  let s := C a + X
  let α := C (b ^ n * γ)
  let S := FractionSeries (s ^ n) α
  let j := algebraMap A[X] S
  let g := evalRingHom (b - a)
  -- The map `f` is injective modulo `α`, as division by a constant acts on coefficients.
  have saturated (P) (dvd : f α ∣ f P) : α ∣ P := by
    have series : PowerSeries.C (b ^ n * γ) ∣ (P : PowerSeries A) := coe_C (b ^ n * γ) ▸ dvd
    refine (C_dvd_iff_dvd_coeff ..).2 fun i ↦ ?_
    rw [← coeff_coe]
    exact MvPowerSeries.C_dvd_iff_forall_dvd_coeff.1 series (.single () i)
  have small : ↑p ∣ α ^ k := by simpa [α, mul_pow] using (_root_.map_dvd C nilpotent).mul_left _
  -- The point `f` lies on the boundary `|s ^ n| = 1`, and `g` in the annulus `|α| < |s ^ n|`.
  have rim : IsUnit (f (s ^ n)) := by simpa [f, s, PowerSeries.isUnit_iff_constantCoeff]
  have inside : g α = g (s ^ n) * γ := by simp [g, α, s]
  obtain ⟨adic : IsPadicRing p S, i, o, injective : Function.Injective i, series : i.comp j = f,
      value : o.comp j = g⟩ :=
    f.exists_annulus saturated (_root_.map_dvd C divides) small rim inside nilpotent
  have dvd : j s ^ n ∣ j α := ⟨root .., by rw [← map_pow, mul_root]⟩
  refine ⟨S, _, adic, j.comp C, j s, i, o, dvd, injective, ?_⟩
  -- On polynomials the two maps to `A` fix the constants and send `s` to `a` and `b`.
  have at_a (P) : constantCoeff (i (j P)) = P.coeff 0 :=
    congr(constantCoeff ($series P)).trans P.constantCoeff_coe
  have at_b (P) : o (j P) = P.eval (b - a) := congr($value P)
  simp [RingHom.ext_iff, at_a, at_b, s]