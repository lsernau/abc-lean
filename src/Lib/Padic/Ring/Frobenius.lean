import Lib.Padic.Ring.Completeness
import Lib.CommAlg.Affine.JacobianCriterion
import Lib.PowerSeries.Adic

/-!
# Frobenius lifts

A *Frobenius lift* on a commutative ring `A` is a ring endomorphism `φ` with `φ a ≡ a ^ p` modulo
`p` (`RingHom.IsFrobeniusLift`). So `φ a = a ^ p + p c`, and both terms improve a congruence by one
power of `p` (`pow_succ_dvd_pow_add_mul_sub`). This estimate builds points over `A_inf`
(`Lib.Padic.Period.Chain`). An endomorphism `φ` extends to `A⟦X⟧` by `X_i ↦ X_i ^ p`
(`MvPowerSeries.frobenius`). If `φ` is a Frobenius lift, so is the extension
(`MvPowerSeries.isFrobeniusLift_frobenius`).

Reference: Serre, Local Fields, 1979, II §4.
-/

noncomputable section

variable {p : ℕ} {A : Type} [CommRing A]

variable (p) in
/-- The ring endomorphism `φ` is a *Frobenius lift*: `φ a ≡ a ^ p` modulo `p` for all `a`. Examples
are the identity of `ℤ_p` and the Frobenius of a ring of Witt vectors. -/
def RingHom.IsFrobeniusLift (φ : A →+* A) : Prop := ∀ a, (p : A) ∣ φ a - a ^ p

open Ideal in
/-- **Frobenius contracts.** If `a` and `c` change by multiples of `p ^ (m + 1)`, then
`a ^ p + p c` changes by a multiple of `p ^ (m + 2)`. -/
theorem pow_succ_dvd_pow_add_mul_sub {m : ℕ} {a a' c c' : A} (ha : (p : A) ^ (m + 1) ∣ a - a')
    (hc : (p : A) ^ (m + 1) ∣ c - c') : (p : A) ^ (m + 2) ∣ a ^ p + p * c - (a' ^ p + p * c') := by
  rw [add_sub_add_comm, ← mul_sub]
  refine dvd_add ?_ (pow_succ' (p : A) _ ▸ mul_dvd_mul_left _ hc)
  rw [← mem_span_singleton_pow, ← SModEq.sub_mem] at ha ⊢
  exact ha.pow_add_one (mem_span_singleton_self _) m.succ_ne_zero

/-! ### The standard lift on power series -/

namespace MvPowerSeries

variable {σ : Type}

/-- The endomorphism of `A⟦X⟧` that applies `φ` to the coefficients and sends each variable `X_i` to
`X_i ^ p`. It is the standard way to extend a Frobenius lift to power series. -/
def frobenius (p : ℕ) [Fact p.Prime] (φ : A →+* A) : MvPowerSeries σ A →+* MvPowerSeries σ A :=
  (expand p (Fact.out : p.Prime).ne_zero).toRingHom.comp (map φ)

variable [Fact p.Prime] {φ : A →+* A}

@[simp] theorem frobenius_C (a : A) : frobenius p φ (C a : MvPowerSeries σ A) = C (φ a) := by
  simpa [frobenius] using expand_C p (Fact.out : p.Prime).ne_zero (φ a)

theorem constantCoeff_frobenius (f : MvPowerSeries σ A) :
    constantCoeff (frobenius p φ f) = φ (constantCoeff f) := by
  simp [frobenius]

theorem constantCoeff_comp_frobenius :
    (constantCoeff (σ := σ)).comp (frobenius p φ) = φ.comp constantCoeff :=
  RingHom.ext constantCoeff_frobenius

/-- If `j : A → B` carries `φ` to `ψ`, it does the same for their extensions to power series. -/
theorem frobenius_comp_map {B : Type} [CommRing B] {ψ : B →+* B} {j : A →+* B}
    (comm : ψ.comp j = j.comp φ) :
    (frobenius p ψ).comp (map (σ := σ) j) = (map j).comp (frobenius p φ) := by
  ext1
  simp [frobenius, map_expand, map_map, comm]

/-- The extension to power series, by `X_i ↦ X_i ^ p`, of a Frobenius lift is a Frobenius lift. -/
theorem isFrobeniusLift_frobenius (hφ : φ.IsFrobeniusLift p) :
    (frobenius p φ : MvPowerSeries σ A →+* _).IsFrobeniusLift p := by
  intro F
  by_cases unit : IsUnit (p : A)
  · exact IsUnit.dvd (by simpa using unit.map (C (σ := σ)))
  -- Modulo `p`, the map `φ` is the Frobenius and `(∑ a X ^ I) ^ p = ∑ a ^ p X ^ (p I)`.
  have := CharP.quotient A p unit
  let π := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have comm : π.comp φ = (_root_.frobenius _ p).comp π :=
    RingHom.ext fun a ↦ (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hφ a))).trans
      (map_pow π a p)
  have reduced : map π (frobenius p φ F) = map π F ^ p :=
    calc map π (frobenius p φ F) = frobenius p (_root_.frobenius _ p) (map π F) :=
          congr($(frobenius_comp_map comm.symm) F).symm
      _ = map π F ^ p := (map_expand ..).symm.trans (map_frobenius_expand p (NeZero.ne p))
  -- A series is divisible by `p` if its coefficients vanish modulo `p`.
  rwa [← Ideal.mem_span_singleton, ← ker_map_eq_span Ideal.mk_ker, RingHom.sub_mem_ker_iff, map_pow]

end MvPowerSeries
