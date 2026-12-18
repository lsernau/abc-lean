import Lib.Complex.Variety.EtaleModelExistence
import Lib.Complex.RiemannDomain.Area
import Lib.Curve.SmoothAffine
import Lib.Mass.Defs

/-!
# The mass does not depend on the parameter

This file shows that the mass `∫ |ω|^(2/n)` of an `n`-fold differential `ω` on a complex curve does
not depend on the parameter used to compute it. Let `F` be the function field and `t, u, φ ∈ F`,
with `t` nonconstant. The form `φ (du)ⁿ = φ (du/dt)ⁿ (dt)ⁿ` has the same mass over the `u`-line as
over the `t`-line (`mass_mul_derivation_pow`). An affine model that is étale over `ℂ[t]` has complex
points that form a Riemann domain over the `t`-line. Almost every fibre of a function consists of
such points (`mass_eq_lintegral_tsum_complexPoint`), and on the Riemann domain the area formula for
`u`, whose real Jacobian is `|du/dt|²`, gives the change of variable.

The result is used in `Lib.Mass.Disc` and `Lib.Mass.WedgeNorm`.
-/

open Filter FunctionField MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace Curve

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {n : ℕ}
  {B : Subalgebra ℂ F} [IsFractionRing B F] [Algebra.Smooth ℂ B]

/-- Let `u`, `φ` be functions on a smooth affine model `B`. The mass of `φ (du)ⁿ` is the integral
over `z ∈ ℂ` of the sum of `|φ(x)|^(2/n)` over the complex points `x` of `B` with `u(x) = z`. -/
theorem mass_eq_lintegral_tsum_complexPoint (u φ : B) : mass u.1 n φ =
    ∫⁻ z, ∑' x : (· u : ComplexPoint ℂ B → ℂ) ⁻¹' {z}, ‖x.1 φ‖ₑ ^ (2 / n : ℝ) := by
  -- For almost all `z`, generators of `B` have no pole above `z`. Then evaluation maps the places
  -- above `z` bijectively to the points above `z`. It is injective as `B` is smooth, so that the
  -- ring of a place is a local ring of `B`, and it is surjective by Chevalley's theorem.
  obtain ⟨S, generates⟩ : B.FG := (Subalgebra.fg_iff_finiteType _).2 inferInstance
  refine lintegral_congr_ae ?_
  filter_upwards [S.eventually_all.2 fun b _ ↦ ae_forall_valuation_le_one u.1 b] with z regular
  have subset {P} (above : P ∈ fibre ℂ u.1 z) : (B : Set F) ⊆ P.ring := by
    simpa only [generates] using
      (adjoin_subset_iff P.algebraMap_mem_ring).2 fun b hb ↦ regular b hb P above
  let point : fibre ℂ u.1 z → (· u : ComplexPoint ℂ B → ℂ) ⁻¹' {z} := fun ⟨P, above⟩ ↦
    ⟨(P.isAlgHomOn_value P.deg_eq_one).toAlgHom (subset above), fibre.value_eq above⟩
  have values (P) (b : B) : P.1 ∈ fibre ℂ b.1 ((point P).1 b) :=
    P.1.mem_fibre_value P.1.deg_eq_one (subset P.2 b.2)
  have injective : point.Injective := fun P Q eq ↦ by
    refine Subtype.ext (Place.eq_of_common_values (values P) (eq ▸ values Q) ?_)
    simpa [Algebra.adjoin_eq] using (dominates_localAt (subset P.2)).coe_eq_of_formallySmooth
  have surjective : point.Surjective := by
    rintro ⟨x, rfl : x u = z⟩
    obtain ⟨P, value⟩ : ∃ P, ∀ b : B, P ∈ fibre ℂ b.1 (x b) :=
      Place.chevalley_exists_mem_fibre B.val x
        fun a zero ↦ by simp [show a = 0 from Subtype.ext zero]
    exact ⟨⟨P, value u⟩, Subtype.ext (AlgHom.ext fun b ↦ fibre.value_eq (value b))⟩
  exact (Equiv.ofBijective point ⟨injective, surjective⟩).tsum_eq fun x ↦ ‖x.1 φ‖ₑ ^ (2 / n : ℝ)

/-- **Change of parameter.** Let `t`, `u`, `φ` be functions on the curve, with `t` nonconstant, and
let `n > 0`. The mass `∫ |ω|^(2/n)` of `ω = φ (du/dt)ⁿ (dt)ⁿ`, computed as an integral over the
values of `t`, equals that of `φ (du)ⁿ`, computed over the values of `u`. -/
theorem mass_mul_derivation_pow {t u φ : F} (ht : Transcendental ℂ t) (hn : 0 < n) :
    mass t n (φ * derivation ℂ t u ^ n) = mass u n φ := by
  -- On an étale model over the `t`-line the derivative of `u` is `du/dt`. Apply the area formula.
  obtain ⟨M, mem⟩ := EtaleModel.exists_of_isTranscendenceBasis
    (ht.isTranscendenceBasis Unit (IsFunctionField.trdeg_eq ℂ F)) {u, φ}
  lift u to M.ring using mem (by simp)
  lift φ to M.ring using mem (by simp)
  let D := partials ℂ M.coord ()
  have restricts : D u = derivation ℂ t u := by
    -- Apply the chain rule to `d/dt`, which takes `t` to `1`.
    simpa [derivation_self ht.diff_ne_zero] using
      (M.etale.apply_algHom M.ring.val (derivation ℂ t) u).symm
  let p := M.etale.domain.overLine
  have holomorphic (b) : p.Holomorphic (· b) :=
    RiemannDomain.holomorphic_overLine_iff.2 (ComplexPoint.holomorphic_apply M.etale b)
  have derivative (x) : p.fderiv ℂ (· u) x 1 = x (D u) := by
    have dt : p.fderiv ℂ (· (M.coord ())) x 1 = 1 := congr($(p.fderiv_proj x) 1)
    simpa [dt] using ComplexPoint.fderiv_apply M.etale holomorphic x 1 u
  have integrand (x : M.Point) : ‖x (φ * D u ^ n)‖ₑ ^ (2 / n : ℝ) =
      ‖p.fderiv ℂ (· u) x 1‖ₑ ^ 2 * ‖x φ‖ₑ ^ (2 / n : ℝ) := by
    rw [derivative, map_mul, map_pow, eNorm_mul, eNorm_pow,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.pow_rpow_div_natCast hn.ne',
      ENNReal.rpow_ofNat, mul_comm]
  have continuous : Continuous fun x : M.Point ↦ ‖x φ‖ₑ ^ (2 / n : ℝ) :=
    ENNReal.continuous_rpow_const.comp' (ComplexPoint.continuous_apply φ).eNorm
  calc mass t n (φ * derivation ℂ t u ^ n)
      = ∫⁻ z, ∑' x : p ⁻¹' {z}, ‖x.1 (φ * D u ^ n)‖ₑ ^ (2 / n : ℝ) := by
        rw [← restricts]
        exact mass_eq_lintegral_tsum_complexPoint (M.coord ()) (φ * D u ^ n)
    _ = ∫⁻ z, ∑' x : (· u : M.Point → ℂ) ⁻¹' {z}, ‖x.1 φ‖ₑ ^ (2 / n : ℝ) := by
        simpa only [integrand] using! (holomorphic u).lintegral_jacobian_mul continuous
    _ = mass u.1 n φ := (mass_eq_lintegral_tsum_complexPoint u φ).symm

end Curve
