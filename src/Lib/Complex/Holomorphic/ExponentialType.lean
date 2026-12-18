import Lib.Analysis.PolyBounded
import Lib.Analysis.SumBounds
import Lib.Complex.Holomorphic.QParam

/-!
# Bounds for holomorphic functions in a half plane

This file bounds a holomorphic function on the upper half plane by its size near the real axis.

If `F`, with values in a complex normed space, has polynomial growth on the closed half plane and
`‖F‖ ≤ M` on the real axis, then `‖F‖ ≤ M` on the half plane, by the Phragmén–Lindelöf principle
(`norm_le_of_norm_ofReal_le`). Restriction to lines gives the same on a product of half planes
(`norm_le_of_isPolyBounded`). A bounded function of period `h` that tends to zero at infinity decays
exponentially, by Schwarz's lemma in the variable `q = exp (2 π i ζ / h)`
(`norm_le_mul_exp_of_periodic`). These bounds are applied to automorphic forms near a cusp and to
sections along the torus of a mixed domain.

Reference: Phragmén, Lindelöf, Sur une extension d'un principe classique de l'analyse et sur
quelques propriétés des fonctions monogènes dans le voisinage d'un point singulier, 1908; Boas,
Entire Functions, 1954.
-/

open Asymptotics Complex Filter Metric Set Topology

namespace Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℂ → V} {M : ℝ} {ζ : ℂ}

/-- **The Phragmén–Lindelöf principle.** Let `F` be holomorphic and of polynomial growth on the
closed upper half plane. If `‖F‖ ≤ M` on the real axis, then `‖F‖ ≤ M` on the half plane. -/
theorem norm_le_of_norm_ofReal_le (holomorphic : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (growth : IsPolyBounded (𝓟 {ζ | 0 ≤ ζ.im}) F id) (axis : ∀ r : ℝ, ‖F r‖ ≤ M)
    (hζ : 0 ≤ ζ.im) : ‖F ζ‖ ≤ M := by
  -- Squaring maps the first quadrant onto the half plane, and `F (z ^ 2)` has order at most one.
  have upper {z : ℂ} (re : 0 ≤ z.re) (im : 0 ≤ z.im) : 0 ≤ (z ^ 2).im := by
    rw [sq, mul_im]
    positivity
  have differentiable : DiffContOnCl ℂ (fun z ↦ F (z ^ 2)) (Ioi 0 ×ℂ Ioi 0) :=
    DifferentiableOn.diffContOnCl fun z hz ↦ by
      rw [closure_reProdIm, closure_Ioi] at hz
      have := holomorphic _ (upper hz.1 hz.2)
      exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  obtain ⟨N, polynomial⟩ : IsPolyBounded (𝓟 (Ioi 0 ×ℂ Ioi 0)) (fun z ↦ F (z ^ 2)) id :=
    growth.comp_tendsto (tendsto_principal_principal.2 fun z hz ↦ upper hz.1.le hz.2.le)
      (isPolyBounded_self.pow 2)
  have order : (fun z ↦ F (z ^ 2)) =O[𝓟 (Ioi 0 ×ℂ Ioi 0)] fun z ↦ Real.exp (N * ‖z‖) :=
    polynomial.trans <| .of_norm_le fun z ↦ by
      grw [Real.norm_of_nonneg (by positivity), id, add_comm, Real.add_one_le_exp,
        Real.exp_nat_mul]
  obtain ⟨z, re, im, rfl⟩ : ∃ z : ℂ, 0 ≤ z.re ∧ 0 ≤ z.im ∧ z ^ 2 = ζ :=
    ⟨ζ ^ (2⁻¹ : ℂ), by simp only [cpow_inv_two_re, Real.sqrt_nonneg],
      by simp only [cpow_inv_two_im_eq_sqrt hζ, Real.sqrt_nonneg], cpow_ofNat_inv_pow ζ 2⟩
  exact PhragmenLindelof.quadrant_I (f := fun z ↦ F (z ^ 2)) differentiable
    ⟨1, one_lt_two, N, by simpa using order.mono inf_le_right⟩
    (fun r _ ↦ mod_cast axis (r ^ 2))
    (fun r _ ↦ by simpa [mul_pow] using axis (-r ^ (2 : ℕ))) re im

/-- **The Phragmén–Lindelöf principle** on a product of closed upper half planes. If a holomorphic
function of polynomial growth has norm at most `M` at the real points, then it has norm at most `M`
on the whole product. -/
theorem norm_le_of_isPolyBounded {ι : Type*} [Fintype ι] {F : (ι → ℂ) → V}
    (holomorphic : ∀ z, (∀ j, 0 ≤ (z j).im) → DifferentiableAt ℂ F z)
    (growth : IsPolyBounded (𝓟 {z | ∀ j, 0 ≤ (z j).im}) F id)
    (real : ∀ r : ι → ℝ, ‖F (ofReal ∘ r)‖ ≤ M) {z : ι → ℂ}
    (hz : ∀ j, 0 ≤ (z j).im) : ‖F z‖ ≤ M := by
  -- Restrict it to the line `w ζ = Re z + ζ Im z`.
  let w (ζ : ℂ) (j) := (z j).re + ζ * (z j).im
  have upper (ζ : ℂ) (hζ : 0 ≤ ζ.im) (j) : 0 ≤ (w ζ j).im := by simpa [w] using mul_nonneg hζ (hz j)
  have affine : IsPolyBounded (𝓟 {ζ | 0 ≤ ζ.im}) w id :=
    .pi fun j => (isPolyBounded_const _).add (isPolyBounded_self.mul (isPolyBounded_const _))
  have axis (r : ℝ) : ‖F (w r)‖ ≤ M := by simpa [Function.comp_def] using real (re ∘ z + r • im ∘ z)
  have at_I : ‖F (w I)‖ ≤ M := norm_le_of_norm_ofReal_le (F := F ∘ w)
    (fun ζ hζ => (holomorphic _ (upper ζ hζ)).comp ζ (by fun_prop))
    (growth.comp_tendsto (tendsto_principal_principal.2 upper) affine) axis (by simp)
  simpa [w, mul_comm I] using at_I

open Function.Periodic UpperHalfPlane Manifold in
/-- **Schwarz's lemma** in the variable `q = exp (2 π i ζ / h)`. If a holomorphic function of period
`h > 0` has absolute value at most `M` on the half plane `Im ζ > a` and tends to zero as `Im ζ → ∞`,
then `|F ζ| ≤ M exp (-2 π (Im ζ - a) / h)` there. -/
theorem norm_le_mul_exp_of_periodic {F : ℂ → ℂ} {a h : ℝ} (pos : 0 < h)
    (holomorphic : ∀ ζ : ℂ, a < ζ.im → DifferentiableAt ℂ F ζ)
    (periodic : ∀ ζ : ℂ, a < ζ.im → F (ζ + h) = F ζ) (bound : ∀ ζ : ℂ, a < ζ.im → ‖F ζ‖ ≤ M)
    (tendsto : Tendsto F (comap Complex.im atTop) (𝓝 0)) (hζ : a < ζ.im) :
    ‖F ζ‖ ≤ M * Real.exp (-2 * Real.pi * (ζ.im - a) / h) := by
  -- Shifted by `i a`, it is a holomorphic function `g` of `q` on the unit disc that vanishes at
  -- `0`.
  let f (z : ℍ) := F (z + Complex.I * a)
  let g := UpperHalfPlane.cuspFunction h f
  have above (z : ℍ) : a < (z + Complex.I * a).im := by simpa using z.im_pos
  have period : (f ∘ ofComplex).Periodic h :=
    periodic_comp_ofComplex fun z ↦ by simp [f, ← periodic _ (above z), add_rotate (h : ℂ)]
  have hf : MDiff f := fun z ↦ (differentiableAt_comp_add_const.2
    (holomorphic _ (above z))).mdifferentiableAt.comp z (mdifferentiable_coe z)
  have zero : IsZeroAtImInfty f := tendsto.comp <|
    tendsto_comap_iff.2 (tendsto_comap.atTop_add tendsto_const_nhds)
  have differentiable : DifferentiableOn ℂ g (ball 0 1) :=
    differentiableOn_cuspFunction_ball pos period hf zero.isBoundedAtImInfty
  have centre : g 0 = 0 := zero.cuspFunction_apply_zero pos
  have eq (z : ℍ) : g (qParam h z) = f z := z.eq_cuspFunction pos.ne' period
  have maps : MapsTo g (ball 0 1) (closedBall (g 0) M) := fun q hq => by
    obtain rfl | ne := eq_or_ne q 0
    · exact mem_closedBall_self ((norm_nonneg _).trans (bound ζ hζ))
    · obtain ⟨z, rfl⟩ := exists_qParam_eq pos hq ne
      simpa [centre, eq z] using bound _ (above z)
  let z : ℍ := ⟨ζ - Complex.I * a, by simpa⟩
  simpa [centre, eq z, f, z, norm_qParam] using dist_le_div_mul_dist_of_mapsTo_ball differentiable
    maps (mem_ball_zero_iff.2 (norm_qParam_lt_one pos z.im_pos))

end Complex
