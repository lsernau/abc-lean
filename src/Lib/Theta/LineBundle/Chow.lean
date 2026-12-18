import Lib.Complex.Variety.Generic
import Lib.Projective.Cone.BoundedEquations
import Lib.Theta.LineBundle.Lefschetz

/-!
# Chow's theorem for complex tori

This file shows that the image of a polarised complex torus under theta functions is a projective
variety. The torus is `ℝ²ⁿ / ℤ²ⁿ`, with complex structure `j` and Riemann form `Φ`. Let `g` be a
finite family of theta functions of type (Chern class) `Φ` with one semicharacter. The *cone over*
`g` (`coneOver`) consists of the nonzero multiples of the vectors `g(x)`. If the `gᵢ` have no
common zero, every nonzero point of the Zariski closure of this cone lies in the cone
(`IsAmpleFamily.mem_coneOver`).
So the conjugates of the cone under automorphisms of `ℂ` are algebraic too
(`IsAmpleFamily.exists_proportional_of_mem_zeroLocus`).

The products `gᵢ(x) gₖ(-x)` have a trivial semicharacter. So on a principally polarised cover they
are linear forms in the standard theta functions of an even level (`thetaBasis`), whose cone is
known to be algebraic. The cone over `g` is then dense in its Zariski closure
(`zeroLocus_subset_closure_coneOver_of_linear`), and with the origin it is closed because the torus
is compact. The theorem is used for Weil's height machine (`Lib.Theta.Height.Machine`) and to
conjugate points (`Lib.Theta.Marking.PointMap`).

Reference: Chow, On compact complex analytic varieties, 1949; Mumford, Abelian Varieties, 1970,
ch. I; Mumford, Algebraic Geometry I: Complex Projective Varieties, 1976, §2C.
-/

open Matrix MvPolynomial Set SiegelSpace

namespace Heisenberg.IsAmpleFamily

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j Φ} {g : (ι ⊕ ι → ℝ) → κ → ℂ} {y χ}
  (hg : IsAmpleFamily j Φ g χ)
include hg

/-- **Chow's theorem** for a polarised complex torus. Let `g` be a finite family of sections of an
ample line bundle without common zero. If `y ≠ 0` satisfies all polynomial equations of the cone
over `g`, then `y` lies in this cone: it is a nonzero multiple of some `g(x)`. -/
theorem mem_coneOver (y_ne : y ≠ 0)
    (mem : y ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver g univ))) : y ∈ coneOver g univ := by
  -- The products `gᵢ(x) gₖ(-x)` have a trivial semicharacter. On a principal cover `β`, where their
  -- type is `M² E` with `4 ∣ M`, they are linear forms in the theta basis.
  have square : IsAmpleFamily j (2 • Φ) fun x ↦ segreProduct (g x) (g (-x)) := by
    simpa using hg.add_mul_sub 0
  obtain ⟨τ, b, M, _, dvd, hb, det_ne, order⟩ :=
    square.isRiemannForm.exists_isogeny_pullback_eq_smul_principal
  have even : Even M := by grind
  let β := (b.map ((↑) : ℤ → ℝ)).mulVec
  have linear (k i) : ∃ α, ∀ x, g (β x) i * g (-β x) k = α ⬝ᵥ τ.thetaBasis M x :=
    exists_eq_sum_thetaBasis even <| by
      simpa only [order] using! comp_mem_thetaFunctions hb (square.mem (i, k))
  -- The cone over the basis is dense in its Zariski closure, hence so is the cone over `g ∘ β`.
  have dense :
      zeroLocus ℂ (vanishingIdeal ℂ (coneOver (g ∘ β) univ)) ⊆ closure (coneOver (g ∘ β) univ) :=
    zeroLocus_subset_closure_coneOver_of_linear (τ.isImmersed_coneOver even).isPrime_vanishingIdeal
      (τ.zeroLocus_subset_closure_coneOver even) (fun x _ ↦ hg.ne_zero (-β x))
      (by simpa using linear)
  -- This is the cone over `g`, which is closed off the origin.
  rw [← coneOver_image, image_univ_of_surjective (bijective_mulVec_map_intCast det_ne).2] at dense
  exact hg.mem_coneOver_of_mem_closure y_ne (dense mem)

/-- **The conjugates of the image of a torus are algebraic.** Let `g` be an ample family of theta
functions and `σ` an automorphism of `ℂ`. If `v ≠ 0` lies in the Zariski closure of the cone over
the vectors `σ g(x)`, it is proportional to one of them. -/
theorem exists_proportional_of_mem_zeroLocus (σ : ℂ ≃+* ℂ) {v} (v_ne : v ≠ 0)
    (mem : v ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver (σ ∘ g ·) univ))) :
    ∃ x, Proportional v (σ ∘ g x) := by
  -- Write `v = σ u`. If a form `F` vanishes at all `g x`, its conjugate vanishes at `σ u`.
  obtain ⟨u, rfl : σ ∘ u = v⟩ := σ.surjective.comp_left v
  rw [mem_zeroLocus_vanishingIdeal_coneOver_iff] at mem
  have equation (d F) (form : F.IsHomogeneous d)
      (zero : ∀ x ∈ univ, eval (g x) F = 0) : eval u F = 0 :=
    (eval_comp_map_eq_zero_iff σ).1
      (mem d _ (form.map _) fun x hx ↦ (eval_comp_map_eq_zero_iff σ).2 (zero x hx))
  -- Apply Chow's theorem, and then `σ`.
  obtain ⟨x, -, same : Proportional (g x) u⟩ := hg.mem_coneOver (fun zero ↦ v_ne (by simp [zero]))
    (mem_zeroLocus_vanishingIdeal_coneOver_iff.2 equation)
  exact ⟨x, (same.map σ).symm⟩

end Heisenberg.IsAmpleFamily
