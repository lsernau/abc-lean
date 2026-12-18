import Lib.Hodge.LandauGinzburg.Estimate
import Lib.Hodge.LandauGinzburg.Residue
import Lib.Hodge.Variation.Deformation

/-!
# The Hodge metric on the space of smooth forms

This file constructs a negatively curved pseudometric on the moduli of smooth hypersurfaces. A
*smooth form* is a homogeneous polynomial `F` of degree `d` in `n` complex variables that defines a
smooth projective hypersurface. For `d ≥ 2` the smooth forms carry a Hermitian pseudometric, of
Ricci curvature at most a fixed negative constant on every submanifold, whose null vectors are
exactly the tangent vectors to the orbits of `GL_n` (`exists_isModuliMetric`).

The cohomology of `D = ∂̄ + dF ∧`, on differential forms on `ℂⁿ` with Schwartz coefficients, is a
vector bundle over the smooth forms, and the length of a tangent vector `ξ` is a fixed multiple of
the norm of multiplication by `ξ` on the fibre (the Higgs field).
The fibre stands for the whole Jacobian ring
`ℂ[x] / (∂F)`, while the Hodge structure of the hypersurface sees only the degrees `q d - n`: a
single one for a cubic surface, whose period map is constant. The ring contains `1`, so
multiplication by `ξ` is zero only if `ξ ∈ (∂F)`, that is, along the orbit
(`LandauGinzburg.Residue`); no Torelli theorem is needed. This file checks the hypotheses of the
abstract theorem in `Lib.Hodge.Variation.Deformation`. The metric is applied to families of
hypersurfaces in `Lib.Projective.Hypersurface.Metric`.

Reference: Fan, Schrödinger equations, deformation theory and tt*-geometry, arXiv 1107.1290, Theorem
4.14; Griffiths, Schmid, Locally homogeneous complex manifolds, 1969, Theorem 9.1; Peters 1990 (via
Brunebarbe, Cadorel 2020, §2.1).
-/

open MvPolynomial SchwartzL2 Adjointable temperate

namespace LandauGinzburg

variable {n d : ℕ}

namespace SchwartzForm

attribute [local instance] LieRing.ofAssociativeRing in
/-- The operators `∂̄ + dF ∧`, for `F` a smooth form of degree at least `2`, form a linear
deformation in the sense of `Hodge.IsDeformation`. The Kähler partner is `∂ + dF̄ ∧`, and a tangent
vector `ξ` acts by multiplication with the polynomial `ξ`. -/
theorem isDeformation :
    Hodge.IsDeformation (fun F : Form ℂ n (d + 2) ↦ twistedDbar F.poly) (twistedDel ·.poly)
      ((mul.toAlgHom.comp polynomialFun).toLinearMap ∘ₗ Form.poly) {F | F.IsSmooth} where
  -- The analytic part is `exists_isElliptic`. The rest is algebra: multiplication by a function
  -- commutes with other such, by a polynomial with `∂̄ + dF ∧`, by its conjugate with `∂ + dF̄ ∧`.
  mul_self _ := twistedDbar_mul_self _
  isKahlerPartner _ := isKahlerPartner_twistedDel _
  D_add _ _ := by simp [twistedDbar_add]
  commute _ _ := commute_mul ..
  normal _ := ⟨by simp [← map_star, commute_mul]⟩
  commute_D _ _ := commute_twistedDbar_mul ..
  commute_P_star _ _ := commute_twistedDel_star_mul ..
  isOpen := isOpen_setOf_isSmooth
  isElliptic := exists_isElliptic
  nilpotent F hF ξ := by
    -- By the Nullstellensatz a power of `ξ` lies in the ideal `(∂F)`, which kills the cohomology.
    obtain ⟨N, mem : ξ.poly ^ N ∈ Ideal.span (Set.range (pderiv · F.poly))⟩ :=
      mem_radical_span_pderiv hF ξ
    have kills (u) (closed : twistedDbar F.poly u = 0) :
        mul (polynomialFun (ξ.poly ^ N)) u ∈ Set.range (twistedDbar F.poly) :=
      mul_mem_range mem closed
    exact ⟨N, by simpa using kills⟩

end SchwartzForm

/-- A metric on the moduli of smooth hypersurfaces: a negatively curved pseudometric `‖θ F ξ‖` on
their equations `F`, whose vectors `ξ` of length zero at each `F` are exactly the tangent vectors to
the `GL_n`-orbit of `F`. -/
structure IsModuliMetric {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (θ : Form ℂ n d → Form ℂ n d →ₗ[ℂ] W) : Prop extends IsNegativelyCurved θ {F | F.IsSmooth} where
  eq_zero_iff {F : Form ℂ n d} (hF : F.IsSmooth) (ξ : Form ℂ n d) : θ F ξ = 0 ↔ ξ ∈ F.orbitTangent

/-- **The Landau–Ginzburg Hodge metric.** The smooth forms of degree `d ≥ 2` in `n` variables carry
a negatively curved pseudometric whose null vectors are exactly the tangent vectors to the orbits of
`GL_n`. -/
theorem exists_isModuliMetric (n : ℕ) (hd : 2 ≤ d) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (θ : Form ℂ n d → Form ℂ n d →ₗ[ℂ] W), IsModuliMetric θ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨W, _, _, θ, curved, null⟩ := (SchwartzForm.isDeformation (n := n) (d := d))
    |>.exists_isNegativelyCurved isPreconnected_setOf_isSmooth
  exact ⟨W, _, _, θ, curved, fun hF ξ ↦
    (null _ hF ξ).trans (SchwartzForm.forall_mul_mem_range_iff_mem_orbitTangent hF)⟩

end LandauGinzburg
