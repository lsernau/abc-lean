import Lib.CurveFamily.HodgeBundle
import Lib.CurveFamily.Mumford.Local
import Lib.CurveFamily.Node.Depth
import Lib.GeometricField.LogDerivation

/-!
# The formulas of Mumford and Noether

This file computes the degrees of the Hodge bundles of a family of curves. Let `F` be the function
field of a curve of genus at least two over the algebraic closure `Ω` of `ℂ(t)`, with a coordinate
`x`. Let `dₙ` be the degree of the direct image of `ωⁿ` (`hodgeDegree`), `λ = d₁` and `κ = d₂ - d₁`.
Mumford's formula is `dₙ = (6 n² - 6 n + 1) λ - (n choose 2) δ`
(`mumford_formula`). Here `δ` is the sum of the thicknesses `-log |c|` of
the nodes `u v = c` of the stable models; the statements record only that at each place it bounds
how deep points lie inside the nodes (`IsGlobalDepthBound`). Noether's formula `12 λ = κ + δ`
(`noether_formula`) and `dₙ = λ + (n choose 2) κ` (`hodgeDegree_eq`) follow, and are used in
`New.Curves.CanonicalClass.FunctionField.KappaBound`.

The proof lifts `d / dt` to the curve and takes the trace `τₙ` of the Lie derivative on
`n`-canonical forms, corrected by a Tate residue (`IsCorrectedLieTrace`). The formula is the residue
theorem for the differential `(τₙ - (6 n² - 6 n + 1) τ₁) dt` on the base.

Reference: Mumford, Stability of projective varieties, Enseign. Math. 1977, Thm 5.10 and its proof.
-/

open Real NormedLattice GeometricField
open scoped Matrix.Module

namespace Curve

variable {F : Type*} [Field F] [Algebra Ω F] [IsFunctionField Ω F] {x : F} {n : ℕ}

/-! ### The residue at one place -/

/-- The derivation `d / dt` times `v.logFactor` (a real multiple of a function `t - a` with a
zero or a pole at `v`) is logarithmic at `v`: it preserves the fractional ideals and is zero on
the residue field. -/
theorem _root_.GeometricField.Place.isLogDerivation (v : GeometricField.Place) :
    v.ring.IsLogDerivation (v.logFactor • (derivation ℂ (gen : Ω)).restrictScalars ℤ) := by
  -- The logarithmic derivative of `c` is congruent to `-log |c|`, so it is integral.
  set d := v.logFactor • (derivation ℂ (gen : Ω)).restrictScalars ℤ
  have div_mem (c) : d c / c ∈ v.ring := by
    simpa [d] using add_mem (v.ring.nonunits_subset (v.div_sub_mem_nonunits c))
      (v.abs_algebraMap_le_one (-log (v.abs c) : ℝ))
  refine ⟨div_mem, fun c hc ↦ ?_⟩
  -- The derivative is its product with `c`. One factor is small if `|c| < 1`, the other if
  -- `|c| = 1`.
  rw [← d.mul_apply_div c]
  obtain small | unit : v.abs c < 1 ∨ v.abs c = 1 := lt_or_eq_of_le hc
  · rw [mul_comm]
    exact v.ring.valuation_mul_lt_one (div_mem c) (v.abs.valuation_lt_one_iff.2 small)
  · have mem : d c / c ∈ v.ring.nonunits := by simpa [d, unit] using v.div_sub_mem_nonunits c
    exact v.ring.valuation_mul_lt_one hc mem

/-- **The local form of Mumford's formula.** Let `τ` be the trace of the Lie derivative along local
lifts of `d/dt` on a basis `q` of the regular `n`-canonical forms, `n ≥ 1`, corrected by a residue
that makes it independent of the gluing (`IsCorrectedLieTrace`). For `u = t - a` with a zero
or a pole at `v` put `ℓ = -log |u| · u`. There are `σ ∈ Ω` and `δ ∈ ℝ`, the same for all `n` and
`q`, such that the function `ℓ τ + (6 n² - 6 n + 1) σ` is congruent to the real number
`(n choose 2) δ - log ‖q₁ ∧ ⋯ ∧ qᵣ‖` modulo the maximal ideal at `v`. Here `δ` is the total
thickness of the nodes of a stable model; the statement records only that it bounds how deep points
lie inside the nodes (`BoundsDepths`). The function `σ` depends on the choice of coordinates and
cancels in the global formula. -/
theorem mumford_formula_at_place (hx : Transcendental Ω x) (hg : 2 ≤ genus Ω F)
    (v : GeometricField.Place) :
    letI d := (derivation ℂ (gen : Ω)).restrictScalars ℤ
    ∃ (σ : Ω) (δ : ℝ), (∃ M : Model v.ring F, M.IsStable ∅ ∧ M.BoundsDepths δ) ∧
      ∀ n ≥ 1, ∀ (r : ℕ) (q : Fin r → F) τ, IsPluricanonicalBasis Ω x n q →
        IsCorrectedLieTrace n d q τ hx →
        v.logFactor * τ + mumfordNumber n * σ -
          algebraMap ℂ Ω (n.choose 2 * δ - log (wedgeNorm Ω (canonicalNorm v.abs x n) q) : ℝ) ∈
            v.ring.nonunits := by
  -- Mumford's relation holds on a basis `g • q` of the canonical lattice. Passing to `g • q` adds
  -- `dlog (det g)`.
  obtain ⟨M, hM⟩ : ∃ M : Model v.ring F, M.IsStable ∅ :=
    exists_isStable v.ring ∅ (by grind)
  obtain ⟨σ, c, size, relation⟩ := hM.mumford_relation_at_place hg v.isLogDerivation hx
  set d := v.logFactor • (derivation ℂ (gen : Ω)).restrictScalars ℤ
  -- The logarithmic derivatives of the node constants `c p` have the total value `δ`.
  set T := ∑ p ∈ M.finite_nodes.toFinset, d (c p) / c p
  let δ := ∑ p ∈ M.finite_nodes.toFinset, -log (v.abs (c p))
  have nodes : T - algebraMap ℂ Ω δ ∈ v.ring.nonunits := by
    rw [Complex.ofReal_sum, map_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun p _ ↦ v.div_sub_mem_nonunits _
  refine ⟨σ, δ, ⟨M, hM, hM.isNodal.boundsDepths size⟩, fun n hn r q τ hq hτ ↦ ?_⟩
  -- The basis of the lattice is some `g • q`, and it has volume one.
  obtain ⟨_, q', hq', lattice, relation⟩ := relation n hn
  obtain rfl := hq.finrank_eq.symm.trans hq'.finrank_eq
  obtain ⟨g, det_ne, rfl⟩ := hq.exists_det_ne_zero hq'
  have volume : v.abs g.det * wedgeNorm Ω (canonicalNorm v.abs x n) q = 1 := by
    rw [← wedgeNorm_smul canonicalNorm_smul det_ne, wedgeNorm_canonicalNorm_eq_one hx
      v.isNonarchimedean v.isNontrivial hq'.linearIndependent lattice]
  have det : d g.det / g.det - algebraMap ℂ Ω (-log (v.abs g.det) : ℝ) ∈ v.ring.nonunits :=
    v.div_sub_mem_nonunits g.det
  -- Pass to the basis `g • q` and add the congruences.
  have close : v.logFactor * τ + d g.det / g.det + mumfordNumber n * σ - n.choose 2 * T ∈
      v.ring.nonunits := relation _ ((hτ.smul v.logFactor).change_basis det_ne)
  rw [eq_inv_of_mul_eq_one_right volume, log_inv]
  convert sub_mem (add_mem close (nsmul_mem nodes (n.choose 2))) det using 1
  push_cast [map_sub, map_mul, map_natCast, map_neg]
  ring

/-! ### Degrees -/

variable (hx : Transcendental Ω x) (hg : 2 ≤ genus Ω F)
include hx hg

/-- **Mumford's formula.** Let `dₙ` be the degree of the direct image of `ωⁿ`, and `λ = d₁`. In
genus at least two there is a function `δ` of the places of `Ω`, with a degree `a`, such that
`dₙ = (6 n² - 6 n + 1) λ - (n choose 2) a` for all `n ≥ 1`. In the classical formula `δ` is the
total thickness of the nodes at each place; the statement records only that it bounds the depths of
points inside the nodes of a stable model (`IsGlobalDepthBound`). -/
theorem mumford_formula : ∃ δ a, IsGlobalDepthBound F δ ∧ (places ℂ).HasDegree δ a ∧
    ∀ n ≥ 1, hodgeDegree ℂ x n = mumfordNumber n * lambdaDegree x - n.choose 2 * a := by
  -- Apply the residue theorem to `τₙ - (6 n² - 6 n + 1) τ₁`, in which the constants `σ` cancel.
  choose r q basis using fun m ↦ exists_isPluricanonicalBasis Ω x m
  choose! τ hτ using fun m ↦ (basis m).exists_isCorrectedLieTrace _ hx hg
  choose σ δ stable hσ using mumford_formula_at_place hx hg
  let volume (m) (v : GeometricField.Place) := log (wedgeNorm Ω (canonicalNorm v.abs x m) (q m))
  have degree (m) : (places ℂ).HasDegree (volume m) (-hodgeDegree ℂ x m) :=
    (basis m).hasDegree_log_wedgeNorm hx
  have multiple (n) (hn : 1 ≤ n) : (places ℂ).HasDegree (n.choose 2 * δ ·)
      (mumfordNumber n * lambdaDegree x - hodgeDegree ℂ x n) := by
    let ρ (v) := n.choose 2 * δ v - volume n v + mumfordNumber n * volume 1 v
    have residue (v : GeometricField.Place) : v.logFactor * (τ n - mumfordNumber n * τ 1) -
        algebraMap ℂ Ω (ρ v) ∈ v.ring.nonunits := by
      convert sub_mem (hσ v n hn _ _ _ (basis n) (hτ n hn))
        (nsmul_mem (hσ v 1 le_rfl _ _ _ (basis 1) (hτ 1 le_rfl)) (mumfordNumber n)) using 1
      simp [show mumfordNumber 1 = 1 from rfl, ρ, volume]
      ring
    -- So the function `ρ` of the residues has degree zero.
    have sum := ((hasDegree_zero_of_sub_mem_nonunits residue).add (degree n)).add
      ((degree 1).neg.const_mul (mumfordNumber n))
    exact sum.congr (fun v ↦ by ring) (by simp [lambdaDegree, neg_add_eq_sub])
  -- The case `n = 2` gives the degree `a` of `δ`.
  obtain ⟨a, ha⟩ : ∃ a, (places ℂ).HasDegree δ a := ⟨_, by simpa using multiple 2 one_le_two⟩
  refine ⟨δ, a, stable, ha, fun n hn ↦ ?_⟩
  have scaled : (places ℂ).HasDegree (n.choose 2 * δ ·) (n.choose 2 * a) :=
    ha.const_mul (n.choose 2)
  linarith [(multiple n hn).degree_eq, scaled.degree_eq]

/-- **Noether's formula.** In genus at least two, some global depth bound `δ` (constructed as the
total thickness of the nodes) has the degree `12 λ - κ`. -/
theorem noether_formula : ∃ δ, IsGlobalDepthBound F δ ∧
    (places ℂ).HasDegree δ (12 * lambdaDegree x - kappaDegree x) := by
  obtain ⟨δ, a, thickness, degree, mumford⟩ := mumford_formula hx hg
  refine ⟨δ, thickness, degree.congr (by simp) ?_⟩
  norm_num [kappaDegree, lambdaDegree, mumford 2, mumfordNumber]
  ring

/-- **Mumford's formula** without the boundary term. In genus at least two, the degree of the direct
image of `ωⁿ` is `λ + (n choose 2) κ` for `n ≥ 1`. -/
theorem hodgeDegree_eq (hn : 1 ≤ n) :
    hodgeDegree ℂ x n = lambdaDegree x + n.choose 2 * kappaDegree x := by
  -- Eliminate the degree of `δ` between the formulas for `n` and for two.
  obtain ⟨-, a, -, -, mumford⟩ := mumford_formula hx hg
  norm_num [kappaDegree, lambdaDegree, mumford n hn, mumford 2, mumfordNumber]
  ring

end Curve
