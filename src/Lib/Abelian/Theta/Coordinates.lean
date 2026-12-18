import Lib.Abelian.Analytic.GenericPoint
import Lib.Abelian.Galois.Action
import Lib.Abelian.Torus.Frame
import Lib.Theta.Marking.FieldOfModuli

/-!
# Ratios of theta functions as coordinates on a torus

This file studies the affine coordinates that theta functions give on the principally polarised
complex torus of dimension `g` with period matrix `τ`. A point is given by real coordinates `y` in
which the periods are the integer vectors. For `c ∈ (ℤ/M)^{2g}`, `θ_c` is the theta function with
characteristic `c / M`, evaluated at `M y`; the theta ratios are the quotients `θ_c / θ_b`. We
express the forms `θ_b dθ_c - θ_c dθ_b`, which give their derivatives, by the Wronskians. For
derivations of `ℂ` in place of `d`, independent forms give algebraically independent coordinates
(`Proportional.exists_algebraicIndependent`).

We also name a property of a basis of the tangent space at an absolute value
(`HasBoundedQuadraticDerivs`). These results are used in `Lib.Theta.HeightComparison`.
-/

open Matrix

noncomputable section

namespace SiegelSpace

variable {k ι : Type} [Field k] [Algebra k ℂ] [Fintype ι] {τ : SiegelSpace ι} {M : ℕ}
  [DecidableEq ι] [NeZero M]

/-! ### Values -/

variable (M) in
theorem analyticAt_thetaBasis (y) : AnalyticAt ℝ (τ.thetaBasis M) y :=
  (τ.analyticAt_unitaryThetaVector _).comp (f := (M • ·))
    ((M • ContinuousLinearMap.id ℝ _).analyticAt y)

/-- For even `M` the theta functions of order `M²` are real analytic, as combinations of the
basis. -/
theorem analyticAt_of_mem_thetaSpace (even : Even M) {θ : _ → ThetaChar ι M → ℂ}
    (mem : ∀ c, (θ · c) ∈ τ.thetaSpace (M ^ 2)) (y) : AnalyticAt ℝ θ y := by
  choose α eq using fun c ↦ exists_eq_sum_thetaBasis even (mem c)
  have basis := analyticAt_pi_iff.1 (τ.analyticAt_thetaBasis M y)
  refine .pi fun c ↦ ?_
  simp only [eq, dotProduct]
  fun_prop

/-! ### Derivatives -/

/-- The forms `θ_b dθ_c - θ_c dθ_b` of the theta basis are `M` times the Wronskians at `M y`. -/
theorem wedge_fderiv_thetaBasis (y v) :
    wedge (τ.thetaBasis M y) (fderiv ℝ (τ.thetaBasis M) y (τ.periodMap.symm v)) =
      M • v ᵥ* τ.wronskian M (M • y) := by
  -- The chain rule gives the factor `M`.
  obtain ⟨u, rfl⟩ := τ.periodMap.surjective v
  have chain : fderiv ℝ (τ.thetaBasis M) y = M • fderiv ℝ (τ.unitaryThetaVector M) (M • y) := by
    simpa only [Nat.cast_smul_eq_nsmul] using!
      fderiv_comp_smul (f := τ.unitaryThetaVector M) (M : ℝ)
  simp [chain, thetaBasis, ← wedge_fderiv, -nsmul_eq_mul]

/-- For even `M` the theta basis gives an immersion of the torus in projective space: the forms
`θ_b dθ_c - θ_c dθ_b` along the coordinate directions are linearly independent. -/
theorem linearIndependent_wedge_fderiv_thetaBasis (even : Even M) (y) :
    LinearIndependent ℂ fun i ↦ wedge (τ.thetaBasis M y)
      (fderiv ℝ (τ.thetaBasis M) y (τ.periodMap.symm (Pi.single i 1))) := by
  -- They are `M` times the rows of the Wronskians.
  convert (τ.linearIndependent_wronskian even (M • y)).units_smul fun _ ↦ .mk0 M (NeZero.ne _)
  ext
  simp [wedge_fderiv_thetaBasis]

variable {κ : Type} (τ)

/-- For a family `θ` of functions of the real coordinates, the form `θ_b dθ_c - θ_c dθ_b` with
`e = (b, c)` has along the direction `v ∈ ℂ^g` the value `∑ r θ_p θ_q`, a quadratic form in the
family. As in Riemann's theta relation the sum has `4 ^ g` terms, indexed by the characteristics of
level two. -/
def IsQuadricAlong (θ : (ι ⊕ ι → ℝ) → κ → ℂ) (v : ι → ℂ) (e : κ × κ) (r : ThetaChar ι 2 → ℂ)
    (p q : ThetaChar ι 2 → κ) : Prop :=
  ∀ y, wedge (θ y) (fderiv ℝ θ y (τ.periodMap.symm v)) e = ∑ η, r η * (θ y (p η) * θ y (q η))

variable (k M) in
/-- Along each row of `W` each form `θ_b dθ_c - θ_c dθ_b` is a quadratic form in the theta basis: a
sum of `4 ^ g` products of two members, with coefficients in `k` of absolute value at most one at
`w`. So the derivative of the ratio `θ_c / θ_b` is a quadratic form in the ratios with denominator
`θ_b`. At a finite place `w` the invariant vector fields given by the rows of `W` are then integral
on the affine charts. -/
def HasBoundedQuadraticDerivs (w : AbsoluteValue ℂ ℝ) (W : Matrix ι ι ℂ) : Prop :=
  ∀ j e, ∃ (r : _ → k) (p q : _), (∀ η, w (algebraMap k ℂ (r η)) ≤ 1) ∧
    τ.IsQuadricAlong (τ.thetaBasis M) (W j) e (algebraMap k ℂ <| r ·) p q

omit [Algebra k ℂ] in
/-- **The quotient rule**: `x_b δ x_c - x_c δ x_b = x_b² δ (x_c / x_b)`. If `x_b = 0`, both sides
are zero. -/
theorem _root_.Derivation.wedge_comp {Ω : Type} [Field Ω] [Algebra k Ω] (δ : Derivation k Ω Ω)
    (x : κ → Ω) (b c) : wedge x (δ ∘ x) (b, c) = x b ^ 2 * δ (x c / x b) := by
  obtain zero | ne := eq_or_ne (x b) 0
  · simp [wedge_apply, zero]
  · simp [wedge_apply, Derivation.leibniz_div, ne]

/-- Scaling `x` by `t` multiplies the forms `x_b δ x_c - x_c δ x_b` by `t²`, as the terms with `δ t`
cancel. -/
theorem _root_.Derivation.wedge_smul (δ : Derivation k ℂ ℂ) (t : ℂ) (x : κ → ℂ) :
    wedge (t • x) (δ ∘ (t • x)) = t ^ 2 • wedge x (δ ∘ x) := by
  ext
  simp [wedge_apply]
  ring

/-- For a derivation `δ` of `ℂ`, an equation `x_b δ x_c - x_c δ x_b = ∑ r x_p x_q` depends only on
the point `x` of projective space: scaling `x` by `t` multiplies both sides by `t²`. -/
theorem _root_.Proportional.wedge_derivation_eq_sum {α : Type} [Fintype α] {x x' : κ → ℂ}
    (same : Proportional x x') {δ : Derivation k ℂ ℂ} {e} {r : α → ℂ} {p q : α → κ}
    (quadric : wedge x (δ ∘ x) e = ∑ η, r η * (x (p η) * x (q η))) :
    wedge x' (δ ∘ x') e = ∑ η, r η * (x' (p η) * x' (q η)) := by
  obtain ⟨t, -, rfl⟩ := same
  rw [δ.wedge_smul, Pi.smul_apply, quadric]
  simp [sq, Finset.mul_sum, mul_mul_mul_comm t _ t, mul_left_comm (t * t)]

/-- Let the vectors of forms `x_b δᵢ x_c - x_c δᵢ x_b` be linearly independent, for derivations
`δᵢ` of `ℂ` over `k` indexed by `ι`. Then `#ι` coordinates of each nonzero multiple of `x` are
algebraically independent over `k`. -/
theorem _root_.Proportional.exists_algebraicIndependent [Fintype κ] {x x' : κ → ℂ}
    (same : Proportional x x') {δ : ι → Derivation k ℂ ℂ}
    (free : LinearIndependent ℂ fun i ↦ wedge x (δ i ∘ x)) :
    ∃ I : ι → κ, AlgebraicIndependent k (x' ∘ I) := by
  -- The forms are linear images of the derivatives of `x'`, so these are independent.
  obtain ⟨t, -, rfl⟩ := same.symm
  have rows : LinearIndependent ℂ fun i ↦ δ i ∘ x' :=
    .of_comp (t ^ 2 • wedge x') (by simpa only [Derivation.wedge_smul] using! free)
  -- So some minor is not zero, and the Jacobian criterion applies.
  obtain ⟨I, minor_ne⟩ := linearIndependent_iff_exists_det_ne_zero.1 rows
  exact ⟨I, Derivation.algebraicIndependent_of_det_ne_zero δ
    ((det_transpose _).trans_ne minor_ne)⟩

end SiegelSpace

end


