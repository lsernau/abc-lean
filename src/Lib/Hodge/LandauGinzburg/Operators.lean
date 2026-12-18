import Lib.Analysis.Fourier.SchwartzOperator
import Lib.Combinatorics.Fermion
import Lib.Hodge.Variation.Harmonic
import Lib.Polynomial.Derivative.Directional

/-!
# The operators `∂̄ + dF ∧` and `∂ + dF̄ ∧`

This file proves the Kähler identities for the Dolbeault operator on `ℂⁿ` twisted by a polynomial
`F`. The operators act on *Schwartz forms*, the differential forms of mixed degree with Schwartz
coefficients, and `star` is the formal adjoint for the `L²` inner product. We write `D = ∂̄ + dF ∧`
(`twistedDbar`) and `P = ∂ + dF̄ ∧` (`twistedDel`). An index `.inl i` stands for `dx_i` or `∂/∂x_i`,
and `.inr i` for `dx̄_i` or `∂/∂x̄_i`.

The coefficients of a combination `a D + b P` commute with each other. By the anticommutation
relations of the `dx_i ∧`, the `dx̄_i ∧` and their adjoints (`wedge_dotProduct_add_star_sq`), each
operator `a D + b P + c (a P* - b D*)` has square zero (`twisted_add_smul_star_sq`). So `P` has the
Laplacian of `D` and anticommutes with `D` and `D*` (`isKahlerPartner_twistedDel`). Adding `ξ` to
`F` adds the commutator `[P, ξ]` to `D` (`twistedDbar_add`). These identities are used to vary the
cohomology of `D` with `F` in `Lib.Hodge.LandauGinzburg.HodgeMetric`.

Reference: Fan, Schrödinger equations, deformation theory and tt*-geometry, arXiv 1107.1290,
Propositions 2.27, 2.29; Li, Wen, L²-Hodge theory of Landau–Ginzburg models, 2019, Proposition 2.9;
Cecotti, Vafa, Topological-antitopological fusion, 1991.
-/

open MvPolynomial Complex SchwartzL2

namespace LandauGinzburg

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => EuclideanSpace ℂ (Fin n ⊕ Fin n → Bool)

variable (n) in
/-- The differential forms on `ℂⁿ`, of mixed degree, with Schwartz coefficients and the `L²` inner
product. The value at a point lies in the exterior algebra on the `dx_i` and `dx̄_i`, which has an
orthonormal basis indexed by the subsets of these `2n` generators. -/
abbrev SchwartzForm : Type := SchwartzL2 E V

variable (s t : Fin n ⊕ Fin n) (F ξ : MvPolynomial (Fin n) ℂ)

/-! ### Functions and derivatives -/

/-- A complex polynomial as a function on `ℂⁿ` of temperate growth, so that it acts on Schwartz
forms by multiplication. -/
noncomputable def polynomialFun : MvPolynomial (Fin n) ℂ →ₐ[ℂ] temperate E :=
  aeval fun i ↦ ⟨(· i), (PiLp.proj 2 _ i : E →L[ℝ] ℂ).hasTemperateGrowth⟩

@[simp] theorem polynomialFun_apply (x : E) : (polynomialFun F).1 x = eval x F := by
  induction F using MvPolynomial.induction_on <;> simp_all [polynomialFun]

local notation "∂" v:max => (SchwartzL2.deriv v : Adjointable (SchwartzForm n))
local notation "𝑚" f:max => (mul f : Adjointable (SchwartzForm n))

/-- The Wirtinger derivatives `∂/∂x_i` (for `.inl i`) and `∂/∂x̄_i` (for `.inr i`), applied to the
coefficients of a Schwartz form. -/
noncomputable def wirtingerDeriv : Fin n ⊕ Fin n → Adjointable (SchwartzForm n)
  | .inl i => (2⁻¹ : ℂ) • (∂ (EuclideanSpace.single i 1) - I • ∂ (EuclideanSpace.single i I))
  | .inr i => (2⁻¹ : ℂ) • (∂ (EuclideanSpace.single i 1) + I • ∂ (EuclideanSpace.single i I))

/-- The formal adjoint of `∂/∂x_i` is `-∂/∂x̄_i`, and that of `∂/∂x̄_i` is `-∂/∂x_i`. -/
theorem star_wirtingerDeriv : star (wirtingerDeriv s) = -wirtingerDeriv s.swap := by
  cases s <;> simp [wirtingerDeriv, star_deriv] <;> module

/-- As operators on Schwartz forms, `[∂/∂x_i, F] = ∂_i F` and `[∂/∂x̄_i, F] = 0`. -/
theorem lie_wirtingerDeriv_polynomialFun :
    ⁅wirtingerDeriv s, 𝑚 (polynomialFun F)⁆ = 𝑚 (polynomialFun (s.elim (pderiv · F) 0)) := by
  -- The derivative of `F` at `x` in the direction `v` is `derivAlong x v F = ∑ v_i ∂_i F(x)`.
  have chain (x v : E) : fderiv ℝ (polynomialFun F).1 x v = derivAlong x v F := by
    have derivative := (F.hasFDerivAt_aeval x).comp x (PiLp.hasFDerivAt_ofLp 2 x)
    simpa [funext (polynomialFun_apply F)] using! congr($((derivative.restrictScalars ℝ).fderiv) v)
  -- So the commutators in the directions `e_i` and `I e_i` are `∂_i F` and `I ∂_i F`.
  have lie (i) (c : ℂ) : ⁅∂ (EuclideanSpace.single i c), 𝑚 (polynomialFun F)⁆ =
      c • 𝑚 (polynomialFun (pderiv i F)) :=
    ext fun u x ↦ by simp [val_lie_deriv_mul, chain, derivAlong_apply, Pi.single_apply, smul_smul]
  cases s <;> simp [wirtingerDeriv, lie, smul_smul, ← two_smul ℂ, -smul_add]

/-- As operators on Schwartz forms, `[∂/∂x_i, F̄] = 0`, and `[∂/∂x̄_i, F̄]` is the conjugate of
`∂_i F`. -/
theorem lie_wirtingerDeriv_star_polynomialFun :
    ⁅wirtingerDeriv s, 𝑚 (star (polynomialFun F))⁆ =
      𝑚 (star (polynomialFun (s.swap.elim (pderiv · F) 0))) := by
  simp [map_star, ← lie_wirtingerDeriv_polynomialFun, Ring.lie_def, star_wirtingerDeriv,
    neg_add_eq_sub]

theorem lie_mul_wirtingerDeriv (f) :
    ⁅𝑚 f, wirtingerDeriv s⁆ = -⁅wirtingerDeriv s, 𝑚 f⁆ := (lie_skew ..).symm

theorem commute_wirtingerDeriv : Commute (wirtingerDeriv s) (wirtingerDeriv t) := by
  cases s <;> cases t <;> simp [wirtingerDeriv, commute_iff_lie_eq, (commute_deriv ..).lie_eq]

theorem commute_postcomp_wirtingerDeriv (T : V →L[ℂ] V) :
    Commute (postcomp T) (wirtingerDeriv s) := by
  cases s <;> simp [wirtingerDeriv, commute_postcomp_deriv, -smul_add]

/-! ### The differentials -/

namespace SchwartzForm

open Fermion

/-- Exterior multiplication of Schwartz forms by `dx_i` (for `.inl i`) or `dx̄_i` (for `.inr i`): at
each point it is the creation operator of that generator. -/
noncomputable abbrev wedge : Adjointable (SchwartzForm n) :=
  postcomp (Matrix.toEuclideanCLM (𝕜 := ℂ) (ladderOperator ℂ s true))

/-- The adjoint of `wedge s`, the contraction with `∂/∂x_i` or `∂/∂x̄_i`, is at each point the
annihilation operator. -/
theorem star_wedge :
    star (wedge s) = postcomp (Matrix.toEuclideanCLM (𝕜 := ℂ) (ladderOperator ℂ s false)) := by
  rw [← map_star, ← map_star, star_ladderOperator]

/-! For a family `A` of operators, `wedge ⬝ᵥ A = ∑ s, wedge s * A s` is the exterior multiplication
with the coefficients `A s`. -/

/-- **The Clifford relation.** Let the operators `A s` and `star (B s)` commute with each other and
with the constant linear maps of the exterior algebra. Add the exterior multiplication with the
coefficients `A s` and the adjoint of that with the coefficients `B s`. The square is
`∑ A s * star (B s)`. -/
theorem wedge_dotProduct_add_star_sq {A B : Fin n ⊕ Fin n → Adjointable (SchwartzForm n)}
    (scalar : ∀ u T, Commute (postcomp T) (Sum.elim A (star B) u))
    (commute : ∀ u v, Commute (Sum.elim A (star B) u) (Sum.elim A (star B) v)) :
    (wedge ⬝ᵥ A + star (wedge ⬝ᵥ B)) ^ 2 = A ⬝ᵥ star B := by
  -- The sum is `X = ∑ e u * C u`, where the `e u` are the creation and the annihilation operators.
  set C := Sum.elim A (star B)
  let e (u : _ ⊕ _) : Adjointable (SchwartzForm n) :=
    postcomp (Matrix.toEuclideanCLM (𝕜 := ℂ) (ladderOperator ℂ (u.elim id id) u.isLeft))
  have anticomm (u v) : e u * e v + e v * e u = if u.swap = v then 1 else 0 := by
    cases u <;> cases v <;> simp [e, ← map_mul, ← map_add, ladderOperator_anticomm]
  let X := ∑ u, e u * C u
  have twice := calc X * X + X * X
    _ = ∑ u, ∑ v, (e u * e v + e v * e u) * (C u * C v) := by
      -- Expand, and exchange the indices in the second square.
      simp only [X, e, Finset.sum_mul_sum, add_mul, Finset.sum_add_distrib,
        (scalar ..).symm.mul_mul_mul_comm]
      rw [add_right_inj, Finset.sum_comm]
      simp only [(commute ..).eq]
    _ = ∑ u, C u * C u.swap := by simp [anticomm, -Fintype.sum_sum_type]
    _ = ∑ s, A s * star (B s) + ∑ s, A s * star (B s) := by
      rw [Fintype.sum_sum_type]
      exact congr(_ + ∑ s, $(commute (.inr s) (.inl s)))
  -- The adjoint of `wedge s * B s` is the term `star (wedge s) * star (B s)` of `X`.
  have contraction (s T) : star (B s) * postcomp T = postcomp T * star (B s) :=
    (scalar (.inr s) T).symm.eq
  simpa [X, e, C, sq, dotProduct, contraction, star_wedge, ← two_smul ℂ, -smul_add] using twice

/-- Let the operators `A t` commute with the constant linear maps of the exterior algebra. The
anticommutator of the exterior multiplication with the contraction `star (wedge s)` is `A s`. -/
theorem wedge_dotProduct_mul_star_wedge_add {A} (scalar : ∀ t T, Commute (postcomp T) (A t)) :
    wedge ⬝ᵥ A * star (wedge s) + star (wedge s) * wedge ⬝ᵥ A = A s := by
  simp only [dotProduct, star_wedge, Finset.sum_mul, Finset.mul_sum, mul_assoc, ← (scalar ..).eq,
    ← Finset.sum_add_distrib]
  simp [← mul_assoc, ← add_mul, ← map_mul, ← map_add, ladderOperator_anticomm]

/-- The commutator of an exterior multiplication with multiplication by a function `f` is the
exterior multiplication with the coefficients `[A s, f]`. -/
theorem lie_wedge_dotProduct (A f) : ⁅wedge ⬝ᵥ A, 𝑚 f⁆ = wedge ⬝ᵥ (⁅A ·, 𝑚 f⁆) := by
  have leibniz (s X) : ⁅wedge s * X, 𝑚 f⁆ = wedge s * ⁅X, 𝑚 f⁆ := by
    simp [Ring.lie_def, mul_sub, mul_assoc, (commute_postcomp_mul ..).left_comm]
  simp [dotProduct, sum_lie, leibniz]

/-- The twisted Dolbeault differential `D = ∂̄ + dF ∧` on Schwartz forms: the coefficient of `dx_i`
is `∂_i F`, and that of `dx̄_i` is `∂/∂x̄_i`. -/
noncomputable def twistedDbar : Adjointable (SchwartzForm n) :=
  wedge ⬝ᵥ Sum.elim (fun i ↦ 𝑚 (polynomialFun (pderiv i F))) (wirtingerDeriv <| .inr ·)

/-- The differential `P = ∂ + dF̄ ∧`, the complex conjugate of `∂̄ + dF ∧`. It plays the part that
`∂` has on a Kähler manifold. -/
noncomputable def twistedDel : Adjointable (SchwartzForm n) :=
  wedge ⬝ᵥ Sum.elim (wirtingerDeriv <| .inl ·) fun i ↦ 𝑚 (star (polynomialFun (pderiv i F)))

attribute [local simp] lie_wirtingerDeriv_polynomialFun
  lie_wirtingerDeriv_star_polynomialFun lie_mul_wirtingerDeriv commute_wirtingerDeriv commute_mul
  commute_postcomp_wirtingerDeriv commute_postcomp_mul star_wirtingerDeriv Commute.lie_eq

/-- The form `D u = ∂̄ u + dF ∧ u` vanishes at a point if the derivative of `u` and the forms
`dx_i ∧ u` do. -/
theorem val_twistedDbar_eq_zero (F) {u : SchwartzForm n} {x : E} (flat : fderiv ℝ (val u) x = 0)
    (top : ∀ i, val (wedge (.inl i) u) x = 0) : val (twistedDbar F u) x = 0 := by
  simp_all [twistedDbar, dotProduct, wirtingerDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- The operator `D = ∂̄ + dF ∧` is local: if a form `u` vanishes near a point, so does `D u`. -/
theorem val_twistedDbar_eventuallyEq_zero (F) {u : SchwartzForm n} {x : E}
    (zero : val u =ᶠ[nhds x] 0) : val (twistedDbar F u) =ᶠ[nhds x] 0 := by
  filter_upwards [zero, zero.fderiv (𝕜 := ℝ)] with y value derivative
  exact val_twistedDbar_eq_zero F (by simpa using derivative) (by simp [value])

/-- **The Kähler identities.** Let `D = ∂̄ + dF ∧` and `P = ∂ + dF̄ ∧` for a polynomial `F`. For all
numbers `a`, `b` and `c` the operator `a D + b P + c (a P* - b D*)` has square zero. This is what
the identities say of `D`, `P` and their adjoints; no Lefschetz operator appears. -/
theorem twisted_add_smul_star_sq (a b c : ℂ) : (a • twistedDbar F + b • twistedDel F +
    c • (a • star (twistedDel F) - b • star (twistedDbar F))) ^ 2 = 0 := by
  -- The coefficients `A a b` of `a D + b P` commute with each other and with the constant linear
  -- maps.
  let A (a b : ℂ) : Fin n ⊕ Fin n → Adjointable (SchwartzForm n) := Sum.elim
    (fun i ↦ a • 𝑚 (polynomialFun (pderiv i F)) + b • wirtingerDeriv (.inl i))
    fun i ↦ a • wirtingerDeriv (.inr i) + b • 𝑚 (star (polynomialFun (pderiv i F)))
  have expand (a b) : a • twistedDbar F + b • twistedDel F = wedge ⬝ᵥ A a b := by
    rw [twistedDbar, twistedDel, ← dotProduct_smul, ← dotProduct_smul, ← dotProduct_add]
    congr with (_ | _) : 1 <;> rfl
  have scalar (s T) : Commute (postcomp T) (A a b s) :=
    commute_iff_lie_eq.2 <| by cases s <;> simp [A]
  have commute (s t) : Commute (A a b s) (A a b t) :=
    commute_iff_lie_eq.2 <| by cases s <;> cases t <;> simp [A, pderiv_comm, smul_comm a b]
  -- The last term is the adjoint of the operator with the coefficients `B`. Their adjoints are the
  -- `c A a b`, exchanged in pairs and with a sign.
  let B := star c • A (-star b) (star a)
  have adjoint : star B = c • Sum.elim (-A a b <| .inr ·) (A a b <| .inl ·) := by
    ext (_ | _) : 1 <;> simp [A, B, ← map_star, add_comm (c • b • _)]
  calc _ = (wedge ⬝ᵥ A a b + star (wedge ⬝ᵥ B)) ^ 2 := by simp [B, ← expand, neg_add_eq_sub]
    _ = A a b ⬝ᵥ star B := wedge_dotProduct_add_star_sq
        (by simp [adjoint, Commute.smul_right, scalar])
        (by simp [adjoint, Commute.smul_left, Commute.smul_right, commute])
    _ = 0 := by simp [adjoint, dotProduct, (commute (.inr _) _).eq, -Pi.star_apply]

/-- The operator `D = ∂̄ + dF ∧` has square zero. -/
theorem twistedDbar_mul_self : twistedDbar F * twistedDbar F = 0 := by
  simpa [sq] using twisted_add_smul_star_sq F 1 0 0

/-- The differential `P = ∂ + dF̄ ∧` is to `D` what `∂` is to `∂̄` on a Kähler manifold: `P² = 0`,
`P P* + P* P = D D* + D* D`, and `P` anticommutes with `D` and `D*`. -/
theorem isKahlerPartner_twistedDel : Hodge.IsKahlerPartner (twistedDbar F) (twistedDel F) := by
  have square := twisted_add_smul_star_sq F
  set D := twistedDbar F
  set P := twistedDel F
  -- Expand `(D + P)² = 0`, then `(P - D*)² = 0`, then `((D + P*) + (P - D*))² = 0`.
  have anticomm : D * P = -(P * D) := by
    linear_combination (norm := noncomm_ring [one_smul, zero_smul])
      square 1 1 0 - square 1 0 0 - square 0 1 0
  have star_anticomm : star D * P = -(P * star D) := by
    linear_combination (norm := noncomm_ring [one_smul, zero_smul, star_mul, star_zero])
      square 0 1 0 - square 0 1 1 + congr(star $(twistedDbar_mul_self F))
  refine ⟨by simpa [sq] using square 0 1 0, ?laplacian_eq, anticomm, star_anticomm⟩
  linear_combination (norm := noncomm_ring [one_smul, zero_smul, star_mul, star_neg])
    square 1 1 1 - square 1 0 1 - square 0 1 1 - anticomm + congr(star $anticomm)

/-- Adding a polynomial `ξ` to `F` adds to `D` the commutator of `P` with multiplication by `ξ`. -/
theorem twistedDbar_add :
    twistedDbar (F + ξ) = twistedDbar F + ⁅twistedDel F, 𝑚 (polynomialFun ξ)⁆ := by
  rw [twistedDbar, twistedDbar, twistedDel, lie_wedge_dotProduct, ← dotProduct_add]
  congr with (_ | _) : 1 <;> simp

/-- Multiplication by a complex polynomial commutes with `D`. -/
theorem commute_twistedDbar_mul : Commute (twistedDbar F) (mul (polynomialFun ξ)) := by
  rw [commute_iff_lie_eq, twistedDbar, lie_wedge_dotProduct]
  simp [dotProduct]

/-- Multiplication by the conjugate of a complex polynomial commutes with `P`. -/
theorem commute_twistedDel_star_mul : Commute (twistedDel F) (star (mul (polynomialFun ξ))) := by
  rw [commute_iff_lie_eq, twistedDel, ← map_star, lie_wedge_dotProduct]
  simp [dotProduct]

end SchwartzForm

end LandauGinzburg
