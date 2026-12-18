import Lib.Theta.LineBundle.Schwarz
import Lib.Theta.SiegelSpace.Bergman
import Lib.Theta.Estimates.Size

/-!
# Wronskians of theta functions

This file shows that the theta functions of an even level `M` immerse a complex torus in projective
space, with an explicit bound at one point. Let `τ` be a point of Siegel space of genus `g`,
`Y = Im τ`, and `Θ_a` the unitary theta function with characteristic `a / M`, a function of the real
coordinates of the torus. The Wronskians are the one-forms `Θ_a dΘ_b - Θ_b dΘ_a`. They are complex
linear, and their coefficients are the columns of the matrix `wronskian`.

The main result is that the Wronskians span the cotangent space at every point, so that the `Θ_a`
separate tangent vectors (`eq_zero_of_vecMul_wronskian`). At some point they are large in every
direction (`exists_norm_le_norm_wedge_fderiv`, for any family of theta functions), by a comparison
of Levi forms where the periodic norm of the vector `(Θ_a)` is least; Riemann's relation expresses
the Wronskians at one point by those at another. The file also deduces the transformation law of the
Wronskians at the origin from an assumed law of the theta functions (`vecMul_wronskian_eq`). It is
used for the projective images of the torus and of Siegel space (`Lib.Theta.LineBundle.Image`,
`Lib.Theta.NullCone.Immersion`).

Reference: Mumford, *Abelian Varieties*, 1970, §§2–3; David and Philippon, *Minorations des hauteurs
normalisées des sous-variétés de variétés abéliennes II*, 2002, Prop. 4.1; Igusa, Amer. J. Math.
102, 1980.
-/

open Complex hiding normSq
open Heisenberg Matrix SeveralVariables
open scoped Real

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M N : ℕ}

namespace SiegelSpace

variable (τ : SiegelSpace ι)

/-! ### Wronskians -/

/-- The matrix of the Wronskians at `x` of the unitary theta functions of level `M`. Its column
`(a, b)` lists the coefficients of `dz_j` in the form `Θ_a dΘ_b - Θ_b dΘ_a` (`wedge_fderiv`), which
is `Θ_a² d(Θ_b / Θ_a)`. So only the entire factor `θ` of `Θ = θ f` is differentiated. -/
def wronskian (M : ℕ) (x : ι ⊕ ι → ℝ) : Matrix ι (ThetaChar ι M × ThetaChar ι M) ℂ :=
  of fun j ↦ wedge (τ.unitaryThetaVector M x) fun c ↦
    τ.unitaryFactor x * fderiv ℂ (τ.theta c.toReal) (τ.periodMap x) (Pi.single j 1)

/-- The `g × g` minors of the Wronskians at the origin, indexed by `g` pairs of characteristics.
They are Plücker coordinates of the tangent space at the origin of the image of the torus in
projective space; their weight is `2 g + 2` times that of the theta nulls. The factor `M / 2πi`
makes the Fourier coefficients of the Wronskians integral. -/
def wronskianMinor (M : ℕ) : (ι → ThetaChar ι M × ThetaChar ι M) → ℂ :=
  ((M / (2 * π * I) : ℂ) • τ.wronskian M 0).maximalMinor

/-- The Wronskians of level `N` are among those of every multiple `M` of `N`. -/
theorem wronskian_raiseLevel [NeZero M] (dvd : N ∣ M) (x j) (a b : ThetaChar ι N) :
    τ.wronskian M x j (a.raiseLevel M, b.raiseLevel M) = τ.wronskian N x j (a, b) := by
  simp [wronskian, wedge_apply, unitaryThetaVector, ThetaChar.toReal_raiseLevel dvd]

/-- Paired with a complex vector `v`, the Wronskians are `f² (θ_a ∂θ_b - θ_b ∂θ_a)`, where
`Θ = θ f` with entire functions `θ`, and `∂` is the derivative along `v`. -/
theorem vecMul_wronskian (x : ι ⊕ ι → ℝ) (v : ι → ℂ) : v ᵥ* τ.wronskian M x =
    wedge (τ.unitaryThetaVector M x) fun c ↦
      τ.unitaryFactor x * fderiv ℂ (τ.theta c.toReal) (τ.periodMap x) v := by
  ext p
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp [wronskian, wedge_apply, vecMul, dotProduct, Finset.mul_sum, mul_sub, mul_left_comm]

/-- Let the path `θ t = a t • Θ(x + t y)` have the velocity `θ'` at `t = 0`. Whatever the factor
`a`, the numbers `Θ_b(x) θ'_c - Θ_c(x) θ'_b` (`Matrix.wedge`) are `a(0)` times the Wronskians at `x`
paired with the complex coordinates of `y`. Here `Θ` is the vector of unitary theta functions. -/
theorem wedge_velocity {x y : ι ⊕ ι → ℝ} {a : ℝ → ℂ} {θ : ℝ → ThetaChar ι M → ℂ} {θ'}
    (along : ∀ t, θ t = a t • τ.unitaryThetaVector M (x + t • y))
    (velocity : HasDerivAt θ θ' 0) :
    wedge (τ.unitaryThetaVector M x) θ' = a 0 • τ.periodMap y ᵥ* τ.wronskian M x := by
  -- The path is a multiple of the vector `ϑ` of entire theta functions too, so `θ_b ϑ_c = θ_c ϑ_b`.
  -- Differentiate this, and multiply by the Gaussian factor.
  let ϑ (t : ℝ) (c : ThetaChar ι M) := τ.theta c.toReal (τ.periodMap (x + t • y))
  let ϑ' (c : ThetaChar ι M) := fderiv ℂ (τ.theta c.toReal) (τ.periodMap x) (τ.periodMap y)
  have entire (c) : HasDerivAt (ϑ · c) (ϑ' c) 0 := by
    simpa [ϑ] using!
      ((τ.differentiable_theta _ _).hasFDerivAt.restrictScalars ℝ).hasLineDerivAt (τ.periodMap y)
  have minors (b c) : (fun t ↦ θ t c * ϑ t b) = fun t ↦ θ t b * ϑ t c := by
    simp [along, ϑ, unitaryThetaVector, unitaryTheta, mul_assoc, mul_comm, mul_left_comm]
  rw [vecMul_wronskian]
  rw [hasDerivAt_pi] at velocity
  ext ⟨b, c⟩
  have leibniz : θ' c * ϑ 0 b + θ 0 c * ϑ' b = θ' b * ϑ 0 c + θ 0 b * ϑ' c :=
    ((velocity c).fun_mul (entire b)).unique
      (by simpa only [minors] using (velocity b).fun_mul (entire c))
  simp only [wedge_apply, along, ϑ, unitaryThetaVector, unitaryTheta, Pi.smul_apply, smul_eq_mul,
    zero_smul, add_zero] at leibniz ⊢
  linear_combination τ.unitaryFactor x * leibniz

variable [NeZero M]

/-- The theta functions of level `M` form a real analytic map. -/
theorem analyticAt_unitaryThetaVector (x) : AnalyticAt ℝ (τ.unitaryThetaVector M) x :=
  .pi fun _ ↦ τ.analyticAt_unitaryTheta _ x

/-- The Wronskians at `x`, paired with the complex coordinates of `y`, are the values on `y` of the
forms `Θ_a dΘ_b - Θ_b dΘ_a`. -/
theorem wedge_fderiv (x y : ι ⊕ ι → ℝ) :
    wedge (τ.unitaryThetaVector M x) (fderiv ℝ (τ.unitaryThetaVector M) x y) =
      τ.periodMap y ᵥ* τ.wronskian M x := by
  have line := (τ.analyticAt_unitaryThetaVector (M := M) x).differentiableAt.hasFDerivAt
    |>.hasLineDerivAt y
  simpa using τ.wedge_velocity (a := 1) (by simp) line

omit [DecidableEq ι] in
/-- By the product rule, the derivative of `Θ_a(x + t y) Θ_b(x - t y)` at `t = 0` is minus the value
on `y` of the form `Θ_a dΘ_b - Θ_b dΘ_a` at `x`, for any differentiable family `Θ`. -/
theorem _root_.DifferentiableAt.hasDerivAt_add_mul_sub {κ : Type} [Fintype κ]
    {Θ : (ι ⊕ ι → ℝ) → κ → ℂ} {x} (smooth : DifferentiableAt ℝ Θ x) (y a b) :
    HasDerivAt (fun t : ℝ ↦ Θ (x + t • y) a * Θ (x - t • y) b)
      (-wedge (Θ x) (fderiv ℝ Θ x y) (a, b)) 0 := by
  have line (c y) : HasDerivAt (fun t : ℝ ↦ Θ (x + t • y) c) (fderiv ℝ Θ x y c) 0 :=
    hasDerivAt_pi.1 (smooth.hasFDerivAt.hasLineDerivAt y) c
  simpa [wedge_apply, sub_eq_add_neg, mul_comm] using (line a y).fun_mul (line b (-y))

/-- The derivative of `Θ_a(x + t y) Θ_b(x - t y)` at `t = 0` is minus the Wronskian at `x`
paired with the complex coordinates of `y`. -/
theorem hasDerivAt_add_mul_sub (x y : ι ⊕ ι → ℝ) (a b : ThetaChar ι M) : HasDerivAt
    (fun t : ℝ ↦ τ.unitaryThetaVector M (x + t • y) a * τ.unitaryThetaVector M (x - t • y) b)
      (-(τ.periodMap y ᵥ* τ.wronskian M x) (a, b)) 0 := by
  rw [← wedge_fderiv]
  exact (τ.analyticAt_unitaryThetaVector x).differentiableAt.hasDerivAt_add_mul_sub y a b

section Transformation

variable {τ} {γ : symplecticGroup ι ℤ} {φ : ThetaChar ι M → ThetaChar ι M} {α : ThetaChar ι M → ℂ}
  (law : ∀ c y,
    τ.unitaryThetaVector M y c = α c * (γ • τ).unitaryThetaVector M (γ.1.map (↑) *ᵥ y) (φ c))
include law

/-- **The transformation law** of the Wronskians `W` at the origin. Let each theta function `Θ_c` of
`τ` be `α_c` times the pull-back under `γ` of the function `Θ_{φ c}` of `γ τ`. Then
`W_τ(a, b) = α_a α_b Rᵀ W_{γ τ}(φ a, φ b)`, where `R` is the tangent map of `γ`. Both sides are
paired with a vector `v`. -/
theorem vecMul_wronskian_eq (v a b) : (v ᵥ* τ.wronskian M 0) (a, b) = α a * α b *
    (v ᵥ* ((τ.tangentMap γ)ᵀ * (γ • τ).wronskian M 0)) (φ a, φ b) := by
  -- Let `v` have the real coordinates `y`; then `R v` has the real coordinates `y' = γ y`.
  obtain ⟨y, rfl⟩ := τ.periodMap.surjective v
  let y' := γ.1.map (↑) *ᵥ y
  have image : τ.tangentMap γ *ᵥ τ.periodMap y = (γ • τ).periodMap y' :=
    (τ.periodMap_smul γ y).symm
  rw [← vecMul_vecMul, vecMul_transpose, image]
  -- Differentiate at `t = 0` the law for a product at the points `± t y`.
  let Θ := τ.unitaryThetaVector M
  let Θ' := (γ • τ).unitaryThetaVector M
  have product (t : ℝ) : Θ (0 + t • y) a * Θ (0 - t • y) b =
      α a * α b * (Θ' (0 + t • y') (φ a) * Θ' (0 - t • y') (φ b)) := by
    simp [Θ, Θ', law, y', mulVec_smul, mulVec_neg, mul_mul_mul_comm]
  have left := τ.hasDerivAt_add_mul_sub 0 y a b
  have right := ((γ • τ).hasDerivAt_add_mul_sub 0 y' (φ a) (φ b)).const_mul (α a * α b)
  rw [funext product] at left
  linear_combination -left.unique right

/-- The transformation law of the minors of the Wronskians, under the hypothesis of
`vecMul_wronskian_eq`. -/
theorem wronskianMinor_eq (E) : τ.wronskianMinor M E = (∏ j, α (E j).1 * α (E j).2) *
    ((τ.tangentMap γ).det * (γ • τ).wronskianMinor M fun j ↦ (E j).map φ φ) := by
  -- Column `j` of `W_τ` is `α α` times the column `φ (E j)` of `Rᵀ W_{γ τ}`; take determinants.
  let W (τ : SiegelSpace ι) := (M / (2 * π * I) : ℂ) • τ.wronskian M 0
  have column (i a b) : W τ i (a, b) =
      α a * α b * ((τ.tangentMap γ)ᵀ * W (γ • τ)) i (φ a, φ b) := by
    simpa [W, mul_left_comm] using!
      congr(M / (2 * π * I) * $(vecMul_wronskian_eq law (Pi.single i 1) a b))
  unfold wronskianMinor maximalMinor
  rw [← det_transpose (τ.tangentMap γ), ← det_mul, ← det_mul_row]
  exact congrArg det (ext fun i j ↦ column i _ _)

end Transformation

/-- **Riemann's relation for Wronskians** expresses those at `z` by those at `w`. Let `M` be even,
and let the classes modulo `2` of `c₀, …, c₃` add up to zero. Then `2^g Θ_{c₀}(s + w) Θ_{c₁}(s - w)`
times the Wronskian of `c₂, c₃` at `z` is a sum of `4^g` terms, each a root of unity times a product
`Θ(s + z) Θ(s - z)` times a Wronskian at `w`. The roots of unity and the characteristics in the sum
do not depend on the points. -/
theorem riemann_relation_wronskian (even : Even M) {c : Fin 4 → ThetaChar ι M}
    (hc : ∑ i, (c i).parity = 0) :
    ∃ (k : ThetaChar ι 2 → ℕ) (e : ThetaChar ι 2 → Fin 4 → ThetaChar ι M),
      ∀ s w z v, letI Θ := τ.unitaryThetaVector M
        2 ^ Fintype.card ι * (Θ (s + w) (c 0) * Θ (s - w) (c 1)) *
          (v ᵥ* τ.wronskian M z) (c 2, c 3) =
        ∑ η, thetaRootOfUnity M ^ k η * (Θ (s + z) (e η 0) * Θ (s - z) (e η 1)) *
          (v ᵥ* τ.wronskian M w) (e η 2, e η 3) := by
  -- Differentiate the relation at `(s + w, s - w, z + u, z - u)` along `u = t y`.
  obtain ⟨k, e, riemann⟩ := exists_prod_unitaryThetaVector_eq_sum even hc
  refine ⟨k, e, fun s w z ↦ τ.periodMap.surjective.forall.2 fun y ↦ ?_⟩
  set Θ := τ.unitaryThetaVector M
  let a := 2 ^ Fintype.card ι * (Θ (s + w) (c 0) * Θ (s - w) (c 1))
  let A (η) := thetaRootOfUnity M ^ k η * (Θ (s + z) (e η 0) * Θ (s - z) (e η 1))
  have relation (u) : a * (Θ (z + u) (c 2) * Θ (z - u) (c 3)) =
      ∑ η, A η * (Θ (w + u) (e η 2) * Θ (w - u) (e η 3)) := by
    simpa [Fin.prod_univ_four, a, A, mul_assoc] using riemann τ s w z u
  have left := (τ.hasDerivAt_add_mul_sub z y (c 2) (c 3)).const_mul a
  have right := HasDerivAt.fun_sum (u := .univ) fun η _ ↦
    (τ.hasDerivAt_add_mul_sub w y (e η 2) (e η 3)).const_mul (A η)
  rw [funext fun t : ℝ ↦ relation (t • y)] at left
  simpa using left.unique right

/-! ### Large Wronskians -/

/-- If the real vector `y` has the complex coordinates `z`, then its squared length `E(J_τ y, y)`
for the polarisation `E` is `|z Y^{-1/2}|²`, where `Y = Im τ`. -/
theorem bilinForm_eq_normSq (y : ι ⊕ ι → ℝ) :
    bilinForm (-J ι ℤ) (τ.complexStructure *ᵥ y) y = normSq (τ.periodMap y ᵥ* τ.sqrtIm⁻¹) := by
  -- The matrix `Y` takes the first half of a real vector to the imaginary part of its complex
  -- coordinates, which are `z` for `y` and `i z` for `J y`. The form is `w·z`, where `Y w = z̄`.
  -- So `√Y w = ū` for `u = z Y^{-1/2}`.
  set z := τ.periodMap y
  set u := z ᵥ* τ.sqrtIm⁻¹
  have half (x) : τ.imPart.map ofReal *ᵥ ofReal ∘ x ∘ .inl = ofReal ∘ im ∘ τ.periodMap x :=
    funext (by simp [periodMap_apply, imPart, mulVec, dotProduct])
  let w := ofReal ∘ (τ.complexStructure *ᵥ y) ∘ .inl - I • ofReal ∘ y ∘ .inl
  have conj : τ.sqrtIm *ᵥ τ.sqrtIm *ᵥ w = star z := by
    simp [w, z, sqrtIm_mul_self, mulVec_sub, mulVec_smul, half, periodMap_complexStructure_mulVec,
      funext_iff, Complex.ext_iff]
  refine ofReal_injective ?_
  calc _ = z ⬝ᵥ w := by
        rw [τ.bilinForm_neg_J_eq_periodMap, periodMap_complexStructure_mulVec]
        simp [w, z, dotProduct_comm (τ.periodMap y)]
    _ = u ⬝ᵥ τ.sqrtIm *ᵥ w := by simp [u, dotProduct_mulVec]
    _ = u ⬝ᵥ star u := by simp [u, star_vecMul, conjTranspose_nonsing_inv, ← conj]
    _ = _ := by rw [ofReal_normSq, dotProduct_comm]

/-- Let `Θ` be a differentiable family of `n` theta functions of type `D E`, where `D ≠ 0` and `E`
is the principal polarisation. At some point `x` the forms `Θ_a dΘ_b - Θ_b dΘ_a` are large in every
direction: if the real vector `y` has the complex coordinates `z`, and `w` lists the values of the
forms on `y`, then `‖z Y^{-1/2}‖ ‖Θ(x)‖² ≤ n ‖w‖` in the sup norms, where `Y = Im τ`. The proof
gives the better constant `n / √(2π D)`. -/
theorem exists_norm_le_norm_wedge_fderiv {κ : Type} [Fintype κ] {Θ : _ → κ → ℂ} {D : ℕ} [NeZero D]
    {χ : κ → _} (mem : ∀ c, (Θ · c) ∈ thetaFunctions τ.complexStructure (D • -J ι ℤ) (χ c))
    (smooth : Differentiable ℝ Θ) : ∃ x, ∀ y, ‖τ.periodMap y ᵥ* τ.sqrtIm⁻¹‖ * ‖Θ x‖ ^ 2 ≤
      Fintype.card κ * ‖wedge (Θ x) (fderiv ℝ Θ x y)‖ := by
  -- Take a minimum `x` of the periodic function `|Θ|²`, and move along `y`.
  set n := Fintype.card κ
  have periodic : TorusFourier.IsPeriodic fun x ↦ normSq (Θ x) := fun l x ↦ by
    simp only [normSq, isPeriodic_norm (mem _) l x]
  have compact := periodic.isCompact_range (continuous_normSq.comp smooth.continuous)
  obtain ⟨_, ⟨x, rfl⟩, least⟩ := compact.exists_isLeast (Set.range_nonempty _)
  refine ⟨x, fun y ↦ ?_⟩
  set u := τ.periodMap y ᵥ* τ.sqrtIm⁻¹
  set w := wedge (Θ x) (fderiv ℝ Θ x y)
  -- The products `g p = Θ(x + p) ⊗ Θ(x - p)` are sections of type `2 D E` whose norm is least at
  -- `0`. Their velocity along `y` is `-w`.
  let g (p) (c : _ × _) := Θ (x + p) c.1 * Θ (x - p) c.2
  have holomorphic (c) : IsHolomorphicSection τ.complexStructure (2 • D • -J ι ℤ) (g · c) :=
    (add_mul_sub_mem_thetaFunctions (by simp [-nsmul_eq_mul]) (mem _) (mem _) x).1
  have norm_g (p) : normSq (g p) = normSq (Θ (x + p)) * normSq (Θ (x - p)) := by
    simp [g, normSq, mul_pow, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have least_g (p) : normSq (g 0) ≤ normSq (g p) := by
    simpa [norm_g] using mul_le_mul (least ⟨_, rfl⟩) (least ⟨_, rfl⟩)
      (normSq_nonneg _) (normSq_nonneg _)
  have fast := calc 2 * π * D * (normSq u * normSq (Θ x) ^ 2)
    _ = π * bilinForm (2 • D • -J ι ℤ) (τ.complexStructure *ᵥ y) y * normSq (g 0) := by
      simp only [norm_g, map_nsmul, LinearMap.smul_apply, bilinForm_eq_normSq, add_zero, sub_zero]
      ring
    _ ≤ normSq (-w) := mul_normSq_le_normSq_velocity holomorphic least_g
      fun c ↦ (smooth x).hasDerivAt_add_mul_sub y c.1 c.2
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (‖u‖ * ‖Θ x‖ ^ 2) ^ 2
    _ ≤ 2 * π * D * (normSq u * normSq (Θ x) ^ 2) := by
      grw [← norm_sq_le_normSq, ← norm_sq_le_normSq, ← Real.two_le_pi, ← mul_pow,
        ← Nat.one_le_cast.2 (NeZero.one_le (n := D))]
      linarith [sq_nonneg (‖u‖ * ‖Θ x‖ ^ 2)]
    _ ≤ normSq (-w) := fast
    _ ≤ (n * ‖w‖) ^ 2 := by
      grw [normSq_le_card_mul, Fintype.card_prod, Nat.cast_mul, mul_pow, sq (n : ℝ), norm_neg]

variable (M) in
/-- There is a point `x` at which the matrix `W` of the Wronskians of level `M` is large in every
direction: `‖z Y^{-1/2}‖ ‖Θ(x)‖² ≤ M^{2g} ‖z W‖` for all vectors `z`. -/
theorem exists_norm_le_norm_vecMul_wronskian : ∃ x, ∀ z : ι → ℂ,
    ‖z ᵥ* τ.sqrtIm⁻¹‖ * ‖τ.unitaryThetaVector M x‖ ^ 2 ≤
      Fintype.card (ThetaChar ι M) * ‖z ᵥ* τ.wronskian M x‖ := by
  simpa only [τ.periodMap.surjective.forall, wedge_fderiv] using
    τ.exists_norm_le_norm_wedge_fderiv (Θ := τ.unitaryThetaVector M) (D := 1)
      (fun _ ↦ by simpa only [one_smul] using! τ.unitaryTheta_mem_thetaFunctions _)
      fun x ↦ (τ.analyticAt_unitaryThetaVector x).differentiableAt

/-! ### Separation of tangent vectors -/

variable (even : Even M)
include even

/-- The Wronskians of an even level span the cotangent space at every point: a vector that pairs to
zero with all of them is zero. -/
theorem eq_zero_of_vecMul_wronskian {x v} (zero : v ᵥ* τ.wronskian M x = 0) : v = 0 := by
  -- Riemann's relation for `(a, b, a, b)` gives the Wronskians at a point `w` where they are large
  -- in terms of those at `x`.
  obtain ⟨w, large⟩ := τ.exists_norm_le_norm_vecMul_wronskian M
  set Θ := τ.unitaryThetaVector M
  have vanishes : v ᵥ* τ.wronskian M w = 0 := funext fun (a, b) ↦ by
    obtain ⟨s, ha, hb⟩ : ∃ s, Θ (s + x) a ≠ 0 ∧ Θ (s - x) b ≠ 0 :=
      τ.exists_unitaryTheta_add_ne_zero _ _ x
    obtain ⟨k, e, relation⟩ := τ.riemann_relation_wronskian even (c := ![a, b, a, b]) <| by
      simpa [Fin.sum_univ_four, add_assoc] using ZModModule.add_self (a.parity + b.parity)
    have product : 2 ^ Fintype.card ι * (Θ (s + x) a * Θ (s - x) b) *
        (v ᵥ* τ.wronskian M w) (a, b) = 0 := (relation s x w v).trans (by simp [zero])
    simpa [ha, hb] using product
  -- So `v` has length zero.
  have short : ‖v ᵥ* τ.sqrtIm⁻¹‖ * ‖Θ w‖ ^ 2 ≤ 0 := by simpa [vanishes] using large v
  refine vecMul_injective_of_invertible τ.sqrtIm⁻¹ ?_
  simpa [mul_nonpos_iff, Θ, τ.unitaryThetaVector_ne_zero even] using short

/-- **The theta functions of an even level separate tangent vectors**: if the velocity at `t = 0` of
a path `θ t = a t • Θ(x + t y)` is proportional to its value, and `a 0 ≠ 0`, then `y = 0`. -/
theorem eq_zero_of_hasDerivAt_smul {x y : ι ⊕ ι → ℝ} {a : ℝ → ℂ} {θ : ℝ → ThetaChar ι M → ℂ} {θ'}
    (along : ∀ t, θ t = a t • τ.unitaryThetaVector M (x + t • y)) (ne : a 0 ≠ 0)
    (velocity : HasDerivAt θ θ' 0) (radial : θ' ∈ ℂ ∙ θ 0) : y = 0 := by
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 radial
  have zero : a 0 • τ.periodMap y ᵥ* τ.wronskian M x = 0 := by
    rw [← τ.wedge_velocity along velocity]
    simp [along]
  exact τ.periodMap.map_eq_zero_iff.1
    (τ.eq_zero_of_vecMul_wronskian even (by simpa [ne] using zero))

/-- For an even level the rows of the matrix of the Wronskians are linearly independent. -/
theorem linearIndependent_wronskian (x) : LinearIndependent ℂ (τ.wronskian M x).row :=
  vecMul_injective_iff.1 <| (injective_iff_map_eq_zero (vecMulLinear _)).2 fun _ ↦
    τ.eq_zero_of_vecMul_wronskian even

/-- The minors of the Wronskians of an even level do not all vanish. -/
theorem wronskianMinor_ne_zero : τ.wronskianMinor M ≠ 0 :=
  maximalMinor_ne_zero_iff.2 <| (τ.linearIndependent_wronskian even 0).units_smul fun _ ↦
    .mk0 (M / (2 * π * I)) (by simp [NeZero.ne])

end SiegelSpace

end
