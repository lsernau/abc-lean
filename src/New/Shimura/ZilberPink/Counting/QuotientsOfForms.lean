import Lib.Automorphic.Series.Bracket
import Lib.Khovanskii.Algebraic
import New.Shimura.ZilberPink.Counting.CuspParameter

/-!
# Quotients of automorphic forms near a cusp

On a modular curve all modular functions are algebraic over `j`, and `τ` is a ratio of periods,
which solve a linear differential equation in `j`. This file proves the analogue near a cusp of a
Shimura variety `Γ \ X` that has a cusp chart, as it does at a deep level;
`CuspChart.isTameOn_automorphicForms` deduces a Bézout bound. Let `A` be a cusp chart (`CuspChart`
in `MovingChart`, with the case of the upper half plane). It gives the point `A.point e` with
parameters `e = (t, w)`, the `m` *depths*, like `Im τ`, and the *ratios* `w_i = T_i / T₀`, like `j`.
The *moving form* `(F, T)` has weight `k` and is a polynomial in the `exp (t_j / K)` (`movingForm`).
The `T_i` are scalar forms, and `γ ∈ Γ` also acts on the columns of the matrix `F`, which are
vectors of `𝔤_ℂ`. The *frame* `G = F / T₀` replaces the period matrix.

Give the quotient `h / T₀ ^ d` (`quotient`), for a form `h` of weight `k d`, the degree `d`, and the
monomials a bounded degree. A family becomes a Khovanskii chain, once denominators are inverted, if
the coordinates and the derivatives of its members are rational in it and its polynomials are as few
as in the number of variables. The first result gives the derivatives and the third the number of
polynomials; the second is the system that `G` solves. Let `B` be the Killing form.
* Differentiation raises the degree by a constant, up to a denominator that is a power of the
  Wronskian of the `T_i` (`isPolyIn_denominator_smul_fderiv_quotient`), by Cramer's rule.
* `G⁻¹ dG = (Gᵀ B G)⁻¹ Gᵀ B dG` is rational in the quotients and monomials
  (`isPolyIn_denominator_smul_connection`). For `γ` keeps `B`, so the entries of `Fᵀ B F` and its
  like are scalar forms.
* If the forms of weight `j` have dimension `O(j ^ dim X)`, as for an arithmetic group
  (`rank_formSpace_le`), the polynomials of degree `d` in all quotients and their conjugates span a
  space of dimension `O(d ^ (m + 2 dim X))` (`rank_polySpace_quotientFamily_le`).
-/

open Complex Derivation Khovanskii Matrix Module SeveralVariables Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace HermitianDatum.CuspChart

open vectorValuedForms

variable {n m k K d' : ℕ} [NeZero K] {D : HermitianDatum n}
  {Γ : Subgroup D.aut} (A : D.CuspChart Γ m k K)

local notation "𝐜" => fixedChart D

variable (d : ℕ) (e : (Fin m → ℂ) × (Fin D.dim → ℂ))

/-- The scalar forms `T₀, T₁, …` of the moving form at the depths `t`. They are homogeneous
coordinates near the point `(t, w)`, where `T_i / T₀ = w_i`. Below, `matrix f` is the matrix `F` of
a form `f = (F, T)`, and `entry l f` is the function `l ∘ f` for a linear form `l` on pairs. -/
abbrev coordForms (t : Fin m → ℂ) := scalarForm (movingForm A.forms t)

/-- The covariant derivative `∇_i h = W ^ k ∂h / ∂T_i` of a form `h` of weight `k d`, regarded
locally as a homogeneous function of degree `d` in the `T_i` at the depths `t`; here `W` is their
Wronskian. -/
abbrev covariantDeriv (t : Fin m → ℂ) := Derivation.covariantDeriv k 𝐜.derivation (A.coordForms t) d

/-- The value of `h / T₀ ^ d` at the point with the parameters `e = (t, w)`, where `T₀` is the form
for the depths `t` of `e`. For a form `h` of weight `k d` and fixed `t` it is a quotient of weight
zero. As `e` varies, both the point and `T₀` move; no fixed form would stay away from zero, with the
others near given values, at all depths. -/
def quotient : D.holomorphic →ₗ[ℂ] ℂ :=
  ((A.coordForms e.1 0).1 (A.point e))⁻¹ ^ d • (evalAtPoint (A.point e)).toLinearMap

/-- The `k`-th power of the Wronskian `W` of the `T_i`, divided by the power of `T₀` of the same
weight: `W` has the weight `1 + (dim X + 1) k` and `T₀` the weight `k`, so the exponent is
`1 + (dim X + 1) k`. It is the denominator in the derivatives of quotients of forms. -/
def denominator : ℂ := A.quotient (1 + (D.dim + 1) * k) e (D.wronskianPow k (A.coordForms e.1))

/-- The logarithmic derivative `Ω = G⁻¹ dG` of the frame in the coordinates `(t, w)`. -/
def connection := (A.frame e)⁻¹ • fderiv ℝ A.frame e

/-! ### Derivatives at a point -/

section Point

variable {d e} (he : e ∈ cuspDomain) (h h' : D.holomorphic)
include he

/-- The frame is invertible, as `C` is near `1` and the translation is unipotent. -/
theorem isUnit_frame : IsUnit (A.frame e) :=
  (AddChar.val_isUnit ..).mul <| isUnit_of_norm_sub_one_le <|
    (A.boundedHolomorphicOnBall.2 _ he).trans (by norm_num)

/-- The matrix `Gᵀ B G` of the Killing form `B` in the frame `G` is invertible. -/
theorem isUnit_det_killing_frame : IsUnit ((A.frame e)ᵀ * D.killing ℂ * A.frame e).det :=
  (isUnit_iff_isUnit_det _).1 <| (((isUnit_transpose _).2 (A.isUnit_frame he)).mul
    (D.isKilling.isUnit_killing ℂ)).mul (A.isUnit_frame he)

/-- The frame solves `dG = G Ω`. -/
theorem frame_mul_connection (υ) : A.frame e * A.connection e υ = fderiv ℝ A.frame e υ :=
  mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (A.isUnit_frame he))

/-- The frame `G = exp (N t) C` is differentiable in the depths `t` and ratios `w`. Here `N = A.log`
and `C = C (q, w)` with `q_j = exp (-t_j) / 8` (`cuspArg`). In the direction of `t_j` the equation
`dG = G Ω` for the `connection` `Ω` says that `N_j C = C Ω + q_j ∂C / ∂q_j`. -/
theorem differentiableAt_frame_and_log_mul_eq : DifferentiableAt ℝ A.frame e ∧
    ∀ j, A.log (Pi.single j 1) * A.boundedFactor (cuspArg e) =
      A.boundedFactor (cuspArg e) * A.connection e (Pi.single j 1, 0) +
        fderiv ℂ A.boundedFactor (cuspArg e) (exp (-e.1 j) • (Pi.single j 8⁻¹, 0)) := by
  -- Apply the product rule to `G = g C`, where `dg = g N` for the translation `g`, and cancel `g`.
  obtain ⟨arg, speed⟩ := differentiableAt_cuspArg_and_fderiv_eq e
  set C := A.boundedFactor (cuspArg e)
  set C' := fderiv ℂ A.boundedFactor (cuspArg e)
  have factor : HasFDerivAt A.boundedFactor C' (cuspArg e) := by
    simpa [fderiv_sub_const] using!
      A.boundedHolomorphicOnBall.1.hasFDerivAt (Metric.isOpen_ball.mem_nhds he)
  let g := A.translation e.1
  have product : HasFDerivAt (𝕜 := ℝ) A.frame _ e :=
    (((A.isUnipotentExp.hasFDerivAt _).comp e hasFDerivAt_fst).fun_mul'
      (factor.comp e arg.hasFDerivAt)).restrictScalars ℝ
  have unit : IsUnit g := AddChar.val_isUnit ..
  have system (υ) : C * A.connection e υ = C' (fderiv ℂ cuspArg e υ) + A.log υ.1 * C :=
    unit.mul_left_cancel <|
      calc g * (C * A.connection e υ) = fderiv ℝ A.frame e υ := by
            rw [← A.frame_mul_connection he, ← mul_assoc, frame]
        _ = g * C' (fderiv ℂ cuspArg e υ) + g * A.log υ.1 * C := congr($product.fderiv υ)
        _ = _ := by rw [mul_add, mul_assoc]
  -- The depth `t_j` moves `q_j` with the velocity `-q_j`.
  refine ⟨product.differentiableAt, fun j ↦ ?_⟩
  rw [system, speed, map_neg]
  abel

omit he in
theorem quotient_eq :
    A.quotient d e h = ((A.coordForms e.1 0).1 (A.point e))⁻¹ ^ d * h.1 (A.point e) := rfl

omit he in
/-- The quotients of the entries of a matrix are its values, scaled by `T₀ ^ (-d)`. -/
theorem map_quotient {α β} (M : Matrix α β D.holomorphic) : M.map (A.quotient d e) =
    ((A.coordForms e.1 0).1 (A.point e))⁻¹ ^ d • M.map (evalAtPoint (A.point e)).toRingHom := rfl

omit he in
/-- Quotients multiply, and their degrees add. -/
theorem quotient_mul : A.quotient (d + d') e (h * h') = A.quotient d e h * A.quotient d' e h' := by
  simp [A.quotient_eq]
  ring

/-- The moving form divided by `T₀` is the pair of the frame and `(1, w)`. -/
theorem quotient_entry (l) :
    A.quotient 1 e (entry l (movingForm A.forms e.1)) = l (A.frame e, 1, e.2) := by
  obtain ⟨μ, eq : μ • _ = (A.frame e, 1, e.2)⟩ := A.exists_smul_apply_point_eq he
  have first : μ * (A.coordForms e.1 0).1 (A.point e) = 1 := congrArg (·.snd.fst) eq
  simp [A.quotient_eq, ← eq, eq_inv_of_mul_eq_one_left first]

/-- The entries of the frame are those of the matrix `F` of the moving form, divided by `T₀`. -/
theorem frame_eq : A.frame e = (matrix (movingForm A.forms e.1)).map (A.quotient 1 e) :=
  Matrix.ext fun _ _ ↦ (A.quotient_entry he (entryLinearMap ℂ ℂ _ _ ∘ₗ .fst ..)).symm

/-- The form `T₀` for the depths of `e` is not zero at the point with the parameters `e`. -/
theorem coordForms_ne_zero : (A.coordForms e.1 0).1 (A.point e) ≠ 0 := fun zero ↦ by
  simpa [A.quotient_eq, zero, -entry_apply] using! A.quotient_entry he (.fst .. ∘ₗ .snd ..)

/-- There are linear forms `ν₀, ν₁, …` (not the vector `A.ν`) such that, for all degrees `d` and all
`h`, the derivative of `h / T₀ ^ d` at `e` is `(d · h · ν₀ + ∑ ∂_p h · ν_p) / T₀ ^ d`, where `d · h`
is the degree times `h`. The list `(d · h, ∂₁ h, …)` is the `firstJet` of `h`, with derivatives
taken in the Harish-Chandra chart `𝐜` (`fixedChart`). -/
theorem exists_hasFDerivAt_quotient_firstJet : ∃ ν : Fin (D.dim + 1) → _ →L[ℝ] ℂ, ∀ d h,
    HasFDerivAt (A.quotient d · h) (∑ p, A.quotient d e (firstJet 𝐜.derivation d h p) • ν p) e := by
  -- Let `z` be the coordinate of the point `y` and `μ` the value of `T₀`. Take
  -- `ν = (-dμ / μ, dz)`.
  obtain ⟨z', hz⟩ : DifferentiableAt ℝ (fun e ↦ 𝐜.coord (A.point e)) e :=
    (𝐜.analyticOnNhd_coord _ (A.point e).2).differentiableAt.comp e
      (A.isHolomorphicMap_point.analyticOnNhd e he).differentiableAt
  let y := A.point e
  have chain_rule (h : D.holomorphic) : HasFDerivAt (fun e ↦ h.1 (A.point e))
      (∑ p, (𝐜.derivation p h).1 y • .proj p ∘L z') e := by
    obtain ⟨f, hf, eq⟩ := exists_isHolomorphic_apply_eq h
    simpa only [𝐜.derivation_apply_eq_partialDeriv eq, Function.comp_def, eq] using
      𝐜.hasFDerivAt_comp hf (.of_forall fun e ↦ (A.point e).2) hz
  let μ (e) := (evalAtPoint (A.point e)).toLinearMap (A.coordForms e.1 0)
  have μ_ne : μ e ≠ 0 := A.coordForms_ne_zero he
  obtain ⟨μ', hμ⟩ : DifferentiableAt ℝ μ e := by
    simp only [μ, coordForms, movingForm, map_sum, _root_.map_smul]
    exact .fun_sum fun b _ ↦ .fun_smul (.restrictScalars ℝ (𝕜' := ℂ) (by fun_prop))
      (chain_rule (scalarForm (A.forms b) 0)).differentiableAt
  let ν₀ := -(μ e)⁻¹ • μ'
  have power (d : ℕ) : HasFDerivAt (fun e ↦ (μ e)⁻¹ ^ d) ((d * (μ e)⁻¹ ^ d) • ν₀) e := by
    simpa [ν₀, smul_smul, zpow_sub_one₀ μ_ne, mul_assoc, Function.comp_def] using
      (hasDerivAt_zpow (-d) _ (.inl μ_ne)).comp_hasFDerivAt e hμ
  refine ⟨vecCons ν₀ (.proj · ∘L z'), fun d h ↦ ?_⟩
  -- The two terms of the product rule give the terms with `∂_p h` and the term with `d · h`.
  have leibniz : HasFDerivAt (A.quotient d · h)
      ((μ e)⁻¹ ^ d • ∑ p, (𝐜.derivation p h).1 y • .proj p ∘L z' +
        h.1 y • (d * (μ e)⁻¹ ^ d) • ν₀) e :=
    (power d).mul (chain_rule h)
  refine leibniz.congr_fderiv (DFunLike.ext _ _ fun _ ↦ ?_)
  simp [A.quotient_eq, μ, y, Fin.sum_univ_succ, Finset.mul_sum, mul_assoc]
  ring

theorem differentiableAt_quotient : DifferentiableAt ℝ (A.quotient d · h) e :=
  ((A.exists_hasFDerivAt_quotient_firstJet he).choose_spec d h).differentiableAt

/-- The product rule for the identity `(F, T) / T₀ = (G, (1, w))` (`quotient_entry`), where `G` is
the matrix `A.frame`. Let `f = (F, T)` be the sum of the vector-valued forms of the chart times
their monomials `exp (ℓ_b t)` at the depths of `e = (t, w)` (`movingForm`, `logMonomial`), and `l` a
linear form on its values. Then `d(l f / T₀) = l (dG, (0, dw)) - l f' / T₀` at `e`, where on the
left the point and `T₀` vary and `f` does not. Here `f'` is the derivative of `f` in the direction
`τ` of the depths: each term is multiplied by `ℓ_b τ`. -/
theorem fderiv_quotient_entry (l υ) :
    fderiv ℝ (A.quotient 1 · (entry l (movingForm A.forms e.1))) e υ =
      l (fderiv ℝ A.frame e υ, 0, υ.2) -
        A.quotient 1 e (entry l (movingForm (fun b ↦ logMonomial b υ.1 • A.forms b) e.1)) := by
  -- Let `p b = exp (ℓ b)` be the monomials of the moving form and `v b` the quotients of its
  -- coefficients. On the domain of the chart `∑ p b • v b` is the coordinate `l` of `(G, (1, w))`.
  let v (b e) := A.quotient 1 e (entry l (A.forms b))
  let ℓ (b : Fin m → ZMod K) := (logMonomial b ∘L .fst ℂ _ (Fin D.dim → ℂ)).restrictScalars ℝ
  let p (b e) := exp (ℓ b e)
  have expand (e) (u : _ → ℂ) :
      A.quotient 1 e (entry l (∑ b, u b • A.forms b)) = ∑ b, u b • v b e := by simp [v]
  have hv (b) : HasFDerivAt (v b) (fderiv ℝ (v b) e) e :=
    (A.differentiableAt_quotient he _).hasFDerivAt
  have hp (b) : HasFDerivAt (p b) (p b e • ℓ b) e := (ℓ b).hasFDerivAt.cexp
  obtain ⟨L, hL, L_eq⟩ : ∃ L : _ →L[ℝ] ℂ, HasFDerivAt (fun e ↦ l (A.frame e, 1, e.2)) L e ∧
      L υ = l (fderiv ℝ A.frame e υ, 0, υ.2) :=
    ⟨_, (l.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp e
      ((A.differentiableAt_frame_and_log_mul_eq he).1.hasFDerivAt.prodMk
        ((hasFDerivAt_const (1 : ℂ) _).prodMk hasFDerivAt_snd)), rfl⟩
  have agree : (fun y ↦ l (A.frame y, 1, y.2)) =ᶠ[nhds e] fun y ↦ ∑ b, p b y • v b y :=
    (isOpen_cuspDomain.eventually_mem he).mono fun y hy ↦
      (A.quotient_entry hy l).symm.trans (expand ..)
  -- The product rule has two terms; in the first the coefficients are held fixed.
  have leibniz : L = ∑ b, (p b e • fderiv ℝ (v b) e + (p b e • ℓ b).smulRight (v b e)) :=
    (hL.congr_of_eventuallyEq agree.symm).unique (.fun_sum fun b _ ↦ (hp b).fun_smul (hv b))
  have fixed : HasFDerivAt (A.quotient 1 · (entry l (movingForm A.forms e.1)))
      (∑ b, p b e • fderiv ℝ (v b) e) e := by
    simpa only [movingForm, expand] using! .fun_sum fun b _ ↦ (hv b).fun_const_smul _
  calc _ = L υ - ∑ b, p b e • ℓ b υ • v b e := by
        simp [fixed.fderiv, leibniz, Finset.sum_add_distrib, mul_assoc]
    _ = _ := by simp [L_eq, movingForm, v, p, ℓ]

/-- The `denominator` is not zero on the domain of the chart: the Wronskian of the `T_i` is not zero
at the point, as their ratios are local coordinates. -/
theorem denominator_ne_zero : A.denominator e ≠ 0 := by
  -- The range of the matrix `J` of first jets contains the value `(1, w)` and the derivatives
  -- `(0, ζ)`. So `J` is onto.
  obtain ⟨ν, jet⟩ := A.exists_hasFDerivAt_quotient_firstJet he
  let W := of fun i ↦ firstJet 𝐜.derivation 1 (A.coordForms e.1 i)
  let J := W.map (A.quotient 1 e)
  have ratios (b) : J *ᵥ Pi.single 0 b = b • vecCons 1 e.2 := funext fun i ↦ by
    simp [J, W, A.quotient_entry he, mul_comm, -smul_cons]
  have deriv (ζ) : J *ᵥ (ν · (0, ζ)) = vecCons 0 ζ := funext fun i ↦ by
    -- Row `i` gives `d(T_i / T₀)`; in the direction `(0, ζ)` the depths and so the form are fixed.
    simpa [(jet ..).fderiv, movingForm.eq_def fun _ ↦ (0 : D.vectorValuedForms ..)] using!
      A.fderiv_quotient_entry he (.proj i ∘ₗ .vecCons (.fst ..) (.snd ..) ∘ₗ .snd ..) (0, ζ)
  have onto (ζ) : J *ᵥ ((ν · (0, vecTail ζ - vecHead ζ • e.2)) + Pi.single 0 (vecHead ζ)) = ζ := by
    rw [mulVec_add, deriv, ratios]
    simp
  have unit : IsUnit J := mulVec_surjective_iff_isUnit.1 fun ζ ↦ ⟨_, onto ζ⟩
  -- Up to a power of `T₀` its determinant is the Wronskian.
  have ne : W.det.1 (A.point e) ≠ 0 := fun zero ↦ ((isUnit_iff_isUnit_det J).1 unit).ne_zero <| by
    simp only [J, A.map_quotient, det_smul]
    exact mul_eq_zero_of_right _ (((evalAtPoint _).map_det W).symm.trans zero)
  rw [denominator, A.quotient_eq]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (A.coordForms_ne_zero he))) (pow_ne_zero k ne)

/-- **Cramer's rule.** Regard `h` locally as a homogeneous function of degree `d` in the `T_i`, and
let `W` be their Wronskian. The covariant derivative `∇_i h = W ^ k ∂h / ∂T_i` (`covariantDeriv`) of
a form is again a form, and the `k`-th power makes its weight a multiple of `k`. Up to powers of
`T₀`, `W ^ k d(h / T₀ ^ d) = ∑ ∇_i h · d(T_i / T₀)`; the numerators `T_i` are held fixed. -/
theorem denominator_mul_fderiv_quotient (υ) : A.denominator e * fderiv ℝ (A.quotient d · h) e υ =
    ∑ i, A.quotient (d + (D.dim + 1) * k) e (A.covariantDeriv d e.1 i h) *
      fderiv ℝ (A.quotient 1 · (A.coordForms e.1 i)) e υ := by
  -- Derivatives are first jets `J` paired with `ν`, and Cramer's rule holds for first jets.
  obtain ⟨ν, jet⟩ := A.exists_hasFDerivAt_quotient_firstJet he
  let J (d h p) := A.quotient d e (firstJet 𝐜.derivation d h p)
  have deriv (d h) : fderiv ℝ (A.quotient d · h) e υ = ∑ p, J d h p * ν p υ := by
    simp [J, (jet d h).fderiv]
  have cramer (p) : A.denominator e * J d h p =
      ∑ i, A.quotient (d + (D.dim + 1) * k) e (A.covariantDeriv d e.1 i h) *
        J 1 (A.coordForms e.1 i) p := by
    simp only [J, denominator, ← A.quotient_mul, pow_mul_firstJet A.pos, map_sum, add_comm,
      add_left_comm]
  simp only [deriv, Finset.mul_sum, ← mul_assoc, cramer, Finset.sum_mul]
  exact Finset.sum_comm

end Point

/-! ### Degrees

Let the depths and ratios `π x = (t, w)` depend on the free parameters `x = (a, b)` of
`CuspParameter`. *Polynomial* means polynomial in the members of `quotientFamily`, a family of real
functions of `x` with weights. Degrees are terms of a growth scale `σ`, where each step from `σ s`
to `σ (s + 1)` allows a power (see `ControlledArea`). -/

local notation "π" => @cuspParam m (Fin (dim D)) K

variable {σ : GrowthScale} {d s : ℕ}

variable (d) in
/-- The quotients of degree `d`: the real vector space of the functions of `x` given by `h / T₀ ^ d`
at `π x`, for the forms `h` of weight `k d`. -/
def quotientSpace : Submodule ℝ ((Fin m → ℝ) × (Fin D.dim ⊕ Fin D.dim → ℝ) → ℂ) :=
  ((D.formSpace Γ (k * d)).restrictScalars ℝ).map
    (.pi fun x ↦ (A.quotient d (π x)).restrictScalars ℝ)

/-- The family from which `TameNearCusp` makes a Khovanskii chain. Its members are functions of the
free parameters `x = (a, b)`: the real parts of the quotients `h / T₀ ^ d` (`quotientSpace`), with
the degree `d`, and the linear forms in `a`, with the degree `1`. -/
def quotientFamily : FunctionFamily ((Fin m → ℝ) × (Fin D.dim ⊕ Fin D.dim → ℝ)) :=
  adjoin {(d, re ∘ q) | (d) (q ∈ A.quotientSpace d)} Prod.fst

/-- Let `h x` be a form of weight `k d` for each `x`, and let `x ↦ h x` be a polynomial of degree at
most `d'` in `quotientFamily`, with holomorphic functions as coefficients. Then the value of
`h x / T₀ ^ d` at `π x` is a polynomial in the family of degree at most `d' + d`. -/
theorem isPolyIn_quotient {h : _ → D.holomorphic} (poly : IsPolyIn A.quotientFamily d' h)
    (mem : ∀ x, h x ∈ D.formSpace Γ (k * d)) :
    IsPolyIn A.quotientFamily (d' + d) fun x ↦ A.quotient d (π x) (h x) := by
  refine poly.apply_of_mem (L := fun x ↦ (A.quotient d (π x)).restrictScalars ℝ)
    (S := (D.formSpace Γ _).restrictScalars ℝ) mem fun h hh ↦ ?_
  -- A quotient is `Re q + i Re (q / i)`, and both real parts are members of the family.
  have part (z : ℂ) : IsPolyIn A.quotientFamily d fun x ↦ (A.quotient d (π x) (z⁻¹ • h)).re • z :=
    .mem_smul (𝒢 := A.quotientFamily)
      (Or.inl ⟨d, _, Submodule.mem_map_of_mem ((D.formSpace ..).smul_mem _ hh), rfl⟩)
      (.const (d := 0) z) le_rfl
  exact ((part 1).add (part I)).congr (by simp)

-- The last term bounds the degree of a moving form in the `a_j`.
variable (size : D.dim + k + m * (K * 2) ≤ σ s)

section Degrees

include size

/-- Each entry of a moving form, such as that of the chart or its derivative, depends polynomially
on `x`. -/
theorem isPolyIn_entry (f : (Fin m → ZMod K) → D.vectorValuedForms A.ν Γ k) (l) :
    IsPolyIn A.quotientFamily (σ s) fun x ↦ entry l (movingForm f (π x).1) :=
  have moving : IsPolyIn A.quotientFamily (m * (K * 2)) fun x ↦ movingForm f (π x).1 := by
    -- At `π x` the monomials are the real polynomials `∏ (1 + a_j²) ^ b_j`.
    simp only [movingForm, exp_logMonomial_cuspParam, Complex.coe_smul]
    exact .sum fun b _ ↦ (isPolyIn_monomial (isPolyIn_adjoin _) b).map (.toSpanSingleton ℝ _ (f b))
  (moving.mono (le_add_self.trans size)).map ((entry l).restrictScalars ℝ)

/-- Let `dim X + k + 2 m K ≤ σ s` (`size`), and let `x ↦ h x` be a polynomial of degree at most
`σ s` in the functions of `quotientFamily`. Then its covariant derivatives along the `T_i` are such
polynomials, of degree at most `σ (s + 4)`, a generous bound for `k (dim X + 1) σ s`. This holds for
every degree of homogeneity `d` in `covariantDeriv`; the `h x` need not be forms. -/
theorem isPolyIn_covariantDeriv {h : _ → D.holomorphic} (poly : IsPolyIn A.quotientFamily (σ s) h)
    (i) : IsPolyIn A.quotientFamily (σ (s + 4)) fun x ↦ A.covariantDeriv d (π x).1 i (h x) := by
  -- They are products of `k` Wronskians, and these are determinants of `D.dim + 1` first jets.
  have wronskians {f : _ → Fin (D.dim + 1) → D.holomorphic}
      (hf : ∀ p, IsPolyIn A.quotientFamily (σ s) (f · p)) (e) :
      IsPolyIn A.quotientFamily ((D.dim + 1) * σ s) fun x ↦ wronskian 𝐜.derivation (f x) e :=
    .det (isPolyIn_pi_iff.2 fun p ↦ (hf p).map ((firstJet 𝐜.derivation (e p)).restrictScalars ℝ))
  have coords (p) : IsPolyIn A.quotientFamily (σ s) fun x ↦ A.coordForms (π x).1 p :=
    A.isPolyIn_entry size ..
  have replaced (p) :
      IsPolyIn A.quotientFamily (σ s) fun x ↦ Function.update (A.coordForms (π x).1) i (h x) p := by
    by_cases eq : p = i <;> simp [eq, poly, coords]
  simp only [covariantDeriv_apply]
  exact (((wronskians coords 1).pow _).mul (wronskians replaced _)).mono
    (by grw [Nat.sub_le]; small [size])

/-- If moreover `h` is a form of weight `k d`, the quotients of its covariant derivatives by powers
of `T₀` are polynomials, since these derivatives are forms. -/
theorem isPolyIn_quotient_covariantDeriv {h : _ → D.holomorphic}
    (poly : IsPolyIn A.quotientFamily (σ s) h) (form : ∀ x, h x ∈ D.formSpace Γ (k * d)) (i) :
    IsPolyIn A.quotientFamily (σ (s + 4) + (d + (D.dim + 1) * k)) fun x ↦
      A.quotient (d + (D.dim + 1) * k) (π x) (A.covariantDeriv d (π x).1 i (h x)) :=
  A.isPolyIn_quotient (A.isPolyIn_covariantDeriv size poly i) fun x ↦ by
    simpa [covariantDerivWord] using
      covariantDerivWord_mem_formSpace (l := [i]) A.pos (scalarForm_mem_formSpace _) (form x)

/-- The power of the Wronskian in `denominator` is a polynomial, being the covariant derivative of
`T₀` along `T₀`. -/
theorem isPolyIn_denominator : IsPolyIn A.quotientFamily (σ (s + 6)) (A.denominator ∘ π) :=
  ((A.isPolyIn_quotient_covariantDeriv size (d := 1) (A.isPolyIn_entry size ..)
    (fun _ ↦ by simpa using scalarForm_mem_formSpace _ 0) 0).congr
      fun _ ↦ congrArg _ (covariantDeriv_self A.pos 0)).mono (by small [size])

/-- The scalar forms of a moving form, divided by `T₀`, are polynomials. -/
theorem isPolyIn_quotient_scalarForm (f : (Fin m → ZMod K) → D.vectorValuedForms A.ν Γ k) (i) :
    IsPolyIn A.quotientFamily (σ s + 1) fun x ↦
      A.quotient 1 (π x) (scalarForm (movingForm f (π x).1) i) :=
  A.isPolyIn_quotient (A.isPolyIn_entry size ..) fun _ ↦ by simpa using scalarForm_mem_formSpace _ i

/-- The ratios `w_i = T_i / T₀` are polynomials. -/
theorem isPolyIn_ratio : IsPolyIn A.quotientFamily (σ s + 1) (π · |>.2) :=
  isPolyIn_pi_iff.2 fun i ↦ by
    simpa [A.quotient_entry (cuspParam_mem_cuspDomain K _)] using!
      A.isPolyIn_quotient_scalarForm size A.forms i.succ

/-- Let `F` be the matrix of the moving form, `G = F / T₀` the frame, and `B` the matrix of the
Killing form. Let `dim X + k + 2 m K ≤ σ s` (`size`), so that `σ s` bounds the degree of `F`. Let
each `M x` be a matrix form of weight `k d` (`IsMatrixForm`), with entries of degree at most `d'` in
`quotientFamily`. Then `Gᵀ B M / T₀ ^ d` at `π x` is a polynomial of degree at most
`σ s + d' + 1 + d`. The factor `Gᵀ B` is there because the entries of `M x` need not be scalar
forms, while those of `Fᵀ B M` are. -/
theorem isPolyIn_killing_mul {M : _ → Matrix (Fin n) (Fin n) D.holomorphic}
    (hM : ∀ i j, IsPolyIn A.quotientFamily d' (M · i j))
    (form : ∀ x, D.IsMatrixForm Γ (k * d) (M x)) :
    IsPolyIn A.quotientFamily (σ s + d' + (1 + d))
      fun x ↦ (A.frame (π x))ᵀ * D.killing ℂ * (M x).map (A.quotient d (π x)) := by
  -- The entries are the forms in `Fᵀ B M`, divided by `T₀ ^ (1 + d)`.
  let F (x) := matrix (movingForm A.forms (π x).1)
  let N (x) := (F x)ᵀ * D.killing D.holomorphic * M x
  have mem (x i j) : N x i j ∈ D.formSpace Γ (k * (1 + d)) := by
    simpa only [mul_one_add] using (isMatrixForm_matrix _).killing_mem_formSpace (form x) i j
  have hF : IsPolyIn A.quotientFamily (σ s) F :=
    isPolyIn_matrix_iff.2 fun _ _ ↦ A.isPolyIn_entry size ..
  have hN : IsPolyIn A.quotientFamily (σ s + d') N :=
    (hF.transpose.map (.mulRight ℝ _)).mul (isPolyIn_matrix_iff.2 hM)
  have quotients : IsPolyIn A.quotientFamily (σ s + d' + (1 + d))
      fun x ↦ (N x).map (A.quotient (1 + d) (π x)) :=
    isPolyIn_matrix_iff.2 fun i j ↦ A.isPolyIn_quotient (isPolyIn_matrix_iff.1 hN i j) (mem · i j)
  -- This is `Gᵀ B (M / T₀ ^ d)`: evaluation at the point is multiplicative, and the powers of `T₀`
  -- multiply.
  refine quotients.congr fun x ↦ ?_
  rw [A.frame_eq (cuspParam_mem_cuspDomain K x)]
  simp only [N, F, A.map_quotient, Matrix.map_mul, D.map_killing, transpose_map, transpose_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, add_comm]

/-- For the matrix `M` of any moving form, `Gᵀ B M / T₀` is a polynomial. For that of the chart this
is the matrix `Gᵀ B G` of the Killing form in the frame. -/
theorem isPolyIn_killing_mul_matrix (f : (Fin m → ZMod K) → D.vectorValuedForms A.ν Γ k) :
    IsPolyIn A.quotientFamily (σ s + σ s + 2) fun x ↦ (A.frame (π x))ᵀ * D.killing ℂ *
      (matrix (movingForm f (π x).1)).map (A.quotient 1 (π x)) :=
  A.isPolyIn_killing_mul size (d := 1) (fun _ _ ↦ A.isPolyIn_entry size ..)
    fun _ ↦ by simpa using! isMatrixForm_matrix _

/-- The derivatives `d(T_i / T₀)` in Cramer's rule, with the numerators held fixed, are
polynomials. -/
theorem isPolyIn_fderiv_quotient_coordForms (υ i) : IsPolyIn A.quotientFamily (σ s + 1) fun x ↦
    fderiv ℝ (A.quotient 1 · (A.coordForms (π x).1 i)) (π x) υ := by
  simp only [A.fderiv_quotient_entry (cuspParam_mem_cuspDomain K _)]
  exact (IsPolyIn.const (vecCons 0 υ.2 i)).sub (A.isPolyIn_quotient_scalarForm size _ i)

/-- Let `dim X + k + 2 m K ≤ σ s`. For every form `h` of weight `k d`, the derivative of
`h / T₀ ^ d` in `(t, w)` times `denominator` is a polynomial of degree at most `d + σ (s + 7)`. -/
theorem isPolyIn_denominator_smul_fderiv_quotient {h : D.holomorphic}
    (hh : h ∈ D.formSpace Γ (k * d)) : IsPolyIn A.quotientFamily (d + σ (s + 7)) fun x ↦
      A.denominator (π x) • fderiv ℝ (A.quotient d · h) (π x) := by
  -- Both factors of each term in Cramer's rule are polynomials.
  have degree : σ (s + 4) + (D.dim + 1) * k + (σ s + 1) ≤ σ (s + 7) := by small [size]
  refine isPolyIn_clm_iff.2 fun υ ↦ .congr (.sum fun i _ ↦ ?_) fun x ↦
    (A.denominator_mul_fderiv_quotient (cuspParam_mem_cuspDomain K x) h υ).symm
  exact ((A.isPolyIn_quotient_covariantDeriv size (.const h) (fun _ ↦ hh) i).mul
    (A.isPolyIn_fderiv_quotient_coordForms size υ i)).mono (by omega)

/-- The logarithmic derivative `Ω = G⁻¹ dG` (`connection`) of the frame `G` is a rational function,
with two known denominators: the power `Δ` of the Wronskian (`denominator`), and the matrix
`Gᵀ B G`, where `B` is the matrix of the Killing form. Precisely,
`Δ (Gᵀ B G) Ω` is a polynomial of degree at most `σ (s + 8)` in `quotientFamily`, if
`D.dim + k + 2 m K ≤ σ s`. The entries of `G` and `dG` need not be quotients of scalar
forms. -/
theorem isPolyIn_denominator_smul_connection : IsPolyIn A.quotientFamily (σ (s + 8)) fun x ↦
    A.denominator (π x) • ((A.frame (π x))ᵀ * D.killing ℂ * A.frame (π x)) •
      A.connection (π x) := by
  -- Differentiate `G = F / T₀` by Cramer's rule. This gives the derivative `F'` of `F` in the
  -- depths and the covariant derivatives `P i` of `F`, with coefficients `ρ i`.
  refine isPolyIn_clm_iff.2 fun υ ↦ ?_
  have mem (x) : π x ∈ cuspDomain := cuspParam_mem_cuspDomain K x
  let Δ := A.denominator ∘ π
  let F (x) := matrix (movingForm A.forms (π x).1)
  let f' (b) := logMonomial b υ.1 • A.forms b
  let F' (x) := (matrix (movingForm f' (π x).1)).map (A.quotient 1 (π x))
  let P (i x) := ((F x).map (A.covariantDeriv 1 (π x).1 i)).map
    (A.quotient (1 + (D.dim + 1) * k) (π x))
  let ρ (i x) := fderiv ℝ (A.quotient 1 · (A.coordForms (π x).1 i)) (π x) υ
  have cramer (x) : Δ x • fderiv ℝ A.frame (π x) υ = Δ x • F' x + ∑ i, ρ i x • P i x := by
    ext i j
    -- Compute in two ways the derivative of `F i j / T₀` with the numerator held fixed.
    have fixed : fderiv ℝ (A.quotient 1 · (F x i j)) (π x) υ =
        fderiv ℝ A.frame (π x) υ i j - F' x i j :=
      A.fderiv_quotient_entry (mem x) (entryLinearMap ℂ ℂ i j ∘ₗ .fst ..) υ
    have sum : Δ x * fderiv ℝ (A.quotient 1 · (F x i j)) (π x) υ = ∑ l, P l x i j * ρ l x :=
      A.denominator_mul_fderiv_quotient (mem x) ..
    rw [fixed, mul_sub, sub_eq_iff_eq_add'] at sum
    simpa [Matrix.sum_apply, mul_comm (ρ _ x)] using sum
  -- The products with `S = Gᵀ B` are polynomial, and `dG = G Ω`.
  let S (x) := (A.frame (π x))ᵀ * D.killing ℂ
  have hF' : IsPolyIn A.quotientFamily (σ s + σ s + 2) fun x ↦ S x * F' x :=
    A.isPolyIn_killing_mul_matrix size f'
  have hP (i) : IsPolyIn A.quotientFamily (σ s + σ (s + 4) + (1 + (1 + (D.dim + 1) * k)))
      fun x ↦ S x * P i x :=
    A.isPolyIn_killing_mul size
      (fun _ _ ↦ A.isPolyIn_covariantDeriv size (A.isPolyIn_entry size ..) i)
      fun _ ↦ .map_covariantDeriv (by simpa using isMatrixForm_matrix _) 𝐜 A.pos
        (scalarForm_mem_formSpace _) i
  have product : IsPolyIn A.quotientFamily (σ (s + 8))
      fun x ↦ S x * Δ x • fderiv ℝ A.frame (π x) υ := by
    simp only [cramer, mul_add, Finset.mul_sum, mul_smul_comm]
    exact (((A.isPolyIn_denominator size).smul hF').mono (by small)).add <| .sum fun i _ ↦
      ((A.isPolyIn_fderiv_quotient_coordForms size υ i).smul (hP i)).mono (by small [size])
  refine product.congr fun x ↦ show _ = Δ x • (S x * A.frame (π x) * A.connection (π x) υ) from ?_
  rw [mul_assoc (S x), A.frame_mul_connection (mem x), mul_smul_comm]

end Degrees

/-! ### Dimensions -/

open Cartier SetLike Submodule

/-- The product of quotients of degrees `d` and `d'` is a quotient of degree `d + d'`, and `1` has
degree `0`. -/
instance gradedMonoid_quotientSpace : SetLike.GradedMonoid A.quotientSpace where
  one_mem :=
    ⟨1, one_mem_graded (D.formSpace Γ), by simp [funext_iff, A.quotient_eq]⟩
  mul_mem := by
    rintro d d' _ _ ⟨h, hh, rfl⟩ ⟨h', hh', rfl⟩
    exact ⟨h * h', by simpa [mul_add] using mul_mem_graded (A := D.formSpace Γ) hh hh',
      by simp [funext_iff, A.quotient_mul]⟩

include size in
/-- **Quotients of forms are few.** Let the forms of weight `j` have dimension at most
`σ s (j + 1) ^ dim X`, and let `m + dim X ≤ σ.dim s` and `dim X + k + 2 m K ≤ σ s`. Take the free
parameters `a_j` of the depths and the quotients of forms by powers of the form `T₀` of the chart
(`quotientFamily`). Their polynomials of degree `d` have dimension at most
`σ (s + 9) (d + 1) ^ (m + 2 dim X)`. -/
theorem rank_polySpace_quotientFamily_le
    (rank_le : ∀ j, Module.rank ℂ (D.formSpace Γ j) ≤ (σ s * (j + 1) ^ D.dim : ℕ))
    (dim : m + D.dim ≤ σ.dim s) (d) :
    Module.rank ℝ (polySpace ℝ A.quotientFamily d) ≤
      (σ (s + 9) * (d + 1) ^ (m + 2 * D.dim) : ℕ) := by
  -- We place the members of degree `d` in a graded family `𝒱 d`, the product of a power of `L`,
  -- of `M d` and of its conjugate, and multiply the dimensions. Here `M d` are the quotients of
  -- degree `d` and `L` the affine forms in `a`; `a l` is the function `x ↦ l x.1`.
  let E := (Fin m → ℝ) × (Fin D.dim ⊕ Fin D.dim → ℝ)
  let M := A.quotientSpace
  let a : Dual ℝ (Fin m → ℝ) →ₗ[ℝ] E → ℂ := .pi fun x ↦ ofRealAm.toLinearMap ∘ₗ Dual.eval ℝ _ x.1
  let L := affineForms ℝ (range a)
  have ha (l) : a l ∈ L := mem_affineForms ⟨l, rfl⟩
  have one_le : 1 ≤ L := Submodule.one_le.2 one_mem_affineForms
  have one_mem : 1 ∈ L ^ σ s * M 1 := by
    -- Write `1 = T₀ / T₀`. The numerator is a sum of monomials `μ b`, polynomials in `a`, times
    -- forms of weight `k`.
    let μ (b : Fin m → ZMod K) (x : E) := ∏ j, (1 + x.1 j ^ 2) ^ (b j).val
    let q (b) (x : E) := A.quotient 1 (π x) (scalarForm (A.forms b) 0)
    have sum : 1 = ∑ b, ofReal ∘ μ b * q b := funext fun x ↦
      calc (1 : ℂ) = A.quotient 1 (π x) (scalarForm (movingForm A.forms (π x).1) 0) := by
            simp [A.quotient_entry (cuspParam_mem_cuspDomain K x)]
        _ = _ := by simp [movingForm, exp_logMonomial_cuspParam, μ, q]
    have μ_mem (b) : ofReal ∘ μ b ∈ L ^ σ s :=
      ((isPolyIn_monomial (isPolyIn_adjoin (𝒢 := ∅) _) b).mono (by omega)).mem_graded
        (𝒱 := (L ^ ·)) (by simpa using one_le) (by simpa [adjoin] using! ha)
    have q_mem (b) : q b ∈ M 1 := mem_map_of_mem (by simpa using scalarForm_mem_formSpace _ 0)
    exact sum ▸ sum_mem fun b _ ↦ mul_mem_mul (μ_mem b) (q_mem b)
  -- So `L = L · 1` lies in `N 1`. Hence `1 = 1 ^ d` lies in `N d`.
  let e := σ s + 1
  let N (d) := (L ^ e) ^ d * M d
  have N_one : N 1 = L * (L ^ σ s * M 1) := by rw [← mul_assoc, ← pow_succ', ← pow_one (L ^ _)]
  have affine_mem (l) (hl : l ∈ L) : l ∈ N 1 := by
    rw [N_one, ← mul_one l]
    exact mul_mem_mul hl one_mem
  have one_mem_N (d) : 1 ∈ N d := by
    simpa using pow_mem_graded (A := N) d (affine_mem 1 one_mem_affineForms)
  have quotient_le (d) : M d ≤ N d := le_mul_of_one_le_left' (one_le_pow₀ (one_le_pow₀ one_le))
  -- Let `𝒱 d` be the product of `N d` and its image under the conjugation `c`. It holds the real
  -- part of each `q ∈ N d`, and the members of degree `d` are such real parts.
  let c := conjAe.toAlgHom.compLeft E
  let 𝒱 (d) := N d * (N d).map c.toLinearMap
  have re_mem {d q} (hq : q ∈ N d) : ofReal ∘ re ∘ q ∈ 𝒱 d := by
    have half : ofReal ∘ re ∘ q = (2⁻¹ : ℝ) • (q * c 1 + 1 * c q) := by
      simp [c, funext_iff, add_conj, -smul_add]
    exact half ▸ smul_mem _ _ (add_mem (mul_mem_mul hq ⟨1, one_mem_N d, rfl⟩)
      (mul_mem_mul (one_mem_N d) ⟨q, hq, rfl⟩))
  have members : ∀ g ∈ A.quotientFamily, ofReal ∘ g.2 ∈ 𝒱 g.1 := by
    rintro _ (⟨d, q, hq, rfl⟩ | ⟨l, rfl⟩)
    · -- The real part of a quotient.
      exact re_mem (quotient_le d hq)
    · -- A linear form in `a`.
      exact re_mem (affine_mem _ (ha l))
  -- Collect the powers of `L`, which is its own conjugate.
  have fixed : L.map c.toLinearMap = L := by
    have conj_a : c ∘ a = a := funext₂ fun l x ↦ conj_ofReal (l x.1)
    simp [L, affineForms, map_span, image_insert_eq, ← range_comp, conj_a]
  have collect : 𝒱 d = L ^ (2 * e * d) * (M d * (M d).map c.toLinearMap) := by
    simp only [𝒱, N, Submodule.map_mul, Submodule.map_pow, fixed]
    ring
  -- The dimensions of the three factors multiply.
  let b := 2 * σ s * (k + 1) ^ D.dim
  have forms : Module.rank ℝ (M d) ≤ (b * (d + 1) ^ D.dim : ℕ) := by
    have doubled : Module.rank ℝ (M d) ≤ 2 * Module.rank ℂ (D.formSpace Γ (k * d)) :=
      (rank_map_le ..).trans (rank_real_of_complex (D.formSpace ..)).le
    grw [doubled, rank_le, Nat.mul_add_one_pow_le]
    simp [b, mul_assoc]
  have polys : Module.rank ℝ ↥(L ^ (2 * e * d)) ≤ ((2 * e + 1) ^ m * (d + 1) ^ m : ℕ) := by
    grw [rank_affineForms_range_pow_le, Subspace.dual_finrank_eq, finrank_fin_fun,
      Nat.mul_add_one_pow_le]
  have factor : (2 * e + 1) ^ m * b ^ 2 ≤ σ (s + 9) := by
    unfold e b
    small
  calc _ ≤ Module.rank ℝ (𝒱 d) := rank_polySpace_le (re_mem (one_mem_N 1)) members d
    _ ≤ ((2 * e + 1) ^ m * (d + 1) ^ m * (b * (d + 1) ^ D.dim) ^ 2 : ℕ) := by
        grw [collect, Submodule.rank_mul_le, Submodule.rank_mul_le, rank_map_le c.toLinearMap,
          polys, forms, sq]
        norm_cast
    _ = ((2 * e + 1) ^ m * b ^ 2 * (d + 1) ^ (m + 2 * D.dim) : ℕ) := congrArg _ (by ring)
    _ ≤ _ := by grw [factor]

end HermitianDatum.CuspChart
