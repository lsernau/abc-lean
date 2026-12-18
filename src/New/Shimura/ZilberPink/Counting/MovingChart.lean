import New.Shimura.ZilberPink.Counting.MovingForm
import New.Shimura.ZilberPink.Counting.ControlledSolution
import Lib.Automorphic.Wronskian.Division

/-!
# Coordinates near a cusp from ratios of automorphic forms

This file describes the points near a cusp of a hermitian symmetric domain `X ⊆ 𝔤_ℝ` by quotients of
automorphic forms, with no oscillating function such as `exp (2 π i τ)`; in these terms
`TameNearCusp` proves the Bézout bounds for the point count. For the commuting nilpotents `N_j` of a
cusp write `y = u(t) x` with `u(t) = exp (i δ ∑ t_j ad N_j)`, like `y = x + i δ t` in the upper half
plane: `x`, in a small ball of `X`, is the *foot*, the `t_j ≥ 0` are the *depths*, and `δ > 0` is a
unit of length. A *moving form* `(F, T)` is a combination of forms with coefficients depending on
`t` (`movingForm`); `F` is a matrix, and `T = (T₀, T₁, …)` has `1 + dim X` entries. Two charts
occur: the *Harish-Chandra chart* `𝐜` (`fixedChart`), the bounded realisation of all of `X`, and the
*cusp chart* `A` (`CuspChart`) built here.

Main result (`Cusp.exists_cuspChart`): for a deep enough level there is a moving form such that `y`
is a holomorphic function of complex depths `t` and the *ratios* `w_i = T_i / T₀` at `y`, and
the *frame* `G = F / T₀` is a unipotent translation (in the proof `u(t)`) times a matrix near `1`
that is holomorphic in the `exp (-t_j)` and `w`. The pairs `(t, w)` are a redundant parametrisation:
for each fixed `t` the `w_i` alone are local coordinates. Like a period matrix, `G` determines `y`,
by `G ν ≡ -i y` modulo the `i`-eigenspace `𝔭⁺_y` of `ad y`, with `ν` fixed; and it solves a linear
differential system and is controlled (`ControlledSolution`), so it can join a Khovanskii chain.
For the proof make the form, translated back
by `u(t)`, near `(1, (1, v))`, `v` the rescaled coordinate of `x` in `𝐜` (`MovingForm`), and invert
the map `v ↦ w`.
-/

open Complex Matrix SeveralVariables Set
open scoped ComplexOrder Matrix.Norms.Operator Real

noncomputable section

namespace HermitianDatum

variable {n m k K s : ℕ} [NeZero K] {D : HermitianDatum n} {σ : GrowthScale}

local notation "𝐜" => fixedChart D

/-- A *cusp chart* parametrises a region near a cusp, like a vertical strip in the upper half plane,
by the distances towards the cusp and by quotients of automorphic forms. Write a point as
`y = u(t) x`, `u(t) = exp (i δ ∑ t_j ad N_j)`, where the *depths* `t` are these distances and `x`
lies in a small ball, and put `q = exp (-t) / 8`. The forms make up a *moving form*, a sum of
`K ^ m` forms of weight `k` for `Γ`, with coefficients monomials in the `exp (t_j / K)`; its values
`(F, T)` are a matrix and `1 + dim X` numbers. It has two properties.
* The depths and the *ratios* `w_i = T_i / T₀` at `y` determine `y` holomorphically (`point`).
* The *frame*, the matrix `F / T₀`, is `u(t) C (q, w)`, with `C` holomorphic and near `1`
  (`boundedFactor`).

In the upper half plane `y = x + i δ t`, with `x` in a small disc about a point `p`. For each `t`
the one ratio `w` is a modular function for `Γ`, whose value at `y` is near a rescaled coordinate of
`x`; the frame acts on `𝔰𝔩₂` nearly as conjugation by `!![1, i δ t; 0, 1]`; and `8 q` is
`exp (2 π i z / λ)` at `z = i δ t`, for `λ = 2 π δ`. Both properties hold for complex `t` with
`‖(q, w)‖ < 5 / 8` (`cuspDomain`), and the chart is used for real `t ≥ 0` and `‖w‖ ≤ 1 / 32`
(`coveredSet`); these radii leave room for Cauchy's estimates and the inverse function theorem. In
`Cusp.exists_cuspChart`, `k = 4 n² + 2`, `K = L²` for a large integer `L`, and `Γ` lies in the
congruence subgroup of level `L ^ 5`. -/
structure CuspChart (Γ : Subgroup D.aut) (m k K : ℕ) [NeZero K] where
  /-- The weight of the forms is positive. -/
  pos : 0 < k
  /-- The translation `u(t)` by the depths `t`. -/
  translation : AddChar (Fin m → ℂ) (Matrix (Fin n) (Fin n) ℂ)
  /-- The logarithm of the translation, `i δ ∑ t_j ad N_j` in the charts built below. -/
  log : (Fin m → ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ
  /-- The vector that the matrix part of each form carries to `-i T₀ y` modulo `𝔭⁺_y`, at each
  `y`. -/
  ν : Fin n → ℂ
  /-- The coefficients of the moving form, a polynomial in the `exp (t_j / K)`. -/
  forms : (Fin m → ZMod K) → D.vectorValuedForms ν Γ k
  /-- The point with the depths `t` and the ratios `w`. -/
  point : (Fin m → ℂ) × (Fin D.dim → ℂ) → D.domain
  /-- The matrix `C`, a function of `q` and `w`, such that the frame is the translation times
  `C`. -/
  boundedFactor : (Fin m → ℂ) × (Fin D.dim → ℂ) → Matrix (Fin n) (Fin n) ℂ
  /-- The translation is the exponential of its logarithm, whose series stops after the square. The
  unit of depth is so small that the logarithm has norm at most `‖t‖`. -/
  isUnipotentExp : Khovanskii.IsUnipotentExp translation log
  /-- The factor is holomorphic and within `1 / 64` of `1` on the ball of radius `5 / 8`. -/
  boundedHolomorphicOnBall : BoundedHolomorphicOnBall (boundedFactor · - 1) (5 / 8) 64⁻¹
  /-- The point is holomorphic in the depths and the ratios. -/
  isHolomorphicMap_point : D.IsHolomorphicMap (fun e ↦ (point e).1) cuspDomain
  /-- At the point with the depths `t` and the ratios `w` a multiple of the moving form is
  `(u C, (1, w))`, where `u` is the translation by the depths. The factor is then `1 / T₀`. -/
  exists_smul_apply_point_eq {e} : e ∈ cuspDomain → ∃ μ : ℂ,
    μ • (movingForm forms e.1).1 (point e) = (translation e.1 * boundedFactor (cuspArg e), 1, e.2)

/-- The frame `G = exp (i δ ∑ t_j ad N_j) C` at the depths `t` and ratios `w`, the unipotent
translation towards the cusp times a matrix near `1`. It is the matrix of the moving form divided by
`T₀`, and it determines the point as a period matrix does. -/
def CuspChart.frame {Γ} (A : D.CuspChart Γ m k K) (e : (Fin m → ℂ) × (Fin D.dim → ℂ)) :
    Matrix (Fin n) (Fin n) ℂ :=
  A.translation e.1 * A.boundedFactor (cuspArg e)

/-- The set that a cusp chart covers: the points with real depths `t ≥ 0` (the order of `ℂ`) and
ratios of norm at most `1 / 32`. -/
def CuspChart.coveredSet {Γ} (A : D.CuspChart Γ m k K) : Set (Fin n → ℝ) :=
  {y | ∃ t w, 0 ≤ t ∧ ‖w‖ ≤ 32⁻¹ ∧ A.point (t, w) = y}

/-- The pair `(q, w)` is holomorphic in `(t, w)`. The depth `t_j` moves only
`q_j = exp (-t_j) / 8`, with the velocity `-q_j`. -/
theorem differentiableAt_cuspArg_and_fderiv_eq (e : (Fin m → ℂ) × (Fin D.dim → ℂ)) :
    DifferentiableAt ℂ cuspArg e ∧ ∀ j,
      fderiv ℂ cuspArg e (Pi.single j 1, 0) = -(exp (-e.1 j) • (Pi.single j 8⁻¹, 0)) :=
  -- By the chain rule `dq_j = -q_j dt_j`; evaluate this derivative at the direction of `t_j`.
  have depth := hasFDerivAt_pi'.1 (hasFDerivAt_fst (𝕜 := ℂ) (p := e))
  have arg : HasFDerivAt cuspArg _ e := 
    .prodMk (hasFDerivAt_pi.2 fun j ↦ (depth j).fun_neg.cexp.mul_const _) hasFDerivAt_snd
  ⟨arg.differentiableAt,
    by simp +contextual [arg.fderiv, funext_iff, Pi.single_apply, apply_ite, mul_comm]⟩

/-- The depths and ratios range over an open set. -/
theorem isOpen_cuspDomain : IsOpen (cuspDomain : Set ((Fin m → ℂ) × (Fin D.dim → ℂ))) :=
  Metric.isOpen_ball.preimage (by unfold cuspArg; fun_prop)

/-! ### Existence

A Harish-Chandra chart `c` identifies `X` with a bounded convex open set `c.target ⊆ ℂ ^ dim X`,
by the inverse maps `c.coord` and `c.point`. The columns of `c.basis` are a basis of `𝔭⁻` at the
base point, so `c.basis *ᵥ v` is the vector with coordinates `v`; `spectralNorm` is a norm on `𝔭⁻`,
the absolute value for the unit disc. `SizeIn σ s` bounds the structure constants by `σ s` and the
rank by `σ.dim s`. -/

/-- The translation by the depths `t` is the exponential of `N t = i δ ∑ t_j ad N_j`, which has cube
zero. If the unit `δ` is small against the size of the lattice and the cusp, then `‖N t‖ ≤ ‖t‖`. -/
theorem Cusp.exists_isUnipotentExp (a : D.Cusp) (size : D.toLieLattice.SizeIn σ s)
    (small : ‖a.N‖ ≤ σ s) {δ : ℝ} (nonneg : 0 ≤ δ) (short : σ (s + 3) * δ ≤ 1) :
    ∃ N, Khovanskii.IsUnipotentExp (a.depthTranslation δ) N := by
  let N := D.ad ℂ ∘ₗ a.combination ∘ₗ .lsmul ℂ _ (I * δ)
  refine ⟨N.toContinuousLinearMap, fun t ↦ a.innerAut_combination _, fun t ↦ ?_⟩
  calc ‖N t‖ ≤ σ (s + 3) * ‖(I * δ) • t‖ := a.norm_ad_combination_le size small _
    _ = σ (s + 3) * δ * ‖t‖ := by simp [norm_smul, abs_of_nonneg nonneg, mul_assoc]
    _ ≤ ‖t‖ := by grw [short, one_mul]

/-- **Ratios as coordinates.** Let `F (z, v)`, a pair of a matrix and a vector, be holomorphic on
the unit ball and within `1 / 256` of the model `(1, (1, v))`, the identity matrix and the
homogeneous coordinates of `v`. Then the ratios `w` of the entries of the vector to its first entry
can replace `v` as coordinates. There are holomorphic maps `φ` and `C` on the ball of radius
`5 / 8`, with `C` within `1 / 64` of `1`, such that `(z, φ (z, w))` lies in the unit ball and a
multiple of `F` is there `(C (z, w), (1, w))`. For `‖z‖ ≤ 1 / 8` each `v` with `‖v‖ ≤ 1 / 64` is
`φ (z, w)` for some `w` with `‖w‖ ≤ 1 / 32`. -/
theorem exists_ratio_coords_of_near
    {F : (Fin m → ℂ) × (Fin D.dim → ℂ) → D.MatrixVectorPair}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (near : ∀ e ∈ Metric.ball 0 1, ‖F e - (1, 1, e.2)‖ ≤ 256⁻¹) :
    ∃ φ, ∃ C : _ → Matrix _ _ ℂ, DifferentiableOn ℂ φ (Metric.ball 0 (5 / 8)) ∧
      BoundedHolomorphicOnBall (C · - 1) (5 / 8) 64⁻¹ ∧ (∀ e ∈ Metric.ball 0 (5 / 8),
        (e.1, φ e) ∈ Metric.ball 0 1 ∧ ∃ μ : ℂ, μ • F (e.1, φ e) = (C e, 1, e.2)) ∧
      ∀ z, ‖z‖ ≤ 8⁻¹ → ∀ v, ‖v‖ ≤ 64⁻¹ → ∃ w, ‖w‖ ≤ 32⁻¹ ∧ φ (z, w) = v := by
  -- The first coordinate `μ` is near `1`. After division by it the error `g` is still small.
  let μ (e) := (F e).2.1
  let g (e) := (μ e)⁻¹ • F e - (1, 1, e.2)
  have close (e) (he : e ∈ Metric.ball 0 1) : ‖μ e - 1‖ ≤ 256⁻¹ :=
    (norm_fst_le (F e - (1, 1, e.2)).2).trans ((norm_snd_le _).trans (near e he))
  have large (e) (he : e ∈ Metric.ball 0 1) : 2⁻¹ ≤ ‖μ e‖ := by
    linarith [norm_le_norm_add_norm_sub (μ e) 1, close e he, norm_one (α := ℂ)]
  have ne (e) (he : e ∈ Metric.ball 0 1) : μ e ≠ 0 :=
    norm_pos_iff.1 ((large e he).trans_lt' (by norm_num))
  have hg : BoundedHolomorphicOnBall g 1 64⁻¹ := by
    refine ⟨((hF.snd.fst.inv ne).smul hF).sub (by fun_prop), fun e he ↦ ?_⟩
    have model : ‖((1, 1, e.2) : D.MatrixVectorPair)‖ ≤ 1 := by
      simp [linfty_opNorm_one_le, (norm_snd_le e).trans (mem_ball_zero_iff.1 he).le]
    calc ‖g e‖ = ‖(μ e)⁻¹ • (F e - (1, 1, e.2) - (μ e - 1) • (1, 1, e.2))‖ := by
          simp [g, smul_sub, sub_smul, ne e he, -Prod.smul_mk]
      _ ≤ 2⁻¹⁻¹ * (256⁻¹ + 256⁻¹ * 1) := by
          grw [norm_smul, norm_inv, ← large e he, norm_sub_le, norm_smul, near e he, close e he,
            model]
      _ = 64⁻¹ := by norm_num
  -- The ratios are `v + u`. Let `ψ` be the inverse of `(z, v) ↦ (z, v + u)`.
  let u (e) := (g e).2.2
  have hu : BoundedHolomorphicOnBall u 1 64⁻¹ :=
    hg.of_norm_le hg.1.snd.snd fun _ ↦ (norm_snd_le _).trans (norm_snd_le _)
  obtain ⟨ψ, hψ, maps, right, left⟩ : ∃ ψ, DifferentiableOn ℂ ψ (Metric.ball 0 (5 / 8)) ∧
      MapsTo ψ (Metric.ball 0 (5 / 8)) (Metric.ball 0 1) ∧
      (∀ e ∈ Metric.ball 0 (5 / 8), ψ e + (0, u (ψ e)) = e) ∧
      ∀ e ∈ Metric.ball 0 (3 / 4), ψ (e + (0, u e)) = e :=
    BoundedHolomorphicOnBall.exists_inverse (g := fun e ↦ (0, u e))
      (hu.of_norm_le ((differentiableOn_const 0).prodMk hu.1) (by simp))
  -- Take `φ` the second coordinate of `ψ` and `C` the matrix part of `F / μ` at `ψ`.
  refine ⟨fun e ↦ (ψ e).2, fun e ↦ (μ (ψ e))⁻¹ • (F (ψ e)).1, hψ.snd,
    (hg.of_norm_le hg.1.fst fun _ ↦ norm_fst_le _).comp hψ maps, fun e he ↦ ?_, fun z hz v hv ↦ ?_⟩
  · -- The multiple is `F / μ`. The map `ψ` fixes `z`, and the ratios at `ψ (z, w)` are `w`.
    obtain ⟨same, ratio⟩ : (ψ e).1 = e.1 ∧ (ψ e).2 + u (ψ e) = e.2 := by
      simpa [Prod.ext_iff] using right e he
    rw [← same]
    exact ⟨maps he, (μ (ψ e))⁻¹, Prod.ext rfl <|
      Prod.ext (inv_mul_cancel₀ (ne _ (maps he))) (by simpa [u, g] using ratio)⟩
  · -- The vector `v` is reached from its ratios `w = v + u (z, v)`.
    have mem : (z, v) ∈ Metric.ball 0 (3 / 4) :=
      mem_ball_zero_iff.2 (max_lt (by linarith) (by linarith))
    let w := v + u (z, v)
    have w_le : ‖w‖ ≤ 32⁻¹ :=
      calc ‖w‖ ≤ ‖v‖ + ‖u (z, v)‖ := norm_add_le ..
        _ ≤ 64⁻¹ + 64⁻¹ := add_le_add hv ((hu.mono (by norm_num)).2 _ mem)
        _ = 32⁻¹ := by norm_num
    have inverse : ψ (z, w) = (z, v) := by simpa using left _ mem
    exact ⟨w, w_le, congr($(inverse).2)⟩

/-- **From approximation to coordinates.** A *moving form*, a combination of automorphic forms with
coefficients depending on the depths `t`, gives a cusp chart (`CuspChart`) if it is near the
identity matrix and the homogeneous coordinates `(1, v)`. Precisely, let `x v`, `‖v‖ < 1`, be a
holomorphic family of points (`hx`), let `forms` be the coefficients of a moving form of weight
`k > 0`, let `δ > 0`, and assume the following.
* The translation `u(t) = exp (i δ ∑ t_j ad N_j)` towards the cusp `a` is `1 + log t + (log t)² / 2`
  with `log` linear and `‖log t‖ ≤ ‖t‖` (`isUnipotentExp`).
* `F (q, v)` is holomorphic and within `1 / 256` of `(1, (1, v))` on the unit ball (`hF`, `near`).
* If `(q, v)`, `q = exp (-t) / 8`, lies in that ball, then `u(t)` carries `x v` into the domain, and
  the slash by `u(t)` of the moving form at `t` has the value `F (q, v)` at `x v` (`translate`).
Then some cusp chart covers the translates by real `t ≥ 0` (`region`) of the points `x v` with
`‖v‖ ≤ 1 / 64`. -/
theorem Cusp.exists_cuspChart_of_near {a : D.Cusp} {Γ : Subgroup D.aut} {δ : ℝ}
    {log : (Fin a.m → ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ} {x : (Fin D.dim → ℂ) → Fin n → ℝ}
    {ν : Fin n → ℂ} {forms : (Fin a.m → ZMod K) → D.vectorValuedForms ν Γ k}
    {F : (Fin a.m → ℂ) × (Fin D.dim → ℂ) → D.MatrixVectorPair} (pos : 0 < k) (δ_pos : 0 < δ)
    (isUnipotentExp : Khovanskii.IsUnipotentExp (a.depthTranslation δ) log)
    (hx : D.IsHolomorphicMap x (Metric.ball 0 1)) (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (near : ∀ e ∈ Metric.ball 0 1, ‖F e - (1, 1, e.2)‖ ≤ 256⁻¹)
    (translate : ∀ t v, cuspArg (t, v) ∈ Metric.ball 0 1 →
      let u := a.depthTranslation δ t
      (∃ y, D.IsTranslate u (x v) y) ∧
        D.vectorSlash k u (movingForm forms t).1 (x v) = F (cuspArg (t, v))) :
    ∃ A : D.CuspChart Γ a.m k K, a.region (x '' Metric.closedBall 0 64⁻¹) ⊆ A.coveredSet := by
  -- Express `v = φ (q, w)` by the ratios `w`; there a multiple of `F` is `(C, (1, w))`.
  obtain ⟨φ, C, hφ, hC, normal : ∀ e : _ × _, e ∈ Metric.ball 0 (5 / 8) →
      (e.1, φ e) ∈ Metric.ball 0 1 ∧ ∃ μ : ℂ, μ • F (e.1, φ e) = (C e, 1, e.2), onto⟩ :=
    exists_ratio_coords_of_near hF near
  -- The point with the coordinates `(t, w)` is the translate of its foot `x (φ (q, w))`.
  let u := a.depthTranslation δ
  let foot := x ∘ φ
  have hfoot : D.IsHolomorphicMap foot (Metric.ball 0 (5 / 8)) :=
    hx.comp (hφ.analyticOnNhd_of_finiteDimensional Metric.isOpen_ball)
      fun e he ↦ ((ball_prod_same ..).ge (normal e he).1).2
  have exists_point (e) (he : e ∈ cuspDomain) :
      ∃ y : D.domain, D.IsTranslate (u e.1) (foot (cuspArg e)) y ∧ ∃ μ : ℂ,
        μ • (movingForm forms e.1).1 y = (u e.1 * C (cuspArg e), 1, e.2) := by
    let v := φ (cuspArg e)
    obtain ⟨mem, μ, eq : μ • F (cuspArg (e.1, v)) = (C (cuspArg e), 1, e.2)⟩ := normal _ he
    obtain ⟨⟨y, up⟩, slash : D.vectorSlash k (u e.1) (movingForm forms e.1).1 (x v) =
        F (cuspArg (e.1, v))⟩ := translate e.1 v mem
    -- Undo the slash.
    refine ⟨⟨y, up.1⟩, up, μ * (D.automorphyFactor (u e.1) (x v) ^ k)⁻¹, ?_⟩
    calc _ = μ • ((u e.1, 1) * F (cuspArg (e.1, v))) := by
          rw [← slash, up.mul_vectorSlash (AddChar.val_isUnit ..), mul_smul]
      _ = (u e.1 * C (cuspArg e), 1, e.2) := by rw [← mul_smul_comm, eq, Prod.mk_mul_mk, one_mul]
  have : Nonempty D.domain := ⟨D.basePoint⟩
  choose! point up value using exists_point
  -- Near each `e` it is the translate of a holomorphic foot by analytic parameters.
  have holomorphic : D.IsHolomorphicMap (fun e ↦ (point e).1) cuspDomain := by
    have arg (e : (Fin a.m → ℂ) × (Fin D.dim → ℂ)) : AnalyticAt ℂ cuspArg e :=
      .prod (.pi fun j ↦ ((analyticAt_pi_iff.1 analyticAt_fst j).neg.cexp).div_const) analyticAt_snd
    refine .of_locally fun e he ↦ ?_
    have feet : D.IsHolomorphicMap (foot ∘ cuspArg) {e} :=
      hfoot.comp (forall_eq.2 (arg e)) (mapsTo_singleton.2 he)
    let f (e') := D.translate (u e'.1) (foot (cuspArg e'))
    have hf : D.IsHolomorphicMap f {e} := by
      simp only [f, u, depthTranslation, AddChar.coe_mk] at up ⊢
      exact isHolomorphicMap_translate feet analyticAt_fst.fun_const_smul (up e he)
    have agree : f =ᶠ[nhds e] fun e' ↦ (point e').1 :=
      (isOpen_cuspDomain.eventually_mem he).mono fun e' he' ↦ (up e' he').translate_eq
    exact ⟨f, hf, agree⟩
  refine ⟨{
    log, ν, forms, point, pos, isUnipotentExp
    translation := u
    boundedFactor := C
    boundedHolomorphicOnBall := hC
    isHolomorphicMap_point := holomorphic
    exists_smul_apply_point_eq := value _ }, ?_⟩
  -- For a point `y` of the region, with the foot `x v`, measure the depths in the unit `δ`, and
  -- take the ratios `w` that belong to `v`.
  rintro y ⟨t, ht, _, ⟨v, hv, rfl⟩,
    y_eq : D.IsTranslate (a.translation fun j ↦ I * t j) (x v) y⟩
  let τ (j) : ℂ := t j / δ
  have nonneg (j) : 0 ≤ τ j := by positivity [ht j]
  have small : ‖(cuspArg (τ, ())).1‖ ≤ 8⁻¹ := norm_cuspArg_fst_le fun j ↦ (nonneg j).1
  obtain ⟨w, w_le, rfl⟩ : ∃ w, ‖w‖ ≤ 32⁻¹ ∧ φ (cuspArg (τ, w)) = v :=
    onto _ small v (by simpa using hv)
  have mem : cuspArg (τ, w) ∈ Metric.ball 0 (5 / 8) :=
    mem_ball_zero_iff.2 (max_lt (small.trans_lt (by norm_num)) (w_le.trans_lt (by norm_num)))
  have translation : u τ = a.translation fun j ↦ I * t j :=
    congrArg a.translation (funext fun j ↦ by simp [τ, field])
  -- Both `y` and the point with the coordinates `(τ, w)` are the translate of `x v` by `u τ`.
  have same : (point (τ, w)).1 = y := (up (τ, w) mem).unique (by rwa [translation])
  exact ⟨τ, w, nonneg, w_le, same⟩

variable (size : D.toLieLattice.SizeIn σ s) (base : ‖D.base‖ ≤ σ s) {p : Fin n → ℝ}
  (hp : p ∈ D.domainNormLE (σ s))
include size base hp

/-- A small ball about `p` stays in a bounded part of the domain. In the growth scale `σ`, let `σ s`
bound the structure constants of the Lie lattice and the norms of the base point and of `p` (the
rank is at most `σ.dim s`). Then the ball of radius `1 / σ (s + 24)` about the coordinate of `p`
lies in the image of the chart, and its points have norm at most `σ (s + 29)`. -/
theorem mem_target_of_mem_ball_inv {v : Fin D.dim → ℂ}
    (hv : v ∈ Metric.ball (𝐜.coord p) (σ (s + 24))⁻¹) :
      v ∈ 𝐜.target ∧ ‖𝐜.point v‖ ≤ σ (s + 29) := by
  -- The point `p` is within the factor `κ = σ (s + 17)` of the base point, and the step to `v` is
  -- at most `1 / (2 κ)`.
  have inside : D.HodgeNormsComparable (σ (s + 17)) D.base p :=
    (hodgeNormsComparable_base size base hp.1).mono (by small [hp.2])
  have radius : (D.dim : ℝ) * (2 * σ (s + 17)) ≤ σ (s + 24) := by
    small [D.dim_le_rank.trans size.rank_le]
  have step := calc 𝐜.spectralNorm (v - 𝐜.coord p)
    _ ≤ D.dim * (σ (s + 24) : ℝ)⁻¹ := by
      grw [spectralNorm_fixedChart_le, (mem_ball_iff_norm.1 hv).le]
    _ ≤ (2 * σ (s + 17) : ℝ)⁻¹ := by
      rwa [mul_inv_le_iff₀ (σ.cast_pos _), le_inv_mul_iff₀' (by positivity [σ.cast_pos (s + 17)])]
  obtain ⟨mem, near⟩ :=
    𝐜.hodgeNormsComparable_point_of_mem_segment inside inside (left_mem_segment ..) step
  refine ⟨mem, ?_⟩
  calc ‖𝐜.point v‖ ≤ σ (s + 14) * (4 * σ (s + 17)) := by linarith [near.one_add_norm_le size base]
    _ ≤ σ (s + 29) := by small

omit size base hp in
/-- An explicit matrix function that determines the point: `(1 + ad (Z(y) - Z₀)) ν ≡ -i y` modulo
`𝔭⁺_y`, the `i`-eigenspace of `ad y`, for every `y` in the domain and the fixed vector
`ν = -i y₀ + Z₀`. Here `y₀` is the base point, `Z(y) ∈ 𝔭⁻` is the Harish-Chandra coordinate of `y`,
and `Z₀ ∈ 𝔭⁻` has the coordinates `o`. In fact the left side is `-i y₀ + Z(y)`. The matrix is near
`1` for `Z(y)` near `Z₀`; it is the function that Poincaré series will approximate. -/
theorem Chart.sub_mulVec_mem_pPlus (c : D.Chart) (o : Fin D.dim → ℂ) {y} (hy : y ∈ D.domain) :
    hodgeCocharacter y - (1 + D.ad ℂ (c.basis *ᵥ (c.coord y - o))) *ᵥ
      (hodgeCocharacter D.base + c.basis *ᵥ o) ∈ D.pPlus y := by
  have bracket (v) : ⁅c.basis *ᵥ v, hodgeCocharacter D.base⁆ = c.basis *ᵥ v := by
    rw [← lie_skew, Cocharacter.mem_tangent_iff.1 (c.basis_mulVec_mem v), neg_neg]
  have abelian (v) : ⁅c.basis *ᵥ v, c.basis *ᵥ o⁆ = 0 :=
    (isShort_hodgeCocharacter base_mem_domain).lie_eq_zero_of_mem_tangent (c.basis_mulVec_mem v)
      (c.basis_mulVec_mem o)
  have image : (1 + D.ad ℂ (c.basis *ᵥ (c.coord y - o))) *ᵥ
      (hodgeCocharacter D.base + c.basis *ᵥ o) =
      hodgeCocharacter D.base + D.harishChandraCoord D.base y := by
    rw [add_mulVec, one_mulVec, ad_mulVec, lie_add, bracket, abelian, mulVec_sub,
      c.basis_mulVec_harishChandraCoord hy]
    abel
  exact image ▸ hodgeCocharacter_sub_mem_pPlus hy base_mem_domain

omit hp in
/-- The function that automorphic forms will approximate near a point `p`. Let `σ s` bound lattice
and base point, and `r = 1 / σ (s + 24)`. There are a vector `ν` of `𝔤_ℂ` and a holomorphic function
`h = (F, T)` on the domain, with a matrix `F` and a vector `T = (T₀, T₁, …)` as values, as follows.
* It is a form for the trivial group, of any weight `k`: it has polynomial growth, and
  `F(y) ν ≡ -i T₀(y) y` modulo `𝔭⁺_y`.
* Its norm is at most `σ (s + 29)`.
* At the point with coordinate `𝐜.coord p + r v` it is within `‖v‖ / 512` of `(1, (1, v))`. -/
theorem exists_vectorValuedForms_near (hp : p ∈ D.domain) {r : ℝ}
    (hr : r = (σ (s + 24) : ℝ)⁻¹) :
    ∃ ν, ∃ h ∈ D.vectorValuedForms ν ⊥ k, (∀ y ∈ D.domain, ‖h y‖ ≤ σ (s + 29)) ∧
      ∀ y v, 𝐜.coord y = 𝐜.coord p + r • v → ‖h y - (1, 1, v)‖ ≤ 512⁻¹ * ‖v‖ := by
  -- Add a small linear term `Λ` to `(1, (1, v))`, and read it in the scaled coordinate `u`.
  have r_pos : 0 < r := hr ▸ inv_pos.2 (σ.cast_pos _)
  let u (y) := r⁻¹ • (𝐜.coord y - 𝐜.coord p)
  let Λ : _ →ₗ[ℂ] D.MatrixVectorPair := r • .inl .. ∘ₗ D.ad ℂ ∘ₗ 𝐜.basis.mulVecLin
  have Λ_le (v) : ‖Λ v‖ ≤ 512⁻¹ * ‖v‖ :=
    calc ‖Λ v‖ = r * ‖D.ad ℂ (𝐜.basis *ᵥ v)‖ := by
          simp [Λ, norm_smul, abs_of_pos, r_pos, -Prod.smul_mk]
      _ ≤ r * (σ (s + 2) * (σ (s + 9) * (1 + ‖D.base‖) * (D.dim * ‖v‖))) := by
        grw [size.norm_ad_le_growthScale, ← spectralNorm_fixedChart_le v,
          norm_le_mul_spectralNorm size base_mem_domain (𝐜.basis_mulVec_mem v)]
        rfl
      _ ≤ 512⁻¹ * ‖v‖ := by
        simp only [← mul_assoc _ _ ‖v‖]
        gcongr
        rw [hr, inv_mul_le_iff₀ (σ.cast_pos _), le_mul_inv_iff₀ (by norm_num)]
        small [D.dim_le_rank.trans size.rank_le]
  refine ⟨hodgeCocharacter D.base + 𝐜.basis *ᵥ 𝐜.coord p, fun y ↦ (1, 1, u y) + Λ (u y),
    ⟨fun l ↦ ?moderate, fun y hy ↦ ?congruent, fun γ hγ y hy ↦ ?invariant⟩,
    fun y hy ↦ ?bounded, fun y v eq ↦ ?near⟩
  case invariant => simp [Subgroup.mem_bot.1 hγ, vectorSlash_one hy]
  case congruent =>
    simpa [congruentPairs, Λ, u, smul_smul, r_pos.ne', -map_sub] using
      𝐜.sub_mulVec_mem_pPlus (𝐜.coord p) hy
  case moderate =>
    have entire : Differentiable ℂ fun v ↦ l ((1, 1, v) + Λ v) :=
      l.toContinuousLinearMap.differentiable.comp
      (.add (by fun_prop) Λ.toContinuousLinearMap.differentiable)
    have affine : Differentiable ℂ fun v ↦ r⁻¹ • (v - 𝐜.coord p) := by fun_prop
    exact mem_moderateGrowth_of_mem_growthLE <| 𝐜.comp_coord_mem_growthLE
      ((entire.comp affine).differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ)
  case bounded =>
    have u_le : ‖u y‖ ≤ σ (s + 25) := by
      grw [norm_smul, norm_sub_le, norm_fixedChart_coord_le hy, norm_fixedChart_coord_le hp]
      simpa [hr] using by small
    have model : ‖((1, 1, u y) : D.MatrixVectorPair)‖ ≤ σ (s + 25) := by
      simp [linfty_opNorm_one_le.trans (σ.one_le_cast _), σ.one_le, u_le]
    calc ‖(1, 1, u y) + Λ (u y)‖ ≤ σ (s + 25) + 512⁻¹ * σ (s + 25) := by
          grw [norm_add_le, model, Λ_le, u_le]
      _ ≤ 2 * σ (s + 25) := by linarith [σ.cast_pos (s + 25)]
      _ ≤ σ (s + 29) := by small
  case near => simpa [u, eq, r_pos.ne'] using Λ_le v

/-- **Coordinates near a cusp exist.** Take a small ball about `p` in the Harish-Chandra chart `𝐜`,
and its translates by `exp (i ∑ t_j ad N_j)`, `t_j ≥ 0` (`region`). Some cusp chart covers them
(`CuspChart`, `coveredSet`): there the `t_j` and quotients of forms of weight `4 n² + 2`, with `n`
the rank of the lattice, are coordinates. At this weight Poincaré series approximate bounded
functions. In the
growth scale `σ` let `σ s` bound the structure constants, the base point, the `m` generators of the
cusp and `p`, and `σ.dim s` the rank (`size`, `base`, `small`, `hp`). Then the radius
`1 / σ (s + 400)` serves for every `Γ` contained in the congruence subgroup of level `L ^ 5`, where
`L = σ (s + 140)`; the chart combines `L ^ (2 m)` forms. So level and inverse radius are polynomial
in the data, for bounded rank. -/
theorem Cusp.exists_cuspChart {a : D.Cusp} (small : ‖a.N‖ ≤ σ s)
    {Γ : Subgroup D.aut} (le : Γ ≤ D.congruenceSubgroup (σ (s + 140) ^ 5)) :
    ∃ A : D.CuspChart Γ a.m (4 * n ^ 2 + 2) (σ (s + 140) * σ (s + 140)),
      a.region {x ∈ D.domain | ‖𝐜.coord x - 𝐜.coord p‖ ≤ (σ (s + 400) : ℝ)⁻¹} ⊆ A.coveredSet := by
  -- Approximate a function near `(1, (1, v))` by a moving form. The points `x v`, `‖v‖ < 1`,
  -- fill the ball of radius `r` about `p`, and those with `‖v‖ ≤ 1 / 64` fill the given ball.
  set r : ℝ := (σ (s + 24))⁻¹ with hr
  have r_pos : 0 < r := inv_pos.2 (σ.cast_pos _)
  let x (v) := 𝐜.point (𝐜.coord p + r • v)
  have inside (v) (hv : ‖v‖ < 1) : 𝐜.coord p + r • v ∈ 𝐜.target ∧ ‖x v‖ ≤ σ (s + 29) :=
    mem_target_of_mem_ball_inv size base hp (by simpa [← hr, norm_smul, abs_of_pos, r_pos])
  have hx : D.IsHolomorphicMap x (Metric.ball 0 1) := 𝐜.isHolomorphicMap_point.comp
    (fun _ _ ↦ by fun_prop) fun v hv ↦ (inside v (by simpa using hv)).1
  have fill : {z ∈ D.domain | ‖𝐜.coord z - 𝐜.coord p‖ ≤ (σ (s + 400) : ℝ)⁻¹} ⊆
      x '' Metric.closedBall 0 64⁻¹ := by
    refine fun z ⟨hz, dist_le⟩ ↦ ⟨r⁻¹ • (𝐜.coord z - 𝐜.coord p), ?_, ?_⟩
    · grw [mem_closedBall_zero_iff, norm_smul, dist_le, mul_inv_le_iff₀ (σ.cast_pos _),
        le_inv_mul_iff₀ (by norm_num)]
      simpa [hr] using by small
    · simp [x, r_pos.ne', 𝐜.point_coord hz]
  -- The moving form, translated back, is `F (q, v)`. Here `F` is near `h`, so near `(1, (1, v))`.
  obtain ⟨ν, h, hh, bounded, close⟩ :
      ∃ ν, ∃ h ∈ D.vectorValuedForms ν ⊥ (4 * n ^ 2 + 2), (∀ y ∈ D.domain, ‖h y‖ ≤ σ (s + 29)) ∧
      ∀ y v, 𝐜.coord y = 𝐜.coord p + r • v → ‖h y - (1, 1, v)‖ ≤ 512⁻¹ * ‖v‖ :=
    exists_vectorValuedForms_near size base hp.1 hr
  obtain ⟨f, F, holomorphic,
      near : ∀ e ∈ Metric.ball 0 1, ‖F e - h (x e.2)‖ ≤ (σ (s + 29) : ℝ)⁻¹, translate⟩ :=
    a.exists_movingForm_approx (size.mono (by omega)) (by small) (small.trans (by small)) hx
      (fun v hv ↦ (inside v hv).2) rfl (by small) le hh bounded
  have error (e) (he : e ∈ Metric.ball 0 1) : ‖F e - (1, 1, e.2)‖ ≤ 256⁻¹ :=
    have hv : ‖e.2‖ < 1 := (norm_snd_le e).trans_lt (mem_ball_zero_iff.1 he)
    calc _ ≤ ‖F e - h (x e.2)‖ + ‖h (x e.2) - (1, 1, e.2)‖ :=
          norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ (σ (s + 29) : ℝ)⁻¹ + 512⁻¹ * 1 := by
        grw [near e he, close _ _ (𝐜.coord_point (inside _ hv).1), hv]
      _ ≤ 256⁻¹ := by
        grw [← show (512 : ℝ) ≤ σ (s + 29) by small]
        norm_num
  -- The unit `1 / (π L)` of depth is small.
  have L_pos := σ.cast_pos (s + 140)
  have short : σ (s + 3) * (π * σ (s + 140))⁻¹ ≤ 1 := by
    have large : (σ (s + 3) : ℝ) ≤ σ (s + 140) := by small
    grw [mul_inv_le_iff₀ (by positivity), ← Real.two_le_pi, large]
    linarith
  obtain ⟨log, isUnipotentExp⟩ := a.exists_isUnipotentExp size small (by positivity) short
  obtain ⟨A, covers⟩ := exists_cuspChart_of_near (by omega) (by positivity)
    isUnipotentExp hx holomorphic error translate
  exact ⟨A, fun y ⟨t, ht, z, hz, isTranslate⟩ ↦ covers ⟨t, ht, z, fill hz, isTranslate⟩⟩

end HermitianDatum
