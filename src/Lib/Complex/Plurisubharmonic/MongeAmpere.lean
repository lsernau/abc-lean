import Lib.Complex.HermitianNorm
import Lib.Complex.Plurisubharmonic.MaximumPrinciple
import Lib.Complex.RiemannDomain.Sheet

/-!
# Viscosity subsolutions of the complex Monge–Ampère equation

This file gives a meaning to the inequality `det (∂∂̄ w) ≥ c` for a function `w : ℂⁿ → [-∞, ∞]` that
need not be smooth, and shows that it implies plurisubharmonicity. A `C²` function `φ` *touches `w`
from above* at `y` if `w ≤ φ` near `y` and `w y = φ y`. For `c > 0`, we call `w` a *viscosity
subsolution* of `det (∂∂̄ w) = c` at `y` if the Levi form (complex Hessian) at `y` of each such `φ`
is positive definite with determinant at least `c` (`MongeAmpereGE`). We write `|v|² = ∑ |v i|²`.

The main result is that an upper semicontinuous subsolution `w < ∞` of `det (∂∂̄ w) = exp w` is
plurisubharmonic (`RiemannDomain.plurisubharmonic_of_mongeAmpereGE`); it is stated on a Riemann
domain, a space with a local homeomorphism to `ℂⁿ`. The proof is by Harvey and Lawson's restriction
theorem (`plurisubharmonicOn_of_leviFormDiag_nonneg`): to pass from `ℂⁿ` to a holomorphic disc, add
to a test function on the disc a large multiple of the squared distance to its graph. The result is
used in `Lib.BDivisor.CurvatureCriterion`.

Reference: Eyssidieux, Guedj, Zeriahi, *Viscosity solutions to degenerate complex Monge-Ampère
equations*, 2010 (arXiv 1007.0076), §1; Harvey, Lawson, *The restriction theorem for fully nonlinear
subequations*, 2014, Thm 4.2.
-/

open Complex Filter Matrix Metric Set Topology
open scoped ComplexOrder MatrixOrder

namespace SeveralVariables

variable {n : ℕ} {w : (Fin n → ℂ) → EReal} {φ : (Fin n → ℂ) → ℝ} {c : ℝ} {y : Fin n → ℂ}

/-! ### Subsolutions of the Monge–Ampère equation -/

variable (w c y) in
/-- The function `w` is a viscosity subsolution of `det (∂∂̄ w) = c` at `y`: if a `C²` function
touches `w` from above at `y`, and its Levi form `Q` at `y` and a matrix `M` satisfy
`Q (s M) ≤ |s|²` for all row vectors `s`, then `c |det M|² ≤ 1`. For `c > 0` this says that each
such `Q` is positive definite with determinant at least `c`. It stands for `det (∂∂̄ w) ≥ c` when
`w` is not smooth. For example, `w z = |z|²` is a subsolution for `c = 1`. -/
def MongeAmpereGE : Prop :=
  ∀ φ, TouchesFromAbove φ w y → ∀ M : Matrix (Fin n) (Fin n) ℂ,
    (∀ s, leviFormDiag φ y (s ᵥ* M) ≤ normSq s) → c * ‖M.det‖ ^ 2 ≤ 1

/-- The function `u` on a Riemann domain `p` over `ℂⁿ` is a viscosity subsolution of
`det (∂∂̄ u) = c` at `x`, in the coordinates given by the projection. -/
abbrev _root_.RiemannDomain.MongeAmpereGEAt {X : Type*} [TopologicalSpace X]
    (p : RiemannDomain X (Fin n → ℂ)) (u : X → EReal) (c : ℝ) (x : X) : Prop :=
  MongeAmpereGE (u ∘ p.sheet x) c (p x)

/-- A real quadratic form on `ℂⁿ` that is invariant under multiplication by `i` is `v ↦ v* H v` for
a Hermitian matrix `H`. -/
theorem _root_.QuadraticForm.exists_isHermitian {Q : QuadraticForm ℝ (Fin n → ℂ)}
    (hQ : ∀ v, Q (I • v) = Q v) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ∀ v, Q v = (star v ⬝ᵥ H *ᵥ v).re := by
  -- Write `Q` as the diagonal of a Hermitian form `B`. It is antilinear in the first variable; take
  -- its matrix in the standard basis.
  obtain ⟨B, symm, diag⟩ := Q.exists_hermitian hQ
  let S : (Fin n → ℂ) →ₗ⋆[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun u := B u
      map_add' := by simp
      map_smul' c u := LinearMap.ext fun v ↦ by simp [symm (c • u), symm u] }
  have hermitian : S.IsSymm := ⟨fun u v ↦ (symm v u).symm⟩
  let b := Pi.basisFun ℂ (Fin n)
  refine ⟨S.toMatrix₂ b b, (S.isSymm_iff_isHermitian_toMatrix b).1 hermitian, fun v ↦ ?_⟩
  simp [star_dotProduct_toMatrix₂_mulVec, S, b, diag]

namespace MongeAmpereGE

/-- Let `s` be a continuous section of a Riemann domain `p` over a neighbourhood of `y`. If `u` is a
subsolution at `y` when composed with the sheet through `s y` (the local inverse of `p` that passes
through this point), then so is `u ∘ s`. -/
theorem comp_section {X : Type*} [TopologicalSpace X] {p : RiemannDomain X (Fin n → ℂ)}
    {u : X → EReal} {s B} (h : p.MongeAmpereGEAt u c (s y))
    (hs : p.IsSectionOn s B) (hB : B ∈ 𝓝 y) : MongeAmpereGE (u ∘ s) c y := by
  have eq : u ∘ p.sheet (s y) =ᶠ[𝓝 y] u ∘ s := (hs.eventuallyEq_sheet hB).symm.fun_comp u
  rw [RiemannDomain.MongeAmpereGEAt, hs.apply_eq y (mem_of_mem_nhds hB)] at h
  exact fun φ hφ ↦ h φ ⟨hφ.1, eq.trans_le hφ.2, eq.eq_of_nhds.trans hφ.eq⟩

variable (h : MongeAmpereGE w c y)
include h

/-- If `w` is a subsolution of `det (∂∂̄ w) = c` at `y` and `a > 0`, then `a w` is a subsolution at
`y` with `c aⁿ` in place of `c`. -/
theorem const_mul {a : ℝ} (ha : 0 < a) : MongeAmpereGE (a * w ·) (c * a ^ n) y := by
  -- Test `w` by `φ / a` on the rows of `√a M`.
  intro φ hφ M short
  have still_short (s) : leviFormDiag (a⁻¹ * φ ·) y (s ᵥ* ((√a : ℂ) • M)) ≤ normSq s := by
    simpa [leviFormDiag_const_mul, vecMul_smul, QuadraticMap.map_smul, ha.le, ha.ne'] using short s
  calc c * a ^ n * ‖M.det‖ ^ 2 = c * ‖((√a : ℂ) • M).det‖ ^ 2 := by
        simp [mul_pow, mul_assoc, pow_right_comm _ n, ha.le]
    _ ≤ 1 := h _ (hφ.inv_mul ha) _ still_short

/-- Let `w` be a subsolution of `det (∂∂̄ w) = c` at `y`, and let `φ` touch `w` from above at `y`.
If the Levi form of `φ` at `y` is at most `v ↦ v* P v` for a positive definite matrix `P`, then
`c ≤ det P`. -/
theorem le_norm_det (hφ : TouchesFromAbove φ w y) {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef)
    (le : ∀ v, leviFormDiag φ y v ≤ (star v ⬝ᵥ P *ᵥ v).re) : c ≤ ‖P.det‖ := by
  -- Write `P = S* S`, and express the Levi form in the basis of the columns of `S⁻¹`.
  obtain ⟨S, unit, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hP.isStrictlyPositive
  have := unit.invertible
  have short (s) : leviFormDiag φ y (s ᵥ* S⁻¹ᵀ) ≤ normSq s := by
    grw [vecMul_transpose, le, ← normSq_mulVec_eq_re]
    simp
  have det_le : c * ‖S⁻¹ᵀ.det‖ ^ 2 ≤ 1 := h φ hφ _ short
  calc c ≤ ‖S.det‖ ^ 2 := by
        simpa [← div_eq_mul_inv, div_le_one, (isUnit_det_of_invertible S).ne_zero] using det_le
    _ = ‖(star S * S).det‖ := by simp [star_eq_conjTranspose, sq]

/-- Let `w` be a subsolution of `det (∂∂̄ w) = c` at `y`, with `c > 0`. Let `φ` be `C²` at `y`, and
let `w ≤ φ + e` near `y`, with equality at `y`, for an error `e = o(‖· - y‖²)`. Then the Levi form
of `φ` at `y` is `v ↦ |T v|²` for a complex linear map `T` with `|det T|² ≥ c`. -/
theorem exists_leviFormDiag_eq (hc : 0 < c) (hφ : ContDiffAt ℝ 2 φ y) {e}
    (small : e =o[𝓝 y] (‖· - y‖ ^ 2)) (le : ∀ᶠ ξ in 𝓝 y, w ξ ≤ (φ ξ + e ξ : ℝ))
    (eq : w y = (φ y + e y : ℝ)) :
    ∃ T : (Fin n → ℂ) →L[ℂ] Fin n → ℂ,
      c ≤ ‖T.det‖ ^ 2 ∧ ∀ v, leviFormDiag φ y v = normSq (T v) := by
  -- Let `H = H⁺ - H⁻` be the matrix of the Levi form. The test function `φ + ε |· - y|²` has the
  -- matrix `H + ε ≤ H⁺ + ε`. Let `ε → 0`.
  obtain ⟨H, hermitian, form⟩ := QuadraticForm.exists_isHermitian (Q := leviFormDiag φ y)
    fun v ↦ by simp [leviFormDiag_smul_right]
  have bound (ε : ℝ) (hε : 0 < ε) : c ≤ ‖(H⁺ + ε • 1).det‖ := by
    have touches : TouchesFromAbove (fun ξ ↦ φ ξ + ε * normSq (ξ - y)) w y := by
      refine ⟨hφ.add (by fun_prop), ?_,
        by simpa [eq, normSq, -EReal.coe_add] using (small.def hε).self_of_nhds⟩
      filter_upwards [le, small.def hε] with ξ le small
      grw [le, Real.le_norm_self (e ξ), small, norm_pow, norm_norm, norm_sq_le_normSq]
    refine h.le_norm_det touches
      (.posSemidef_add (CFC.posPart_nonneg H).posSemidef (.smul .one hε)) fun v ↦ ?_
    rw [leviFormDiag_add hφ (by fun_prop), leviFormDiag_const_mul, leviFormDiag_normSq_sub, form]
    have difference : (H⁺ - H).PosSemidef := CFC.le_posPart hermitian
    simpa [add_mulVec, sub_mulVec, smul_mulVec, ← ofReal_normSq] using
      difference.re_dotProduct_nonneg v
  have limit : c ≤ ‖H⁺.det‖ := by
    have continuous : ContinuousWithinAt (fun ε : ℝ ↦ ‖(H⁺ + ε • 1).det‖) (Ioi 0) 0 :=
      Continuous.continuousWithinAt (by fun_prop)
    simpa using ge_of_tendsto continuous (eventually_mem_nhdsWithin.mono bound)
  -- So `H⁺` is invertible. As `H⁺ H⁻ = 0`, we have `H ≥ 0`, hence `H = T* T`.
  have unit : IsUnit H⁺ := (isUnit_iff_isUnit_det _).2 (norm_pos_iff.1 (hc.trans_le limit)).isUnit
  have nonneg : 0 ≤ H :=
    (CFC.negPart_eq_zero_iff H hermitian).1 (unit.mul_right_eq_zero.1 (CFC.posPart_mul_negPart H))
  rw [(CFC.posPart_eq_self H).2 nonneg] at limit
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 nonneg
  exact ⟨T.toLin'.toContinuousLinearMap, by simpa [star_eq_conjTranspose, sq] using limit,
    fun v ↦ by simp [form, normSq_mulVec_eq_re]⟩

end MongeAmpereGE

/-! ### The restriction theorem -/

/-- Let the `C²` functions that touch `w` from above at `y` have nonnegative Levi form at `y`. Then
those that touch the function `(t, ξ) ↦ w ξ` on `ℂ × ℂⁿ` from above at a point `(t, y)` have
nonnegative Levi form at that point. -/
theorem leviFormDiag_prod_nonneg {Φ : ℂ × (Fin n → ℂ) → ℝ} {t}
    (nonneg : ∀ φ, TouchesFromAbove φ w y → ∀ v, 0 ≤ leviFormDiag φ y v)
    (hΦ : TouchesFromAbove Φ (w ·.2) (t, y)) (a v) : 0 ≤ leviFormDiag Φ (t, y) (a, v) := by
  -- For `v = 0` the function `Φ (·, y)` touches a constant. Otherwise restrict `Φ` to the graph `σ`
  -- of an affine function whose slope is `a` on `v`.
  obtain rfl | ne := eq_or_ne v 0
  · exact hΦ.le_leviFormDiag (by simpa using laplacianGE_const (w y))
  obtain ⟨f, one⟩ := SeparatingDual.exists_eq_one (R := ℂ) ne
  let σ (ξ) := (t + f (ξ - y) * a, ξ)
  have touches : TouchesFromAbove (Φ ∘ σ) w y := hΦ.comp (g := σ) (by fun_prop) (by simp [σ])
  calc 0 ≤ leviFormDiag (Φ ∘ σ) y v := nonneg _ touches v
    _ = leviFormDiag Φ (t, y) (a, v) := by
      -- Both sides are computed on the line `s ↦ σ (y + s v) = (t + s a, y + s v)`.
      rw [← leviFormDiag_comp_line touches.1, ← leviFormDiag_comp_line hΦ.1]
      simp [σ, one]

/-- **The restriction theorem of Harvey and Lawson, for plurisubharmonic functions.** On an open set
`B ⊆ ℂⁿ` let `w < ∞` be upper semicontinuous, and let each `C²` function that touches `w` from above
at a point of `B` have nonnegative Levi form there. Then `w` is plurisubharmonic on `B`: it is
subharmonic on all holomorphic discs in `B`. -/
theorem plurisubharmonicOn_of_leviFormDiag_nonneg {B : Set (Fin n → ℂ)} (hB : IsOpen B)
    (usc : ∀ ξ ∈ B, UpperSemicontinuousAt w ξ ∧ w ξ ≠ ⊤)
    (nonneg : ∀ ξ ∈ B, ∀ φ, TouchesFromAbove φ w ξ → ∀ v, 0 ≤ leviFormDiag φ ξ v) :
    PlurisubharmonicOn w B := by
  -- Suppose that this fails at the centre of a disc `γ`. Take a function `ψ ≥ w ∘ γ + c |t|²` with
  -- negative Laplacian and equality at `0`, and a small ball `K` of pairs `(t, ξ)` about
  -- `(0, γ 0)`.
  refine fun y hy ↦ ⟨(usc y hy).1, (usc y hy).2, ?_⟩
  rintro γ hγ rfl
  by_contra not
  obtain ⟨ψ, start : w (γ 0) = ψ 0, c, hc, near⟩ := exists_le_sub_mul_norm_sq_of_not_laplacianGE not
  obtain ⟨r, hr, on_ball : ∀ ⦃q⦄, q ∈ closedBall (0, γ 0) r → q.2 ∈ B ∧ AnalyticAt ℂ γ q.1 ∧
      ContDiffAt ℝ 2 ψ q.1 ∧ leviFormDiag ψ q.1 1 < 0 ∧ w (γ q.1) ≤ (ψ q.1 - c * ‖q.1‖ ^ 2 : ℝ)⟩ :=
    nhds_basis_closedBall.eventually_iff.1 <| ((hB.eventually_mem hy).prod_inr_nhds 0).and
      ((hγ.eventually_analyticAt.and near).prod_inl_nhds (γ 0))
  set K := closedBall ((0 : ℂ), γ 0) r
  choose mem analytic smooth levi on_disc using on_ball
  have usc_snd (q) (hq : q ∈ K) : UpperSemicontinuousAt (fun q ↦ w q.2) q ∧ w q.2 ≠ ⊤ :=
    (usc _ (mem hq)).imp_left (·.comp continuousAt_snd)
  -- The function `ψ` exceeds `w ξ` at the boundary points with `ξ = γ t`. So
  -- `Φ = ψ t + A |ξ - γ t|²` does on the whole boundary if `A` is large.
  let penalty (q : ℂ × _) := normSq (q.2 - γ q.1)
  have hpenalty (q) (hq : q ∈ K) : ContDiffAt ℝ 2 penalty q :=
    (analyticAt_snd.sub ((analytic hq).comp analyticAt_fst)).contDiffAt_normSq
  have on_graph : ∀ q ∈ sphere (0, γ 0) r, penalty q = 0 → w q.2 < ψ q.1 := by
    rintro ⟨t, ξ⟩ hq (zero : normSq (ξ - γ t) = 0)
    obtain rfl : ξ = γ t := by simpa [zero, sub_eq_zero] using norm_sq_le_normSq (ξ - γ t)
    have ne : t ≠ 0 := fun zero ↦ by simp [zero, hr.ne] at hq
    exact (on_disc hq.le).trans_lt (EReal.coe_lt_coe (sub_lt_self _ (by positivity)))
  obtain ⟨A, boundary⟩ : ∃ A : ℝ, ∀ q ∈ sphere (0, γ 0) r, w q.2 < (ψ q.1 + A * penalty q : ℝ) :=
    ((isCompact_sphere ..).eventually_lt_add_mul_of_lt_on_zeroSet (usc_snd · ·.le)
      (fun q hq ↦ (smooth hq.le).fst'.continuousAt)
        (hpenalty · ·.le |>.continuousAt) (fun _ ↦ normSq_nonneg _)
      on_graph).exists
  let Φ (q : ℂ × _) := ψ q.1 + A * penalty q
  have hΦ (q) (hq : q ∈ K) : ContDiffAt ℝ 2 Φ q :=
    (smooth hq).fst'.add (contDiffAt_const.mul (hpenalty q hq))
  -- At the centre `Φ` meets `w`. So some `Φ + a` touches `w` from above at an interior point.
  have centre : Φ (0, γ 0) ≤ w (γ 0) := by simpa [Φ, penalty, normSq] using start.ge
  obtain ⟨⟨t, ξ⟩, hq, a, touches : TouchesFromAbove (Φ · + a) (w ·.2) (t, ξ)⟩ :=
    (isCompact_closedBall ..).exists_touchesFromAbove usc_snd hΦ
      (boundary · <| frontier_closedBall_subset_sphere ·) (mem_closedBall_self hr.le) centre
  -- On the translate `g` of the graph of `γ` through this point the penalty is constant, so
  -- `Φ` has the negative Laplacian of `ψ`.
  let g (s) := (s, γ s + (ξ - γ t))
  have hg : AnalyticAt ℂ g t := analyticAt_id.prod ((analytic hq).add analyticAt_const)
  apply lt_irrefl (0 : ℝ)
  calc 0 ≤ leviFormDiag (Φ · + a) (t, ξ) (fderiv ℂ g t 1) :=
        leviFormDiag_prod_nonneg (nonneg ξ (mem hq)) touches _ _
    _ = leviFormDiag (Φ ∘ g) t 1 := by
        simpa [g] using (leviFormDiag_comp_right (by simpa [g] using hΦ _ hq) hg 1).symm
    _ < 0 := by simpa [Φ, g, penalty, Function.comp_def] using levi hq

/-- **Subsolutions of `det (∂∂̄ u) = exp u` are plurisubharmonic.** On a Riemann domain `p` over
`ℂⁿ` let `u < ∞` be upper semicontinuous. Suppose that, for each point `x` and each real `a ≤ u x`,
the function `u` is a viscosity subsolution of `det (∂∂̄ u) = exp a` at `x`, in the local
coordinates given by `p`. Then `u` is plurisubharmonic. -/
theorem _root_.RiemannDomain.plurisubharmonic_of_mongeAmpereGE {X : Type*} [TopologicalSpace X]
    {p : RiemannDomain X (Fin n → ℂ)} {u : X → EReal} (usc : UpperSemicontinuous u)
    (finite : ∀ x, u x ≠ ⊤)
    (equation : ∀ {x} {a : ℝ}, a ≤ u x → p.MongeAmpereGEAt u a.exp x) :
    p.Plurisubharmonic u := fun x ↦ by
  -- On the sheet `s` through `x` it is enough that all functions touching `u ∘ s` from above have a
  -- nonnegative Levi form.
  set s := p.sheet x
  have nonneg (ξ) (hξ : ξ ∈ s.source) (φ) (hφ : TouchesFromAbove φ (u ∘ s) ξ) (v) :
      0 ≤ leviFormDiag φ ξ v := by
    -- The function has the finite value `φ ξ`, so it is a subsolution at `ξ`.
    have subsolution : MongeAmpereGE (u ∘ s) (φ ξ).exp ξ :=
      (equation hφ.eq.ge).comp_section (p.isSectionOn_sheet x) (s.open_source.mem_nhds hξ)
    -- So the Levi form of `φ`, which touches with the error `e = 0`, is a square norm `|T v|²`.
    obtain ⟨T, -, form : ∀ v, leviFormDiag φ ξ v = normSq (T v)⟩ :=
      subsolution.exists_leviFormDiag_eq (Real.exp_pos _) hφ.1
        (Asymptotics.isLittleO_zero ..) (by simpa using hφ.2) (by simpa using hφ.eq)
    exact form v ▸ normSq_nonneg _
  exact plurisubharmonicOn_of_leviFormDiag_nonneg s.open_source
    (fun ξ hξ ↦ ⟨(usc _).comp (s.continuousAt hξ), finite _⟩) nonneg _ (p.mem_sheet_source x)

end SeveralVariables
