import Lib.Polynomial.Norm.Growth
import Lib.Analysis.Fourier.Torus
import Lib.Analysis.Fourier.GaussianSum
import Lib.Complex.Holomorphic.Montel
import Lib.Theta.SiegelSpace.Coordinates

/-!
# Theta series: convergence, periodicity and holomorphy

This file proves the basic analytic properties of Riemann's theta functions with characteristics.
For `τ` in Siegel space of genus `g`, `z ∈ ℂ^g` and a real characteristic `x = (a, b)`, the function
`theta` is `θ(τ; x; z) = e(-a·b/2) ∑ e(u·τu/2 + u·(z + b))`, summed over `u ∈ ℤ^g + a`, where
`e(t) = exp(2πi t)`. In `weightedTheta`, defined here, each term is also multiplied by a polynomial
`P(u)`.

The terms decay like a Gaussian, so they have a summable majorant near every `(τ, x, z)`. Hence the
series is jointly holomorphic in `(τ, z)` (`differentiableOn_weightedTheta`) and can be
differentiated term by term (`hasDerivAt_weightedTheta`), which gives the heat equation. An integral
shift of the characteristic multiplies `θ` by a number of modulus one (`theta_add_intCast`). The
same holds for a shift of `z` by a period once `θ` is multiplied by a Gaussian factor; this product
is the *unitary theta function* (`unitaryTheta`). The theta functions of finite level and those on
mixed domains are built on these facts.

Reference: Mumford, Tata Lectures on Theta I, 1983, ch. II §1; Igusa, Theta Functions, 1972.
-/

open Complex Matrix
open scoped Real

noncomputable section

variable {ι : Type} [Fintype ι]

open MvPolynomial (X)

/-! ### Convergence -/

namespace SiegelSpace

variable (τ : SiegelSpace ι)

/-- The term of index `u = n + a` has absolute value `exp (-π (u·Yu + 2 u·Im z))`, where `Y = Im
τ`. -/
theorem norm_thetaTerm (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (n : ι → ℤ) :
    ‖τ.thetaTerm x z n‖ = Real.exp (-π *
      ((Int.cast ∘ n + x ∘ .inl) ⬝ᵥ τ.imPart *ᵥ (Int.cast ∘ n + x ∘ .inl) +
        2 * ((Int.cast ∘ n + x ∘ .inl) ⬝ᵥ im ∘ z))) := by
  simp [thetaTerm, norm_exp, dotProduct, mulVec, imPart]

/-- The term of index `u = n + a` of the theta series with characteristic `x = (a, b)`, multiplied
by the value `P(u)` of a polynomial. -/
@[simp] abbrev weightedTerm (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (n : ι → ℤ) : ℂ :=
  P.eval (fun j => (n j + x (.inl j) : ℂ)) * τ.thetaTerm x z n

omit τ in
/-- The terms of the theta series weighted by a polynomial `P` have a summable majorant that is
valid whenever `Im τ ≥ s > 0` and `‖x‖, ‖z‖ ≤ R`. -/
theorem exists_summable_majorant_of_le_imPart (P : MvPolynomial ι ℂ) {s : ℝ} (hs : 0 < s)
    (R : ℝ) : ∃ b : (ι → ℤ) → ℝ, Summable b ∧ ∀ (τ : SiegelSpace ι) x z,
      (∀ v, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ τ.imPart *ᵥ v) → ‖(x, z)‖ ≤ R →
        ∀ n, ‖τ.weightedTerm P x z n‖ ≤ b n := by
  -- The term of index `u = a + n` is at most a constant times
  -- `exp ((d + 2 π R) ∑ |uⱼ|) exp (-π u·Yu)`, where `Y = Im τ`.
  obtain ⟨K, hK, eval_le⟩ := (P.isBigO_eval le_rfl fun ξ ↦ ξ).exists_pos
  set d := P.totalDegree
  obtain ⟨b, hb, -, le_b⟩ :=
    Real.exists_summable_gaussian_translate_le (ι := ι) hs (d + 2 * π * R) R
  refine ⟨(K * b ·), hb.mul_left K, fun τ x z hτ near n => ?_⟩
  obtain ⟨hx, hz⟩ : ‖x‖ ≤ R ∧ ‖z‖ ≤ R := max_le_iff.1 near
  -- The polynomial and the linear term of the exponent are bounded through `N = ∑ |uⱼ|`.
  let u : ι → ℝ := Int.cast ∘ n + x ∘ .inl
  let N := ∑ j, |u j|
  have norm_le : ‖u‖ ≤ N := pi_norm_le_sum u
  have poly_le : ‖P.eval fun j => (n j + x (.inl j) : ℂ)‖ ≤ K * Real.exp (d * N) := by
    grw [Asymptotics.isBigOWith_top.1 eval_le, Real.norm_of_nonneg (by positivity),
      Real.exp_nat_mul, ← norm_le, ← Real.add_one_le_exp ‖u‖, add_comm 1]
    simp [Pi.norm_def, u, ← nnNorm_real]
  have linear_le : |u ⬝ᵥ im ∘ z| ≤ N * R := by
    grw [dotProduct, Finset.abs_sum_le_sum_abs, Finset.sum_mul]
    gcongr with j
    grw [abs_mul, Function.comp_apply, abs_im_le_norm, norm_le_pi_norm z, hz]
  have term_le : ‖τ.thetaTerm x z n‖ ≤ Real.exp (2 * π * R * N) * τ.imPart.gaussian u := by
    rw [norm_thetaTerm, Matrix.gaussian, ← Real.exp_add, Real.exp_le_exp]
    linear_combination 2 * π * neg_le_of_abs_le linear_le
  have shift : ‖x ∘ .inl‖ ≤ R := (pi_norm_comp_le x _).trans hx
  calc _ ≤ K * Real.exp (d * N) * (Real.exp (2 * π * R * N) * τ.imPart.gaussian u) :=
        norm_mul_le_of_le poly_le term_le
    _ = K * (Real.exp ((d + 2 * π * R) * N) * τ.imPart.gaussian u) := by
        simp only [add_mul, Real.exp_add, mul_assoc]
    _ ≤ K * b n := by simpa [N, u, hK, add_comm, Pi.add_def] using le_b hτ n _ shift

omit τ in
/-- Let `τ`, `x` and `z` depend continuously on a parameter at `a`. Then the terms of the theta
series weighted by a polynomial `P` have a summable majorant that is valid on a neighbourhood of
`a`. -/
theorem exists_summable_majorant_thetaTerm (P : MvPolynomial ι ℂ) {A : Type} [TopologicalSpace A]
    {τ : A → SiegelSpace ι} {x : A → ι ⊕ ι → ℝ} {z : A → ι → ℂ} {a : A}
    (hτ : ContinuousAt τ a) (hx : ContinuousAt x a) (hz : ContinuousAt z a) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∀ᶠ e in nhds a, ∀ n, ‖(τ e).weightedTerm P (x e) (z e) n‖ ≤ b n := by
  obtain ⟨s, hs, le_imPart⟩ := (τ a).exists_eventually_le_imPart
  obtain ⟨R, bounded⟩ := (hx.prodMk hz).norm.isBoundedUnder_le.eventually_le
  obtain ⟨b, hb, le_b⟩ := exists_summable_majorant_of_le_imPart P hs R
  exact ⟨b, hb, (hτ.eventually le_imPart).mp (bounded.mono fun e near hτ => le_b _ _ _ hτ near)⟩

/-- The theta series weighted by a polynomial `P` converges absolutely. -/
theorem summable_eval_mul_thetaTerm (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) :
    Summable fun n => τ.weightedTerm P x z n := by
  obtain ⟨b, hb, near⟩ := exists_summable_majorant_thetaTerm P (a := τ)
    continuousAt_id continuousAt_const continuousAt_const
  exact hb.of_norm_bounded near.self_of_nhds

/-- The weighted theta series: the theta series with the term of index `u` multiplied by `P(u)`, as
a linear function of the polynomial `P`. For a monomial `P` it is a derivative of `theta` in `z`
divided by a power of `2πi`; for `P = u_j u_k` it is also, up to a constant, a derivative in `τ`. -/
def weightedTheta : MvPolynomial ι ℂ →ₗ[ℂ] (ι ⊕ ι → ℝ) → (ι → ℂ) → ℂ where
  toFun P x z := ∑' n, τ.weightedTerm P x z n
  map_add' P Q := funext₂ fun x z => by
    simp [add_mul, Summable.tsum_add, summable_eval_mul_thetaTerm]
  map_smul' a P := funext₂ fun x z => by simp [tsum_mul_left, mul_assoc]

theorem summable_thetaTerm (x : ι ⊕ ι → ℝ) (z : ι → ℂ) : Summable (τ.thetaTerm x z) := by
  simpa using τ.summable_eval_mul_thetaTerm 1 x z

@[simp] theorem weightedTheta_one (x : ι ⊕ ι → ℝ) (z : ι → ℂ) :
    τ.weightedTheta 1 x z = τ.theta x z := by
  simp [weightedTheta, theta]

/-- A theta constant depends continuously on the period matrix and on the characteristic. -/
theorem continuous_theta_comp {A : Type} [TopologicalSpace A] {τ : A → SiegelSpace ι}
    {x : A → ι ⊕ ι → ℝ} (hτ : Continuous τ) (hx : Continuous x) :
    Continuous fun a => (τ a).theta (x a) 0 := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨b, hb, near⟩ := exists_summable_majorant_thetaTerm 1 (z := fun _ => 0) (a := a)
    hτ.continuousAt hx.continuousAt continuousAt_const
  refine tendsto_tsum_of_dominated_convergence hb (fun n => Continuous.tendsto ?_ a)
    (by simpa using near)
  simp only [thetaTerm]
  fun_prop

open scoped FourierTransform in
/-- Up to a phase, the theta constant with characteristic `(a, b)` is a Fourier series in `b`. -/
theorem theta_elim_eq_mul_tsum (a b : ι → ℝ) : τ.theta (a ⊕ᵥ b) 0 =
    𝐞 (a ⬝ᵥ b / 2) * ∑' n : ι → ℤ, τ.thetaTerm (a ⊕ᵥ 0) 0 n * 𝐞 (∑ i, n i * b i) := by
  rw [theta, ← tsum_mul_left]
  congr! 2 with n
  simp [thetaTerm, Real.fourierChar_apply, ← exp_add, dotProduct, mul_add, add_mul,
    Finset.sum_add_distrib]
  ring_nf

/-! ### Symmetries -/

/-- The sign in `theta_add_intCast` is one for an even multiple `N m` of an integral vector. -/
theorem _root_.Even.neg_one_zpow_nsmul_dotProduct {N : ℕ} (even : Even N) (m : ι ⊕ ι → ℤ) :
    (-1 : ℂ) ^ ((N • m) ∘ .inl ⬝ᵥ (N • m) ∘ .inr) = 1 :=
  Even.neg_one_zpow (Finset.even_sum _ fun j _ => by simp [parity_simps, even])

section

variable [DecidableEq ι]

/-- The symplectic phase `exp(πi E(x, y))`, for the standard symplectic form `E`. It has modulus
one, and is the factor by which translations change unitary theta functions. -/
def _root_.symplecticPhase (x y : ι ⊕ ι → ℝ) : ℂ :=
  exp (π * I * bilinForm (-J ι ℤ) x y)

/-- Adding an integral vector `l = (m, k)` to the characteristic `x` multiplies `θ` by
`(-1)^{m·k} exp(πi E(x, l))`. -/
theorem theta_add_intCast (x : ι ⊕ ι → ℝ) (l : ι ⊕ ι → ℤ) (z : ι → ℂ) :
    τ.theta (x + Int.cast ∘ l) z =
      (-1) ^ (l ∘ .inl ⬝ᵥ l ∘ .inr) * symplecticPhase x (Int.cast ∘ l) * τ.theta x z := by
  -- Shift the index of summation by `m`. Then both terms belong to `u = n + m + a`, and their
  -- exponents differ by `2πi n·k`.
  rw [theta, theta, ← (Equiv.addRight (l ∘ .inl)).tsum_eq (τ.thetaTerm x z), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have index (j) : (n j + (x + Int.cast ∘ l : ι ⊕ ι → ℝ) (.inl j) : ℂ) =
      (n + l ∘ .inl : ι → ℤ) j + x (.inl j) := by
    simp [add_assoc, add_comm (x (.inl j) : ℂ)]
  simp only [thetaTerm, symplecticPhase, Equiv.coe_addRight, index, ← exp_pi_mul_I, ← exp_int_mul,
    ← exp_add]
  refine exp_eq_exp_iff_exists_int.2 ⟨n ⬝ᵥ l ∘ .inr, ?_⟩
  simp only [bilinForm_neg_J, dotProduct, Int.cast_sum, ofReal_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

/-! ### The unitary normalisation -/

/-- The Gaussian factor `exp(πi a·z)` at the point `z = τa + b` with real coordinates `x = (a, b)`.
Multiplied by it, a theta function has an absolute value that is periodic for the lattice. -/
def unitaryFactor (x : ι ⊕ ι → ℝ) : ℂ := exp (π * I * (ofReal ∘ x ∘ .inl ⬝ᵥ τ.periodMap x))

/-- The unitary theta function with characteristic `c`: the value of `θ(τ; c; ·)` at the point
`z = τa + b` with real coordinates `x = (a, b)`, times the Gaussian factor `exp(πi a·z)`. Periods
change it only by factors of modulus one. -/
def unitaryTheta (c x : ι ⊕ ι → ℝ) : ℂ := τ.theta c (τ.periodMap x) * τ.unitaryFactor x

@[simp] theorem _root_.symplecticPhase_ne_zero (x y : ι ⊕ ι → ℝ) : symplecticPhase x y ≠ 0 :=
  exp_ne_zero _

theorem unitaryFactor_ne_zero (x : ι ⊕ ι → ℝ) : τ.unitaryFactor x ≠ 0 := exp_ne_zero _

/-- The unitary theta function with characteristic `c` has at `x` the value
`exp(πi E(c, x)) θ(τ; c + x; 0)`, a theta constant times a symplectic phase. -/
theorem unitaryTheta_eq_symplecticPhase_mul_theta (c x : ι ⊕ ι → ℝ) :
    τ.unitaryTheta c x = symplecticPhase c x * τ.theta (c + x) 0 := by
  -- Complete the square in `u·τu + 2 u·τa`, term by term.
  simp only [unitaryTheta, theta, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  let u (j : ι) : ℂ := n j + c (.inl j)
  let a : ι → ℂ := ofReal ∘ x ∘ .inl
  have point_eq : (fun j => (n j + (c + x) (.inl j) : ℂ)) = u + a := by
    ext j
    simp [u, a, add_assoc]
  simp only [thetaTerm, point_eq, unitaryFactor, symplecticPhase, periodMap_apply, ← exp_add,
    mulVec_add, dotProduct_add, add_dotProduct, τ.isSymm.dotProduct_mulVec_comm (x := a) (y := u)]
  congr 1
  simp only [bilinForm_neg_J, dotProduct, ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [u, a]
  ring

end

/-! ### Holomorphy and the heat equation -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Let the period matrix `τ` and the point `z` be holomorphic functions of a parameter near `e`.
Then a weighted theta series is analytic in the parameter at `e`, and its derivative is the
sum of the derivatives of its terms `F n`. -/
private theorem analyticAt_and_hasSum_fderiv (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ)
    {τ : E → SiegelSpace ι} {z : E → ι → ℂ} {s : Set E} {e : E} (hs : s ∈ nhds e)
    (hτ : DifferentiableOn ℂ (fun e => (τ e).coord) s) (hz : DifferentiableOn ℂ z s) :
    let F (n e) := (τ e).weightedTerm P x (z e) n
    AnalyticAt ℂ (∑' n, F n ·) e ∧
      ∀ v, HasSum (fun n => fderiv ℂ (F n) e v) (fderiv ℂ (∑' n, F n ·) e v) := by
  -- Near `e` the terms are holomorphic and have a summable majorant `b`.
  intro F
  have continuous : ContinuousAt τ e :=
    isOpenEmbedding_coord.isInducing.continuousAt_iff.2 (hτ.continuousOn.continuousAt hs)
  obtain ⟨b, summable, near : ∀ᶠ e in nhds e, ∀ n, ‖F n e‖ ≤ b n⟩ :=
    exists_summable_majorant_thetaTerm P continuous continuousAt_const
      (hz.continuousOn.continuousAt hs)
  have entries (j k) : DifferentiableOn ℂ (fun e => (τ e).val j k) s :=
    differentiableOn_pi.1 hτ s(j, k)
  have holomorphic (n) : DifferentiableOn ℂ (F n) s := by
    simp only [F, weightedTerm, thetaTerm, dotProduct, mulVec]
    fun_prop
  refine SeveralVariables.analyticAt_tsum (b := fun _ => ∑' n, b n) (Filter.inter_mem hs near)
    (fun n => (holomorphic n).mono Set.inter_subset_left) continuousOn_const fun e ⟨_, le⟩ S => ?_
  exact (S.sum_le_sum fun n _ => le n).trans
    (summable.sum_le_tsum S fun n _ => (norm_nonneg _).trans (le n))

/-- A weighted theta series is jointly holomorphic in `(τ, z)`: if both are holomorphic functions on
an open set, then so is its value. -/
theorem differentiableOn_weightedTheta (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ)
    {τ : E → SiegelSpace ι} {z : E → ι → ℂ} {s : Set E} (hs : IsOpen s)
    (hτ : DifferentiableOn ℂ (fun e => (τ e).coord) s) (hz : DifferentiableOn ℂ z s) :
    DifferentiableOn ℂ (fun e => (τ e).weightedTheta P x (z e)) s := fun _ he =>
  (analyticAt_and_hasSum_fderiv P x (hs.mem_nhds he) hτ hz).1.differentiableWithinAt

/-- A theta function is an entire function of `z`. -/
theorem differentiable_theta (x : ι ⊕ ι → ℝ) : Differentiable ℂ (τ.theta x) := by
  simpa [differentiableOn_univ] using! differentiableOn_weightedTheta 1 x isOpen_univ
    (differentiableOn_const τ.coord) differentiableOn_id

variable [DecidableEq ι]

/-- **Termwise differentiation.** The derivative at `t = 0` of the theta series with weight `P`
along the line `(τ + t B, z + t w)` is the theta series with weight `Q P`. Here
`Q = πi X·BX + 2πi w·X`, and `X` is the vector of variables of `P`. This contains the heat
equation. -/
theorem hasDerivAt_weightedTheta (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (B : Sym2 ι → ℂ)
    (w : ι → ℂ) :
    let Q := (π * I) • ∑ j, X j * ∑ k, B s(j, k) • X k + (2 * π * I) • ∑ j, w j • X j
    HasDerivAt (fun t : ℂ => (coord.invFun (τ.coord + t • B)).weightedTheta P x (z + t • w))
      (τ.weightedTheta (Q * P) x z) 0 := by
  -- Along the line the term of index `u` is multiplied by `exp (t πi (u·Bu + 2 u·w))`.
  have near : ∀ᶠ t : ℂ in nhds 0, τ.coord + t • B ∈ Set.range coord :=
    ContinuousAt.eventually_mem (by fun_prop) (isOpen_range_coord.mem_nhds (by simp))
  let u (n : ι → ℤ) (j : ι) : ℂ := n j + x (.inl j)
  let slope (n) := π * I * (u n ⬝ᵥ ofSym2 B *ᵥ u n) + 2 * π * I * (u n ⬝ᵥ w)
  have line (n) :
      (fun t : ℂ => (coord.invFun (τ.coord + t • B)).thetaTerm x (z + t • w) n) =ᶠ[nhds 0]
        fun t => τ.thetaTerm x z n * exp (t * slope n) := by
    filter_upwards [near] with t ht
    have entries : (coord.invFun (τ.coord + t • B)).val = τ.val + t • ofSym2 B :=
      congrArg ofSym2 (Function.invFun_eq ht)
    simp only [thetaTerm, entries, slope, u, ← exp_add, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ring_nf
  -- So its derivative is the term times this slope, which is `Q(u)`. Add up.
  obtain ⟨analytic, termwise⟩ := analyticAt_and_hasSum_fderiv P x
    (z := fun t => z + t • w) near (.congr (by fun_prop) fun _ => Function.invFun_eq) (by fun_prop)
  refine analytic.differentiableAt.hasDerivAt.congr_deriv ((termwise 1).tsum_eq.symm.trans ?_)
  refine tsum_congr fun n => ?_
  simp [(line n).deriv_eq, slope, u, dotProduct, mulVec, mul_comm (w _)]
  ring

/-- Differentiating a weighted theta series in `z j` multiplies its weight by `2πi X j`. -/
theorem hasDerivAt_weightedTheta_line (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (j : ι) :
    HasDerivAt (fun t : ℂ => τ.weightedTheta P x (z + t • Pi.single j 1))
      (2 * π * I * τ.weightedTheta (X j * P) x z) 0 := by
  simpa [Pi.single_apply] using τ.hasDerivAt_weightedTheta P x z 0 (Pi.single j 1)

/-- The partial derivative of `θ` in `z j` is the theta series with weight `2πi X j`. -/
theorem fderiv_theta (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (j : ι) :
    fderiv ℂ (τ.theta x) z (Pi.single j 1) = 2 * π * I * τ.weightedTheta (X j) x z :=
  ((τ.differentiable_theta x z).hasFDerivAt.hasLineDerivAt _).unique
    (by simpa [HasLineDerivAt] using τ.hasDerivAt_weightedTheta_line 1 x z j)

/-- A weighted theta series is an analytic function of the entries of `τ`. -/
theorem analyticAt_weightedTheta (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) :
    AnalyticAt ℂ (fun s => (coord.invFun s).weightedTheta P x z) τ.coord :=
  (analyticAt_and_hasSum_fderiv P x (isOpen_range_coord.mem_nhds ⟨τ, rfl⟩)
    (differentiableOn_id.congr fun _ => Function.invFun_eq) (differentiableOn_const z)).1

end SiegelSpace

end
