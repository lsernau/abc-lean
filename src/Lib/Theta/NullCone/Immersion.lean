import Lib.Complex.RiemannDomain.Holomorphic
import Lib.Projective.Cone.Basic
import Lib.Theta.Estimates.Wronskian
import Lib.Theta.NullCone.Basic

/-!
# The theta constants immerse Siegel space in projective space

This file compares the Bergman metric of Siegel space with the metric induced by the projective map
given by the theta nulls, the theta constants `θ_a` of level `M`. The genus is `g = |ι|`, and a
tangent vector is a symmetric matrix `B`. Riemann's quartic relation, differentiated twice,
expresses the values of the bilinear form `B` on the Wronskians `Θ_a dΘ_b - Θ_b dΘ_a` of theta
functions through the forms `θ_a dθ_b - θ_b dθ_a` in the theta nulls. At a suitable point of the
torus the Wronskians are large in every direction. So for `4 ∣ M` these forms bound the Bergman
length of `B`, up to a factor that depends on `τ` (`exists_norm_bergmanCoord_le`). In particular
they then vanish only on `B = 0`: the theta nulls immerse Siegel space in projective space
(`isProjectiveImmersionAt_thetaNull`). The bound is used in `Lib.Theta.NullCone.Frame`, the
immersion in `Lib.Theta.NullCone.ModularFamily`.

Reference: Freitag, Salvati Manni, On the variety associated to the ring of theta constants in genus
3, 2019 (abstract, introduction), crediting Igusa, Theta Functions, 1972, and Mumford, Equations
I-II, 1966-67.
-/

open Complex Matrix
open scoped Real Matrix.Norms.Frobenius

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

local notation "∞" => NormedField.toAbsoluteValue ℂ

namespace SiegelSpace

variable (M) in
/-- The theta nulls of a holomorphic map to Siegel space are holomorphic. -/
theorem _root_.RiemannDomain.Holomorphic.thetaNull {X σ : Type} [TopologicalSpace X] [Fintype σ]
    {p : RiemannDomain X (σ → ℂ)} {τ : X → SiegelSpace ι}
    (hτ : p.Holomorphic (fun x ↦ (τ x).coord)) :
    p.Holomorphic (fun x ↦ (τ x).thetaNull M) := by
  simpa using hτ.comp_left fun x ↦ (τ x).analyticAt_thetaNull (M := M)

variable (M) in
/-- The one-forms `θ_a dθ_b - θ_b dθ_a` in the theta nulls of level `M`, evaluated on a tangent
vector at `τ`. They give the derivative of the map from Siegel space to projective space. -/
def thetaNullWedge (τ : SiegelSpace ι) : (Sym2 ι → ℂ) →ₗ[ℂ] ThetaChar ι M × ThetaChar ι M → ℂ :=
  wedge (τ.thetaNull M) ∘ₗ τ.thetaNullDeriv M

open MvPolynomial (X) in
/-- **The heat equation for Wronskians.** The contraction `∑ B_jl ∂_j W_l` of a symmetric matrix `B`
with the derivatives at the origin of the Wronskian `W` of `θ_a` and `θ_b` is `4πi` times the
form `θ_a dθ_b - θ_b dθ_a` in the theta nulls, evaluated on `B`. -/
theorem hasDerivAt_sum_mul_wronskian (τ : SiegelSpace ι) (B : Sym2 ι → ℂ) (a b : ThetaChar ι M) :
    HasDerivAt (fun t : ℝ ↦ ∑ j, (ofSym2 B * τ.wronskian M (t • Pi.single (.inr j) 1)) j (a, b))
      (4 * π * I * τ.thetaNullWedge M B (a, b)) 0 := by
  -- On the real axis `j` the theta series `T P c` with the weight `P` needs no Gaussian factor, and
  -- differentiation multiplies `P` by `2 π i X j`.
  let T (P : MvPolynomial ι ℂ) (c : ThetaChar ι M) := τ.weightedTheta P c.toReal
  have line (P c j) :
      HasDerivAt (fun t : ℝ ↦ T P c ((t : ℂ) • Pi.single j 1)) (2 * π * I * T (X j * P) c 0) 0 := by
    simpa using (τ.hasDerivAt_weightedTheta_line P c.toReal 0 j).comp_ofReal (z := 0)
  let first (j c) := T (X j) c 0
  let second (j l c) := T (X j * X l) c 0
  have entry (j l) : HasDerivAt (fun t : ℝ ↦ τ.wronskian M (t • Pi.single (.inr j) 1) l (a, b))
      ((2 * π * I) ^ 2 *
        (wedge (first j) (first l) (a, b) + wedge (τ.thetaNull M) (second j l) (a, b))) 0 := by
    -- The derivative in `z l` that the Wronskian contains gives one more factor `2 π i`.
    convert (((line 1 a j).fun_mul (line (X l) b j)).fun_sub
      ((line 1 b j).fun_mul (line (X l) a j))).const_mul (2 * π * I) using 1
    · simp [wronskian, wedge_apply, unitaryThetaVector, unitaryTheta, unitaryFactor, fderiv_theta,
        periodMap_single, T, dotProduct, Pi.single_apply, mul_sub, mul_left_comm, theta]
    · simp [wedge_apply, first, second, T, thetaNull]
      ring
  -- In the contraction the first term cancels, since it is antisymmetric in `j` and `l`. The second
  -- derivatives give `dθ`.
  have cancel : ∑ j, ∑ l, B s(j, l) * wedge (first j) (first l) (a, b) = 0 := by
    refine CharZero.neg_eq_self_iff.1 (.trans ?_ Finset.sum_comm)
    simp [← Finset.sum_neg_distrib, ← mul_neg, wedge_apply, Sym2.eq_swap, mul_comm]
  have heat : π * I * ∑ j, ∑ l, B s(j, l) * wedge (τ.thetaNull M) (second j l) (a, b) =
      τ.thetaNullWedge M B (a, b) := by
    simp [thetaNullWedge, wedge_apply, thetaNullDeriv_apply, second, T, mul_sub, Finset.mul_sum,
      mul_left_comm]
  refine .congr_deriv (.fun_sum fun j _ ↦ .fun_sum fun l _ ↦ (entry j l).const_mul (B s(j, l))) ?_
  simp only [mul_left_comm (B _), mul_add (B _), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [cancel, ← heat]
  ring

/-- Let `2 N ∣ M`, and let the columns of `W` be the forms `Θ_a dΘ_b - Θ_b dΘ_a` at a point `x` of
the torus, for the theta functions of level `N`. The entries of `Wᵀ B W` are at most a constant
times `max |θ|²` times the largest value on `B` of a form `θ_a dθ_b - θ_b dθ_a` in the theta nulls
of level `M`. The proof differentiates Riemann's relation at `(x + w, x - w, x + w', x - w')` in `w`
and in `w'`. This writes `-2 ^ g` times an entry as a sum of `4 ^ g` products of two theta values,
a root of unity and `4 π i` times such a form. -/
theorem norm_wronskian_mul_mul_le {N : ℕ} [NeZero N] (dvd : 2 * N ∣ M) (τ : SiegelSpace ι) (x B)
    (p q : ThetaChar ι N × ThetaChar ι N) :
    ‖((τ.wronskian N x)ᵀ * ofSym2 B * τ.wronskian N x) p q‖ ≤
      4 ^ Fintype.card ι * (τ.thetaMax * τ.thetaMax * (4 * π * ‖τ.thetaNullWedge M B‖)) := by
  obtain ⟨k, e, riemann⟩ := τ.riemann_relation_wronskian ((even_two_mul N).trans_dvd dvd)
    (c := fun i ↦ (![p.1, p.2, q.1, q.2] i).raiseLevel M)
    (by simp [ThetaChar.parity_raiseLevel dvd])
  -- Pair the relation for Wronskians at the point `t y j` of the real axis `j` with row `j` of `B`.
  let y (j : ι) : ι ⊕ ι → ℝ := Pi.single (.inr j) 1
  let Θ := τ.unitaryThetaVector N
  set W := τ.wronskian N x
  let A (η) := thetaRootOfUnity M ^ k η * (τ.unitaryThetaVector M (x + x) (e η 0) *
    τ.thetaNull M (e η 1))
  let f (t : ℝ) (j) := 2 ^ Fintype.card ι * (Θ (x + t • y j) p.1 * Θ (x - t • y j) p.2) *
    (ofSym2 B * W) j q
  have relation (t j) :
      f t j = ∑ η, A η * (ofSym2 B * τ.wronskian M (t • y j)) j (e η 2, e η 3) := by
    simpa [vecMul, τ.unitaryThetaVector_raiseLevel, τ.wronskian_raiseLevel,
      dvd_of_mul_left_dvd dvd] using! riemann x (t • y j) x (ofSym2 B j)
  -- Sum over `j` and differentiate at `t = 0`. On the left the Wronskian `p` appears, and on
  -- the right, by the heat equation, the forms in the theta nulls.
  let D : ℂ := -2 ^ Fintype.card ι
  have left : HasDerivAt (fun t ↦ ∑ j, f t j) (D * (Wᵀ * ofSym2 B * W) p q) 0 := by
    refine .congr_deriv
      (.fun_sum fun j _ ↦ ((τ.hasDerivAt_add_mul_sub ..).const_mul _).mul_const _) ?_
    simp [y, D, periodMap_single, Matrix.mul_assoc, Matrix.mul_apply (M := Wᵀ), Finset.mul_sum,
      mul_assoc, W]
  have right : HasDerivAt (fun t ↦ ∑ j, f t j)
      (∑ η, A η * (4 * π * I * τ.thetaNullWedge M B (e η 2, e η 3))) 0 := by
    simp only [relation, Finset.sum_comm (γ := ι), ← Finset.mul_sum]
    exact .fun_sum fun η _ ↦ (τ.hasDerivAt_sum_mul_wronskian ..).const_mul _
  -- Each coefficient `A η` is a root of unity times two theta values.
  have pos := τ.thetaMax_pos
  have A_le (η) : ‖A η‖ ≤ τ.thetaMax * τ.thetaMax := by
    have root : ‖thetaRootOfUnity M‖ = 1 := apply_thetaRootOfUnity ∞
    simp only [A, norm_mul, norm_pow, root, norm_unitaryThetaVector_apply, thetaNull]
    grw [τ.norm_theta_le_thetaMax, τ.norm_theta_le_thetaMax, one_pow, one_mul]
  calc _ ≤ ‖D * (Wᵀ * ofSym2 B * W) p q‖ := by
        simpa [D] using le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
    _ = ‖∑ η, A η * (4 * π * I * τ.thetaNullWedge M B (e η 2, e η 3))‖ := by rw [left.unique right]
    _ ≤ ∑ _η : ThetaChar ι 2, τ.thetaMax * τ.thetaMax * (4 * π * ‖τ.thetaNullWedge M B‖) := by
        refine norm_sum_le_of_le _ fun η _ ↦ norm_mul_le_of_le (A_le η) ?_
        simpa [abs_of_pos Real.pi_pos, Real.pi_pos] using norm_le_pi_norm _ (e η 2, e η 3)
    _ = _ := by simp [← two_mul, pow_mul]

/-- **The forms in the theta nulls bound the Bergman metric.** Let `N` be even with `2 N ∣ M`, and
let `Λ` be the exponential of the error of the naive local height of level `N`. The Bergman length
of a tangent vector `B` is at most `C Λ⁴ / max |θ|²` times the norm of the forms
`θ_a dθ_b - θ_b dθ_a` evaluated on `B`, where `C` depends neither on `τ` nor on `B`. -/
theorem exists_norm_bergmanCoord_le {N : ℕ} [NeZero N] (even : Even N) (dvd : 2 * N ∣ M) :
    ∃ C ≥ 0, ∀ (τ : SiegelSpace ι) B, ‖τ.bergmanCoord B‖ ≤
      C * Real.exp (τ.localHeightError ∞ N) ^ 4 / τ.thetaMax ^ 2 * ‖τ.thetaNullWedge M B‖ := by
  -- Take the Wronskians `W` of level `N` at a point `x` where they are large; let `ρ = Y^{-1/2}`.
  let n := Fintype.card (ThetaChar ι N)
  refine ⟨Fintype.card ι * n ^ 2 * 4 ^ Fintype.card ι * (4 * π), by positivity, fun τ B ↦ ?_⟩
  let ρ := τ.sqrtIm⁻¹
  obtain ⟨x, large⟩ : ∃ x, ∀ z, ‖z ᵥ* ρ‖ * ‖τ.unitaryThetaVector N x‖ ^ 2 ≤
      n * ‖z ᵥ* τ.wronskian N x‖ := τ.exists_norm_le_norm_vecMul_wronskian N
  have pos := τ.thetaMax_pos
  set Λ := Real.exp (τ.localHeightError ∞ N)
  have lower : τ.thetaMax / Λ ≤ ‖τ.unitaryThetaVector N x‖ :=
    (div_le_iff₀' (Real.exp_pos _)).2 (τ.thetaMax_le_exp_localHeightError_mul even x)
  set W := τ.wronskian N x
  let C := n / (τ.thetaMax / Λ) ^ 2
  have vector_le {z : ι → ℂ} {K} (le : ∀ p, ‖(z ᵥ* W) p‖ ≤ K) (i) :
      ‖(z ᵥ* ρ) i‖ ≤ C * K := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    grw [norm_le_pi_norm, lower, large, (pi_norm_le_iff_of_nonempty _).2 le]
  -- By Riemann's relation the entries of `Wᵀ B W` are at most `K`.
  let K := 4 ^ Fintype.card ι * (τ.thetaMax * τ.thetaMax * (4 * π * ‖τ.thetaNullWedge M B‖))
  have value_le (p q) : ‖(Wᵀ * ofSym2 B * W) p q‖ ≤ K := norm_wronskian_mul_mul_le dvd τ x B p q
  -- This bounds the entries of `Wᵀ B ρ = (ρ B W)ᵀ`, and then those of `ρ B ρ`.
  have row_le (p i) : ‖(Wᵀ * ofSym2 B * ρ) p i‖ ≤ C * K := vector_le (value_le p) i
  have symm : Wᵀ * ofSym2 B * ρ = (ρ * ofSym2 B * W)ᵀ := by
    simp [ρ, transpose_nonsing_inv, (isSymm_ofSym2 B).eq, Matrix.mul_assoc]
  rw [symm] at row_le
  have entry_le (i j) : ‖τ.bergmanCoord B i j‖ ≤ C * (C * K) := vector_le (row_le · i) j
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖τ.bergmanCoord B‖ ^ 2
    _ ≤ ∑ _i : ι, ∑ _j : ι, (C * (C * K)) ^ 2 := by grw [frobenius_norm_sq_eq_sum, entry_le]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C, K]
      field

/-- **Immersion.** If `4 ∣ M`, the theta nulls of level `M` immerse Siegel space in projective space
at every point. -/
theorem isProjectiveImmersionAt_thetaNull (dvd : 4 ∣ M) (τ : SiegelSpace ι) :
    IsProjectiveImmersionAt (fun s ↦ (coord.invFun s).thetaNull M) τ.coord := by
  have ne_zero : τ.thetaNull M ≠ 0 := τ.thetaNull_ne_zero_of_even (by grind)
  refine ⟨τ.analyticAt_thetaNull, by simpa using ne_zero, fun B radial ↦ ?_⟩
  obtain ⟨μ, radial⟩ := Submodule.mem_span_singleton.1 radial
  -- The forms `θ_a dθ_b - θ_b dθ_a` vanish on `B`, and they bound its length.
  have forms : τ.thetaNullWedge M B = 0 := by
    simp [thetaNullWedge, thetaNullDeriv, ← radial]
  obtain ⟨C, -, le⟩ := exists_norm_bergmanCoord_le (ι := ι) even_two dvd
  have length : ‖τ.bergmanCoord B‖ ≤ 0 := by simpa [forms] using le τ B
  exact τ.bergmanCoord_injective (by simpa using length)

end SiegelSpace

end
