import Lib.Projective.Cone.Proportional
import Lib.Theta.LineBundle.Section

/-!
# The unitary normalisation of theta functions

This file identifies the classical theta functions as sections of line bundles on a real torus. Let
`τ` be a point of the Siegel space of genus `g = card ι`, let `x = (a, b)` be the real coordinates
of `z = τ a + b`, and let `E` be the standard symplectic form, whose matrix is `-J ι ℤ`. The unitary
theta function `Θ_c(x)` (`unitaryTheta`) is `θ(τ; c; z)` times the unitary factor `exp(πi a·z)`; it
equals `exp(πi E(c, x)) θ(τ; c + x; 0)`. Level `M` means that the characteristic `c` lies in
`M⁻¹ ℤ^{2g}`.

Each `Θ_c` is a section of type (Chern class) `E` (`isHolomorphicSection_unitaryTheta`), namely the
twisted translate by `c` of `Θ_0` (`unitaryTheta_eq_twistedTranslation`). So the law of the
Heisenberg group says how translations act on the `Θ_c`. Twisted translations by periods multiply
`Θ_c` by a sign and a character (`unitaryTheta_mem_thetaFunctions`). For even `M`, the functions
`Θ_c(M x)` of level `M` are theta functions of type `M² E` (`thetaBasis_mem_thetaFunctions`), since
both disappear. `Lib.Theta.LineBundle.Space` shows that they span this space.

Reference: Shimura, On certain reciprocity-laws for theta functions and modular forms, 1978,
introduction (the function `θ_*`); Mumford, Tata Lectures on Theta III, 1991.
-/

open Matrix Complex Heisenberg
open scoped Real

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace SiegelSpace

variable (τ : SiegelSpace ι) {M N : ℕ} [NeZero M]

variable (N) in
/-- The vector of the unitary theta functions of level `N` at the real coordinates `x`: the theta
functions with characteristics `c / N` at `τ a + b`, times the factor that makes their absolute
values periodic. -/
def unitaryThetaVector (x : ι ⊕ ι → ℝ) (c : ThetaChar ι N) : ℂ := τ.unitaryTheta c.toReal x

variable (M) in
/-- The theta basis: the unitary theta functions of level `M`, evaluated at `M x`. For even `M` they
are a basis of the theta functions of type `M² E`: they span (`exists_eq_sum_thetaBasis`) and have
distinct eigenvalues (`torsionTranslation_row_thetaBasis`). -/
def thetaBasis (x : ι ⊕ ι → ℝ) : ThetaChar ι M → ℂ := τ.unitaryThetaVector M (M • x)

/-- Writing a characteristic of level `N` at a level `M` divisible by `N` does not change its theta
function. -/
theorem unitaryThetaVector_raiseLevel (dvd : N ∣ M) (x : ι ⊕ ι → ℝ) (c : ThetaChar ι N) :
    τ.unitaryThetaVector M x (c.raiseLevel M) = τ.unitaryThetaVector N x c := by
  simp only [unitaryThetaVector, ThetaChar.toReal_raiseLevel dvd]

@[simp] theorem unitaryFactor_zero : τ.unitaryFactor 0 = 1 := by simp [unitaryFactor]

@[simp] theorem unitaryTheta_zero_right (c : ι ⊕ ι → ℝ) : τ.unitaryTheta c 0 = τ.theta c 0 := by
  simp [unitaryTheta]

@[simp] theorem unitaryThetaVector_zero (N : ℕ) : τ.unitaryThetaVector N 0 = τ.thetaNull N :=
  funext fun _ => τ.unitaryTheta_zero_right _

/-- The unitary theta function of characteristic zero at `x` is the theta constant with
characteristic `x`. -/
theorem unitaryTheta_zero_left (x : ι ⊕ ι → ℝ) : τ.unitaryTheta 0 x = τ.theta x 0 := by
  simp [unitaryTheta_eq_symplecticPhase_mul_theta, symplecticPhase]

/-- **Reduction of the characteristic.** For an integer vector `l`, the unitary theta function with
characteristic `l / M` is a power of `exp (2 π i / 2 M²)` times the one of level `M` with
characteristic `l` modulo `M`. The power depends neither on `τ` nor on the point. -/
theorem exists_unitaryTheta_eq_pow_mul (l : ι ⊕ ι → ℤ) : ∃ k : ℕ, ∀ (τ : SiegelSpace ι) x,
    τ.unitaryTheta (l · / M) x = thetaRootOfUnity M ^ k * τ.unitaryThetaVector M x ((↑) ∘ l) := by
  -- Write `l / M = c + m` with `c` reduced. Adding `m` gives a sign and a phase, both such powers.
  obtain ⟨v, congr, hv⟩ := ThetaChar.exists_toReal_eq_div (M := M) ((↑) ∘ l)
  obtain ⟨m, hm⟩ := ZMod.exists_eq_add_nsmul_of_intCast_comp_eq congr
  set c := ThetaChar.toReal (M := M) ((↑) ∘ l)
  have split : (l · / M : _ → ℝ) = c + (↑) ∘ m := funext (by simp [hv, hm, add_div, NeZero.ne M])
  obtain ⟨k, phase⟩ : ∃ k : ℕ, thetaRootOfUnity M ^ k = symplecticPhase c ((↑) ∘ m) :=
    exists_pow_eq_symplecticPhase v (M • m) hv (funext (by simp [NeZero.ne M]))
  obtain ⟨j, -, sign⟩ : ∃ j < 2 * M ^ 2, thetaRootOfUnity M ^ j = (-1) ^ (m ∘ .inl ⬝ᵥ m ∘ .inr) :=
    isPrimitiveRoot_thetaRootOfUnity.eq_pow_of_pow_eq_one (by simp [pow_mul, sq, ← mul_zpow])
  exact ⟨j + k, fun τ x => by
    simp only [unitaryThetaVector, unitaryTheta, split, theta_add_intCast, pow_add, sign, phase,
      mul_assoc, c]⟩

/-! ### Sections -/

/-- The space of theta functions of order `D` on the torus of `τ`: those of type `D E` for the
standard symplectic form `E`, with the semicharacter `1`. For even `D` they are the sections of the
`D`-th power of the line bundle of `θ`. For odd `D` and `g > 0` the constant `1` is not a
semicharacter, and the space is zero. -/
abbrev thetaSpace (D : ℕ) : Submodule ℂ ((ι ⊕ ι → ℝ) → ℂ) :=
  thetaFunctions τ.complexStructure (D • -J ι ℤ)

/-- In a product of theta functions the orders add. -/
instance : SetLike.GradedMonoid τ.thetaSpace := by
  simpa only [one_pow] using gradedMonoid_pow (E := -J ι ℤ) 1

/-- The unitary theta function `Θ_c`, for any real characteristic `c`, is a section whose type is
the standard symplectic form `E`, with matrix `-J`. -/
theorem isHolomorphicSection_unitaryTheta (c : ι ⊕ ι → ℝ) :
    IsHolomorphicSection τ.complexStructure (-J ι ℤ) (τ.unitaryTheta c) := by
  -- The unitary factor is `exp B(x, x)`, where `B((a, b), z) = π i a·z`. The alternating part of
  -- `B` is the type.
  let B : (ι ⊕ ι → ℝ) →ₗ[ℝ] (ι → ℂ) →L[ℂ] ℂ :=
    (π * I) • ∑ j, (LinearMap.proj (.inl j)).smulRight (.proj j)
  have B_eq (x z) : B x z = π * I * (ofReal ∘ x ∘ .inl ⬝ᵥ z) := by simp [B, dotProduct]
  have alternating (x y) :
      π * I * bilinForm (-J ι ℤ) x y = B x (τ.periodMap y) - B y (τ.periodMap x) := by
    rw [τ.bilinForm_neg_J_eq_periodMap, B_eq, B_eq, mul_sub]
  simpa only [B_eq, mul_comm (exp _)] using!
    τ.periodMap.isHolomorphicSection alternating (τ.differentiable_theta c)

/-- The Gaussian factor that makes the modulus of a theta function periodic is real analytic. -/
theorem contDiff_unitaryFactor : ContDiff ℝ ⊤ τ.unitaryFactor := by
  have cast : ContDiff ℝ ⊤ ofReal := ofRealCLM.contDiff
  refine .cexp ?_
  simp only [periodMap_apply, mulVec, dotProduct, Pi.add_apply, Function.comp_apply]
  fun_prop

/-- A unitary theta function is real analytic in the real coordinates of the torus. -/
theorem analyticAt_unitaryTheta (c x : ι ⊕ ι → ℝ) : AnalyticAt ℝ (τ.unitaryTheta c) x :=
  .mul (((τ.differentiable_theta c).analyticAt_of_finiteDimensional _).restrictScalars.comp
    (τ.periodMap.toContinuousLinearEquiv.analyticAt x))
    τ.contDiff_unitaryFactor.contDiffAt.analyticAt

theorem continuous_unitaryThetaVector : Continuous (τ.unitaryThetaVector N) :=
  continuous_pi fun _ => (τ.isHolomorphicSection_unitaryTheta _).continuous

/-! ### Translations -/

/-- The value of `f` at `x + y` is that of its twisted translate by `y` at `x`, up to a phase. -/
theorem apply_add_eq_symplecticPhase_mul (f : (ι ⊕ ι → ℝ) → ℂ) (x y) :
    f (x + y) = symplecticPhase x y * twistedTranslation (-J ι ℤ) y f x := by
  simp [twistedTranslation_apply, symplecticPhase, bilinForm_swap (J_transpose ..) x, ← mul_assoc,
    ← exp_add]

/-- The function `Θ_c` is the twisted translate by `c` of `θ(τ; ·; 0)`. -/
theorem unitaryTheta_eq_twistedTranslation (c) :
    τ.unitaryTheta c = twistedTranslation (-J ι ℤ) c (τ.theta · 0) := by
  ext x
  rw [unitaryTheta_eq_symplecticPhase_mul_theta, twistedTranslation_apply, add_comm,
    symplecticPhase]

/-- The twisted translate of `Θ_c` by `y` is `exp(πi E(c, y)) Θ_{c + y}`, by the law of the
Heisenberg group. -/
theorem twistedTranslation_unitaryTheta (c y) : twistedTranslation (-J ι ℤ) y (τ.unitaryTheta c) =
    symplecticPhase c y • τ.unitaryTheta (c + y) := by
  simp only [unitaryTheta_eq_twistedTranslation, twistedTranslation_twistedTranslation, add_comm,
    symplecticPhase]

/-- The function `Θ_c` is a section of `L(E, χ)`, where `χ l = exp(2πi E(c, l)) (-1) ^ (l₁ · l₂)`
for a period `l = (l₁, l₂)`. -/
theorem unitaryTheta_mem_thetaFunctions (c) :
    τ.unitaryTheta c ∈ thetaFunctions τ.complexStructure (-J ι ℤ) fun l : ι ⊕ ι → ℤ =>
      Circle.exp (2 * π * bilinForm (-J ι ℤ) c ((↑) ∘ l)) * (-1) ^ (l ∘ .inl ⬝ᵥ l ∘ .inr) := by
  -- Its translate is `Θ_{c + l}` times the phase `exp(πi E(c, l))`, which the reduction of `c + l`
  -- to `c` gives once more.
  refine ⟨τ.isHolomorphicSection_unitaryTheta c, fun l => funext fun x => ?_⟩
  rw [twistedTranslation_unitaryTheta]
  simp [unitaryTheta, theta_add_intCast, symplecticPhase, two_mul, add_mul, -map_neg]
  ring_nf

/-- The function `θ(τ; ·; 0) = Θ_0` is a section of `L(E, χ)`, where `χ l = (-1) ^ (l₁ · l₂)`. -/
theorem theta_mem_thetaFunctions : (τ.theta · 0) ∈ thetaFunctions τ.complexStructure (-J ι ℤ)
    fun l : ι ⊕ ι → ℤ => (-1) ^ (l ∘ .inl ⬝ᵥ l ∘ .inr) := by
  simpa [funext τ.unitaryTheta_zero_left] using τ.unitaryTheta_mem_thetaFunctions 0

/-! ### Rational characteristics -/

/-- For even `M`, the semicharacter of a theta function of level `M` is trivial on `M ℤ^{2g}`. -/
theorem exp_mul_neg_one_zpow_nsmul (even : Even M) (c : ThetaChar ι M) (l : ι ⊕ ι → ℤ) :
    Circle.exp (2 * π * bilinForm (-J ι ℤ) c.toReal ((↑) ∘ (M • l))) *
      (-1) ^ ((M • l) ∘ .inl ⬝ᵥ (M • l) ∘ .inr) = 1 := by
  -- For `c = v / M` the number `E(c, M l) = E(v, l)` is an integer.
  obtain ⟨v, -, hv⟩ := c.exists_toReal_eq_div
  have integer : bilinForm (-J ι ℤ) c.toReal ((↑) ∘ (M • l)) = bilinForm (-J ι ℤ) v l := by
    simp [hv, ↓bilinForm_neg_J, dotProduct, ← mul_assoc, NeZero.ne]
  rw [integer, mul_comm (2 * π), Circle.exp_int_mul_two_pi, one_mul]
  exact Circle.ext (by simpa using even.neg_one_zpow_nsmul_dotProduct l)

variable {τ} in
/-- For even `M`, the members of the theta basis are theta functions of type `M² E`. -/
theorem thetaBasis_mem_thetaFunctions (even : Even M) (c : ThetaChar ι M) :
    (τ.thetaBasis M · c) ∈ τ.thetaSpace (M ^ 2) := by
  simpa only [exp_mul_neg_one_zpow_nsmul even] using!
    comp_nsmul_mem_thetaFunctions (τ.unitaryTheta_mem_thetaFunctions c.toReal) M

/-- The twisted translation by the torsion point `e / M` permutes the theta functions of level `M`:
it takes `U_c` to `U_{c + e}` times a power of `exp (2 π i / 2 M²)`, which does not depend on
`τ`. -/
theorem exists_twistedTranslation_unitaryThetaVector_eq (e : ι ⊕ ι → ℤ) (c : ThetaChar ι M) :
    ∃ k : ℕ, ∀ τ : SiegelSpace ι,
      twistedTranslation (-J ι ℤ) (e · / M) (τ.unitaryThetaVector M · c) =
        thetaRootOfUnity M ^ k • (τ.unitaryThetaVector M · (c + (↑) ∘ e)) := by
  -- The translate has the characteristic `(l + e) / M`, where `c = l / M`. Reduce it.
  obtain ⟨l, rfl, hl⟩ := c.exists_toReal_eq_div
  obtain ⟨k, reduce⟩ := exists_unitaryTheta_eq_pow_mul (M := M) (l + e)
  obtain ⟨n, phase⟩ := exists_pow_eq_symplecticPhase l e hl rfl
  have point : ((l + e) · / M : _ → ℝ) = ThetaChar.toReal (M := M) ((↑) ∘ l) + (e · / M : _ → ℝ) :=
    funext (by simp [hl, add_div])
  have residue : ((↑) ∘ (l + e) : ThetaChar ι M) = (↑) ∘ l + (↑) ∘ e := funext (by simp)
  refine ⟨n + k, fun τ => ?_⟩
  calc _ = thetaRootOfUnity M ^ n • τ.unitaryTheta ((l + e) · / M) := by
        simp only [unitaryThetaVector, twistedTranslation_unitaryTheta, phase, point]
    _ = _ := funext (by simp [-Pi.add_apply, reduce, residue, pow_add, mul_assoc])

end SiegelSpace

end
