import Lib.Analysis.Fourier.SchwartzOperator

/-!
# Wave packets and Moyal's identity

This file provides the wave packet transform, which turns estimates at each point of phase space
into estimates in `L²`. Functions go from a Euclidean space `E` to a complex inner product space
`V`. A point `z = (x, η)` of *phase space* `E × E` is a position and a frequency. The *wave packet*
at `z` of a Schwartz function `ψ`, the *window*, is `y ↦ exp (2 π i ⟪y, η⟫) ψ (y - x)`
(`shift z ψ`).

The *wave packet transform* of `h ∈ L²` is the function `z ↦ ⟪shift z ψ, h⟫`. If `V` has finite
dimension, Moyal's identity (`moyal`) computes its `L²` norm, which is `‖ψ‖ ‖h‖` if `V = ℂ`; it is
Plancherel's theorem in `η` for each `x`. For such `V` a sequence converges in `L²` as soon as its
transforms do (`tendsto_of_tendsto_packetTransform`). Conjugation by `shift z` (`recentre z`) turns
`∂_v` into `∂_v + 2 π i ⟪η, v⟫`, and so brings out the symbol of a differential operator.
`Lib.Analysis.Fourier.Regularity` deduces elliptic regularity.

Reference: Folland, Harmonic Analysis in Phase Space, 1989; Córdoba, Fefferman, Wave packets and
Fourier integral operators, 1978; Gröchenig, Foundations of Time-Frequency Analysis, 2001.
-/

open MeasureTheory SchwartzMap Adjointable FourierTransform Filter Topology
open scoped InnerProductSpace Real

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ### The Fourier transform of an integrable function -/

section Integrable

variable [CompleteSpace V] {f g : E → V} (hf : Integrable f)
include hf

/-- Let a function `g` be the Fourier transform of an integrable function `f` in the sense of
distributions. Then it is the Fourier integral of `f` almost everywhere. -/
theorem MeasureTheory.Integrable.fourier_ae_eq (hg : LocallyIntegrable g)
    (weak : ∀ u : 𝓢(E, ℂ), ∫ x, 𝓕 u x • f x = ∫ x, u x • g x) : 𝓕 f =ᵐ[volume] g := by
  -- Test with a function `u`, and move the transform to it by Fubini's theorem.
  have continuous : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
  refine ae_eq_of_integral_contDiff_smul_eq continuous.locallyIntegrable hg
    fun χ smooth compact ↦ ?_
  let u : 𝓢(E, ℂ) :=
    (compact.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp smooth)
  have fubini : ∫ x, 𝓕 u x • f x = ∫ x, u x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      Real.continuous_fourierChar continuous_inner u.integrable hf
  exact fubini.symm.trans (weak u)

/-- **Plancherel's theorem** for the Fourier integral of a function in `L¹` and `L²`. -/
theorem MeasureTheory.Integrable.lintegral_fourier_sq (square : MemLp f 2) :
    ∫⁻ η, ‖𝓕 f η‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  -- The integral agrees with the unitary Fourier transform of `L²`, as both are that of
  -- distributions.
  let F := square.toLp
  have eq : 𝓕 f =ᵐ[volume] (𝓕 F : Lp V 2 volume) :=
    hf.fourier_ae_eq ((Lp.memLp _).locallyIntegrable one_le_two) fun u ↦ by
      refine (integral_congr_ae (EventuallyEq.rfl.smul square.coeFn_toLp.symm)).trans ?_
      simpa using congr($(Lp.fourier_toTemperedDistribution_eq F) u)
  rw [← Lp.eNorm_sq_eq eq.symm, ← Lp.eNorm_sq_eq square.coeFn_toLp]
  exact congr($((Lp.fourierTransformₗᵢ E V).eNorm_map F) ^ 2)

end Integrable

namespace SchwartzL2

local notation "𝒮" => SchwartzL2 E V
local notation "L²" => Lp V 2 (volume : Measure E)

/-! ### Shifts in phase space -/

/-- The *time-frequency shift* by `z = (x, η)`: translation by `x`, followed by multiplication with
the wave `exp (2 π i ⟪y, η⟫)`. It is a unitary operator, and its value at a function `ψ` is the wave
packet of `ψ` at `z`. -/
noncomputable def shift (z : E × E) : Adjointable 𝒮 :=
  mul ⟨fun y ↦ 𝐞 ⟪y, z.2⟫_ℝ,
    Complex.hasTemperateGrowth_exp_mul_I.comp (f := (2 * π * ⟪·, z.2⟫_ℝ)) (by fun_prop)⟩ *
  ofFormalAdjoint (X := compSubConstCLM ℂ z.1) (Y := compSubConstCLM ℂ (-z.1)) fun u v ↦ by
    simpa using (integral_add_right_eq_self (fun y ↦ ⟪u (y - z.1), v y⟫_ℂ) z.1).symm

variable (z : E × E) (ψ u : SchwartzL2 E V)

theorem val_shift (y) : val (shift z u) y = (𝐞 ⟪y, z.2⟫_ℝ : ℂ) • val u (y - z.1) := val_mul ..

theorem shift_mem_unitary : shift z ∈ unitary (Adjointable 𝒮) := by
  constructor <;> ext <;>
    simp [shift, ← map_star, smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]

/-- A shift in phase space preserves the `L²` norm. -/
@[simp] theorem norm_shift : ‖shift z u‖ = ‖u‖ := by
  simpa [(shift_mem_unitary z).1, ← Complex.ofReal_pow] using (re_inner_star_mul (shift z) u).symm

/-- The operator `X` recentred at the point `z` of phase space: the conjugate `U* X U` by the shift
`U = shift z`. It acts on a window as `X` acts on the wave packet at `z`. This is an automorphism of
the star algebra `Adjointable` of the operators that have a formal adjoint. -/
noncomputable def recentre : Adjointable 𝒮 ≃⋆ₐ[ℂ] Adjointable 𝒮 :=
  Unitary.conjStarAlgAut ℂ _ (star ⟨shift z, shift_mem_unitary z⟩)

theorem recentre_eq_iff {X Y : Adjointable 𝒮} : recentre z X = Y ↔ X * shift z = shift z * Y := by
  simpa [recentre, mul_assoc] using!
    (Unitary.toUnits ⟨shift z, shift_mem_unitary z⟩).inv_mul_eq_iff_eq_mul

/-- The operator `X` takes the wave packet of `u` at `z` to the wave packet of `Y u` at `z`, where
`Y` is `X` recentred at `z`. -/
theorem shift_recentre (X : Adjointable 𝒮) : shift z (recentre z X u) = X (shift z u) :=
  congr($((recentre_eq_iff z (X := X)).1 rfl) u).symm

/-- Recentring at `z = (x, η)` turns multiplication by `f` into multiplication by the translate
`g = f (· + x)`. -/
theorem recentre_mul {f g : temperate E} (eq : ∀ y, f.1 y = g.1 (y - z.1)) :
    recentre z (mul (V := V) f) = mul g :=
  (recentre_eq_iff z).2 <| ext <| by simp [val_shift, eq, smul_smul, mul_comm]

/-- Recentring fixes the operator `u ↦ T ∘ u`, for a bounded operator `T` on `V`. -/
theorem recentre_postcomp [CompleteSpace V] (T : V →L[ℂ] V) :
    recentre z (postcomp T) = postcomp T :=
  (recentre_eq_iff z).2 <| ext <| by simp [val_shift]

/-- Recentring at `z = (x, η)` turns the derivative `∂_v` into `∂_v + 2 π i ⟪η, v⟫`. -/
theorem recentre_deriv (v : E) :
    recentre z (deriv (V := V) v) = deriv v + (2 * π * Complex.I * ⟪z.2, v⟫_ℝ) • 1 := by
  -- Differentiate the product of the wave and the translate.
  refine (recentre_eq_iff z).2 <| ext fun u y ↦ ?_
  have wave : HasFDerivAt (fun y ↦ (𝐞 ⟪y, z.2⟫_ℝ : ℂ)) _ y :=
    (Real.hasDerivAt_fourierChar _).hasFDerivAt.comp y
      ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_const z.2 y))
  have leibniz : fderiv ℝ (val (shift z u)) y v = (𝐞 ⟪y, z.2⟫_ℝ : ℂ) •
      (fderiv ℝ (val u) (y - z.1) v + (2 * π * Complex.I * ⟪z.2, v⟫_ℝ) • val u (y - z.1)) := by
    rw [funext (val_shift z u), fderiv_fun_smul wave.differentiableAt (by fun_prop), wave.fderiv,
      fderiv_comp_sub]
    simp [real_inner_comm, smul_smul, mul_comm, mul_left_comm, mul_assoc]
  simpa [val_shift, smul_smul, mul_comm] using! leibniz

/-! ### Moyal's identity -/

/-- The wave packet transform of `h` for the window `ψ`, also called the short-time Fourier
transform: the inner product of `h` with the wave packet at `z`. It measures the part of `h` at that
position and frequency. -/
noncomputable def packetTransform (ψ : 𝒮) (h : L²) (z : E × E) : ℂ := ⟪toL2 (shift z ψ), h⟫_ℂ

local notation "W" => packetTransform

/-- The wave packet transform is bounded, by the Cauchy–Schwarz inequality. -/
theorem norm_packetTransform_le (h : L²) : ‖W ψ h z‖ ≤ ‖ψ‖ * ‖h‖ := by
  simpa using! norm_inner_le_norm (𝕜 := ℂ) (toL2 (shift z ψ)) h

/-- At each position `x` the wave packet transform is the Fourier transform of
`y ↦ ⟪ψ (y - x), h y⟫`. -/
theorem packetTransform_eq_fourier (h : L²) (x η) :
    W ψ h (x, η) = 𝓕 (fun y ↦ ⟪val ψ (y - x), h y⟫_ℂ) η := by
  simp [packetTransform, inner_toL2, val_shift, Real.fourier_eq, Circle.smul_def, mul_comm]

/-- Hölder's inequality for the function `y ↦ ⟪ψ (y - x), h y⟫`. -/
theorem memLp_inner (h : L²) (x p r) [ENNReal.HolderTriple p 2 r] :
    MemLp (fun y ↦ ⟪val ψ (y - x), h y⟫_ℂ) r :=
  MemLp.of_bilin (inner ℂ) 1 ((compSubConstCLM ℂ x (val ψ)).memLp p volume) (Lp.memLp h)
    continuous_inner (by simp [nnNorm_inner_le_nnNorm])

variable [FiniteDimensional ℂ V] (h : Lp V 2 (volume : Measure E))

/-- The wave packet transform `W ψ h` (`packetTransform`) is measurable on phase space. -/
@[fun_prop] theorem measurable_packetTransform : Measurable (W ψ h) := by
  -- The transform is the integral over `y` of a measurable function of `(z, y)`.
  borelize V
  have packet : Measurable fun (z, y) ↦ val (shift z ψ) y := by
    simp only [val_shift]
    exact Continuous.measurable (by fun_prop)
  have joint : Measurable fun (z, y) ↦ ⟪val (shift z ψ) y, h y⟫_ℂ := packet.inner (by fun_prop)
  have integral : W ψ h = fun z ↦ ∫ y, ⟪val (shift z ψ) y, h y⟫_ℂ := funext fun z ↦ inner_toL2 ..
  rw [integral]
  exact joint.stronglyMeasurable.integral_prod_right'.measurable

/-- **Moyal's identity.** For `V` of finite dimension, the square of the `L²` norm of the wave
packet transform is the integral of `|⟪ψ x, h y⟫|²` over all `x` and `y`; for scalar functions this
is `‖ψ‖² ‖h‖²`. -/
theorem moyal : eLpNorm (W ψ h) 2 ^ 2 = ∫⁻ y, ∫⁻ x, ‖⟪val ψ x, h y⟫_ℂ‖ₑ ^ 2 := by
  -- For each `x` the transform is the Fourier transform of a function in `L¹` and `L²`.
  borelize V
  calc _ = ∫⁻ x, ∫⁻ η, ‖W ψ h (x, η)‖ₑ ^ 2 := by
        rw [eLpNorm_two_sq (by fun_prop), Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
    _ = ∫⁻ x, ∫⁻ y, ‖⟪val ψ (y - x), h y⟫_ℂ‖ₑ ^ 2 := lintegral_congr fun x ↦ by
        simpa only [packetTransform_eq_fourier] using (memLp_one_iff_integrable.1
          (memLp_inner ψ h x 2 1)).lintegral_fourier_sq (memLp_inner ψ h x ⊤ 2)
    _ = _ := by
        have window : Measurable (val ψ) := (val ψ).continuous.measurable
        rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
        exact lintegral_congr fun y ↦ lintegral_sub_left_eq_self (‖⟪val ψ ·, h y⟫_ℂ‖ₑ ^ 2) y

/-- For `V` of finite dimension, the wave packet transform is bounded from `L²` of space to `L²` of
phase space. -/
theorem eLpNorm_packetTransform_le : eLpNorm (W ψ h) 2 ≤ ‖h‖ₑ * ‖ψ‖ₑ := by
  -- Square both sides, and use the Cauchy–Schwarz inequality inside Moyal's identity.
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, moyal, mul_pow, eNorm_sq_eq, Lp.eNorm_sq_eq .rfl,
    ← lintegral_lintegral_mul (by fun_prop) (by fun_prop)]
  gcongr with y x
  grw [← mul_pow, eNorm_inner_le_eNorm, mul_comm]

/-- The window `y ↦ χ y • c` for a bump function `χ` at the origin and a vector `c` of `V`. -/
noncomputable def bump (χ : ContDiffBump (0 : E)) (c : V) : 𝒮 := val.symm <|
  χ.hasCompactSupport.smul_right.toSchwartzMap (χ.contDiff.smul (contDiff_const (c := c)))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ V] in
theorem val_bump (χ : ContDiffBump (0 : E)) (c : V) : ⇑(val (bump χ c)) = fun y ↦ χ y • c := rfl

/-- If `V` has finite dimension, the wave packet transforms control the norm: `v i` tends to `h` in
`L²` if for each window its transform tends to that of `h` in `L²` of phase space. -/
theorem tendsto_of_tendsto_packetTransform {v : ℕ → L²}
    (limit : ∀ ψ, Tendsto (fun i ↦ eLpNorm (W ψ (v i) - W ψ h) 2) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 h) := by
  -- Take the windows `χ • e k` for a bump function `χ` and an orthonormal basis `e`. By Moyal's
  -- identity and Parseval's identity in `V` they together preserve the squared norm, up to the
  -- factor `c = ‖χ‖²`.
  borelize V
  let e := stdOrthonormalBasis ℂ V
  let χ : ContDiffBump (0 : E) := default
  let c := ‖bump χ (1 : ℂ)‖ₑ ^ 2
  have ne : bump χ (1 : ℂ) ≠ 0 := fun zero ↦ by
    simpa [val_bump, χ.eventuallyEq_one.eq_of_nhds] using congr(val $zero 0)
  have parseval (v : V) : ∑ k, ‖⟪e k, v⟫_ℂ‖ₑ ^ 2 = ‖v‖ₑ ^ 2 := by
    simpa [ENNReal.ofReal_sum_of_nonneg] using congr(ENNReal.ofReal $(e.sum_sq_norm_inner_right v))
  have isometry (g : L²) : ∑ k, eLpNorm (W (bump χ (e k)) g) 2 ^ 2 = c * ‖g‖ₑ ^ 2 :=
    calc _ = ∑ k, (∫⁻ y, ‖⟪e k, g y⟫_ℂ‖ₑ ^ 2) * c := by
          congr! with k
          rw [moyal, show c = _ from eNorm_sq_eq _,
            ← lintegral_lintegral_mul (by fun_prop) (by fun_prop)]
          simp [val_bump, inner_smul_left_eq_smul, mul_pow, mul_comm]
      _ = _ := by
          rw [← Finset.sum_mul, ← lintegral_finsetSum _ (by fun_prop), Lp.eNorm_sq_eq .rfl]
          simp only [parseval, mul_comm]
  have squares : Tendsto (fun i ↦ c * edist (v i) h ^ 2) atTop (𝓝 0) := by
    have sub (ψ i) : W ψ (v i - h) = W ψ (v i) - W ψ h := funext fun _ ↦ inner_sub_right ..
    simpa [eDist_eq_eNorm_sub, ← isometry, sub] using
      tendsto_finsetSum .univ fun k _ ↦ ENNReal.Tendsto.pow (n := 2) (limit (bump χ (e k)))
  refine EMetric.tendsto_nhds.2 fun ε pos ↦ ?_
  have positive : 0 < c * ε ^ 2 := by simp [c, pos_iff_ne_zero, ne, pos.ne']
  filter_upwards [squares.eventually_lt_const positive] with i lt
  exact (ENNReal.pow_lt_pow_left_iff two_ne_zero).1 (lt_of_mul_lt_mul_left' lt)

end SchwartzL2
