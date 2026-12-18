import Lib.InnerProduct.Adjointable

/-!
# Operators on Schwartz functions

This file sets up the algebra of differential operators on Schwartz space. Here `E` is a Euclidean
space, `V` a complex Hilbert space, and `SchwartzL2 E V` the space of Schwartz functions `E → V`
with the inner product of `L²`. An operator on it is `Adjointable` if it has a formal adjoint on the
same space; it need not be bounded. The examples are multiplication by a function of temperate
growth (`mul`), derivatives (`deriv`) and constant operators on `V` (`postcomp`). We compute their
adjoints and commutators, such as the Leibniz rule `[∂_v, f] = ∂_v f` (`val_lie_deriv_mul`). The
file is used for elliptic operators in this folder and for the operator `∂̄ + dF ∧` in
`Lib.Hodge.LandauGinzburg.Operators`.
-/

open MeasureTheory SchwartzMap Adjointable Function LineDeriv
open scoped InnerProductSpace ContDiff

namespace MeasureTheory

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] {μ : Measure α} {f : α → V}

/-- The square of the `L²` norm of `f` is the integral of `‖f‖²`. -/
theorem eLpNorm_two_sq (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral two_ne_zero hf

/-- The square of the norm of a class in `L²` is the integral of `‖f‖²`, for any representative
`f`. -/
theorem Lp.eNorm_sq_eq {F : Lp V 2 μ} (eq : F =ᵐ[μ] f) : ‖F‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eNorm_def, eLpNorm_congr_ae eq, eLpNorm_two_sq ((Lp.aestronglyMeasurable F).congr eq)]

end MeasureTheory

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Functions of temperate growth -/

variable (E) in
/-- The functions of temperate growth: the smooth functions `E → ℂ` all of whose derivatives grow at
most polynomially. They form an algebra, closed under complex conjugation, which acts on Schwartz
functions by multiplication. -/
def temperate : StarSubalgebra ℂ (E → ℂ) where
  carrier := {f | f.HasTemperateGrowth}
  mul_mem' := .mul
  add_mem' := .add
  algebraMap_mem' := .const
  star_mem' := Complex.conjCLE.hasTemperateGrowth.comp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-! ### Schwartz functions in `L²` -/

variable (E V) in
/-- The Schwartz functions `E → V` with the inner product and the norm of `L²`, in place of the
Schwartz topology. This is a dense subspace of `L²`, on which differential operators are everywhere
defined. -/
def SchwartzL2 : Type _ := 𝓢(E, V)

namespace SchwartzL2

noncomputable instance : AddCommGroup (SchwartzL2 E V) := inferInstanceAs (AddCommGroup 𝓢(E, V))

noncomputable instance : Module ℂ (SchwartzL2 E V) := inferInstanceAs (Module ℂ 𝓢(E, V))

/-- The underlying Schwartz function. -/
noncomputable def val : SchwartzL2 E V ≃ₗ[ℂ] 𝓢(E, V) := .refl ..

noncomputable instance : NormedAddCommGroup (SchwartzL2 E V) :=
  .induced _ _ ((toLpCLM ℂ V 2 volume).toLinearMap ∘ₗ val.toLinearMap) (injective_toLp 2 volume)

noncomputable instance : InnerProductSpace ℂ (SchwartzL2 E V) := .induced _

/-- The isometric inclusion of the Schwartz functions into `L²`. -/
noncomputable def toL2 : SchwartzL2 E V →ₗᵢ[ℂ] Lp V 2 (volume : Measure E) := ⟨_, fun _ ↦ rfl⟩

theorem coe_toL2 (u : SchwartzL2 E V) : toL2 u =ᵐ[volume] val u := (val u).coeFn_toLp 2 volume

theorem inner_eq (u v : SchwartzL2 E V) : ⟪u, v⟫_ℂ = ∫ x, ⟪val u x, val v x⟫_ℂ :=
  inner_toL2_toL2_eq (val u) (val v) volume

theorem inner_toL2 (u : SchwartzL2 E V) (h : Lp V 2 (volume : Measure E)) :
    ⟪toL2 u, h⟫_ℂ = ∫ x, ⟪val u x, h x⟫_ℂ :=
  integral_congr_ae <| (coe_toL2 u).mono fun x eq ↦ congr(⟪$eq, h x⟫_ℂ)

theorem eNorm_sq_eq (u : SchwartzL2 E V) : ‖u‖ₑ ^ 2 = ∫⁻ x, ‖val u x‖ₑ ^ 2 :=
  Lp.eNorm_sq_eq (coe_toL2 u)

/-- Two adjointable operators on `SchwartzL2 E V` are equal if their values agree at every point. -/
@[ext] theorem ext {X Y : Adjointable (SchwartzL2 E V)} (h : ∀ u x, val (X u) x = val (Y u) x) :
    X = Y :=
  DFunLike.ext _ _ fun u ↦ SchwartzMap.ext (h u)

/-! ### Operators -/

section Lift

variable {X Y : 𝓢(E, V) →L[ℂ] 𝓢(E, V)} (adjoint : ∀ u v, ∫ x, ⟪X u x, v x⟫_ℂ = ∫ x, ⟪u x, Y v x⟫_ℂ)

/-- A continuous operator `X` on Schwartz space with a formal adjoint `Y`, that is, with
`∫ ⟪X u, v⟫ = ∫ ⟪u, Y v⟫` for all `u` and `v`, as an adjointable operator on `SchwartzL2 E V`. -/
noncomputable def ofFormalAdjoint : Adjointable (SchwartzL2 E V) :=
  ofAdjoint (X := val.symm.conj X) (Y := val.symm.conj Y) (by simp [inner_eq, adjoint])

@[simp] theorem val_ofFormalAdjoint (u) : val (ofFormalAdjoint adjoint u) = X (val u) := rfl

@[simp] theorem val_star_ofFormalAdjoint (u) :
    val (star (ofFormalAdjoint adjoint) u) = Y (val u) := by simp [ofFormalAdjoint]

end Lift

/-- The operator `u ↦ f u` of multiplication by a function `f` of temperate growth. Its adjoint is
multiplication by the complex conjugate of `f`. -/
noncomputable def mul : temperate E →⋆ₐ[ℂ] Adjointable (SchwartzL2 E V) :=
  let m (f : temperate E) := smulLeftCLM V f.1
  have apply (f : temperate E) (u x) : m f u x = f.1 x • u x := smulLeftCLM_apply_apply f.2 ..
  { toFun f := ofFormalAdjoint (X := m f) (Y := m (star f)) (by simp [apply, mul_comm])
    map_one' := ext (by simp [apply])
    map_mul' _ _ := ext (by simp [apply, mul_smul])
    map_zero' := ext (by simp [apply])
    map_add' _ _ := ext (by simp [apply, add_smul])
    commutes' _ := ext (apply _ <| val ·)
    map_star' _ := ext (by simp) }

variable (T : V →L[ℂ] V) (v w : E) (f g : temperate E) (u : SchwartzL2 E V)

@[simp] theorem val_mul (x) : val (mul f u) x = f.1 x • val u x :=
  smulLeftCLM_apply_apply f.2 ..

theorem commute_mul : Commute (mul (V := V) f) (mul g) := .map (.all ..) _

/-- The derivative `∂_v` in the direction `v`. Its adjoint is `-∂_v`, by integration by parts. -/
noncomputable def deriv (v : E) : Adjointable (SchwartzL2 E V) :=
  ofFormalAdjoint (X := lineDerivOpCLM ℂ _ v) (Y := -lineDerivOpCLM ℂ _ v) fun f g ↦ by
    simpa [integral_neg, neg_eq_iff_eq_neg, eq_comm] using
      integral_bilinear_lineDerivOp_right_eq_neg_left f g
        (isBoundedBilinearMap_inner (𝕜 := ℂ)).toContinuousLinearMap v

@[simp] theorem val_deriv : val (deriv v u) = ∂_{v} (val u) := rfl

/-- The Leibniz rule: the commutator of `∂_v` with multiplication by `f` is multiplication by
`∂_v f`. -/
theorem val_lie_deriv_mul (x) :
    val (⁅deriv (V := V) v, mul (V := V) f⁆ u) x = fderiv ℝ f.1 x v • val u x := by
  have smooth : ContDiff ℝ ∞ f.1 := f.2.1
  simp [Ring.lie_def, lineDerivOp_apply_eq_fderiv, funext (val_mul f u),
    fderiv_fun_smul (smooth.differentiable (by simp) x) (val u).differentiableAt]

theorem star_deriv : star (deriv (V := V) v) = -deriv v := ext (by simp [deriv])

/-- Derivatives commute, by the symmetry of the second derivative. -/
theorem commute_deriv : Commute (deriv (V := V) v) (deriv w) := ext fun u x ↦ by
  have symmetric : iteratedFDeriv ℝ 2 (val u) x ![v, w] = iteratedFDeriv ℝ 2 (val u) x ![w, v] :=
    (((val u).smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons
  simpa [← iteratedLineDerivOp_eq_iteratedFDeriv, iteratedLineDerivOp_succ_left] using! symmetric

variable [CompleteSpace V]

/-- The operator `u ↦ T ∘ u` on Schwartz functions given by a bounded operator `T` on `V`. It plays
the role of a constant matrix coefficient in a differential operator. -/
noncomputable def postcomp : (V →L[ℂ] V) →⋆ₐ[ℂ] Adjointable (SchwartzL2 E V) :=
  have adjoint (T : V →L[ℂ] V) (u v : 𝓢(E, V)) :
      ∫ x, ⟪postcompCLM T u x, v x⟫_ℂ = ∫ x, ⟪u x, postcompCLM (star T) v x⟫_ℂ := by
    simp [ContinuousLinearMap.star_eq_adjoint, T.adjoint_inner_right]
  { toFun T := ofFormalAdjoint (adjoint T)
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl
    commutes' _ := rfl
    map_star' _ := ext (by simp) }

@[simp] theorem val_postcomp (x) : val (postcomp T u) x = T (val u x) := rfl

theorem commute_postcomp_mul : Commute (postcomp T) (mul f) := ext (by simp)

theorem commute_postcomp_deriv : Commute (postcomp T) (deriv v) := ext fun u x ↦
  have chain := (T.restrictScalars ℝ).hasFDerivAt.comp x ((val u).hasFDerivAt x)
  congr($chain.fderiv v).symm

end SchwartzL2
