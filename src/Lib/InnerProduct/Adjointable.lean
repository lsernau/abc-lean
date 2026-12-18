import Mathlib

/-!
# Adjointable operators on a pre-Hilbert space

This file sets up an algebra of unbounded operators in which one can compute without tracking
domains. Let `S` be a complex inner product space, not assumed complete; the model is a space of
smooth functions with the `L²` product. A linear operator `X` on `S` is adjointable if it has a
formal adjoint, an operator `X*` on `S` with `⟪X u, v⟫ = ⟪u, X* v⟫`, as differential operators do.
These operators form a star algebra `Adjointable S`, Lassner's `L⁺(S)`. An operator is invertible if
it and its adjoint are surjective (`Adjointable.isUnit_of_surjective`), and the inverses of
operators that are uniformly bounded below depend continuously on a parameter, vector by vector
(`Adjointable.continuousAt_inverse_apply`). The file also defines matrix coefficients. It is the
basis for abstract Hodge theory (`Lib.Hodge.Variation.Harmonic`) and operators on Schwartz
functions.

Reference: Lassner, Topological algebras of operators, 1972; Schmüdgen, Unbounded Operator Algebras
and Representation Theory, 1990, Chapter 2.
-/

open Complex
open scoped InnerProductSpace

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-! ### The star algebra -/

variable (S) in
/-- The subalgebra of the linear operators `X` on `S`, bounded or not, that have a formal adjoint:
an operator `Y` on `S` with `⟪X u, v⟫ = ⟪u, Y v⟫` for all `u` and `v`. -/
def adjointable : Subalgebra ℂ (Module.End ℂ S) where
  carrier := {X | ∃ Y : Module.End ℂ S, ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ}
  mul_mem' := fun ⟨X', hX⟩ ⟨Y', hY⟩ ↦ ⟨Y' * X', by simp [hX, hY]⟩
  add_mem' := fun ⟨X', hX⟩ ⟨Y', hY⟩ ↦ ⟨X' + Y', by simp [hX, hY]⟩
  algebraMap_mem' a := ⟨algebraMap ℂ _ (star a), by simp [mul_comm]⟩

variable (S) in
/-- The star algebra of the linear operators on `S`, bounded or not, that have a formal adjoint on
`S`. The adjoint of `X` is `star X`. The model is the differential operators on Schwartz
functions. -/
def Adjointable : Type _ := adjointable S

namespace Adjointable

noncomputable instance : Ring (Adjointable S) := inferInstanceAs (Ring (adjointable S))

noncomputable instance : Algebra ℂ (Adjointable S) := inferInstanceAs (Algebra ℂ (adjointable S))

instance : FunLike (Adjointable S) S S where
  coe X := X.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance : LinearMapClass (Adjointable S) ℂ S S where
  map_add X := X.1.map_add
  map_smulₛₗ X := X.1.map_smul

instance : IsZeroApply (Adjointable S) where

instance : IsOneApplyEqSelf (Adjointable S) where

instance : IsAddApply (Adjointable S) where

instance : IsSubApply (Adjointable S) where

instance : IsNegApply (Adjointable S) where

instance : IsMulApplyEqComp (Adjointable S) where

instance : IsSMulApply ℂ (Adjointable S) where

@[simp] theorem coe_val (X : Adjointable S) : ⇑X.1 = X := rfl

noncomputable instance : Star (Adjointable S) where
  star X := ⟨X.2.choose, X.1, fun u v ↦ by
    rw [← inner_conj_symm, ← X.2.choose_spec, inner_conj_symm]⟩

variable (X : Adjointable S) {Y : Adjointable S}

/-- The defining property of the adjoint: `⟪u, X* v⟫ = ⟪X u, v⟫`. -/
theorem inner_star_right (u v : S) : ⟪u, star X v⟫_ℂ = ⟪X u, v⟫_ℂ := (X.2.choose_spec u v).symm

/-- The defining property of the adjoint, in the first argument: `⟪X* u, v⟫ = ⟪u, X v⟫`. -/
theorem inner_star_left (u v : S) : ⟪star X u, v⟫_ℂ = ⟪u, X v⟫_ℂ := by
  rw [← inner_conj_symm, inner_star_right, inner_conj_symm]

variable {X}

/-- The adjoint is unique: a map `f` with `⟪X u, v⟫ = ⟪u, f v⟫` for all `u` and `v` is `X*`. -/
theorem star_apply {f : S → S} (adjoint : ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, f v⟫_ℂ) (v : S) :
    star X v = f v :=
  ext_inner_left ℂ fun u ↦ by rw [inner_star_right, adjoint]

section OfAdjoint

variable {X Y : Module.End ℂ S} (adjoint : ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ) (u : S)

/-- A linear operator `X` with a given formal adjoint `Y`, as an adjointable operator. -/
def ofAdjoint : Adjointable S := ⟨X, Y, adjoint⟩

@[simp] theorem ofAdjoint_apply : ofAdjoint adjoint u = X u := rfl

@[simp] theorem star_ofAdjoint_apply : star (ofAdjoint adjoint) u = Y u := star_apply adjoint u

end OfAdjoint

noncomputable instance : StarRing (Adjointable S) where
  star_involutive X := DFunLike.ext _ _ (star_apply X.inner_star_left)
  star_mul _ _ := DFunLike.ext _ _ (star_apply (by simp [inner_star_right]))
  star_add _ _ := DFunLike.ext _ _ (star_apply (by simp [inner_star_right]))

instance : StarModule ℂ (Adjointable S) where
  star_smul _ _ := DFunLike.ext _ _ (star_apply (by simp [inner_star_right, mul_comm]))

/-- Commuting operators can be applied to a vector in either order. -/
theorem _root_.Commute.apply_apply (h : Commute X Y) (u : S) : X (Y u) = Y (X u) := congr($h u)

/-! ### Norms and inverses -/

/-- The real part of `⟪X* X u, u⟫` is `‖X u‖²`. -/
theorem re_inner_star_mul (X : Adjointable S) (u : S) : (⟪(star X * X) u, u⟫_ℂ).re = ‖X u‖ ^ 2 := by
  rw [mul_apply_eq_comp, inner_star_left, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]

/-- If `X` and `X*` are surjective, then `X` has an inverse that is again adjointable. -/
theorem isUnit_of_surjective (hX : Function.Surjective X) (hX' : Function.Surjective ⇑(star X)) :
    IsUnit X := by
  obtain ⟨Y, hY⟩ := X.1.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hX)
  obtain ⟨Y', hY'⟩ := (star X).1.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hX')
  have right (u : S) : X (Y u) = u := congr($hY u)
  have right' (u : S) : star X (Y' u) = u := congr($hY' u)
  have adjoint (u v : S) : ⟪Y u, v⟫_ℂ = ⟪u, Y' v⟫_ℂ := by
    rw [← right' v, inner_star_right, right, right']
  -- The identity `Y X = 1` is the adjoint of `X* Y' = 1`.
  refine isUnit_iff_exists.2
    ⟨ofAdjoint adjoint, Subtype.ext hY, star_injective (DFunLike.ext _ _ fun u ↦ ?_)⟩
  simp [right']

/-- Let the operators `M y` be invertible and uniformly bounded below for `y` near `x`, and let each
`M y u` be continuous at `x`. Then `(M y)⁻¹ w` is continuous in `(y, w)` at `y = x`. -/
theorem continuousAt_inverse_apply {α : Type*} [TopologicalSpace α] {M : α → Adjointable S} {x : α}
    {C : ℝ} (below : ∀ᶠ y in nhds x, IsUnit (M y) ∧ ∀ u, ‖u‖ ≤ C * ‖M y u‖)
    (hM : ∀ u, ContinuousAt (M · u) x) (w : S) :
    ContinuousAt (fun (y, v) ↦ Ring.inverse (M y) v) (x, w) := by
  -- With `u = (M x)⁻¹ w`, the operator `M y` maps `(M y)⁻¹ v - u` to `v - M y u`, which tends to
  -- zero.
  have solves {y} (unit : IsUnit (M y)) (v) : M y (Ring.inverse (M y) v) = v :=
    congr($(Ring.mul_inverse_cancel _ unit) v)
  let u := Ring.inverse (M x) w
  have le : ∀ᶠ p in nhds (x, w), ‖Ring.inverse (M p.1) p.2 - u‖ ≤ C * ‖p.2 - M p.1 u‖ :=
    (below.prod_inl_nhds w).mono fun _ ⟨unit, le⟩ ↦ (le _).trans_eq (by simp [solves unit])
  have continuous : ContinuousAt (fun p : α × S ↦ C * ‖p.2 - M p.1 u‖) (x, w) := by fun_prop
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' le ?_)
  simpa [u, solves below.self_of_nhds.1] using continuous.tendsto

/-- For a linear family `T` of finite dimension, the vectors `T v w` and `(T v)* w` are continuous
in `v`. -/
theorem continuous_apply_and_star {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (T : B →ₗ[ℂ] Adjointable S) (w : S) :
    Continuous (T · w) ∧ Continuous fun v ↦ star (T v) w := by
  constructor <;>
    exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) ⟨⟨_, by simp⟩, by simp [← coe_smul]⟩

/-! ### Matrix coefficients -/

/-- The matrix of the coefficients `⟪a i, X (b j)⟫` of an operator `X` between two families of
vectors, as a linear function of `X`. -/
noncomputable def matrix {m n : Type*} (a : m → S) (b : n → S) :
    Adjointable S →ₗ[ℂ] Matrix m n ℂ where
  toFun X := .of fun i j ↦ ⟪a i, X (b j)⟫_ℂ
  map_add' _ _ := Matrix.ext (by simp)
  map_smul' _ _ := Matrix.ext (by simp)

@[simp] theorem matrix_apply {m n : Type*} (a : m → S) (b : n → S) (i : m) (j : n) :
    matrix a b X i j = ⟪a i, X (b j)⟫_ℂ := rfl

/-- The conjugate transpose of the matrix of `X` is the matrix of `X*`, with the two families
exchanged. -/
theorem conjTranspose_matrix {m n : Type*} (a : m → S) (b : n → S) (X : Adjointable S) :
    (matrix a b X).conjTranspose = matrix b a (star X) :=
  Matrix.ext (by simp [inner_star_right])

end Adjointable
