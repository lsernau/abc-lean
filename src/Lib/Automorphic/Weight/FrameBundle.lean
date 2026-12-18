import Lib.Complex.Holomorphic.LeftInverse
import Lib.LinearAlgebra.Rank.Factorization

/-!
# Sections of a determinant bundle as functions of a frame

This file identifies the two descriptions of an automorphic form: as a function on a domain, and as
a homogeneous function of a basis. Each point `x` of a set has a `d`-dimensional subspace of `ℂⁿ`,
all with one common complement (`SubspaceFrameBundle`). A *frame* at `x` is a basis of the subspace,
written as an `n × d` matrix `B`. Every frame is the *standard frame* at `x` times an invertible
`d × d` matrix. So a function `f` of frames with `f(B u) det(u) ^ k = f(B)` is determined by its
values `F(x)` at the standard frames, and conversely; we call `f` the *lift* of `F` in weight `k`
(`isHomogeneousLift_comp_frame`). A matrix that permutes the subspaces acts on `f` by
substitution, and hence on `F` through a factor of automorphy (`relativeDet_mul_left`). This
is applied to hermitian domains in `Lib.Automorphic.Weight.FrameForm`, and to mixed Shimura data in
`Lib.GradedDatum.Frame`.
-/

open Matrix Set

noncomputable section

/-- A coordinate is an analytic function. With this rule `fun_prop` shows that polynomials in the
entries of a vector or a matrix are analytic. -/
@[fun_prop]
theorem analyticAt_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] (i : ι)
    (x : ι → E) : AnalyticAt ℂ (fun x : ι → E => x i) x :=
  analyticAt_pi_iff.1 analyticAt_id i

/-- A family of `d`-dimensional subspaces of `ℂⁿ` with a common complement, indexed by a subset of
`X`, together with their bases (frames) and one standard basis of each. The simplest example is the
tautological bundle over an affine chart of the Grassmannian. -/
structure SubspaceFrameBundle (X : Type*) (n d : ℕ) where
  /-- The points that have a subspace. -/
  domain : Set X
  /-- The columns of `B` are a basis of the subspace at `x`. -/
  IsFrame : X → (Fin n → Fin d → ℂ) → Prop
  /-- The standard frame at `x`. -/
  frame : X → Fin n → Fin d → ℂ
  /-- The projection along the common complement, in the coordinates that every standard frame gives
  on its subspace. -/
  coframe : Matrix (Fin d) (Fin n) ℂ
  /-- The matrix `coframe` is a left inverse of every standard frame. -/
  dual_mul_frame {x} : x ∈ domain → coframe * of (frame x) = 1
  /-- Different points have different subspaces. -/
  injOn_frame : InjOn frame domain
  /-- The frames at `x` are the products of the standard frame at `x` with invertible matrices. -/
  isFrame_iff x B : IsFrame x B ↔ x ∈ domain ∧
    ∃ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 ∧ of B = of (frame x) * u

namespace SubspaceFrameBundle

variable {X : Type*} {n d k : ℕ} (E : SubspaceFrameBundle X n d)

/-- The determinant of a frame with respect to the standard frame of the same subspace. -/
def relativeDet (B : Fin n → Fin d → ℂ) : ℂ := (E.coframe * of B).det

/-- The function `f` of frames is the lift of `F` in weight `k`: at every frame `B` at `x`,
`f(B) = F(x) / det(B) ^ k`, the determinant being relative to the standard frame at `x`. -/
def IsHomogeneousLift (k : ℕ) (F : X → ℂ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop :=
  ∀ x B, E.IsFrame x B → f B * E.relativeDet B ^ k = F x

variable {E} {x : X} {B : Fin n → Fin d → ℂ} {F G : X → ℂ}
  {f g Φ : (Fin n → Fin d → ℂ) → ℂ}

/-! ### Frames -/

theorem mem_domain (hB : E.IsFrame x B) : x ∈ E.domain := ((E.isFrame_iff x B).1 hB).left

/-- The standard frame at a point of the domain is a frame at that point. -/
theorem isFrame_frame (hx : x ∈ E.domain) : E.IsFrame x (E.frame x) :=
  (E.isFrame_iff _ _).2 ⟨hx, 1, by simp⟩

/-- A frame `B` at `x` is the standard frame at `x` times the square matrix `coframe * B`. -/
theorem frame_mul_dual_mul (hB : E.IsFrame x B) : of (E.frame x) * (E.coframe * of B) = of B := by
  obtain ⟨hx, u, -, eq⟩ := (E.isFrame_iff x B).1 hB
  simp [eq, ← E.coframe.mul_assoc, E.dual_mul_frame hx]

/-- The relative determinant of a frame is nonzero. -/
theorem relativeDet_ne_zero (hB : E.IsFrame x B) : E.relativeDet B ≠ 0 := by
  obtain ⟨hx, u, hu, eq⟩ := (E.isFrame_iff x B).1 hB
  simpa [relativeDet, eq, ← E.coframe.mul_assoc, E.dual_mul_frame hx] using hu

/-- The standard frame at `x` is computed from any frame at `x`. -/
theorem mul_inv_eq_frame (hB : E.IsFrame x B) : (of B * (E.coframe * of B)⁻¹ :) = E.frame x :=
  (congrArg (· * _) (frame_mul_dual_mul hB).symm).trans
    (mul_nonsing_inv_cancel_right _ _ (relativeDet_ne_zero hB).isUnit)

open scoped Matrix.Norms.Operator in
/-- The matrix `B (coframe * B)⁻¹`, which at a frame is the standard frame, is analytic in `B` near
each frame. -/
theorem analyticAt_mul_inv (hB : E.IsFrame x B) :
    AnalyticAt ℂ (fun B : Fin n → Fin d → ℂ => of B * (E.coframe * of B)⁻¹) B := by
  have frame : AnalyticAt ℂ (fun B : Fin n → Fin d → ℂ => of B) B :=
    analyticAt_matrix_iff_pi.2 analyticAt_id
  exact frame.matrix_mul <| (analyticAt_const.matrix_mul frame).matrix_inv
    ((isUnit_iff_isUnit_det _).2 (relativeDet_ne_zero hB).isUnit)

/-- A frame at `x` times an invertible `d × d` matrix is a frame at `x`. -/
theorem isFrame_mul (hB : E.IsFrame x B) {u : Matrix (Fin d) (Fin d) ℂ} (hu : u.det ≠ 0) :
    E.IsFrame x (of B * u :) := by
  obtain ⟨hx, u', hu', eq⟩ := (E.isFrame_iff x B).1 hB
  exact (E.isFrame_iff _ _).2
    ⟨hx, u' * u, by simp [hu, hu'], congr($eq * u).trans (Matrix.mul_assoc ..)⟩

/-- Multiplying on the right by `u` multiplies the relative determinant by `det u`. -/
theorem relativeDet_mul (B : Fin n → Fin d → ℂ) (u : Matrix (Fin d) (Fin d) ℂ) :
    E.relativeDet (of B * u :) = E.relativeDet B * u.det :=
  (congrArg det (Matrix.mul_assoc _ (of B) u).symm).trans (det_mul _ _)

/-- Translating a frame at `x` by `a` multiplies its relative determinant by the factor of
automorphy `j(a, x)`, the relative determinant of the translate of the standard frame at `x`. -/
theorem relativeDet_mul_left (hB : E.IsFrame x B) (a : Matrix (Fin n) (Fin n) ℂ) :
    E.relativeDet (a * of B :) = E.relativeDet (a * of (E.frame x) :) * E.relativeDet B := by
  conv_lhs => rw [← frame_mul_dual_mul hB, ← Matrix.mul_assoc]
  exact relativeDet_mul ..

/-! ### Functions of frames -/

variable (E) in
/-- Every function has a lift in every weight: a frame `B` determines the standard frame
`B (coframe * B)⁻¹` of its subspace, and this determines the point. -/
theorem exists_isHomogeneousLift (k : ℕ) (F : X → ℂ) : ∃ f, E.IsHomogeneousLift k F f := by
  -- Write `F` as a function `Φ` of the standard frame.
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → ℂ, ∀ x : E.domain, Φ (E.frame x) = F x :=
    ⟨_, E.injOn_frame.injective.extend_apply _ 0⟩
  exact ⟨fun B => Φ (of B * (E.coframe * of B)⁻¹ :) / E.relativeDet B ^ k, fun x B hB => by
    simp [mul_inv_eq_frame hB, hΦ ⟨x, mem_domain hB⟩, relativeDet_ne_zero hB]⟩

/-- **Homogeneous functions are lifts.** If `f(B u) det(u) ^ k = f(B)` for all frames `B` and
invertible `u`, then `f` is the lift in weight `k` of its values at the standard frames. -/
theorem isHomogeneousLift_comp_frame (homogeneous : ∀ x B, E.IsFrame x B →
    ∀ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 → f (of B * u :) * u.det ^ k = f B) :
    E.IsHomogeneousLift k (f ∘ E.frame) f := fun x _ hB =>
  (congrArg (f · * _) (frame_mul_dual_mul hB).symm).trans
    (homogeneous x _ (isFrame_frame (mem_domain hB)) _ (relativeDet_ne_zero hB))

variable {κ : Type*} {φ : X → κ → ℂ} {θ : κ → (Fin n → Fin d → ℂ) → ℂ} {P Q : MvPolynomial κ ℂ}

/-- If `θ` is the lift in weight `k` of the vector-valued function `φ`, then
`φ(x) = det(B) ^ k θ(B)` for every frame `B` at `x`. -/
theorem eq_smul_of_isHomogeneousLift (h : ∀ i, E.IsHomogeneousLift k (φ · i) (θ i))
    (hB : E.IsFrame x B) :
    φ x = E.relativeDet B ^ k • (θ · B) :=
  funext fun i => (h i x B hB).symm.trans (mul_comm _ _)

variable (E) in
/-- A sum of lifts of one weight vanishes at a frame at `x` if and only if the sum of the functions
vanishes at `x`. -/
theorem sum_eq_zero_iff_of_isHomogeneousLift {I : Finset κ} {F : κ → X → ℂ}
    (h : ∀ i ∈ I, E.IsHomogeneousLift k (F i) (θ i)) (hB : E.IsFrame x B) :
    ∑ i ∈ I, θ i B = 0 ↔ (∑ i ∈ I, F i) x = 0 := by
  -- The two sums differ by a power of the determinant of the frame.
  simp [← Finset.sum_congr rfl fun i hi => h i hi x B hB, ← Finset.sum_mul, relativeDet_ne_zero hB]

namespace IsHomogeneousLift

variable (h : E.IsHomogeneousLift k F f)
include h

/-- A lift of `F` takes the value `F(x) / det(B) ^ k` at a frame `B` at `x`. -/
theorem eq_div (hB : E.IsFrame x B) : f B = F x / E.relativeDet B ^ k :=
  eq_div_of_mul_eq (pow_ne_zero k (relativeDet_ne_zero hB)) (h x B hB)

/-- A lift of `F` takes the value `F(x)` at the standard frame at `x`. -/
theorem eqOn : EqOn (f ∘ E.frame) F E.domain := fun x hx => by
  simpa [relativeDet, E.dual_mul_frame hx] using h x _ (isFrame_frame hx)

/-- **Lifts are homogeneous**: `f(B u) det(u) ^ k = f(B)` for all frames `B` and invertible `u`. -/
theorem homogeneous (x B) (hB : E.IsFrame x B) (u : Matrix (Fin d) (Fin d) ℂ) (hu : u.det ≠ 0) :
    f (of B * u :) * u.det ^ k = f B := by
  refine mul_right_cancel₀ (pow_ne_zero k (relativeDet_ne_zero hB)) ?_
  rw [h x B hB, ← h x _ (isFrame_mul hB hu), relativeDet_mul]
  ring

/-- A lift of `F` vanishes at all frames at `x` if and only if `F(x) = 0`. -/
theorem forall_eq_zero_iff (hx : x ∈ E.domain) : (∀ B, E.IsFrame x B → f B = 0) ↔ F x = 0 :=
  ⟨fun zero => (h.eqOn hx).symm.trans (zero _ (isFrame_frame hx)),
    fun zero B hB => by simp [h.eq_div hB, zero]⟩

/-- Two functions agree on the domain if and only if their lifts agree on all frames. -/
theorem eqOn_iff (h' : E.IsHomogeneousLift k G g) :
    EqOn F G E.domain ↔ ∀ x B, E.IsFrame x B → f B = g B := by
  refine ⟨fun eq x B hB => ?_, fun eq x hx => ?_⟩
  · rw [h.eq_div hB, h'.eq_div hB, eq (mem_domain hB)]
  · exact (h.eqOn hx).symm.trans ((eq x _ (isFrame_frame hx)).trans (h'.eqOn hx))

open scoped Matrix.Norms.Operator in
/-- Let `f` be the lift of `F`, so `f(B) = F(x) / det(B) ^ k` at each frame `B` at `x`. Suppose that
`F(x) = Φ(frame x)` for a function `Φ` of matrices that is analytic at each standard frame
`frame x`. Then `f` is analytic on the set of all frames. -/
theorem analyticOn (hΦ : ∀ x ∈ E.domain, AnalyticAt ℂ Φ (E.frame x) ∧ F x = Φ (E.frame x)) :
    AnalyticOn ℂ f {B | ∃ x, E.IsFrame x B} := by
  -- At a frame `B` the lift is `Φ(B u⁻¹) / det(u) ^ k`, where `u = coframe * B` and `B u⁻¹` is the
  -- standard frame. Both `B u⁻¹` and `det u` are analytic in `B`.
  refine .congr (f := fun B : Fin n → Fin d → ℂ =>
      Φ (of B * (E.coframe * of B)⁻¹ :) / E.relativeDet B ^ k)
    (fun B ⟨x, hB⟩ => AnalyticAt.analyticWithinAt ?_) fun B ⟨x, hB⟩ => by
      rw [h.eq_div hB, (hΦ x (mem_domain hB)).2, ← mul_inv_eq_frame hB]
  have standard : AnalyticAt ℂ (fun B i j => (of B * (E.coframe * of B)⁻¹) i j) B :=
    analyticAt_matrix_iff_pi.1 (analyticAt_mul_inv hB)
  have determinant : AnalyticAt ℂ E.relativeDet B := analyticAt_det fun i j => by
    simp only [Matrix.mul_apply, of_apply]
    fun_prop
  exact ((hΦ x (mem_domain hB)).1.comp_of_eq standard (mul_inv_eq_frame hB)).div
    (determinant.pow k) (pow_ne_zero k (relativeDet_ne_zero hB))

end IsHomogeneousLift

/-- Let `f` lift `F` in weight `k j`, let `θ` lift `φ` in weight `k`, and let `P` and `Q` be
homogeneous of degrees `e + j` and `e`. Then `f Q(θ) = P(θ)` on all frames if and only if
`F Q(φ) = P(φ)` on the domain. -/
theorem IsHomogeneousLift.forall_mul_eval_eq_iff {e j : ℕ} (h : E.IsHomogeneousLift (k * j) F f)
    (hθ : ∀ i, E.IsHomogeneousLift k (φ · i) (θ i)) (hP : P.IsHomogeneous (e + j))
    (hQ : Q.IsHomogeneous e) : (∀ x B, E.IsFrame x B → f B * Q.eval (θ · B) = P.eval (θ · B)) ↔
      ∀ x ∈ E.domain, F x * Q.eval (φ x) = P.eval (φ x) := by
  -- The two sides on frames are the lifts in weight `k (e + j)` of the two sides on the domain.
  refine (eqOn_iff (k := k * (e + j)) (fun x B hB => ?_) fun x B hB => ?_).symm
  · rw [← h x B hB, eq_smul_of_isHomogeneousLift hθ hB, hQ.eval_smul]
    ring
  · rw [eq_smul_of_isHomogeneousLift hθ hB, hP.eval_smul]
    ring

end SubspaceFrameBundle
