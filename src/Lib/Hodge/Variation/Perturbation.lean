import Lib.Hodge.Variation.Harmonic

/-!
# Perturbation of a differential

This file compares the harmonic vectors of a differential `D` with those of a perturbed differential
`D₁`, by exact formulas. The operators act on a pre-Hilbert space `S`. The harmonic vectors form the
finite-dimensional kernel of `T = D + D*`; `H` is the orthogonal projection onto it, and
`L = (T + H)⁻¹`. The letters `T₁` and `H₁` denote the same for `D₁`. The perturbation is
`D₁ = D + [P, x]` for a Kähler partner `P` of `D`: a differential with Laplacian `T²` that
anticommutes with `D` and `D*`, as `∂` is for `∂̄`. The perturbation is assumed so small that
the *resolvent* `R = (D₁ + D* + H)⁻¹` exists. Then `P` anticommutes with `R`, and so
`H R = H - H x R P` (`IsKahlerPerturbation.harmonicProj_resolvent`).

The resolvent is a homotopy: `D₁ R + R D₁ + R H R = 1`. It follows that `R` sends harmonic vectors
to `D₁`-closed vectors, and that the map `U = H₁ R` between the two harmonic spaces has the inverse
`H R`. In this frame an operator `y` on cohomology is `H R y R H`. A formula for differences
(`matrix_mul_resolvent_sub`) makes this the derivative of `H x R H` once `R` is known to be
continuous in `x`. The matrix `1 - U* U` has second order (`conjTranspose_mul_self_eq_one_sub`); if
`x` is normal and `x*` commutes with `P`, its leading term is a commutator
(`IsKahlerPartner.matrix_eq_lie_conjTranspose`). From these formulas
`Lib.Hodge.Variation.Deformation` computes the curvature of the bundle of harmonic spaces.

Reference: Kodaira, Spencer, On deformations of complex analytic structures III, 1960; for the term
of second order, Fan, Schrödinger equations, deformation theory and tt*-geometry, arXiv 1107.1290,
Theorem 4.14.
-/

open Adjointable Matrix
open scoped InnerProductSpace

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {D D₁ D₂ P x y : Adjointable S} {β u w : S} {n : Type*} [Fintype n] {b b₁ : n → S}

namespace Hodge

/-- A perturbation `D₁ = D + [P, x]` of the differential `D` by a commutator with a Kähler partner
`P`, small enough for the resolvent to exist. The model is `D = ∂̄ + dF ∧`, `P = ∂ + dF̄ ∧` and
`[P, x] = dx ∧`, for holomorphic functions `F` and `x`. -/
structure IsKahlerPerturbation (D D₁ P x : Adjointable S) : Prop where
  fredholm : IsFredholmComplex D
  fredholm₁ : IsFredholmComplex D₁
  /-- `P² = 0`, the Laplacians of `P` and `D` agree, and `P` anticommutes with `D` and `D*`. -/
  isKahlerPartner : IsKahlerPartner D P
  eq_add : D₁ = D + ⁅P, x⁆
  /-- The resolvent `R = (D₁ + D* + H)⁻¹` exists, where `H` is the harmonic projection of `D`. -/
  isUnit : IsUnit (D₁ + star D + D.harmonicProj)

namespace IsKahlerPerturbation

local notation "R" => Adjointable.resolvent D D₁ D

variable (hA : IsKahlerPerturbation D D₁ P x)
include hA

/-! ### The resolvent -/

theorem homotopy : D₁ * R + R * D₁ + R * D.harmonicProj * R = 1 :=
  hA.fredholm.homotopy hA.fredholm₁.mul_self hA.isUnit

theorem partner_resolvent (w : S) : P (R w) = -R (P w) := by
  -- `P` anticommutes with `D`, and with `[P, x]` because `P² = 0`.
  have hP := hA.isKahlerPartner
  have anticomm : D₁ * P = -(P * D₁) := by
    rw [hA.eq_add, Ring.lie_def]
    linear_combination (norm := noncomm_ring) hP.anticomm + hP.mul_self * x - x * hP.mul_self
  exact congr($(hP.mul_resolvent hA.isUnit anticomm) w)

/-- The harmonic part of the resolvent `R` is given by `H R = H - H x R P`. -/
theorem harmonicProj_resolvent (w : S) :
    D.harmonicProj (R w) = D.harmonicProj w - D.harmonicProj (x (R (P w))) := by
  -- Apply `H` to `(D₁ + D* + H) R w = w`. As `H D = 0` and `H P = 0`, one has `H D₁ = -H x P`.
  have eq (u) : D.harmonicProj (D₁ u) = -D.harmonicProj (x (P u)) := by
    simp [hA.eq_add, Ring.lie_def, hA.isKahlerPartner.harmonicProj_apply]
  simpa [eq, hA.partner_resolvent, eq_sub_iff_add_eq'] using
    congr(D.harmonicProj $(resolvent_solves hA.isUnit w))

section Harmonic

variable (hβ : β ∈ D.harmonic)
include hβ

/-- For a harmonic vector `β`, the vector `R β` is `P`-closed. -/
theorem partner_resolvent_eq_zero : P (R β) = 0 := by
  simp [hA.partner_resolvent, hA.isKahlerPartner.apply_eq_zero hβ]

/-- For a harmonic vector `β`, the vector `R β` has the harmonic part `β`. -/
theorem harmonicProj_resolvent_eq_self : D.harmonicProj (R β) = β := by
  simp [hA.harmonicProj_resolvent, hA.isKahlerPartner.apply_eq_zero hβ,
    hA.fredholm.harmonicProj_eq_self hβ]

/-- Harmonic vectors `β` of `D` give cocycles `R β` of `D₁`, where `R` is the resolvent. -/
theorem resolvent_closed : D₁ (R β) = 0 := by
  -- Use the homotopy formula at `β`. One has `R D₁ β = β - R β` and `H R β = β`.
  have eq : R (D₁ β) = β - R β := by
    simpa [mem_harmonic.1 hβ, hA.fredholm.harmonicProj_eq_self hβ] using
      resolvent_apply hA.isUnit β
  simpa [eq, hA.harmonicProj_resolvent_eq_self hβ, add_assoc] using congr($hA.homotopy β)

end Harmonic

/-- The operator `H R`, for the resolvent `R` and the harmonic projection `H` of `D`, is defined on
the cohomology of `D₁`: its value at a closed vector `u` depends only on the `D₁`-harmonic part of
`u`. -/
theorem harmonicProj_resolvent_harmonicProj (closed : D₁ u = 0) :
    D.harmonicProj (R (D₁.harmonicProj u)) = D.harmonicProj (R u) := by
  -- Apply `H` to the homotopy formula. Its first term becomes `H D₁ R = H - H R` and its third
  -- `H R H R = H R`. So `H R D₁ = 0`: the operator `H R` kills exact vectors.
  have eq (w) : D.harmonicProj (D₁ (R w)) = D.harmonicProj w - D.harmonicProj (R w) := by
    simpa [eq_sub_iff_add_eq] using congr(D.harmonicProj $(resolvent_solves hA.isUnit w))
  have kills_exact (w) : D.harmonicProj (R (D₁ w)) = 0 := by
    simpa [eq, hA.harmonicProj_resolvent_eq_self, add_right_comm] using
      congr(D.harmonicProj ($hA.homotopy w))
  exact hA.fredholm₁.apply_harmonicProj (W := D.harmonicProj * R) kills_exact closed

/-! ### The frame of the perturbed harmonic space -/

/-- On the kernel of `T`, the operator `H R` is a left inverse of `H₁ R`, where `R` is the resolvent
and `H` and `H₁` are the projections onto the kernels of `T` and `T₁`. So `H₁ R` carries a basis of
`ker T` to independent vectors of `ker T₁`, which we call the *frame*. -/
theorem leftInverse (hβ : β ∈ D.harmonic) :
    D.harmonicProj (R (D₁.harmonicProj (R β))) = β :=
  calc _ = D.harmonicProj (R (R β)) :=
        hA.harmonicProj_resolvent_harmonicProj (hA.resolvent_closed hβ)
    _ = β := by
        rw [hA.harmonicProj_resolvent, hA.partner_resolvent_eq_zero hβ]
        simp [hA.harmonicProj_resolvent_eq_self hβ]

/-- On the kernel of `T₁`, the operator `H R` is also a right inverse of `H₁ R`. -/
theorem rightInverse (hβ : β ∈ D₁.harmonic) :
    D₁.harmonicProj (R (D.harmonicProj (R β))) = β := by
  simpa [mem_harmonic.1 hβ, hA.fredholm₁.harmonicProj_eq_self hβ] using
    congr(D₁.harmonicProj ($hA.homotopy β))

/-- A perturbation for which the resolvent exists does not change the dimension of the space of
harmonic vectors. -/
theorem finrank_harmonic_eq : Module.finrank ℂ D₁.harmonic = Module.finrank ℂ D.harmonic :=
  LinearEquiv.finrank_eq
    { toLinearMap := (D.harmonicProj * R).1.restrict fun _ _ ↦ harmonicProj_mem _
      invFun β := ⟨D₁.harmonicProj (R β), harmonicProj_mem _⟩
      left_inv β := Subtype.ext (hA.rightInverse β.2)
      right_inv β := Subtype.ext (hA.leftInverse β.2) }

variable [DecidableEq n] (hb : IsHarmonicBasis D b) (hb₁ : IsHarmonicBasis D₁ b₁)
include hb hb₁

/-- The matrix `U` of the resolvent `R` from an orthonormal basis `b` of `ker T` to one of `ker T₁`
has as its inverse the matrix of `R` in the other direction. -/
theorem matrix_mul_matrix : matrix b b₁ R * matrix b₁ b R = 1 := by
  -- A product of matrices inserts the projection `H₁` between the operators.
  rw [hb₁.matrix_mul, ← hb.matrix_one]
  exact hb.matrix_congr fun β hβ ↦ by simp [hA.leftInverse hβ, hA.fredholm.harmonicProj_eq_self hβ]

/-- The resolvent `R = (D₁ + D* + H)⁻¹` is an isometry of the harmonic spaces up to second order in
`A = D₁ - D`. Let `U` be its matrix between orthonormal bases `b` of `ker T` and `b₁` of `ker T₁`,
and let `R₁ = (T₁ + H)⁻¹` exist. Then `U* U = 1 - X a⁻¹`, where `X` and `a` are the matrices of
`(A R - A* R*) R₁ (A + A*)` and `R R₁` in `b`. -/
theorem conjTranspose_mul_self_eq_one_sub (isUnit₁ : IsUnit (D₁ + star D₁ + D.harmonicProj)) :
    letI U := matrix b₁ b R
    letI R₁ := D.resolvent D₁ D₁
    letI A := ⁅P, x⁆
    Uᴴ * U = 1 - matrix b b ((A * R - star A * star R) * R₁ * (A + star A)) *
      (matrix b b (R * R₁))⁻¹ := by
  -- The operator `R₁ H` fixes `b₁`. So `U* U` and `U⁻¹ U` are the matrices of `R* R₁` and `R R₁`
  -- times the same matrix `c`.
  set U := matrix b₁ b R
  set R₁ := D.resolvent D₁ D₁
  set A := ⁅P, x⁆
  let c := matrix b b₁ 1 * U
  have fixed (j) : R₁ (D.harmonicProj (b₁ j)) = b₁ j := by
    simpa [mem_harmonic.1 (hb₁.mem j), eq_sub_iff_add_eq] using resolvent_apply isUnit₁ (b₁ j)
  have factor (X) : matrix b b₁ X * U = matrix b b (X * R₁) * c := by
    rw [← Matrix.mul_assoc, hb.matrix_mul]
    exact congrArg (· * U) (Matrix.ext (by simp [fixed]))
  have inverse : matrix b b (R * R₁) * c = 1 := (factor R).symm.trans (hA.matrix_mul_matrix hb hb₁)
  -- As `H R β = β`, the matrices of `R` and `R*` in `b` are `1`.
  have frame : matrix b b R = 1 := hb.matrix_one ▸ hb.matrix_congr fun β hβ ↦ by
    simp [hA.harmonicProj_resolvent_eq_self hβ, hA.fredholm.harmonicProj_eq_self hβ]
  have frame' : matrix b b (star R) = 1 := by rw [← conjTranspose_matrix, frame, conjTranspose_one]
  -- Apply `H` to `M R = 1` and `M* R* = 1`, where `M = D + A + D* + H`. It kills `D` and `D*`.
  have skew (w) : D.harmonicProj ((A * R - star A * star R) w) =
      D.harmonicProj ((star R - R) w) := by
    let M := D₁ + star D + D.harmonicProj
    have left : M * R = 1 := Ring.mul_inverse_cancel _ hA.isUnit
    have right : R * M = 1 := Ring.inverse_mul_cancel _ hA.isUnit
    -- Both `H (A R w + R w)` and `H (A* R* w + R* w)` equal `H w`.
    simpa [A, M, hA.eq_add, sub_eq_zero, sub_eq_sub_iff_add_eq_add, add_comm] using
      congr(D.harmonicProj ($left w) - D.harmonicProj (star $right w))
  -- On harmonic vectors `D₁ + D₁*` acts as `A + A*`, and `H` as `1`.
  have both {β} (hβ : β ∈ D.harmonic) : R₁ ((A + star A) β) = (1 - R₁) β := by
    simpa [A, R₁, hA.eq_add, mem_harmonic.1 hβ, hA.fredholm.harmonicProj_eq_self hβ] using
      resolvent_apply isUnit₁ β
  have second_order : matrix b b ((A * R - star A * star R) * R₁ * (A + star A)) =
      matrix b b ((star R - R) * (1 - R₁)) := hb.matrix_congr fun β hβ ↦ by
    rw [mul_apply_eq_comp (_ * R₁), mul_apply_eq_comp _ R₁, both hβ, skew, mul_apply_eq_comp]
  rw [second_order, inv_eq_right_inv inverse]
  calc Uᴴ * U = matrix b b (star R * R₁) * c := by rw [conjTranspose_matrix, factor]
    _ = 1 - matrix b b ((star R - R) * (1 - R₁)) * c := by
        -- Expand: the matrices of `R` and `R*` cancel, and that of `R R₁` is inverse to `c`.
        simp [mul_sub, sub_mul, frame, frame', inverse, -star_resolvent]

/-- The action on the perturbed cohomology, in the frame given by the resolvent `R`. Let `U` be the
matrix of `R` between orthonormal bases `b` of `ker T` and `b₁` of `ker T₁`. If `y` commutes with
`D₁` and has the matrix `Y` in `b₁`, then `U⁻¹ Y U` is the matrix of `R y R` in `b`. -/
theorem matrix_conj_eq (hy : Commute D₁ y) :
    (matrix b₁ b R)⁻¹ * matrix b₁ b₁ y * matrix b₁ b R = matrix b b (R * y * R) := by
  rw [inv_eq_left_inv (hA.matrix_mul_matrix hb hb₁), hb₁.matrix_mul, hb₁.matrix_mul]
  -- `H₁` changes the closed vectors `R β` and `y R β` by exact vectors, which `H R` kills.
  refine hb.matrix_congr fun β hβ ↦ ?_
  have closed := hA.resolvent_closed hβ
  have closed' : D₁ (y (R β)) = 0 := by rw [hy.apply_apply, closed, map_zero]
  simp [hA.fredholm₁.harmonicProj_apply_harmonicProj hy closed,
    hA.harmonicProj_resolvent_harmonicProj closed']

omit hb₁ [DecidableEq n] in
/-- Let `R` and `R'` be the resolvents of two perturbations `D + [P, x]` and `D + [P, y]`. In an
orthonormal basis of `ker T`, the matrices of `y R'` and `x R` differ by that of `R' (y - x) R`. So
if `R` is continuous in `x`, which is not proved here, the matrix of `x R` has as its derivative in
a direction `v` the matrix of `R v R`. -/
theorem matrix_mul_resolvent_sub (hA' : IsKahlerPerturbation D D₂ P y) :
    letI R' := D.resolvent D₂ D
    matrix b b (y * R') - matrix b b (x * R) = matrix b b (R' * (y - x) * R) := by
  -- Apply the second resolvent identity to a harmonic `β`. The vector `u = R β` has `P u = 0`, so
  -- `(D₂ - D₁) u = [P, y - x] u = P (y - x) u`.
  refine (map_sub ..).symm.trans (hb.matrix_congr fun β hβ ↦ ?_)
  set R' := D.resolvent D₂ D
  set u := R β
  have closed : P u = 0 := hA.partner_resolvent_eq_zero hβ
  have second : R' - R = R' * (D₁ - D₂) * R := by
    simpa using! Ring.inverse_sub_inverse (iff_of_true hA'.isUnit hA.isUnit)
  have difference : (D₂ - D₁) u = P ((y - x) u) := by
    simp [hA.eq_add, hA'.eq_add, Ring.lie_def, closed]
  have identity : R' (P ((y - x) u)) = u - R' β := by
    rw [← difference]
    simpa using congr(-$second.symm β)
  -- Now use `H R' = H - H y R' P`.
  calc D.harmonicProj (y (R' β) - x u)
      = D.harmonicProj ((y - x) u) - D.harmonicProj (y (u - R' β)) := by simp
    _ = D.harmonicProj (R' ((y - x) u)) := by rw [← identity, hA'.harmonicProj_resolvent]

end IsKahlerPerturbation

/-! ### The term of second order -/

/-- Let `A = [P, x]`, where `x` is normal and `x*` commutes with `P`, and let `θ` be the matrix of
`x` in an orthonormal basis `b` of `ker T`. Then the matrix of `(A - A*) L² (A + A*)` is
`[θ*, θ]`, where `L = (T + H)⁻¹`. This is the algebraic identity behind the `tt*` equation;
`Lib.Hodge.Variation.Deformation` relates it to the curvature of the harmonic spaces. -/
theorem IsKahlerPartner.matrix_eq_lie_conjTranspose (hP : IsKahlerPartner D P)
    (h : IsFredholmComplex D) (hb : IsHarmonicBasis D b) (normal : IsStarNormal x)
    (commute : Commute P (star x)) :
    letI L := D.parametrix
    letI A := ⁅P, x⁆
    matrix b b ((A - star A) * L * L * (A + star A)) = ⁅(matrix b b x)ᴴ, matrix b b x⁆ := by
  -- Both `P` and `P*` have square zero and anticommute with `L`.
  have anticomm := hP.mul_resolvent h.isUnit hP.anticomm
  set L := D.parametrix
  have left (u) : P (P u) = 0 ∧ P (L u) = -L (P u) :=
    ⟨congr($hP.mul_self u), congr($anticomm u)⟩
  have right (u) : star P (star P u) = 0 ∧ star P (L u) = -L (star P u) :=
    ⟨by simpa using congr(star $hP.mul_self u), by simpa [eq_comm] using congr(-star $anticomm u)⟩
  -- The Laplacian `P P* + P* P`, which `L²` inverts, has only one term on `ker P*` and on `ker P`.
  have green (u) (hu : star P u = 0) : L (L (star P (P u))) = u - D.harmonicProj u := by
    simpa [← hP.laplacian_eq, hu] using h.parametrix_laplacian u
  have green' (u) (hu : P u = 0) : L (L (P (star P u))) = u - D.harmonicProj u := by
    simpa [← hP.laplacian_eq, hu] using h.parametrix_laplacian u
  -- For harmonic `β` one has `A β = P x β` with `P* x β = 0`, and `A* β = -P* x* β` with
  -- `P x* β = 0`.
  have commute' : Commute (star P) x := by simpa using commute.star_star
  calc _ = matrix b b (x * (1 - D.harmonicProj) * star x - star x * (1 - D.harmonicProj) * x) := by
        ext i j
        simp [Ring.lie_def, ← inner_star_left P, inner_star_right P, hP.apply_eq_zero, hb.mem,
          commute.apply_apply, commute'.apply_apply, left, right, green, green']
    _ = _ := by
        simp [mul_sub, sub_mul, normal.star_comm_self.eq, Ring.lie_def, conjTranspose_matrix,
          hb.matrix_mul]

end Hodge
