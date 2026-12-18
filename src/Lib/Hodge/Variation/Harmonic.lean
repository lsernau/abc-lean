import Lib.InnerProduct.Adjointable

/-!
# Hodge theory on a pre-Hilbert space

This file derives the formal part of Hodge theory from the existence of a Green operator. Operators
act on a complex inner product space `S` (think of smooth forms) and have adjoints on `S`. For an
operator `D` the vectors killed by `D` and `D*` are called *harmonic*, and `H` is the orthogonal
projection onto them. Suppose that `D² = 0`, that the harmonic space has finite dimension, and that
`T + H` has an inverse `L`, where `T = D + D*` (`IsFredholmComplex`).

Then a `D`-closed vector `u` is `H u + D (L u)` (`IsFredholmComplex.apply_parametrix`), so the
harmonic vectors represent the cohomology of `D`. The operators that commute with `D` act on
cohomology through their matrices in an orthonormal harmonic basis
(`IsHarmonicBasis.matrix_mul_of_commute`). A *Kähler partner* of `D` is a differential with the same
Laplacian that anticommutes with `D` and `D*`, as `∂` is for `∂̄` on a Kähler manifold. The inverse
`L` is constructed in `Lib.Hodge.Variation.Deformation`; `Lib.Hodge.Variation.Perturbation` varies
`D`.
-/

open Adjointable
open scoped InnerProductSpace

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {D D₁ D₂ P W X Y : Adjointable S} {u : S}

/-! ### The operators attached to a differential -/

namespace Adjointable

/-- The harmonic vectors of `D`: the kernel of the Laplacian `D D* + D* D`. -/
noncomputable def harmonic (D : Adjointable S) : Submodule ℂ S :=
  LinearMap.ker (D * star D + star D * D).1

open Classical in
/-- The harmonic projection `H`: the orthogonal projection onto the harmonic vectors of `D`. It is
zero if there is no such projection. -/
noncomputable def harmonicProj (D : Adjointable S) : Adjointable S :=
  if _ : D.harmonic.HasOrthogonalProjection then
    ofAdjoint (X := D.harmonic.starProjection.toLinearMap)
      (Y := D.harmonic.starProjection.toLinearMap) (Submodule.inner_starProjection_left_eq_right _)
  else 0

/-- The *resolvent* of two perturbations `D₁`, `D₂` of `D`: the inverse of `D₁ + D₂* + H`, where `H`
is the harmonic projection of `D`. It is zero if there is no inverse. -/
noncomputable def resolvent (D D₁ D₂ : Adjointable S) : Adjointable S :=
  Ring.inverse (D₁ + star D₂ + D.harmonicProj)

/-- The inverse `L` of `T + H`, for `T = D + D*` and `H` the harmonic projection. For a Fredholm
complex it is the identity on the harmonic vectors, and the Green operator of `T` on the orthogonal
complement. It is zero if there is no inverse. -/
noncomputable abbrev parametrix (D : Adjointable S) : Adjointable S := D.resolvent D D

/-- A vector is harmonic if and only if it is killed by `D` and by `D*`. -/
theorem mem_harmonic : u ∈ D.harmonic ↔ D u = 0 ∧ star D u = 0 := by
  refine ⟨fun (hu : (D * star D + star D * D) u = 0) ↦ ?_, fun hu ↦ by simp [harmonic, hu]⟩
  -- The inner product of `u` with its Laplacian is `‖D u‖² + ‖D* u‖²`.
  have sum_eq : ‖D u‖ ^ 2 + ‖star D u‖ ^ 2 = 0 := by
    simpa [← re_inner_star_mul, add_comm] using congr((⟪$hu, u⟫_ℂ).re)
  simpa [add_eq_zero_iff_of_nonneg] using sum_eq

/-- If `D² = 0`, then the Laplacian is the square of `T = D + D*`. -/
theorem laplacian_eq (hD : D * D = 0) : D * star D + star D * D = (D + star D) * (D + star D) := by
  simp [mul_add, add_mul, hD, ← star_mul, add_comm]

/-- If `D² = 0`, then the harmonic vectors form the kernel of `T = D + D*`. -/
theorem ker_add_star (hD : D * D = 0) : LinearMap.ker (D + star D).1 = D.harmonic :=
  le_antisymm (fun u hu ↦ by simp_all [harmonic, laplacian_eq hD, -add_apply])
    fun u hu ↦ by simp [mem_harmonic.1 hu]

theorem coe_harmonicProj [D.harmonic.HasOrthogonalProjection] :
    ⇑D.harmonicProj = D.harmonic.starProjection := by
  rw [harmonicProj, dite_eq_left ‹_›]
  rfl

@[simp] theorem star_harmonicProj : star D.harmonicProj = D.harmonicProj := by
  rw [harmonicProj]
  split_ifs <;> simp [DFunLike.ext_iff]

@[simp] theorem harmonicProj_mem (u : S) : D.harmonicProj u ∈ D.harmonic := by
  rw [harmonicProj]
  split_ifs <;> simp

@[simp] theorem harmonicProj_idem (u : S) :
    D.harmonicProj (D.harmonicProj u) = D.harmonicProj u := by
  rw [harmonicProj]
  split_ifs <;> simp [Submodule.starProjection_eq_self_iff]

@[simp] theorem apply_harmonicProj_eq_zero (u : S) :
    D (D.harmonicProj u) = 0 ∧ star D (D.harmonicProj u) = 0 :=
  mem_harmonic.1 (harmonicProj_mem u)

/-- The values of `D` and of `D*` have harmonic part zero. -/
@[simp] theorem harmonicProj_apply_eq_zero (u : S) :
    D.harmonicProj (D u) = 0 ∧ D.harmonicProj (star D u) = 0 := by
  constructor <;> exact ext_inner_left ℂ fun v ↦ by simp [← inner_star_left]

/-- If `D² = 0` and the harmonic projection `H` exists, then `T + H` is injective. -/
theorem injective_add_harmonicProj [D.harmonic.HasOrthogonalProjection] (hD : D * D = 0) :
    Function.Injective ⇑(D + star D + D.harmonicProj) := by
  -- A vector `v` of the kernel has `H v = 0`, so `T v = 0`: it is harmonic, and `v = H v`.
  refine (injective_iff_map_eq_zero _).2 fun v zero ↦ ?_
  have orthogonal : D.harmonicProj v = 0 := by simpa using congr(D.harmonicProj $zero)
  have harmonic : v ∈ D.harmonic := ker_add_star hD ▸ by simpa [orthogonal] using zero
  rwa [coe_harmonicProj, Submodule.starProjection_eq_self_iff.2 harmonic] at orthogonal

@[simp] theorem star_resolvent : star (D.resolvent D₁ D₂) = D.resolvent D₂ D₁ := by
  simp [resolvent, ← Ring.inverse_star, add_comm D₂]

variable (unit : IsUnit (D₁ + star D₂ + D.harmonicProj))
include unit

/-- If `D₁ + D₂* + H` is invertible, the resolvent `R` is a left inverse of it. So
`R (D₁ + D₂*) = 1 - R H`. -/
theorem resolvent_apply (u : S) :
    D.resolvent D₁ D₂ (D₁ u + star D₂ u) = u - D.resolvent D₁ D₂ (D.harmonicProj u) :=
  eq_sub_of_add_eq <| (map_add ..).symm.trans congr($(Ring.inverse_mul_cancel _ unit) u)

theorem resolvent_solves (w : S) :
    (D₁ + star D₂) (D.resolvent D₁ D₂ w) + D.harmonicProj (D.resolvent D₁ D₂ w) = w :=
  congr($(Ring.mul_inverse_cancel _ unit) w)

end Adjointable

namespace Hodge

/-! ### Fredholm complexes -/

/-- A differential `D` with finitely many independent harmonic vectors, such that `T = D + D*` is
invertible on their orthogonal complement, as for `d` on the smooth forms of a compact
manifold. -/
structure IsFredholmComplex (D : Adjointable S) : Prop where
  mul_self : D * D = 0
  [finiteDimensional : FiniteDimensional ℂ D.harmonic]
  /-- The sum of `T` and the harmonic projection is invertible. -/
  isUnit : IsUnit (D + star D + D.harmonicProj)

namespace IsFredholmComplex

variable (h : IsFredholmComplex D)
include h

theorem harmonicProj_eq_self (hu : u ∈ D.harmonic) : D.harmonicProj u = u := by
  have := h.finiteDimensional
  rwa [coe_harmonicProj, Submodule.starProjection_eq_self_iff]

theorem parametrix_eq_self (hu : u ∈ D.harmonic) : D.parametrix u = u := by
  simpa [mem_harmonic.1 hu, h.harmonicProj_eq_self hu, eq_sub_iff_add_eq] using
    resolvent_apply h.isUnit u

/-- For a Fredholm complex `D`, the operator `L²` inverts the Laplacian `Δ = T²` off the harmonic
vectors: `L² Δ = 1 - H`. -/
theorem parametrix_laplacian (u : S) :
    D.parametrix (D.parametrix ((D * star D + star D * D) u)) = u - D.harmonicProj u := by
  have green (v) : D.parametrix ((D + star D) v) = v - D.harmonicProj v := by
    simpa [h.parametrix_eq_self] using resolvent_apply h.isUnit v
  rw [laplacian_eq h.mul_self, mul_apply_eq_comp, green, ← green u]
  simp

/-- **The homotopy formula.** Let `D` be a Fredholm complex, and `D₁` a differential for which
`M = D₁ + D* + H` has an inverse `R`. Then `D₁ R + R D₁ + R H R = 1`.
For `D₁ = D` one has `M = T + H` and `R = L`. -/
theorem homotopy (hD₁ : D₁ * D₁ = 0) (unit : IsUnit (D₁ + star D + D.harmonicProj)) :
    letI R := D.resolvent D₁ D
    D₁ * R + R * D₁ + R * D.harmonicProj * R = 1 := by
  -- Since `(D* + H)² = H`, one has `M D₁ + D₁ M + H = M²`. Multiply by `R` on both sides.
  have square : (star D + D.harmonicProj) * (star D + D.harmonicProj) = D.harmonicProj :=
    DFunLike.ext _ _ (by simp [← mul_apply_eq_comp (star D) (star D), ← star_mul, h.mul_self])
  rw [Adjointable.resolvent]
  set M := D₁ + star D + D.harmonicProj with hM
  have expand : M * D₁ + D₁ * M + D.harmonicProj = M * M := by
    rw [hM]
    linear_combination (norm := noncomm_ring) hD₁ - square
  simpa [mul_add, add_mul, mul_assoc, unit, Ring.inverse_mul_cancel_left, Ring.mul_inverse_cancel]
    using congr(Ring.inverse M * $expand * Ring.inverse M)

/-- **The Hodge decomposition** of a `D`-closed vector `u`: it is the sum of its harmonic part and
of `D (L u)`, where `L = (T + H)⁻¹`. That `L` exists is assumed (`IsFredholmComplex`). -/
theorem apply_parametrix (hu : D u = 0) : D (D.parametrix u) = u - D.harmonicProj u := by
  -- In the homotopy formula for `L` the second term vanishes and the third is `H u`.
  have harmonic : D.harmonicProj (D.parametrix u) = D.harmonicProj u := by
    simpa using congr(D.harmonicProj $(resolvent_solves h.isUnit u))
  simpa [hu, harmonic, h.parametrix_eq_self, eq_sub_iff_add_eq] using
    congr($(h.homotopy h.mul_self h.isUnit) u)

/-- For a Fredholm complex, an operator that vanishes on exact vectors takes the same value at a
closed vector and at its harmonic part. -/
theorem apply_harmonicProj (hW : ∀ w, W (D w) = 0) (hu : D u = 0) :
    W (D.harmonicProj u) = W u := by
  symm
  simpa [h.apply_parametrix hu, sub_eq_zero] using hW (D.parametrix u)

/-- Let `D` be a Fredholm complex. If `X` commutes with `D` and `u` is closed, then `X u` and
`X (H u)` have the same harmonic part. So `X` acts on the harmonic vectors as on cohomology. -/
theorem harmonicProj_apply_harmonicProj (hX : Commute D X) (hu : D u = 0) :
    D.harmonicProj (X (D.harmonicProj u)) = D.harmonicProj (X u) :=
  h.apply_harmonicProj (W := D.harmonicProj * X) (by simp [← hX.apply_apply]) hu

end IsFredholmComplex

/-! ### Kähler partners -/

/-- A Kähler partner of `D`: a differential `P` that has the same Laplacian as `D` and anticommutes
with `D` and `D*`, as `∂` is for `∂̄` on a Kähler manifold. -/
structure IsKahlerPartner (D P : Adjointable S) : Prop where
  mul_self : P * P = 0
  laplacian_eq : P * star P + star P * P = D * star D + star D * D
  anticomm : D * P = -(P * D)
  star_anticomm : star D * P = -(P * star D)

namespace IsKahlerPartner

variable (hP : IsKahlerPartner D P)
include hP

/-- The vectors that are harmonic for `D` are harmonic for a Kähler partner `P`. -/
theorem apply_eq_zero (hu : u ∈ D.harmonic) : P u = 0 ∧ star P u = 0 := by
  rwa [← mem_harmonic, Adjointable.harmonic, hP.laplacian_eq]

/-- For a Kähler partner `P` of `D`, the `P`-exact vectors have harmonic part zero. -/
theorem harmonicProj_apply (u : S) : D.harmonicProj (P u) = 0 :=
  ext_inner_left ℂ fun v ↦ by simp [← inner_star_left, hP.apply_eq_zero]

/-- If the Kähler partner `P` anticommutes with `D₁`, then also with the inverse of
`D₁ + D* + H`. -/
theorem mul_resolvent (unit : IsUnit (D₁ + star D + D.harmonicProj)) (hD₁ : D₁ * P = -(P * D₁)) :
    P * D.resolvent D₁ D = -(D.resolvent D₁ D * P) := by
  -- It anticommutes with each term of `M = D₁ + D* + H`. From `M P = -P M` follows
  -- `M⁻¹ (-P) = P M⁻¹`.
  have left : D.harmonicProj * P = 0 := DFunLike.ext _ _ hP.harmonicProj_apply
  have right : P * D.harmonicProj = 0 := DFunLike.ext _ _ (by simp [hP.apply_eq_zero])
  have anticomm : SemiconjBy (unit.unit : Adjointable S) P (-P) := by
    simp [SemiconjBy, add_mul, mul_add, hD₁, hP.star_anticomm, left, right, add_comm]
  simpa [Adjointable.resolvent, Ring.inverse_of_isUnit unit] using
    anticomm.units_inv_symm_left.eq.symm

end IsKahlerPartner

/-! ### Matrices -/

/-- The family `b` is an orthonormal basis of the harmonic vectors of `D`. -/
def IsHarmonicBasis {n : Type*} [Fintype n] (D : Adjointable S) (b : n → S) : Prop :=
  ∃ e : OrthonormalBasis n ℂ D.harmonic, (↑) ∘ e = b

theorem IsFredholmComplex.exists_isHarmonicBasis (h : IsFredholmComplex D) :
    ∃ b : Fin (Module.finrank ℂ D.harmonic) → S, IsHarmonicBasis D b :=
  have := h.finiteDimensional
  ⟨_, stdOrthonormalBasis ℂ _, rfl⟩

namespace IsHarmonicBasis

variable {l m n : Type*} [Fintype n] {b : n → S} (hb : IsHarmonicBasis D b)
include hb

theorem mem (i : n) : b i ∈ D.harmonic := by
  obtain ⟨e, rfl⟩ := hb
  exact (e i).2

theorem matrix_one [DecidableEq n] : matrix b b 1 = 1 := by
  obtain ⟨e, rfl⟩ := hb
  exact Matrix.ext fun i j ↦ (e.inner_eq_ite i j).trans Matrix.one_apply.symm

theorem harmonicProj_eq_sum (u : S) : D.harmonicProj u = ∑ i, ⟪b i, u⟫_ℂ • b i := by
  obtain ⟨e, rfl⟩ := hb
  have := e.toBasis.finiteDimensional_of_finite
  simp [coe_harmonicProj, e.starProjection_eq_sum_rankOne]

theorem inner_harmonicProj (i : n) (u : S) : ⟪b i, D.harmonicProj u⟫_ℂ = ⟪b i, u⟫_ℂ := by
  obtain ⟨e, rfl⟩ := hb
  have := e.toBasis.finiteDimensional_of_finite
  -- The projection is self-adjoint and fixes `b i`.
  simp [coe_harmonicProj, ← Submodule.inner_starProjection_left_eq_right]

/-- The matrix of an operator in a harmonic basis depends only on the harmonic parts of its values
at harmonic vectors. -/
theorem matrix_congr (eq : ∀ β, β ∈ D.harmonic → D.harmonicProj (X β) = D.harmonicProj (Y β)) :
    matrix b b X = matrix b b Y := by
  ext i j
  simpa [hb.inner_harmonicProj] using congr(⟪b i, $(eq _ (hb.mem j))⟫_ℂ)

/-- Parseval's identity: the product of the matrices of `X` and `Y`, taken over a harmonic basis, is
the matrix of `X H Y`. -/
theorem matrix_mul (a : l → S) (c : m → S) (X Y : Adjointable S) :
    matrix a b X * matrix b c Y = matrix a c (X * D.harmonicProj * Y) := by
  ext i j
  simp [Matrix.mul_apply, hb.harmonicProj_eq_sum, mul_comm]

variable (h : IsFredholmComplex D) (hX : Commute D X)
include h hX

/-- The operators that commute with a Fredholm complex `D` act on its cohomology through their
matrices in a harmonic basis: the matrix of a product is the product of the matrices. -/
theorem matrix_mul_of_commute (hY : Commute D Y) :
    matrix b b (X * Y) = matrix b b X * matrix b b Y := by
  -- The product of the matrices is that of `X H Y`, and `Y β` is closed for harmonic `β`.
  rw [hb.matrix_mul]
  refine hb.matrix_congr fun β hβ ↦ (h.harmonicProj_apply_harmonicProj (u := Y β) hX ?_).symm
  simp [hY.apply_apply, mem_harmonic.1 hβ]

theorem matrix_pow [DecidableEq n] (N : ℕ) : matrix b b (X ^ N) = matrix b b X ^ N := by
  induction N with
  | zero => simpa using hb.matrix_one
  | succ N ih => rw [pow_succ, hb.matrix_mul_of_commute h (hX.pow_right N) hX, ih, pow_succ]

/-- Let `D` be a Fredholm complex, `b` an orthonormal basis of its harmonic vectors, and `X` an
operator that commutes with `D`. The matrix `⟪b i, X (b j)⟫`, by which `X` acts on cohomology, is
zero if and only if `X` sends closed vectors to exact vectors. -/
theorem matrix_eq_zero_iff : matrix b b X = 0 ↔ ∀ u, D u = 0 → X u ∈ Set.range D := by
  refine ⟨fun zero u hu ↦ ⟨D.parametrix (X u), ?_⟩, fun exact ↦ ?_⟩
  · -- The closed vector `X u` has no harmonic part, so it is exact by the Hodge decomposition.
    have entry (i j : n) : ⟪b i, X (b j)⟫_ℂ = 0 := congr($zero i j)
    have harmonic : D.harmonicProj (X u) = 0 := by
      rw [← h.harmonicProj_apply_harmonicProj hX hu]
      simp [hb.harmonicProj_eq_sum, entry]
    rw [h.apply_parametrix (by simp [hX.apply_apply, hu]), harmonic, sub_zero]
  · -- For harmonic `β` the vector `X β` is exact, so it has no harmonic part.
    refine (hb.matrix_congr fun β hβ ↦ ?_).trans (map_zero _)
    obtain ⟨w, hw⟩ := exact β (mem_harmonic.1 hβ).1
    simp [← hw]

end IsHarmonicBasis

end Hodge
