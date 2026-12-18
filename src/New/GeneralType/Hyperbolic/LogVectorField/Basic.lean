import Lib.BDivisor.Basic
import Lib.Birational.Canonical
import Lib.Complex.Variety.EtaleModelExistence
import Lib.Derivation.ComplexFlow
import Lib.Projective.Cone.Proportional
import Lib.Projective.FinitePoints

/-!
# Models with logarithmic vector fields

This folder proves that a hyperbolic variety is of logarithmic general type (*hyperbolic implies
big*, in `Hyperbolic.Theorem`). For a smooth projective `Y` with a normal crossings boundary `D` the
proof is as follows. Perron's method gives a metric `e^{-w}` on `K_Y + D`, where `w` is the infimum
of the supersolutions of the Kähler–Einstein equation `det (∂∂̄ w / n) = e^w`. Hyperbolicity bounds
the derivatives of holomorphic discs at their centres, and an extremal problem for discs turns this
bound into `w ≠ -∞`. Then the metric has positive curvature, so `K_Y + D` is big. Read this file,
`LogVectorField.Discs` and `LogVectorField.Curvature` (the definitions), then `Supersolution`,
the folder `Disc`, `LowerBound` (whose head works the case of a curve), `Envelope`, `Bigness` and
`Theorem`. The files `LogVectorField.Existence`, `LogVectorField.Equicontinuity` and
`LogVectorField.Flow` can wait until they are cited.

To avoid resolving singularities, this file replaces `T(-log D)` by finitely many homogeneous
polynomial vector fields on the affine cone over `Y`, tangent to `D` (`LogVectorFieldModel`): they
preserve its ideal, so they are logarithmic vector fields in the sense of Saito (Theory of
logarithmic differential forms and logarithmic vector fields, 1980). Here `Y` has the dimension `n`
and the function field `K / k` (`ProjectiveModel`). Its chart `0` is a given `EtaleModel` `M`, a
finite étale cover of an open set of `ξ`-space. The `ξ_j` in `K` are among the coordinates of `Y`,
and `M.etale.domain p` is not a set but the image `ξ(p)` in `ℂⁿ` of a complex point `p : M.Point`.

Main result (`LogVectorFieldModel.exists_fieldAt_relation_eq_smul`): at each complex point `y` of
the cone a field with the vector `v` and the values `aⱼ` has `y 0 ^ (e + 3) • v = ∑ aⱼ ∂/∂ξ_j + s •
y` for some `s`. An identity between forms of one degree passes from the generic point to every
point. So the coefficients of a field can be changed without changing its vector on `Y` or its
curvature (`leviForm_add_relation`), as `Disc.Division` and `Disc.FrameChange` do.

## Glossary

A *field* is a vector field; `K` is always called the function field. The letter `D` is the
boundary, except in the code of `LogVectorField.Flow` (the universal field), `LowerBound` (a
bound for speeds) and `Disc.FrameChange` (a number of arcs). The letter `X` with an argument `z` is
a disc, `d` is an order of jets, and `e` the degree of the generating fields.

In this file:
* inner coordinates (`ProjectiveModel.inner`): those whose common zero set is the boundary `D`.
* generating fields (`LogVectorFieldModel.vectorField`): the given polynomial vector fields. A
  *field* is a row of coefficients in them (`FieldCoeffs`); its tangent vector at a point is
  `fieldAt`.
* values (`values`): polynomials in `y` of degree `e + 3`. At the affine point `y / y 0` (`affine`)
  they are the *components* of the field, its coordinates in the `∂/∂ξ_j` (`components`, in
  `Disc.Functional`).
* `K_Y + D` (`logCanonical`): the b-divisor `e n H - [frameDet]`, where `H` is the hyperplane
  class and `[frameDet]` the divisor of poles of the determinants of `n` generators.
* relation (`relation`): a field whose vector at the given point is radial, hence zero on `Y`.
* interior (`interior`): the points of the cone off the boundary.

In later files:
* disc through `x` (`IsDiscThrough`, in `LogVectorField.Discs`): a holomorphic map from the
  closed unit disc to the interior, with the homogeneous coordinates of `x` as its centre.
* equicontinuous discs (`HasEquicontinuousDiscsAt`, in `LogVectorField.Discs`): the discs through
  `x` stay in a bounded part of the chart `0` for a fixed time, so are equicontinuous at `0`.
* weight (`IsMetricWeight`, in `LogVectorField.Curvature`): a `C²` function `φ` that gains
  `2 e log |t|` under scaling by `t`, so that `exp (-φ)` is a metric on `e H`.
* frame: `n` fields, for instance generating ones (`frame`, in this file).
* metric (`VectorFieldMetric`, in `Supersolution`): `h(c) = e^φ |c q⁻¹|²` on the fields `c`, for a
  weight `φ` and a constant matrix `q`. Its `curvature` is the largest Levi form of `φ` on a field
  of length at most one, and its `density` is the inverse of its volume form. Minus the logarithm
  of the density is its *potential*, on `K_Y + D`.
* supersolution (`Supersolution`): a finite set of metrics whose densest members have curvature less
  than `1` at each point of the cone, a form of the Kähler–Einstein inequality.
* envelope (`envelope`, in `Supersolution`): the infimum `w` of the potentials of the members of all
  supersolutions.
* price (`VectorFieldMetric.price`), cost (`Supersolution.cost`, in `Disc.Functional`): fields with
  the mean squared length `e^φ ℓ` in a metric have the price `φ + ℓ - 1`. Their cost is their least
  price in a supersolution.
* disc functional (`discFunctional`, in `Disc.Functional`): a real number attached to a cost, a disc
  and holomorphic fields along it; an upper bound for it bounds the envelope from below.
-/

open MvPolynomial FunctionField Filter Topology Matrix

namespace Hyperbolic

section Affine

variable {ι : Type} [Zero ι] {y : ι → ℂ}

/-- The multiple `y / y 0` of `y` whose coordinate `0` is `1`: the point of the affine chart `0` on
the line through `y`. -/
noncomputable abbrev affine (y : ι → ℂ) : ι → ℂ := (y 0)⁻¹ • y

/-- The affine point depends only on the line. -/
theorem affine_smul {t : ℂ} (ht : t ≠ 0) : affine (t • y) = affine y := by simp [smul_smul, ht]

theorem analyticAt_affine [Fintype ι] (ho : y 0 ≠ 0) : AnalyticAt ℂ affine y :=
  have identity : AnalyticAt ℂ id y := analyticAt_id
  ((analyticAt_pi_iff.1 identity 0).inv ho).smul identity

end Affine

/-! ### Models and their cones -/

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K} (M : EtaleModel k ξ)

/-- A projective variety of dimension `n` with function field `K`, given by the homogeneous
coordinates `x` of its generic point, with a boundary `D`. The chart `b` is the affine open set
`x b ≠ 0`. Some charts are called inner, and `D` is the complement of their union. The inner chart
`0` is the given étale model `M`, a finite étale cover of the complement of a hypersurface in affine
`n`-space; complex analysis is done in the coordinates `ξ` of that space. -/
structure ProjectiveModel where
  /-- the indices of the homogeneous coordinates -/
  ι : Type
  [fintype : Fintype ι]
  [zero : Zero ι]
  /-- the homogeneous coordinates of the generic point -/
  x : ι → K
  /-- the indices of the coordinates `ξ` of affine `n`-space among the `x l` -/
  coordIndex : Fin n → ι
  /-- the coordinates whose charts cover the complement of the boundary -/
  inner : Set ι
  /-- the coordinates are normalized in the chart `0` -/
  x_zero : x 0 = 1
  /-- the étale coordinates are among the homogeneous ones -/
  x_coordIndex : ∀ j, x (coordIndex j) = ξ j
  /-- no coordinate vanishes identically -/
  x_ne : ∀ b, x b ≠ 0
  /-- the chart `0` is inner -/
  zero_mem : 0 ∈ inner
  /-- the étale model is the chart `0` -/
  ring_eq : M.ring = chart k x 0

attribute [instance] ProjectiveModel.fintype ProjectiveModel.zero

/-- A *model with logarithmic vector fields*: a projective model, which need not be smooth, with a
substitute for the logarithmic tangent bundle `T(-log D)`. The substitute consists of finitely many
derivations of `K` with lifts to homogeneous polynomial vector fields on the cone that are tangent
to the boundary. For a smooth variety with a normal crossings boundary they would be generating
sections of `T(-log D)`, twisted by `e` hyperplanes. The analysis does not ask that they generate;
`exists_logVectorFieldModel_sections_le_pluriforms` chooses enough of them.

On `ℙ¹` with `ξ = X₁ / X₀` and `D = {∞}` take `inner = {0}`, `e = 1` and the fields `X₀² ∂/∂X₁`,
`X₀ X₁ ∂/∂X₁`, `X₁² ∂/∂X₁`. They lift `∂/∂ξ`, `ξ ∂/∂ξ`, `ξ² ∂/∂ξ`, and their values (`valueForm`)
are `X₀⁴`, `X₀³ X₁`, `X₀² X₁²`. One relation is `X₀⁴` times the second minus `X₀³ X₁` times the
first. They generate: near `∞`, with `t = 1 / ξ`, the third is `t ξ² ∂/∂ξ = -t ∂/∂t` at `X₁ = 1`. -/
structure LogVectorFieldModel extends ProjectiveModel M where
  /-- the indices of the generating fields that follow the `n` partial derivatives -/
  I : Type
  [fintypeI : Fintype I]
  [decidableEqI : DecidableEq I]
  /-- the generating fields, as derivations of `K / k` -/
  derivation : Fin n ⊕ I → Derivation k K K
  /-- the number by which the lifted fields raise the degree of a form -/
  e : ℕ
  /-- the lifts of the fields to the cone: polynomial vector fields, that is, derivations of the
  polynomial ring; the component `l` of such a field is its value on `X l` -/
  vectorField : Fin n ⊕ I → Derivation k (MvPolynomial ι k) (MvPolynomial ι k)
  e_pos : 0 < e
  /-- the first `n` fields are the partial derivatives `∂/∂ξ_j` -/
  derivation_inl : ∀ j, derivation (.inl j) = partials k ξ j
  /-- the components have degree `e + 1`, so the fields raise degrees by `e` -/
  isHomogeneous_vectorField : ∀ p l, (vectorField p (X l)).IsHomogeneous (e + 1)
  /-- the fields preserve the ideal of the inner coordinates: they are logarithmic along the
  boundary -/
  vectorField_mem : ∀ p, ∀ F ∈ Ideal.span (X '' inner), vectorField p F ∈ Ideal.span (X '' inner)
  /-- at the generic point `vectorField p` is `derivation p` up to a multiple of the radial field -/
  aeval_vectorField : ∀ p l,
    aeval x (vectorField p (X l)) = derivation p (x l) + x l * aeval x (vectorField p (X 0))

attribute [instance] LogVectorFieldModel.fintypeI LogVectorFieldModel.decidableEqI

variable {M}

/-- The homogeneous coordinates as regular functions on the chart `0`. A complex point `p` of this
chart is a homomorphism from these functions to `ℂ`, so it has the coordinates `p ∘ Y.coord`. -/
def ProjectiveModel.coord (Y : ProjectiveModel M) (l : Y.ι) : M.ring :=
  ⟨Y.x l, by simpa [Y.ring_eq, Y.x_zero] using div_mem_chart (k := k) Y.x l 0⟩

@[simp] theorem ProjectiveModel.coord_zero (Y : ProjectiveModel M) : Y.coord 0 = 1 :=
  Subtype.ext Y.x_zero

theorem ProjectiveModel.coe_aeval_coord (Y : ProjectiveModel M) (F : MvPolynomial Y.ι k) :
    aeval Y.coord F = aeval Y.x F :=
  (Subalgebra.mvPolynomial_aeval_coe _ Y.coord F).symm

/-! ### The complex points of the cone -/

namespace LogVectorFieldModel

variable (C : LogVectorFieldModel M)

/-- The complex vector space that contains the cone. -/
abbrev AmbientSpace := C.ι → ℂ

/-- The indices of the generating fields. The partial derivative `∂/∂ξ_j` has the index `inl j`. -/
abbrev Φ := Fin n ⊕ C.I

/-- The coefficients of a linear combination of the generating fields. -/
abbrev FieldCoeffs := C.Φ → ℂ

/-- A *frame*: `n` fields, as the rows of a matrix of coefficients. They may be dependent. -/
abbrev Frame := Matrix (Fin n) C.Φ ℂ

/-- The value of the one-form `X_0 ^ 3 d(X_l / X_0) = X_0 (X_0 dX_l - X_l dX_0)` on the generating
field `p`. It is a form of degree `e + 3` that vanishes off the chart `0`. -/
noncomputable def valueForm (p : C.Φ) (l : C.ι) :=
  X 0 * (X 0 * C.vectorField p (X l) - X l * C.vectorField p (X 0))

theorem isHomogeneous_valueForm (p l) : (C.valueForm p l).IsHomogeneous (C.e + 3) := by
  have times (a b) : (X a * C.vectorField p (X b)).IsHomogeneous (1 + (C.e + 1)) :=
    (isHomogeneous_X k a).mul (C.isHomogeneous_vectorField p b)
  rw [show C.e + 3 = 1 + (1 + (C.e + 1)) by ring]
  exact (isHomogeneous_X k 0).mul ((times 0 l).sub (times l 0))

/-- At the generic point, where `x 0 = 1`, the form is the derivative of `x l` along the field. -/
theorem aeval_valueForm (p l) : aeval C.x (C.valueForm p l) = C.derivation p (C.x l) := by
  simp [valueForm, C.aeval_vectorField p l, C.x_zero]

/-- The Jacobian determinant of the étale coordinates `ξ` along the `n` generating fields with the
indices `b`, a regular function on the chart `0` (`coe_frameDet`). It is the determinant of their
`valueForm`s at `x 0 = 1`. For the partial derivatives it is `1`. -/
noncomputable def frameDet (b : Fin n → C.Φ) : M.ring :=
  aeval C.coord ((of C.valueForm).submatrix b C.coordIndex).det

theorem coe_frameDet (b) : C.frameDet b = jacobian (C.derivation ∘ b) ξ := by
  rw [frameDet, C.coe_aeval_coord, AlgHom.map_det, ← det_transpose]
  exact congrArg _ (Matrix.ext fun i j ↦ by simp [aeval_valueForm, C.x_coordIndex])

/-- The b-divisor `e n H - [frameDet]`, which stands for `K_Y + D`. A b-divisor is a real function
on the valuations of `K`, so it needs no smooth model. For functions `g`, `[g]` is
`v ↦ log max v(g b)`; if `1` is among them, as here, it is the pull-back of a hyperplane under the
map with the coordinates `g`. Here `H = [x]`.
Let `Y` be smooth and `D` have normal crossings. If the fields generate
`T(-log D)` twisted by `e H`, their determinants generate `e n H - (K_Y + D)`, and this
b-divisor equals `div (dξ₁ ∧ ⋯ ∧ dξₙ) + D`; with fewer fields it can be larger. In the example of
`LogVectorFieldModel` it is `[1, ξ] - [1, ξ, ξ²]`, minus the point at infinity, which is `div (dξ) +
D`. -/
noncomputable def logCanonical : CartierBDivisor k K :=
  (C.e * n) • .hyperplaneDivisor k C.x - .hyperplaneDivisor k (C.frameDet · : _ → K)

variable [Algebra k ℂ]

/-- The complex points of the affine cone over the model, without the vertex: the vectors `y ≠ 0`
that satisfy all homogeneous equations of `x` over `k`. -/
abbrev cone : Set C.AmbientSpace := {y | IsProjectiveSpecialization k C.x y}

/-- The tangent vector `∑ c_p field_p(y)` at `y` of the field with the coefficients `c`. -/
noncomputable def fieldAt (y : C.AmbientSpace) : C.FieldCoeffs →ₗ[ℂ] C.AmbientSpace :=
  (of fun p l ↦ aeval y (C.vectorField p (X l))).vecMulLinear

/-- The coordinates at `y` of the generating fields in the partial derivatives `∂/∂ξ_j`, one row for
each field, multiplied by `y 0 ^ 3` to make them polynomial (`fderiv_affine_fieldAt`). The values of
the field with the coefficients `c` are `c ᵥ* values y`; its *components*, which depend only on the
line through `y`, are the values at `affine y`. -/
noncomputable def values (y : C.AmbientSpace) : Matrix C.Φ (Fin n) ℂ :=
  of fun p j ↦ aeval y (C.valueForm p (C.coordIndex j))

/-- The `n` generating fields with the indices `b`, as the rows of a matrix of coefficients. The
partial derivatives `∂/∂ξ_j` are `frame inl`. -/
noncomputable def frame (b : Fin n → C.Φ) : C.Frame :=
  (1 : Matrix C.Φ C.Φ ℂ).submatrix b (Equiv.refl _)

/-- The matrix of the relations between the generating fields: `c ᵥ* relation y` is
`y 0 ^ (e + 3) • c - ∑ aⱼ ∂/∂ξ_j`, where the `aⱼ` are the values of `c` (`vecMul_relation`). For `y`
on the cone the tangent vector of this field at `y` is radial (`exists_fieldAt_relation_eq_smul`).
So adding it to a field changes the coefficients but not the vector tangent to the variety. -/
noncomputable def relation (y : C.AmbientSpace) : Matrix C.Φ C.Φ ℂ :=
  y 0 ^ (C.e + 3) • 1 - C.values y * C.frame .inl

/-- The points of the cone that lie off the boundary: some inner coordinate is not zero. The
holomorphic discs of this folder lie in it. -/
def interior : Set C.AmbientSpace := {y ∈ C.cone | ∃ b ∈ C.inner, y b ≠ 0}

/-- The homogeneous coordinates of a point of the chart `0` satisfy all equations of `x`. -/
theorem specializesOver_comp_coord (p : M.Point) : SpecializesOver k C.x (p ∘ C.coord) :=
  .comp_of_injective C.coord M.ring.val Subtype.val_injective p

theorem comp_coord_mem_cone (p : M.Point) : p ∘ C.coord ∈ C.cone :=
  ⟨Function.ne_iff.2 ⟨0, by simp⟩, fun F _ _ ↦ C.specializesOver_comp_coord p F⟩

/-- The points of the chart `0` lie off the boundary. -/
theorem comp_coord_mem_interior (p : M.Point) : p ∘ C.coord ∈ C.interior :=
  ⟨C.comp_coord_mem_cone p, 0, C.zero_mem, by simp⟩

/-- The coordinates `ξ` of a point of the chart `0`, which are its image under the étale cover, are
among its homogeneous coordinates. -/
theorem domain_eq_comp_coordIndex (p : M.Point) :
    M.etale.domain p = (p ∘ C.coord) ∘ C.coordIndex :=
  funext fun j ↦ congrArg p (Subtype.ext (C.x_coordIndex j).symm)

/-- On the chart `0` the values of `n` generating fields have the determinant `frameDet`. -/
theorem det_frame_mul_values (p : M.Point) (b) :
    (C.frame b * C.values (p ∘ C.coord)).det = p (C.frameDet b) := by
  rw [frame, one_submatrix_mul]
  exact ((comp_aeval_apply _ p _).trans (AlgHom.map_det ..)).symm

/-- On the chart `0` the fields that lift the `∂/∂ξ_i` have the values of the unit matrix. -/
theorem frame_inl_mul_values (p : M.Point) :
    C.frame .inl * C.values (p ∘ C.coord) = 1 := by
  -- The entry `(i, j)` says that a polynomial `G` vanishes at `p`. At the generic point this is
  -- the value of `∂ξ_j/∂ξ_i`.
  rw [frame, one_submatrix_mul]
  ext i j
  let G := C.valueForm (.inl i) (C.coordIndex j) - if i = j then 1 else 0
  have generic : aeval C.x G = 0 := by
    simpa [G, aeval_valueForm, C.derivation_inl, C.x_coordIndex, sub_eq_zero,
      apply_ite (aeval _)] using M.isTranscendenceBasis.1.partials_apply i j
  have special : aeval (p ∘ C.coord) G = 0 := C.specializesOver_comp_coord p G generic
  simpa [G, values, sub_eq_zero, apply_ite (aeval _), Matrix.one_apply] using special

/-- The homogeneous coordinates embed the chart `0` as a closed subspace of the ambient space. -/
theorem isClosedEmbedding_comp_coord : IsClosedEmbedding fun p : M.Point ↦ p ∘ C.coord := by
  have generates : Algebra.adjoin k (Set.range C.coord) = ⊤ :=
    Subalgebra.map_injective (f := M.ring.val) Subtype.val_injective <| by
      simp [AlgHom.map_adjoin, ← Set.range_comp', ProjectiveModel.coord, Subalgebra.range_val,
        C.ring_eq, chart, C.x_zero]
  exact ComplexPoint.isClosedEmbedding_generators generates

variable {C} {y : C.AmbientSpace} {c : C.FieldCoeffs}

theorem fieldAt_apply (l) : C.fieldAt y c l = ∑ p, c p * aeval y (C.vectorField p (X l)) := rfl

theorem vecMul_relation :
    c ᵥ* C.relation y = y 0 ^ (C.e + 3) • c - c ᵥ* C.values y ᵥ* C.frame .inl := by
  simp [relation, vecMul_sub, vecMul_smul]

/-- The one-form `X_0 ^ 3 d(X_l / X_0)` on the tangent vector of a field. -/
theorem dotProduct_aeval_valueForm (l) : c ⬝ᵥ (aeval y <| C.valueForm · l) =
    y 0 * (y 0 * C.fieldAt y c l - y l * C.fieldAt y c 0) := by
  simp [valueForm, dotProduct, fieldAt_apply, Finset.mul_sum, mul_sub, mul_add,
    mul_left_comm (c _)]

/-- At a point with `y 0 = 1` subtract a radial vector from the vector of a field, so that it points
along the hyperplane `y 0 = 1`. The values are coordinates of this vector. -/
theorem vecMul_values (one : y 0 = 1) :
    c ᵥ* C.values y = (C.fieldAt y c - C.fieldAt y c 0 • y) ∘ C.coordIndex :=
  funext fun j ↦ (dotProduct_aeval_valueForm _).trans (by simp [one, mul_comm])

/-- The values vanish off the chart `0`. -/
theorem values_eq_zero (off : y 0 = 0) : C.values y = 0 :=
  Matrix.ext (by simp [values, valueForm, off])

/-- Scaling the point by `t` multiplies the tangent vector of a field by `t ^ (e + 1)`. -/
theorem fieldAt_smul (t : ℂ) : C.fieldAt (t • y) c = t ^ (C.e + 1) • C.fieldAt y c := by
  ext l
  simp [fieldAt_apply, (C.isHomogeneous_vectorField ..).aeval_smul_eq_pow_mul, Finset.mul_sum,
    mul_add, mul_left_comm]

/-- Scaling the point by `t` multiplies the values by `t ^ (e + 3)`. -/
theorem values_smul (t : ℂ) : C.values (t • y) = t ^ (C.e + 3) • C.values y :=
  Matrix.ext fun p _ ↦ (C.isHomogeneous_valueForm p _).aeval_smul_eq_pow_mul ..

/-- The cone is stable under nonzero scalars. -/
theorem smul_mem_cone (hy : y ∈ C.cone) {t : ℂ} (ht : t ≠ 0) : t • y ∈ C.cone :=
  ⟨smul_ne_zero ht hy.1, fun F d hF zero ↦ by simp [hF.aeval_smul_eq_pow_mul, hy.2 F d hF zero]⟩

/-- The interior is stable under nonzero scalars. -/
theorem smul_mem_interior (hy : y ∈ C.interior) {t : ℂ} (ht : t ≠ 0) : t • y ∈ C.interior :=
  ⟨smul_mem_cone hy.1 ht, by simpa [ht] using hy.2⟩

/-- **Values are derivatives.** At a point with `y 0 = 1` the derivatives along a field of the
coordinates `ξ_j` of the affine point are its values. -/
theorem fderiv_affine_fieldAt (one : y 0 = 1) :
    fderiv ℂ affine y (C.fieldAt y c) ∘ C.coordIndex = c ᵥ* C.values y := by
  -- The quotient rule for `(y 0)⁻¹ • y`, along the vector `v` of the field.
  set v := C.fieldAt y c
  have quotient : fderiv ℂ affine y v = v - v 0 • y := by
    have derivative : HasFDerivAt affine _ y := ((hasFDerivAt_inv (one.trans_ne one_ne_zero)).comp y
      (hasFDerivAt_apply (𝕜 := ℂ) 0 y)).smul (hasFDerivAt_id y)
    simp [derivative.fderiv, one, sub_eq_add_neg]
  rw [quotient, vecMul_values one]

/-! ### Relations between the fields -/

variable (hy : y ∈ C.cone)
include hy

/-- The chain rule on the cone: the one-forms `X_0 ^ 3 d(X_l / X_0)` vanish on the relations. -/
theorem relation_mulVec_aeval_valueForm (l) : C.relation y *ᵥ (aeval y <| C.valueForm · l) = 0 := by
  -- The entry `p` says that a form `G` vanishes at `y`. It vanishes at the generic point.
  ext p
  let G := X 0 ^ (C.e + 3) * C.valueForm p l -
    ∑ j, C.valueForm p (C.coordIndex j) * C.valueForm (.inl j) l
  have hG : G.IsHomogeneous (C.e + 3 + (C.e + 3)) :=
    ((isHomogeneous_X_pow ..).mul (C.isHomogeneous_valueForm ..)).sub <| .sum _ _ _ fun j _ ↦
      (C.isHomogeneous_valueForm ..).mul (C.isHomogeneous_valueForm ..)
  have generic : aeval C.x G = 0 := by
    simpa [G, aeval_valueForm, C.x_zero, C.x_coordIndex, sub_eq_zero, C.derivation_inl,
      mul_comm] using M.isTranscendenceBasis.apply_eq_sum_smul (C.derivation p) (C.x l)
  have special : aeval y G = 0 := hy.2 G _ hG generic
  rw [relation, sub_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec]
  simpa [G, values, frame, mulVec, dotProduct, Matrix.one_apply, -mulVec_mulVec] using special

/-- At a point of the cone the values of a relation are zero. -/
theorem relation_mul_values : C.relation y * C.values y = 0 :=
  Matrix.ext fun p j ↦ congrFun (relation_mulVec_aeval_valueForm hy (C.coordIndex j)) p

/-- **Relations are radial.** Let the field with the coefficients `c` have the values `aⱼ` at `y`,
its coordinates in the partial derivatives for the étale coordinates `ξ`. At a point `y` of the cone
the vector of the field `c ᵥ* relation y = y 0 ^ (e + 3) • c - ∑ aⱼ ∂/∂ξ_j` is a multiple of `y`, so
it is zero as a tangent vector of projective space. Such fields can be added to a field without
changing its values or its curvature. -/
theorem exists_fieldAt_relation_eq_smul : ∃ s : ℂ, C.fieldAt y (c ᵥ* C.relation y) = s • y := by
  -- Off the chart `0` the relations are zero. On it all `d(X_l / X_0)` vanish on the vector `v`.
  obtain off | chart := eq_or_ne (y 0) 0
  · exact ⟨0, by simp [relation, values_eq_zero off, off]⟩
  set v := C.fieldAt y (c ᵥ* C.relation y)
  have zero (l) : y 0 * (y 0 * v l - y l * v 0) = 0 := by
    rw [← dotProduct_aeval_valueForm, ← dotProduct_mulVec, relation_mulVec_aeval_valueForm hy,
      dotProduct_zero]
  exact ⟨v 0 / y 0, funext fun l ↦ by grind [Pi.smul_apply, smul_eq_mul, zero l]⟩

/-- A point of the cone with `y 0 ≠ 0` is on the line of a point `p` of the chart `0`. -/
theorem exists_proportional_comp_coord (ho : y 0 ≠ 0) :
    ∃ p : M.Point, Proportional (p ∘ C.coord) y := by
  obtain ⟨φ, hφ⟩ := (SpecializesOver.div_of_forall_isHomogeneous hy.2 ho).exists_algHom
  refine ⟨φ.comp (Subalgebra.inclusion C.ring_eq.le), .symm ⟨_, inv_ne_zero ho, funext fun l ↦ ?_⟩⟩
  simpa [ProjectiveModel.coord, C.x_zero, div_eq_inv_mul] using! hφ l

end LogVectorFieldModel

end Hyperbolic
