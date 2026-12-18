import Lib.Automorphic.Jet.Grading
import Lib.Padic.Display.GrothendieckMessing
import New.Period.Display.DeRhamPrime.Defs

/-!
# The de Rham bundle on a chart of the integral model

This file builds, on affine charts of the integral model of a Shimura variety, the adjoint de Rham
bundle with its flat connection, and the action on it of Hecke correspondences. The plan and reading
order of the folder are in `DeRhamPrime.Defs`.

Let `D` be a datum (a Lie algebra `𝔤` over `ℤ` with a Hermitian symmetric domain), `𝔤'` the
noncompact part of `𝔤`, `T` the tower of its Shimura varieties of all levels, `v` a `p`-adic place
of `ℂ`, and `e` a de Rham prime (`DeRhamPrime`), a large split prime at which the bundle has good
reduction. A *symmetry* `χ` of `T` is a Hecke map composed with a deck transformation; it gives
a *sheet*, a copy of the domain on which the function field of `T` consists of meromorphic functions
(`onSheet`). The *jets* are the gradients `ξ_i`, for the Killing form, of the coordinates, the
`∂_k ξ_i` and the `∂_k H`, `H = 2 ∑ ∂_i ξ_i`. Their Killing products with a vector of `𝔤'` are
derivatives of its vector field. On a chart `c` some of these, numbered by their order, are
coordinates on `𝔤'` on every sheet; the matrix that takes a vector to them is the *flat frame*
(`Chart.frame`). What does not depend on the prime is stated for each `JetChart`.

In these coordinates the connection and the bracket have coefficients in the ring of `c`, because
they are computed from Killing products of jets and the Gram matrix is invertible. The main result
is that they form a *Hodge chart*, a flat filtered bundle of Lie algebras with perfect Killing form
(`Chart.bundle`): at the points of the domain the fibre is split with its filtration
(`exists_fibreMap_eq`), and `kodairaSpencer` holds;
`Display.FrobeniusStructure` adds the Frobenius. The jets of a second chart, pulled back along a
symmetry `ψ`, are combinations of those of the first, by the chain rule; the coefficients form the
*gauge matrix* `G` (`Chart.gauge`). It is a cocycle (`gauge_mul`) that is compatible with the
connections, the brackets and the filtrations. The file is used first in
`New.Period.Display.Link`, to transport frames along Hecke correspondences.

Reference: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024 (arXiv 2405.12392), Prop 7.1, Prop 7.5 (flat filtered bundle on the integral model); Hecke
action: Harris 1985, Milne 1990, Lovering 2017 (arXiv 1605.02717).
-/

open Matrix MulSemiringAction

noncomputable section

namespace HermitianDatum.CongruenceTower

open HermitianDatum.CongruenceTower.FunctionField

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m}

/-- The translate `χ • a` of an element of the function field as a meromorphic function on the
domain. It is the function `a` on the sheet `χ`, the copy of the domain in the tower that belongs to
the symmetry `χ`. -/
def onSheet (χ : T.Symmetry) : T.FunctionField →+* D.Meromorphic := val.comp (toRingHom _ _ χ)

theorem onSheet_one : onSheet (1 : T.Symmetry) = val :=
  RingHom.ext fun a ↦ congrArg val (one_smul _ a)

/-- The function `ψ • a` on the sheet `χ` is the function `a` on the sheet `χ ψ`. -/
theorem onSheet_smul (χ ψ : T.Symmetry) (a) : onSheet χ (ψ • a) = onSheet (χ * ψ) a :=
  congrArg val (mul_smul ..).symm

theorem onSheet_comp (χ ψ : T.Symmetry) : (onSheet χ).comp (toRingHom _ _ ψ) = onSheet (χ * ψ) :=
  RingHom.ext (onSheet_smul χ ψ)

/-- On the sheet `α χ` a function is the pull-back along `α⁻¹` of the function on the sheet `χ`. -/
theorem onSheet_hecke_mul (α : D.rationalGroup) (χ : T.Symmetry) (a : T.FunctionField) :
    onSheet (Symmetry.hecke T α * χ) a = D.ratPull α.1⁻¹.1 (onSheet χ a) :=
  (onSheet_smul ..).symm.trans (val_hecke_smul ..)

namespace JetChart

variable {H : MinusculeChevalleyLattice m D.dim} (c : T.JetChart v H) (χ : T.Symmetry)

/-! ### Jets on the sheets -/

/-- The embedding of the ring of the chart in the meromorphic functions on the sheet `χ`. -/
abbrev toSheet : c.ring →+* D.Meromorphic := (onSheet χ).comp c.ring.subtype

/-- The affine coordinates of the chart (`chartCoord`), ratios `θ_(J (i + 1)) / θ_(J 0)` of the
forms `θ` of the lowest model, as functions on the sheet `χ` (`onSheet`). -/
def sheetCoord (i : Fin D.dim) : D.Meromorphic := onSheet χ (chartCoord c.J i)

theorem sheetCoord_hecke_mul (α : D.rationalGroup) :
    c.sheetCoord (Symmetry.hecke T α * χ) = D.ratPull α.1⁻¹.1 ∘ c.sheetCoord χ :=
  funext fun _ ↦ onSheet_hecke_mul ..

variable {c χ} in
/-- On the sheet of a deck transformation the coordinates are those of the lowest model. -/
theorem sheetCoord_of_mem_deckGroup (deck : χ ∈ T.deckGroup) :
    c.sheetCoord χ = D.affineCoord (T.baseModel.θ · ∘ c.J) := by
  rw [← val_comp_chartCoord, ← smul_chartCoord_of_mem_deckGroup deck]
  rfl

/-- The partial derivatives in the coordinates of the chart, on the sheet `χ`. -/
abbrev partialDeriv (i : Fin D.dim) : Derivation ℂ D.Meromorphic D.Meromorphic :=
  D.fixedChart.partialDerivWrt (c.sheetCoord χ) i

/-- The matrix whose columns are the jets `c.β` that give the coordinates of the chart, as
meromorphic vectors of `𝔤` on the sheet `χ`. -/
abbrev jets : Matrix (Fin n) (Fin m) D.Meromorphic := D.fixedChart.jetMatrix (c.sheetCoord χ) c.β

/-- The jets at the basis vectors of degree `-1` are the gradients. -/
theorem submatrix_jets_tangentRoot :
    (c.jets χ).submatrix id H.tangentRoot = D.fixedChart.gradient (c.sheetCoord χ) :=
  ext_col fun i ↦ congrArg (D.fixedChart.gradientJet _) (c.isGradedByOrder.tangentRoot i)

theorem toSheet_injective : Function.Injective (c.toSheet χ) :=
  (onSheet χ).injective.comp Subtype.val_injective

/-- The affine coordinates are coordinates at a general point of every sheet. -/
theorem det_jacobian_ne_zero :
    (Derivation.jacobian D.fixedChart.del (c.sheetCoord χ)).det ≠ 0 := by
  -- By the chain rule, as the Jacobian matrix of `χ` is invertible.
  have chain : Derivation.jacobian D.fixedChart.del (c.sheetCoord χ) =
      val.mapMatrix (jacobian c.J c.J χ) *
        Derivation.jacobian D.fixedChart.del (val ∘ chartCoord c.J) :=
    Matrix.ext fun _ q ↦ derivation_apply_eq_sum c.J val (D.fixedChart.del q) _
  rw [chain, det_mul, ← val.map_det, val_comp_chartCoord]
  exact mul_ne_zero (by simpa using det_ne_zero_of_right_inverse (jacobian_mul_map c.J c.J))
    (IsCanonical.isPrincipal.det_jacobian_ne_zero c.J)

theorem partialDeriv_coord (k i) :
    c.partialDeriv χ k (onSheet χ (chartCoord c.J i)) = if k = i then 1 else 0 :=
  Chart.partialDerivWrt_coord_eq_ite (c.det_jacobian_ne_zero χ) ..

/-- The partial derivatives on the function field are those on each sheet. -/
theorem onSheet_gradient (i a) :
    onSheet χ (gradient c.J i a) = c.partialDeriv χ i (onSheet χ a) := by
  rw [derivation_apply_eq_sum c.J]
  simp [partialDeriv_coord]

/-! ### Products of jets -/

/-- The functions `c.killingProducts` are the products of the jets on every sheet. -/
theorem map_killingProducts (o) :
    (c.killingProducts o).map (c.toSheet χ) =
      D.fixedChart.productMatrix (c.sheetCoord χ) c.β o := by
  -- Every sheet is a rational translate `α κ` of the sheet of a deck transformation `κ`.
  obtain ⟨α, κ, deck, rfl⟩ := χ.exists_eq_hecke_mul_deckGroup
  -- The claim holds on the sheet `κ`, which fixes the products and the coordinates.
  have on_deck : (c.killingProducts o).map (c.toSheet κ) =
      D.fixedChart.productMatrix (c.sheetCoord κ) c.β o := by
    ext a b
    rw [sheetCoord_of_mem_deckGroup deck, ← c.val_products]
    exact congrArg val (c.J.smul_chartRing deck _)
  -- On the sheet `α κ` both sides are the pull-backs along `α⁻¹`.
  rw [sheetCoord_hecke_mul, Chart.productMatrix_pull (g := α.1⁻¹.1.map (↑)) α⁻¹.2, ← on_deck]
  exact Matrix.ext fun _ _ ↦ onSheet_hecke_mul ..

/-- The Killing form is perfect on the lattice that the basis spans: the Gram determinant is the
unit `δ`. -/
theorem isUnit_det_gram : IsUnit c.gram.det := by
  simpa only [c.δ_eq, RingHom.map_det] using! c.isUnit_δ

section

variable {c} {n' : ℕ} {L : LieLattice n'} {K : Type} [CommRing K] {j : c.ring →+* K}
    {U : Matrix (Fin n') (Fin m) K}
  (products : ∀ o, (c.killingProducts (.inl o)).map j = L.killingProducts U o)
include products

/-- Let the columns of `U` have the same Killing products as the jets. Those of `U` times the
inverse Gram matrix are dual to them. -/
theorem mul_mul_inv_gram : Uᵀ * L.killing K * (U * c.gram⁻¹.map j) = 1 := by
  rw [← Matrix.mul_assoc, ← LieLattice.killingProducts, ← products, ← Matrix.map_mul,
    mul_nonsing_inv _ c.isUnit_det_gram, Matrix.map_one _ (map_zero j) (map_one j)]

/-- The structure constants are the Killing products of the columns of `U` with the brackets of the
dual vectors. -/
theorem map_table (k) : (c.table k).map j =
    Uᵀ * L.killing K * L.ad K ((U * c.gram⁻¹.map j).col k) * (U * c.gram⁻¹.map j) := by
  have combination : (∑ l, c.gram⁻¹ l k • c.killingProducts (.inl l)).map j =
      ∑ l, j (c.gram⁻¹ l k) • L.killingProducts U l := by
    ext
    simp [Matrix.sum_apply, ← products]
  rw [table, Matrix.map_mul, combination, col_mul_eq_mulVec_col, L.ad_mulVec_eq_sum_smul_ad_col]
  simp [LieLattice.killingProducts, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

end

/-! ### Frames at complex points -/

/-- The map from `𝔤` to the fibre of the bundle at the point `y` of the domain, in the frame `h`:
the coordinates of a vector are its Killing products with the jets at `y`. -/
def fibreMap (y : D.domain) (h : GL (Fin m) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  h.1 * (((c.jets 1).map (·.value y))ᵀ * D.killing ℂ)

section

variable {c} {y : D.domain} {x : c.ring →+* ℂ} (hx : (Point.ofCone (y, 1)).IsAbove x)
include hx

/-- At a point of the domain that lies on the chart the first coordinate is not zero. -/
theorem θ_ne_zero : T.baseModel.θ y (c.J 0) ≠ 0 := by
  simpa [Point.ofCone_coord] using c.coord_ne_zero hx

/-- There the affine coordinates are local coordinates. -/
theorem isCoordAt : D.fixedChart.IsCoordAt (c.sheetCoord 1) y := by
  rw [sheetCoord_of_mem_deckGroup (one_mem _)]
  exact c.J.isCoordAt T.weight_pos (θ_ne_zero hx)

/-- The values of the functions `c.killingProducts` at `x` are the products of the jets at `y`. -/
theorem map_killingProducts_eq_value (o) :
    (c.killingProducts (.inl o)).map x = (D.killingProducts (c.jets 1) o).map (·.value y) := by
  rw [← Chart.productMatrix, ← c.map_killingProducts, toSheet, onSheet_one]
  exact Matrix.ext fun _ _ ↦ (evaluationGraph.value_eq (hx _)).2.symm

variable {E S} (frame : D.IsHodgeProjection H (hodgeCocharacter y.1) E S)
include frame

/-- Let `x` be the point of the chart `c` below the point `y` of the domain, and `E` a projection
onto the split form `H` of `𝔤'` that takes the Hodge cocharacter of `y` to `μ`. The map from `𝔤` to
the fibre, in any frame `h`, is `E` followed by an isomorphism `g` to the fibre that keeps brackets
and is block triangular, so respects the Hodge filtrations. -/
theorem exists_fibreMap_eq : ∃ g ∈ H.triangularMod H.μ ⊥, g • H.table ℂ = c.table.map x ∧
    ∀ h, c.fibreMap y h = (h * g).1 * E := by
  -- The images `U` of the jets under `E` have the same Killing products, so taking the products
  -- with them is an isomorphism `g` to the fibre.
  have coord := isCoordAt hx
  let U := E * (c.jets 1).map (·.value y)
  have products (o) : (c.killingProducts (.inl o)).map x = H.killingProducts U o :=
    (map_killingProducts_eq_value hx o).trans (coord.map_value_killingProducts frame _ o)
  let g : GL (Fin m) ℂ := .mkOfMulEqOne _ _ (mul_mul_inv_gram products)
  have values : g.1 * E = ((c.jets 1).map (·.value y))ᵀ * D.killing ℂ :=
    coord.transpose_mul_killing_mul frame c.β
  -- A jet of order `r` is orthogonal to the degrees `≥ r`.
  have upper : g ∈ H.triangularMod H.μ ⊥ :=
    c.isGradedByOrder.mem_triangularMod fun _ _ ↦ coord.vecMul_killing_apply_eq_zero frame
  exact ⟨g, upper, (funext (map_table products)).symm,
    fun h ↦ by rw [fibreMap, ← values, Units.val_mul, Matrix.mul_assoc]⟩

/-- So the fibre at `y` is the split Lie algebra with its Hodge filtration. -/
theorem isSplitBracket : H.IsSplitBracket (c.table.map x) :=
  have ⟨g, upper, lie, _⟩ := exists_fibreMap_eq hx frame
  ⟨g⁻¹, inv_mem upper, inv_smul_eq_iff.2 lie.symm⟩

end

end JetChart

namespace DeRhamPrime

/-- A chart on which the de Rham bundle is trivial: an affine open part of the integral model at the
prime of `e` (a large split prime of good reduction), with étale coordinates, and with coordinates
on the bundle of Lie algebras `𝔤'` over it. Each of these is a *jet*, made of derivatives of the
gradients of the coordinates, and `β` lists which ones. On a modular curve with the coordinate `t`,
the vector with the field `f ∂ / ∂ t` has the coordinates `f`, `f'`, `2 f''`. -/
abbrev Chart (e : T.DeRhamPrime v m) : Type := T.JetChart v e.hodge

variable (e) in
/-- A Hodge frame at the base point of the domain, fixed once and for all: a map of Lie algebras
from `𝔤` to the split form `e.hodge` that kills the compact part, is an isomorphism on `𝔤'`, and
takes the Hodge cocharacter of the base point to `μ`. Its entries are read as constant functions. -/
abbrev hodgeFrame : Matrix (Fin m) (Fin n) D.Meromorphic :=
  (e.exists_hodgeFrame D.basePoint).choose.map (algebraMap ℂ _)

namespace Chart

open JetChart

variable (c c' c'' : e.Chart) (ψ ψ' χ : T.Symmetry)

/-! ### The connection and the bracket -/

/-- The jets lie in `𝔤'`, so the Hodge frame keeps their Killing products with all vectors. -/
theorem transpose_mul_killing_mul_hodgeFrame :
    (e.hodgeFrame * c.jets χ)ᵀ * e.hodge.killing D.Meromorphic * e.hodgeFrame =
      (c.jets χ)ᵀ * D.killing D.Meromorphic := by
  -- The frame is the projection onto a direct factor, which contains the jets.
  obtain ⟨S, frame⟩ := (e.exists_hodgeFrame D.basePoint).choose_spec
  refine (frame.toIsDirectFactor.map (algebraMap ℂ _)).transpose_mul_killing_mul ?_
  rw [← Matrix.map_mul]
  exact Chart.map_algebraMap_mul_jetMatrix (y := D.basePoint) frame.mem_centroid frame.mul_mulVec

/-- The Hodge frame takes the jets to vectors of the split Lie algebra with the same products. -/
theorem map_killingProducts_hodgeFrame (o) : (c.killingProducts (.inl o)).map (c.toSheet χ) =
    e.hodge.killingProducts (e.hodgeFrame * c.jets χ) o := by
  obtain ⟨S, frame⟩ := (e.exists_hodgeFrame D.basePoint).choose_spec
  exact (c.map_killingProducts χ _).trans
    ((frame.isHom.map _).killingProducts_mul (c.transpose_mul_killing_mul_hodgeFrame χ) ▸ rfl)

/-- **The flat frame** on the sheet `χ` (the copy of the domain that belongs to the symmetry `χ`):
the matrix that takes a vector of the split form of `𝔤'` to its coordinates in the bundle, its
Killing products with the jets. Its columns are flat sections (`form_mul_frame`). -/
def frame : GL (Fin m) D.Meromorphic :=
  .mkOfMulEqOne _ _ (mul_mul_inv_gram (c.map_killingProducts_hodgeFrame χ))

theorem val_frame :
    (c.frame χ).1 = (e.hodgeFrame * c.jets χ)ᵀ * e.hodge.killing D.Meromorphic := rfl

/-- The flat frame is an isomorphism of Lie algebras. -/
theorem frame_smul_table : c.frame χ • e.hodge.table _ = c.table.map (c.toSheet χ) :=
  (funext (map_table (c.map_killingProducts_hodgeFrame χ))).symm

/-- The connection form `ω_i` in the direction of the `i`-th coordinate. Its entries are the Killing
products `B(∂_i v_a, v'_b)`, for the jets `v_a` of the basis and the basis `v'_b` dual to them for
`B`. The inverse Gram matrix passes from `v` to `v'`. So `∂_i v_a = ∑_b (ω_i)_ab v_b`
(`map_partialDeriv_jets`). -/
def connectionForm (i : Fin D.dim) : Matrix (Fin m) (Fin m) c.ring :=
  c.killingProducts (.inr i) * c.gram⁻¹

theorem map_connectionForm (i) : (c.connectionForm i).map (c.toSheet χ) =
    ((c.jets χ).map (c.partialDeriv χ i))ᵀ * D.killing D.Meromorphic *
      (c.jets χ * c.gram⁻¹.map (c.toSheet χ)) := by
  rw [connectionForm, Matrix.map_mul, ← Matrix.mul_assoc, c.map_killingProducts]
  rfl

/-- The flat frame `g` satisfies `g E = Vᵀ B` with the jets `V`, the Hodge frame `E` and the Killing
form `B`. The last two are constant, so `(∂ g) E = (∂ V)ᵀ B`. -/
theorem map_frame_mul_hodgeFrame (δ : Derivation ℂ D.Meromorphic D.Meromorphic) :
    (c.frame χ).1.map δ * e.hodgeFrame = ((c.jets χ).map δ)ᵀ * D.killing D.Meromorphic := by
  have coordinates : (c.frame χ).1 * e.hodgeFrame = (c.jets χ)ᵀ * D.killing D.Meromorphic :=
    c.transpose_mul_killing_mul_hodgeFrame χ
  simpa only [← D.map_killing (algebraMap ℂ D.Meromorphic), Derivation.matrix_map_mul,
    Derivation.map_map_algebraMap, Matrix.mul_zero, add_zero, transpose_map] using
    congr(($coordinates).map δ)

/-- The frame `g` is flat: `∂_i g = ω_i g`. -/
theorem form_mul_frame (i) : (c.connectionForm i).map (c.toSheet χ) * (c.frame χ).1 =
    (c.frame χ).1.map (c.partialDeriv χ i) := by
  -- The inverse of `g` is `E V` times the inverse Gram matrix, so `ω = (∂ g) g⁻¹`.
  rw [← Units.eq_mul_inv_iff_mul_eq, map_connectionForm, ← map_frame_mul_hodgeFrame,
    Matrix.mul_assoc, ← Matrix.mul_assoc e.hodgeFrame]
  rfl

/-- **The derivatives of the jets** `V` are their combinations with the connection form:
`∂_i V = V ω_iᵀ`. -/
theorem map_partialDeriv_jets (i) : (c.jets χ).map (c.partialDeriv χ i) =
    c.jets χ * ((c.connectionForm i).map (c.toSheet χ))ᵀ := by
  -- Both sides have the same Killing products with all vectors: multiply `∂ g = ω g` by `E`.
  let ω := (c.connectionForm i).map (c.toSheet χ)
  have := (D.isKilling.isUnit_killing D.Meromorphic).invertible
  refine transpose_injective (mul_left_injective_of_invertible (D.killing D.Meromorphic) ?_)
  calc ((c.jets χ).map (c.partialDeriv χ i))ᵀ * D.killing D.Meromorphic
    _ = ω * ((c.frame χ).1 * e.hodgeFrame) := by
      rw [← map_frame_mul_hodgeFrame, ← form_mul_frame, Matrix.mul_assoc]
    _ = (c.jets χ * ωᵀ)ᵀ * D.killing D.Meromorphic := by
      rw [val_frame, transpose_mul_killing_mul_hodgeFrame]
      simp [Matrix.mul_assoc]

/-- The Killing form of the structure constants `c.table`, which belong to the dual basis, is
inverse to the transposed Gram matrix of the jets. -/
theorem gram_mul_killing : c.gramᵀ * c.table.killing = 1 := by
  -- On a sheet the frame `g = Uᵀ K` is an isometry, and `g U` is the Gram matrix. Multiply the
  -- isometry by `Uᵀ` and cancel `g`.
  let j := c.toSheet 1
  let g := c.frame 1
  let U := e.hodgeFrame * c.jets 1
  have frame : g.1 = Uᵀ * e.hodge.killing _ := rfl
  have gram : c.gram.map j = g.1 * U := c.map_killingProducts_hodgeFrame 1 none
  have isometry : g.1ᵀ * c.table.killing.map j * g.1 = e.hodge.killing _ := by
    rw [← StructureConstants.killing_map, ← c.frame_smul_table 1,
      StructureConstants.transpose_mul_killing_smul_mul, e.hodge.killing_table]
  refine map_injective (f := j) (c.toSheet_injective 1) (g.mul_left_inj.1 ?_)
  calc (c.gramᵀ * c.table.killing).map j * g.1
    _ = Uᵀ * (g.1ᵀ * c.table.killing.map j * g.1) := by simp [transpose_map, gram, mul_assoc]
    _ = (1 : Matrix _ _ _).map j * g.1 := by simp [isometry, ← frame]

/-- **Kodaira–Spencer**: modulo `F⁰`, the bracket with a tangent vector is the covariant derivative.
Let `w_b` be a member of the dual basis that lies in `F⁰`. Its bracket with the `s`-th member of
degree `-1` is `-ω_s w_b` modulo `F⁰`. The coordinates modulo `F⁰` have the indices
`tangentRoot i`. -/
theorem kodairaSpencer (s i b) (nonneg : -1 < e.hodge.degree e.hodge.μ b) :
    c.table (e.hodge.tangentRoot s) (e.hodge.tangentRoot i) b =
      -c.connectionForm s (e.hodge.tangentRoot i) b := by
  -- The coordinates of degree `-1` are the products with the gradients `ξ_i`, the components of the
  -- vector field. The field of `w_b` vanishes at the point, so that of the bracket is minus its
  -- derivative along the field of the `s`-th member, which is `∂_s`.
  let τ := e.hodge.tangentRoot
  let j := c.toSheet 1
  let V := c.jets 1
  let W := V * c.gram⁻¹.map j
  let δ := c.partialDeriv 1
  let ξ (l) := V.col (τ l)
  let B (x y : Fin n → D.Meromorphic) := x ⬝ᵥ D.killing _ *ᵥ y
  have products (o) : _ = D.killingProducts V o := c.map_killingProducts 1 (.inl o)
  -- The columns of `W` are dual to the jets, and their products with the derivatives are `ω`.
  have dual (a b) : B (V.col a) (W.col b) = (1 : Matrix _ _ _) a b :=
    (mul_mul_apply ..).symm.trans (congrFun₂ (mul_mul_inv_gram products) a b)
  have derivative (l a b) : B (δ l ∘ V.col a) (W.col b) = j (c.connectionForm l a b) :=
    ((congrFun₂ (c.map_connectionForm 1 l) a b).trans (mul_mul_apply ..)).symm
  have ne (l) : τ l ≠ b := ne_of_apply_ne (e.hodge.degree e.hodge.μ) (by simp [τ, nonneg.ne])
  refine c.toSheet_injective 1 ?_
  calc j (c.table (τ s) (τ i) b) = B (ξ i) ⁅W.col (τ s), W.col b⁆ := by
        rw [← map_apply (f := j), map_table products, Matrix.mul_assoc]
        exact mul_mul_apply ..
    _ = ∑ l, (B (δ l ∘ ξ i) (W.col (τ s)) * B (ξ l) (W.col b) -
          B (ξ l) (W.col (τ s)) * B (δ l ∘ ξ i) (W.col b)) := by
        rw [show ξ = _ from congrArg col (c.submatrix_jets_tangentRoot 1)]
        exact Chart.col_gradient_dotProduct_lie (c.det_jacobian_ne_zero 1) ..
    _ = j (-c.connectionForm s (τ i) b) := by
        -- The first terms vanish, as `τ l ≠ b`; of the second only that with `l = s` is left.
        simp [ξ, τ, dual, derivative, ne, Matrix.one_apply]

theorem isCommuting_partialDeriv : Derivation.IsCommuting (c.partialDeriv χ) :=
  Chart.isCommuting_partialDerivWrt (c.det_jacobian_ne_zero χ)

/-- **Parallel transport keeps the bracket.** The connection of the chart has a fundamental solution
`Z`, the transport from `t` to `t + X` in the coordinates `t`, and `Z` takes the structure constants
of the bundle at `t` to those at `t + X`. -/
theorem exists_isFundamental : ∃ Z : GL (Fin m) (polydiscRing p _ c.ring),
    (c.etaleChart e.isEtaleTower).IsFundamental c.connectionForm Z ∧
      Z • c.table.map (algebraMap c.ring _) =
        c.table.map ((c.etaleChart e.isEtaleTower).expansion p) :=
  (c.etaleChart e.isEtaleTower).exists_isFundamental e.ne_two
    (PadicPlace.integers.isUnit_natCast c.const) (c.toSheet_injective 1)
    (c.isCommuting_partialDeriv 1) (c.partialDeriv_coord 1) (fun i ↦ (c.form_mul_frame 1 i).symm)
    (c.frame_smul_table 1)

/-! ### The map to the fibre -/

section

variable {c} {y : D.domain} {x : c.ring →+* ℂ} (hx : (Point.ofCone (y, 1)).IsAbove x)
include hx

/-- In each frame that takes the bracket of the fibre to that of the split Lie algebra, the map from
`𝔤` to the fibre keeps brackets. -/
theorem isHom_fibreMap {h} (lie : h • c.table.map x = e.hodge.table ℂ) :
    D.IsHom e.hodge.toLieLattice (c.fibreMap y h) := by
  obtain ⟨E, S, frame⟩ := e.exists_hodgeFrame y
  obtain ⟨g, -, lie', eq⟩ := exists_fibreMap_eq hx frame
  have aut : h * g ∈ e.hodge.autGroup ℂ := by
    rw [← LieLattice.smul_table_eq_iff, mul_smul, lie', lie]
  exact eq h ▸ LieLattice.IsHom.mul aut frame.isHom

/-- The map from `𝔤` to the fibre is onto, so it cancels on the right of a product. -/
theorem mul_fibreMap_injective (h) :
    Function.Injective (· * c.fibreMap y h : Matrix (Fin m) (Fin m) ℂ → _) := by
  obtain ⟨E, S, frame⟩ := e.exists_hodgeFrame y
  obtain ⟨g, -, -, eq⟩ := exists_fibreMap_eq hx frame
  refine mul_left_injective_of_inv _ (S * (h * g)⁻¹.1) ?_
  rw [eq, Matrix.mul_assoc, ← Matrix.mul_assoc E, frame.mul_eq_one, Matrix.one_mul, Units.mul_inv]

end

/-- The ring of functions on the chart embeds in `ℂ` by evaluation `x` at a very general point,
where the fibre is the split Lie algebra with its Hodge filtration. -/
theorem exists_injective_isSplitBracket :
    ∃ x : c.ring →+* ℂ, Function.Injective x ∧ e.hodge.IsSplitBracket (c.table.map x) := by
  -- At a very general point `y` no form vanishes, so evaluation embeds the function field in `ℂ`.
  obtain ⟨⟨y, s⟩, generic⟩ := exists_injective_evalForm D T.weight
  obtain ⟨ℓ, values⟩ := evaluationGraph.exists_ringHom_of_ne_zero (t := evalForm (y, s))
    fun _ ↦ (map_ne_zero_iff _ generic).2
  obtain ⟨E, S, frame⟩ := e.exists_hodgeFrame y
  let x := ℓ.comp c.ring.subtype
  have hx : (Point.ofCone (y, 1)).IsAbove x :=
    fun f ↦ evaluationGraph.of_isScalarMultiple (values f) (isScalarMultiple_evalForm y s 1)
  exact ⟨x, ℓ.injective.comp c.ring.subtype_injective, isSplitBracket hx frame⟩

/-! ### The bundle -/

/-- **The de Rham bundle** on the chart: the noncompact part `𝔤'` with its connection and bracket,
in the coordinates given by jets. -/
def bundle : e.hodge.Chart p c.ring where
  toEtaleChart := c.etaleChart e.isEtaleTower
  form := c.connectionForm
  fundamental := c.exists_isFundamental.choose
  isFundamental := c.exists_isFundamental.choose_spec.1
  table := c.table
  isLargeCharacteristic := PadicPlace.integers.isUnit_natCast c.const _ <|
    (Fact.out : p.Prime).dvd_factorial.not.2 e.characteristicBound_lt.not_ge
  isUnit_killing := .of_mul_eq_one_right _ c.gram_mul_killing
  smul_table := c.exists_isFundamental.choose_spec.2
  exists_injective_isSplitBracket := c.exists_injective_isSplitBracket
  table_add_form s i j nonneg := by simp [c.kodairaSpencer s i j nonneg]

/-! ### The gauge matrix -/

/-- On the sheet `χ` the Jacobian matrix is that of the coordinates of `c'` on the sheet `χ ψ` with
respect to those of `c` on the sheet `χ`. -/
theorem map_jacobian : (jacobian c.J c'.J ψ).map (onSheet χ) =
    Derivation.jacobian (c.partialDeriv χ) (c'.sheetCoord (χ * ψ)) := by
  ext i k
  exact (c.onSheet_gradient χ k _).trans (congrArg _ (onSheet_smul ..))

/-- The covariant derivative `∑ u_k (∂_k w + w ω_k)` along the vector field `∑ u_k ∂_k`, where `ω`
is the connection form. Here `w` lists the coefficients of a combination of the jets. -/
def covariant (u : Fin D.dim → T.FunctionField) (w : Fin m → T.FunctionField) :
    Fin m → T.FunctionField :=
  ∑ k, u k • (gradient c.J k ∘ w + w ᵥ* (c.connectionForm k).map c.ring.subtype)

/-- **The covariant derivative is differentiation in the basis of jets.** Let `w` be the
coefficients of a combination of the jets, read as meromorphic functions on the domain by the
symmetry `χ` (`onSheet`). The derivative of this combination along `∑ u_k ∂_k` has the coefficients
`c.covariant u w`. -/
theorem jets_mulVec_covariant (u w) : c.jets χ *ᵥ (onSheet χ ∘ c.covariant u w) =
    ∑ k, onSheet χ (u k) • c.partialDeriv χ k ∘ (c.jets χ *ᵥ (onSheet χ ∘ w)) := by
  have map : onSheet χ ∘ c.covariant u w = ∑ k, onSheet χ (u k) •
      (c.partialDeriv χ k ∘ onSheet χ ∘ w +
        (onSheet χ ∘ w) ᵥ* (c.connectionForm k).map (c.toSheet χ)) := by
    ext
    simp [covariant, ← onSheet_gradient, vecMul, dotProduct]
  -- By the Leibniz rule and `∂_k V = V ω_kᵀ`, each term is a derivative.
  simp only [map, mulVec_sum, mulVec_smul, mulVec_add, Derivation.comp_mulVec,
    map_partialDeriv_jets, ← mulVec_mulVec, mulVec_transpose, add_comm]

/-- By Griffiths transversality, if the coefficients `w` vanish in the degrees `≥ s`, their
covariant derivative vanishes in the degrees `> s`. -/
theorem covariant_apply_eq_zero (u) {w} {s : ℕ}
    (zero : ∀ j, s ≤ e.hodge.degree e.hodge.μ j → w j = 0) (b)
    (lt : s < e.hodge.degree e.hodge.μ b) : c.covariant u w b = 0 := by
  have term (k j) : w j * c.connectionForm k j b = 0 := by
    obtain high | low := le_or_gt (s : ℤ) (e.hodge.degree e.hodge.μ j)
    · simp [zero j high]
    · simp [show c.connectionForm k j b = 0 from c.bundle.form_eq_zero k (by omega)]
  simp [covariant, vecMul, dotProduct, term, zero b lt.le]

/-- A ring `S` that contains the ring of the chart and is stable under its partial derivatives is
stable under the covariant derivatives along vector fields over `S`. -/
theorem covariant_mem {S : Subring T.FunctionField} (le : c.ring ≤ S)
    (stable : ∀ a ∈ S, ∀ i, gradient c.J i a ∈ S) {u w} (hu : ∀ k, u k ∈ S)
    (hw : ∀ j, w j ∈ S) (b) :
    c.covariant u w b ∈ S := by
  rw [covariant, Finset.sum_apply]
  exact sum_mem fun k _ ↦ mul_mem (hu k) (add_mem (stable _ (hw b) k)
    (S.sum_mem (t := .univ) fun j _ ↦ mul_mem (hw j) (le (c.connectionForm k j b).2)))

/-- The covariant derivative is homogeneous over `ℚ` in each of its two arguments. -/
theorem covariant_smul (a b : ℚ) (u w) :
    c.covariant (a • u) (b • w) = (a * b) • c.covariant u w := by
  ext
  simp [covariant, map_rat_smul, smul_vecMul, Finset.smul_sum, mul_smul, smul_comm a b]

/-- The matrix whose row `a` lists the coefficients, in the basis of jets of `c`, of the jet
`c'.β a` of the coordinates `ψ • t'`, where `t'` are the coordinates of `c'`. They are computed by
the chain rule: the gradients change by the Jacobian matrix of `ψ`, and the partial derivatives by
its inverse, the translated Jacobian matrix of `ψ⁻¹`. -/
def jetCoords : Matrix (Fin m) (Fin m) T.FunctionField :=
  of fun a ↦ (c'.β a).jet (fun i ↦ c.covariant fun k ↦ ψ • jacobian c'.J c.J ψ⁻¹ k i)
    fun i ↦ e.hodge.tangentVector (jacobian c.J c'.J ψ i)

/-- **The chain rule for jets.** Translate the coordinates of the chart `c'` by the symmetry `ψ`.
Their jets are combinations of the jets of the chart `c`, and the coefficients are those that
`jetCoords` computes in the function field. This holds on each sheet `χ`, a copy of the domain in
the tower. -/
theorem jets_mul_jetCoords :
    c.jets χ * ((c.jetCoords c' ψ).map (onSheet χ))ᵀ = c'.jets (χ * ψ) := by
  -- The map `f` from coefficients to combinations commutes with derivatives, by the chain rule.
  let f := (c.jets χ).mulVecLin.toAddMonoidHom.comp ((onSheet χ).toAddMonoidHom.compLeft _)
  have apply (w) : f w = c.jets χ *ᵥ (onSheet χ ∘ w) := rfl
  have chain (i w) : f (c.covariant (fun k ↦ ψ • jacobian c'.J c.J ψ⁻¹ k i) w) =
      c'.partialDeriv (χ * ψ) i ∘ f w := by
    have entry (k) : onSheet χ (ψ • jacobian c'.J c.J ψ⁻¹ k i) =
        c'.partialDeriv (χ * ψ) i (c.sheetCoord χ k) := by
      simpa [onSheet_smul] using! congr($(c'.map_jacobian c ψ⁻¹ (χ * ψ)) k i)
    rw [apply, jets_mulVec_covariant, ← apply]
    ext b
    simp [entry, Chart.partialDerivWrt_eq_sum (c.det_jacobian_ne_zero χ) i (f w b), mul_comm]
  -- The gradients change by the Jacobian matrix.
  have gradients (i) : f (e.hodge.tangentVector (jacobian c.J c'.J ψ i)) =
      (D.fixedChart.gradient (c'.sheetCoord (χ * ψ))).col i := by
    rw [Chart.gradient_eq_mul_transpose_jacobian (c.det_jacobian_ne_zero χ), ← map_jacobian,
      apply, e.hodge.comp_tangentVector, e.hodge.mulVec_tangentVector_eq_submatrix_mulVec,
      submatrix_jets_tangentRoot]
    rfl
  -- So `f` takes jets of coefficients to jets of vectors.
  refine ext_col fun a ↦ ?_
  change f ((c'.β a).jet _ _) = D.fixedChart.gradientJet _ (c'.β a)
  rw [JetIndex.map_jet f chain, Function.comp_def, funext gradients]
  rfl

/-- So the coefficients take the flat frame of `c` on the sheet `χ` to that of `c'` on the sheet
`χ ψ`. -/
theorem jetCoords_mul_frame :
    (c.jetCoords c' ψ).map (onSheet χ) * (c.frame χ).1 = (c'.frame (χ * ψ)).1 := by
  simp [val_frame, ← c.jets_mul_jetCoords c' ψ χ, Matrix.mul_assoc]

/-- The **gauge matrix** of `ψ`: the change from the coordinates of `c` to those of `c'` translated
by `ψ`. It is invertible, as it takes one flat frame to another. -/
def gauge : GL (Fin m) T.FunctionField :=
  IsUnit.unit (a := c.jetCoords c' ψ) <| isUnit_of_map (onSheet 1)
    (isUnit_of_mul_isUnit_left (c.jetCoords_mul_frame c' ψ 1 ▸ Units.isUnit _))

/-- The gauge matrix takes the flat frame of `c` on the sheet `χ` to that of `c'` on the sheet
`χ ψ`. -/
theorem gauge_mul_frame : (c.gauge c' ψ).map (onSheet χ) * c.frame χ = c'.frame (χ * ψ) :=
  Units.ext (c.jetCoords_mul_frame c' ψ χ)

variable {c c' ψ} in
/-- This property on one sheet determines the gauge matrix. -/
theorem gauge_eq {G : GL _ _} (eq : G.map (onSheet χ) * c.frame χ = c'.frame (χ * ψ)) :
    c.gauge c' ψ = G :=
  GeneralLinearGroup.map_injective (onSheet χ).injective
    (mul_right_cancel ((c.gauge_mul_frame c' ψ χ).trans eq.symm))

/-- **The cocycle rule** `G(ψ ψ') = ψ(G(ψ')) · G(ψ)` for the gauge matrices of three charts. -/
theorem gauge_mul : c.gauge c'' (ψ * ψ') = (c'.gauge c'' ψ').map (toRingHom _ _ ψ) *
    c.gauge c' ψ := gauge_eq 1 <| by
  rw [map_mul, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp, onSheet_comp, mul_assoc,
    gauge_mul_frame, gauge_mul_frame, mul_assoc]

variable {c ψ} in
/-- The gauge matrix of a deck transformation from a chart to itself is the identity: the
coordinates, and so the flat frames, are the same on the sheets `1` and `ψ`. -/
theorem gauge_eq_one (deck : ψ ∈ T.deckGroup) : c.gauge c ψ = 1 :=
  gauge_eq 1 (Units.ext (by simp [val_frame, jets, sheetCoord_of_mem_deckGroup, deck]))

/-- **The gauge matrix of a rational automorphism.** Let the columns of `V` be the jets that give
the coordinates of the chart, as functions on the domain, and let `G` be the gauge matrix of the
Hecke map of `δ`. Then `δ⁻¹ V Gᵀ = V ∘ δ⁻¹`. At a fixed point of `δ` this says that `G` is the
matrix of `δ⁻¹` on the fibre. -/
theorem inv_mul_jets_mul_gauge (δ : D.rationalGroup) :
    (δ.1⁻¹.1.map (↑)).map (algebraMap ℂ D.Meromorphic) *
        (c.jets 1 * ((c.gauge c (.hecke T δ)).1.map (onSheet 1))ᵀ) =
      (c.jets 1).map (D.ratPull δ.1⁻¹.1) := by
  -- The columns of `V Gᵀ` are the jets on the sheet `δ`, those of the coordinates `t ∘ δ⁻¹`.
  rw [gauge, IsUnit.unit_spec, jets_mul_jetCoords, (Commute.one_left _).eq, jets,
    sheetCoord_hecke_mul]
  exact Chart.mul_jetMatrix_pull δ⁻¹.2 _

/-- By the chain rule the frame is flat along the partial derivatives in any coordinates `z`. -/
theorem isFlat_frame (z i) :
    c.bundle.IsFlat (D.fixedChart.partialDerivWrt z i) ⟨c.toSheet χ, (c.frame χ)⁻¹⟩ := by
  -- The frame `g` solves `∂ g = ω g` in the coordinates `t` of `c`, and
  -- `∂/∂z_i = ∑ (∂t_k/∂z_i) ∂_k`.
  simp only [FlatChart.IsFlat, inv_inv, Finset.sum_mul, smul_mul_assoc, bundle, form_mul_frame]
  ext a b
  simpa [Matrix.sum_apply, mul_comm] using! Chart.partialDerivWrt_eq_sum
    (c.det_jacobian_ne_zero χ) i ((c.frame χ).1 a b)

/-- The gauge matrix carries the structure constants of `c` to those of `c'`, translated by `ψ`. -/
theorem gauge_smul_table : c.gauge c' ψ • c.bundle.table.map c.ring.subtype =
    c'.bundle.table.map ((toRingHom _ _ ψ).comp c'.ring.subtype) := by
  -- On a sheet both come from the split bracket, by the flat frames `g` and `G g`.
  refine StructureConstants.map_injective (onSheet 1).injective ?_
  simp only [StructureConstants.map_smul, StructureConstants.map_map, bundle]
  rw [← c.frame_smul_table 1, ← mul_smul, gauge_mul_frame, frame_smul_table,
    ← RingHom.comp_assoc, onSheet_comp]

/-- **The gauge matrix preserves the Hodge filtration**: by Griffiths transversality a jet of order
`r` is a combination of the members of the basis of degree less than `r`. -/
theorem gauge_mem_triangularMod : c.gauge c' ψ ∈ e.hodge.triangularMod e.hodge.μ ⊥ := by
  let F (r : ℕ) := AddSubmonoid.pi {b | r ≤ e.hodge.degree e.hodge.μ b}
    fun _ ↦ (⊥ : AddSubmonoid T.FunctionField)
  have gradient (Z) : e.hodge.tangentVector Z ∈ F 0 :=
    fun b nonneg ↦ e.hodge.tangentVector_mem_tangent b (neg_one_lt_zero.trans_le nonneg).ne'
  have transversal (u r w) (hw : w ∈ F r) : c.covariant u w ∈ F (r + 1) :=
    c.covariant_apply_eq_zero u hw
  have row (a) : c.jetCoords c' ψ a ∈ F (c'.β a).order :=
    JetIndex.jet_mem F (fun _ ↦ gradient _) (fun _ ↦ transversal _) _
  exact c'.isGradedByOrder.mem_triangularMod row

end DeRhamPrime.Chart

end HermitianDatum.CongruenceTower
