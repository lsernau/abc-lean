import Lib.Automorphic.Jet.Grading
import Lib.Hermitian.ArithmeticGroup.DenseOrbit

/-!
# Invariant bilinear forms on first jets vanish

This file proves a vanishing theorem for invariant tensors on a hermitian symmetric domain `X` in a
real Lie algebra `𝔤` (the datum `D`). Let `t` be meromorphic coordinates on `X`. The Killing form
identifies `dt_i` with a vector `ξ_i` of `𝔭⁺ ⊆ 𝔤_ℂ`, the *gradient* of `t_i`, and
`H = 2 ∑ ∂ξ_i/∂t_i` is the *grading element*, with `[H, ξ_i] = -ξ_i` (`Jet.Grading`). Let `T` be the
meromorphic vector fields and `F` the span of `H` and the `ξ_i`. A bilinear form on `T ⊗ F` is given
by its matrix `q` in the basis `∂/∂t_k ⊗ H`, `∂/∂t_k ⊗ ξ_i`.

Main result (`eq_zero_of_pullbackForm_eq`): let `𝔤` have no compact rational factor. The form is
zero if it is invariant under an arithmetic group `Λ` and under an automorphism `δ` whose powers
approach all rotations about the base point.
Idea: pass to the Harish-Chandra coordinates `z`, in which `X` is a bounded domain in `𝔭⁻`. The
form has no poles, as the automorphisms that keep it have dense orbits. Invariance passes to
limits, so holds for the rotations `z ↦ e^(is) z`; hence each entry is constant, and zero if it
involves `H`. The other entries of a column give a vector of `𝔭⁻` orthogonal to all `γ H`, `γ ∈ Λ`,
which is zero by Borel density. Used in `New.Shimura.SmallForms.JetProducts`.

Reference: a step of Milne, Canonical models of (mixed) Shimura varieties and automorphic vector
bundles, 1990; cf. Ochiai, Geometry associated with semisimple flat homogeneous spaces, 1970.
-/

open Matrix Kronecker Complex Set JetIndex
open Derivation (jacobian)

noncomputable section

namespace HermitianDatum.Chart

open HermitianDatum.Meromorphic RiemannDomain.Meromorphic

variable {n : ℕ} {D : HermitianDatum n} {c : D.Chart} {Λ : Subgroup D.aut}
  {t τ τ' : Fin D.dim → D.Meromorphic} {g g' δ : Matrix (Fin n) (Fin n) ℝ} {y : D.domain}
  {q : Matrix (Fin D.dim × Option (Fin D.dim)) (Fin D.dim × Option (Fin D.dim)) D.Meromorphic}

variable (c t τ g) in
/-- The pull-back of a bilinear form on `T ⊗ F` along an automorphism `g` of the domain, where `T`
are the vector fields and `F` is the span of the gradients and the grading element (the columns of
`gradingFrame`). The form is given by its matrix `q` in the basis of the coordinates `t`, and the
result is the matrix of the pull-back in the basis of `τ`. Invariance of the form under `g` is the
equation `pullbackForm t t g q = q`. It is the linear map `q ↦ Pᵀ (q ∘ g) P`, for the change of
basis `P` from `t ∘ g` to `τ`. -/
def pullbackForm :=
  letI P := c.tensorChange (compAut D g ∘ t) τ
  LinearMap.mulLeftRight ℂ (Pᵀ, P) ∘ₗ (compAut D g).toLinearMap.mapMatrix

theorem pullbackForm_one (ht : (jacobian c.del t).det ≠ 0) : c.pullbackForm t t 1 q = q := by
  ext
  simp [pullbackForm, compAut_one, tensorChange_self ht]

/-- The pull-back along `g` and then along `g'` is the pull-back along `g g'`. -/
theorem pullbackForm_pullbackForm (hg : D.IsRealAut g) (hg' : D.IsRealAut g')
    (hτ : (jacobian c.del τ).det ≠ 0) (hτ' : (jacobian c.del τ').det ≠ 0) :
    c.pullbackForm τ τ' g' (c.pullbackForm t τ g q) = c.pullbackForm t τ' (g * g') q := by
  have cocycle := tensorChange_mul (τ := compAut D g' ∘ compAut D g ∘ t)
    (det_jacobian_compAut_ne_zero hg' hτ) hτ'
  simp [pullbackForm, compAut_mul hg hg', Function.comp_assoc, ← cocycle, tensorChange_compAut hg',
    transpose_map, mul_assoc]

/-! ### Harish-Chandra coordinates -/

local notation "z" => coordFun c
local notation "u" => Matrix.col (gradingFrame c z)
local notation "φ" => algebraMap ℂ (Meromorphic D)
local notation "ι" => toMeromorphic (p := HermitianDatum.riemannDomain D)

@[simp] theorem jacobian_coordFun : jacobian c.del z = 1 := Matrix.ext fun _ _ ↦ c.del_coordFun ..

@[simp] theorem partialDerivWrt_coordFun (p) : c.partialDerivWrt z p = c.del p := by
  simp [partialDerivWrt, Matrix.one_apply]

@[simp] theorem gradient_coordFun : c.gradient z = c.plusBasis z := by simp [gradient]

/-- **An invariant form that vanishes on one grading element vanishes on the other.** Let `H` and
`ξ_i` be the grading element and the gradients of the coordinates `τ`. The grading element of `z` is
`H + ∑ a_i ξ_i`, with `a_i = frameChange τ z i none`. Let a bilinear form on `T ⊗ F` have the same
matrix `q` in `τ` and in `z`, with zero rows at the `∂/∂τ_k ⊗ H`. Then `∑ a_i q (k, i) p = 0`. -/
theorem sum_frameChange_mul_eq_zero_of_invariant (hτ : (jacobian c.del τ).det ≠ 0)
    (same : (c.tensorChange τ z)ᵀ * q * c.tensorChange τ z = q)
    (zero : ∀ k p, q (k, none) p = 0) (k p) :
    ∑ i, c.frameChange τ z (some i) none * q (k, some i) p = 0 := by
  -- Write `Pᵀ q P = q` as `Pᵀ q = q P⁻¹`. The entries at the `(l, none), p` say `Jᵀ v = 0`, for the
  -- vector `v` of these sums and the Jacobian matrix `J` of `τ`, which is invertible.
  have swap : (c.tensorChange τ z)ᵀ * q = q * c.tensorChange z τ := by
    simpa [Matrix.mul_assoc, tensorChange_mul _ hτ, tensorChange_self hτ]
      using congr($same * c.tensorChange z τ)
  let v (k) := ∑ i, c.frameChange τ z (some i) none * q (k, some i) p
  have row : (jacobian c.del τ)ᵀ *ᵥ v = 0 := funext fun l ↦ by
    simpa [v, tensorChange, Matrix.mul_apply, Fintype.sum_prod_type, zero, mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using congr($swap (l, none) p)
  exact congrFun (eq_zero_of_mulVec_eq_zero (by simpa) row) k

/-! Let `g` be an automorphism of the domain. The change of basis of `T ⊗ F` from `z ∘ g` to `z`,
which enters `pullbackForm`, is the Kronecker product `P g = J ⊗ C g`. Here `J`, the Jacobian matrix
of `z ∘ g`, acts on the vector fields, and `C g` is the change of basis of `F`, with the index
`none` for `H` and `i` for `ξ_i`. We write `w_j ∈ 𝔭⁻` for the basis of the chart, which is dual to
the `ξ_i`. The ring of holomorphic functions has the topology of pointwise convergence. -/

local notation:max "C" g:max => frameChange c (compAut _ g ∘ z) z
local notation:max "P" g:max => tensorChange c (compAut _ g ∘ z) z

variable (c q) in
/-- The monoid of the automorphisms of the domain under which the form with the matrix `q` in the
coordinates `z` is invariant. -/
def formStabilizer : Submonoid (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {g | D.IsRealAut g ∧ c.pullbackForm z z g q = q}
  one_mem' := ⟨isRealAut_one, pullbackForm_one (by simp)⟩
  mul_mem' hg hg' := ⟨hg.1.mul hg'.1, by
    rw [← pullbackForm_pullbackForm (τ := z) hg.1 hg'.1 (by simp) (by simp), hg.2, hg'.2]⟩

/-- The entry `(j, o)` of `C g` is the Killing product of `w_j` with `g u_o`. Here `u_o` is the
grading element `H` for `o = none`, and the gradient of `z_i` for `o = i`. So the entry is linear in
the matrix `g`, and one can pass to limits. -/
theorem frameChange_compAut_apply (hg : D.IsRealAut g) (j o) :
    C g (some j) o = ((c.basisᵀ * D.killing ℂ * g.map ofReal).map φ *ᵥ u o) j := by
  -- The constant matrix `A` is a left inverse of the gradients of `z ∘ g`. So it takes those of `z`
  -- to their coefficients, and it commutes with taking the divergence.
  set A := c.basisᵀ * D.killing ℂ * g.map ofReal
  have inverse : A.map φ * c.gradient (compAut D g ∘ z) = 1 := calc
    _ = (c.basisᵀ * D.killing ℂ).map φ * c.plusBasis (compAut D g ∘ z) := by
      rw [Matrix.map_mul, Matrix.mul_assoc, mul_gradient_pull hg, gradient_coordFun]
      exact congrArg _ (c.map_plusBasis z (compAut D g).toAlgHom)
    _ = 1 := c.transpose_basis_mul_killing_mul_plusBasis _
  have gradients :
      A.map φ * c.gradient z = (jacobian (c.partialDerivWrt (compAut D g ∘ z)) z)ᵀ := by
    rw [gradient_eq_mul_transpose_jacobian (det_jacobian_compAut_ne_zero (t := z) hg (by simp)) z,
      ← Matrix.mul_assoc, inverse, Matrix.one_mul]
  let row := .proj j ∘ₗ (A.map φ).mulVecLin
  have commutes (k v) : row (c.partialDerivWrt z k ∘ v) = c.partialDerivWrt z k (row v) :=
    congrFun ((c.partialDerivWrt z k).comp_map_algebraMap_mulVec A v).symm j
  calc C g (some j) o
    _ = withDivergence (c.partialDerivWrt z ·) ((A.map φ * c.gradient z) j) o := by
      rw [gradients]
      rfl
    _ = row (u o) := (map_withDivergence row commutes o).symm

/-- The matrix `J` is the Jacobian matrix of `g` in the chart, whose entries are holomorphic. -/
theorem jacobian_compAut_coordFun (hg : D.IsRealAut g) :
    jacobian (c.partialDerivWrt z) (compAut D g ∘ z) = (c.autJacobian hg).map ι := by
  simp [funext partialDerivWrt_coordFun, jacobian_compAut hg]

/-- The rotation `z ↦ e^(is) z` multiplies the `∂/∂z_k ⊗ H` by `e^(is)` and fixes the
`∂/∂z_k ⊗ ξ_i`: its change of basis `P g` is diagonal. -/
theorem tensorChange_rotation (s : ℝ) : P (D.rotation s D.base) =
    (diagonal fun p ↦ if p.2 = none then exp (s * I) else 1).map φ := by
  -- The Jacobian matrix `J` is the scalar `a = e^(is)`, so that of the inverse change is `a⁻¹`.
  set a := exp (s * I)
  have ne : a ≠ 0 := exp_ne_zero _
  have aut := D.isRealAut_rotation s D.base
  set τ := compAut D (D.rotation s D.base) ∘ z
  have fields : jacobian (c.partialDerivWrt z) τ = diagonal fun _ ↦ φ a := by
    rw [jacobian_compAut_coordFun aut, c.autJacobian_rotation]
    exact diagonal_map (map_zero _)
  have inverse : jacobian (c.partialDerivWrt τ) z = diagonal fun _ ↦ φ a⁻¹ := by
    rw [← inv_jacobian_partialDerivWrt (by simp) (det_jacobian_compAut_ne_zero aut (by simp)),
      fields]
    exact inv_eq_left_inv (by simp [ne])
  -- It is constant, so has no divergence: `C g` is `1` on `H` and `a⁻¹` on the `ξ_i`.
  have vectors : c.frameChange τ z = diagonal (Option.elim' 1 fun _ ↦ φ a⁻¹) := by
    rw [frameChange, inverse]
    ext (_ | _) (_ | _) <;>
      simp +contextual [withDivergence, diagonal_apply, apply_ite, eq_comm, -map_inv₀]
  simp only [tensorChange, fields, vectors, diagonal_map (map_zero φ), diagonal_kronecker_diagonal,
    diagonal_eq_diagonal_iff]
  rintro ⟨k, _ | i⟩ <;> simp [ne]

/-- For a matrix `M` of holomorphic functions, `M ∘ g` depends continuously on the automorphism
`g`. -/
@[fun_prop] theorem continuous_map_pullback {α β} (M : Matrix α β D.holomorphic) :
    Continuous fun g : {g // D.IsRealAut g} ↦ M.map g.2.pullback :=
  continuous_matrix fun i j ↦ continuous_induced_rng.2 <| continuous_pi fun y ↦
    (RiemannDomain.continuous_holomorphic (M i j)).comp
      (.subtype_mk (by fun_prop) fun g ↦ g.2.mapsTo y.2)

variable (c) in
/-- The entries of `P g` are holomorphic functions that depend continuously on the automorphism
`g`. -/
theorem exists_continuous_tensorChange_eq :
    ∃ P₀ : {g // D.IsRealAut g} → Matrix _ _ D.holomorphic,
      Continuous P₀ ∧ ∀ g, P g.1 = (P₀ g).map ι := by
  -- The gradients of `z` and `H`, twice their divergence, come from holomorphic vectors `u₀ o`.
  let u₀ (o a) := withDivergence (c.derivation ·) (c.plusBasis c.coordinate a) o
  have frame (o) : u o = ι ∘ u₀ o := funext fun a ↦ by
    simpa [gradingFrame_apply, plusBasis_coordFun] using!
      (map_withDivergence ι (fun k F ↦ (c.del_toMeromorphic k F).symm) o).symm
  -- The entries of `C g` are constants or the Killing products of `w_j` with `g u_o`.
  let C₀ (g : Matrix (Fin n) (Fin n) ℝ) := of (Option.elim' (Pi.single none 1) fun j o ↦
    ((c.basisᵀ * D.killing ℂ * g.map ofReal).map (algebraMap ℂ _) *ᵥ u₀ o) j)
  have vectors {g} (hg : D.IsRealAut g) : C g = (C₀ g).map ι := by
    ext (_ | j) o
    · simp [C₀, frameChange, Pi.single_apply, apply_ite]
    · rw [frameChange_compAut_apply hg, frame]
      exact ((ι).map_mulVec (map _ (algebraMap ℂ _)) _ j).symm
  have continuous_vectors : Continuous C₀ := continuous_matrix <| by
    rintro (_ | j) o <;> simp only [C₀, of_apply, Option.elim'] <;> fun_prop
  -- The entry `(i, j)` of `J` is the Killing product of `ξ_i ∘ g` with `g w_j`.
  have continuous_fields : Continuous fun g : {g // D.IsRealAut g} ↦ c.autJacobian g.2 := by
    simp only [autJacobian_eq, ← map_plusBasis]
    fun_prop
  exact ⟨fun g ↦ c.autJacobian g.2 ⊗ₖ C₀ g,
    continuous_matrix fun p p' ↦ (continuous_fields.matrix_elem ..).mul (by fun_prop),
    fun g ↦ Matrix.ext (by simp [tensorChange, jacobian_compAut_coordFun g.2, vectors g.2])⟩

/-- **Invariance passes to limits.** Let the entries of the form `q` be holomorphic. If an
automorphism `g` is a limit of automorphisms under which `q` is invariant, then `q` is invariant
under `g`. -/
theorem pullbackForm_eq_of_mem_closure {q : Matrix _ _ D.holomorphic} (hg : D.IsRealAut g)
    (limit : g ∈ closure (c.formStabilizer (q.map ι) : Set _)) :
    c.pullbackForm z z g (q.map ι) = q.map ι := by
  -- The pull-back `Pᵀ (q ∘ g) P` is a holomorphic matrix `Φ g` that depends continuously on `g`.
  obtain ⟨P₀, continuous, change⟩ := c.exists_continuous_tensorChange_eq
  let Φ (g) := (P₀ g)ᵀ * q.map g.2.pullback * P₀ g
  have pullback (g) : c.pullbackForm z z g.1 (q.map ι) = (Φ g).map ι := by
    simp [Φ, pullbackForm, change, transpose_map,
      show compAut D g ∘ ι = ι ∘ g.2.pullback from funext (compAut_toMeromorphic g.2)]
  -- It is `q` where `g` fixes the form, so also in the limit.
  have closed : IsClosed {g | Φ g = q} := isClosed_eq (by fun_prop) continuous_const
  have subset : (c.formStabilizer (q.map ι) : Set _) ⊆ Subtype.val '' {g | Φ g = q} := fun g hg ↦
    ⟨⟨g, hg.1⟩, map_injective (IsFractionRing.injective ..) ((pullback _).symm.trans hg.2), rfl⟩
  have keeps : Φ ⟨g, hg⟩ = q :=
    closed.closure_subset (closure_subtype.2 (closure_mono subset limit))
  rw [pullback ⟨g, hg⟩, keeps]

/-! ### Invariant forms -/

/-- Let the rotation by `s` about the base point `y₀` multiply the holomorphic function `F` by
`e^(-iks)` for all real `s`. Then `F` is the constant `F y₀` if `k = 0`, and zero if `k > 0`. -/
theorem eq_algebraMap_of_rotation {F : D.holomorphic} (k : ℕ)
    (weight : ∀ s : ℝ, exp (s * I) ^ k • (D.isRealAut_rotation s D.base).pullback F = F) :
    F = algebraMap ℂ _ (0 ^ k * F.1 D.basePoint) := by
  -- The function `e^(iks) F` is constant on the circle of the rotations of `y`. Take its mean.
  ext y
  obtain ⟨f, hf, eq⟩ := exists_isHolomorphic_apply_eq F
  have circle (s : ℝ) : exp (s * I) ^ k * f (D.rotation s D.base *ᵥ y) = f y := by
    simpa [pullback_apply, eq] using congr($(weight s).1 y)
  have mean : ∫ _ in 0..2 * Real.pi, f y = (2 * Real.pi) • (0 ^ k * f D.base) := by
    simpa only [circle] using hf.integral_rotation k y.2
  simpa [eq] using mean

/-- If the automorphisms under which a form is invariant have dense orbits, the form is holomorphic
in the Harish-Chandra coordinates `z`. -/
theorem exists_eq_map_of_hasDenseOrbits (dense : D.HasDenseOrbits (c.formStabilizer q).subtype) :
    ∃ q₀ : Matrix _ _ D.holomorphic, q = q₀.map ι := by
  -- A meromorphic function without poles is given by its values.
  suffices regular : ∀ y p p', q p p' ∈ D.riemannDomain.regularAt y from
    ⟨of fun p p' ↦ ⟨_, value_mem_holomorphic (regular · p p')⟩,
      Matrix.ext fun _ _ ↦ ext_value (by simp)⟩
  intro y
  -- The finitely many entries of `q` are regular near some point `x`, so at some `g y`.
  obtain ⟨x, near⟩ := exists_eventually_mem_regularAt q.uncurry
  have orbit : DenseRange fun g : c.formStabilizer q ↦ g.2.1.onDomain y :=
    Subtype.dense_iff.2 (by simpa [← range_comp] using! dense.dense y.2)
  obtain ⟨⟨g, hg, invariant⟩, regular⟩ := orbit.mem_nhds near
  -- Then `q = Pᵀ (q ∘ g) P` is regular at `y`.
  obtain ⟨P₀, -, eq⟩ := c.exists_continuous_tensorChange_eq
  have change (p p') : P g p p' ∈ D.riemannDomain.regularAt y :=
    eq ⟨g, hg⟩ ▸ toMeromorphic_mem_regularAt ..
  exact invariant ▸ mul_apply_mem (mul_apply_mem (fun _ _ ↦ change ..)
    fun p p' ↦ (compAut_mem_regularAt_iff hg).2 (regular (p, p'))) change

variable [Λ.FiniteIndex]

section

variable (turns : ∀ s, D.rotation s D.base ∈ closure (c.formStabilizer q : Set _))
  (arithmetic : ∀ γ ∈ Λ, D.realMatrix γ ∈ c.formStabilizer q)
include turns arithmetic

/-- **An invariant form is constant.** Let the form `q`, given in the Harish-Chandra coordinates
`z`, be invariant under the arithmetic group `Λ`, and let each rotation `z ↦ e^(is) z` be a limit of
automorphisms under which it is invariant. Then `q` is a matrix `κ` of complex constants. Its rows
at the basis vectors `∂/∂z_k ⊗ H` (indices `(k, none)`) are zero, where `H` is the grading
element. -/
theorem exists_eq_const_of_pullbackForm_eq :
    ∃ κ : Matrix _ _ ℂ, q = κ.map φ ∧ ∀ k p, κ (k, none) p = 0 := by
  -- The entries are holomorphic. Let `H` occur `m p + m p'` times in the entry `(p, p')`. Rotations
  -- multiply it by this power of `exp (-i s)`, so it is constant, and zero if `H` occurs.
  have dense : D.HasDenseOrbits (c.formStabilizer q).subtype :=
    hasDenseOrbits (Λ := Λ) (·.2.1) (by simpa using arithmetic) (by simpa using turns)
  obtain ⟨q₀, rfl⟩ := exists_eq_map_of_hasDenseOrbits dense
  let m (p : Fin D.dim × Option (Fin D.dim)) := if p.2 = none then 1 else 0
  have aut (s) := D.isRealAut_rotation s D.base
  have weight (p p') (s : ℝ) :
      exp (s * I) ^ (m p + m p') • (aut s).pullback (q₀ p p') = q₀ p p' := by
    -- The rotation is a limit of automorphisms that fix the form, so it fixes the form.
    have keeps : c.pullbackForm z z (D.rotation s D.base) (q₀.map ι) = q₀.map ι :=
      pullbackForm_eq_of_mem_closure (aut s) (turns s)
    -- Its change of basis is diagonal, with the entries `exp (i s) ^ m p`. So the entry `(p, p')`
    -- of `Pᵀ (q ∘ g) P` gains one such factor from each side.
    refine IsFractionRing.injective _ D.Meromorphic ?_
    simpa [m, pullbackForm, tensorChange_rotation, Algebra.smul_def, compAut_toMeromorphic (aut s),
      pow_add, mul_right_comm, -mul_ite, -ite_mul] using! congr($keeps p p')
  -- The constant is the value at the base point if the exponent is zero, and is zero otherwise.
  let κ := of fun p p' ↦ 0 ^ (m p + m p') * (q₀ p p').1 D.basePoint
  have constant (p p') : q₀ p p' = algebraMap ℂ _ (κ p p') :=
    eq_algebraMap_of_rotation _ (weight p p')
  exact ⟨κ, Matrix.ext fun p p' ↦ congrArg ι (constant p p'), by simp [κ, m]⟩

/-- **Invariant forms vanish, in the Harish-Chandra coordinates `z`.** Let the form `q` be invariant
under the arithmetic group `Λ`, and let each rotation about the base point be a limit of
automorphisms under which `q` is invariant. If `𝔤` has no compact rational factor (`IsFaithful`),
then `q = 0`. -/
theorem eq_zero_of_pullbackForm_coordFun_eq (faithful : D.IsFaithful) : q = 0 := by
  -- The entries are constants `κ`. A column of them gives a vector of `𝔭⁻` that is orthogonal to
  -- all `γ H` with `γ ∈ Λ`, so it is zero by Borel density.
  obtain ⟨κ, const, zero⟩ := exists_eq_const_of_pullbackForm_eq turns arithmetic
  ext ⟨k, _ | j⟩ p
  · simp [const, zero]
  -- Let `r_i` be the entry at `(k, i), p`. The matrix `π` takes the Killing products with the
  -- `w_i`, so `B` is the Killing product with `∑ r_i w_i ∈ 𝔭⁻`.
  let r (i) := q (k, some i) p
  let π := (c.basisᵀ * D.killing ℂ).map φ
  let B := dotProductBilin ℂ _ r ∘ₗ π.mulVecLin
  have orthogonal {γ} (hγ : γ ∈ Λ) : B (γ.1.1.map (↑) *ᵥ u none) = 0 := by
    let g := D.realMatrix γ
    have hg : D.IsRealAut g := isRealAut_coe γ
    -- The constant form has the same matrix in `z ∘ γ`, so vanishes on both grading elements.
    have constant : q.map (compAut D g) = q := by simp [const, Function.comp_def]
    have same : (P g)ᵀ * q.map (compAut D g) * P g = q := (arithmetic γ hγ).2
    rw [constant] at same
    calc B (γ.1.1.map (↑) *ᵥ u none) = ∑ i, C g (some i) none * r i := by
          simp only [frameChange_compAut_apply hg]
          simp [B, π, g, Function.comp_def, dotProduct, mul_comm]
      _ = 0 := sum_frameChange_mul_eq_zero_of_invariant (det_jacobian_compAut_ne_zero hg (by simp))
          same (by simp [const, zero]) ..
  have density : B ⁅(c.gradient z).col j, u none⁆ = 0 :=
    borel_density (faithful.isSliceDirection_top base_mem_domain) (by simp) (W := B.ker)
      fun _ hγ _ ↦ sub_mem (orthogonal hγ) (by simpa using orthogonal Λ.one_mem)
  -- The `ξ_j` are dual to the `w_i`, and `[ξ_j, H] = ξ_j`.
  calc r j = r ⬝ᵥ (π * c.gradient z).col j := by
        rw [gradient_coordFun, transpose_basis_mul_killing_mul_plusBasis]
        simp [dotProduct, Matrix.one_apply]
    _ = B ⁅(c.gradient z).col j, u none⁆ := by
        rw [← lie_skew, lie_gradingFrame_gradient (by simp), neg_neg]
        rfl
    _ = 0 := density

end

/-- **Invariant forms vanish.** A meromorphic bilinear form on `T ⊗ F`, given in coordinates `t`
with invertible Jacobian matrix, is zero if it is invariant under an arithmetic group `Λ` and under
an automorphism `δ` that fixes the base point and whose powers approach all rotations about it. Here
`𝔤` has no compact rational factor (`IsFaithful`). -/
theorem eq_zero_of_pullbackForm_eq (hδ : D.GeneratesRotations δ) (faithful : D.IsFaithful)
    (ht : (jacobian c.del t).det ≠ 0)
    (rotation : c.pullbackForm t t δ q = q)
    (arithmetic : ∀ γ ∈ Λ, c.pullbackForm t t (D.realMatrix γ) q = q) : q = 0 := by
  -- Its matrix in the coordinates `z` is the pull-back along `1`.
  let q' := c.pullbackForm t z 1 q
  have keeps {g} (hg : D.IsRealAut g) (invariant : c.pullbackForm t t g q = q) :
      g ∈ c.formStabilizer q' := .intro hg <|
    calc c.pullbackForm z z g q' = c.pullbackForm t z g q := by
          simp [q', pullbackForm_pullbackForm, isRealAut_one, hg]
      _ = c.pullbackForm t z 1 (c.pullbackForm t t g q) := by
          simp [pullbackForm_pullbackForm, isRealAut_one, hg, ht]
      _ = q' := by rw [invariant]
  -- It is invariant under the powers of `δ`, which approach the rotations.
  have powers (i : ℕ) : δ ^ i ∈ c.formStabilizer q' := pow_mem (keeps hδ.toIsRealAut rotation) i
  have zero : q' = 0 := eq_zero_of_pullbackForm_coordFun_eq
    (fun s ↦ closure_mono (range_subset_iff.2 powers) (hδ.mem_closure s))
    (fun γ hγ ↦ keeps (isRealAut_coe γ) (arithmetic γ hγ)) faithful
  calc q = c.pullbackForm z t 1 q' := by
        simp [q', pullbackForm_pullbackForm, isRealAut_one, ht, pullbackForm_one]
    _ = 0 := by simp [zero]

end HermitianDatum.Chart
