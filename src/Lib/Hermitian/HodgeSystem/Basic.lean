import Lib.Complex.RiemannDomain.Holomorphic
import Lib.Hermitian.HodgeSystem.CoverLift
import Lib.Hermitian.HodgeSystem.Metric
import Lib.LinearAlgebra.BaseChange.MatrixSpan
import Lib.LinearAlgebra.PositiveForm.IntegralVectors

/-!
# Integral local systems with a Hodge metric

This file defines the part of a polarised variation of Hodge structure that the theorem of the fixed
part needs. The base is a finite unramified cover of the complement of a hypersurface in affine
space, and `Y` is its universal covering, with deck group `G`. A Hodge local system
(`UniversalCover.HodgeLocalSystem`) is an integral representation `ρ` of `G` with an invariant
metric `H` on `Y` whose derivative in a direction `w` is `H` times that of a bounded skew operator
`K` in the direction `i w`. For a variation of Hodge structure `K` is twice the infinitesimal Weil
operator. The homomorphisms between two such systems form another one.

The Plücker vector of a subspace is the vector of the maximal minors of a basis. For a stable span
of vectors with integral images it is fixed up to sign, so this span is the kernel of an equivariant
map to a tensor power twisted by a sign (`Matrix.exists_mulVec_eq_zero_iff_mem_span`, used in
`GaugeSystem`). A sublattice is measured by the length of its Plücker vector
(`Matrix.pluckerNormSq`). An integral automorphism that preserves the span of a family preserves
this length (`Matrix.pluckerNormSq_mul_of_mem_rowSaturation`, used for Galois orbits).
-/

open Matrix Set
open scoped Kronecker Matrix.Norms.Operator

noncomputable section

/-! ### Plücker vectors of lattices -/

namespace Matrix

open Submodule

variable {ι μ : Type} [Fintype μ] [DecidableEq μ] {B : Matrix μ ι ℤ}

/-- The *saturation* of the lattice spanned by the rows of an integral matrix: the integral vectors
in the real span of the rows. -/
def rowSaturation (B : Matrix μ ι ℤ) : Submodule ℤ (ι → ℤ) :=
  let W : Submodule ℝ (ι → ℝ) := span ℝ (range (B.map (↑)).row)
  (W.restrictScalars ℤ).comap ((Algebra.linearMap ℤ ℝ).compLeft ι)

omit [Fintype μ] [DecidableEq μ] in
theorem mem_rowSaturation {v} :
    v ∈ B.rowSaturation ↔ ((↑) ∘ v : ι → ℝ) ∈ span ℝ (range (B.map (↑)).row) :=
  .rfl

theorem maximalMinor_intCast : (B.map ((↑) : ℤ → ℝ)).maximalMinor = (↑) ∘ B.maximalMinor :=
  maximalMinor_map (Int.castRingHom ℝ) B

variable [Fintype ι]

/-- The squared length of the Plücker vector of the rows of `B`, that is, of the vector of its
maximal minors, for the tensor power of the form `Q`. The minors are indexed by all tuples of
columns, so for `m` independent rows and positive definite `Q` this is `m!` times the squared
covolume of the lattice of the rows. -/
def pluckerNormSq (Q : Matrix ι ι ℝ) (B : Matrix μ ι ℤ) : ℝ :=
  (B.map (↑)).maximalMinor ⬝ᵥ Q.tensorPower μ *ᵥ (B.map (↑)).maximalMinor

/-- Applying the integer matrix `a` to the rows of `B` has the same effect on the length of the
Plücker vector as replacing the form `Q` by `aᵀ Q a`. -/
theorem pluckerNormSq_mul {κ : Type} [Fintype κ] (Q : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) :
    Q.pluckerNormSq (B * aᵀ) = (Q.gramCols a).pluckerNormSq B := by
  -- Let `T` be the tensor power of `a` and `ω` the Plücker vector of `B`. That of `B aᵀ` is `T ω`,
  -- so the left side is the value at `ω` of the form `Tᵀ Q^⊗ T`.
  rw [pluckerNormSq, map_mul_intCast, transpose_map, ← tensorPower_mulVec_maximalMinor,
    ← dotProduct_transpose_mul_mul_mulVec]
  -- Tensor powers respect products and transposes, so this form is the power of `aᵀ Q a`.
  simp only [pluckerNormSq, gramCols, piKronecker_mul]
  rfl

/-- For the standard form, the squared length of the Plücker vector is the sum of the squares of the
maximal minors. -/
theorem pluckerNormSq_one [DecidableEq ι] :
    pluckerNormSq 1 B = ∑ I, (B.maximalMinor I : ℝ) ^ 2 := by
  simp [pluckerNormSq, piKronecker_one, maximalMinor_intCast, dotProduct, sq]

theorem pluckerNormSq_pos [DecidableEq ι] {m} {B : Matrix (Fin m) ι ℤ} {Q : Matrix ι ι ℝ}
    (pos : Q.PosDef) (ne : (B.map ((↑) : ℤ → ℝ)).maximalMinor ≠ 0) : 0 < Q.pluckerNormSq B :=
  (pos.tensorPower m).dotProduct_mulVec_pos ne

end Matrix

section

variable {G ι κ : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] (Q : Matrix ι ι ℝ)
    (Q' : Matrix κ κ ℝ)

/-- The representation `z ↦ ρ'(γ) z ρ(γ)⁻¹` on the linear maps between two representations. A matrix
`z` is written as the vector whose coordinate at `(i, k) : ι × κ` is the entry `z k i`. -/
def MonoidHom.onMatrices [DecidableEq κ] {A : Type} [CommRing A]
    (ρ : G →* Matrix ι ι A) (ρ' : G →* Matrix κ κ A) :
    G →* Matrix (ι × κ) (ι × κ) A where
  toFun γ := (ρ γ⁻¹)ᵀ ⊗ₖ ρ' γ
  map_one' := by simp
  map_mul' := by simp [← mul_kronecker_mul]

/-- The representation on linear maps takes `z` to `z'` if `ρ'(γ) z = z' ρ(γ)`. In particular it
fixes a matrix that intertwines the two representations. -/
theorem MonoidHom.onMatrices_mulVec_vec_of_mul_eq [DecidableEq κ] {A : Type} [CommRing A]
    {ρ : G →* Matrix ι ι A} {ρ' : G →* Matrix κ κ A} {z z' : Matrix κ ι A} {γ}
    (eq : ρ' γ * z = z' * ρ γ) :
    ρ.onMatrices ρ' γ *ᵥ vec z = vec z' := by
  simp [onMatrices, kronecker_mulVec_vec, eq, Matrix.mul_assoc, ← map_mul]

/-- The operator `z ↦ a' z - z a` on matrices `z` written as vectors, as a linear function of the
pair `(a, a')`. It is the derivative of the action `z ↦ g' z g⁻¹`. -/
@[simps] def Matrix.commutatorAction [DecidableEq κ] :
    Matrix ι ι ℝ × Matrix κ κ ℝ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℝ where
  toFun a := (-a.1ᵀ) ⊗ₖ 1 + 1 ⊗ₖ a.2
  map_add' := by simp [← ext_iff, add_mul, mul_add, add_assoc, add_comm, add_left_comm]
  map_smul' := by simp [← ext_iff, mul_assoc, mul_left_comm]

/-- If `g b = a g` and `g' a' = b' g'`, the map `z ↦ g' z g` intertwines the operator
`z ↦ a' z - z a` with `z ↦ b' z - z b`. -/
theorem Matrix.kronecker_mul_commutatorAction [DecidableEq κ] {g a b : Matrix ι ι ℝ}
    {g' a' b' : Matrix κ κ ℝ} (left : g * b = a * g) (right : g' * a' = b' * g') :
    gᵀ ⊗ₖ g' * commutatorAction (a, a') = commutatorAction (b, b') * gᵀ ⊗ₖ g' := by
  simp [mul_add, add_mul, ← mul_kronecker_mul, ← transpose_mul, left, right]

open Submodule in
/-- Let the operator `m ↦ z' m - m z` on real matrices be a combination of the operators
`m ↦ π'(γ) m π(γ)⁻¹ - m`. Then its value at a matrix `b` over a real algebra is a combination of the
`π'(γ) b π(γ)⁻¹`. -/
theorem Matrix.mul_sub_mul_mem_span {π π' : G →* Matrix ι ι ℝ} {z z'}
    (mem : commutatorAction (z, z') ∈ span ℝ (range (π.onMatrices π' · - 1)))
    {A : Type} [CommRing A] [Algebra ℝ A] (b : Matrix ι ι A) :
    z'.map (algebraMap ℝ A) * b - b * z.map (algebraMap ℝ A) ∈ span A
      (range fun γ => (π' γ).map (algebraMap ℝ A) * b * (π γ⁻¹).map (algebraMap ℝ A)) := by
  -- It lies even in the real span. Let `j X` be the value at `b` of the operator with the matrix
  -- `X`.
  refine span_le_restrictScalars ℝ A _ ?_
  let j : Matrix (ι × ι) (ι × ι) ℝ →ₗ[ℝ] Matrix ι ι A :=
    { toFun X := of fun k i ↦ ∑ q, X (i, k) q • vec b q
      map_add' := by simp [funext_iff, add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [funext_iff, mul_smul, Finset.smul_sum] }
  have hj (g g') : j (g ⊗ₖ g') = g'.map (algebraMap ℝ A) * b * gᵀ.map (algebraMap ℝ A) := by
    simp [j, ← ext_iff, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, Algebra.smul_def,
      mul_comm, mul_left_comm]
  -- As `1` is one of the operators `ρ γ`, the hypothesis holds for their span. The map `j` takes
  -- them to the matrices of the claim.
  let ρ := π.onMatrices π'
  have le : span ℝ (range (ρ · - 1)) ≤ span ℝ (range ρ) := span_le.2 <| range_subset_iff.2 fun γ ↦
    sub_mem (subset_span ⟨γ, rfl⟩) (subset_span ⟨1, map_one ρ⟩)
  simpa [ρ, ← range_comp', MonoidHom.onMatrices, hj, neg_add_eq_sub, Matrix.map_neg] using
    apply_mem_span_image_of_mem_span j (le mem)

/-- If `b` is the inverse of `a`, the pullback of the form `Q⁻¹ ⊗ Q'` under `bᵀ ⊗ a'` is the form
built in the same way from the pullbacks of `Q` under `a` and of `Q'` under `a'`. -/
theorem Matrix.transpose_mul_inv_kronecker_mul {a b} (inv : b * a = 1) (a' : Matrix κ κ ℝ) :
    (bᵀ ⊗ₖ a')ᵀ * Q⁻¹ ⊗ₖ Q' * bᵀ ⊗ₖ a' = (aᵀ * Q * a)⁻¹ ⊗ₖ (a'ᵀ * Q' * a') := by
  simp only [← inv_eq_left_inv inv, Matrix.mul_inv_rev, ← kroneckerMap_transpose,
    ← mul_kronecker_mul,
    transpose_transpose, transpose_nonsing_inv, mul_assoc]

/-- The Gram matrix of the columns of `(a⁻¹)ᵀ ⊗ a'` for the form `Q⁻¹ ⊗ Q'` is the Kronecker product
of the inverse of the Gram matrix of `a` for `Q` and the Gram matrix of `a'` for `Q'`. -/
theorem Matrix.gramCols_kronecker (a : GL ι ℤ) (a' : Matrix κ κ ℤ) :
    (Q⁻¹ ⊗ₖ Q').gramCols (a⁻¹.1ᵀ ⊗ₖ a') = (Q.gramCols a.1)⁻¹ ⊗ₖ Q'.gramCols a' := by
  have map_eq (b : Matrix ι ι ℤ) : (bᵀ ⊗ₖ a').map ((↑) : ℤ → ℝ) = (b.map (↑))ᵀ ⊗ₖ a'.map (↑) :=
    ext fun _ _ ↦ Int.cast_mul ..
  have inv : (a⁻¹.1.map (↑) : Matrix ι ι ℝ) * a.1.map (↑) = 1 := by simp [← map_mul_intCast]
  simp only [gramCols, map_eq, transpose_mul_inv_kronecker_mul Q Q' inv]

open Submodule

/-- **An eigenvalue on an integral orbit is a sign.** Let all images of the independent rows of `A`
under the representation `π` be integral. If `π γ` maps the rows into their span, it multiplies
their Plücker vector by `± 1`. -/
theorem Matrix.exists_maximalMinor_mul_eq_smul {m} {π : G →* Matrix ι ι ℝ} {A : Matrix (Fin m) ι ℝ}
    (ne : A.maximalMinor ≠ 0) (integral : ∀ δ i j, (A * (π δ)ᵀ) i j ∈ (Int.castRingHom ℝ).range) {γ}
    (mem : ∀ i, (A * (π γ)ᵀ).row i ∈ span ℝ (range A.row)) :
    ∃ c : ℤˣ, (A * (π γ)ᵀ).maximalMinor = c • A.maximalMinor := by
  -- The squared lengths `Δ δ` of the Plücker vectors `ω δ` of the images are positive integers.
  obtain ⟨c, eigen⟩ := exists_maximalMinor_eq_smul mem
  let ω (δ) := (A * (π δ)ᵀ).maximalMinor
  have moves (δ δ') : (π δ).tensorPower _ *ᵥ ω δ' = ω (δ * δ') := by
    simp [ω, tensorPower_mulVec_maximalMinor, Matrix.mul_assoc]
  let Δ (δ) := ω δ ⬝ᵥ ω δ
  have one_le (δ) : 1 ≤ Δ δ := by
    have minor (I) : ω δ I ∈ (Int.castRingHom ℝ).range :=
      det_mem_of_forall_mem fun _ _ ↦ integral ..
    choose n eq using minor
    replace eq : Int.cast ∘ n = ω δ := funext eq
    have nonzero : n ≠ 0 := fun zero ↦ ne (by simpa [← eq, zero, ω] using (moves δ⁻¹ δ).symm)
    simpa only [eq] using one_le_intCast_dotProduct_self nonzero
  -- Passing from `δ` to `δ γ` permutes `G` and multiplies `Δ` by `c²`, hence also its infimum.
  have scales (δ) : Δ (δ * γ) = c ^ 2 * Δ δ := by
    have scaled : ω (δ * γ) = c • ω δ := by
      simp only [← moves, ω, eigen, mulVec_smul, tensorPower_mulVec_maximalMinor]
    simp [Δ, scaled, sq, mul_assoc]
  have infimum : c ^ 2 * ⨅ δ, Δ δ = ⨅ δ, Δ δ := by
    simp_rw [Real.mul_iInf_of_nonneg (sq_nonneg c), ← scales]
    exact (mul_right_surjective γ).iInf_comp Δ
  have sign : c ^ 2 = 1 := (mul_eq_right₀ (one_pos.trans_le (le_ciInf one_le)).ne').1 infimum
  obtain rfl | rfl := sq_eq_one_iff.1 sign
  · exact ⟨1, by simpa using eigen⟩
  · exact ⟨-1, by simpa using eigen⟩

/-- **Chevalley's lemma.** Let the representation `π` map a set `S` of vectors to integral vectors
in the span of `S`. Then this span is the kernel of an equivariant linear map `Ψ` to a tensor power
of `π`, twisted by a character `χ` with the values `± 1`. -/
theorem Matrix.exists_mulVec_eq_zero_iff_mem_span {π : G →* Matrix ι ι ℝ} {S : Set (ι → ℝ)}
    (integral : ∀ γ, ∀ a ∈ S, ∀ i, (π γ *ᵥ a) i ∈ (Int.castRingHom ℝ).range)
    (stable : ∀ γ, ∀ a ∈ S, π γ *ᵥ a ∈ span ℝ S) :
    ∃ (n : ℕ) (χ : G →* ℤˣ) (Ψ : Matrix (Fin n → ι) ι ℝ), (∀ v, Ψ *ᵥ v = 0 ↔ v ∈ span ℝ S) ∧
      ∀ γ, χ γ • (π γ).tensorPower (Fin n) * Ψ = Ψ * π γ := by
  -- Let the rows of `B` be a basis in `S`. Each `γ` multiplies its Plücker vector `ω` by a sign
  -- `χ γ`.
  obtain ⟨m, B, mem, spans, independent⟩ : ∃ m, ∃ B : Matrix (Fin m) ι ℝ, (∀ i, B.row i ∈ S) ∧
      span ℝ (range B.row) = span ℝ S ∧ LinearIndependent ℝ B.row :=
    ⟨_, exists_fun_fin_finrank_span_eq ℝ S⟩
  have ne : B.maximalMinor ≠ 0 := maximalMinor_ne_zero_iff.2 independent
  have rows (γ i) : (B * (π γ)ᵀ) i = π γ *ᵥ B.row i := vecMul_transpose ..
  have sign (γ) : ∃ c : ℤˣ, (B * (π γ)ᵀ).maximalMinor = c • B.maximalMinor :=
    exists_maximalMinor_mul_eq_smul ne (by simp only [rows, integral, mem, implies_true])
      fun i ↦ spans.ge (mem_of_eq_of_mem (rows γ i) (stable γ _ (mem i)))
  choose χ eigen using sign
  have χ_mul (γ δ) : χ (γ * δ) • B.maximalMinor = (χ γ * χ δ) • B.maximalMinor := by
    simp only [← tensorPower_mulVec_maximalMinor] at eigen
    rw [← eigen]
    simp [piKronecker_mul, ← mulVec_mulVec, eigen, mulVec_smul, smul_smul, mul_comm]
  -- Take `Ψ v = v ∧ ω`, the vector of the maximal minors of `B` with the row `v` added.
  let wedge (v) (B : Matrix (Fin m) ι ℝ) := (of (Fin.cons v B : Fin (m + 1) → _)).maximalMinor
  have laplace (v B J) : wedge v B J =
      ∑ j : Fin (m + 1), (-1) ^ j.1 * v (J j) * B.maximalMinor (J ∘ j.succAbove) :=
    det_succ_row_zero _
  have linear : IsLinearMap ℝ (wedge · B) := by
    constructor <;> intros <;> ext <;>
      simp [laplace, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm,
        mul_assoc]
  refine ⟨_, .mk' χ fun γ δ ↦ Units.ext (smul_left_injective ℤ ne (χ_mul γ δ)),
    linear.mk'.toMatrix', fun v ↦ ?_, fun γ ↦ ext_iff_mulVec.2 fun v ↦ ?_⟩
  · -- It is not zero if and only if `v` and the rows of `B` are independent.
    have ne_iff : wedge v B ≠ 0 ↔ v ∉ span ℝ (range B.row) := maximalMinor_ne_zero_iff.trans
      (linearIndependent_finCons.trans (and_iff_right independent))
    simpa [spans] using not_iff_not.1 ne_iff
  -- The tensor power of `g = π γ` takes `v ∧ ω` to `g v ∧ g ω`, and `g ω = χ γ • ω`.
  have moved := calc (π γ).tensorPower _ *ᵥ wedge v B
    _ = wedge (π γ *ᵥ v) (B * (π γ)ᵀ) := by
        refine (tensorPower_mulVec_maximalMinor ..).trans (congrArg _ (funext fun i ↦ ?_))
        cases i using Fin.cases
        exacts [vecMul_transpose .., rfl]
    _ = χ γ • wedge (π γ *ᵥ v) B :=
        funext fun J ↦ by simp [laplace, eigen, Finset.smul_sum, mul_smul_comm]
  simp [← mulVec_mulVec, smul_mulVec, moved, smul_smul]

/-- Let `τ` be an integral representation. If `τ γ` maps the independent rows of `B` into their real
span, it preserves the length of their Plücker vector, for any form `Q`. -/
theorem Matrix.pluckerNormSq_mul_of_mem_rowSaturation {m} {B : Matrix (Fin m) ι ℤ}
    {τ : G →* Matrix ι ι ℤ} {γ}
    (ne : (B.map ((↑) : ℤ → ℝ)).maximalMinor ≠ 0)
    (mem : ∀ i, (B * (τ γ)ᵀ).row i ∈ B.rowSaturation) :
    Q.pluckerNormSq (B * (τ γ)ᵀ) = Q.pluckerNormSq B := by
  -- The Plücker vector changes by a sign `c`, so its squared length by `c² = 1`.
  let π := (Int.castRingHom ℝ).mapMatrix.toMonoidHom.comp τ
  let A := B.map ((↑) : ℤ → ℝ)
  have cast (δ) : (B * (τ δ)ᵀ).map (↑) = A * (π δ)ᵀ := map_mul_intCast ..
  replace mem : ∀ i, (A * (π γ)ᵀ).row i ∈ span ℝ (range A.row) := by rwa [← cast]
  obtain ⟨c, eigen⟩ :=
    exists_maximalMinor_mul_eq_smul ne (fun δ i j ↦ ⟨_, congrFun₂ (cast δ) i j⟩) mem
  simp [pluckerNormSq, cast, A, eigen, mulVec_smul, smul_smul]

end

namespace UniversalCover

variable {σ : Type} [Fintype σ]
  {p : UniversalCover σ} {G : Subgroup (deck p)} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (p G) in
/-- A Hodge local system on the cover `Y / G`, for a subgroup `G` of the deck group: a
representation of `G` on `ℤ^ι` with an invariant family of metrics `H` indexed by `Y`. The
derivative of `H` in a tangent direction `w` is `H` times the derivative of a skew operator `K` in
the direction `i w`. The model is a polarised variation of Hodge structure with its monodromy and
Hodge metric, written in a flat basis over `Y`. -/
structure HodgeLocalSystem (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The monodromy representation. -/
  ρ : G →* Matrix ι ι ℝ
  /-- The skew operator that governs the variation of `H`; for a variation of Hodge structure, twice
  the infinitesimal Weil operator. -/
  K : p.Y → Matrix ι ι ℝ
  /-- The Gram matrix of the Hodge metric at a point. -/
  H : p.Y → Matrix ι ι ℝ
  /-- A bound for the square of the operator norm of `K` in the metric `H`. -/
  k : ℕ
  /-- In each local coordinate, `H` is positive definite with `dH(w) = H dK(i w)`, and `K` is skew
  with `|K v|² ≤ k |v|²`. -/
  isHodgeMetricAt : ∀ x, ∀ ξ ∈ (p.sheet x).source,
  IsHodgeMetricAt k (K ∘ p.sheet x) (H ∘ p.sheet x) ξ
  /-- The metric is invariant under the deck group. -/
  invariant : ∀ γ x, (ρ γ)ᵀ * H (γ • x) * ρ γ = H x
  /-- The monodromy matrices have integer entries. -/
  integral : ∀ γ i j, ρ γ i j ∈ (Int.castRingHom ℝ).range

namespace HodgeLocalSystem

variable [DecidableEq ι] [DecidableEq κ] (R : p.HodgeLocalSystem G ι) (R' : p.HodgeLocalSystem G κ)

/-- The Hodge metric is positive definite at every point. -/
theorem posDef (x : p.Y) : (R.H x).PosDef := by
  simpa using (R.isHodgeMetricAt x _ (p.mem_sheet_source x)).posDef.self_of_nhds

instance (x : p.Y) : Invertible (R.H x) := (R.posDef x).isUnit.invertible

theorem analytic_H : p.Analytic ℝ R.H :=
  fun x => (R.isHodgeMetricAt x _ (p.mem_sheet_source x)).analyticAt_H

theorem analytic_K : p.Analytic ℝ R.K :=
  fun x => (R.isHodgeMetricAt x _ (p.mem_sheet_source x)).analyticAt_K

/-- The squared length `aᵀ H(x) a` of a vector in the Hodge metric at `x`. -/
abbrev normSq (x : p.Y) (a : ι → ℝ) : ℝ := a ⬝ᵥ R.H x *ᵥ a

theorem normSq_nonneg (x : p.Y) (a : ι → ℝ) : 0 ≤ R.normSq x a :=
  (R.posDef x).posSemidef.dotProduct_mulVec_nonneg a

theorem normSq_sub (x : p.Y) (a b : ι → ℝ) :
    R.normSq x (a - b) = R.normSq x a - 2 * b ⬝ᵥ R.H x *ᵥ a + R.normSq x b :=
  IsSymm.sub_dotProduct_mulVec_sub (R.posDef x).isHermitian a b

theorem normSq_eq_zero {x : p.Y} {a : ι → ℝ} : R.normSq x a = 0 ↔ a = 0 :=
  ⟨not_imp_not.1 fun ne => ((R.posDef x).dotProduct_mulVec_pos ne).ne', by simp +contextual⟩

/-- The monodromy of `γ` is an isometry from the Hodge metric at `x` to that at `γ • x`. -/
theorem dotProduct_H_smul (γ : G) (x : p.Y) (v v' : ι → ℝ) :
    R.ρ γ *ᵥ v ⬝ᵥ R.H (γ • x) *ᵥ R.ρ γ *ᵥ v' = v ⬝ᵥ R.H x *ᵥ v' := by
  rw [← R.invariant γ x, dotProduct_transpose_mul_mul_mulVec]

/-! ### Signs and homomorphisms -/

variable (ι) in
/-- The Hodge local system on which `G` acts by a character `χ` with the values `± 1`, with the
standard metric and `K = 0`. For `χ = 1` it is the trivial system. -/
@[simps] def ofSign (χ : G →* ℤˣ) : p.HodgeLocalSystem G ι where
  ρ := { toFun γ := χ γ • 1, map_one' := by simp, map_mul' := by simp [smul_smul, mul_comm] }
  K := 0
  H := 1
  k := 1
  isHodgeMetricAt _ _ _ := .const .one
  invariant := by simp [smul_smul]
  integral _ _ _ := zsmul_mem (ite_mem.2 (by simp)) _

/-- The Hodge local system of the linear maps from `R` to `R'`: the tensor product of the dual of
`R` with `R'`. The group acts by `z ↦ ρ'(γ) z ρ(γ)⁻¹`, and the metric is `H⁻¹ ⊗ H'`. -/
def hom : p.HodgeLocalSystem G (ι × κ) where
  ρ := R.ρ.onMatrices R'.ρ
  K x := commutatorAction (R.K x, R'.K x)
  H x := (R.H x)⁻¹ ⊗ₖ R'.H x
  k := _
  isHodgeMetricAt x ξ hξ :=
    ((R.isHodgeMetricAt x ξ hξ).mono le_sup_left).inv.kronecker
      ((R'.isHodgeMetricAt x ξ hξ).mono le_sup_right)
  invariant γ x := (transpose_mul_inv_kronecker_mul _ _ (by simp [← map_mul]) _).trans
    congr($(R.invariant γ x)⁻¹ ⊗ₖ $(R'.invariant γ x))
  integral _ _ _ := mul_mem (R.integral ..) (R'.integral ..)

/-- The derivative of `K` acts on linear maps by the commutator. -/
theorem fderiv_hom_K (x w) :
    p.fderiv ℝ (R.hom R').K x w = commutatorAction (p.fderiv ℝ R.K x w, p.fderiv ℝ R'.K x w) :=
  have hK := R.analytic_K x
  have hK' := R'.analytic_K x
  (commutatorAction.fderiv_comp_apply (hK.prod hK') w).trans
    congr(commutatorAction $(p.fderiv_prodMk hK hK' w))

end HodgeLocalSystem

end UniversalCover

