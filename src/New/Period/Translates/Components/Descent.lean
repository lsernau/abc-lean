import Lib.Hermitian.SpecialPoint.TorusAtPoint
import New.Period.Translates.Defs

/-!
# Rational vectors and matrices on `𝔤 ⊗ F` from their components

The two translates lemma needs a *mark*, a rational matrix of small norm on `𝔤 ⊗ F` (`ToralMark`),
while a torus gives matrices on `𝔤_ℂ` with entries in a totally real field `F`. This file passes
from these to rational ones by Galois descent. `D` is a Lie algebra `𝔤` on `ℤⁿ` with a hermitian
symmetric domain, and `X.datum` is `𝔤 ⊗ F` as such an algebra over `ℚ`. The factors of
`𝔤 ⊗ F ⊗ ℂ = ∏ 𝔤_ℂ`, one for each embedding `φ` of `F`, are the *components*, with the projections
`X.evalAt φ` and the inclusions `X.inclAt φ`. The component of an automorphism `ς` of `ℂ` is that
of `ς|F` (`X.eval ς`, `X.incl ς`), and the *first* is that of `ς = 1` (`X.eval`, `X.incl`). A
*block* of a matrix is the map that it induces from one component to another, when no other
component contributes to the latter (`HasBlock`).

A matrix on `𝔤_ℂ` with entries in `F` is a block of a rational matrix on `𝔤 ⊗ F`, whose other blocks
are its Galois conjugates (`exists_hasBlock`). If these commute with a point `x` and their squared
Killing norm is a rational number at most `n`, the rational matrix is a Hodge class at `x ⊗ 1`, as a
mark must be (`isHodgeMatrix`). Automorphisms descend likewise
(`exists_mem_rationalGroup`).
-/

open Matrix Matrix.GeneralLinearGroup Submodule
open FiniteAdele (localPart)
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {A : Matrix (Fin n) (Fin n) ℂ} {ς : ℂ ≃+* ℂ}
  {x : Fin n → ℝ}

namespace WeilRestriction

variable (X : D.WeilRestriction)

/-- The matrix `B` on `𝔤 ⊗ F`, over a field `K` embedded in `ℂ` by `κ`, has the *block* `A`: for all
`a` the component `φ` of `B a` is `A` applied to the component `φ'` of `a`. In the decomposition of
`𝔤 ⊗ F ⊗ ℂ` into copies of `𝔤_ℂ`, the row `φ` of `B` is `A` in the column `φ'` and zero elsewhere.
In use `K` is `ℚ`, `ℝ`, or `ℚ_l` embedded by a place of `ℂ`. For example, if `A` is rational,
`A ⊗ 1` has the block `A` from each component to itself, and for `F = ℚ(√d)` the map
`a ⊗ 1 + b ⊗ √d ↦ a ⊗ 1 - b ⊗ √d` has the block `1` from each component to the other. -/
def HasBlock {K : Type} [Field K] (κ : K →+* ℂ) (φ φ' : ℂ ≃+* ℂ)
    (B : Matrix (Fin X.lieDim) (Fin X.lieDim) K) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.eval φ * B.map κ = A * X.eval φ'

namespace HasBlock

variable {X} {K : Type} [Field K] {κ : K →+* ℂ} {φ φ' : ℂ ≃+* ℂ}

theorem one : X.HasBlock κ φ φ 1 1 := by simp [HasBlock]

/-- Blocks multiply: the block of a product is the product of the blocks. -/
theorem mul {φ'' B B' A'} (h : X.HasBlock κ φ φ' B A) (h' : X.HasBlock κ φ' φ'' B' A') :
    X.HasBlock κ φ φ'' (B * B') (A * A') := by
  rw [HasBlock, Matrix.map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Matrix.mul_assoc]

/-- If `G` has the invertible block `a` from `φ'` to `φ`, then `G⁻¹` has `a⁻¹` from `φ` to `φ'`. -/
theorem inv {G : GL _ K} {a : GL _ ℂ} (h : X.HasBlock κ φ φ' G.1 a.1) :
    X.HasBlock κ φ' φ G⁻¹.1 a⁻¹.1 := by
  calc X.eval φ' * G⁻¹.1.map κ
    _ = a⁻¹.1 * (a.1 * X.eval φ') * G⁻¹.1.map κ := by simp [← Matrix.mul_assoc]
    _ = a⁻¹.1 * X.eval φ := by simp [← show _ = _ from h, Matrix.mul_assoc, ← Matrix.map_mul]

/-- A matrix determines its block: include `𝔤_ℂ` diagonally, apply the matrix and project. -/
theorem eq {B} (h : X.HasBlock κ φ φ' B A) :
    X.eval φ * B.map κ * X.diagonal ℂ = A := by
  rw [h, Matrix.mul_assoc, X.evalAt_mul_diagonal, mul_one]

/-- **Conjugating a block.** An automorphism `ψ` of `ℂ` takes the block `A` from `φ'` to `φ` to the
block `ψ A` from `ψ ∘ φ'` to `ψ ∘ φ`, for the embedding `ψ ∘ κ` of `K`. -/
theorem map {B} (h : X.HasBlock κ φ φ' B A) (ψ : ℂ ≃+* ℂ) {κ' : K →+* ℂ}
    (eq : ∀ a, ψ (κ a) = κ' a) : X.HasBlock κ' (φ.trans ψ) (φ'.trans ψ) B (A.map ψ) := by
  simpa [Matrix.map_mul, Function.comp_def, eq] using!
    congr(($(show _ = _ from h)).map ψ.toRingHom)

/-- If a rational matrix has the block `A` from the component `ς` to the first one, then over each
field it has the block `φ A` from the component `φ ∘ ς` to the component `φ`. -/
theorem ratCast [CharZero K] {M} (block : X.HasBlock (Rat.castHom ℂ) 1 ς M A) :
    X.HasBlock κ φ (ς.trans φ) (M.map (↑)) (A.map φ) := by
  rw [HasBlock, map_ratCast_map]
  exact block.map φ (κ' := Rat.castHom ℂ) (map_ratCast φ)

end HasBlock

/-- The inclusion of a component is adjoint to the projection, as for each direct factor. -/
theorem inclAt_eq (φ : X.F →+* ℂ) :
    X.inclAt φ = (X.datum.killing ℂ)⁻¹ * ((X.evalAt φ)ᵀ * D.killing ℂ) := by
  have adjoint : X.datum.killing ℂ * X.inclAt φ = (X.evalAt φ)ᵀ * D.killing ℂ := by
    simpa [LieLattice.isSymm_killing _ |>.eq] using!
      congr($((X.isDirectFactor_evalAt φ).transpose_mul_killing)ᵀ)
  have := (X.datum.isKilling.isUnit_killing ℂ).invertible
  rw [← adjoint, inv_mul_cancel_left_of_invertible]

/-- If the row `φ` of `N` is `A` in the column `φ'` and zero elsewhere, then the column `φ` of its
Killing adjoint is the adjoint of `A` in the row `φ'` and zero elsewhere. -/
theorem killingAdjoint_mul_inclAt {N : Matrix (Fin X.lieDim) (Fin X.lieDim) ℂ} {φ φ' : X.F →+* ℂ}
    (row : X.evalAt φ * N = A * X.evalAt φ') :
    X.datum.killingAdjoint N * X.inclAt φ = X.inclAt φ' * D.killingAdjoint A := by
  -- Take the adjoint of `row`; that of a projection is the inclusion (`inclAt_eq`).
  have := (X.datum.isKilling.isUnit_killing ℂ).invertible
  have := (D.isKilling.isUnit_killing ℂ).invertible
  calc _ = (X.datum.killing ℂ)⁻¹ * ((X.evalAt φ * N)ᵀ * D.killing ℂ) := by
        simp [Matrix.mul_assoc, inclAt_eq]
    _ = _ := by simp [row, Matrix.mul_assoc, inclAt_eq]

/-- **Descent of a matrix.** Let `A` have its entries in `F`, and let `ς` map `F` into itself. Then
`A` is a block of a rational matrix `M`: the first component of `M a` is `A` applied to the
component `ς` of `a`. -/
theorem exists_hasBlock (mem : ∀ i j, A i j ∈ X.F) (keeps : ∀ z ∈ X.F, ς z ∈ X.F) :
    ∃ M, X.HasBlock (Rat.castHom ℂ) 1 ς M A := by
  -- The columns `c q` of `A * eval ς` are defined over `F`. Each is the first component of a
  -- rational vector `b q`, and these vectors are the columns of `M`.
  let A₀ := of fun i j ↦ (⟨A i j, mem i j⟩ : X.F)
  let c q := A₀ *ᵥ (X.evalAt (ς.toRingHom.restrict _ _ keeps)).col q
  choose b hb using fun q ↦ X.exists_evalAt_mulVec_eq (c q)
  refine ⟨(of b)ᵀ, ext_col fun q ↦ ?_⟩
  calc X.eval *ᵥ (↑) ∘ b q = algebraMap X.F ℂ ∘ c q := hb q _
    _ = A *ᵥ (X.eval ς).col q := RingHom.comp_mulVec ..

section Block

variable {X} {M : Matrix (Fin X.lieDim) (Fin X.lieDim) ℚ}

/-- **A matrix that permutes the components.** Let the automorphism `ς` of `ℂ` map `F` into itself,
and let the component of `m a` at each embedding `ψ` be `A ψ` applied to that of `a` at `ψ ∘ ς`.
Then `m` maps the component at `ς` to the first one, by `A 1`. -/
theorem mul_incl_of_blocks (keeps : ∀ z ∈ X.F, ς z ∈ X.F)
    {m : Matrix (Fin X.lieDim) (Fin X.lieDim) ℂ} {A : _ → Matrix (Fin n) (Fin n) ℂ}
    (blocks : ∀ ψ, X.eval ψ * m = A ψ * X.eval (ς.trans ψ)) :
    m * X.incl ς = X.incl * A 1 := by
  -- Compare the components at `res ψ = ψ|F`.
  refine X.ext_eval (.id ℂ) fun ψ ↦ ?_
  change X.eval ψ * (m * X.incl ς) = X.eval ψ * (X.incl * A 1)
  let res (χ : ℂ ≃+* ℂ) : X.F →+* ℂ := .comp χ (algebraMap X.F ℂ)
  obtain first | other := eq_or_ne (res ψ) (res 1)
  · -- The first component is `A 1` on both sides.
    have row : X.eval * m = A 1 * X.eval ς := blocks 1
    rw [show X.eval ψ = X.eval from congrArg X.evalAt first]
    simp [← Matrix.mul_assoc, row, Matrix.mul_assoc (A 1)]
  -- If `ψ ≠ 1` on `F`, then `ψ ς ≠ ς` on `F`, as `ς` maps `F` onto itself. Both sides are zero.
  let ς' : X.F →+* X.F := ς.toRingHom.restrict _ _ keeps
  have ne : res (ς.trans ψ) ≠ res ς :=
    fun eq ↦ other ((RingHom.cancel_right (f := ς') ς'.toRatAlgHom.bijective.surjective).1 eq)
  have zero {φ φ'} (ne : res φ ≠ res φ') : X.eval φ * X.incl φ' = 0 :=
    (X.evalAt_mul_inclAt_eq_ite ..).trans (ite_eq_right ne)
  calc _ = A ψ * (X.eval (ς.trans ψ) * X.incl ς) := by simp only [← Matrix.mul_assoc, blocks]
    _ = 0 := by simp [zero ne]
    _ = _ := by simp [← Matrix.mul_assoc, zero other]

/-- Let the rational matrix `M` on `𝔤 ⊗ F` have the block `A` (`HasBlock`). If the point `x`
commutes with all conjugates of `A`, then `x ⊗ 1` commutes with `M`. -/
theorem commute_ad_diagonalPoint (block : X.HasBlock (Rat.castHom ℂ) 1 ς M A)
    (commute : ∀ φ : ℂ ≃+* ℂ, Commute (D.ad ℂ ((↑) ∘ x)) (A.map φ)) :
    Commute (X.datum.ad ℝ (X.diagonalPoint x)) (M.map (↑)) := by
  -- The point `x ⊗ 1` acts on each component as `x`, so it commutes with `M` block by block.
  let z := X.datum.ad ℝ (X.diagonalPoint x)
  have acts (φ) : X.HasBlock Complex.ofRealHom φ φ z (D.ad ℂ ((↑) ∘ x)) := by
    rw [HasBlock, LieLattice.map_ad, X.isHom_evalAt, ← component_apply, component_diagonal_mulVec]
    rfl
  let B := M.map ((↑) : ℚ → ℝ)
  exact X.ext_eval Complex.ofRealHom fun φ ↦
    calc X.eval φ * (z * B).map Complex.ofRealHom
      _ = D.ad ℂ ((↑) ∘ x) * A.map φ * X.eval (ς.trans φ) := (acts φ).mul block.ratCast
      _ = X.eval φ * (B * z).map Complex.ofRealHom := by
        rw [commute φ, block.ratCast.mul (acts _)]

/-- **Hodge classes are read on components.** Let the rational matrix `M` map the component `ς` to
the first one by `A`. Let the point `x` commute with all conjugates of `A`, and let `tr (A A')`,
with `A'` the Killing adjoint, be a rational number `r ≤ n`. Then `M` is a Hodge class at `x ⊗ 1` of
at most the norm of the identity. If `A` is a Killing-orthogonal projection followed by an
automorphism, `r` is its rank. -/
theorem isHodgeMatrix (block : X.HasBlock (Rat.castHom ℂ) 1 ς M A) (hx : x ∈ D.domain)
    (commute : ∀ φ : ℂ ≃+* ℂ, Commute (D.ad ℂ ((↑) ∘ x)) (A.map φ))
    {r : ℚ} (le : r ≤ n) (trace_eq : D.killingNormSq A = r) :
    X.datum.IsHodgeMatrix M (X.diagonalPoint x) := by
  let N := M.map ((↑) : ℚ → ℂ)
  have row (φ) : X.eval φ * N = A.map φ * X.eval (ς.trans φ) :=
    block.map φ (κ' := Rat.castHom ℂ) (map_ratCast φ)
  -- The trace is a sum over the components. Each contributes a conjugate of `tr (A A') = r`.
  have part (ψ : X.F →+* ℂ) :
      trace (X.evalAt ψ * (N * X.datum.killingAdjoint N) * X.inclAt ψ) = r := by
    obtain ⟨φ, rfl⟩ := Complex.surjective_comp (algebraMap X.F ℂ) ψ
    -- The diagonal block at `φ` is `φ(A) φ(A)'`: it passes through the component `φ ∘ ς` only.
    calc trace (X.eval φ * (N * X.datum.killingAdjoint N) * X.incl φ)
      _ = D.killingNormSq (A.map φ) := by
        rw [← Matrix.mul_assoc _ N, row, Matrix.mul_assoc, X.killingAdjoint_mul_inclAt (row φ),
          Matrix.mul_assoc, ← Matrix.mul_assoc (X.eval _), evalAt_mul_inclAt, one_mul]
      _ = φ (D.killingNormSq A) := (D.map_killingNormSq A φ.toRingHom).symm
      _ = r := by rw [trace_eq, map_ratCast]
  have total := calc ((X.datum.killingNormSq M : ℚ) : ℂ)
    _ = X.datum.killingNormSq N := X.datum.map_killingNormSq M (Rat.castHom ℂ)
    _ = ∑ _ : X.F →+* ℂ, (r : ℂ) := by
      simp only [LieLattice.killingNormSq, X.trace_eq_sum, part]
    _ = r * Module.finrank ℚ X.F := by simp [NumberField.Embeddings.card, mul_comm]
  have trace_le := calc X.datum.killingNormSq M
    _ = r * Module.finrank ℚ X.F := mod_cast total
    _ ≤ X.lieDim := by grw [le, ← Nat.cast_mul]
  exact ⟨X.mapsTo_diagonal hx, commute_ad_diagonalPoint block commute, trace_le⟩

end Block

/-- **Restriction of scalars.** Let the automorphism `a` of `𝔤_ℂ` have its entries in `F`, and let
the point `x` commute with all its conjugates. Then `a` comes from a rational automorphism of the
domain of `𝔤 ⊗ F`: the map `𝔤 ⊗ F → 𝔤_ℂ` given by `F ⊆ ℂ` (`X.eval`) intertwines the two. -/
theorem exists_mem_rationalGroup {a : GL (Fin n) ℂ} (aut : a ∈ D.autGroup ℂ)
    (mem : ∀ i j, a.1 i j ∈ X.F) (hx : x ∈ D.domain)
    (commute : ∀ φ : ℂ ≃+* ℂ, Commute (D.ad ℂ ((↑) ∘ x)) (a.1.map φ)) :
    ∃ α ∈ X.datum.rationalGroup, X.HasBlock (Rat.castHom ℂ) 1 1 α.1 a.1 := by
  -- Descend `a` to a rational matrix `B`. It acts on the component `φ` as the automorphism `φ(a)`,
  -- so it is injective and respects the bracket.
  obtain ⟨B, block⟩ := X.exists_hasBlock (ς := 1) mem fun _ ↦ id
  let ι := Rat.castHom ℂ
  have row (φ) : X.eval φ * B.map ι = (a.map φ.toRingHom).1 * X.eval φ :=
    block.map φ (κ' := Rat.castHom ℂ) (map_ratCast φ)
  have unit : IsUnit B := IsArtinianRing.isUnit_iff_isLeftRegular.2 fun C C' eq ↦
    X.ext_eval ι fun φ ↦ mul_right_injective_of_invertible (a.map φ.toRingHom).1 <| by
      simpa only [Matrix.map_mul, ← Matrix.mul_assoc, row] using congr(X.eval φ * ($eq).map ι)
  let α : GL _ ℚ := unit.unit
  have hom : α ∈ X.datum.autGroup ℚ := X.isHom_of_evalAt ι fun φ ↦
    row φ ▸ (D.map_mem_autGroup φ.toRingHom aut).mul (X.isHom_evalAt _)
  -- It commutes with `ad y` for the point `y = x ⊗ 1`, so it fixes `y` and preserves the domain.
  let y := X.diagonalPoint x
  have hy : y ∈ X.datum.domain := X.mapsTo_diagonal hx
  let β := α.map (Rat.castHom ℝ)
  have real : β ∈ X.datum.autGroup ℝ := X.datum.map_mem_autGroup _ hom
  have fixes : β.1 *ᵥ y = y := X.datum.isKilling.mulVec_eq_of_ad_mem_adjoin real
    (commute_ad_diagonalPoint block commute).symm (Algebra.self_mem_adjoin_singleton ℝ _)
  exact ⟨α, isRealAut_of_mulVec_mem ⟨β.isUnit, real⟩ hy
    (Set.mem_of_eq_of_mem fixes hy), block⟩

end WeilRestriction

end HermitianDatum
