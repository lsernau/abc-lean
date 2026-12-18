import Lib.Derivation.Basic
import Lib.LinearAlgebra.Aeval

/-!
# Alternating traces of products of matrices

This file computes the trace of a differential form from matrices of multiplication. Let `R` be a
commutative ring with derivations `δ i`, and `X` a finite set. Write `M f` for the matrix of
multiplication by a function `f : X → R` in some basis of these functions. The sum over `X` of
`a · det (δ i (u j))`, which represents the form `a du₁ ∧ … ∧ duₙ`, is the alternating sum over
permutations `σ` of the traces of `M a ∏ᵢ δ i (M (u (σ i)))`
(`Module.Basis.sum_sign_smul_trace_leftMulMatrix`). In the standard basis the `M f` are diagonal. A
change of basis adds commutators to their derivatives, and these do not contribute: a trace is a sum
over closed paths in `X`, and each path gives a determinant that vanishes unless the path is
constant. `Lib.Ramification.Log.Basic` uses this to bound traces of forms over a valued field.

Reference: cf. Lipman, Residues and Traces of Differential Forms via Hochschild Homology, Contemp.
Math. 61, 1987.
-/

open Matrix

variable {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X] {n : ℕ}

/-- The trace of `B A₀ ⋯ Aₙ₋₁` is a sum over closed paths: over all sequences of indices
`p₀, …, pₙ`, of the entry of `B` at `(pₙ, p₀)` times the entries of the `Aᵢ` at `(pᵢ, pᵢ₊₁)`. -/
theorem Matrix.trace_mul_prod_ofFn (B : Matrix X X R) (A : Fin n → Matrix X X R) :
    (B * (List.ofFn A).prod).trace = ∑ p : Fin (n + 1) → X,
      B (p (Fin.last n)) (p 0) * ∏ i, A i (p i.castSucc) (p i.succ) := by
  induction n generalizing B with
  | zero => simpa [trace] using (Equiv.funUnique (Fin 1) X).symm.sum_comp fun p ↦ B (p 0) (p 0)
  | succ n ih =>
    -- Absorb `A 0` into `B`. The inner index of that product is a new first vertex of the path.
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, ih,
      ← (Fin.consEquiv (n := n + 1) fun _ ↦ X).sum_comp, Fintype.sum_prod_type_right]
    simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc, Fin.prod_univ_succ, Fin.consEquiv,
      ← Fin.succ_last]

/-- Give the indices nonzero weights `r`. Let the entries at `(l, k)` of `B` and of each `A i` have
values at most `r k / r l` times `b` and `c i`. Then the trace of `B A₀ ⋯ Aₙ₋₁` has value at most
`b ∏ c i`: such bounds multiply, and on the diagonal the weights cancel. -/
theorem Valuation.map_trace_mul_prod_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {B : Matrix X X R} {A : Fin n → Matrix X X R} {r : X → Γˣ} {b : Γ}
    {c : Fin n → Γ} (hB : ∀ l k, v (B l k) ≤ b * r k / r l)
    (hA : ∀ i l k, v (A i l k) ≤ c i * r k / r l) :
    v (B * (List.ofFn A).prod).trace ≤ b * ∏ i, c i := by
  induction n generalizing B b with
  | zero => simpa [trace] using v.map_sum_le fun l _ ↦ by simpa using hB l l
  | succ n ih =>
    -- Absorb `A 0` into `B`: the product obeys the bound with `b * c 0`.
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, Fin.prod_univ_succ, ← mul_assoc]
    refine ih (fun l k ↦ v.map_sum_le fun m _ ↦ ?_) (hA ·.succ)
    calc _ ≤ b * r m / r l * (c 0 * r k / r m) := by grw [map_mul, hB, hA]
      _ = _ := by field_simp

/-- **The alternating trace.** Regard `b`, `u j` and `δ j i` as diagonal matrices, and let the `C i`
be arbitrary. Then `∑_σ sign σ • tr (b ∏ᵢ (δ (σ i) i + [u (σ i), C i]))`, with the product in the
order of `i`, equals `∑ₓ b x * det (δ j i x)`. So the commutators do not contribute. -/
theorem Matrix.sum_sign_smul_trace_eq_sum_mul_det (b : X → R) (u : Fin n → X → R)
    (δ : Fin n → Fin n → X → R) (C : Fin n → Matrix X X R) :
    ∑ σ : Equiv.Perm (Fin n), σ.sign • (diagonal b * (List.ofFn fun i ↦
      diagonal (δ (σ i) i) + ⁅diagonal (u (σ i)), C i⁆).prod).trace =
      ∑ x, b x * (of fun j i ↦ δ j i x).det := by
  -- Expand the traces over paths `p`. For each path the sum over `σ` is a determinant.
  let N (p : Fin (n + 1) → X) : Matrix (Fin n) (Fin n) R :=
    of fun j i ↦ (diagonal (δ j i) + ⁅diagonal (u j), C i⁆) (p i.castSucc) (p i.succ)
  let term (p : Fin (n + 1) → X) : R := diagonal b (p (Fin.last n)) (p 0) * (N p).det
  have term_const (x : X) : b x * (of fun j i ↦ δ j i x).det = term fun _ ↦ x := by
    simp [term, N, Ring.lie_def, mul_comm (C _ x x)]
  -- Only the constant paths contribute.
  have term_eq_zero (p) (nonconstant : p ∉ Set.range fun x _ ↦ x) : term p = 0 := by
    obtain ne | closed := ne_or_eq (p (Fin.last n)) (p 0)
    · simp [term, ne]
    obtain ⟨k, moves⟩ : ∃ k : Fin n, p k.castSucc ≠ p k.succ := by
      contrapose! nonconstant with constant
      exact ⟨p 0, funext <| Fin.induction rfl fun i ih ↦ ih.trans (constant i)⟩
    -- The columns of the steps at which `p` moves are multiples of the increments of `u`. Let `V`
    -- have these increments as columns instead. Along a closed path they add up to zero.
    let step (i : Fin n) (a b : R) := if p i.castSucc = p i.succ then a else b
    let V := of fun j i ↦ step i (N p j i) (u j (p i.castSucc) - u j (p i.succ))
    have factor : N p = V * diagonal fun i ↦ step i 1 (C i (p i.castSucc) (p i.succ)) := by
      ext j i
      by_cases eq : p i.castSucc = p i.succ <;>
        simp [V, step, N, eq, Ring.lie_def, mul_sub, mul_comm]
    have telescope : V *ᵥ (step · 0 1) = 0 := funext fun j ↦
      calc _ = ∑ i : Fin n, (u j (p i.castSucc) - u j (p i.succ)) :=
            Finset.sum_congr rfl (by simp +contextual [V, step, eq_comm])
        _ = 0 := by
            rw [Finset.sum_sub_distrib]
            linear_combination Fin.sum_univ_succ (fun i ↦ u j (p i)) -
              Fin.sum_univ_castSucc (fun i ↦ u j (p i)) - congr(u j $closed)
    simp [term, factor, det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors telescope (i := k)
      (by simp [step, moves])]
  calc _ = ∑ p, term p := by
        simp only [term, N, trace_mul_prod_ofFn, Finset.smul_sum, det_apply, Finset.mul_sum,
          mul_smul_comm, of_apply]
        exact Finset.sum_comm
    _ = ∑ x, b x * (of fun j i ↦ δ j i x).det :=
        (Fintype.sum_of_injective _ Function.const_injective _ _ term_eq_zero term_const).symm

open Algebra in
/-- **The trace of a form, from matrices of multiplication.** Let `M f` be the matrix of
multiplication by `f` in a basis `b` of the functions on `X`, and let the derivations `δ i` act on
its entries. Then `∑_σ sign σ • tr (M a ∏ᵢ δ i (M (u (σ i))))` is the sum over `X` of `a` times the
Jacobian of `u`. -/
theorem Module.Basis.sum_sign_smul_trace_leftMulMatrix {k : Type*} [CommRing k] [Algebra k R]
    (b : Basis X R (X → R)) (δ : Fin n → Derivation k R R) (a : X → R) (u : Fin n → X → R) :
    ∑ σ : Equiv.Perm (Fin n), σ.sign • (leftMulMatrix b a *
      (List.ofFn fun i ↦ (leftMulMatrix b (u (σ i))).map (δ i)).prod).trace =
      ∑ x, a x * (Derivation.jacobian δ (u · x)).det := by
  -- The matrix `Q` with the columns `b` carries the `M f` to diagonal matrices.
  let e := Pi.basisFun R X
  let Q := e.toMatrix b
  have diagonalises (f) : SemiconjBy Q (leftMulMatrix b f) (diagonal f) := by
    -- Both sides are the matrix of multiplication by `f` from `b` to the standard basis `e`.
    have standard : leftMulMatrix e f = diagonal f := by
      ext x y
      simp [e, leftMulMatrix_eq_repr_mul, diagonal_apply, Pi.single_apply]
    simp only [SemiconjBy, Q, ← standard, leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]
  -- Write `δ i Q = C i Q`. By Leibniz's rule `Q` carries the derivatives of the `M f` to diagonal
  -- matrices plus commutators.
  obtain ⟨C, factor⟩ : ∃ C : Fin n → Matrix X X R, ∀ i, C i * Q = Q.map (δ i) :=
    ⟨fun i ↦ Q.map (δ i) * b.toMatrix e, by simp [Q, mul_assoc]⟩
  have derivative (i f) : SemiconjBy Q ((leftMulMatrix b f).map (δ i))
      (diagonal (δ i ∘ f) + ⁅diagonal f, C i⁆) := by
    have leibniz : C i * Q * leftMulMatrix b f + Q * (leftMulMatrix b f).map (δ i) =
        diagonal (δ i ∘ f) * Q + diagonal f * (C i * Q) := by
      simpa only [factor, Derivation.matrix_map_mul, diagonal_map (map_zero _)] using!
        congr($((diagonalises f).eq).map (δ i))
    -- Move `Q` past `M f` in the term `C i Q M f`.
    rw [SemiconjBy, Ring.lie_def]
    linear_combination (norm := noncomm_ring) leibniz - C i * (diagonalises f).eq
  -- So it carries products to products and keeps traces. The commutators do not contribute.
  have unit : IsUnit Q := .of_mul_eq_one (b.toMatrix e) (by simp [Q])
  refine .trans ?_ (sum_sign_smul_trace_eq_sum_mul_det a u (fun j i ↦ δ i ∘ u j) C)
  congr! 2 with σ
  refine (((diagonalises a).mul_right ?_).trace_eq unit).symm
  -- `Q` carries each factor to its partner, hence the product to the product.
  exact List.rel_prod (.one_right Q) (fun _ _ h _ _ ↦ h.mul_right)
    (by simp [List.ofFn_eq_map, derivative])
