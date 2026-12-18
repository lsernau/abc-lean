import Lib.Derivation.Basic

/-!
# The Wronskian criterion

This file proves the main direction of the Wronskian criterion, for a field with a derivation `D`
and field of constants `k`.
The Wronskian `det (Dʲ φᵢ)` of elements `φᵢ` that are linearly independent over `k` is nonzero
(`iterateWronskian_ne_zero`). By Leibniz's rule it is homogeneous in the `φᵢ`, so dividing by
`φ₀` and differentiating lowers its order, and induction applies. The criterion is used for sums of
powers on curves (`Lib.Curve.LowGenus.BrownawellMasser`).

Reference: for the Wronskian criterion, Kolchin, Differential Algebra and Algebraic Groups, 1973,
ch. II, §1, Thm 1; Kaplansky, An Introduction to Differential Algebra, 1957 (2nd ed. 1976, Thm 3.7).
-/

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A} {n : ℕ}

/-- **The general Leibniz rule**: `Dⁿ (a b) = ∑ (n choose i) Dⁿ⁻ⁱ a · Dⁱ b`. -/
theorem iterate_apply_mul (n : ℕ) (a b : A) :
    D^[n] (a * b) = ∑ i ∈ Finset.range (n + 1), n.choose i * D^[n - i] a * D^[i] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- By Pascal's rule it is enough to differentiate each term.
    simp only [mul_assoc] at ih ⊢
    rw [Finset.sum_choose_succ_mul fun i j ↦ D^[j] a * D^[i] b, ← Finset.sum_add_distrib,
      Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Nat.succ_sub (Finset.mem_range_succ_iff.1 hi), Function.iterate_succ_apply',
      -Function.iterate_succ]
    ring

/-! ### Wronskians -/

/-- The Wronskian `det (Dʲ φᵢ)` of the elements `φ i`, formed with the iterates of one derivation.
(`Derivation.wronskian` is formed with the first derivatives along several derivations.) -/
def iterateWronskian (D : Derivation R A A) (φ : Fin n → A) : A :=
  (Matrix.of fun j : Fin n ↦ fun i ↦ D^[j] (φ i)).det

/-- Multiplying `n` elements by `g` multiplies their Wronskian by `g ^ n`. -/
theorem iterateWronskian_mul (g : A) (φ : Fin n → A) :
    D.iterateWronskian (fun i ↦ g * φ i) = g ^ n * D.iterateWronskian φ := by
  -- By Leibniz's rule the rows change by a triangular matrix with `g` on the diagonal.
  let L : Matrix (Fin n) (Fin n) A := .of fun j l ↦ (j : ℕ).choose l * D^[j - l] g
  have triangular : L.BlockTriangular OrderDual.toDual := fun j l (lt : (j : ℕ) < l) ↦ by
    simp [L, Nat.choose_eq_zero_of_lt lt]
  have leibniz : (.of fun j i ↦ D^[j] (g * φ i)) =
      L * .of fun j i ↦ D^[j] (φ i) := by
    ext j i
    calc D^[j] (g * φ i)
        = ∑ l ∈ Finset.range n, (j : ℕ).choose l * D^[j - l] g * D^[l] (φ i) := by
          rw [iterate_apply_mul]
          exact Finset.sum_subset (by grind) fun l _ hl ↦ by
            simp [Nat.choose_eq_zero_of_lt (show j < l by grind)]
      _ = _ := Finset.sum_range _
  rw [iterateWronskian, leibniz, Matrix.det_mul, Matrix.det_of_isLowerTriangular L triangular]
  simp [L, iterateWronskian]

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {D : Derivation k E E}

/-- If `φ₀ ≠ 0`, the Wronskian of `φ₀, …, φₙ` is `φ₀ ^ (n + 1)` times the Wronskian of the `n`
derivatives `D (φ₁ / φ₀), …, D (φₙ / φ₀)`. -/
theorem iterateWronskian_succ {φ : Fin (n + 1) → E} (ne : φ 0 ≠ 0) :
    D.iterateWronskian φ =
      φ 0 ^ (n + 1) * D.iterateWronskian fun i : Fin n ↦ D (φ i.succ / φ 0) := by
  calc _ = φ 0 ^ (n + 1) * D.iterateWronskian fun i ↦ φ i / φ 0 := by
        simp only [← iterateWronskian_mul, mul_div_cancel₀ _ ne]
    _ = _ := by
        -- The first column is `(1, 0, …, 0)`.
        rw [iterateWronskian, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        simp [iterateWronskian, ne, Matrix.submatrix]

/-- A family is linearly independent if and only if it is so without its member `φ b`, and `φ b` is
not in the span of the others. -/
theorem _root_.linearIndependent_iff_succAbove {φ : Fin (n + 1) → E} (b : Fin (n + 1)) :
    LinearIndependent k φ ↔ LinearIndependent k (φ <| b.succAbove ·) ∧
      φ b ∉ Submodule.span k (Set.range (φ <| b.succAbove ·)) :=
  (linearIndependent_equiv (finSuccEquiv' b).symm).symm.trans linearIndependent_option

/-- If `φ₀, …, φₙ` are linearly independent over the field of constants `k`, then so are the
derivatives `D (φᵢ / φ_b)` for `i ≠ b`. -/
theorem linearIndependent_apply_div (hker : ∀ z, D z = 0 → z ∈ (algebraMap k E).range)
    {φ : Fin (n + 1) → E} (hφ : LinearIndependent k φ) (b : Fin (n + 1)) :
    LinearIndependent k fun i ↦ D (φ (b.succAbove i) / φ b) := by
  -- The map `u ↦ D (u / φ b)` vanishes only on the multiples of `φ b`.
  obtain ⟨others, notMem⟩ := (linearIndependent_iff_succAbove b).1 hφ
  simp only [div_eq_mul_inv]
  refine others.map (f := D.toLinearMap ∘ₗ .mulRight k (φ b)⁻¹)
    ((Submodule.disjoint_span_singleton_of_notMem notMem).mono_right fun u zero ↦ ?_)
  obtain ⟨c, hc⟩ := hker _ zero
  exact Submodule.mem_span_singleton.2 ⟨c, by simp [Algebra.smul_def, hc, hφ.ne_zero b]⟩

/-- **The Wronskian criterion**, main direction: elements that are linearly independent over the
field of constants `k` have a nonzero Wronskian. -/
theorem iterateWronskian_ne_zero (hker : ∀ z, D z = 0 → z ∈ (algebraMap k E).range)
    {φ : Fin n → E} (hφ : LinearIndependent k φ) : D.iterateWronskian φ ≠ 0 := by
  induction n with
  | zero => simp [iterateWronskian]
  | succ n ih =>
    -- The Wronskian is a power of `φ 0` times that of the `n` derivatives of the `φ i / φ 0`.
    rw [iterateWronskian_succ (hφ.ne_zero 0)]
    exact mul_ne_zero (pow_ne_zero _ (hφ.ne_zero 0)) (ih (linearIndependent_apply_div hker hφ 0))

end Derivation
