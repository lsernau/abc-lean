import Lib.LinearAlgebra.Nilpotent.Basic
import Lib.LinearAlgebra.Spectrum.Diagonalizable

/-!
# The weights of a module over `𝔰𝔩₂`

This file proves that the weights of a representation of `𝔰𝔩₂` are integers if the raising operator
is nilpotent, which classically it is in finite dimension. Let `E`, `F` and `H` be endomorphisms of
a vector space in characteristic zero with `[E, F] = H` and `[H, E] = 2 E`; the third relation
`[H, F] = -2 F` is not needed.

If `E ^ (d + 1) = 0`, then `H` is diagonalisable with integer eigenvalues between `-d` and `d`. More
precisely, its eigenvalues on the kernel of `E ^ m` are at least `1 - m`
(`Module.End.mem_iSup_eigenspace_of_pow_apply_eq_zero`). The proof shows that `H` acts by `i` on the
`i`-th graded piece of the weight filtration of `E`.
The result is used for Jacobson–Morozov gradings in `Lib.Lie.Nilpotent.Neutral`.

Reference: Bourbaki, Lie Groups and Lie Algebras, Chapters 7–9; Humphreys, Introduction to Lie
Algebras and Representation Theory, 1972 (modules over sl2).
-/

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {E F H : End K V}
  {m d : ℕ} {v : V}

open Polynomial in
/-- Let `H - j` map `A j` into `A (j + 1)` for all `j`, and let `A j = 0` for `j > d`. Then `A i`
lies in the sum of the eigenspaces of `H` for the integers between `i` and `d`. -/
theorem le_iSup_eigenspace_of_filtration [CharZero K] {A : ℤ → Submodule K V}
    (acts : ∀ j, A j ≤ (A (j + 1)).comap (H - (j : K) • 1))
    (bot : ∀ j > (d : ℤ), A j ≤ ⊥) (i : ℤ) : A i ≤ ⨆ j ∈ Set.Icc i d, H.eigenspace j := by
  -- Such a sum of eigenspaces is the kernel of the product of the `H - j`.
  have ker (i : ℤ) : ⨆ j ∈ Set.Icc i d, H.eigenspace j =
      (aeval H (∏ j ∈ Finset.Icc i d, (X - C (j : K)))).ker := by
    simp only [H.ker_aeval_prod_X_sub_C Int.cast_injective, Set.mem_Icc, Finset.mem_Icc]
  -- Descending induction on `i`, which adds the factor `H - i`.
  induction i using Int.inductionOn' (b := d + 1) with
  | zero | succ => exact (bot _ (by omega)).trans bot_le
  | pred i small ih =>
    rw [← sub_add_cancel i 1, ker] at ih
    intro x hx
    rw [ker, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.prod_insert (by simp),
      mul_comm, map_mul]
    simpa [-map_intCast, -Int.cast_sub] using ih (acts _ hx)

variable (hEF : ⁅E, F⁆ = H) (hHE : ⁅H, E⁆ = (2 : K) • E)
include hHE

/-- If `[H, E] = 2 E`, then `H E ^ m = E ^ m (H + 2 m)`. -/
theorem mul_pow_of_lie_eq (m : ℕ) : H * E ^ m = E ^ m * (H + (2 * m : K) • 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc, eq_add_of_sub_eq hHE, add_mul, mul_assoc, ih]
    simp [mul_add, mul_assoc]
    module

include hEF

/-- If `[E, F] = H` and `[H, E] = 2 E`, then
`E ^ (m + 1) F = F E ^ (m + 1) + (m + 1) E ^ m (H + m)`. -/
theorem pow_succ_mul_of_lie_eq (m : ℕ) :
    E ^ (m + 1) * F = F * E ^ (m + 1) + (m + 1 : K) • E ^ m * (H + (m : K) • 1) := by
  induction m with
  | zero => simp [← hEF, Ring.lie_def]
  | succ m ih =>
    rw [pow_succ E (m + 1), mul_assoc, eq_add_of_sub_eq hEF, mul_add, ← mul_assoc, ih]
    simp [mul_add, add_mul, mul_assoc, eq_add_of_sub_eq hHE, pow_succ]
    module

variable [CharZero K]

/-- Let `[E, F] = H` and `[H, E] = 2 E`. If `E ^ (m + 1) v = 0`, then `(H + m) v = w + E u` for some
vectors with `E ^ m w = 0` and `E ^ (m + 2) u = 0`. This is the induction step that shows the
eigenvalues of `H` to be integers. -/
theorem exists_apply_add_smul_eq_ker_add_range (zero : (E ^ (m + 1)) v = 0) :
    ∃ w u, (E ^ m) w = 0 ∧ (E ^ (m + 2)) u = 0 ∧ H v + (m : K) • v = w + E u := by
  -- By the formula for `[E ^ (m + 1), F]`, the vector `u = F v / (m + 1)` will do.
  let x := H v + (m : K) • v
  let u := (m + 1 : K)⁻¹ • F v
  have killed : (E ^ (m + 1)) x = 0 := by
    simpa [x, zero] using congr($(mul_pow_of_lie_eq hHE (m + 1)) v).symm
  have agree : (E ^ (m + 1)) u = (E ^ m) x := by
    rw [map_smul, inv_smul_eq_iff₀ (Nat.cast_add_one_ne_zero m)]
    simpa [x, zero] using congr($(pow_succ_mul_of_lie_eq hEF hHE m) v)
  refine ⟨x - E u, u, by simp [← agree, pow_succ], ?_, (sub_add_cancel _ _).symm⟩
  rw [pow_succ', mul_apply_eq_comp, agree, ← mul_apply_eq_comp, ← pow_succ', killed]

open Submodule in
/-- **The weights of a module over `𝔰𝔩₂`.** Let `[E, F] = H`, `[H, E] = 2 E` and `E ^ (d + 1) = 0`.
If `E ^ m v = 0`, then `v` is a sum of eigenvectors of `H` for integers between `1 - m` and `d`. -/
theorem mem_iSup_eigenspace_of_pow_apply_eq_zero (nilpotent : E ^ (d + 1) = 0)
    (zero : (E ^ m) v = 0) : v ∈ ⨆ j ∈ Set.Icc (1 - m : ℤ) d, H.eigenspace j := by
  -- Take the weight filtration of `E`: the step `A i` is spanned by the vectors `E ^ a v` with
  -- `E ^ m v = 0` and `i = 1 - m + 2 a`.
  let A (i : ℤ) := span K
    {x | ∃ (a m : ℕ) (v : V), (E ^ m) v = 0 ∧ i = 1 - m + 2 * a ∧ (E ^ a) v = x}
  refine le_iSup_eigenspace_of_filtration (A := A) (fun i ↦ span_le.2 ?acts)
    (fun i lt ↦ span_le.2 ?bot) _ (subset_span ⟨0, m, v, zero, by simp, rfl⟩)
  case acts =>
    -- The map `H - i` takes a generator of `A i` to a sum of two generators of `A (i + 1)`.
    rintro _ ⟨a, _ | m, v, zero, weight, rfl⟩
    · simp_all
    obtain ⟨w, u, hw, hu, eq⟩ := exists_apply_add_smul_eq_ker_add_range hEF hHE zero
    have split : H ((E ^ a) v) - (i : K) • (E ^ a) v = (E ^ a) w + (E ^ (a + 1)) u := by
      rw [pow_succ, mul_apply_eq_comp, ← map_add, ← eq, ← mul_apply_eq_comp, mul_pow_of_lie_eq hHE]
      simp [weight]
      module
    change H _ - (i : K) • _ ∈ A (i + 1)
    exact split ▸ add_mem (subset_span ⟨a, m, w, hw, by omega, rfl⟩)
      (subset_span ⟨a + 1, m + 2, u, hu, by omega, rfl⟩)
  case bot =>
    -- If `i > d`, then `m ≤ a` or `a > d`.
    rintro _ ⟨a, m, v, zero, weight, rfl⟩
    obtain large | small := le_or_gt m a
    · exact pow_map_zero_of_le large zero
    · simp [pow_eq_zero_of_le (by omega : d + 1 ≤ a) nilpotent]

end Module.End
