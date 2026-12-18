import Lib.LinearAlgebra.Determinant.BestBasis
import Lib.GeometryOfNumbers.ReducedBasis
import Lib.NumberField.Approximation.Covering

/-!
# Small integral bases

This file finds a small basis of the ring of integers of a number field `K` of degree `d`. The house
of a number is the largest absolute value of its conjugates. Some integral basis has members of
house at most `2 d ^ 2 exp (logDegreeRootDiscr K)` (`exists_integral_basis_house_le`): the members
of a reduced basis of a lattice are not much longer than its covering radius. A comparison of
discriminants shows that integers of small house have small coordinates in such a basis
(`abs_repr_le_of_house_le`). This serves the extension of scalars of a Lie algebra.
-/

open Module Matrix Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

local notation "d" => finrank ℚ K

variable (K) in
/-- A number field of degree `d` has an integral basis of house at most
`2 d ^ 2 exp (logDegreeRootDiscr K)`. -/
theorem exists_integral_basis_house_le : ∃ ω : Basis (Fin d) ℤ (𝓞 K),
    ∀ i, house (ω i : K) ≤ 2 * d * (d * exp (logDegreeRootDiscr K)) := by
  -- The vectors `c x` of conjugates form a lattice in a Euclidean space. Take a reduced basis `ω`.
  let c : 𝓞 K →ₗ[ℤ] EuclideanSpace ℂ (K →+* ℂ) := (WithLp.linearEquiv 2 ℤ _).symm.toLinearMap ∘ₗ
    ((canonicalEmbedding K).comp (algebraMap _ K)).toIntAlgHom.toLinearMap
  have house_le (x : 𝓞 K) : house (x : K) ≤ ‖c x‖ :=
    house_le_iff_forall_embedding.2 (PiLp.norm_apply_le (c x))
  have long (x) (ne : x ≠ 0) : 1 ≤ inner ℝ (c x) (c x) := by
    simpa using (one_le_house_of_isIntegral x.isIntegral_coe (by simpa)).trans (house_le x)
  obtain ⟨ω, reduced : ∀ i z, inner ℝ (c (ω i)) (c z) ≤ d * inner ℝ (c z) (c z)⟩ :=
    (((innerₗ _).restrictScalars₁₂ ℤ ℤ).compl₁₂ c c).exists_basis_apply_le
      (fun x y ↦ real_inner_comm (c y) (c x)) one_pos long (RingOfIntegers.rank K)
  -- Being reduced means that no lattice point `z` is nearer to `a = ω i / (2 d)` than zero is. Take
  -- an integer `z` whose conjugates are within `r` of those of `a`.
  refine ⟨ω, fun i ↦ (house_le _).trans ?_⟩
  set r := exp (logDegreeRootDiscr K)
  have one_le : (1 : ℝ) ≤ d := mod_cast finrank_pos
  let a := (2 * d : ℝ)⁻¹ • c (ω i)
  obtain ⟨z, near : ∀ φ, ‖(a - c z) φ‖ ≤ r⟩ :=
    exists_integer_norm_sub_le (x := a) (by simp [a, c, map_ofNat])
  rw [← inv_mul_le_iff₀ (by positivity), ← norm_smul_of_nonneg (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖a‖ ^ 2 ≤ ‖a - c z‖ ^ 2 := by
        grw [norm_sub_sq_real, real_inner_smul_left, reduced]
        simp [field]
    _ ≤ d * r ^ 2 := by
        grw [EuclideanSpace.norm_sq_eq, near]
        simp [Embeddings.card]
    _ ≤ (d * r) ^ 2 := by grw [mul_pow, ← le_self_pow₀ one_le two_ne_zero]

/-- If `x` and the members of an integral basis have house at most `H`, then the coordinates of
`x` are at most `(d H) ^ d`. -/
theorem abs_repr_le_of_house_le {ω : Basis (Fin d) ℤ (𝓞 K)} {x : 𝓞 K} {H : ℝ}
    (basis_le : ∀ i, house (ω i : K) ≤ H) (le : house (x : K) ≤ H) (i) :
    |(ω.repr x i : ℝ)| ≤ (d * H) ^ d := by
  -- Put `x` in the place of `ω i`. The new family has the coordinate as its determinant.
  refine abs_le_of_sq_le_sq ?_ (by positivity [(house_nonneg _).trans le])
  let v := Function.update ω i x
  have det_eq : ω.det v = ω.repr x i := by simp [v, ω.det_update, ω.det_self]
  have house_le (j) : house (v j : K) ≤ H := by grind
  calc ω.repr x i ^ 2 ≤ ω.det v ^ 2 * |(discr K : ℝ)| := by
        grw [det_eq, ← Int.cast_abs, ← Int.one_le_abs (discr_ne_zero K)]
        simp
    _ ≤ ((d * H) ^ d) ^ 2 := (det_sq_mul_abs_discr_le ω house_le).trans_eq (pow_mul' ..)

end NumberField
