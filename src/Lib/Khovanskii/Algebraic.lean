import Lib.Khovanskii.FewZeros

/-!
# Khovanskii chains of algebraic functions

A Khovanskii chain is a family of real functions on a finite-dimensional space `E`, with derivatives
polynomial in the family, in which systems of degree `d` have a number of regular solutions
polynomial in `d` (`IsKhovanskiiChain`). Let the polynomials of degree `d` in a family `𝒢` span only
`O(d ^ dim E)` dimensions, and let the coordinates of `E` and the derivatives of the members be
rational in `𝒢`. Then `𝒢` is a Khovanskii chain once the denominators are inverted
(`isKhovanskiiChain_adjoin_inverse_of_rank_le`). The denominators are collected in one polynomial
`r` whose values are units of a finite-dimensional algebra; by Cramer's rule its norm clears them.
The result serves the point counting in `New.Shimura.ZilberPink.Counting`.

Reference: Khovanskii, Fewnomials, 1991, Chapter III; for the bound, Gabrielov, Vorobjov, Complexity
of computations with Pfaffian and Noetherian functions, 2004, Theorem 3.1.
-/

open Set Function Module

namespace Khovanskii

variable {E 𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {𝒢 : FunctionFamily E} {α : ℕ} {r φ : E → 𝔸} (inverse : ∀ x, r x * φ x = 1)
include inverse

/-- Let `r` be a polynomial of degree at most `α` in `𝒢`, with values in an algebra of dimension
`m`. The polynomials of degree `d` in `𝒢` and `φ = r⁻¹` have at most the dimension of those of
degree `d (m α + 1)` in `𝒢`, as the norm of `r` is a denominator of `φ`. -/
theorem rank_polySpace_adjoin_inverse_le (hr : IsPolyIn 𝒢 α r) (d : ℕ) :
    Module.rank ℝ (polySpace ℝ (adjoin 𝒢 φ) d) ≤
      Module.rank ℝ (polySpace ℝ 𝒢 (d * (finrank ℝ 𝔸 * α + 1))) := by
  -- Let `M a` be the matrix of the multiplication by `a`, and `Δ = det (M r)`. By Cramer's rule
  -- `M (Δ φ)` is the adjugate of `M r`, so `Δ φ` is polynomial.
  let b := finBasis ℝ 𝔸
  let M := Algebra.leftMulMatrix b
  have hM : IsPolyIn 𝒢 α fun x => M (r x) := hr.map M.toLinearMap
  have unit (x) : M (r x) * M (φ x) = 1 := by rw [← map_mul, inverse, map_one]
  let Δ (x) := (M (r x)).det
  have det : IsPolyIn 𝒢 (finrank ℝ 𝔸 * α) Δ := hM.det
  have ne (x) : Δ x ≠ 0 := Matrix.det_ne_zero_of_right_inverse (unit x)
  have cramer (x) : (M (r x)).adjugate = M (Δ x • φ x) :=
    calc _ = (M (r x)).adjugate * M (r x) * M (φ x) := by rw [mul_assoc, unit, mul_one]
      _ = _ := by simp [Δ, Matrix.adjugate_mul]
  have numerator : IsPolyIn 𝒢 (finrank ℝ 𝔸 * α) fun x => Δ x • φ x :=
    .of_map (l := M.toLinearMap) (Algebra.leftMulMatrix_injective b) (hM.adjugate.congr cramer)
  -- Let `𝒱 w` hold the quotients by `Δ ^ w` of the polynomials of degree `w * e` in `𝒢`. These
  -- spaces are graded, and each generator of weight `w` lies in `𝒱 w`.
  let e := finrank ℝ 𝔸 * α + 1
  let 𝒱 (w) := (polySpace ℝ 𝒢 (w * e)).map (.mulLeft ℝ (Δ⁻¹ ^ w))
  have : SetLike.GradedMonoid 𝒱 :=
    { one_mem := ⟨1, .const 1, by simp⟩
      mul_mem := by
        rintro i j _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u * v, add_mul i j e ▸ hu.mul hv, by simp [pow_add, mul_assoc, mul_left_comm]⟩ }
  have one : 1 ∈ 𝒱 1 := ⟨Δ, det.mono (by omega), by simp [funext_iff, ne]⟩
  have members : ∀ g ∈ adjoin 𝒢 φ, g.2 ∈ 𝒱 g.1 := by
    rintro g (hg | ⟨l, rfl⟩)
    · -- A member `g` of `𝒢` has the numerator `Δ ^ w * g`.
      exact ⟨_, (det.pow g.1).mul (.of_mem hg), by simp [funext_iff, ne]⟩
    · -- A coordinate `l ∘ φ` has the numerator `l (Δ φ)`.
      exact ⟨_, (numerator.map l).mono (by simp [e]), by simp [funext_iff, ne]⟩
  grw [rank_polySpace_le one members, rank_map_le]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Chains of algebraic functions.** Let the polynomials of degree at most `d` in the members of
`𝒢` have dimension at most `σ s (d + 1) ^ dim E`. Let `r` be one of degree at most `σ s`, with
values in `𝔸` and inverse `φ`. Let the point of `E` be a polynomial of degree at most `σ s` in `𝒢`
and `φ`, and the derivative of a member of weight `w` one of degree at most `w + σ s` in `𝒢`, `φ`
and the linear forms. If `dim E + dim 𝔸 ≤ σ.dim s`, for the growth scale `σ`, then `𝒢` with `φ` is
a Khovanskii chain of degree `σ (s + 10)` and format `9` (see `IsKhovanskiiChain`). -/
theorem isKhovanskiiChain_adjoin_inverse_of_rank_le {σ : GrowthScale} {s : ℕ}
    (rank_le : ∀ d, Module.rank ℝ (polySpace ℝ 𝒢 d) ≤ (σ s * (d + 1) ^ finrank ℝ E : ℕ))
    (hr : IsPolyIn 𝒢 (σ s) r) (point : IsPolyIn (adjoin 𝒢 φ) (σ s) id)
    (members : ∀ g ∈ 𝒢, HasPolyDeriv (adjoin 𝒢 φ) (g.1 + σ s) g.2)
    (dim : finrank ℝ E + finrank ℝ 𝔸 ≤ σ.dim s) :
    IsKhovanskiiChain (adjoin 𝒢 φ) (σ (s + 10)) 9 := by
  -- The family is a Noetherian chain, and its Hilbert function is `O(d ^ dim E)`: express the
  -- linear forms by `𝒢` and `φ`, and clear the denominator.
  have dr : HasPolyDeriv (adjoin 𝒢 φ) (σ s + σ s) r :=
    (hr.mono_left (subset_adjoin id)).hasPolyDeriv members (subset_adjoin φ)
  have chain : IsNoetherianChain (adjoin 𝒢 φ) (σ (s + 10)) :=
    forall_mem_adjoin (fun g hg => (members g hg).mono (by small))
      ((dr.inverse inverse).mono (by small))
  have linear (d) :
      polySpace ℝ (adjoin (adjoin 𝒢 φ) id) d ≤ polySpace ℝ (adjoin 𝒢 φ) (σ s * d) := by
    refine fun f hf => hf.comp ?_
    rintro g (hg | ⟨l, rfl⟩)
    · exact (IsPolyIn.of_mem hg).mono (Nat.le_mul_of_pos_left _ (σ.one_le s))
    · simpa using point.map l
  let a := σ s * (finrank ℝ 𝔸 * σ s + 1)
  -- The new constant is within ten levels of `s`.
  have factor : σ s * (a + 1) ^ finrank ℝ E ≤ σ (s + 10) := by
    unfold a
    small
  have hilbert (d) := calc Module.rank ℝ (polySpace ℝ (adjoin (adjoin 𝒢 φ) id) d)
    _ ≤ Module.rank ℝ (polySpace ℝ (adjoin 𝒢 φ) (σ s * d)) := Submodule.rank_mono (linear d)
    _ ≤ Module.rank ℝ (polySpace ℝ 𝒢 (a * d)) := by
      grw [rank_polySpace_adjoin_inverse_le inverse hr, mul_right_comm]
    _ ≤ (σ s * (a * d + 1) ^ finrank ℝ E : ℕ) := rank_le _
    _ ≤ (σ s * (a + 1) ^ finrank ℝ E * (d + 1) ^ finrank ℝ E : ℕ) := by
      grw [Nat.mul_add_one_pow_le, mul_assoc]
    _ ≤ (σ (s + 10) * (d + 1) ^ finrank ℝ E : ℕ) := by grw [factor]
  exact isKhovanskiiChain_of_rank_le chain hilbert

end Khovanskii
