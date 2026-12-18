import Mathlib

/-!
# Reduced bases of lattices

A lattice is here an abelian group with a real symmetric bilinear form `B` that is at least some
`ε > 0` at the nonzero elements. A *Voronoi vector* is an element `v` with `|B(v, z)| ≤ B(z, z)` for
all `z`, so that no lattice point is nearer to `v / 2` than `0` is; a shortest vector is an example.

A finitely generated lattice of rank `n` has a basis `b` with `B(b i, z) ≤ n B(z, z)` for all `z`
(`LinearMap.exists_basis_apply_le`). The proof is the induction of Hermite, Korkine and Zolotarev:
project to the orthogonal complement of a Voronoi vector, and lift a basis of the projected lattice
to vectors as short as possible. The theorem is applied to positive definite quadratic forms
(`Lib.GeometryOfNumbers.Reduction`).
-/

open Module Submodule

open Matrix in
/-- The bilinear form on `ℤ ^ n` of a real matrix is the restriction of its form on `ℝ ^ n`. -/
theorem Matrix.toLinearMap₂'_int_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (x y : ι → ℤ) : Q.toLinearMap₂' ℤ x y = (↑) ∘ x ⬝ᵥ Q *ᵥ (↑) ∘ y := by
  simp [toLinearMap₂'_apply, dotProduct, mulVec, Finset.mul_sum, mul_comm (Q _ _)]

namespace LinearMap

variable {A : Type*} [AddCommGroup A] (B : A →ₗ[ℤ] A →ₗ[ℤ] ℝ) (symm : ∀ a b, B a b = B b a)
  {ε : ℝ} (pos : 0 < ε) (long : ∀ a ≠ 0, ε ≤ B a a)
include symm pos long

/-- If the symmetric form `B` is at least `ε > 0` at the nonzero elements of a nontrivial group,
then some `v ≠ 0` has `|B(v, z)| ≤ B(z, z)` for all `z`. -/
theorem exists_ne_zero_abs_apply_le [Nontrivial A] : ∃ v ≠ 0, ∀ z, |B v z| ≤ B z z := by
  -- Take `v` shortest up to `ε`. It is not a sum of two vectors whose values add up to less.
  let values := (fun a ↦ B a a) '' {0}ᶜ
  obtain ⟨_, ⟨v, ne, rfl⟩, short⟩ : ∃ b ∈ values, b < sInf values + ε :=
    Real.lt_sInf_add_pos (.image _ (Set.nonempty_compl.2 (by simp))) pos
  have le (z) : B v z ≤ B z z := le_of_not_gt fun lt ↦ by
    have z_long : sInf values ≤ B z z :=
      csInf_le ⟨ε, Set.forall_mem_image.2 long⟩ ⟨z, by grind, rfl⟩
    have rest_long : ε ≤ B (v - z) (v - z) := long _ (by grind)
    simp only [map_sub, LinearMap.sub_apply, symm z v] at rest_long
    linarith
  exact ⟨v, ne, fun z ↦ abs_le'.2 ⟨le z, by simpa using le (-z)⟩⟩

omit symm in
/-- A group with a bilinear form that is at least `ε > 0` at the nonzero elements is
torsion-free. -/
theorem isTorsionFree_of_le_apply_self : IsTorsionFree ℤ A := by
  -- The map `a ↦ B(a, ·)` embeds `A` in a real vector space.
  have injective : Function.Injective B := (injective_iff_map_eq_zero B).2 fun a eq ↦ by
    by_contra ne
    have positive : 0 < B a a := pos.trans_le (long a ne)
    simp [eq] at positive
  exact injective.moduleIsTorsionFree B B.map_smul

/-- **Existence of reduced bases** (Hermite, Korkine and Zolotarev). Let a finitely generated
abelian group of rank `n` have a real symmetric bilinear form `B` that is at least `ε > 0` at the
nonzero elements. Then it has a basis `b` such that `B(b i, z) ≤ n B(z, z)` for all `z`. -/
theorem exists_basis_apply_le [Module.Finite ℤ A] {n : ℕ} (rank : finrank ℤ A = n) :
    ∃ b : Basis (Fin n) ℤ A, ∀ i z, B (b i) z ≤ n * B z z := by
  induction n generalizing A ε with have := B.isTorsionFree_of_le_apply_self pos long
  | zero => exact ⟨finBasisOfFinrankEq ℤ A rank, nofun⟩
  | succ n ih =>
  -- Divide by a Voronoi vector `v ≠ 0`. The quotient has the form `P` of the projections orthogonal
  -- to `v`; here `s a` is the coefficient of `a` along `v`.
  have := nontrivial_of_finrank_eq_succ rank
  obtain ⟨v, ne, voronoi⟩ := B.exists_ne_zero_abs_apply_le symm pos long
  have v_pos : 0 < B v v := pos.trans_le (long v ne)
  let π := (ℤ ∙ v).mkQ
  let s (a) := B v a / B v v
  let projected := B - (B v).smulRight ((B v v)⁻¹ • B v)
  let P := projected.liftQ₂ (ℤ ∙ v) (ℤ ∙ v) (by simp [projected, v_pos.ne'])
    (by simp [projected, LinearMap.ext_iff, symm _ v, v_pos.ne'])
  have P_eq (a z) : P (π a) (π z) = B a z - s a * B v z := by simp [P, projected, π, s, field]
  -- Each class has a representative with `|s| ≤ 1 / 2`. There `B` exceeds `P` by little.
  have lift (c) : ∃ a, π a = c ∧ |s a| ≤ 1 / 2 := by
    obtain ⟨a, rfl⟩ := mkQ_surjective _ c
    refine ⟨a - round (s a) • v, (Submodule.Quotient.eq _).2 (by simp [smul_mem]), ?_⟩
    simpa [s, sub_div, v_pos.ne'] using abs_sub_round (s a)
  choose lift lift_eq s_le using lift
  have le_P (c z) : B (lift c) z ≤ P c (π z) + 1 / 2 * B z z := by
    have half : s (lift c) * B v z ≤ 1 / 2 * B z z := by
      grw [le_abs_self (_ * _), abs_mul, s_le, voronoi]
    linarith [lift_eq c ▸ P_eq (lift c) z]
  have P_long (c) (ne : c ≠ 0) : ε / 2 ≤ P c c := by
    grind [le_P c (lift c), long _ (ne_zero_of_map ((lift_eq c).trans_ne ne))]
  have P_symm (c d) : P c d = P d c := by
    rw [← lift_eq c, ← lift_eq d, P_eq, P_eq, symm]
    ring
  have line : finrank ℤ (ℤ ∙ v) = 1 := by
    simp [← (LinearEquiv.toSpanNonzeroSingleton ℤ A v ne).finrank_eq]
  obtain ⟨b, reduced⟩ :=
    ih P P_symm (half_pos pos) P_long (by linarith [(ℤ ∙ v).finrank_quotient_add_finrank])
  -- Add `v` to the lifts of a reduced basis `b` of the quotient.
  have spans : ⊤ ≤ span ℤ (.range (Matrix.vecCons v (lift ∘ b))) := by
    rw [Matrix.range_cons, span_union, top_le_iff, ← map_mkQ_eq_top, map_span, ← Set.range_comp]
    simp [Function.comp_def, π, lift_eq, -mkQ_apply]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ spans (by simp [rank]), fun i z ↦ ?_⟩
  have nonneg : 0 ≤ B z z := (abs_nonneg _).trans (voronoi z)
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  cases i using Fin.cases with
  | zero => exact (le_of_abs_le (voronoi z)).trans (le_mul_of_one_le_left nonneg (by simp))
  | succ i =>
    have shorter : P (π z) (π z) ≤ B z z := by
      rw [P_eq, sub_le_self_iff, div_mul_eq_mul_div, ← sq]
      positivity
    calc B (lift (b i)) z ≤ n * B z z + 1 / 2 * B z z := by grw [le_P, reduced, shorter]
      _ ≤ (n + 1 : ℕ) * B z z := by grind

end LinearMap
