import Lib.Complex.Multivalued.Liouville
import Lib.Complex.Variety.Generic
import Lib.Elimination.Ideal.Cramer
import Lib.Elimination.Variety.Noether
import Lib.Elimination.Tactic

/-!
# Siegel's lemma for rational functions

This file solves in integers a system of linear equations whose coefficients lie in `ℚ(y)`, where
`y` is a tuple of `n` algebraically independent complex numbers. The *conjugates* of `y` are its
images under the automorphisms of `ℂ`. An integer polynomial has *size* `g` if its degree is at most
`g` and its `ℓ¹`-norm at most `2 ^ g`; sizes are terms `σ s` of a fast growing sequence
(`GrowthScale`).

The conjugates are dense in `ℂⁿ`, so by Liouville's theorem a rational function that is
`O((1 + ‖ξ‖) ^ D)` at the conjugates `ξ` is a polynomial of degree at most `D`
(`AlgebraicIndependent.exists_totalDegree_le_mul_eq_of_isBigO`). An equation whose
coefficients have this growth therefore imposes at most `(D + 1) ^ n` conditions on constant
unknowns, whatever their sizes. With more unknowns than conditions there is a nonzero integer
solution, which Cramer's rule bounds in terms of the sizes
(`AlgebraicIndependent.exists_small_int_relation`). This gives the auxiliary function in
`New.Shimura.GaloisOrbit.Families.VanishingFunction`.

Reference: Siegel's lemma, 1929; Liouville's theorem.
-/

open MvPolynomial Module Size
open Set (range mem_range_self)

variable {ι μ κ : Type} {σ : GrowthScale} {s D : ℕ}

variable [Fintype ι] {y : ι → ℂ} (hy : AlgebraicIndependent ℚ y)
include hy

/-- **Liouville's theorem** at the conjugates of an algebraically independent tuple `y`. Let `P` and
`Q ≠ 0` be complex polynomials with `P ξ = O((1 + ‖ξ‖) ^ D |Q ξ|)` on the images `ξ` of `y` under
the automorphisms of `ℂ`. Then `P / Q` is a polynomial of total degree at most `D`. -/
theorem AlgebraicIndependent.exists_totalDegree_le_mul_eq_of_isBigO {P Q : MvPolynomial ι ℂ}
    (ne : Q ≠ 0) (growth : (fun τ : Gal(ℂ/ℚ) ↦ eval (τ ∘ y) P) =O[⊤]
      fun τ ↦ (1 + ‖τ ∘ y‖) ^ D * ‖eval (τ ∘ y) Q‖) :
    ∃ G, G.totalDegree ≤ D ∧ G * Q = P := by
  -- The conjugates are dense, so the bound holds everywhere.
  obtain ⟨K, le⟩ := Asymptotics.isBigO_top.1 growth
  have dense : DenseRange fun τ : Gal(ℂ/ℚ) ↦ τ ∘ y :=
    fun ξ ↦ (hy.specializesOver ξ).mem_closure_conjugates
  have everywhere : ∀ ξ, ‖eval ξ P‖ ≤ K * ‖(1 + ‖ξ‖) ^ D * ‖eval ξ Q‖‖ :=
    have := Q.continuous_eval
    isClosed_property dense (isClosed_le P.continuous_eval.norm (by fun_prop)) le
  -- The quotient is a single valued function `f` on the universal covering `p` of the set `Q ≠ 0`.
  obtain ⟨p, rfl⟩ := exists_universalCover ne
  have off := p.eval_discr_ne_zero
  let f (x) := eval (p x) P / eval (p x) p.discr
  have bound : f =O[⊤] fun x ↦ (1 + ‖p x‖) ^ D := Asymptotics.isBigO_top.2
    ⟨K, fun x ↦ by simpa [f, div_le_iff₀, off, mul_assoc] using everywhere (p x)⟩
  have holomorphic : p.Holomorphic f :=
    fun x ↦ (p.holomorphic_aeval P x).div (p.holomorphic_aeval _ x) (by simp [off])
  obtain ⟨G, degree, quotient : ∀ x, f x = eval (p x) G⟩ :=
    p.exists_eq_eval holomorphic bound (by simp [f])
  -- Where `Q` vanishes, so does `P`.
  refine ⟨G, degree, MvPolynomial.funext fun ξ ↦ ?_⟩
  obtain zero | ne := eq_or_ne (eval ξ p.discr) 0
  · simpa [zero, eq_comm] using everywhere ξ
  · obtain ⟨x, rfl⟩ := p.range_eq.ge ne
    simp [← quotient, f, off]

/-- **Siegel's lemma for rational functions.** Consider the equations `∑ m, z m * c m j = 0`, for
`j : κ`, in at most `σ s` unknowns `z m`. Let the `c m j` have a common denominator `β (y)`, with
numerators of size `σ s`. Let a nonzero integer polynomial `α` be such that the conjugates of
`α (y) * c m j` are `O((1 + ‖ξ‖) ^ D)`, where `ξ` is the corresponding conjugate of `y`. If there
are more than `#κ (D + 1) ^ #ι` unknowns, then there is a nonzero integer solution with
`|z m| ≤ 2 ^ σ (s + 2)`. -/
theorem AlgebraicIndependent.exists_small_int_relation [Fintype μ] [Fintype κ] {c : μ → κ → ℂ}
    {α β : MvPolynomial ι ℤ} (hα : α ≠ 0) (hβ : aeval y β ≠ 0)
    (growth : ∀ m j,
      (fun τ : Gal(ℂ/ℚ) ↦ τ (aeval y α * c m j)) =O[⊤] fun τ ↦ (1 + ‖τ ∘ y‖) ^ D)
    (size : ∀ m j, aeval y β * c m j ∈ smallPolyValues (σ s) (range y))
    (card_le : Fintype.card μ ≤ σ s)
    (count : Fintype.card κ * (D + 1) ^ Fintype.card ι < Fintype.card μ) :
    ∃ z : μ → ℤ, z ≠ 0 ∧ (∀ j, ∑ m, z m * c m j = 0) ∧ ∀ m, (z m).natAbs ≤ 2 ^ σ (s + 2) := by
  -- Write `c m j = F m j / β`. By Liouville's theorem the `G m j = α F m j / β` are polynomials of
  -- degree at most `D`.
  choose F bounded hF using fun m j ↦ mem_smallPolyValues_range.1 (size m j)
  let i := MvPolynomial.map (σ := ι) (algebraMap ℤ ℂ)
  have value (τ : Gal(ℂ/ℚ)) (P) : eval (τ ∘ y) (i P) = τ (aeval y P) :=
    (aeval_map_algebraMap ℂ ..).trans ((τ : ℂ →+* ℂ).map_aeval ..).symm
  have i_ne {P} : i P ≠ 0 ↔ P ≠ 0 := map_ne_zero_iff i (map_injective _ Int.cast_injective)
  have quotient (m j) : ∃ G, G.totalDegree ≤ D ∧ G * i β = i α * i (F m j) := by
    refine hy.exists_totalDegree_le_mul_eq_of_isBigO (i_ne.2 (ne_zero_of_map hβ)) ?_
    -- At the conjugate `τ y` the numerator is `τ (α (y) c m j)` times the denominator.
    simpa [value, hF, mul_assoc, mul_comm (aeval y β)] using
      (growth m j).mul (Asymptotics.isBigO_refl (· (aeval y β)) ⊤).norm_right
  choose G degree hG using quotient
  lift G to μ → κ → restrictTotalDegree ι ℂ D using by simpa [mem_restrictTotalDegree]
  -- They have a complex linear relation `x` by counting, which is also one of the `F m j`.
  have dimension : finrank ℂ (κ → restrictTotalDegree ι ℂ D) ≤
      Fintype.card κ * (D + 1) ^ Fintype.card ι := by
    simpa [finrank_pi_fintype] using Nat.mul_le_mul_left _ (finrank_restrictTotalDegree_le ..)
  have dependent : ¬ LinearIndependent ℂ G :=
    fun h ↦ count.not_ge (h.fintype_card_le_finrank.trans dimension)
  obtain ⟨x, low : ∑ m, x m • G m = 0, m₀, x_ne : x m₀ ≠ 0⟩ :=
    Fintype.not_linearIndependent_iff.1 dependent
  let v (m j) := i (F m j)
  have relation : ∑ m, x m • v m = 0 := funext fun j ↦ by
    refine (mul_eq_zero_iff_left (i_ne.2 hα)).1 ?_
    calc i α * (∑ m, x m • v m) j = (∑ m, x m • G m) j * i β := by
          simp [v, Finset.sum_mul, Finset.mul_sum, hG]
      _ = 0 := by rw [low, Pi.zero_apply, Submodule.coe_zero, zero_mul]
  -- The coefficients of the `F m j` are small integers. By Cramer's rule there is a relation `z` in
  -- small integers.
  let monomials := Pi.basis fun _ : κ ↦ basisMonomials ι ℂ
  have small (m q) : monomials.repr (v m) q ∈ smallPolyValues (σ s) ∅ :=
    intCast_mem_smallPolyValues ((bounded m q.1).natAbs_coeff_le q.2)
  have cramer : HasSmallLinearRelations (σ s) (smallPolyValues (σ (s + 2)) ∅)
      {w | ∀ q, monomials.repr w q ∈ smallPolyValues (σ s) ∅} :=
    hasSmallLinearRelations_repr monomials le_rfl (σ.two_mul_sq_le s)
  obtain ⟨x', x'_ne : x' m₀ ≠ 0, x'_small, kills : ∑ m, x' m • v m = 0⟩ :=
    cramer.exists_apply_ne_zero card_le small relation m₀ x_ne
  choose z z_le (z_eq : ∀ m, z m = x' m) using fun m ↦ mem_smallPolyValues_empty.1 (x'_small m)
  -- Evaluate this relation at `y` and cancel the denominator.
  refine ⟨z, fun zero ↦ x'_ne (by simp [← z_eq, zero]),
    fun j ↦ (mul_eq_zero_iff_left hβ).1 ?_, z_le⟩
  calc aeval y β * ∑ m, z m * c m j = ∑ m, z m * aeval y (F m j) := by
        simp [hF, Finset.mul_sum, mul_left_comm]
    _ = 0 := by simpa [v, i, z_eq] using! congr(aeval y ($kills j))
