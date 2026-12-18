import Mathlib
import Lib.Hermitian.Cusp.Descent
import Lib.Growth.Ackermann
import Lib.Hermitian.Cusp.Family

/-!
# Bounds for translations along a cusp

This file estimates the automorphisms `exp (∑ z_j ad N_j)` that translate a hermitian symmetric
domain along a cusp. Here `D` is a Lie algebra `𝔤` over `ℤ` with such a domain in `𝔤_ℝ`, and the
cusp is given by commuting nilpotent `N_j ∈ 𝔤`. Bounds are terms of an increasing sequence `σ` (a
`GrowthScale`): the structure constants and the coordinates of the `N_j` and of the base point are
at most `σ s`, and the rank `n` of `𝔤` is at most `σ.dim s`.

For `Im z_j ≥ 0` the translation maps the domain into itself. The main result,
`Cusp.exists_isTranslate_one_le_mul_automorphyFactor`, allows a short step the other way: for `x` of
bounded norm and a small `η > 0`, `exp (-i η ∑ ad N_j) · x` lies in the domain and has bounded
norm, and the automorphy factor of this step is bounded below. The reason is that `η ∑ N_j` has
Hodge norm at most one at `x`. These bounds serve to estimate automorphic forms near a cusp.
-/

open Matrix Complex

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

namespace Cusp

variable {c : D.Cusp} {x y : Fin n → ℝ}
variable {σ : GrowthScale} {s : ℕ} (size : D.toLieLattice.SizeIn σ s) (small : ‖c.N‖ ≤ σ s)
include size small

/-- Let `σ s` bound the structure constants and the coordinates of the generators `N_j`, and let
`n ≤ σ.dim s`. Then `∑ z_j N_j` has norm at most `σ (s + 1) ‖z‖`, the next term of the sequence
paying for their number. Both norms are sup norms. -/
theorem norm_combination_le {𝕜 : Type} [RCLike 𝕜] (z : Fin c.m → 𝕜) :
    ‖c.combination z‖ ≤ σ (s + 1) * ‖z‖ := by
  have N_le (j : Fin c.m) : ‖((↑) : ℤ → 𝕜) ∘ c.N j‖ ≤ σ s := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [Function.comp_apply, ← RCLike.ofReal_intCast, RCLike.norm_ofReal]
    exact (norm_le_pi_norm (c.N j) i).trans ((norm_le_pi_norm c.N j).trans small)
  have m_le := c.card_le.trans size.dim_le
  grw [combination_apply, norm_sum_smul_le_card_mul N_le z]
  gcongr
  small

open scoped Matrix.Norms.Operator in
/-- If `σ s` bounds the structure constants and the generators `N_j`, and `n ≤ σ.dim s`, then the
operator norm of `ad (∑ z_j N_j)` is at most `σ (s + 3) ‖z‖`. -/
theorem norm_ad_combination_le (z : Fin c.m → ℂ) :
    ‖D.ad ℂ (c.combination z)‖ ≤ σ (s + 3) * ‖z‖ := by
  grw [size.norm_ad_le_growthScale, norm_combination_le size small, ← mul_assoc]
  gcongr
  small

variable (hx : x ∈ D.domainNormLE (σ s))
include hx

/-- A small multiple of the sum of the generators `N_j` of a cusp has Hodge norm at most one at a
bounded point `x`. Let `σ s` bound the structure constants, the `N_j` and `x`, and let
`n ≤ σ.dim s`. Then the factor `1 / σ (s + 20)` will do; the offset `20` is merely large enough. -/
theorem hodgeNormSq_combination_le_one :
    D.hodgeNormSq x (c.combination fun _ ↦ (σ (s + 20) : ℝ)⁻¹) ≤ 1 :=
  calc _ ≤ σ (s + 10) * n * (σ (s + 1) * (σ (s + 20) : ℝ)⁻¹) ^ 2 := by
        grw [← one_smul (GL (Fin n) ℤ) (c.combination _),
          (isShortBasis_one_of_mem_domainNormLE size hx).hodgeNormSq_act_le,
          norm_combination_le size small, pi_norm_const_le, Real.norm_of_nonneg (by positivity)]
    _ = σ (s + 10) * n * σ (s + 1) ^ 2 / σ (s + 20) ^ 2 := by ring
    _ ≤ 1 := div_le_one_of_le₀ (le_trans (by small [size.rank_le])
      (le_self_pow₀ (σ.one_le_cast _) two_ne_zero)) (by positivity)

/-- A bounded point `x` can be moved slightly away from a cusp within the domain, and the automorphy
factor stays bounded below. Let `σ s`, a term of a fast growing sequence, bound the structure
constants, the generators `N_j` of the cusp, the base point and `x`, and let the rank `n` be at most
`σ.dim s`, the bound for dimensions that goes with it. For `η = 1 / σ (s + 20)`, the map
`g = exp (-i η ∑ ad N_j)` carries `x` to a point `y` with `‖y‖ ≤ σ (s + 20)`, and
`|j(g, x)| ≥ 1 / σ (s + 80)`. The offsets are merely large enough. -/
theorem exists_isTranslate_one_le_mul_automorphyFactor (base : ‖D.base‖ ≤ σ s) :
    let g := c.translation fun _ ↦ -(I * ((σ (s + 20))⁻¹ : ℝ))
    ∃ y, D.IsTranslate g x y ∧ ‖y‖ ≤ σ (s + 20) ∧ 1 ≤ σ (s + 80) * ‖D.automorphyFactor g x‖ := by
  -- The translation is short, so it distorts the Hodge norm and the volume little.
  intro g
  obtain ⟨y, down, near, shrink⟩ := c.exists_isTranslate_neg hx.1 (fun _ ↦ by positivity)
    (hodgeNormSq_combination_le_one size small hx)
  have y_le : ‖y‖ ≤ σ (s + 9) * (1 + ‖x‖) * 2 := near.norm_right_le_mul_one_add_norm_left size
  refine ⟨y, down, y_le.trans (by small [hx.2]), ?_⟩
  -- The canonical kernel, which is at most `2 ^ n |j|` at `x`, is bounded below there.
  set J := ‖D.automorphyFactor g x‖
  calc 1 ≤ σ (s + 20) * (1 + ‖x‖) ^ n * D.kernelMetric x := one_le_mul_kernelMetric size base hx.1
    _ ≤ σ (s + 20) * (1 + σ s) ^ n * 2 ^ n * J := by grw [shrink, hx.2, ← mul_assoc]
    _ ≤ σ (s + 80) * J := by
        gcongr
        small [size.rank_le]

end Cusp

end HermitianDatum
