import Lib.Automorphic.Cusp.MaximumPrinciple
import Lib.Automorphic.Series.Poincare
import Lib.Hermitian.ArithmeticGroup.Representative
import Lib.Hermitian.Thick.Cusp

/-!
# Growth of forms, and products with cusp forms

Let `Γ` be an arithmetic group acting on the hermitian symmetric domain of `D`. This file shows that
a form of weight `k` is `O((1 + ‖y‖) ^ (3 n k))` (`automorphicForms_le_growthLE`), and that the
product of a form and a cusp form of positive weight has bounded Petersson norm, that is, lies in
`boundedForms` (`mul_mem_boundedForms_of_mem_automorphicForms`).

The `b`-thick points, at which every nonzero integral vector has squared Hodge norm at least
`1 / b`, lie in the `Γ`-translates of a bounded set. So the Petersson norm is bounded on them, and
the maximum principle extends the bound towards the cusps at a polynomial cost. Cusp forms decay
exponentially in the depth, which bounds the least norm in an orbit. This bounds the product.

Reference: Borel, Automorphic forms on reductive groups, 2007, Thm 7.9 of the preprint; cf. Baily,
Borel, Compactification of arithmetic quotients of bounded symmetric domains, 1966.
-/

open Matrix Complex Set Filter Topology SeveralVariables Size

namespace HermitianDatum

variable {n k l : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {f u : (Fin n → ℝ) → ℂ}
  {y : Fin n → ℝ}

variable [Γ.FiniteIndex]

/-- A form of weight `k` for an arithmetic group is `O((1 + ‖y‖) ^ (3 n k))` on the domain. -/
theorem automorphicForms_le_growthLE (k : ℕ) :
    D.automorphicForms Γ k ≤ D.growthLE (3 * n * k) := fun f hf => by
  -- The Petersson norm is bounded on the thick points, and the Phragmén–Lindelöf principle extends
  -- the bound to `y` at a polynomial cost. The constants `𝒮 (s + j)` depend only on `Γ`, and the
  -- offsets `j` are those of the lemmas used.
  obtain ⟨s, small⟩ := (eventually_isSmallQuotient Γ 𝒮).exists
  obtain ⟨q, growth⟩ := mem_moderateGrowth_iff_exists_growthLE.1 hf.1
  obtain ⟨C, hC, le_C⟩ := exists_nonneg_norm_le_of_mem_growthLE growth
  -- Thick points are equivalent to points of a ball, where `f` is at most `M`.
  let M := C * (1 + 𝒮 (s + 140)) ^ q
  have core (x) (thick : D.IsThick (𝒮 (s + 50)) x) : D.peterssonNorm k f x ≤ M := by
    obtain ⟨γ, hγ, mem, norm_le : _ ≤ (𝒮 (s + 140) : ℝ)⟩ :=
      small.exists_act_mem_domainNormLE_of_isThick absorbs_id (thick.mono (by small))
    grw [← hf.2.peterssonNorm_act hγ thick.mem, peterssonNorm_le_norm mem, le_C _ mem, norm_le]
  -- The maximum principle on the whole domain carries the bound to the `κ`-thick points.
  have ⟨holomorphic, moderate⟩ := hf.1
  have maximum {κ y} (thick : D.IsThick κ y) : D.peterssonNorm k f y ≤ (2 * κ) ^ (n * k) * M :=
    (small.isSmallSlice absorbs_id thick.mem).peterssonNorm_le_pow_mul
      (slice_top y ▸ holomorphic) (slice_top y ▸ moderate) (core · ·.2)
      ⟨self_mem_slice thick.mem, thick⟩
  -- The point `y` is `κ`-thick for a quadratic polynomial `κ` in `‖y‖`.
  have bound (y) (hy : y ∈ D.domain) : D.peterssonNorm k f y ≤
      (2 * 𝒮 (s + 10)) ^ (n * k) * M * (1 + ‖y‖) ^ (2 * (n * k)) := by
    have thick : D.IsThick (𝒮 (s + 10) * (1 + ‖y‖) ^ 2) y :=
      (isShortBasis_one (small.sizeIn absorbs_id) hy).isThick
    grw [maximum thick, ← mul_assoc 2, mul_pow, ← pow_mul, mul_right_comm]
  rw [show 3 * n * k = n * k + 2 * (n * k) by ring]
  exact ⟨holomorphic, isBigO_of_peterssonNorm_le subset_rfl bound⟩

/-- **Rapid decay.** A cusp form `u` of weight `l > 0` beats each function `v` of polynomial growth
in `‖y‖`: the product of `|u|(y)` and `‖v(γ y)‖` is bounded, for a suitable point `γ y` in each
orbit. -/
theorem exists_peterssonNorm_mul_le (hu : u ∈ D.boundedForms Γ l) (hl : 0 < l) {E : Type}
    [NormedAddCommGroup E] {v : _ → E} (hv : IsPolyBounded (.principal D.domain) v id) :
    ∃ B, ∀ y ∈ D.domain, ∃ γ ∈ Γ, D.peterssonNorm l u y * ‖v (γ • y)‖ ≤ B := by
  -- The form decays like `exp (-ε t)` in the depth `t`, and the least norm is at most linear in
  -- `t`.
  obtain ⟨A, m, v_le⟩ := isPolyBounded_principal.1 hv
  obtain ⟨s, small⟩ := (eventually_isSmallQuotient Γ 𝒮).exists
  obtain ⟨C, hC, decay⟩ := exists_peterssonNorm_le_exp hl hu
  let ε := (Γ.index : ℝ)⁻¹
  let B := |A| * C * (1 + 𝒮 (s + 200)) ^ m
  refine ⟨B * (1 + m / ε) ^ m, fun y hy => ?_⟩
  obtain ⟨c, -⟩ := exists_cuspPosition (small.discrLE absorbs_id) hy
  set t := ‖c.depth‖
  obtain ⟨γ, hγ, norm_le⟩ : ∃ γ ∈ Γ, ‖γ • y‖ ≤ 𝒮 (s + 200) * (1 + t / 2) :=
    small.exists_norm_act_le absorbs_id c.isThick c.hodgeNormsComparable
  refine ⟨γ, hγ, ?_⟩
  have linear : 1 + ‖γ • y‖ ≤ (1 + 𝒮 (s + 200)) * (1 + t) := by
    grw [norm_le, half_le_self (norm_nonneg _)]
    linarith [norm_nonneg c.depth]
  replace decay : D.peterssonNorm l u y ≤ C * Real.exp (-(t * ε)) := decay c
  calc D.peterssonNorm l u y * ‖v (γ • y)‖
    _ ≤ C * Real.exp (-(t * ε)) * (|A| * (1 + ‖γ • y‖) ^ m) := by
        grw [decay, v_le _ (act_mem_domain γ hy), le_abs_self A, id]
    _ ≤ B * (Real.exp (-(ε * t)) * (1 + t) ^ m) := by
        grw [linear, mul_pow, mul_comm t]
        exact le_of_eq (by ring)
    _ ≤ _ := by grw [Real.exp_neg_mul_mul_pow_le (by positivity [Γ.index_pos]) (norm_nonneg _)]

/-- The product of a form of weight `k` and a cusp form of weight `l > 0` is a cusp form of weight
`k + l`. -/
theorem mul_mem_boundedForms_of_mem_automorphicForms (hf : f ∈ D.automorphicForms Γ k)
    (hu : u ∈ D.boundedForms Γ l) (hl : 0 < l) :
    f * u ∈ D.boundedForms Γ (k + l) := by
  -- The norm of `f` at `y` is at most `‖f(γ y)‖`, for each `γ`.
  have form := mul_mem_automorphicForms hf (boundedForms_le_automorphicForms hu)
  obtain ⟨B, bound⟩ := exists_peterssonNorm_mul_le hu hl hf.1.2
  refine ⟨form.1.1, form.2, B, fun y hy => ?_⟩
  obtain ⟨γ, hγ, le_B⟩ := bound y hy
  calc _ = D.peterssonNorm l u y * D.peterssonNorm k f (γ • y) := by
        rw [peterssonNorm_mul, hf.2.peterssonNorm_act hγ hy, mul_comm]
    _ ≤ B := by
        grw [peterssonNorm_le_norm (act_mem_domain γ hy), le_B]
        exact peterssonNorm_nonneg

/-- A cusp form of positive weight tends to zero at the cusps: the points where its Petersson norm
is at least `ε > 0` have translates in a compact set. -/
theorem exists_act_mem_domainNormLE_of_le_peterssonNorm (hu : u ∈ D.boundedForms Γ l) (hl : 0 < l)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ y ∈ D.domain, ε ≤ D.peterssonNorm l u y → ∃ γ ∈ Γ, γ • y ∈ D.domainNormLE R := by
  obtain ⟨B, bound⟩ := exists_peterssonNorm_mul_le hu hl isPolyBounded_self
  refine ⟨B / ε, fun y hy le => (bound y hy).imp fun γ ⟨hγ, le_B⟩ =>
    ⟨hγ, act_mem_domain γ hy, (le_div_iff₀' hε).2 ?_⟩⟩
  grw [← le_B, ← le, id]

end HermitianDatum
