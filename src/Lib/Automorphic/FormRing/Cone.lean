import Lib.Automorphic.Degree.Embedding
import Lib.Automorphic.FormRing.Defs
import Lib.Complex.Variety.ProperImmersion
import Lib.Projective.Cone.BoundedEquations

/-!
# The affine cone over a family of automorphic forms

The cone over finitely many automorphic forms `θ` of one weight is the set of the nonzero multiples
of their vectors of values. The group `Γ` is arithmetic and the domain has dimension `N`.

Let the `θ` have positive weight and bounded Petersson norm (`boundedForms`, that is, cusp forms),
and let one of them have `|θ_b| ≤ C |θ| ^ 2` in the Petersson norms, so that it is small against `θ`
at the cusps. Then near each `x` with `x_b ≠ 0` the cone comes from a compact part of the domain
(`isSemiproperAt_of_isBigO`). For any forms `θ`, any `N + 2` linear combinations are related in a
degree that is bounded by the weight, the index, the rank and the discriminant
(`exists_projectsToDegree`).
`BailyBorel.Embedding`, `New.Shimura.SmallForms` and `New.Period.Translates` use these results.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966.
-/

open Matrix MvPolynomial Set Filter Topology Asymptotics

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {w : ℕ}
  {κ : Type} {θ : (Fin n → ℝ) → κ → ℂ} {y : Fin n → ℝ}

/-- Forms of one weight have proportional vectors of values at two points of one orbit. -/
theorem proportional_act (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ w) {γ : D.aut} (hγ : γ ∈ Γ)
    (hy : y ∈ D.domain) : Proportional (θ y) (θ (γ • y)) :=
  ⟨_, pow_ne_zero w (isTranslate_act γ hy).automorphyFactor_ne_zero,
    funext fun i => (hθ i).2.apply_act hγ hy⟩

/-! ### Forms that decay faster -/

variable [Γ.FiniteIndex]

/-- **Semiproperness away from the cusps.** Let the `θ_i` be finitely many bounded forms
(`boundedForms`) of weight `w > 0` for a group `Γ` of finite index. Let one of them, `θ_b`, have
`|θ_b| ≤ C |θ| ^ 2` on the domain for some `C`, in the Petersson norms of weight `w`. Then `θ` is
semiproper (`IsSemiproperAt`) at each `x` with `x_b ≠ 0`: near `x` the cone over `θ` comes from a
compact part of the domain. -/
theorem isSemiproperAt_of_isBigO [Fintype κ] (hθ : ∀ i, (θ · i) ∈ D.boundedForms Γ w)
    (pos : 0 < w) {b} (fast : D.peterssonNorm w (θ · b) =O[𝓟 D.domain] (D.peterssonNorm w θ · ^ 2))
    {x : κ → ℂ} (ne : x b ≠ 0) : IsSemiproperAt θ D.domain x := by
  -- Near `x` the coordinate `b` is not small against the norm.
  obtain ⟨ε, ε_pos, lt⟩ : ∃ ε > 0, ε * ‖x‖ < ‖x b‖ := by
    simpa [mul_comm] using exists_pos_mul_lt (norm_pos_iff.2 ne) ‖x‖
  have near : ∀ᶠ v in 𝓝 x, ε * ‖v‖ < ‖v b‖ :=
    ContinuousAt.eventually_lt (by fun_prop) (continuous_apply b).norm.continuousAt lt
  -- The points where `θ_b` has Petersson norm at least `ε ^ 2 / C` come from a ball.
  obtain ⟨C, C_pos, le_C⟩ := isBigO_iff'.1 fast
  obtain ⟨R, mem_ball⟩ :=
    exists_act_mem_domainNormLE_of_le_peterssonNorm (hθ b) pos (div_pos (pow_pos ε_pos 2) C_pos)
  refine ⟨Function.ne_iff.2 ⟨b, ne⟩, D.domainNormLE R, sep_subset _ _, isCompact_domainNormLE R,
    near.mono fun v large y hy line => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 line
  -- At a point `y` below a vector near `x` we have `ε |θ| < |θ_b| ≤ C |θ| ^ 2`. So `ε < C |θ|`.
  rw [Pi.smul_apply, norm_smul, norm_smul, mul_left_comm] at large
  set T := D.peterssonNorm w θ y
  have lower : ε * T < D.peterssonNorm w (θ · b) y := (mul_assoc ..).symm.trans_lt <|
    mul_lt_mul_of_pos_right (lt_of_mul_lt_mul_left large (norm_nonneg c))
      (by positivity [kernelMetric_pos hy])
  have upper : D.peterssonNorm w (θ · b) y ≤ C * T * T := by
    simpa [abs_of_nonneg peterssonNorm_nonneg, sq, mul_assoc] using eventually_principal.1 le_C y hy
  have le : ε < C * T := lt_of_mul_lt_mul_right (lower.trans_le upper) peterssonNorm_nonneg
  obtain ⟨γ, hγ, mem⟩ :=
    mem_ball y hy (by grw [← lower, div_le_iff₀ C_pos, sq, mul_assoc, mul_comm T, ← le])
  exact ⟨γ • y, mem, (proportional_act (boundedForms_le_automorphicForms <| hθ ·) hγ hy).symm⟩

/-- **The cone has small degree.** Let the rank and the discriminant of `D` be small at level `s`
(`DiscrLE`), and let `τ s` bound the index of `Γ` and the
weight `w` of the forms `θ_i`. Any `dim X + 2` linear combinations of them have a relation of one
degree `d ≤ τ (s + 90)` (`ProjectsToDegree`), by a count of dimensions. -/
theorem exists_projectsToDegree {τ : GrowthScale} {s : ℕ} (disc : D.DiscrLE τ s)
    (hΓ : Γ.index ≤ τ s) (hw : w ≤ τ s) (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ w) :
    ∃ d ≤ τ (s + 90),
      (vanishingIdeal ℂ (coneOver θ D.domain)).ProjectsToDegree (D.dim + 1) d := by
  -- The linear combinations are forms of weight `w`, which have a relation of this degree.
  let d := (D.dim + 1).factorial * (τ (s + 80) * Γ.index * (w + 1) ^ D.dim)
  refine ⟨d, by small [D.dim_le_rank.trans disc.dim_le], fun _ _ ℓ linear many => ?_⟩
  obtain ⟨Q, ne, hQ, relation⟩ := exists_isHomogeneous_eval_eq_zero disc many
    (θ := fun y i => eval (θ y) (ℓ i)) fun i => eval_mem_automorphicForms hθ (linear i)
  exact ⟨Q, ne, by simpa using hQ, (hQ.aeval _ linear).mem_vanishingIdeal_coneOver_iff.2 fun y hy =>
    (eval_aeval_eq_aeval_eval ..).trans (relation y hy)⟩

end HermitianDatum
