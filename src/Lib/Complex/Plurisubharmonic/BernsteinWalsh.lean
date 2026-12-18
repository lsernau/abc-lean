import Lib.Complex.Multivalued.Basic
import Lib.Complex.RiemannDomain.Plurisubharmonic

/-!
# The Bernstein–Walsh inequality

This file bounds a plurisubharmonic function of logarithmic growth everywhere in terms of its bound
over one ball. The function `w` lives on the universal covering `q : Y → ℂ^σ` of the complement of
the zeros of a polynomial `Δ`, and `w ≤ C + δ log (1 + ‖q‖)` for the maximum norm.

If `w ≤ M` over the ball of radius `r` about `ξ`, then `w ≤ M + δ log⁺ (‖q - ξ‖ / r)` everywhere,
where `log⁺ s = log (max 1 s)` (`Plurisubharmonic.bernstein_walsh`). Parametrise the line through
`ξ` and `η` by `γ t = ξ + (η - ξ) / t`. The claim is the maximum principle on a disc for the
supremum of `w + δ log |t|` over `γ t`, with the exceptional points `t = 0` and the zeros of `Δ`.
The supremum obeys the principle on each disc that avoids these points, since the disc lifts to all
sheets. The case `δ = 0` is a form of Liouville's theorem (`liouville`). For `w = log |f|` see
`Lib.Complex.Multivalued.Liouville`.

Reference: Levenberg, Approximation in C^N, 2006, §5, (19) (after Siciak, Zaharjuta).
-/

open Filter Metric MvPolynomial Real Set Topology SeveralVariables

namespace RiemannDomain

variable {σ : Type} [Fintype σ] {q : UniversalCover σ} {w : q.Y → EReal} {ξ : σ → ℂ} {C M δ r : ℝ}

/-- **Bernstein–Walsh inequality**, on the universal covering `q` of the set `Δ ≠ 0`.
Let `w ≤ C + δ log (1 + ‖q‖)` be plurisubharmonic, where `δ ≥ 0`. If `w ≤ M` over the ball of radius
`r > 0` about `ξ`, then `w ≤ M + δ log⁺ (‖q - ξ‖ / r)` everywhere. -/
theorem Plurisubharmonic.bernstein_walsh (hw : q.Plurisubharmonic w) (hδ : 0 ≤ δ)
    (growth : ∀ x, w x ≤ (C + δ * log (1 + ‖q x‖) : ℝ)) (hr : 0 < r)
    (near : ∀ x, q x ∈ ball ξ r → w x ≤ M) (y) :
    w y ≤ (M + δ * log (max 1 (‖q y - ξ‖ / r)) : ℝ) := by
  -- Let `η = q y` and `ρ = max 1 (‖η - ξ‖ / r)`. By continuity in `R` it is enough to show
  -- `w y ≤ M + δ log R` for `R > ρ`.
  set η := q y
  set ρ := max 1 (‖η - ξ‖ / r)
  have limit : ContinuousAt (fun R ↦ ((M + δ * log R : ℝ) : EReal)) ρ :=
    continuous_coe_real_ereal.continuousAt.comp (by fun_prop (disch := positivity))
  refine ge_of_tendsto (x := 𝓝[>] ρ) limit.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun R (lt : ρ < R) ↦ ?_)
  -- Invert the line through `ξ` and `η`: let `γ t = ξ + (η - ξ) / t`, which lies in the small ball
  -- for `|t| > ρ`. Let `u t` be the supremum of `w + δ log |t|` over `γ t`. Apply the extended
  -- maximum principle to `u` on the disc of radius `R`, at the point `t = 1`.
  let Δ := q.discr
  let γ (t : ℂ) := ξ + t⁻¹ • (η - ξ)
  let u (t) := ⨆ x : {x // q x = γ t}, w x + (δ * log ‖t‖ : ℝ)
  -- The exceptional points are `0` and the finitely many `t` at which `γ` meets `Δ = 0`.
  let E := insert 0 {t | eval (γ t) Δ = 0}
  have off : eval η Δ ≠ 0 := q.eval_discr_ne_zero y
  have line : onLine ξ (η - ξ) Δ ≠ 0 := fun zero ↦ by
    simpa [eval_onLine, off] using congr(($zero).eval 1)
  have finite : E.Finite := by
    simpa [E, eval_onLine] using
      (Polynomial.finite_setOfPred_isRoot line).preimage inv_injective.injOn
  -- The growth of `w` bounds `u` near `0`. For `|t| > ρ` the bound over the ball applies.
  let U := ball 0 R \ E
  have bounded (t) (ht : t ∈ U) : u t ≤ (C + δ * log ((1 + ‖ξ‖) * R + ‖η - ξ‖) : ℝ) := by
    have pos : 0 < ‖t‖ := norm_pos_iff.2 (ht.2 ∘ .inl)
    have le : (1 + ‖γ t‖) * ‖t‖ ≤ (1 + ‖ξ‖) * R + ‖η - ξ‖ := by
      grw [norm_add_le, norm_smul, norm_inv, ← mem_ball_zero_iff.1 ht.1]
      exact le_of_eq (by field)
    refine iSup_le fun x ↦ ?_
    grw [growth, x.2, ← le, log_mul (by positivity) pos.ne', mul_add, ← add_assoc, ← EReal.coe_add]
  have edge (t) (ht : t ∈ U) (far : ρ < ‖t‖) : u t ≤ (M + δ * log R : ℝ) := iSup_le fun x ↦ by
    obtain ⟨one_lt, far⟩ := max_lt_iff.1 far
    have mem : q x ∈ ball ξ r := by
      rwa [x.2, add_mem_ball_iff_norm, norm_smul, norm_inv, inv_mul_lt_iff₀ (by positivity),
        ← div_lt_iff₀ hr]
    grw [near x mem, mem_ball_zero_iff.1 ht.1, EReal.coe_add]
  have one_mem : 1 ∈ U := ⟨by simpa using (le_max_left ..).trans_lt lt, by simpa [E, γ]⟩
  have le_u : w y ≤ u 1 := le_iSup_of_le ⟨y, by simp [γ, η]⟩ (by simp)
  suffices IsSubharmonicUpTo 0 u U from le_u.trans <|
    Complex.le_of_disc_comparison finite rfl this bounded lt edge one_mem
  -- Let `k` exceed `u ∘ g` on a circle, and let `x` lie above `γ (g 0)`; the claim is
  -- `w x + δ log |g 0| ≤ k 0`. The disc `γ ∘ g` has a lift `β` through `x`, and along `β` the
  -- maximum principle holds.
  refine fun g hg maps k hk exceeds ↦ iSup_le fun ⟨x, above⟩ ↦ ?_
  choose ne off using fun z (hz : z ∈ ball 0 1) ↦ not_or.1 (maps hz).2
  have hγ : AnalyticOnNhd ℂ (γ ∘ g) (ball 0 1) :=
    fun z hz ↦ .comp (by fun_prop (disch := exact ne z hz)) (hg z hz)
  obtain ⟨β, hβ, lifts, rfl⟩ :=
    UniversalCover.exists_lift isOpen_ball (convex_ball ..) hγ off (by simp) above
  have subharmonic (z) (hz : z ∈ ball 0 1) :
      PlurisubharmonicAt (fun z ↦ w (β z) + (δ * log ‖g z‖ : ℝ)) z :=
    (hw.plurisubharmonicAt_comp (hβ z hz)).add_mul_log_norm δ (hg z hz) (ne z hz)
  refine PlurisubharmonicOn.isSubharmonicUpTo subharmonic id analyticOnNhd_id (mapsTo_id _) k hk
    fun z hz ↦ ?_
  calc w (β z) + (δ * log ‖g z‖ : ℝ) ≤ u (g z) :=
        le_iSup_of_le ⟨β z, lifts (sphere_subset_ball two_inv_lt_one hz)⟩ le_rfl
    _ < k z := exceeds z hz

/-- **A form of Liouville's theorem.** On the universal covering of the set `Δ ≠ 0` let `w` be
plurisubharmonic and bounded above. A bound for `w` over a ball holds everywhere. -/
theorem Plurisubharmonic.liouville (hw : q.Plurisubharmonic w) (bounded : ∀ x, w x ≤ C)
    (near : ∀ᶠ x in (𝓝 ξ).comap q, w x ≤ M) (y) : w y ≤ M := by
  obtain ⟨r, hr, near⟩ := (nhds_basis_ball.comap q).eventually_iff.1 near
  simpa using hw.bernstein_walsh le_rfl (by simpa using bounded) hr (@near) y

/-- Let `w` be plurisubharmonic and bounded above on the universal covering `q` of the set `Δ ≠ 0`.
If `w ≤ log |qᵢ| + M` for a coordinate `qᵢ`, then `w = -∞`. -/
theorem Plurisubharmonic.eq_bot_of_le_log_add (hw : q.Plurisubharmonic w) (bounded : ∀ x, w x ≤ C)
    {i} (decay : ∀ x, w x ≤ ENNReal.log ‖q x i‖ₑ + M) (y) : w y = ⊥ := by
  -- As `log |qᵢ|` tends to `-∞` at `0`, each number `a` bounds `w` over a ball about `0`.
  refine le_bot_iff.1 (EReal.le_of_forall_lt_iff_le.1 fun a _ ↦ hw.liouville (ξ := 0) bounded ?_ y)
  have small : ∀ᶠ η : σ → ℂ in 𝓝 0, ENNReal.log ‖η i‖ₑ ≤ (a - M : ℝ) :=
    ((ENNReal.continuous_log.comp (continuous_apply i).eNorm).tendsto 0).eventually_le_const
      (by simpa using EReal.bot_lt_coe (a - M))
  exact (small.comap q).mono fun x le ↦ by grw [decay, le, ← EReal.coe_add, sub_add_cancel]

end RiemannDomain
