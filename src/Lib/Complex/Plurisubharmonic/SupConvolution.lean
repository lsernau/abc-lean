import Lib.Complex.Plurisubharmonic.MongeAmpere

/-!
# Sup-convolutions of subsolutions of the Monge–Ampère equation

This file turns a bounded viscosity subsolution `w` of `det (∂∂̄ w) = c` (`MongeAmpereGE`) on a
compact set `B ⊆ ℂⁿ` into a semiconvex one. The *sup-convolution* of `w` at `ξ` is the largest value
`V ξ` of `w η - K |η - ξ|²` for `η ∈ B`, where `|v|² = ∑ |v i|²`; balls are those of the sup norm.
So the paraboloid `V ξ + K |· - ξ|²` lies above `w` on `B` and meets `w` at a point `a ξ`.

The function `V + K |·|²` is convex, as a supremum of affine functions. If `K R²` exceeds the
oscillation of `w` and `ξ ∈ B`, then `a ξ` lies within `R` of `ξ`. A test function for `V` at `ξ`
translates to one for `w` at `a ξ`, so `V` is a subsolution at each `ξ` whose closed ball of radius
`R` lies in `B` (`exists_convexOn_supConvolution`). This is used in
`Lib.Complex.RiemannDomain.Regularization`.

Reference: Crandall, Ishii, Lions, *User's guide to viscosity solutions of second order partial
differential equations*, 1992, Lemma A.5; Eyssidieux, Guedj, Zeriahi, *Viscosity solutions to
degenerate complex Monge-Ampère equations*, 2010 (arXiv 1007.0076).
-/

open Filter Topology Set Metric

namespace SeveralVariables

variable {n : ℕ} {w : (Fin n → ℂ) → EReal} {B : Set (Fin n → ℂ)} {R K c : ℝ} {ξ : Fin n → ℂ}
  {V : (Fin n → ℂ) → ℝ} {a : (Fin n → ℂ) → Fin n → ℂ}
  (meets : ∀ ξ, w (a ξ) = (V ξ + K * normSq (a ξ - ξ) : ℝ))
  (above : ∀ ξ, ∀ η ∈ B, w η ≤ (V ξ + K * normSq (η - ξ) : ℝ))
include meets above

/-- **Sup-convolutions are semiconvex.** If `V ξ` is the supremum of `w η - K |η - ξ|²` over
`η ∈ B`, attained at `a ξ ∈ B` for each `ξ`, then `V + K |·|²` is convex on `ℂⁿ`. -/
theorem convexOn_add_mul_normSq (mem : ∀ ξ, a ξ ∈ B) :
    ConvexOn ℝ univ fun ξ ↦ V ξ + K * normSq ξ := by
  -- Subtracting the affine function `K ℓ` of the point `a z` gives a function that is least at `z`.
  refine ⟨convex_univ, fun x _ y _ s t hs ht sum ↦ ?_⟩
  set z := s • x + t • y
  let ℓ (ξ) := 2 * (star (a z) ⬝ᵥ ξ).re
  have expand (ξ) : normSq (a z - ξ) = normSq (a z) - ℓ ξ + normSq ξ := by
    simpa [ℓ, normSq, sub_eq_add_neg] using normSq_add (a z) (-ξ)
  have least (ξ) : V z + K * normSq z - K * ℓ z ≤ V ξ + K * normSq ξ - K * ℓ ξ := by
    linear_combination K * expand ξ - K * expand z +
      EReal.coe_le_coe_iff.1 ((meets z).ge.trans (above ξ _ (mem z)))
  have linear : ℓ z = s * ℓ x + t * ℓ y := by simp [ℓ, z, mul_add, mul_left_comm]
  simp only [smul_eq_mul]
  linear_combination s * least x + t * least y + K * linear - (V z + K * normSq z - K * ℓ z) * sum

/-- **Sup-convolutions of subsolutions are subsolutions.** Let the point of contact `a ξ` be
interior to `B`. If `det (∂∂̄ w) ≥ c` holds at `a ξ` in the viscosity sense, then so does
`det (∂∂̄ V) ≥ c` at `ξ`. -/
theorem MongeAmpereGE.supConvolution (h : MongeAmpereGE w c (a ξ)) (near : B ∈ 𝓝 (a ξ)) :
    MongeAmpereGE (V ·) c ξ := by
  -- If `φ` touches `V` at `ξ`, then a translate `ψ` touches `w` at `a ξ`, and it has the same Levi
  -- form.
  intro φ hφ M short
  let g (η) := η + (ξ - a ξ)
  let ψ (η) := φ (g η) + K * normSq (a ξ - ξ)
  obtain ⟨smooth, le : ∀ᶠ η in 𝓝 (a ξ), (V (g η) : EReal) ≤ φ (g η), -⟩ :=
    hφ.comp (g := g) (by fun_prop) (add_sub_cancel ..)
  have touches : TouchesFromAbove ψ w (a ξ) := by
    refine ⟨smooth.add contDiffAt_const, ?_, by simp [ψ, g, meets, ← hφ.eq]⟩
    filter_upwards [near, le] with η hη le
    grw [above (g η) η hη, EReal.coe_add, le]
    simp [ψ, g]
  exact h _ touches M (by simpa [ψ, g, leviFormDiag_comp_add_right] using short)

omit meets above in
/-- **The sup-convolution of a bounded subsolution is a semiconvex subsolution.** On a nonempty
compact set `B` let `w` be an upper semicontinuous viscosity subsolution of `det (∂∂̄ w) = c` with
`α ≤ w ≤ β`. For each `R > 0` there are `K > 0` and a real function `V` with `V + K |·|²` convex on
`ℂⁿ` such that, whenever the closed ball of radius `R` about `ξ` lies in `B`, the function `V` is a
subsolution at `ξ`, and `V ξ ≥ α` is the largest value of `w (ξ + θ) - K |θ|²` for `‖θ‖ ≤ R`. -/
theorem exists_convexOn_supConvolution {α β : ℝ} {x} (hB : IsCompact B) (hx : x ∈ B)
    (usc : ∀ ξ ∈ B, UpperSemicontinuousAt w ξ) (lower : ∀ ξ ∈ B, α ≤ w ξ) (upper : ∀ ξ ∈ B, w ξ ≤ β)
    (equation : ∀ ξ ∈ B, MongeAmpereGE w c ξ) (hR : 0 < R) :
    ∃ K > 0, ∃ V : _ → ℝ, ConvexOn ℝ univ (fun ξ ↦ V ξ + K * normSq ξ) ∧ ∀ ξ, closedBall ξ R ⊆ B →
      α ≤ V ξ ∧ MongeAmpereGE (V ·) c ξ ∧
        ∀ t, V ξ < t ↔ ∀ θ ∈ closedBall 0 R, w (ξ + θ) < (t + K * normSq θ : ℝ) := by
  -- Choose `K` with `K R² > β - α`. Lower the paraboloid with the vertex `y` until it meets `w`.
  obtain ⟨K, hK, large : β - α < K * R ^ 2⟩ := exists_pos_lt_mul (sq_pos_of_pos hR) _
  have contact (y) : ∃ z ∈ B, ∃ t : ℝ,
      w z = (t + K * normSq (z - y) : ℝ) ∧ ∀ η ∈ B, w η ≤ (t + K * normSq (η - y) : ℝ) :=
    hB.exists_forall_le_add
      (fun η hη ↦ ⟨usc η hη, ((upper η hη).trans_lt (EReal.coe_lt_top β)).ne⟩) (by fun_prop) hx
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot α) (lower x hx))
  choose a ha V meets above using contact
  refine ⟨K, hK, V, convexOn_add_mul_normSq meets above ha, fun y inside ↦ ?_⟩
  -- The point of contact lies within `R` of the vertex, as `α ≤ w ≤ β`.
  have centre : y ∈ B := inside (mem_closedBall_self hR.le)
  have vertex : α ≤ V y := by
    simpa [normSq] using (lower y centre).trans (above y y centre)
  have height : V y + K * normSq (a y - y) ≤ β :=
    EReal.coe_le_coe_iff.1 ((meets y).ge.trans (upper _ (ha y)))
  have close : dist (a y) y < R := by
    refine lt_of_pow_lt_pow_left₀ 2 hR.le (lt_of_mul_lt_mul_left ?_ hK.le)
    grw [dist_eq_norm, norm_sq_le_normSq]
    linarith
  -- So `a y` is interior to `B`, and `a y - y` is among the `θ` with `‖θ‖ ≤ R`.
  refine ⟨vertex, (equation _ (ha y)).supConvolution meets above
    (mem_of_superset (closedBall_mem_nhds_of_mem close) inside),
    fun t ↦ ⟨fun lt θ hθ ↦ ?_, fun below ↦ ?_⟩⟩
  · exact (above y _ (inside (by simpa using hθ))).trans_lt (EReal.coe_lt_coe (by simpa))
  · simpa [meets, -EReal.coe_add] using below (a y - y) (by simpa [dist_eq_norm] using close.le)

end SeveralVariables
