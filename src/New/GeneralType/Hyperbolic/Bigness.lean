import Lib.BDivisor.CurvatureCriterion
import New.GeneralType.Hyperbolic.Envelope

/-!
# An envelope above `-∞` makes the logarithmic canonical class big

This file is the last step in the proof that hyperbolic varieties are of logarithmic general type.
As in the criterion of Siu and Demailly, a positively curved metric gives sections. Let `C` be a
`LogVectorFieldModel` over a projective variety `Y` of dimension `n`, with function field `K / k`,
boundary `D` and étale coordinates `ξ`. Its vector fields have the degree `e`, include the `∂/∂ξ_j`,
and stand in for `T(-log D)` twisted by `e H`, with `H` the hyperplane class. Let `frameDet` be
their `n × n` determinants in the `∂/∂ξ_j`, one of which is `1`, and `[frameDet]` the divisor of
their poles. The b-divisor `L = e n H - [frameDet]` (`logCanonical`) equals `K_Y + D` if `Y` is
smooth, `D` has normal crossings and the fields generate. In general `LogVectorField.Existence`
makes the sections of `m L` logarithmic forms. The function `w` (`envelope`) is Perron's infimum of
the supersolutions of `det (∂∂̄ w / n) = e^w`.

Let `k ⊆ ℂ` be countable, and let `w ≠ -∞` on the chart `0`; `LowerBound` derives this from
equicontinuity of discs, which hyperbolicity gives (`LogVectorField.Equicontinuity`).
Then `2 L` is big (`isBig_of_envelope_ne_bot`). Indeed `det (∂∂̄ w) ≥ e^w` in the
viscosity sense (`Envelope`), and `w` is at most the potential of an algebraic metric on `L`. By
Baire's theorem `w` is bounded below near some point. An upper semicontinuous function with these
three properties makes `2 L` big
(`IsWeightOn.isBig_of_mongeAmpereGE`). `Hyperbolic.Theorem` uses this.
-/

open MvPolynomial SeveralVariables FunctionField CartierBDivisor Filter Topology Matrix

/-- On a nonempty Baire space an upper semicontinuous function that is nowhere `-∞` is bounded below
near some point. -/
theorem UpperSemicontinuous.exists_eventually_le {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] {w : X → EReal} (hw : UpperSemicontinuous w) (finite : ∀ x, w x ≠ ⊥) :
    ∃ x₀, ∃ a : ℝ, ∀ᶠ x in 𝓝 x₀, a ≤ w x := by
  -- Otherwise the open sets `w < a` are dense, so some point lies in all of them.
  by_contra! low
  have dense (a : ℚ) : Dense {x | w x < (a : ℝ)} := fun x ↦ mem_closure_iff_frequently.2 (low x a)
  obtain ⟨x, below⟩ := (dense_iInter_of_isOpen (fun _ ↦ hw.isOpen_preimage _) dense).nonempty
  obtain ⟨a, -, lt⟩ := EReal.exists_rat_btwn_of_lt (finite x).bot_lt
  exact lt.not_gt (Set.mem_iInter.1 below a)

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} (C : LogVectorFieldModel M)

/-- The partial derivatives `∂/∂ξ_j` are among the generating fields and have determinant `1`, so
the determinants `frameDet` have no common zero. -/
theorem norm_comp_frameDet_pos (p : M.Point) : 0 < ‖p ∘ C.frameDet‖ := by
  have one : p (C.frameDet .inl) = 1 := by
    simp [← C.det_frame_mul_values, frame_inl_mul_values]
  exact norm_pos_iff.2 (Function.ne_iff.2 ⟨.inl, by simp [one]⟩)

variable [NeZero n]

/-- An upper bound for the infimum `w = envelope` of the Kähler–Einstein supersolutions by the
potential of an algebraic metric. For a point of the chart `0` let `y` be its homogeneous
coordinates with `y 0 = 1`, and `g` the vector of the values of all determinants `frameDet`. Then
`w ≤ 2 (e n log ‖y‖ - log ‖g‖) + a` for a constant `a`, with supremum norms. -/
theorem exists_envelope_le_log_norm_sub_log_norm_frameDet : ∃ a : ℝ, ∀ p, C.envelope p ≤
    (2 * ((C.e * n : ℕ) * Real.log ‖p ∘ C.coord‖ - Real.log ‖p ∘ C.frameDet‖) + a : ℝ) := by
  -- Let `a` be the metric with the Fubini–Study weight plus `r` for which the generating fields
  -- are orthogonal. For large `r` it has curvature less than `1`.
  obtain ⟨r, flat⟩ := (VectorFieldMetric.eventually_curvature_fubiniStudy_lt (C := C) 1).exists
  let a : C.VectorFieldMetric := .fubiniStudy 1 r
  refine ⟨n * (C.e * Real.log (Fintype.card C.ι) + r), fun p ↦ ?_⟩
  -- Take the `n` generating fields `b` with the largest determinant `g b` at the point.
  set y := p ∘ C.coord
  set g := p ∘ C.frameDet
  obtain ⟨b, largest : ‖p (C.frameDet b)‖ = ‖g‖⟩ := (IsGreatest.pi_norm g).1
  have g_pos : 0 < ‖g‖ := C.norm_comp_frameDet_pos p
  -- Their price is the weight, as their rows are unit vectors. This bounds the density below.
  have price : a.price y (C.frame b) = a.weight y := by
    simp [a, frame, normSq, Matrix.one_apply, apply_ite norm, NeZero.ne]
  have density : ‖g‖ ^ 2 / Real.exp (n * a.weight y) ≤ a.density y := by
    rw [← price, ← largest, ← C.det_frame_mul_values]
    exact (a.isGreatest_density isUnit_one).2 ⟨_, rfl⟩
  -- The norm of the point bounds the weight. Apply the comparison principle.
  have weight_le : a.weight y ≤ C.e * (Real.log (Fintype.card C.ι) + 2 * Real.log ‖y‖) + r := by
    have ne : y ≠ 0 := (C.comp_coord_mem_cone p).1
    simp only [a, logNorm]
    grw [Real.log_le_log (normSq_pos.2 ne) (normSq_le_card_mul _),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_two]
    linarith
  refine (envelope_lt_of_le_density a (fun z hz ↦ .inl (flat z hz)) (density.trans' ?_)).le
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Nat.cast_two, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left weight_le n.cast_nonneg]

/-- **An envelope above `-∞` makes `2 L` big, where `L` stands in for `K_Y + D`.** Let `n > 0` and
`k` be countable, and let the `envelope` not be `-∞` at any point of the chart `0`. Then twice
`L = e n H - [frameDet]` (`logCanonical`) is big: its volume is positive. So for each b-divisor `B`
the difference `2 m L - B` has a nonzero section for some `m > 0` (`IsBig.exists_mem_sections`). The
factor `2` appears because the envelope is the logarithm of a squared norm. -/
theorem isBig_of_envelope_ne_bot [Countable k] (finite : ∀ p, C.envelope p ≠ ⊥) :
    (2 • C.logCanonical).IsBig := by
  -- The envelope `w` lies below the potential of an algebraic metric on `2 L`.
  obtain ⟨a, growth⟩ := C.exists_envelope_le_log_norm_sub_log_norm_frameDet
  have pos (p : M.Point) : 0 < ‖p ∘ C.coord‖ := norm_pos_iff.2 (C.comp_coord_mem_cone p).1
  have metric : M.IsWeightOn (fun p ↦ ((C.e * n : ℕ) * Real.log ‖p ∘ C.coord‖ -
      Real.log ‖p ∘ C.frameDet‖ : ℝ)) C.logCanonical :=
    .intro ((M.isPotential_log pos).nsmul _) (M.isPotential_log C.norm_comp_frameDet_pos) 0
      fun p ↦ mod_cast le_of_eq (by ring)
  have weight : M.IsWeightOn C.envelope (2 • C.logCanonical) := (metric.nsmul 2).mono growth
  -- By Baire's theorem `w ≥ b` near some point `p`. Everywhere `det (∂∂̄ w) ≥ e^w`.
  obtain ⟨p, b, bounded⟩ : ∃ p, ∃ b : ℝ, ∀ᶠ q in 𝓝 p, b ≤ C.envelope q :=
    upperSemicontinuous_envelope.exists_eventually_le finite
  exact weight.isBig_of_mongeAmpereGE upperSemicontinuous_envelope mongeAmpereGE_envelope bounded

end Hyperbolic.LogVectorFieldModel
