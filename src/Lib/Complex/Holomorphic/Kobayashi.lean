import Lib.Complex.Holomorphic.Brody
import Lib.Complex.Variety.Point
import Lib.Polynomial.Homogeneous.Basic

/-!
# Kobayashi hyperbolicity

A subset of projective space is given by its cone `S`. Kobayashi's pseudodistance is defined by
chains: `KobayashiChain S L p q` says that holomorphic discs in `S`, followed one after the other,
lead from `p` to `q` up to scalars, with total hyperbolic length `L`. The set `S` is hyperbolic
modulo `Δ` (`IsHyperbolicModulo`) if two distinct points at pseudodistance zero both lie in `Δ`.

A projective variety without nonconstant entire curves is hyperbolic, by Brody's theorem
(`IsBrodyHyperbolic.isHyperbolicModulo`): the relative size of a linear form grows at most linearly
in the length of a chain. In a set that is hyperbolic modulo `Δ`, short chains from a point outside
`Δ` do not reach the members of an analytic family of points that are near another point
(`IsHyperbolicModulo.eventually_not_chain`); this is the form in which `New.GeneralType.Hyperbolic`
uses hyperbolicity.

Reference: Kobayashi, Hyperbolic Complex Spaces, 1998, Thm 3.6.3; Duval, Around Brody lemma, arXiv
1703.01850, §1.
-/

open Set Metric Filter Topology MvPolynomial SeveralVariables

variable {N : ℕ} {S Δ : Set (Fin N → ℂ)} {p q : Fin N → ℂ} {L : ℝ}

/-! ### The length of a step -/

/-- The hyperbolic distance from `0` to `a` in the unit disc, the length of one step of a chain, is
at least the Euclidean distance. -/
theorem KobayashiChain.norm_le_length {a : ℂ} (ha : ‖a‖ < 1) :
    ‖a‖ ≤ Real.log ((1 + ‖a‖) / (1 - ‖a‖)) := by
  -- Half the length is `artanh ‖a‖ = ‖a‖ + ‖a‖ ^ 3 / 3 + ⋯`.
  have half : ‖a‖ ≤ 1 / 2 * Real.log ((1 + ‖a‖) / (1 - ‖a‖)) := by
    simpa using Real.sum_range_le_log_div (norm_nonneg a) ha 1
  linarith [norm_nonneg a]

/-- The length of a step tends to `0` with its time `a`. -/
theorem KobayashiChain.tendsto_length :
    Tendsto (fun a : ℂ ↦ Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (𝓝 0) (𝓝 0) := by
  have continuous : ContinuousAt (fun a : ℂ ↦ Real.log ((1 + ‖a‖) / (1 - ‖a‖))) 0 := by
    fun_prop (disch := simp)
  simpa using continuous.tendsto

/-! ### Brody's criterion -/

/-- **Brody's theorem** for varieties. Let `S` be the set of nonzero common zeros of a family of
homogeneous polynomials. If every entire curve in the projective variety they define is constant,
then `S` is Kobayashi hyperbolic, and so hyperbolic modulo any set `Δ`. -/
theorem IsBrodyHyperbolic.isHyperbolicModulo {k : Type} [Field k] [Algebra k ℂ]
    {E : Set (MvPolynomial (Fin N) k)} (hE : ∀ P ∈ E, ∃ a, P.IsHomogeneous a)
    (hS : ∀ Y, Y ∈ S ↔ Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0) (no_curve : IsBrodyHyperbolic S) :
    IsHyperbolicModulo S Δ := by
  -- The set `S` is a closed cone `T` without its vertex.
  let T : Set (Fin N → ℂ) := {Y | ∀ P ∈ E, aeval Y P = 0}
  obtain rfl : S = T \ {0} := by simp [Set.ext_iff, T, hS, and_comm]
  have closed : IsClosed T := (zeroLocus_span E).subst (ComplexPoint.isClosed_zeroLocus _)
  have cone (Y) (hY : Y ∈ T) (c : ℂ) : c • Y ∈ T := fun P hP ↦ by
    simp [(hE P hP).choose_spec.aeval_smul_eq_pow_mul, hY P hP]
  -- Let arbitrarily short chains lead from `p` to a point `q` off its line. Take a linear form `φ`
  -- that is zero at `p` but not at `q`; it is continuous.
  refine fun p _ q hq short ↦ .inl (by_contra fun apart ↦ ?_)
  obtain ⟨φ, φ_q, φ_p⟩ := (ℂ ∙ p).exists_le_ker_of_notMem (v := q)
    (by simpa [Submodule.mem_span_singleton, eq_comm] using apart)
  lift φ to StrongDual ℂ (Fin N → ℂ) using trivial
  -- The function `ψ` on projective space grows by at most `C L` along a chain of length `L`.
  let ψ (x) := ‖φ x‖ / ‖x‖
  obtain ⟨C, hC, lipschitz⟩ := exists_norm_div_norm_le closed cone no_curve φ
  have grows {L x y} (chain : KobayashiChain (T \ {0}) L x y) : ψ y ≤ ψ x + C * L := by
    induction chain with
    | refl x c ne => exact (norm_apply_smul_div φ ne).trans_le (by simp [ψ])
    | step L x X a c hX maps ha ne _ ih =>
      have step : ψ (c • X a) ≤ ψ (X 0) + C * ‖a‖ :=
        (norm_apply_smul_div φ ne).trans_le (lipschitz X hX maps a)
      grw [step, ih, ← KobayashiChain.norm_le_length ha, mul_add, add_assoc]
  -- But it is zero at `p` and positive at `q`.
  have start : ψ p = 0 := div_eq_zero_iff.2 (.inl (by simpa using φ_p))
  have pos : 0 < ψ q := div_pos (norm_pos_iff.2 φ_q) (norm_pos_iff.2 hq.2)
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt pos C
  obtain ⟨L, lt, chain⟩ := short ε hε
  exact small.not_ge (by grw [grows chain, start, zero_add, lt])

/-! ### Short chains in a hyperbolic set -/

/-- Let `S` be hyperbolic modulo `Δ`, and let `χ` be a map to `S` that is analytic at `o`.
If `p ∈ S` lies outside `Δ` and `χ o` is not on its line, then no short chain leads from `p`
to `χ e` for `e` near `o`. -/
theorem IsHyperbolicModulo.eventually_not_chain (h : IsHyperbolicModulo S Δ) (hp : p ∈ S)
    (off : p ∉ Δ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {χ : E → Fin N → ℂ}
    {o : E} (hχ : AnalyticAt ℂ χ o) (maps : ∀ e, χ e ∈ S) (apart : ∀ c : ℂ, χ o ≠ c • p) :
    ∀ᶠ u : ℝ × E in 𝓝 0 ×ˢ 𝓝 o, ¬KobayashiChain S u.1 p (χ u.2) := by
  -- No chain of length below some `ε > 0` leads to `χ o`. Take `b ≠ 0` of length below `ε`.
  obtain ⟨ε, hε, long⟩ : ∃ ε > 0, ∀ L < ε, ¬KobayashiChain S L p (χ o) := by
    by_contra! short
    obtain ⟨c, eq⟩ := (h p hp _ (maps o) short).resolve_right fun mem ↦ off mem.1
    exact apart c eq
  obtain ⟨b, hb : b ≠ 0, short, small⟩ := (dense_compl_singleton (0 : ℂ)).inter_nhds_nonempty
    ((KobayashiChain.tendsto_length.eventually_lt_const hε).and (ball_mem_nhds 0 one_pos))
  -- For `e` near `o`, the line that goes from `e` to `o` in the time `b` gives a disc in `S`.
  let line (e : E) (τ : ℂ) := e + (τ / b) • (o - e)
  have shrinks (τ : ℂ) : Tendsto line.uncurry (𝓝 (o, τ)) (𝓝 o) :=
    Continuous.tendsto' (by fun_prop) _ o (by simp [line])
  have inside : ∀ᶠ e in 𝓝 o, ∀ τ ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ χ (line e τ) :=
    (isCompact_closedBall 0 1).eventually_forall_of_forall_eventually fun τ _ ↦
      (shrinks τ).eventually hχ.eventually_analyticAt
  filter_upwards [(eventually_lt_nhds (sub_pos.2 short)).prod_mk inside]
    with ⟨L, e⟩ ⟨lt, inside⟩ chain
  have disc : DifferentiableOn ℂ (χ ∘ line e) (ball 0 1) := fun τ hτ ↦
    ((inside τ hτ.out.le).differentiableAt.comp τ (by fun_prop)).differentiableWithinAt
  -- It extends a short chain to `χ e` to one of length below `ε` to `χ o`.
  have longer := KobayashiChain.step L p _ b 1 disc (fun _ _ ↦ maps _)
    (mem_ball_zero_iff.1 small) one_ne_zero (by simpa [line] using chain)
  exact long _ (lt_sub_iff_add_lt.1 lt) (by simpa [line, hb] using longer)
