import Lib.Theta.NullCone.FourierExpansion
import Lib.Theta.NullCone.Basic

/-!
# Siegel's vanishing theorem

This file proves, with an explicit bound, that a Siegel modular form which vanishes to high order at
all cusps is zero (`IsModularForm.eq_zero_iff`). The genus is `g = |ι|`, and `Im τ ≥ 1 / (2 h)` at
reduced points, where `h = reductionConstant g`. A form `F` is given with its translates under
`Sp(2g, ℤ)` (`IsModularForm`). Let `thetaMax` be the maximum of the theta constants over all real
characteristics; it is at least one everywhere, and bounded near reduced points. A bound `S` for the
translates at reduced points gives the bound `S` times a power of `thetaMax` everywhere
(`IsModularForm.norm_div_le`). If the first terms of the Fourier series are missing, the maximum
principle along the lines `τ + t · 1` improves `S` by a factor less than one, so the best `S` is
zero. Polynomials in the theta nulls, the theta constants of level `M`, and their gradients are
bounded at reduced points. In `Lib.Theta.NullCone.ModularFamily` the theorem turns the relations
between modular forms into a finite linear system.

Reference: Siegel's theorem (for cusp forms of full level) as in Poor, Yuen, Linear dependence among
Siegel modular forms, 2000, introduction.
-/

open Complex Function.Periodic Matrix MvPolynomial
open scoped Real

noncomputable section

namespace SiegelSpace

variable {ι : Type} [Fintype ι] {M B m : ℕ} {τ : SiegelSpace ι} {S : ℝ}

local notation "g" => Fintype.card ι
local notation "h" => reductionConstant g

/-! ### Fourier series at reduced points -/

/-- Let `τ` be reduced and `|q| = exp (π / (4 h M²))`, where `h` is the reduction constant of the
genus `g`. Write `q = exp (π i t / M²)`. Then `τ' = τ + t · 1` lies in Siegel space, the theta
constants there are at most `(36 h) ^ g`, and the monomial of `T` has the further factor
`q ^ tr T`. -/
theorem IsReduced.exists_fourierMonomial_eq_mul [NeZero M] (reduced : τ.IsReduced) {q : ℂ}
    (norm_eq : ‖q‖ = Real.exp (π / (4 * h * M ^ 2))) :
    ∃ τ' : SiegelSpace ι, τ'.thetaMax ≤ (36 * h) ^ g ∧
      ∀ T : FourierExponent ι, τ'.fourierMonomial M T = τ.fourierMonomial M T * q ^ T.1.trace := by
  -- We have `Im t = -1 / (4 h)`, so the bound `Im τ ≥ 1 / (2 h)` is halved.
  classical
  have h_pos := reductionConstant_pos g
  have M_ne := NeZero.ne M
  have q_ne : q ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_eq norm_eq.symm)
  let t := invQParam (2 * M ^ 2) q
  have t_im : t.im = -(4 * h : ℝ)⁻¹ := by simp [t, im_invQParam, norm_eq, field]
  have im_eq : (τ.val + t • 1).map im = τ.imPart - (4 * h : ℝ)⁻¹ • 1 := by
    ext j k
    by_cases eq : j = k <;> simp [imPart, eq, t_im, sub_eq_add_neg]
  have lower (v : ι → ℝ) : v ⬝ᵥ v ≤ 4 * h * (v ⬝ᵥ (τ.val + t • 1).map im *ᵥ v) := by
    simp [im_eq, sub_mulVec, smul_mulVec, mul_sub, field]
    linear_combination 2 * reduced.dotProduct_le v
  have symm := τ.isSymm.add (isSymm_one.smul t)
  have posDef : ((τ.val + t • 1).map im).PosDef :=
    .of_dotProduct_mulVec_pos (symm.map im) fun v hv ↦
    pos_of_mul_pos_right ((dotProduct_self_star_pos_iff.2 hv).trans_le (lower v)) (by positivity)
  let τ' : SiegelSpace ι := ⟨_, symm, posDef⟩
  refine ⟨τ', ?_, fun T ↦ ?_⟩
  · exact (τ'.thetaMax_le_of_imPart_lower_bound (mod_cast by lia) lower).trans_eq (by ring)
  · -- The exponent grows by `π i t tr T / M²`.
    have cast : (T.1.map Int.cast).trace = (T.1.trace : ℂ) := by simp [trace]
    rw [← qParam_right_inv (show (2 * M ^ 2 : ℝ) ≠ 0 by positivity) q_ne]
    simp [fourierMonomial, τ', t, qParam, mul_add, ← exp_int_mul, ← exp_add, cast]
    ring_nf

/-- High order of vanishing improves a bound by the factor `e` at reduced points. Let
`|F| ≤ S thetaMax ^ m`, where `thetaMax` is the largest theta constant in modulus. Let the Fourier
series of `F` have no term whose exponent has trace at most `B ≥ 4 h M² (36 h g m + 1)`. Then
`|F| ≤ S / e` at reduced points. -/
theorem HasFourierSeries.norm_le_of_isReduced [NeZero M] {F : SiegelSpace ι → ℂ} {a}
    (hF : HasFourierSeries M F a) (order : ∀ T : FourierExponent ι, T.1.trace ≤ B → a T = 0)
    (large : 4 * h * M ^ 2 * (36 * h * g * m + 1) ≤ B)
    (bound : ∀ τ, ‖F τ‖ / τ.thetaMax ^ m ≤ S) (reduced : τ.IsReduced) :
    ‖F τ‖ ≤ S * Real.exp (-1) := by
  -- As a function of `q = exp (π i t / M²)`, `F (τ + t · 1)` is `q ^ B` times a power series `f`.
  -- Apply the maximum principle to `f` on a disc of radius `R > 1`, which contains `q = 1`.
  have nonneg : 0 ≤ S := le_trans (by positivity [τ.thetaMax_pos]) (bound τ)
  have h_pos := reductionConstant_pos g
  let R := Real.exp (π / (4 * h * M ^ 2))
  have M_ne := NeZero.ne M
  have one_lt : 1 < R := Real.one_lt_exp_iff.2 (by positivity)
  let term (T) (q : ℂ) := a T * τ.fourierMonomial M T * q ^ (T.1.trace - B).toNat
  -- On the circle the series sums to `F τ' / q ^ B`, with `τ' = τ + t · 1`.
  have circle {q : ℂ} (norm_eq : ‖q‖ = R) : ∃ τ' : SiegelSpace ι, τ'.thetaMax ≤ (36 * h) ^ g ∧
      HasSum (term · q) (F τ' / q ^ B) := by
    obtain ⟨τ', max_le, monomial_eq⟩ := reduced.exists_fourierMonomial_eq_mul norm_eq
    refine ⟨τ', max_le, ((hF τ').div_const _).congr_fun fun T ↦ ?_⟩
    obtain low | high := le_or_gt T.1.trace B
    · simp [term, order T low]
    · have q_ne : q ≠ 0 := norm_pos_iff.1 (by linarith)
      simp only [term, monomial_eq, ← zpow_natCast, Int.toNat_sub_of_le high.le, zpow_sub₀ q_ne]
      ring
  -- The series at `q = R` majorises `f` on the disc.
  obtain ⟨_, -, majorant⟩ := circle (q := R) (Complex.norm_of_nonneg (by positivity))
  have term_le (T q) (hq : q ∈ Metric.closedBall 0 R) : ‖term T q‖ ≤ ‖term T R‖ := by
    simp only [term, norm_mul, norm_pow]
    grw [mem_closedBall_zero_iff.1 hq, norm_real, ← Real.le_norm_self R]
  have holomorphic : DiffContOnCl ℂ (∑' T, term T ·) (Metric.ball 0 R) := .mk_ball
    (differentiableOn_tsum_of_summable_norm majorant.summable.norm (by fun_prop) Metric.isOpen_ball
      fun T q hq ↦ term_le T q (Metric.ball_subset_closedBall hq))
    (continuousOn_tsum (by fun_prop) majorant.summable.norm term_le)
  have value : ∑' T, term T 1 = F τ := by simpa [term] using (hF τ).tsum_eq
  suffices ∀ q ∈ frontier (Metric.ball 0 R), ‖∑' T, term T q‖ ≤ S * Real.exp (-1) from
    value ▸ norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball holomorphic this
      (subset_closure (by simpa))
  intro q hq
  have norm_eq : ‖q‖ = R := by simpa using Metric.frontier_ball_subset_sphere hq
  obtain ⟨τ', max_le, series⟩ := circle norm_eq
  -- There `|F τ'| ≤ S (36 h) ^ (g m)`, and `R ^ B` outweighs this power.
  have value_le : ‖F τ'‖ ≤ S * τ'.thetaMax ^ m :=
    (div_le_iff₀ (pow_pos τ'.thetaMax_pos m)).1 (bound τ')
  have gain : Real.exp (36 * h * g * m + 1) ≤ R ^ B := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    grw [← large, ← Real.two_le_pi]
    simp [field]
  calc _ = ‖F τ'‖ / R ^ B := by simp [series.tsum_eq, norm_eq]
    _ ≤ S * (Real.exp (36 * h) ^ g) ^ m / Real.exp (36 * h * g * m + 1) := by
        grw [value_le, max_le, gain, (lt_add_one _).trans_le (Real.add_one_le_exp (36 * h))]
        exact τ'.thetaMax_pos.le
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_assoc, ← Real.exp_sub]
        ring_nf

/-! ### Modular forms -/

/-- The jet of the theta nulls: the values at `z = 0` of the theta functions of level `M` (index
`(c, none)`), and `M / (2 π i)` times their derivatives in `z j` (index `(c, some j)`). -/
def thetaNullJet (τ : SiegelSpace ι) (M : ℕ) (i : ThetaChar ι M × Option ι) : ℂ :=
  τ.weightedTheta (i.2.elim 1 (M • X ·)) i.1.toReal 0

/-- Finitely many polynomials in the theta nulls and their gradients have a common bound at reduced
points. -/
theorem exists_norm_eval_thetaNullJet_le {α : Type} [Fintype α]
    (Q : α → MvPolynomial (ThetaChar ι M × Option ι) ℂ) :
    ∃ S > 0, ∀ i (τ : SiegelSpace ι), τ.IsReduced → ‖eval (τ.thetaNullJet M) (Q i)‖ ≤ S := by
  -- On reduced points `Im τ` is bounded below, so each weighted theta series has a summable
  -- majorant that does not depend on `τ`. So the jets lie in a compact set.
  have bounded (i) : ∃ r, ∀ τ : SiegelSpace ι, τ.IsReduced → ‖τ.thetaNullJet M i‖ ≤ r := by
    let s := (2 * h : ℝ)
    have pos : 0 < s := by positivity [reductionConstant_pos g]
    obtain ⟨b, summable, majorises⟩ := exists_summable_majorant_of_le_imPart
      (i.2.elim 1 (M • X ·)) (inv_pos.2 pos) ‖(i.1.toReal, (0 : ι → ℂ))‖
    refine ⟨∑' v, b v, fun τ reduced ↦ ?_⟩
    have le_imPart (v : ι → ℝ) : s⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ τ.imPart *ᵥ v :=
      (inv_mul_le_iff₀ pos).2 (reduced.dotProduct_le v)
    exact tsum_of_norm_bounded summable.hasSum (majorises τ _ _ le_imPart le_rfl)
  choose r jet_le using bounded
  have compact : IsCompact (Set.univ.pi fun i ↦ Metric.closedBall (0 : ℂ) (r i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall ..
  obtain ⟨S, pos, le⟩ :=
    (compact.image (continuous_pi fun i ↦ (Q i).continuous_eval)).isBounded.exists_pos_norm_le
  exact ⟨S, pos, fun i τ reduced ↦ (norm_le_pi_norm _ i).trans
    (le _ ⟨_, fun j _ ↦ by simpa using jet_le j τ reduced, rfl⟩)⟩

variable [DecidableEq ι]

variable (m) in
/-- The function `F` is a modular form of weight `m / 2` with the translates `G γ`, for `γ` in
`Sp(2g, ℤ)`: we have `F τ = j G γ (γ τ)` with `|j| = |κ(γ, τ)| ^ m`, where `κ` is the theta
multiplier. Only the modulus of `j` is fixed, so any multiplier system is allowed. The translates of
a monomial of degree `m` in the theta nulls of an even level are again such monomials. -/
def IsModularForm {E : Type} [SMul ℂ E] (F : SiegelSpace ι → E)
    (G : symplecticGroup ι ℤ → SiegelSpace ι → E) : Prop :=
  ∀ γ τ, ∃ j : ℂ, ‖j‖ = ‖τ.thetaMultiplier γ‖ ^ m ∧ F τ = j • G γ (γ • τ)

namespace IsModularForm

/-- A form of degree `k` in the components of a vector-valued modular form of weight `m / 2`, which
share the factor `j`, is a modular form of weight `m k / 2`. -/
protected theorem eval {κ : Type} {f : SiegelSpace ι → κ → ℂ} {t} (hf : IsModularForm m f t)
    {P : MvPolynomial κ ℂ} {k} (hP : P.IsHomogeneous k) :
    IsModularForm (m * k) (fun τ ↦ eval (f τ) P) fun γ τ ↦ eval (t γ τ) P := fun γ τ ↦ by
  obtain ⟨j, modulus, law⟩ := hf γ τ
  exact ⟨j ^ k, by rw [norm_pow, modulus, pow_mul], by simp [law, hP.eval_smul]⟩

variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E] {F : SiegelSpace ι → E} {G}
  (hF : IsModularForm m F G)
include hF

/-- The invariant norm `|F| / thetaMax ^ m` of a form at `τ` is that of its translate at `γ τ`,
because `thetaMax` transforms by the factor `|κ|`. -/
theorem norm_div_eq (γ τ) : ‖F τ‖ / τ.thetaMax ^ m = ‖G γ (γ • τ)‖ / (γ • τ).thetaMax ^ m := by
  obtain ⟨j, modulus, law⟩ := hF γ τ
  simp [law, norm_smul, modulus, τ.thetaMax_smul γ, mul_pow, mul_div_mul_left,
    thetaMultiplier_ne_zero]

/-- If the translates of a modular form of weight `m / 2` are at most `S` at reduced points, the
form is at most `S thetaMax ^ m` everywhere, because `thetaMax ≥ 1`. -/
theorem norm_div_le (bound : ∀ γ τ, τ.IsReduced → ‖G γ τ‖ ≤ S) (τ) :
    ‖F τ‖ / τ.thetaMax ^ m ≤ S := by
  obtain ⟨γ, reduced⟩ := τ.exists_isReduced_smul
  grw [hF.norm_div_eq γ, ← one_le_thetaMax, one_pow, div_one, bound γ _ reduced]

end IsModularForm

/-- **Siegel's vanishing theorem.** Let the translates of a modular form of weight `m / 2` be
bounded at reduced points. The form is zero if and only if their Fourier series have no term whose
exponent has trace at most `B`, where `B ≥ 4 h M² (36 h g m + 1)`. Here `g` is the genus, `h` the
reduction constant and `M` the level of the series. -/
theorem IsModularForm.eq_zero_iff [NeZero M] {F : SiegelSpace ι → ℂ} {G} (hF : IsModularForm m F G)
    {C : ℝ} (bounded : ∀ γ τ, τ.IsReduced → ‖G γ τ‖ ≤ C)
    {a : _ → FourierExponent ι → ℂ} (series : ∀ γ, HasFourierSeries M (G γ) (a γ))
    (large : 4 * h * M ^ 2 * (36 * h * g * m + 1) ≤ B) :
    F = 0 ↔ ∀ γ (T : FourierExponent ι), T.1.trace ≤ B → a γ T = 0 := by
  refine ⟨fun zero γ T _ ↦ ?_, fun order ↦ ?_⟩
  · -- The translates of zero are zero.
    have translate_zero : G γ = 0 := funext <| (MulAction.surjective γ).forall.2 fun τ ↦ by
      simpa [zero, (thetaMax_pos _).ne'] using (hF.norm_div_eq γ τ).symm
    exact congrFun ((series γ).eq_zero_iff.1 translate_zero) T
  -- The supremum `S` of `|F| / thetaMax ^ m` is that of each translate too. So `S / e` bounds the
  -- translates at reduced points, which gives `S ≤ S / e`.
  let S := ⨆ τ, ‖F τ‖ / τ.thetaMax ^ m
  have bound (τ) : ‖F τ‖ / τ.thetaMax ^ m ≤ S :=
    le_ciSup ⟨C, Set.forall_mem_range.2 (hF.norm_div_le bounded)⟩ τ
  have translate_le (γ) : ∀ τ, ‖G γ τ‖ / τ.thetaMax ^ m ≤ S :=
    (MulAction.surjective γ).forall.2 fun τ ↦ (hF.norm_div_eq γ τ).ge.trans (bound τ)
  have improved : S ≤ S * Real.exp (-1) := ciSup_le <| hF.norm_div_le fun γ _ ↦
    (series γ).norm_le_of_isReduced (order γ) large (translate_le γ)
  have nonpos : S ≤ 0 := by nlinarith [Real.exp_lt_one_iff.2 neg_one_lt_zero]
  ext τ
  simpa [div_le_iff₀ (pow_pos τ.thetaMax_pos m)] using (bound τ).trans nonpos

end SiegelSpace

end
