import Lib.MixedDomain.Reduction.Near
import Lib.MixedDomain.Theta.Coord

/-!
# Sections of the theta line bundle

Let `M` be a mixed Shimura datum; its domain `X × V_ℝ × W_ℂ` has points `x = (y, v, s)`. The theta
functions are sections of a line bundle with a hermitian metric: in the holomorphic frame a section
is a function `h`, of norm `|h| exp (-ϱ)` with `ϱ = Re logFactor`. This file makes the metric
smaller at the boundary (`metric`), so that each holomorphic function of moderate growth, such as a
theta coordinate, is bounded for a power of it (`mem_sections_of_norm_le`).

An integral automorphism changes the metric by the modulus of a holomorphic function
(`exists_metric_smul_eq`), and at small points the metric is not small
(`SizeLE.one_le_two_pow_mul_metric`). The count of sections in `Lib.MixedDomain.Model.Degree` uses
both facts.
-/

open ChartedSet Complex Matrix Set
open scoped NNReal Real

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {S : Set M.Point} {x : M.Point} {σ : GrowthScale} {s w : ℕ}

/-- **The curvature of the theta line bundle is invariant.** Let `ϱ = Re logFactor`, so that
`exp (-ϱ)` is the norm of the holomorphic frame. For each automorphism `a` the function `ϱ ∘ a - ϱ`
is the real part of a holomorphic function. -/
theorem exists_re_logFactor_smul_eq (a : M.Aut) :
    ∃ φ, M.IsHolomorphic φ ∧ ∀ x, (M.logFactor (a • x)).re = (M.logFactor x).re + (φ x).re := by
  -- The line bundle is covered by the domain of the datum `M'` whose bracket is the polarisation.
  -- There `logFactor` is `2 π i (s - σ)` for the toric coordinate `σ`, and `a` acts by an
  -- automorphism `a'`.
  let M' : PolarizedMixedDatum n α Unit :=
    { M with
      ε o := o.elim 1 0
      ε_none := rfl
      natAbs_ε_le o := by cases o <;> simp [natAbs_one_apply_le]
      commute_ε i o := by cases o <;> simp }
  let a' : M'.Aut := { a with m := 0, commute_ε o := by cases o <;> simp [M'] }
  have base := M.pure.base_mem_domain
  let σ (q : M'.Point) := q.centralCoord M.pure.base
  have factor (q : M'.Point) : M'.logFactor q = 2 * π * I * (q.s () - σ q ()) := by
    simp [logFactor, σ, Point.centralCoord, pairing_eq_sub, M']
    ring
  -- The section `lift` given by `σ = 0` is holomorphic. Read `σ` on its image under `a'`.
  let lift (x : M.Point) : M'.Point := .mk x.y x.v (-σ (.mk x.y x.v 0))
  have zero (x) : σ (lift x) = 0 := by simp [σ, lift, Point.centralCoord, Point.abelianFibreCoord]
  refine ⟨fun x => -2 * π * I * σ (a' • lift x) (), ⟨fun {_ _ _ f Ω} hf => ?_⟩, fun x => ?_⟩
  · have fibre : AnalyticOnNhd ℂ (fun w => (f w).abelianFibreCoord M.pure.base) Ω :=
      (Point.isHolomorphic_abelianFibreCoord base).analyticOnNhd_comp hf
    have lifted : M'.IsHolomorphicMap (lift ∘ f) Ω :=
      isHolomorphicMap_of_analyticOnNhd hf.pure fibre (funext (zero <| f ·) ▸ analyticOnNhd_const)
    have toric : M'.IsHolomorphic (σ · ()) :=
      (Point.isHolomorphic_centralCoord (M := M') base).linear_comp (.proj ())
    exact analyticOnNhd_const.mul (toric.analyticOnNhd_comp (lifted.smul a'))
  · -- The factors at `x` and `a • x` are those at the points above, and `a'` keeps `Im s`.
    change (M'.logFactor (a' • lift x)).re = (M'.logFactor (lift x)).re + _
    have shift : ((a' • lift x).s ()).im = ((lift x).s ()).im := by simp
    simp [factor, zero, shift, -Aut.s_smul]
    ring

variable (M)

/-- For fixed `v` and `s` the factor `exp (π i E (v, ζ))` that takes the holomorphic theta
coordinates of `(y, v, s)` to the unitary ones is a holomorphic function of `y`. -/
theorem isHolomorphic_exp_neg_logFactor (v s) :
    M.pure.IsHolomorphic fun y => exp (-M.logFactor (.mk y v s)) :=
  -- For fixed `v` the exponent `logFactor` is a linear form in `ζ`.
  have linear : M.IsHolomorphic fun p =>
      ((-π * I) • bilinForm (-J _ ℤ) (ofReal ∘ v)) (p.abelianFibreCoord M.pure.base) :=
    (Point.isHolomorphic_abelianFibreCoord M.pure.base_mem_domain).linear_comp _
  ⟨fun hy => ((linear.comp_mk v s).analyticOnNhd_comp hy).neg.cexp⟩

/-- The metric `exp (-λ) √K` on the trivial line bundle, where `λ = fibreSize` is the size along the
fibres and `√K = kernelMetric` is the invariant metric that defines Petersson norms on the pure
domain. -/
def metric (x : M.Point) : ℝ≥0 :=
  .mk (Real.exp (-x.fibreSize) * M.pure.kernelMetric x.y) (by positivity)

/-- The sections of degree `w` on `S`: the holomorphic functions `f` such that `|f| metric ^ w` is
bounded. The projective coordinates `θ` of a model are examples. -/
abbrev sections (S : Set M.Point) (w : ℕ) : Submodule ℂ (M.Point → ℂ) :=
  bounded S Point.coord M.metric w

/-- The holomorphic theta coordinates of `x = (y, v, s)` are at most `exp (9 λ)` times the largest
theta constant of the torus over `y`, where `λ = fibreSize x` is the size of `x` along the
fibres. -/
theorem norm_thetaCoord_le (hx : x ∈ M.domain) (i) :
    ‖M.thetaCoord x i‖ ≤ Real.exp (9 * x.fibreSize) * (M.τ x.y).thetaMax := by
  -- The size `λ` bounds both `Re logFactor` and `‖Im s‖`, and `2 π ≤ 8`.
  have := (M.τ x.y).thetaMax_pos
  grw [norm_thetaCoord_le_exp_mul, Point.re_logFactor_le_fibreSize, neg_im_character_le,
    Real.pi_le_four, Point.norm_im_le_fibreSize hx]
  exact le_of_eq (by ring_nf)

open scoped Matrix.Norms.Elementwise in
/-- The largest theta constant of the torus over `y` is `O((1 + ‖y‖) ^ g)`, where `g` is the
dimension of the tori. -/
theorem exists_thetaMax_le :
    ∃ C ≥ 0, ∀ y ∈ M.pure.domain, (M.τ y).thetaMax ≤ C * (1 + ‖y‖) ^ Fintype.card α := by
  -- The complex structure `-2 ρ(y)` is linear in `y`, so its entries are `O(‖y‖)`.
  obtain ⟨C, -, rep_le⟩ :=
    SemilinearMapClass.bound_of_continuous (M.rep ℝ) (M.rep ℝ).continuous_of_finiteDimensional
  have entry_le {y} (hy : y ∈ M.pure.domain) (i j) :
      |(M.τ y).complexStructure i j| ≤ ⌈2 * C⌉₊ * ‖y‖ :=
    calc _ = 2 * ‖M.rep ℝ y i j‖ := by simp [M.complexStructure_eq hy]
      _ ≤ _ := by grw [norm_apply_le_norm, rep_le, ← Nat.le_ceil, mul_assoc]
  exact ⟨_, by positivity, fun y hy =>
    (M.τ y).thetaMax_le_mul_one_add_pow (norm_nonneg _) (entry_le hy)⟩

/-- For fixed `v` and `s` the unitary coordinates are holomorphic of polynomial growth in `y`. -/
theorem unitaryCoord_mem_growthLE (v s i) :
    (fun y => M.unitaryCoord (.mk y v s) i) ∈ M.pure.growthLE (Fintype.card α) := by
  obtain ⟨C, -, bound⟩ := M.exists_thetaMax_le
  refine HermitianDatum.mem_growthLE_of_le ?_ (Real.exp (2 * π * -(character ℂ i.1 s).im) * C)
    fun y hy => ?_
  · -- They are the theta coordinates times `exp (-logFactor)`.
    convert (M.isHolomorphic_exp_neg_logFactor v s).mul ((M.isHolomorphic_coord i).comp_mk v s)
      using 2
    simp [thetaCoord, exp_neg]
  · grw [norm_unitaryCoord_le_exp_mul, Point.y_mk, Point.s_mk, bound y hy, mul_assoc _ C]

variable {M}

/-- An integral automorphism changes the metric by the modulus of a holomorphic function. -/
theorem exists_metric_smul_eq (a : M.Aut) :
    ∃ u, M.IsHolomorphic u ∧ ∀ x ∈ M.domain, M.metric x = M.metric (a • x) * ‖u x‖ := by
  -- Take `u = exp (φ) j`, where `Re φ = ϱ ∘ a - ϱ` and `j` is the automorphy factor.
  obtain ⟨φ, hφ, re_eq⟩ := exists_re_logFactor_smul_eq a
  let j := M.pure.automorphyFactor ((a.γ.1.1.map (↑)).map ofReal)
  have holomorphic : M.IsHolomorphic fun x => exp (φ x) * j x.y := hφ.exp.mul
    ⟨fun hf => hf.pure.analyticOnNhd_automorphyFactor fun _ _ => analyticOnNhd_const⟩
  refine ⟨_, holomorphic, fun x hx => ?_⟩
  have kernel : M.pure.kernelMetric (a • x).y * ‖j x.y‖ = M.pure.kernelMetric x.y :=
    a.isRealAut.kernelMetric_mul_norm_automorphyFactor hx
  have size : (a • x).fibreSize = x.fibreSize + (φ x).re := by
    rw [Point.fibreSize, a.im_s_smul, re_eq, Point.fibreSize]
    ring
  rw [metric, metric, NNReal.coe_mk, NNReal.coe_mk, ← kernel, size]
  simp [norm_exp, Real.exp_add, Real.exp_neg, field]

theorem metric_le_one (hx : x ∈ M.domain) : (M.metric x : ℝ) ≤ 1 :=
  (mul_le_of_le_one_right (by positivity) (M.pure.kernelMetric_le_one hx)).trans
    (by simpa using zero_le_one.trans (Point.one_le_fibreSize hx))

/-- As the metric is at most one, a section of degree `w` is one of each larger degree. -/
theorem sections_mono (subset : S ⊆ M.domain) {w'} (le : w ≤ w') :
    M.sections S w ≤ M.sections S w' :=
  fun _ => .imp_right <| .imp fun _ bound x hx => by
    grw [pow_le_pow_of_le_one (by positivity) (metric_le_one (subset hx)) le, bound x hx]

/-- **Functions of moderate growth are sections.** A holomorphic function that is at most a constant
times `exp (c λ) (1 + ‖y‖) ^ j`, where `λ = fibreSize`, is a section of each degree `w ≥ c, j`. -/
theorem mem_sections_of_norm_le (subset : S ⊆ M.domain) {G}
    (hG : ChartedSet.IsHolomorphic S Point.coord G) (C : ℝ) {c j : ℕ} (hc : c ≤ w) (hj : j ≤ w)
    (growth : ∀ x ∈ S, ‖G x‖ ≤ C * (Real.exp (c * x.fibreSize) * (1 + ‖x.y‖) ^ j)) :
    G ∈ M.sections S w := by
  -- The metric cancels `exp λ`, and `√K (1 + ‖y‖)` is bounded.
  obtain ⟨B, kernel_le⟩ := M.pure.exists_kernelMetric_mul_le
  refine ⟨hG, |C| * B ^ w, fun x hx => ?_⟩
  have one_le := Point.one_le_fibreSize (subset hx)
  calc ‖G x‖ * M.metric x ^ w
    _ ≤ |C| * (Real.exp (w * x.fibreSize) * (1 + ‖x.y‖) ^ w) * M.metric x ^ w := by
      grw [growth x hx, le_abs_self C, hc, hj]
      simp
    _ = |C| * (M.pure.kernelMetric x.y * (1 + ‖x.y‖)) ^ w := by
      simp [metric, Real.exp_neg, Real.exp_nat_mul, mul_pow, field]
    _ ≤ |C| * B ^ w := by grw [kernel_le _ (subset hx)]

/-- **The metric is not small at small points.** Let the term `σ s` of a fast-growing sequence bound
the norm of `x`, and let `σ.dim s` bound the size of the datum. Then the metric at `x` is at least
`2 ^ (-σ (s + 40))`. -/
theorem SizeLE.one_le_two_pow_mul_metric (size : M.SizeLE (σ.dim s)) (hx : x ∈ M.domain)
    (x_le : ‖x‖ ≤ σ s) : (1 : ℝ) ≤ 2 ^ σ (s + 40) * M.metric x :=
  -- The inverse of `√K` and the size along the fibres are at most `σ (s + 33)`.
  calc (1 : ℝ)
    _ ≤ σ (s + 33) * M.pure.kernelMetric x.y := by
      grw [M.pure.one_le_mul_kernelMetric size.pure.sizeIn size.norm_base_le hx]
      gcongr
      small [size.pure.dim_le, (Point.norm_le_iff.1 x_le).1]
    _ = Real.exp x.fibreSize * σ (s + 33) * M.metric x := by simp [metric, Real.exp_neg, field]
    _ ≤ 2 ^ σ (s + 40) * M.metric x := by
      have exp_le : Real.exp (σ (s + 33)) ≤ 2 ^ σ (s + 35) := Real.exp_le_two_pow (by small)
      grw [size.fibreSize_le hx x_le, exp_le]
      gcongr
      norm_cast
      small

end PolarizedMixedDatum
