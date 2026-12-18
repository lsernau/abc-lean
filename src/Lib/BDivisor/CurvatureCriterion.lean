import Lib.BDivisor.Mass
import Lib.Complex.RiemannDomain.Regularization
import Lib.Complex.Multivalued.Growth

/-!
# A weight of positive curvature makes a divisor big

This file proves an analytic criterion for bigness. Let `K` be a function field over a countable
`k ⊆ ℂ`, and `M` an affine model that is finite and étale over `Δ ≠ 0` in `𝔸ⁿ`. A b-divisor is a
divisor on all models at once; a family `S` of regular functions defines one, the pull-back `[S]` of
a hyperplane. A weight on `D` is a function at most `log ‖S‖ - log ‖T‖ + C`, for two families with
`[S] - [T] = D` (`IsWeightOn`).

Let the weight `w` on `D` be an upper semicontinuous viscosity subsolution of `det (∂∂̄ w) = exp w`
(`MongeAmpereGE`). If `w` is bounded below near some point, then `D` is big: some multiple has
sections after any fixed divisor is subtracted (`IsWeightOn.isBig_of_mongeAmpereGE`). Indeed `w` is
plurisubharmonic, Kiselman's regularisation gives weights on divisors close to `D` that are
semiconvex subsolutions on a fixed open set, and their mass bounds the volume from below
(`Lib.BDivisor.Mass`). The criterion yields pluricanonical forms in
`New.GeneralType.Hyperbolic.Bigness` and `Lib.Complex.Curvature.Volume`.

Reference: after Boucksom, On the volume of a line bundle, 2002, Thm 1.2(i).
-/

open Filter Metric SeveralVariables FunctionField CartierBDivisor Topology Real Set MeasureTheory
  ComplexPoint

namespace EtaleModel

variable {k K J : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] [Fintype J]
  {n : ℕ} {ξ : Fin n → K} {M : EtaleModel k ξ} {y : J → M.ring}

/-- If a finite family `y` of regular functions has no common zero, then its potential is the real
function `log ‖y‖`. -/
theorem isPotential_log (hy : ∀ x : M.Point, 0 < ‖x ∘ y‖) :
    M.IsPotential (fun x ↦ (log ‖x ∘ y‖ : ℝ)) (hyperplaneDivisor k (y · : J → K)) := by
  simpa only [ENNReal.log_enorm_of_ne_zero (norm_pos_iff.1 (hy _))] using
    IsPotential.intro y fun zero ↦ by simp_all [funext_iff]

/-! ### The radius of sheets -/

variable (M) in
/-- Let `M` be finite and étale over `Δ ≠ 0`, with coordinates `ξ`. The exhaustion
`2 + ‖ξ‖ + 1 / |Δ(ξ)|` is at most the maximum norm of some family of regular functions. -/
theorem exists_exhaustion_le_norm : ∃ z : Option (Option (Fin n)) → M.ring, ∀ x : M.Point,
    M.discr.exhaustion (M.etale.domain x) ≤ ‖x ∘ z‖ := by
  -- Each of the three terms is at most the norm of `z = (2, 1 / Δ, ξ)`. Take `3 z`.
  obtain ⟨u, hu⟩ := M.finiteEtale.isUnit
  let z : Option (Option (Fin n)) → M.ring := (·.elim 2 (·.elim ↑u⁻¹ M.coord))
  refine ⟨3 • z, fun x ↦ ?_⟩
  have constant : 2 ≤ ‖x ∘ z‖ := by simpa [z, map_ofNat] using norm_le_pi_norm (x ∘ z) none
  have inverse : ‖x u‖⁻¹ ≤ ‖x ∘ z‖ := by simpa [z] using norm_le_pi_norm (x ∘ z) (some none)
  have coordinates : ‖M.etale.domain x‖ ≤ ‖x ∘ z‖ := pi_norm_comp_le (x ∘ z) (some ∘ some)
  have triple : ‖x ∘ (3 • z)‖ = 3 * ‖x ∘ z‖ := by
    simpa [Function.comp_def, map_ofNat] using! norm_smul (3 : ℂ) (x ∘ z)
  have value : x u = M.discr.aeval (M.etale.domain x) := hu ▸ MvPolynomial.comp_aeval_apply ..
  rw [MvPolynomial.exhaustion, ← value]
  linarith

/-- For a finite family `y` of regular functions there is a sheet radius `ρ` (`IsSheetRadius`): it
is continuous with values in `(0, 1]`, `-log ρ` is plurisubharmonic, and through each point `p`
passes a section `s p` of the projection over the ball of radius `ρ p`. Along it each `y t` changes
by at most `1`. Moreover `-log ρ` is a weight on some divisor `G`, that is, up to a constant it is
bounded above by the potential of a metric on `G`. -/
theorem exists_isSheetRadius (y : J → M.ring) : ∃ ρ s G, M.etale.domain.IsSheetRadius ρ s ∧
    M.IsWeightOn (fun x ↦ (-log (ρ x) : ℝ)) G ∧
    ∀ p, ∀ ζ ∈ ball (M.etale.domain p) (ρ p), ∀ t, dist (s p ζ (y t)) (p (y t)) ≤ 1 := by
  -- The `y t` are bounded by a power of the exhaustion `E`, so they vary slowly.
  let E (x : M.Point) := M.discr.exhaustion (M.etale.domain x)
  have growth : IsPolyBounded ⊤ (fun x : M.Point ↦ x ∘ y) E :=
    .pi fun t ↦ ComplexPoint.isPolyBounded_apply M.finiteEtale (y t)
  obtain ⟨e, sheets⟩ := M.etale.domain.exists_isSectionOn_norm_sub_le
    (ComplexPoint.isCoveringMapOn M.finiteEtale) (M.holomorphic_comp y) growth
  -- Take `ρ = ‖z‖⁻ᵉ`, for a family `z` of regular functions whose norm is at least `E`.
  obtain ⟨z, E_le : ∀ x, E x ≤ ‖x ∘ z‖⟩ := M.exists_exhaustion_le_norm
  have one_le (x : M.Point) : 1 ≤ ‖x ∘ z‖ := (M.discr.one_le_exhaustion _).trans (E_le x)
  have pos (x : M.Point) : 0 < ‖x ∘ z‖ := one_pos.trans_le (one_le x)
  choose s hs centre close using fun x ↦
    sheets (ComplexPoint.aeval_ne_zero M.finiteEtale x) (E_le x)
  have holomorphic : M.etale.domain.Holomorphic (· ∘ z) := M.holomorphic_comp z
  have psh : M.etale.domain.Plurisubharmonic (log ‖· ∘ z‖) := by
    simpa only [← ENNReal.log_ofReal_of_pos (pos _), ofReal_norm] using!
      fun x ↦ plurisubharmonicAt_log_enorm (holomorphic x)
  have radius : M.etale.domain.IsSheetRadius (fun x ↦ (‖x ∘ z‖ ^ e)⁻¹) s :=
    { continuous := (holomorphic.continuous.norm.pow e).inv₀ fun x ↦ (pow_pos (pos x) e).ne'
      pos x := by positivity [pos x]
      le_one x := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le x))
      plurisubharmonic := by simpa using psh.const_mul e.cast_nonneg
      isSectionOn := hs
      apply_self := centre }
  -- Finally `-log ρ = e log ‖z‖` is itself a potential, hence a weight.
  have potential := isPotential_log pos
  refine ⟨_, s, _, radius, .intro (potential.nsmul e) (potential.nsmul 0) 0 (by simp),
    fun p ζ hζ t ↦ (dist_le_pi_dist (s p ζ ∘ y) (p ∘ y) t).trans ?_⟩
  -- The rate `1 / ρ p` times the radius `ρ p` is `1`.
  grw [dist_eq_norm, close p ζ hζ, mem_ball_iff_norm.1 hζ, mul_inv_le_one]

variable {w : M.Point → EReal} {D : CartierBDivisor k K}

/-- **A weight is bounded on small sheets by another weight.** Let `f`, `g ≥ 0` be the potentials of
two finite families of regular functions, and `A`, `B` the pull-backs of a hyperplane by them.
Let `w` be a function on the complex points with `w ≤ f - g + C`. There are local sections `s x` of
the projection over balls of radius `ρ x` (`IsSheetRadius`) and a real function `u` such that `u x`
bounds `w` on the image of `s x`. Moreover `u` grows no faster than the potential of a metric on
`A - B` (`IsWeightOn`), and `-log ρ` no faster than one on some divisor `G`. These are the
hypotheses of the regularisation `RiemannDomain.IsSheetRadius.exists_convexOn`. -/
theorem IsPotential.exists_isWeightOn_forall_sheet_le {f g A B} (hf : M.IsPotential f A)
    (hg : M.IsPotential g B) (nonneg : ∀ x, 0 ≤ f x ∧ 0 ≤ g x) {C : ℝ}
    (bound : ∀ x, w x + g x ≤ f x + C) :
    ∃ ρ s G, ∃ u : M.Point → ℝ, M.etale.domain.IsSheetRadius ρ s ∧
      M.IsWeightOn (fun x ↦ (-log (ρ x) : ℝ)) G ∧ M.IsWeightOn (u ·) (A - B) ∧
        ∀ x, ∀ ζ ∈ ball (M.etale.domain x) (ρ x), w (s x ζ) ≤ u x := by
  -- The members of the families move by at most `1` on the sheets, so the norms at most double.
  obtain ⟨S, -⟩ := hf
  obtain ⟨T, -⟩ := hg
  have one_le (x : M.Point) : 1 ≤ ‖x ∘ S‖ ∧ 1 ≤ ‖x ∘ T‖ := by
    simpa only [ENNReal.zero_le_log_iff, ← ofReal_norm, ENNReal.one_le_ofReal] using nonneg x
  obtain ⟨ρ, s, G, radius, hG, close⟩ := M.exists_isSheetRadius (Sum.elim S T)
  have doubles {α : Type} [Fintype α] {u v : α → ℂ} (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖)
      (near : ∀ t, dist (u t) (v t) ≤ 1) : log ‖u‖ ≤ log 2 + log ‖v‖ := by
    grw [norm_le_norm_add_const_of_dist_le ((dist_pi_le_iff zero_le_one).2 near), hv, ← two_mul,
      log_mul two_ne_zero (by positivity)]
  -- We have `w ≤ f - g + C`. Take `u = f - g + C + 2 log 2`.
  have S_pos (x : M.Point) : 0 < ‖x ∘ S‖ := one_pos.trans_le (one_le x).1
  have T_pos (x : M.Point) : 0 < ‖x ∘ T‖ := one_pos.trans_le (one_le x).2
  have w_le (x) : w x ≤ (log ‖x ∘ S‖ + C - log ‖x ∘ T‖ : ℝ) := by
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]
    simpa [ENNReal.log_enorm_of_ne_zero, ← norm_pos_iff, S_pos, T_pos] using bound x
  refine ⟨ρ, s, G, fun x ↦ log ‖x ∘ S‖ - log ‖x ∘ T‖ + (C + 2 * log 2), radius, hG,
    .intro (isPotential_log S_pos) (isPotential_log T_pos) (C + 2 * log 2) fun x ↦
      mod_cast le_of_eq (by ring),
    fun x ζ hζ ↦ (w_le _).trans (EReal.coe_le_coe ?_)⟩
  have S_le : log ‖s x ζ ∘ S‖ ≤ log 2 + log ‖x ∘ S‖ :=
    doubles (one_le _).1 (one_le x).1 fun i ↦ close x ζ hζ (.inl i)
  have T_le : log ‖x ∘ T‖ ≤ log 2 + log ‖s x ζ ∘ T‖ :=
    doubles (one_le x).2 (one_le _).2 fun i ↦ (dist_comm ..).trans_le (close x ζ hζ (.inr i))
  linarith

/-- **Criterion for bigness over an algebraically closed field**, in dimension `n > 0`. Let `f`,
`g ≥ 0` be the potentials of two families of regular functions, with the hyperplane divisors `A`,
`B`. Let `w ≤ f - g + C` be an upper semicontinuous subsolution of `det (∂∂̄ w) = exp w` that is
bounded below near some point `x₀`. Then `A - B` is big. -/
theorem IsPotential.isBig_sub [Countable k] [IsAlgClosed k] [NeZero n] {f g A B}
    (hf : M.IsPotential f A) (hg : M.IsPotential g B)
    (nonneg : ∀ x, 0 ≤ f x ∧ 0 ≤ g x) {C : ℝ} (bound : ∀ x, w x + g x ≤ f x + C)
    (usc : UpperSemicontinuous w)
    (equation : ∀ {x} {a : ℝ}, a ≤ w x → M.etale.domain.MongeAmpereGEAt w a.exp x)
    {x₀} {a : ℝ} (near : ∀ᶠ x in 𝓝 x₀, a ≤ w x) : (A - B).IsBig := by
  -- A real weight `u` on `D = A - B` bounds `w` on sheets of radius `ρ`. So `w < ∞`, and `w` is
  -- plurisubharmonic.
  obtain ⟨ρ, s, G, u, radius, hG, hu, le_u⟩ :=
    hf.exists_isWeightOn_forall_sheet_le hg nonneg bound
  set D := A - B
  have w_le (x) : w x ≤ u x := by
    simpa [radius.apply_self] using le_u x _ (mem_ball_self (radius.pos x))
  have hw : M.etale.domain.Plurisubharmonic w := RiemannDomain.plurisubharmonic_of_mongeAmpereGE
    usc (fun x ↦ ((w_le x).trans_lt (EReal.coe_lt_top _)).ne) equation
  -- Near `x₀` we have `det (∂∂̄ w) ≥ c`.
  let c := exp a
  obtain ⟨N, hN, mem, smoothing⟩ := radius.exists_convexOn near
  let Ω := M.etale.domain '' N
  -- If `D` is not big, the volume of `m D` plus a fixed b-divisor is `o(mⁿ)`.
  by_contra not_big
  have := M.hasDimension
  let P := volume (closedBall (0 : Fin n → ℂ) 4)
  let H := poleDivisor k ξ
  obtain ⟨ε, hε, small : ε * P < volume Ω⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := P)
    measure_closedBall_lt_top.ne
    ((M.etale.domain.isOpenMap N hN).measure_ne_zero volume ⟨_, x₀, mem, rfl⟩)
  obtain ⟨m, hm, lt : (m • D + (G + H)).volume < ε * c * m ^ n⟩ :=
    ((eventually_gt_atTop 0).and (eventually_volume_add_lt (c := ε * c)
      ((not_lt.1 not_big).trans_lt (by positivity)) (G + H))).exists
  -- Regularise `m w` to `W ≤ m u - log ρ`, a semiconvex subsolution on `N`. Then `W` is a
  -- weight on `m D + G`.
  have pos : (0 : ℝ) < m := mod_cast hm
  obtain ⟨W, hW, W_le : ∀ x, W x ≤ (m * u x - log (ρ x) : ℝ), semiconvex⟩ :=
    smoothing (hw.const_mul pos.le) (fun x ζ hζ ↦ by grw [EReal.coe_mul, le_u x ζ hζ])
      (a := m * a) fun x (low : a ≤ w x) ↦
        ⟨by grw [EReal.coe_mul, low], (equation low).const_mul pos⟩
  have weight : M.IsWeightOn W (m • D + G) :=
    ((hu.nsmul m).add hG).mono (c := 0) (by simpa [sub_eq_add_neg] using W_le)
  -- But its mass on `N` is of the order `mⁿ`.
  apply small.not_ge
  calc volume Ω ≤ P * .ofReal ((m • D + G + H).volume / (c * m ^ n)) :=
        weight.measure_le_volume_div hW hN (by positivity) semiconvex
    _ ≤ P * .ofReal (ε * (c * m ^ n) / (c * m ^ n)) := by
      grw [add_assoc, lt, mul_assoc]
    _ = ε * P := by
      rw [mul_div_cancel_right₀ _ (by positivity), ENNReal.ofReal_coe_nnreal, mul_comm]

/-- **Criterion for bigness.** A divisor with a metric of positive curvature is big. Let `k` be
countable and `w` an upper semicontinuous weight on `D`. Let `w` be a viscosity subsolution of
`det (∂∂̄ w) = exp w`: at each point `x` it has `det (∂∂̄ w) ≥ exp a` for all real `a ≤ w x`. If `w`
is bounded below near some point `x₀`, then `D` is big. -/
theorem IsWeightOn.isBig_of_mongeAmpereGE [Countable k] (h : M.IsWeightOn w D)
    (usc : UpperSemicontinuous w)
    (equation : ∀ {x} {a : ℝ}, a ≤ w x → M.etale.domain.MongeAmpereGEAt w a.exp x)
    {x₀} {a : ℝ} (near : ∀ᶠ x in 𝓝 x₀, a ≤ w x) : D.IsBig := by
  -- Reduce to `IsPotential.isBig_sub`: extend `k` to its algebraic closure, pull the hypotheses
  -- back to a model `N` over it, and there scale the two families so that their potentials are
  -- `≥ 0`.
  have := M.hasDimension
  obtain rfl | _ := eq_zero_or_neZero n
  · -- In dimension zero all b-divisors are zero.
    exact (isBig_poleDivisor M.isTranscendenceBasis.isAlgebraic).mono
      (sub_nonneg.1 (eq_zero_of_hasDimension_zero _).ge)
  -- The lower bound holds near a generic point, given by an embedding `φ` of `K` in `ℂ`. Adjoin the
  -- algebraic closure `k'` of `k`.
  obtain ⟨φ, near⟩ := M.denseRange_genericPoint.mem_nhds near.eventually_nhds
  let := φ.toAlgebra
  let k' := algebraicClosure k ℂ
  let K' := IntermediateField.adjoin K (range k'.val)
  obtain ⟨j : k' →ₐ[k] K', top : IntermediateField.adjoin K (range j) = ⊤,
      coe_j : ∀ c, j c = c.1⟩ :=
    IntermediateField.exists_algHom_of_adjoin_range_eq (E := K') rfl
  -- So `K' = K k'` is a function field over `k'` and algebraic over `K`.
  let := j.toAlgebra
  have : Algebra.EssFiniteType k' K' :=
    .of_adjoin_range_eq_top (j := IsScalarTower.toAlgHom k K K') M.fg_field
      (IntermediateField.adjoin_range_algebraMap_comm top)
  have : Algebra.IsAlgebraic K K' := IntermediateField.isAlgebraic_adjoin <|
    forall_mem_range.2 fun c ↦ (mem_algebraicClosure_iff'.1 c.2).tower_top
  -- Let `w ≤ f - g + C`. Take a model `ρ : N → M` of `K' / k'` with the same coordinates, on which
  -- `f ≥ -log |s|` and `g ≥ -log |t|` for regular functions `s`, `t`.
  obtain @⟨f, g, A, B, hf, hg, C, bound⟩ := h
  obtain ⟨s, s_ne, le_f⟩ := hf.exists_nonneg_add k' K'
  obtain ⟨t, -, le_g⟩ := hg.exists_nonneg_add k' K'
  have basis : IsTranscendenceBasis k' (algebraMap K K' ∘ ξ) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff k k').1 M.isTranscendenceBasis.algebraMap_comp
  obtain ⟨N, regular, ring_le⟩ := M.ring.exists_etaleModel basis {s, t}
  lift s to N.ring using regular (by simp)
  lift t to N.ring using regular (by simp)
  let ρ := restrict ring_le
  -- The sheets of `N` lie over those of `M`, so `w ∘ ρ` is a subsolution. It is bounded below near
  -- the point `y` above `φ`.
  have section_above (x) : M.etale.domain.IsSectionOn (ρ ∘ N.etale.domain.sheet x)
      (N.etale.domain.sheet x).source :=
    ⟨ρ.continuous.comp_continuousOn (N.etale.domain.sheet x).continuousOn,
      fun _ ↦ N.etale.domain.apply_sheet⟩
  have equation_above {x} {b : ℝ} (le : b ≤ w (ρ x)) :
      N.etale.domain.MongeAmpereGEAt (w ∘ ρ) b.exp x :=
    (equation (by simpa)).comp_section (section_above x) (N.etale.domain.sheet_source_mem_nhds x)
  let y := N.genericPoint ⟨K'.subtype, coe_j⟩
  have above : ∀ᶠ x in 𝓝 y, a ≤ w (ρ x) := (ρ.continuous.tendsto y).eventually near
  -- Add `e = log max |s| |t|`, the potential of a divisor `E`, to both potentials.
  let e (x : N.Point) := ENNReal.log ‖x ∘ ![s, t]‖ₑ
  obtain ⟨E, he⟩ : ∃ E, N.IsPotential e E := ⟨_, .intro ![s, t] (Function.ne_iff.2 ⟨0, s_ne⟩)⟩
  have le_e (x : N.Point) (i) : ENNReal.log ‖x (![s, t] i)‖ₑ ≤ e x :=
    ENNReal.log_le_log (eNorm_le_iff_norm_le.2 (norm_le_pi_norm (x ∘ ![s, t]) i))
  have nonneg (x) : 0 ≤ f (ρ x) + e x ∧ 0 ≤ g (ρ x) + e x :=
    ⟨(le_f ring_le s.2 x).trans (add_le_add_right (le_e x 0) _),
      (le_g ring_le t.2 x).trans (add_le_add_right (le_e x 1) _)⟩
  have bound_above (x) : w (ρ x) + (g (ρ x) + e x) ≤ f (ρ x) + e x + C := by
    grw [← add_assoc, bound, add_right_comm]
  -- Apply the criterion on `N`, cancel `E`, and descend.
  have big : (pullback k' K' A + E - (pullback k' K' B + E)).IsBig :=
    ((hf.comp_restrict ring_le).add he).isBig_sub ((hg.comp_restrict ring_le).add he)
      nonneg bound_above (usc.comp ρ.continuous) equation_above above
  rw [add_sub_add_right_eq_sub, ← map_sub] at big
  have := N.hasDimension
  exact big.of_pullback

end EtaleModel
