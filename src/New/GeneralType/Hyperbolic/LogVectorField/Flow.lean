import New.GeneralType.Hyperbolic.LogVectorField.Basic

/-!
# Flows on a model with logarithmic vector fields

This file provides the flows by which `Disc.Variation` moves holomorphic discs, in the proof that
hyperbolic varieties are of logarithmic general type. Let `C` be a `LogVectorFieldModel`: the affine
cone over a projective variety, with finitely many homogeneous polynomial vector fields tangent to
the boundary, the common zero set of the *inner* coordinates. The *interior* consists of the points
of the cone off the boundary. A constant linear combination of the fields has a holomorphic flow
(`Derivation.eventually_flow`).

Main result (`LogVectorFieldModel.eventually_flow`): the flow exists for a time that is uniform on
compact sets, and a flow line that starts in the interior stays there. Indeed the cone and the
boundary are invariant under the fields, and an integral curve that meets an invariant subvariety
lies in it (`LogVectorFieldModel.aeval_eq_zero_of_hasDerivAt`).
-/

open MvPolynomial FunctionField Metric Derivation Topology

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} {C : LogVectorFieldModel M}

/-- The generating fields are tangent to the cone, so that their flows preserve it. Precisely, the
polynomial vector field `C.vectorField p`, which lifts the derivation `C.derivation p` of `K`, takes
homogeneous equations of the generic point `C.x` to homogeneous equations of `C.x`. -/
theorem mapsTo_vectorField_equations (p) :
    letI I := {F : MvPolynomial _ k | ∃ d, F.IsHomogeneous d ∧ aeval C.x F = 0}
    Set.MapsTo (C.vectorField p) I I := by
  rintro F ⟨d, hF, zero⟩
  have expand : C.vectorField p F = ∑ l, pderiv l F * C.vectorField p (X l) := by
    simpa using (C.vectorField p).map_aeval_eq_sum_pderiv X F
  rw [expand]
  refine ⟨_, .sum _ _ _ fun l _ ↦ hF.pderiv.mul (C.isHomogeneous_vectorField p l), ?_⟩
  -- At `x` the lift is a derivation of `K` plus a radial field. Use the chain rule for the first
  -- and Euler's identity for the second.
  let a (l) := aeval C.x (pderiv l F)
  have chain : ∑ l, a l * C.derivation p (C.x l) = 0 := by
    simpa [zero] using ((C.derivation p).map_aeval_eq_sum_pderiv C.x F).symm
  have euler : ∑ l, C.x l * a l = 0 := by simpa [zero] using congr(aeval C.x $hF.sum_X_mul_pderiv)
  calc _ = ∑ l, a l * aeval C.x (C.vectorField p (X l)) := by simp [a]
    _ = ∑ l, a l * C.derivation p (C.x l) +
          (∑ l, C.x l * a l) * aeval C.x (C.vectorField p (X 0)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by linear_combination a l * C.aeval_vectorField p l
    _ = 0 := by simp [chain, euler]

section IntegralCurve

variable [Algebra k ℂ] {γ : ℂ → C.AmbientSpace} {c : C.FieldCoeffs} {ρ : ℝ} {s t : ℂ}

/-- The chain rule along an integral curve `γ` of the field `∑ c p • C.vectorField p`. -/
theorem hasDerivAt_aeval (solves : HasDerivAt γ (C.fieldAt (γ s) c) s) (F) :
    HasDerivAt (fun s ↦ aeval (γ s) F) (∑ p, c p * aeval (γ s) (C.vectorField p F)) s := by
  induction F using MvPolynomial.induction_on with
  | C => simpa using hasDerivAt_const ..
  | add F G hF hG => simpa [mul_add, Finset.sum_add_distrib] using hF.fun_add hG
  | mul_X F l hF =>
    -- The product rule along `γ` matches the Leibniz rule for each field.
    have leibniz (p) : C.vectorField p (F * X l) =
        C.vectorField p F * X l + F * C.vectorField p (X l) := by simp [add_comm, mul_comm]
    simpa only [leibniz, map_add, map_mul, aeval_X, mul_add, Finset.sum_add_distrib, fieldAt_apply,
      Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
      using hF.fun_mul (hasDerivAt_pi.1 solves l)

variable (solves : ∀ s ∈ ball 0 ρ, HasDerivAt γ (C.fieldAt (γ s) c) s) (ht : t ∈ ball 0 ρ)
include solves ht

/-- An integral curve that meets an invariant subvariety lies in it. Precisely, let the generating
fields map a set `S` of polynomials to itself. If `S` vanishes at one point of an integral curve,
then at all. -/
theorem aeval_eq_zero_of_hasDerivAt {S : Set (MvPolynomial C.ι k)}
    (stable : ∀ p, Set.MapsTo (C.vectorField p) S S) (zero : ∀ F ∈ S, aeval (γ t) F = 0)
    (hs : s ∈ ball 0 ρ) {F} (mem : F ∈ S) : aeval (γ s) F = 0 := by
  -- Let `g F` be `F` along the curve. Its derivative is a combination of the `g (field_p F)`.
  let g (F : MvPolynomial C.ι k) (s : ℂ) := aeval (γ s) F
  have analytic (F) : AnalyticOnNhd ℂ (g F) (ball 0 ρ) :=
    DifferentiableOn.analyticOnNhd (fun s hs ↦
      (hasDerivAt_aeval (solves s hs) F).differentiableAt.differentiableWithinAt) isOpen_ball
  have chain (F) : (ball 0 ρ).EqOn (deriv (g F)) fun s ↦ ∑ p, c p * g (C.vectorField p F) s :=
    fun s hs ↦ (hasDerivAt_aeval (solves s hs) F).deriv
  -- So for the members of `S` all derivatives vanish at `t`.
  have flat (n) : ∀ F ∈ S, iteratedDeriv n (g F) t = 0 := by
    induction n with
    | zero => exact zero
    | succ n ih =>
      intro F mem
      rw [iteratedDeriv_succ', (chain F).iteratedDeriv_of_isOpen isOpen_ball n ht,
        iteratedDeriv_fun_sum fun p _ ↦ contDiffAt_const.mul (analytic _ t ht).contDiffAt]
      simp [iteratedDeriv_const_mul_field, ih _ (stable _ mem)]
  -- The Taylor series at `t` is zero, and the identity theorem applies.
  have near : g F =ᶠ[𝓝 t] 0 :=
    (analytic F t ht).hasFPowerSeriesAt.locally_zero_iff.2 (by ext; simp [flat _ F mem])
  exact (analytic F).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball ht near hs

/-- **Invariance of the interior.** An integral curve that meets the interior of the cone lies in
the interior. -/
theorem mem_interior_of_hasDerivAt (hs : s ∈ ball 0 ρ) (hy : γ s ∈ C.interior) :
    γ t ∈ C.interior := by
  obtain ⟨⟨-, onCone⟩, b, hb, ne⟩ := hy
  -- The ideal `J` of the boundary is stable. If it vanishes at the time `t`, then also at `s`.
  have off : ∃ b ∈ C.inner, γ t b ≠ 0 := by
    by_contra! zero
    let J : Ideal (MvPolynomial _ k) := .span (X '' C.inner)
    have final : J ≤ RingHom.ker (aeval (γ t)) :=
      Ideal.span_le.2 (by simpa [Set.subset_def] using zero)
    simpa [ne] using aeval_eq_zero_of_hasDerivAt solves ht C.vectorField_mem final hs
      (Ideal.subset_span ⟨b, hb, rfl⟩)
  -- The equations of the cone are stable. They hold at the time `s`, hence at the time `t`.
  refine ⟨⟨fun vertex ↦ by simp [vertex] at off, fun F d hF zero ↦ ?_⟩, off⟩
  exact aeval_eq_zero_of_hasDerivAt solves hs mapsTo_vectorField_equations
    (fun F ⟨d, hF, zero⟩ ↦ onCone F d hF zero) ht ⟨d, hF, zero⟩

end IntegralCurve

-- The polynomials in a point `y` and coefficients `c`.
local notation "𝒫" => MvPolynomial (C.ι ⊕ C.Φ) k

variable (C) in
/-- The field `∑ c_p field_p` on the space of pairs `(y, c)`: the coefficients `c_p` are further
variables, which it keeps constant. Its flow contains those of all constant combinations of the
generating fields. -/
noncomputable def universalField : Derivation k 𝒫 𝒫 :=
  mkDerivation k <| Sum.elim (fun l ↦ ∑ p, X (.inr p) * rename .inl (C.vectorField p (X l))) 0

local notation "D" => C.universalField

variable [Algebra k ℂ] {t : ℂ} {q : C.AmbientSpace × C.FieldCoeffs}

-- Evaluation of polynomials in `(y, c)`.
local notation "ev" y:max c:max => aeval (R := k) (S₁ := ℂ) (Sum.elim y c)

variable (C t q) in
/-- The point reached from `y` in the complex time `t` along the field
`δ = ∑ c p • C.vectorField p`, where `q = (y, c)`. Its coordinate `l` is the value of the variable
`X_l` after flowing along `universalField` from the pair `(y, c)`. The flow exists for small `t`
(`eventually_flow`). -/
noncomputable def flow : C.AmbientSpace := fun l ↦ (D).flow (ev q.1 q.2) t (X (.inl l))

@[simp] theorem flow_zero : C.flow 0 q = q.1 := funext (by simp [flow])

/-- The velocity that the universal field prescribes is the field at the point reached, since its
flow keeps the coefficients. -/
theorem flow_universalField (l) :
    (D).flow (ev q.1 q.2) t (D (X (.inl l))) = C.fieldAt (C.flow t q) q.2 l := by
  have keeps : (D).flow (ev q.1 q.2) t = ev (C.flow t q) q.2 :=
    algHom_ext (by simp [flow, universalField, flow_of_apply_eq_zero])
  rw [keeps]
  simp [universalField, fieldAt_apply, aeval_rename]

variable (C) in
/-- **Existence of the flow.** For all small times, uniformly on a compact set of starting points
and coefficients, the flow is jointly holomorphic, solves its differential equation and preserves
the interior. -/
theorem eventually_flow {Q} (hQ : IsCompact Q) : ∀ᶠ t in 𝓝 0, ∀ q ∈ Q,
    AnalyticAt ℂ C.flow.uncurry (t, q) ∧ HasDerivAt (C.flow · q) (C.fieldAt (C.flow t q) q.2) t ∧
      (q.1 ∈ C.interior → C.flow t q ∈ C.interior) := by
  -- Up to a time `ρ`, the flow of the universal field from the points of `Q` is analytic and
  -- solves its equation on all polynomials (`flows`). Apply this to the variables `X_l`.
  have start (q) (F : 𝒫) : AnalyticAt ℂ (fun q : _ × _ ↦ (ev q.1 q.2) F) q := .aeval_mvPolynomial
    (Sum.rec (analyticAt_pi_iff.1 analyticAt_fst) (analyticAt_pi_iff.1 analyticAt_snd)) F
  obtain ⟨ρ, hρ, flows⟩ := eventually_nhds_iff_ball.1 ((D).eventually_flow start hQ)
  filter_upwards [ball_mem_nhds 0 hρ] with t ht q hq
  have analytic : AnalyticAt ℂ C.flow.uncurry (t, q) :=
    .pi fun l ↦ (flows t ht q hq (X (.inl l))).1
  have solves (s) (hs : s ∈ ball 0 ρ) : HasDerivAt (C.flow · q) (C.fieldAt (C.flow s q) q.2) s :=
    hasDerivAt_pi.2 fun l ↦ (flows s hs q hq (X (.inl l))).2.congr_deriv (flow_universalField l)
  refine ⟨analytic, solves t ht, fun hy ↦ ?_⟩
  exact mem_interior_of_hasDerivAt solves ht (mem_ball_self hρ) (by simpa using hy)

end Hyperbolic.LogVectorFieldModel
