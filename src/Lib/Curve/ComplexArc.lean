import Lib.BDivisor.Arc
import Lib.Complex.Multivalued.Germ
import Lib.Complex.RiemannDomain.Stokes

/-!
# Puiseux arcs on a complex algebraic curve

This file constructs the Puiseux expansions of a complex algebraic curve over each point of the
projective line. Let `F` be a function field over `k ⊆ ℂ`, and let `M` be an affine model of `F`
that is finite and étale over the line minus the roots of a polynomial (`EtaleModel`). A point of
the projective line is written `e : Option ℂ`, with `none` for infinity, and `endParam e s` is the
nearby point `e + s`, or `1 / s` at infinity. An arc (`ComplexPoint.Arc`) is a path `s ↦ point s` in
`M` together with an embedding of `F` in the meromorphic germs at `s = 0` that expands the functions
along it.

Lift the end `endParam e (s ^ N)` to the universal cover. For some `N ≥ 1` each translate of the
lift lies over an arc (`ComplexPoint.Cover.exists_arc`), since the regular functions are single
valued along it. This is used for the Milnor–Wood inequality on a curve.

Reference: Puiseux; Forster, Lectures on Riemann Surfaces, 1981, §8.
-/

open Complex Filter FunctionField.CartierBDivisor LaurentSeries meromorphicGerms Set Topology

/-- The function `endParam e s`, which is `e + s` or `1 / s`, defines a nonconstant meromorphic germ
at `0`. At infinity it is the monomial `X⁻¹`. -/
theorem exists_represents_endParam (e : Option ℂ) :
    ∃ u : meromorphicGerms, u.val.HasSumNearZero (endParam e) ∧ Transcendental ℂ u ∧
      (e = none → u.val.StartsWith (-1) 1) := by
  have sum : param.val.HasSumNearZero (·) := by simpa using hasSumNearZero_single 1 1
  cases e with
  | none =>
    exact ⟨param⁻¹, sum.inv, mt IsAlgebraic.inv_iff.1 transcendental_param,
      by simpa using startsWith_single (-1) 1⟩
  | some β =>
    refine ⟨algebraMap ℂ _ β + param, (hasSumNearZero_const β).add sum, fun algebraic ↦ ?_, nofun⟩
    exact transcendental_param (by simpa using algebraic.sub (isAlgebraic_algebraMap β))

namespace ComplexPoint.Cover

variable {k F : Type} [Field k] [Algebra k ℂ] [Field F] [Algebra k F] {ξ : Unit → F}
  {M : EtaleModel k ξ}
  (B : M.Cover)

/-- **Puiseux parametrisation.** Let `B` be the universal cover of the complex points of the curve
`M`. There are `N ≥ 1` and, for each point `e` of the projective line, a map `τ e` to `B` that lies
over `e + s ^ N` (over `s ^ (-N)` if `e` is infinity) in the coordinate `ζ = log s`. Each translate
of `τ e` by a deck transformation over the line lies over an arc `c` on `M`, and `ζ ↦ ζ + 2πi` moves
it by an element `h` of the fundamental group of `M`. Along the arcs over infinity the coordinate
of the line has a pole. -/
theorem exists_arc : ∃ (N : ℕ+) (τ : Option ℂ → ℂ → B.Y), ∀ e (γ : deck B.p),
    ∃ (c : ComplexPoint.Arc M.ring) (h : B.group), IsArcLift B c.point h (γ • τ e) ∧
      IsArcLift (B.p · ()) (endParam e <| · ^ (N : ℕ)) h (γ • τ e) ∧
        (e = none → 0 < poleDivisor k ξ c.valuation) := by
  -- A turn about the end `e` acts on a lift by some deck transformation `δ e`. Let all `N`-th
  -- powers lie in the group of the curve. So do the conjugates of `δ e ^ N`, and after `N` turns
  -- every translate of the lift closes up on the curve.
  obtain ⟨N, closes : ∀ γ, γ ^ (N : ℕ) ∈ B.group⟩ := B.exists_pow_mem_group
  choose u hu transcendental pole using exists_represents_endParam
  -- The germ `u e` of `endParam e` is transcendental. So the end avoids the discriminant and has a
  -- lift.
  have independent (e) : AlgebraicIndependent ℂ fun _ : Unit ↦ u e :=
    algebraicIndependent_unique_type_iff.2 (transcendental e)
  have exists_lift (e) : ∃ (δ : deck B.p) (τ : ℂ → B.Y),
      IsArcLift B.p (fun s _ ↦ endParam e s) δ τ :=
    B.p.exists_isArcLift (fun _ ↦ hu e)
      (mt ((independent e).eq_zero_of_aeval_eq_zero _) B.p.discr_ne_zero)
  choose δ τ lift using exists_lift
  refine ⟨N, fun e ζ ↦ τ e (N * ζ), fun e γ ↦ ?_⟩
  -- Substitute `s ^ N` for `s`, and translate by `γ`. On this lift `τ'` a turn acts by
  -- `h = γ (δ e) ^ N γ⁻¹`.
  let τ' : ℂ → B.Y := γ • fun ζ ↦ τ e (N * ζ)
  let h : B.group := ⟨(γ * δ e * γ⁻¹) ^ (N : ℕ), closes _⟩
  have conjugate (y : B.Y) : γ • δ e ^ (N : ℕ) • y = h.1 • γ • y := by simp [h, mul_smul]
  have moved : IsArcLift B.p (fun s _ ↦ endParam e (s ^ (N : ℕ))) h.1 τ' :=
    ((lift e).pow N).map (f := id) (continuous_const_smul γ) (funext (B.p.apply_smul γ)) conjugate
  -- So `F` has expansions `φ` along `τ'`, which descends to an arc `c`.
  obtain ⟨φ, coord : ∀ i, φ (ξ i) = expand N (u e), hφ⟩ := moved.exists_algHom_cover
    (((independent e).map' (expand N).injective).restrictScalars (algebraMap k ℂ).injective)
    fun _ ↦ (hu e).substXPow N
  let c : ComplexPoint.Arc M.ring := ⟨B ∘ τ' ∘ log, φ, hφ⟩
  have lifts : c.point ∘ exp = B ∘ τ' := moved.comp_log_exp (B.apply_smul h)
  have lifts_arc : IsArcLift B c.point h τ' := ⟨moved.continuous, moved.turn, .of_eq lifts.symm⟩
  refine ⟨c, h, lifts_arc, moved.map (f := (· ())) continuous_id rfl fun _ ↦ rfl, ?_⟩
  -- Over infinity the germ of the coordinate has a pole.
  intro infinity
  have large : 0 < Real.log (c.valuation.1 (ξ ())) := by
    simp [c.log_valuation, c, coord, ((pole e infinity).substXPow N).order_eq]
  simpa [poleDivisor_apply, maxValue, Real.posLog] using large

end ComplexPoint.Cover
