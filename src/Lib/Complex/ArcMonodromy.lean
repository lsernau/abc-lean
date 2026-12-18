import Lib.Topology.PrincipalCovering

/-!
# The local monodromy of an arc

This file describes how a covering `q : Z → X` behaves over a small punctured disc. An *arc* is a
map `σ : ℂ → X` that is continuous on a punctured neighbourhood of `0`. In the coordinate `s = e^ζ`
that neighbourhood becomes a left half plane (the filter `comap re atBot`). If `q` is the quotient
by a group `G` of deck transformations, then `σ (e^ζ)` lifts to `Z`, and the turn `ζ ↦ ζ + 2πi` acts
on the lift by some `g ∈ G`, a *local monodromy* of the arc (`IsArcLift`). A function that is
fixed by `g` is single valued along the arc. This is used for expansions along arcs
(`Lib.Complex.Multivalued.Germ`) and in `New.Curves.SharpMordell`.
-/

open Complex Filter Topology
open scoped Real

/-- If `P` holds on a left half plane, then it holds on a neighbourhood of each point of some left
half plane. -/
theorem Complex.eventually_nhds_of_comap_re {P : ℂ → Prop}
    (hP : ∀ᶠ ζ in comap re atBot, P ζ) : ∀ᶠ ζ in comap re atBot, ∀ᶠ η in 𝓝 ζ, P η := by
  obtain ⟨a, -, far⟩ := (atBot_basis_Iio.comap re).eventually_iff.1 hP
  exact (tendsto_comap.eventually_lt_atBot a).mono fun ζ hζ ↦
    ((continuous_re.tendsto ζ).eventually_lt_const hζ).mono far

namespace Complex

/-- Left half planes are not empty. -/
instance : (comap re atBot).NeBot := atBot_neBot.comap_of_surj re_surjective

/-- The map `ζ ↦ ζ / N`, an `N`-th root in the coordinate `s = e^ζ`, keeps `re ζ → -∞`. -/
theorem tendsto_div_comap_re_atBot (N : ℕ+) :
    Tendsto (· / (N : ℕ) : ℂ → ℂ) (comap re atBot) (comap re atBot) := by
  simpa [Function.comp_def] using tendsto_comap.atBot_div_const (Nat.cast_pos.2 N.pos)

/-- The map `s ↦ s ^ N` takes the punctured neighbourhoods of `0` to themselves, as it is open. -/
theorem map_pow_nhdsNE_zero (N : ℕ) [NeZero N] : map (· ^ N) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] 0 := by
  have preimage : (· ^ N) ⁻¹' {0}ᶜ = ({0}ᶜ : Set ℂ) := by simp [Set.ext_iff, NeZero.ne N]
  nth_rw 1 [← preimage]
  rw [nhdsWithin, map_inf_principal_preimage, (isOpenQuotientMap_pow N).map_nhds_eq,
    zero_pow (NeZero.ne N), nhdsWithin]

end Complex

/-- If `P` holds on a punctured neighbourhood of `0`, there is a continuous map `e : ℂ → ℂ` of
period `2πi` that equals `exp` on a left half plane and all of whose values satisfy `P`. It allows
paths to be lifted on the whole plane in place of a half plane. -/
theorem Complex.exists_periodic_eventuallyEq_exp {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] 0, P s) :
    ∃ e : ℂ → ℂ, Continuous e ∧ e.Periodic (2 * π * I) ∧ (∀ ζ, P (e ζ)) ∧
      e =ᶠ[comap re atBot] exp := by
  obtain ⟨a, -, far⟩ := (atBot_basis.comap re).eventually_iff.1 (map_exp_comap_re_atBot.le hP)
  refine ⟨fun ζ ↦ exp (ζ - (max (ζ.re - a) 0 : ℝ)), by fun_prop, fun ζ ↦ ?_, fun ζ ↦ far ?_,
    (tendsto_comap.eventually_le_atBot a).mono fun ζ hζ ↦ by simp [hζ]⟩
  · simpa [add_sub_right_comm] using exp_periodic _
  · simp [← sub_le_iff_le_add']

/-- The map `τ` lifts the arc `σ` to `q : Z → E` in the coordinate `ζ = log s`, and a turn of `s`
round the origin moves it by `g`. For `q z = zⁿ` and `σ s = s`, the lift `e^(ζ/n)` is moved by
`e^(2πi/n)`. -/
structure IsArcLift {G Z E : Type*} [SMul G Z] [TopologicalSpace Z] (q : Z → E) (σ : ℂ → E) (g : G)
    (τ : ℂ → Z) : Prop where
  continuous : Continuous τ
  /-- The step `ζ ↦ ζ + 2πi` acts by `g`. -/
  turn (ζ : ℂ) : τ (ζ + 2 * π * I) = g • τ ζ
  /-- On a left half plane `τ` lies over `ζ ↦ σ (e^ζ)`. -/
  lifts : q ∘ τ =ᶠ[comap re atBot] σ ∘ exp

variable {G Z X V : Type*} [Group G] [MulAction G Z] [TopologicalSpace Z] {q : Z → X}
  {σ : ℂ → X} {g : G} {τ : ℂ → Z}

/-- If `q` is a covering that is the quotient map by `G`, then every arc that is continuous on a
punctured neighbourhood of `0` has a lift, with a local monodromy in `G`. -/
theorem IsQuotientCoveringMap.exists_isArcLift [TopologicalSpace X]
    (hq : IsQuotientCoveringMap q G)
    (hσ : ∀ᶠ s in 𝓝[≠] 0, ContinuousAt σ s) : ∃ (g : G) (τ : _), IsArcLift q σ g τ := by
  -- Lift `σ ∘ e` to `τ`. Then `τ (ζ + 2πi)` is another lift, so it is a translate of `τ`.
  obtain ⟨e, he, periodic, continuousAt, eq⟩ := exists_periodic_eventuallyEq_exp hσ
  obtain ⟨z, hz⟩ := hq.surjective (σ (e 0))
  obtain ⟨τ, ⟨-, lifts : q ∘ τ = σ ∘ e⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨σ ∘ e, continuous_iff_continuousAt.2 fun ζ ↦ (continuousAt ζ).comp he.continuousAt⟩ 0 z hz
  obtain ⟨g, turn⟩ := hq.exists_eq_smul_of_comp_eq τ.continuous (τ' := τ ∘ (· + 2 * π * I))
    (by fun_prop) (by rw [← Function.comp_assoc, lifts]; exact (periodic.comp σ).funext)
  exact ⟨g, τ, τ.continuous, turn, lifts ▸ eq.fun_comp σ⟩

namespace IsArcLift

variable (lift : IsArcLift q σ g τ)
include lift

/-- The arc `σ (s ^ N)` has the lift `τ (N ζ)`, on which a turn acts by `g ^ N`. -/
theorem pow (N : ℕ+) : IsArcLift q (σ <| · ^ (N : ℕ)) (g ^ (N : ℕ)) (τ <| N * ·) where
  continuous := lift.continuous.comp (by fun_prop)
  turn ζ := by simpa [mul_add] using Function.Semiconj.iterate_right lift.turn N (N * ζ)
  lifts := by
    have far : Tendsto (fun ζ : ℂ ↦ N * ζ) (comap re atBot) (comap re atBot) := by
      simpa [Function.comp_def] using tendsto_comap.const_mul_atBot (Nat.cast_pos.2 N.pos)
    simpa [Function.comp_def, exp_nat_mul] using lift.lifts.comp_tendsto far

/-- Let the maps `F` and `f` of total spaces and bases be compatible, and let `F` take the action of
`g` to that of `g'`. Then `F ∘ τ` lifts the image arc, and a turn acts on it by `g'`. -/
theorem map {G' Z' : Type*} [SMul G' Z'] [TopologicalSpace Z'] {q' : Z' → V}
    {F : Z → Z'} {f : X → V}
    {g' : G'} (hF : Continuous F) (above : q' ∘ F = f ∘ q) (moves : ∀ z, F (g • z) = g' • F z) :
    IsArcLift q' (f ∘ σ) g' (F ∘ τ) :=
  ⟨hF.comp lift.continuous, by simp [lift.turn, moves],
    .trans (.of_eq congr($above ∘ τ)) (lift.lifts.fun_comp f)⟩

/-- A map that is fixed by the monodromy is a function of `s = e^ζ` along the lift. -/
theorem comp_log_exp {f : Z → V} (fixed : ∀ z, f (g • z) = f z) : (f ∘ τ ∘ log) ∘ exp = f ∘ τ := by
  ext ζ
  have periodic : Function.Periodic (f ∘ τ) (2 * π * I) := fun ζ ↦ by simp [lift.turn, fixed]
  obtain ⟨n, log_eq⟩ := log_exp_exists ζ
  simpa [log_eq] using periodic.int_mul n ζ

/-- For small `s ≠ 0` the point `τ (log s)` lies over `σ s`. -/
theorem eventuallyEq_log : q ∘ τ ∘ log =ᶠ[𝓝[≠] 0] σ := by
  -- The preimages under `exp` of the punctured discs about `0` are the left half planes.
  filter_upwards [eventually_comap.1 (comap_exp_nhdsNE.le lift.lifts), self_mem_nhdsWithin]
    with s eq ne
  simpa [exp_log ne] using eq _ (exp_log ne)

end IsArcLift
