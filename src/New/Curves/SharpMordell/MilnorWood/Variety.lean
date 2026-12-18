import Lib.BDivisor.Duality
import Lib.Complex.Multivalued.FunctionField
import Lib.Curve.ComplexArc
import New.Curves.SharpMordell.MilnorWood.OrderedMonodromy
import New.Curves.SharpMordell.MilnorWood.Limit

/-!
# The Milnor–Wood inequality as positivity of a divisor

On the way to the sharp Mordell inequality, this file extends the `L²` Milnor–Wood inequality from
curves to varieties, where it says that a divisor is pseudo-effective;
`MilnorWood.MeromorphicLevels` and
`MilnorWood.CliffordSeveri` use it to bound sections on finite covers. Let `F / k` be a function
field, `k ⊆ ℂ`, with an affine model `M` that is finite étale over an open part of affine space
(`EtaleModel`). Divisors are b-divisors `D`, with a coefficient `D v` at each real valuation `v`,
such as `exp (-ord)`; it is the order of pole allowed to sections. An *ordered monodromy* `A` is a
homomorphism `π₁(M) → G` with a map `φ : G → ℝ` like an orbit of lifted circle homeomorphisms; `g`
has translation number `r` if `φ (gⁿ) - n r` is bounded. An *arc* is a Zariski dense germ of a curve
on `M`; it has a valuation and a small loop. The divisor `ψ` is the *Euler class* if its
coefficients at arcs are the translation numbers of their loops (`OrderedMonodromy`, with an
example in `MilnorWood.OrderedMonodromy`); on a curve its degree is the Euler number.

**Main theorem** (`isNonnegOnMovableCurves_sub`), for `ℂ / k` of infinite transcendence degree: if
`D` bounds the pole orders along arcs (`HasPolesLE`) of an equivariant holomorphic map `Φ ≠ 0` from
the universal cover to `ℓ²(G)`, then `D - ψ / 2` has degree `≥ 0` on all curves through the generic
point (by `MilnorWood.Curve`). So it is pseudo-effective: its sum with any big divisor is big
(`Lib.BDivisor.Duality`). Such a `Φ` exists if `k` is algebraically closed, `2 D` is at most the
divisor of poles of the coordinates of `M`, and `h⁰(D)` grows like the degree on finite covers whose
groups approximate `G` (`HasManySections`, `ell_le_finrank_sections`). On a curve of genus `g` with
`n` punctures Riemann–Roch gives this growth for integral `D` with `2 deg D > 2 g - 2 + n`, so the
factor `1 / 2`, used on covers of large degree, yields the classical `deg ψ ≤ 2 g - 2 + n` if this
number is at least `0`.
-/

open Asymptotics Complex Filter Function FunctionField CartierBDivisor Module Topology
open scoped lp Cardinal Real

variable {k F σ : Type} [Field k] [Algebra k ℂ] [Field F] [Algebra k F] {ψ D : CartierBDivisor k F}
  {Δ : Set (ValuationSubring F)}

/-!
### The inequality on curves, and the main theorem

The notation for the model and its universal cover is that of `MilnorWood.Limit`. The sections of a
divisor `D` (`D.sections`) are the rational functions `f` with `v f ≤ exp (D v)` for all `v`; the
analytic objects are called *maps*.
-/

namespace OrderedMonodromy

/-- **Milnor–Wood as a vanishing statement.** On a curve the inequality `deg ψ ≤ 2 deg D` gives the
divisor `c (ψ / 2 - D) - H` a negative degree, so that its sections vanish. Precisely, let the
ordered monodromy `A` on the affine curve `M` have the Euler class `ψ`, and let `D` bound the poles
of an equivariant holomorphic map `Φ` to `ℓ²(G)`. Let `c ≥ 1` be an integer and `H` the divisor of
poles of the coordinate of `M`. Then a regular function `a` that is a section of `c (ψ / 2 - D) - H`
vanishes at the image in `M` of each point `z` of the universal cover with `Φ z ≠ 0`. If `Φ ≠ 0`,
this leads to `deg (ψ / 2 - D) ≤ 0` (`isNonnegOnMovableCurves_sub`). -/
theorem milnor_wood_vanishing {ξ : Unit → F} {M : EtaleModel k ξ} (A : OrderedMonodromy M ψ Δ)
    {Φ : A.Y → ℓ²(A.G, ℂ)} (hΦ : A.p.IsHolomorphicSection A.ρ Φ)
    (poles : A.HasPolesLE Φ D) {c : ℕ} (hc : 1 ≤ c) {a : M.ring}
    (ha : (a : F) ∈ (c • ((2⁻¹ : ℚ) • ψ - D) - poleDivisor k ξ).sections)
    {z : A.Y} (ne : Φ z ≠ 0) : A z a = 0 := by
  -- The curve covers the punctured line. Its branches over a point `e` of `ℙ¹` are arcs `γ e i`,
  -- one for each coset `i` of its fundamental group. Degrees are sums of coefficients at them.
  have := Fintype.ofFinite (deck A.p ⧸ A.group)
  let q := A.p.overLine
  set H := poleDivisor k ξ
  obtain ⟨N, τ, arcs : ∀ e (δ : deck A.p), ∃ (γ : ComplexPoint.Arc M.ring) (g : A.group),
      IsArcLift A γ.point g (δ • τ e) ∧ IsArcLift q (endParam e <| · ^ (N : ℕ)) g (δ • τ e) ∧
        (e = none → 0 < H γ.valuation)⟩ := A.exists_arc
  -- The translate `i⁻¹ • τ e` lifts `γ e i` (`lift`) and the disc about `e` (`base`), with the
  -- monodromy `g e i`. Over `e = ∞` the coordinate `ξ` has a pole along `γ e i` (`pole`).
  choose γ g lift base pole using fun e (i : deck A.p ⧸ A.group) ↦ arcs e i.out⁻¹
  have fibres {y y'} : q y = q y' ↔ y ∈ MulAction.orbit (deck A.p) y' := by
    simpa [Subtype.ext_iff, funext_iff, Unique.forall_iff] using!
      A.p.isQuotientCoveringMap.apply_eq_iff_mem_orbit
  let deg (B : Finset ℂ) (X : CartierBDivisor k F) := ∑ e ∈ B.insertNone, ∑ i, X (γ e i).valuation
  have inequality {Ψ X} (hΨ : A.p.IsHolomorphicSection A.ρ Ψ) (ne : Ψ z ≠ 0)
      (poles : A.HasPolesLE Ψ X) : ∀ᶠ B in atTop, deg B ψ ≤ 2 * deg B X :=
    -- Milnor–Wood on the curve: the coefficients of `ψ` are translation numbers, those of `X`
    -- bound the poles.
    have on_line : q.IsHolomorphicSection A.ρ Ψ :=
      ⟨RiemannDomain.holomorphic_overLine_iff.2 hΨ.1, hΨ.2⟩
    on_line.milnor_wood_inequality fibres (ne_iff.2 ⟨z, ne⟩) (lift := base)
      (poles := fun e i ↦ poles (lift e i))
      (translates := fun e i ↦ (A.localMonodromy (lift e i)).1)
  -- Otherwise `Ψ = a Φ` is another map that is not zero at `z`. Its poles are bounded by `X + D`.
  by_contra a_ne
  set X := c • ((2⁻¹ : ℚ) • ψ - D) - H
  let Ψ (z) := A z a • Φ z
  have hΨ : A.p.IsHolomorphicSection A.ρ Ψ :=
    ⟨(A.apply_mem_moderateGrowth a).1.smul hΦ.1, by simp [Ψ, -smul_eq_mul, hΦ.2]⟩
  have Ψ_poles : A.HasPolesLE Ψ (X + D) := fun γ _ τ lift ↦
    calc (Ψ ∘ τ) =O[_] fun ζ ↦ ‖exp ζ‖ ^ (-X γ.valuation) * ‖exp ζ‖ ^ (-D γ.valuation) :=
          (γ.isBigO_rpow lift.lifts ha).smul (poles lift)
      _ = _ := by simp [← Real.rpow_add, add_comm]
  -- The inequalities for `Ψ` and `Φ` contradict `0 < deg H`.
  obtain ⟨B, twisted : deg B ψ ≤ 2 * deg B (X + D), plain : deg B ψ ≤ 2 * deg B D⟩ :=
    ((inequality hΨ (smul_ne_zero a_ne ne) Ψ_poles).and (inequality hΦ ne poles)).exists
  have deg_eq : deg B (X + D) = c * (2⁻¹ * deg B ψ - deg B D) - deg B H + deg B D := by
    simp [deg, X, Finset.sum_add_distrib, ← Finset.mul_sum, -Finset.sum_insertNone]
  have deg_pos : 0 < deg B H :=
    Finset.sum_pos' (fun e _ ↦ Finset.sum_nonneg fun i _ ↦ poleDivisor_nonneg _)
      ⟨none, by simp, Finset.sum_pos (fun i _ ↦ pole none i rfl) Finset.univ_nonempty⟩
  exact deg_pos.not_ge <|
    calc deg B H ≤ (c - 1) * (2⁻¹ * deg B ψ - deg B D) := by linarith [twisted, deg_eq]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by simpa using hc) (by linarith [plain])

variable [Fact (ℵ₀ ≤ Algebra.trdeg k ℂ)] [Fintype σ] {η : σ → F} {M : EtaleModel k η}
  (A : OrderedMonodromy M ψ Δ)

/-- **The `L²` Milnor–Wood inequality in every dimension**, the main theorem of the file. Let `A` be
an ordered monodromy on an étale model, like that of a flat circle bundle, with the group `G` and
the Euler class `ψ`. If `D` bounds the poles of an equivariant holomorphic map `Φ ≠ 0` to `ℓ²(G)`,
then `D - ψ / 2` has nonnegative degree on all movable curves, those through the generic point; so
it is pseudo-effective, by duality. We assume that `ℂ / k` has infinite transcendence degree, so
that the complex points given by embeddings `F → ℂ` are dense. -/
theorem isNonnegOnMovableCurves_sub {Φ : A.Y → ℓ²(A.G, ℂ)} (ne : Φ ≠ 0)
    (hΦ : A.p.IsHolomorphicSection A.ρ Φ) (poles : A.HasPolesLE Φ D) :
    (D - (2⁻¹ : ℚ) • ψ).IsNonnegOnMovableCurves := by
  -- The map is not zero at a point `z` above some generic point `φ`.
  have generic : Dense (A ⁻¹' Set.range M.genericPoint) :=
    M.denseRange_genericPoint.preimage A.branch.isLocalHomeomorph.isOpenMap
  obtain ⟨z, Φ_ne : Φ z ≠ 0, φ, above : M.genericPoint φ = A z⟩ := generic.inter_open_nonempty _
    (isOpen_ne.preimage hΦ.1.continuous) (ne_iff.1 ne)
  -- Take a coordinate `ξ` on a curve through the generic point. It is enough that each section `a`
  -- of `c (ψ / 2 - D) - (ξ)` is zero. Embed the constants `C` of the curve by `φ`.
  refine .of_sections_eq_zero fun C _ _ _ _ _ _ ξ hξ c hc a ha ↦ ?_
  let := (φ.comp (IsScalarTower.toAlgHom k C F)).toAlgebra
  replace ha :
      a ∈ (c • ((2⁻¹ : ℚ) • pullback C F ψ - pullback C F D) - poleDivisor C ξ).sections := by
    simpa using ha
  -- The section is regular on a model `N → M` of the curve.
  obtain ⟨N, regular, ring_le⟩ := M.ring.exists_etaleModel hξ {a}
  lift a to N.ring using regular (by simp)
  -- Map its universal cover `B` to that of `M`, taking a point `x` over `φ` to `z`.
  obtain ⟨B⟩ : Nonempty N.Cover := inferInstance
  obtain ⟨x, x_above : B x = N.genericPoint ⟨φ, fun _ ↦ rfl⟩⟩ := B.surjective _
  have start : A z = ComplexPoint.restrict ring_le (B x) := x_above ▸ above.symm
  obtain ⟨j, θ, rfl : j x = z, lifts, moves : ∀ h y, j (h • y) = θ h • j y, holomorphic⟩ :=
    A.exists_map B ring_le start
  -- Pull `Φ` back along this map `j`, and the monodromy along the induced `θ` of the groups. An arc
  -- of `N` is one of `M`, so the pull-back of `D` bounds the poles of `Φ ∘ j`.
  have pulled : B.p.IsHolomorphicSection (A.ρ.comp θ) (Φ ∘ j) :=
    ⟨hΦ.1.comp (by fun_prop) holomorphic, by simp [moves, hΦ.2, -smul_eq_mul]⟩
  have pulled_poles : B.HasPolesLE (Φ ∘ j) (pullback C F D) := fun c h _ lift ↦
    poles (c := c.map ring_le) (lift.map j.continuous lifts (moves h))
  -- As `Φ (j x) ≠ 0`, the inequality on the curve makes `a` vanish below `x`. Its value there is
  -- `φ a`, and `φ` is injective.
  have zero : B x a = 0 :=
    (A.comap ring_le lifts moves).milnor_wood_vanishing pulled pulled_poles hc ha Φ_ne
  rw [x_above] at zero
  exact (map_eq_zero φ).1 zero

end OrderedMonodromy

/-!
### Algebraic functions as sections

The field `B.p.Meromorphic` of meromorphic functions on the universal cover contains `F`. Let `φ`
embed a finite extension `L` of `F` in it, on which the fundamental group acts through
`q : π₁ → Gal(L / F)`. The integral elements `x` of `L` are holomorphic functions `integralMap φ x`.
The sections of a divisor `N` form a space of dimension `N.ell`.
-/

namespace ComplexPoint.Cover

open RiemannDomain.Meromorphic

variable [Fintype σ] {ξ : σ → F} {M : EtaleModel k ξ} {B : M.Cover} {L : Type} [Field L]
  [Algebra F L] [Algebra k L] [IsScalarTower k F L] [FiniteDimensional F L]
  {φ : L →ₐ[F] B.p.Meromorphic} {q : B.group →* Gal(L/F)} {N : CartierBDivisor k F}
  (compat : ∀ h x, φ (q h x) = h • φ x)
include compat

/-- Let `φ` embed the finite extension `L` of `F` in the meromorphic functions on the universal
cover `B` of the model `M`, equivariantly for `q : π₁ → Gal(L / F)` (`compat`). Let `x ∈ L` be
integral over the ring of `M` and a section of the pull-back of `N` to `L`. Then `N` bounds the
poles along arcs (`HasPolesLE`) of `integralMap φ x`, the holomorphic function `φ x` on `B`. -/
theorem hasPolesLE_integralMap {x : integralClosure M.ring L}
    (hx : x.1 ∈ (pullback k L N).sections) : B.HasPolesLE (integralMap φ x).1 N := by
  -- After the substitution `s ↦ s ^ m` a turn acts by `h ^ m`, which fixes `L`. So the arc extends
  -- to an arc `c'` of `L`, where the coefficient of `N` is `m` times as large.
  intro c h τ lift
  let m : ℕ+ := ⟨Nat.card Gal(L/F), Nat.card_pos⟩
  have fixed (x) : h ^ (m : ℕ) • φ x = φ x := by simp [← compat, m]
  obtain ⟨c', above : c'.germ.comp (IsScalarTower.toAlgHom k F L) = (c.expand m).germ,
      along : ∀ ζ y, c'.point (exp ζ) y = (integralMap φ y).1 (τ (m * ζ))⟩ :=
    exists_arc_of_smul_eq φ (c := c.expand m) (lift.pow m) fixed
  have order : (m : ℕ) * N c.valuation = pullback k L N c'.valuation := by
    rw [← c.apply_valuation_expand, Arc.valuation, ← above]
    rfl
  -- This coefficient bounds the pole of `x` along `c'`. Substitute `ζ / m` for the parameter `ζ`.
  calc (integralMap φ x).1 ∘ τ
    _ = fun ζ ↦ c'.point (exp (ζ / m)) x := by simp [funext_iff, along _ x, mul_div_cancel₀]
    _ =O[atBot.comap re] fun ζ ↦ ‖exp (ζ / m)‖ ^ (-((m : ℕ) * N c.valuation)) :=
      order ▸ (c'.isBigO_rpow .rfl hx).comp_tendsto (tendsto_div_comap_re_atBot m)
    -- Both sides are `exp (-N v * re ζ)`, for the valuation `v` of `c`.
    _ = (‖exp ·‖ ^ (-N c.valuation)) := by simp [funext_iff, norm_exp, ← Real.exp_mul, field]

omit compat [FiniteDimensional F L] in
/-- Let the square of `a ∈ L` have at most the poles of the coordinates of the model. Then `a` is
integral over the ring of the model, and the holomorphic function `φ a` on the universal cover is
`O(√(1 + ‖p‖))`, where `p` is the map to `ℂ^σ` given by the coordinates. -/
theorem exists_integralMap_isBigO {a : L}
    (ha : a ^ 2 ∈ (pullback k L (poleDivisor k ξ)).sections) :
    ∃ integral : IsIntegral M.ring a,
      (integralMap φ ⟨a, integral⟩).1 =O[⊤] fun z ↦ √(1 + ‖B.p z‖) := by
  -- The square is dominated by `y`, which is `1` and the coordinates, at all valuations, hence at
  -- all complex points of the integral closure.
  let y (o : Option σ) : M.ring := o.elim 1 M.coord
  have dominated : IsValuativelyDominated k (a ^ 2) (algebraMap _ L <| y ·) := by
    convert isValuativelyDominated_of_mem_sections (ne_iff.2 ⟨none, by simp⟩) ha with o
    cases o <;> rfl
  let x : integralClosure M.ring L := ⟨a, .of_pow two_pos dominated.isIntegral⟩
  let y' (o) : integralClosure M.ring L := algebraMap _ _ (y o)
  have points : (fun e : ComplexPoint k _ ↦ e (x ^ 2)) =O[⊤] fun e o ↦ e (y' o) :=
    isBigO_of_isValuativelyDominated dominated
  -- Each point `z` of the cover gives such a point `e z`, by evaluation; there `x` has the value
  -- `f z` and `y'` the values of `y` at `B z`. Compose the bound with `e`.
  let e (z) := ((B.p.holomorphic.eval z).restrictScalars k).comp ((integralMap φ).restrictScalars k)
  let f := (integralMap φ x).1
  have square : (f · ^ 2) =O[⊤] (B · ∘ y) := by
    simpa [e, y', Function.comp_def] using! points.comp_tendsto (k := e) (l' := ⊤) le_top
  have coord (z) : ‖B z ∘ y‖ ≤ √(1 + ‖B.p z‖) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
    rintro (_ | i)
    · simp [y]
    · grw [← B.branch.apply_eq, ← lt_one_add]
      exact norm_le_pi_norm (M.etale.domain (B z)) i
  exact ⟨x.2, .of_pow two_ne_zero (square.trans (.of_norm_le coord))⟩

/-- **Vectors of conjugates.** Let `k` be algebraically closed, and let `2 N` be at most the divisor
of poles of the coordinates. Then the analytic sections of `N` with values in `ℓ²(Gal(L / F))` have
dimension at least `h⁰(L, N)`. The proof takes the vectors `(φ (g a))_g` for the sections `a` of `N`
on `L`. -/
theorem ell_le_finrank_sections [IsAlgClosed k] (le : 2 • N ≤ poleDivisor k ξ) :
    (pullback k L N).ell ≤ finrank ℂ (B.sections q N) := by
  -- Let `a` be a basis of the sections. Their conjugates are holomorphic functions `u s g` of slow
  -- growth, which the group permutes.
  obtain ⟨a, independent⟩ := exists_linearIndependent_of_le_finrank (pullback k L N).ell.le_refl
  have mem (s) (g : Gal(L/F)) : g (a s) ∈ (pullback k L N).sections :=
    map_mem_sections_pullback g.toAlgHom (a s).2
  have sq_mem (s) (g : Gal(L/F)) :
      g (a s) ^ 2 ∈ (pullback k L (poleDivisor k ξ)).sections :=
    sections_mono (pullback_mono le) (by simpa using pow_mem_sections (mem s g) 2)
  choose integral growth using fun s g ↦ exists_integralMap_isBigO (φ := φ) (sq_mem s g)
  let u (s) (g : Gal(L/F)) := integralMap φ ⟨g (a s), integral s g⟩
  have permutes (s h g z) : (u s (q h * g)).1 (h • z) = (u s g).1 z :=
    integralMap_apply_smul φ (by simp [compat]) z
  -- So their vectors `Φ s` are analytic sections: the bounds for the poles and for the growth,
  -- `O(√(1 + ‖p z‖))`, hold in each of the finitely many coordinates.
  let J : (Gal(L/F) → ℂ) ≃L[ℂ] ℓ²(Gal(L/F), ℂ) :=
    (EuclideanSpace.equiv _ ℂ).symm.trans (lpPiLpₗᵢ (fun _ ↦ ℂ) ℂ).symm.toContinuousLinearEquiv
  let Φ (s z) := J fun g ↦ (u s g).1 z
  have Φ_poles (s) : B.HasPolesLE (Φ s) N := fun _ _ _ lift ↦
    lp.isBigO_of_forall fun g ↦ hasPolesLE_integralMap compat (mem s g) lift
  have hΦ (s) : B.p.IsHolomorphicSection q (Φ s) :=
    ⟨fun z ↦ (J.analyticAt _).comp (.pi fun g ↦ (u s g).2 z), permutes s⟩
  have Φ_mem (s) : Φ s ∈ B.sections q N := ⟨hΦ s, lp.isBigO_of_forall (growth s), Φ_poles s⟩
  -- They are independent, as their coordinates at `1` are the `φ (a s)`, and `φ` takes
  -- independence over `k` to independence over `ℂ`.
  have independent_ℂ : LinearIndependent ℂ fun s ↦ φ (a s) :=
    linearIndependent_comp φ (independent.map' _ (Submodule.ker_subtype _))
  have Φ_independent : LinearIndependent ℂ fun s ↦ (⟨Φ s, Φ_mem s⟩ : B.sections q N) := by
    refine Fintype.linearIndependent_iff.2 fun b zero ↦ ?_
    have relation : ∑ s, b s • u s 1 = 0 := by
      ext z
      simpa [Φ] using congr(J.symm (($zero).1 z) 1)
    have meromorphic : ∑ s, b s • φ (a s) = 0 := by
      simpa [algebraMap.coe_smul, u, toMeromorphic_integralMap] using!
        congrArg B.p.toMeromorphic relation
    exact Fintype.linearIndependent_iff.1 independent_ℂ b meromorphic
  simpa using Φ_independent.fintype_card_le_finrank

end ComplexPoint.Cover

