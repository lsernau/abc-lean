import New.Shimura.SmallForms.SmallWronskians
import New.Period.Translates.AuxiliaryForms.ChartRing

/-!
# Heights on the Hecke orbit of the base point

The period bound needs the heights of the values of modular forms at the Hecke translates of a CM
point `x₀`, as for `Δ` at the points isogenous to a CM point. Let `𝒳` be a domain.
Let cusp forms `θ_i` of weight `k` embed its quotient of a small level `L` with its affine charts,
and have algebraic values of bounded height at enough points
(`Model.IsSmall`). *Small* means at most a later term of a growth scale `τ` (`GrowthScale`);
offsets in `τ (s + …)` only count steps.

Main result (`Model.IsSmall.hasSmallHeckeValues`): for rational automorphisms
`β` of denominator `N` the `(θ_i ∣ β)(x₀)` have logarithmic height at most `C (1 + log N)`, with
`log C` small. So `C` is exponential in the data. That does no harm: `Coordinates` uses this for
fixed data, and `AuxiliaryForms.Main` uses the case of level `3` (`exists_hasSmallHeckeValues`)
with orders of vanishing that are exponential too. The idea is explained below: at a deep level the
Wronskians exceed the forms, this survives translation, and Schwarz's lemma then bounds `θ_i ∣ β` by
`θ`.
-/

open Matrix Set Size Derivation

namespace HermitianDatum

variable {n k L s : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {P : D.Model}

local notation "Θ" => holomorphicComponent D (Model.θ P)
/-- The amount by which a covariant derivative raises the degree, the weight over `k`. -/
local notation "ℓ" => (dim D + 1) * k

/-!
### The idea

Adjoin to `θ` the cusp forms of a deeper level, to get a family `v` with Wronskians `W`, and put
`ℓ = (dim 𝒳 + 1) k`. On the modular curve of level `L M` the local parameter at a cusp is
`exp (2 π i x / (L M))`. The `θ_i`, of level `L`, vanish to order at least `M` in it, but some
Wronskian of `v` only to a bounded order. So for a large `M` one has
`|v_j| ^ (2 ℓ + 1) |θ_i| ≤ A max |W| ^ (2 k)` at all places (`SmallForms.SmallWronskians`); both
sides have the weight `k (2 ℓ + 2)`. Translation by `β` is multiplicative and commutes with
Wronskians, so the `v ∣ β` satisfy this with the same `A`. It says that the derivatives of the
`v ∣ β` are large, which is the hypothesis of Schwarz's lemma (`SchwarzAllPlaces`). Only the level
of `v ∣ β` depends on `N`, and it costs `O(log N)`.

In this file `P.θ` is the family `θ` and `β` is a Hecke map; boundary
forms are written `θ_b`. In `HasSmallHeckeValues k Θ m Y` the level is at most `2 ^ Y`, and
the height for denominators up to `2 ^ X` is at most `m (Y + X)`.
-/

/-- Translation keeps a bound of a product of forms by Wronskians, as it is multiplicative and takes
the Wronskians of the `V j` to those of their translates. -/
theorem IsRealAut.integrallyDominates_wronskianPow_slashHom {β} (aut : D.IsRealAut β) {ι : Type}
    {V : ι → D.holomorphic} {ω : ℂ} {e q : ℕ} {i j}
    (dominated : IntegrallyDominates e 2 (fun I ↦ ω • D.wronskianPow k (V ∘ I))
      (q • (V j ^ (2 * ℓ + 1) * V i))) :
    IntegrallyDominates e 2 (fun I ↦ ω • D.wronskianPow k ((aut.slashHom k <| V ·) ∘ I))
      (q • (aut.slashHom k (V j) ^ (2 * ℓ + 1) * aut.slashHom k (V i))) := by
  convert aut.integrallyDominates_slashHom (w := k * (1 + ℓ)) dominated
  · rw [_root_.map_smul, wronskianPow, Function.comp_def, ← D.fixedChart.slashHom_wronskian]
    simp only [D.fixedChart.slashHom_eq, map_pow, Function.comp_def]
    ring_nf
  · simp only [D.fixedChart.slashHom_eq, map_nsmul, map_mul, map_pow]
    ring

namespace Model.IsSmall

variable (hθ : P.IsSmall k τ s)
include hθ

/-- **Heights at `x₀`.** Let the coordinates `θ` of a small model have algebraic values, of
degree and logarithmic height at most `2 ^ τ s`, at rational translates of `x₀` that determine a
cusp form, among them `x₀` (`HasSmallTestValues`). Then one algebraic integer `q ≠ 0` makes all
`q θ_i (x₀)` algebraic integers; they and `q` have conjugates at most `2 ^ g`, with
`g = 2 ^ τ (s + 2900)`. -/
theorem hasSmallDenominator_basePoint :
    HasSmallDenominator (2 ^ τ (s + 2900)) fun i => evalAtPoint D.basePoint (Θ i) := by
  -- Each value is a root of a small integer polynomial, and there are few values.
  have value (i) : evalAtPoint D.basePoint (Θ i) ∈ smallPolyRoots (2 ^ τ s) ∅ :=
    Set.mem_of_eq_of_mem (toHolomorphic_apply (hθ.mem_automorphicForms i).1.1 _)
      (hθ.base_mem_smallPolyRoots i)
  exact HasSmallDenominator.of_mem_smallPolyRoots value (by small [hθ.card_le])

section

variable {J : P.Atlas k} {m : ℕ} (large : 2 ^ τ (s + 2732) ≤ m)
include large

/-- **Bounds for the derivatives of the coordinates.** Let `τ s` bound the forms `θ` and their
values at enough points, and let `m ≥ 2 ^ τ (s + 2732)`; the offset counts the steps of elimination.
On each chart, with `x = θ / θ_b`, one integer `0 < p ≤ 2 ^ m` has `|p ∂x_i / ∂t_q| ≤ 2 ^ m ‖x‖ ^ m`
at all places. -/
theorem exists_integrallyDominates_partialDeriv {Λ} (A : IsChartOfLevel J Λ) :
    ∃ p ∈ Ioc 0 (2 ^ m), ∀ q i,
      IntegrallyDominates m m A.coord (p • A.partialDeriv q (A.coord i)) := by
  -- The `x_i`, and so their derivatives `a`, are roots of small polynomials over the `t_q`.
  have hP : P.IsAutomorphic k := hθ.toIsAutomorphic
  obtain ⟨weight_le, card_le, N_le⟩ := hθ.weight_le, hθ.card_le, hθ.dim_domain_le
  have h : IsChartOfLevel J P.Γ := ⟨hP, le_rfl⟩
  let x := h.ring.val ∘ h.coord
  let a (r : Fin D.dim × P.κ) := h.partialDeriv r.1 (h.coord r.2)
  let 𝒮 (u) := smallPolyRoots (τ.exp 2 u) (range (D.affineCoord (P.θ · ∘ J)))
  have free := hP.algebraicIndependent_affineCoord J
  have small_x {u} (le : s + 2440 ≤ u) (i) : x i ∈ 𝒮 u :=
    hθ.div_mem_smallPolyRoots ((τ.exp 2).mono le) free i
  have small_a (r) : (a r).1 ∈ 𝒮 (s + 2522) :=
    Chart.partialDerivWrt_mem_smallPolyRoots (hP.det_jacobian_ne_zero J)
      (small_x (by omega) r.2) r.1
  -- The `a` are quotients of forms, so polynomials in the `x_i`. Hence they have a small
  -- denominator.
  have integral (r) : IsIntegral (Algebra.adjoin ℂ (range x)) (a r).1 :=
    have ⟨_, _, form, eq⟩ := (a r).2
    (isIntegral_adjoin_range_comp_iff h.ring.val Subtype.val_injective).2
      (isIntegral_algebraMap (x := (⟨_, h.mem_adjoin form eq⟩ : Algebra.adjoin ℂ _)))
  have few_t : Fintype.card (Fin D.dim) ≤ τ (s + 2522) := by simpa using by small
  have few_x : Fintype.card P.κ ≤ τ (s + 2522) := by small
  have few_a : Fintype.card (Fin D.dim × P.κ) ≤ τ (s + 2522) := by simpa using by small
  set g := 2 ^ τ (s + 2732)
  obtain ⟨p, hp : p ∈ Ioc 0 (2 ^ g), growth : ∀ r, IsIntegralOfGrowth g g x (p * (a r).1)⟩ :=
    exists_isIntegralOfGrowth_of_isIntegral (σ := τ.exp 2) few_t few_x few_a free
      (small_x (by omega)) small_a integral
  -- This is a bound by `max (1, ‖x‖)`, and the constant `1` is one of the `x_i`.
  refine ⟨p, ⟨hp.1, by grw [hp.2, large]⟩, fun q i ↦ IntegrallyDominates.coe_iff.1 ?_⟩
  rw [nsmul_eq_mul]
  exact IntegrallyDominates.of_range_subset ((growth (q, i)).mono large large)
    (range_subset_iff.2 (Option.rec ⟨J 0, div_self h.ne_zero⟩ mem_range_self))

/-- **One integer clears the denominators of derivatives at level `M`.** Let `M ≤ 2 ^ X`,
`m ≥ 2 ^ τ (s + 2732)` and `g ≥ m (X + 2)`. On each chart the ring of level `M` and the `∂ / ∂t_q`
satisfy the hypotheses of Bernstein's inequality and Schwarz's lemma at all places
(`IsSmallAffineRing`), in the degree `m` and at the cost `g`. So the denominator `w` is polynomial
in `M`. -/
theorem exists_isSmallAffineRing {M X g} (hM : M ∈ Ioc 0 (2 ^ X)) (le : m * (X + 2) ≤ g)
    (A : IsChartOfLevel J (D.congruenceSubgroup M)) :
    ∃ w, IsSmallAffineRing g m w A.coord A.partialDeriv := by
  obtain ⟨p, hp, speed⟩ := hθ.exists_integrallyDominates_partialDeriv large A
  -- Any `N + 2` linear forms in the coordinates are related, and `N` coordinates are independent.
  have := D.finiteIndex_congruenceSubgroup hM.1
  obtain ⟨_, _⟩ := A.finiteType, P.finiteIndex
  obtain ⟨e, e_le : e ≤ τ (s + 90), cone⟩ :=
    exists_projectsToDegree hθ.discrLE hθ.index_le hθ.weight_le hθ.mem_automorphicForms
  have free : AlgebraicIndependent ℂ fun q : Fin D.dim ↦ A.coord (J q.succ) :=
    .of_comp A.ring.val (A.automorphic.algebraicIndependent_affineCoord J)
  -- The new factor of the denominator is the order of the deck group, which alone depends on `M`,
  -- times a factorial.
  obtain ⟨G, _, G_le, invariants⟩ := A.exists_subgroup_invariants_mem_adjoin hM.1
  have ν_le := calc Nat.card G * e.factorial
    _ ≤ (2 ^ X) ^ n ^ 2 * τ (s + 90) ^ τ (s + 90) := by grw [G_le, hM.2, e_le, Nat.factorial_le_pow]
    _ ≤ (2 ^ X) ^ m * 2 ^ m := by
      grw [← large, ← (τ (s + 2732)).lt_two_pow_self]
      gcongr _ ^ ?_ * ?_ <;> small [hθ.discrLE.dim_le]
    _ = 2 ^ (m * (X + 1)) := by ring
  have small : IsSmallAffineRing (m * (X + 1) + m) m _ A.coord A.partialDeriv :=
    .of_group ⟨J 0, A.coord_zero⟩ invariants (cone.of_isHomogeneous A.aeval_coord_eq_zero)
      (by simpa using free.cardinalMk_le_trdeg) hp speed ν_le
  exact ⟨_, small.mono le⟩

end

/-- **Heights on the Hecke orbit.** Let the cusp forms `θ` embed the quotient of
level `L ≤ τ s` with its affine charts and have small test values (`Model.IsSmall`), and put
`Y = τ (s + 11000)`. For Hecke maps `β`
of one denominator at most `2 ^ X` the values `(θ_i ∣ β)(x₀)` at the CM point `x₀` have logarithmic
height at most `2 ^ Y (Y + X)`: this bounds the binary logarithms of the conjugates of a common
denominator and of the numerators, all algebraic integers. -/
theorem hasSmallHeckeValues (hL : L ∈ Ioc 0 (τ s)) (eq : P.Γ = D.congruenceSubgroup L) :
    D.HasSmallHeckeValues k Θ (2 ^ τ (s + 11000)) (τ (s + 11000)) := by
  -- At a deeper level Wronskians dominate the forms. This survives translation, and Schwarz's lemma
  -- turns it into a bound for the heights at `x₀`.
  have hP : P.IsAutomorphic k := hθ.toIsAutomorphic
  have principal : D.HasSmallTestValues (D.congruenceSubgroup L) k P.θ τ s :=
    eq ▸ hθ.toHasSmallTestValues
  -- Take a boundary form `θ_b ≠ 0` at `x₀`, and adjoin forms `η` to get a family `V` of that level.
  obtain ⟨J, ne : evalAtPoint D.basePoint (Θ (J 0)) ≠ 0⟩ :=
    hP.exists_atlas_apply_ne_zero D.basePoint
  obtain ⟨_, η, tested, below⟩ := principal.exists_isBelowWronskians hL
  let v (y) := Sum.elim (P.θ y) (η y)
  let V := D.holomorphicComponent v
  obtain ⟨q, ⟨q_pos, q_le : q ≤ 2 ^ 2 ^ τ (s + 5438)⟩, of_below⟩ :=
    tested.exists_integrallyDominates_wronskianPowers hP J (e := .inl) rfl
  have dominated (i j) : IntegrallyDominates (2 ^ τ (s + 5438)) 2
      (fun I ↦ P.wronskianFactor k • D.wronskianPow k (V ∘ I))
      (q • (V j ^ (2 * ℓ + 1) * V (.inl i))) := by
    simpa only [funext (holomorphicComponent_wronskianPowers (tested.mem_boundedForms · |>.1)),
      nsmul_eq_mul] using! of_below _ (below i) j
  -- Take maps `β` of a denominator `N ≤ 2 ^ X`. One number `g`, linear in `X`, bounds all costs.
  obtain ⟨dim_le, N_le, weight_le⟩ := hθ.discrLE.dim_le, hθ.dim_domain_le, hθ.weight_le
  refine
    { hasLogLevelLE := ⟨L, ⟨hL.1, by small [hL.2]⟩, principal.mem_formSpace⟩
      weight_mem := ⟨hθ.pos, by small⟩
      le_two_pow := le_rfl
      hasSmallDenominator_heckeTranslates X N hN := ?_ }
  set g := 2 ^ τ (s + 8000) * (1 + X)
  have le_g {x} (le : x ≤ 2 ^ τ (s + 8000)) : x ≤ g := le_mul_of_le_of_one_le le le_self_add
  -- The translates `u` satisfy the same bound. They have a level `M ≤ 2 ^ Y`, with `Y` linear in
  -- `X`.
  let u (a : {η // D.IsHecke N η} × P.κ) (j) := a.1.2.isRealAut.slashHom k (V j)
  have translated (a j) :
      IntegrallyDominates g 2 (fun I ↦ P.wronskianFactor k • D.wronskianPow k (u a ∘ I))
        (q • (u a j ^ (2 * ℓ + 1) * u a (.inl a.2))) :=
    a.1.2.isRealAut.integrallyDominates_wronskianPow_slashHom
      ((dominated a.2 j).mono (le_g (by small)))
  set M := L * τ (s + 80) * N ^ 2 with hM
  have hu (a j) : u a j ∈ D.formSpace (D.congruenceSubgroup M) k :=
    a.1.2.slashHom_mem_formSpace (tested.mem_formSpace j)
  let Y := L * τ (s + 80) + X * 2
  have M_mem : M ∈ Ioc 0 (2 ^ Y) :=
    ⟨mul_pos (mul_pos hL.1 (τ.one_le _)) (pow_pos hN.1 2), by
      grw [hM, hN.2, pow_add, pow_mul 2 X, ← Nat.lt_two_pow_self]⟩
  -- Schwarz's lemma applies to the ring of forms of that level.
  set m := 2 ^ τ (s + 2732) with hm
  have size_le : m * (Y + 2) ≤ g :=
    calc _ ≤ m * (L * τ (s + 80) + 2) * (1 + X) := by lia
      _ ≤ g := Nat.mul_le_mul_right _ (by small [hL.2, hm])
  have h : IsChartOfLevel J (D.congruenceSubgroup M) :=
    ⟨hP, (congruenceSubgroup_anti (by simp [M, mul_assoc])).trans eq.ge⟩
  obtain ⟨w, small : IsSmallAffineRing g m w h.coord h.partialDeriv⟩ :=
    hθ.exists_isSmallAffineRing le_rfl M_mem size_le h
  have q_mem : q ∈ Ioc 0 (2 ^ g) :=
    ⟨q_pos, q_le.trans (Nat.pow_le_pow_right two_pos (le_g (by small)))⟩
  -- So the `(θ_i ∣ β) / θ_b` are bounded at all places.
  let φ := RiemannDomain.toMeromorphic (p := D.riemannDomain)
  let d := ℓ * (m + 2) + 1
  have bounded : IntegrallyDominatesUpToDenominator ((4 * ℓ + 1) * g) d
      (fun i ↦ φ (Θ i) / φ (Θ (J 0))) fun a ↦ φ (u a (.inl a.2)) / φ (Θ (J 0)) ^ 1 :=
    h.integrallyDominatesUpToDenominator_of_wronskians small hu q_mem translated
      (le_g (by small [hm]))
  -- Evaluate at `x₀`, where the `θ_i` are small: translate by the identity.
  have point : HasSmallDenominator g fun i ↦ evalAtPoint D.basePoint (Θ i) :=
    hθ.hasSmallDenominator_basePoint.mono (le_g (by small))
  have values : HasSmallDenominator ((4 * ℓ + 1) * g + (d + 1) * g + d * g)
      fun a ↦ evalAtPoint D.basePoint (u a (.inl a.2)) := by
    simpa using isRealAut_one.hasSmallDenominator_slashHom h.ne_zero bounded
      (ψ := evalAtPoint D.basePoint) (by simpa using ne) (by simpa using point)
  exact values.mono <| calc (4 * ℓ + 1) * g + (d + 1) * g + d * g
    _ = (ℓ * (2 * m + 8) + 4) * 2 ^ τ (s + 8000) * (1 + X) := by ring
    _ ≤ 2 ^ τ (s + 11000) * (τ (s + 11000) + X) :=
      Nat.mul_le_mul (by small [hm]) (by grw [← τ.one_le])

end Model.IsSmall

/-- **Forms of level `3` with bounded heights on the Hecke orbit exist.** Let `τ s` bound the Lie
lattice and its CM base point `x₀` (`HasSmallSpecialBasePoint`), let `0 < q ≤ τ s` and
`Y = τ (s + 17510)`. Some forms `θ`, of a weight divisible by `q`, embed the quotient of level `3`
with size at most `τ (s + 6510)` (`IsEmbeddingOfSizeLE`: a bound for their weight and number
and for the index). For Hecke maps `β` of one denominator
at most `2 ^ X` the `(θ_i ∣ β)(x₀)` have logarithmic height at most `2 ^ Y (Y + X)`. At level `3`
the group acts freely. The hypothesis `hτ` says that each bound `τ.dim` for exponents is at least
`2` to the power of the one before. `AuxiliaryForms.Main` applies this to a scalar extension. -/
theorem exists_hasSmallHeckeValues (hτ : τ.DimAbsorbs (2 ^ ·))
    (base : D.HasSmallSpecialBasePoint τ s) {q : ℕ} (pos : 0 < q) (hq : q ≤ τ s) :
    ∃ (w : ℕ) (P : D.Model), q ∣ w ∧
      D.IsEmbeddingOfSizeLE (D.congruenceSubgroup 3) w (τ (s + 6510)) P.θ ∧
      D.HasSmallHeckeValues w (D.holomorphicComponent P.θ) (2 ^ τ (s + 6510 + 11000))
        (τ (s + 6510 + 11000)) := by
  -- The group of level `3` has small index, so it has a model with small test values.
  have level : (D.congruenceSubgroup 3).index ≤ τ (s + 10) :=
    base.index_congruenceSubgroup_three_le.trans (by small)
  obtain ⟨w, -, dvd, models⟩ := base.exists_model_isSmall hτ pos hq
  obtain ⟨_, θ, hθ, small : hθ.toModel.IsSmall w τ (s + 6510)⟩ :=
    models (s + 10) le_self_add le_rfl level
  have heights := small.hasSmallHeckeValues ⟨by omega, by small⟩ rfl
  exact ⟨w, hθ.toModel, dvd, small.toIsEmbeddingOfSizeLE, heights⟩

end HermitianDatum
