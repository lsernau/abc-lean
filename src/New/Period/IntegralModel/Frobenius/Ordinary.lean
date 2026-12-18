import Lib.LinearAlgebra.Determinant.Bounds
import Lib.Padic.Ring.Fraction
import New.Period.IntegralModel.EtaleTower
import New.Period.IntegralModel.Frobenius.CanonicalLift

/-!
# The ordinary locus and the canonical subgroup

This file lifts Frobenius on the ordinary locus of a Shimura variety, as `E ↦ E / C` does on a
modular curve for Katz's canonical subgroup `C` (a known result).

Setting: `T` is the tower of congruence covers, `p` a split prime of good reduction (`SplitPrime`),
`𝓞` the ring of an affine open set `c` (a *chart*) of the integral model of a level `H` prime to
`p`. *Vertices*, cosets of `G(ℤ_p)` with `o` the coset of `1`, index the Hecke translates at `p`. A
*Gauss place* is a valuation ring of the function field over the generic point modulo `p`; there
one neighbour of `o`, the *parent*, has the role of `E / C` (`HasParent`). The automorphism `β` of
`T` acts on `𝓞` as Frobenius at the Gauss places with the parent `β o` (`IsFrobeniusStep`).
Integrality at these places defines the *ordinary ring* `𝓑 ⊇ 𝓞`, like the functions on the
canonical component of `X₀(p)`.

Main result (`IsFrobeniusStep.exists_isDenseAway`): for some `G ∈ 𝓞`, a substitute for the Hasse
invariant, `𝓑` is `𝓞[1 / G]` modulo each `p ^ m`, with exponents of `G` polynomial in `m`. So a
`p`-adic point of `𝓑` is determined by its values on `𝓞`, and `β : 𝓞 → 𝓑`, the `p`-th power modulo
`p`, lifts Frobenius. Idea: a function `w` (`hasseTerm`) is a unit on the canonical component and
divisible by `p` on the others, so an integral multiple of `w ^ m` is congruent modulo `p ^ m` to
its trace, which lies in `𝓞`; `G` is the trace of `w`.
Used in `Rigidity`, `Main`, `Display` and `Crystalline.Igusa`.

Reference: Katz, p-adic properties of modular schemes and modular forms, 1973, Thm 3.1 (modular
curves); Madapusi, Youcis, On canonicity for integral models of Shimura varieties with hyperspecial
level, 2026, Lemma 7.4.10, Thm 7.4.21.
-/

open Matrix MulSemiringAction Pointwise

noncomputable section

namespace HermitianDatum.CongruenceTower.SplitPrime

open CongruenceTower.SplitFrame

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
    [Fact p.Prime]
  {v : PadicPlace p} [T.GoodReduction v] (e : T.SplitPrime v) {Ω : Type} [Field Ω]
  {O : ValuationSubring Ω} {V : ValuationSubring T.FunctionField} {η : T.Point Ω} {β κ : T.Symmetry}
  {H : Subgroup T.Symmetry} {a : T.FunctionField} {m : ℕ} {z z' : e.Vertex p}

open MinusculeChevalleyLattice ChevalleyLattice in
/-- **Strong approximation at `p`.** Up to `M(ℤ_p)`, for the centraliser `M` of `μ`, each element of
`G(ℤ_p)` is the component of an element of `inertiaGroup`, the Galois group of the tower over the
levels prime to `p`. -/
theorem exists_inv_mul_mem_levi {a} (ha : a ∈ e.padicIntegralGroup p) : ∃ ι ∈ T.inertiaGroup p,
    (e.localComponent ι)⁻¹ * a ∈ e.padicIntegralLevi p := by
  -- Write `a = u m` with `m` in `M` and `u` a product of exponentials, so a component.
  obtain ⟨k, hk, rfl⟩ := ha
  obtain ⟨u, elementary, m, levi, rfl⟩ :=
    exists_elementaryGroup_mul_levi_eq e.isLargeCharacteristic hk
  obtain ⟨ι, away, eq⟩ :=
    e.exists_localComponent_eq (e.map_mem_elementaryGroup _ (by simp) elementary)
  have integral : e.localComponent ι ∈ e.padicIntegralGroup p :=
    ⟨u, identityComponent_le_classStabilizer (elementaryGroup_le_identityComponent _ elementary),
      eq.symm⟩
  have inertial : ι ∈ T.inertiaGroup p := mem_inertiaGroup_of_mem_integralGroup
    (e.localComponent_mem_padicIntegralGroup_iff.1 integral) away
  refine ⟨ι, inertial, (mul_mem_cancel_left (inv_mem integral)).2 ⟨_, hk, rfl⟩, ?_⟩
  simpa [eq] using e.map_mem_gradedAut _ levi

open MinusculeChevalleyLattice in
/-- **Transitivity on the neighbours above `o`**, the vertices `z = g o` with `g μ(p)⁻¹ o = o`, that
is, with `o` below `z` (for a modular curve, the `p + 1` quotients by a subgroup of order `p`). Any
such `z` is moved to any other `z'` by an element of `inertiaGroup`, the Galois group of the tower
over the levels prime to `p`. -/
theorem exists_smul_eq_of_mem_below (hz : e.baseVertex ∈ e.neighborsBelow z)
    (hz' : e.baseVertex ∈ e.neighborsBelow z') :
    ∃ ι ∈ T.inertiaGroup p, ι • z = z' := by
  have reach {z} (hz : e.baseVertex ∈ e.neighborsBelow z) :
      ∃ ι ∈ T.inertiaGroup p, ι • ↑(e.stepDown p)⁻¹ = z := by
    -- Write `z = ι m μ(p) o` with `m` in `M(ℤ_p)`, which fixes `μ(p) o`.
    obtain ⟨g, same, rfl⟩ := mem_neighborsBelow_iff.1 hz
    obtain ⟨ι, hι, integral, levi⟩ :=
      e.exists_inv_mul_mem_levi (a := g) (by simpa using inv_mem (QuotientGroup.eq.1 same))
    refine ⟨ι, hι, QuotientGroup.eq.2 ?_⟩
    rw [← (commute_stepDown levi).mul_inv_cancel] at integral
    simpa [mul_assoc] using integral
  obtain ⟨⟨ι, hι, rfl⟩, ι', hι', rfl⟩ := And.intro (reach hz) (reach hz')
  exact ⟨ι' * ι⁻¹, mul_mem hι' (inv_mem hι), by rw [mul_smul, inv_smul_smul]⟩

variable (H β) in
/-- The conditions under which a symmetry `β` of the tower (a Hecke map times a deck map, an element
of the Galois group over the lowest level) lifts Frobenius on the functions of level `H`, those
fixed by the group `H`. The model is the map `E ↦ E / C` that sends an ordinary elliptic curve to
its quotient by the canonical subgroup. A *Frobenius element* of a Gauss place (a place over the
generic point modulo `p`) is a symmetry `φ`, integral away from `p`, that raises residues to the
`p`-th power and moves `o` to its *parent*: the neighbour above `o` whose Hecke map has a Jacobian
determinant of the size of `p ^ N`, for the dimension `N`, as a lift of Frobenius has. The
conditions say that `β` is such an element for one Gauss place and that `H` is large. They imply
that each Frobenius element `φ` with `φ o = β o` lies in `β H`, so acts like `β` at level `H`. -/
structure IsFrobeniusStep : Prop where
  /-- `β` is a Frobenius element of some Gauss place: it raises residues to the `p`-th power, and
  `β o` is the parent of `o` there. -/
  exists_isCanonicalLift : ∃ V, e.IsCanonicalLift V β
  /-- The level `H` is prime to `p`: it contains the deck maps that are trivial away from `p`. -/
  inertiaGroup_le : T.inertiaGroup p ≤ H
  /-- `H` is the group of the deck maps in some group `G` that contains the Frobenius elements of
  all Gauss places, for example the group of all symmetries. So if `φ` is a Frobenius element and
  `β⁻¹ φ` is a deck map, then `β⁻¹ φ` lies in `H`. -/
  exists_eq_inf : ∃ G : Subgroup T.Symmetry, H = T.deckGroup ⊓ G ∧
    ∀ {V φ}, e.IsCanonicalLift V φ → φ ∈ G

variable (c : T.AffineChart v H)

variable (β) in
/-- The **ordinary ring**, the analogue of the functions on the component of `X₀(p)` whose ordinary
points are elliptic curves with their canonical subgroup. It is the target of the Frobenius lift
`β`. It consists of the invariants of the stabiliser of `β o` in `H` that are regular where the
chart and its translate by `β` are defined, and integral at the Gauss places on that component
(`HasParent`). -/
def ordinaryRing : Subring T.FunctionField :=
  (c.functions ⊔ β • c.functions) ⊓ (⨅ V : {V // e.HasParent V (β • e.baseVertex)}, V.1.toSubring) ⊓
    (FixedPoints.subfield ↥(H ⊓ MulAction.stabilizer T.Symmetry (β • e.baseVertex))
      T.FunctionField).toSubring

local notation "𝓑" => ordinaryRing e β c

variable {e c} in
/-- The three conditions that define the ordinary ring: regular, integral, invariant. -/
theorem mem_ordinaryRing : a ∈ 𝓑 ↔ a ∈ c.functions ⊔ β • c.functions ∧
    (∀ V, e.HasParent V (β • e.baseVertex) → a ∈ V) ∧
      ∀ κ ∈ H, κ • β • e.baseVertex = β • e.baseVertex → κ • a = a := by
  rw [ordinaryRing, Subring.mem_inf, Subring.mem_inf, and_assoc]
  exact and_congr_right' <| and_congr (by simp) (Subtype.forall.trans (by simp))

variable (β) in
/-- The ring of the chart lies in the ordinary ring. -/
theorem ring_le_ordinaryRing : c.ring ≤ 𝓑 := fun _ ha ↦
  have ⟨integral, fixed⟩ := AffineChart.mem_ring.1 ha
  mem_ordinaryRing.2 ⟨le_sup_left (a := c.functions) integral.1,
    fun V place ↦ (AffineChart.mem_integers.1 integral).2 V place.isGauss, fun κ hκ _ ↦ fixed κ hκ⟩

variable (β) in
/-- The inclusion of the ring of the chart in the ordinary ring. -/
abbrev toOrdinaryRing : c.ring →+* 𝓑 := Subring.inclusion (e.ring_le_ordinaryRing β c)

local notation "ι" => toOrdinaryRing e β c

/-- **Equivariant families of forms give elements of the ordinary ring.** Let `F` attach an
automorphic form (of any level) to each vertex, with `κ F (β o) = F (κ β o)` for all deck maps `κ`
(elements of the Galois group over the lowest level). Let `f` be the function made from `F (β o)` by
dividing its part of degree `j` by `θ₀ ^ j`, for the first coordinate `θ₀` of the chart (`c.J.ξ`).
It is regular on the generic fibre of the chart and fixed by the deck maps that fix `β o`. So it
lies in the ordinary ring if it is integral at the places over the generic point modulo `p` where
`β o` has the role of `E / C` (`HasParent`). -/
theorem apply_mem_ordinaryRing {F : e.Vertex p → T.formRing}
    (smul : ∀ κ ∈ T.deckGroup, κ • F (β • e.baseVertex) = F (κ • β • e.baseVertex))
    (le : ∀ V, e.HasParent V (β • e.baseVertex) →
      V.valuation (c.J.ξ (F (β • e.baseVertex))) ≤ 1) :
    c.J.ξ (F (β • e.baseVertex)) ∈ 𝓑 := by
  refine mem_ordinaryRing.2 ⟨?_, fun V place ↦ ?_, fun κ hκ fixes ↦ ?_⟩
  · -- Regular: the function of a form is regular already on the chart.
    exact le_sup_left (a := c.functions) (c.apply_mem_functions _)
  · -- Integral at `V`, by hypothesis.
    exact V.mem_of_valuation_le_one _ (le V place)
  · -- Invariant: `κ` takes it to the function of `F (κ β o) = F (β o)`.
    rw [c.J.smul_ξ (c.le hκ), smul κ (c.le hκ), fixes]

variable (β) in
/-- The substitute `w` for the Hasse invariant in the ordinary ring. Let `θ₀` be the first
homogeneous coordinate of the chart, a form of weight `k`, and `N` the dimension. The Hasse form of
`β o` (`hasseForm`) is the product of the forms `p ^ (N k) θ_y`, where `θ_y` is the Hecke translate
of `θ₀` to the vertex `y` and `y` runs over the neighbours below `o` that are opposite to `β o`
(`bigCell`; for `PGL₂`, the `p` neighbours in the tree other than `β o`). The function `w` is this
form divided by a power of `θ₀`. If `β o` is a neighbour above `o`, then `w` is a unit at the Gauss
places with the parent `β o` and divisible by `p` at the others: on `X₀(p)` modulo `p` it vanishes
on the non-canonical component and not on the canonical one. -/
def hasseTerm : 𝓑 :=
  ⟨c.J.ξ (e.hasseForm (c.J 0) (β • e.baseVertex)), e.apply_mem_ordinaryRing c
    (fun _ ↦ e.smul_hasseForm) fun _ place ↦ place.isGauss.valuation_le_one e.hasseForm_mem⟩

variable {c} in
/-- **Conjugates of the ordinary ring.** Let `V` be a place over the generic point modulo `p` and
`κ` a deck map (an element of the Galois group over the lowest level). If `κ β o` is the parent of
`o` at `V` (the analogue of `E / C`), then `κ` maps the ordinary ring into `V`. -/
theorem smul_mem_of_hasParent (hκ : κ ∈ T.deckGroup)
    (parent : e.HasParent V (κ • β • e.baseVertex)) (a) (ha : a ∈ 𝓑) : κ • a ∈ V := by
  -- As `κ` fixes `o`, the vertex `β o` is the parent at the place `κ⁻¹ V`.
  have place : e.HasParent (V.comap (toRingHom _ _ κ)) (β • e.baseVertex) :=
    ⟨parent.isGauss.comap_of_mem hκ, fun J ↦
      (IsExtremalNeighbour.comap_smul_iff (deckGroup_le_integralAwayGroup hκ)).2
        (by simpa only [e.smul_baseVertex_of_mem hκ] using parent.onChart J)⟩
  -- So `a` lies in `κ⁻¹ V`, that is, `κ a` lies in `V`.
  obtain ⟨-, integral, -⟩ := mem_ordinaryRing.1 ha
  exact integral _ place

/-- An element of the ordinary ring is divisible by `p ^ m` if its valuation is at most that of
`p ^ m` at each Gauss place with the parent `β o`. -/
theorem pow_dvd_of_valuation_le {f : 𝓑}
    (le : ∀ V, e.HasParent V (β • e.baseVertex) → V.valuation f ≤ V.valuation p ^ m) :
    (p : 𝓑) ^ m ∣ f :=
  Point.dvd_of_valuation_le rfl
    (le_sup_left (a := c.functions) (c.inv_natCast_mem_functions (m := p ^ m)))
    (by simp [NeZero.ne p]) (by simpa using le)

/-- **Descent to level `H` by the trace.** Let `f` in the ordinary ring be regular on the generic
fibre of the chart and integral at every Gauss place (`c.integers`), and let `w` be `hasseTerm`,
the substitute for the Hasse invariant in the ordinary ring. Then `w ^ m f` is congruent modulo
`p ^ m`, in the ordinary ring, to an element of the ring of the chart (`rangeMod`).
For modular curves: a function on `X₀(p)` that `p ^ m` divides on the non-canonical component is
congruent modulo `p ^ m`, on the canonical one, to its trace to the level prime to `p`. -/
theorem hasseTerm_pow_mul_mem_rangeMod {f : 𝓑} (hf : f.1 ∈ c.integers) :
    e.hasseTerm β c ^ m * f ∈ (ι).rangeMod p m := by
  -- At a place with the parent `β o` a conjugate `κ g ≠ g` of this product `g` has as a factor the
  -- Hasse form of the vertex `κ β o`, which is not the parent.
  set g := e.hasseTerm β c ^ m * f
  have mem : g.1 ∈ c.integers := mul_mem (pow_mem (c.apply_mem_integers e.hasseForm_mem) m) hf
  have conjugate {V κ} (place : e.HasParent V (β • e.baseVertex)) (hκ : κ ∈ H)
      (moves : κ • g.1 ≠ g) :
      V.valuation (κ • g.1) ≤ V.valuation p ^ m := by
    have ne : κ • β • e.baseVertex ≠ β • e.baseVertex :=
      fun fixes ↦ moves ((mem_ordinaryRing.1 g.2).2.2 κ hκ fixes)
    have above := e.baseVertex_mem_neighborsBelow_smul (c.le hκ) place.mem_neighborsBelow
    have eq : κ • g.1 = c.J.ξ (e.hasseForm (c.J 0) (κ • β • e.baseVertex)) ^ m * κ • f.1 := by
      simp [g, hasseTerm, c.J.smul_ξ (c.le hκ), e.smul_hasseForm (c.le hκ)]
    have integral : κ • f.1 ∈ V :=
      (AffineChart.mem_integers.1 (c.smul_mem_integers (c.le hκ) hf)).2 V place.isGauss
    grw [eq, map_mul, map_pow, place.valuation_hasseForm_le above ne,
      (V.valuation_le_one_iff _).2 integral, mul_one]
  -- For the sum `t` of the orbit of `g`, the difference `t - g` lies in each additive group that
  -- contains the other conjugates.
  have := FunctionField.isIntegral c.le
  obtain ⟨t, fixed, trace⟩ := MulAction.exists_trace
    ((this.isIntegral g.1).isAlgebraic.finite_orbit H)
  have integral : t - g ∈ c.integers :=
    trace c.integers.toAddSubgroup fun κ _ ↦ c.smul_mem_integers (c.le κ.2) mem
  have close (V) (place : e.HasParent V (β • e.baseVertex)) :
      V.valuation (t - g) ≤ V.valuation p ^ m :=
    trace (V.valuation.leAddSubgroup _) fun κ ↦ conjugate place κ.2
  let t' : c.ring := ⟨t, by simpa using add_mem mem integral, fixed⟩
  exact RingHom.mem_rangeMod.2 ⟨t', dvd_sub_comm.1 (e.pow_dvd_of_valuation_le c close)⟩

/-- **Integral functions have poles of polynomial order.** Let `G` in the ring of the chart be
congruent to `hasseTerm` modulo `p`. Let `f` in the ordinary ring be regular on the generic fibre of
the chart and integral at every Gauss place. Then for some polynomial `P` and all `m`,
`G ^ P(m) * f` is congruent modulo `p ^ m` to an element of the ring of the chart
(`polynomialPoles`). The proof gives `P(m) = 2 m`. -/
theorem mem_polynomialPoles_of_mem_integers {G : c.ring} (near : ↑p ∣ ι G - e.hasseTerm β c)
    {f : 𝓑} (mem : f.1 ∈ c.integers) : f ∈ (ι).polynomialPoles p G := by
  -- In the ring `S` of such functions lie `G` and the Hasse form `w` of `β o`.
  let S := c.integers.comap (𝓑).subtype
  let w : S := ⟨e.hasseTerm β c, c.apply_mem_integers e.hasseForm_mem⟩
  let G : S := ⟨ι G, G.2.1⟩
  replace near : ↑p ∣ (G - w).1 := near
  -- By the binomial theorem `G ^ (2 m) = x w ^ m + y (G - w) ^ m`. Now `w ^ m x f` descends by the
  -- trace, and `p ^ m` divides the second term.
  refine ⟨2 * .X, fun m : ℕ ↦ ?_⟩
  obtain ⟨x, y, eq⟩ : ∃ x y, x * w ^ m + y * (G - w) ^ m = G ^ (2 * m) := by
    simpa [Ideal.mem_span_pair] using (Ideal.span {w ^ m, (G - w) ^ m}).add_pow_mem_of_pow_mem_of_le
      (k := 2 * m) (Ideal.subset_span (.inl rfl)) (Ideal.subset_span (.inr rfl)) (by omega)
  have close : (p : 𝓑) ^ m ∣ (G ^ (2 * m) - x * w ^ m).1 := by
    simpa [← eq] using (pow_dvd_pow_of_dvd near m).mul_left y.1
  have trace : w ^ m * (x * f) ∈ (ι).rangeMod p m :=
    e.hasseTerm_pow_mul_mem_rangeMod c (mul_mem x.2 mem)
  refine RingHom.mem_rangeMod_of_dvd_sub trace ?_
  simpa [sub_mul, mul_assoc, mul_left_comm] using close.mul_right f

namespace IsFrobeniusStep

variable {e} (h : e.IsFrobeniusStep β H)
include h

/-- The components of `β` at the primes other than `p` are integral and congruent to `1` modulo the
lowest level of the tower. -/
theorem mem : β ∈ T.integralAwayGroup p :=
  have ⟨_, lift⟩ := h.exists_isCanonicalLift
  lift.mem_isometryGroup.1

/-- The vertex `β o` is a neighbour above `o`, that is, of the form `g o` with `g μ(p)⁻¹ o = o`. -/
theorem mem_below : e.baseVertex ∈ e.neighborsBelow (β • e.baseVertex) :=
  have ⟨_, lift⟩ := h.exists_isCanonicalLift
  lift.mem_neighborsBelow

variable {c} in
/-- **The congruence relation at a place.** Let `V` lie over the generic point modulo `p`, on the
component where `β o` is the parent (`HasParent`). Then `β a ≡ a ^ p` modulo `V` for each `a` in the
ring of the chart. -/
theorem valuation_smul_sub_pow_lt (place : e.HasParent V (β • e.baseVertex)) (ha : a ∈ c.ring) :
    V.valuation (β • a - a ^ p) < 1 := by
  -- A Frobenius element `φ` of `V` lies in `β H`: it has `φ o = β o`, and like `β` it lies in the
  -- group `G` that cuts out `H`.
  obtain ⟨φ, lift⟩ := e.exists_isCanonicalLift place.isGauss
  have deck : β⁻¹ * φ ∈ T.deckGroup := e.inv_mul_mem_deckGroup h.mem lift.mem_isometryGroup.1
    (lift.unique place)
  obtain ⟨G, eq, frobenius⟩ := h.exists_eq_inf
  obtain ⟨_, lift'⟩ := h.exists_isCanonicalLift
  have mem : β⁻¹ * φ ∈ H := eq.ge ⟨deck,
    G.mul_mem (G.inv_mem (frobenius lift')) (frobenius lift)⟩
  have same : φ • a = β • a := by
    simpa [mul_smul, inv_smul_eq_iff] using (AffineChart.mem_ring.1 ha).2 _ mem
  exact same ▸ lift.isFrobenius a ((AffineChart.mem_integers.1 ha.1).2 V place.isGauss)

/-- The level `H` is unramified at the Gauss places: it contains their inertia groups, as the group
`G` that cuts it out contains their Frobenius elements. -/
theorem isEtaleTower : T.IsEtaleTower v H := fun _ chart _ hκ ↦
  have ⟨_, eq, frobenius⟩ := h.exists_eq_inf
  eq.ge ⟨hκ.1, e.placeInertia_le chart (fun _ ↦ frobenius) hκ⟩

variable {c} in
/-- The inertia group of a Gauss place with the parent `β o` fixes the elements of the ordinary
ring, as it lies in `H` and fixes `β o`. -/
theorem smul_eq_of_mem_inertia (place : e.HasParent V (β • e.baseVertex))
    (hκ : κ ∈ T.placeInertia V) (ha : a ∈ 𝓑) : κ • a = a :=
  (mem_ordinaryRing.1 ha).2.2 κ (h.isEtaleTower place.isGauss hκ)
    (place.smul_eq_of_mem_placeInertia hκ)

/-- An element of the ordinary ring that vanishes modulo each Gauss place with the parent `β o` is
divisible by `p`, because the ring is unramified at these places. -/
theorem dvd_of_valuation_lt {f : 𝓑}
    (small : ∀ V, e.HasParent V (β • e.baseVertex) → V.valuation f < 1) : ↑p ∣ f := by
  rw [← pow_one (p : 𝓑)]
  exact e.pow_dvd_of_valuation_le c fun V place ↦ (place.isGauss.valuation_le_of_fixed
    (fun κ ↦ h.smul_eq_of_mem_inertia place κ.2 f.2) (small V place)).trans_eq (pow_one _).symm

/-- The ordinary ring contains the Taylor coefficients of its elements in the étale coordinates of
the chart. -/
theorem coeff_taylor_mem (ha : a ∈ 𝓑) (α) : (taylor c.J a).coeff α ∈ 𝓑 := by
  obtain ⟨regular, integral, fixed⟩ := mem_ordinaryRing.1 ha
  refine mem_ordinaryRing.2 ⟨c.coeff_taylor_mem_functions_sup a regular α,
    fun V place ↦ ?_, fun κ hκ fixes ↦ ?_⟩
  · -- Inertia at `V` fixes `a`, so its Taylor series is integral with it.
    exact place.isGauss.coeff_taylor_mem
      (fun κ ↦ h.smul_eq_of_mem_inertia place κ.2 ha) (integral V place) α
  · -- Deck maps fix the coordinates, so they commute with Taylor expansion.
    rw [← coeff_taylor_smul c.J (c.le hκ), fixed κ hκ fixes]

/-- The symmetry `β` maps the ring of the chart into the ordinary ring. For modular curves this is
the pull-back along the map `(E, C) ↦ E / C` from `X₀(p)`. -/
theorem smul_mem (a) (ha : a ∈ c.ring) : β • a ∈ 𝓑 := by
  obtain ⟨integral, fixed⟩ := AffineChart.mem_ring.1 ha
  refine mem_ordinaryRing.2 ⟨smul_mem_sup a integral.1,
    fun V place ↦ ?_, fun κ hκ fixes ↦ ?_⟩
  · -- `β a` is congruent to `a ^ p`.
    simpa using add_mem (V.mem_of_valuation_le_one _ (h.valuation_smul_sub_pow_lt place ha).le)
      (pow_mem ((AffineChart.mem_integers.1 integral).2 V place.isGauss) p)
  · -- `κ` fixes `β a`, as `β⁻¹ κ β ∈ H`: the group `G` that cuts out `H` contains `β` and `κ`.
    obtain ⟨G, eq, frobenius⟩ := h.exists_eq_inf
    obtain ⟨_, lift⟩ := h.exists_isCanonicalLift
    have mem : β ∈ G := frobenius lift
    have conj : β⁻¹ * κ * β ∈ H := eq.ge ⟨e.conj_mem_deckGroup (c.le hκ) h.mem fixes,
      G.mul_mem (G.mul_mem (G.inv_mem mem) (eq.le hκ).2) mem⟩
    simpa [mul_smul, inv_smul_eq_iff] using fixed _ conj

/-- The action of `β` as a ring map from the ring of the chart to the ordinary ring: the lift of
Frobenius (`dvd_frobenius_sub_pow`). -/
abbrev frobenius : c.ring →+* 𝓑 := smulHom β (h.smul_mem c)

/-- **The congruence relation**: `β f ≡ f ^ p` modulo `p` in the ordinary ring, for `f` in the ring
of the chart. -/
theorem dvd_frobenius_sub_pow (f : c.ring) : ↑p ∣ h.frobenius c f - ι f ^ p :=
  h.dvd_of_valuation_lt c fun _ place ↦ h.valuation_smul_sub_pow_lt place f.2

/-- **The substitute `w` for the Hasse invariant (`hasseTerm`) is a unit modulo `p` in the ordinary
ring**, with an explicit inverse. Let `θ₀` be the first homogeneous coordinate of the chart, `k` its
weight and `N` the dimension. The function `a = β θ₀ / (p ^ (N k) θ₀)` lies in the ordinary ring,
and `w ^ p * a ^ p ^ N ≡ 1` modulo `p` there. In the statement `dividedCoordAt` is the form
`β θ₀ / p ^ (N k)`, and `c.J.ξ` divides it by `θ₀`. -/
theorem exists_dvd_hasseTerm_pow_mul_sub_one :
    ∃ a : 𝓑, a = c.J.ξ (e.dividedCoordAt (β • e.baseVertex) (c.J 0)) ∧
      ↑p ∣ e.hasseTerm β c ^ p * a ^ p ^ D.dim - 1 :=
  let a : 𝓑 := ⟨_, e.apply_mem_ordinaryRing c (F := (e.dividedCoordAt · (c.J 0)))
    (fun _ ↦ e.smul_dividedCoordAt)
    fun _ place ↦ place.valuation_dividedCoordAt.le⟩
  -- The congruence holds at each Gauss place with the parent `β o`.
  ⟨a, rfl, h.dvd_of_valuation_lt c
    fun _ place ↦ place.valuation_hasseForm_pow_mul_sub_lt⟩

/-- **The Jacobian matrix of the Frobenius lift.** In the étale coordinates of the chart, the
Jacobian matrix of `β` is `p U` for a matrix `U` that is invertible over `ordinaryRing`, the target
of `β`. -/
theorem exists_jacobian_eq : ∃ U : GL (Fin D.dim) 𝓑,
    jacobian c.J c.J β = p • U.1.map (𝓑).subtype := by
  -- Differentiate `β t = t ^ p + p δ`. The derivatives are Taylor coefficients, so lie in the ring.
  let deriv (k) (f : 𝓑) : 𝓑 := ⟨_, gradient_mem (h.coeff_taylor_mem c f.2) k⟩
  have entry (i k) : ∃ u : 𝓑, gradient c.J k (β • (c.coord i).1) = p * u := by
    obtain ⟨δ, eq⟩ := h.dvd_frobenius_sub_pow c (c.coord i)
    set t := ι (c.coord i)
    have value : β • (c.coord i).1 = p * δ + t ^ p := congrArg Subtype.val (sub_eq_iff_eq_add.1 eq)
    exact ⟨deriv k δ + t ^ (p - 1) * deriv k t, by simp [deriv, value, mul_add]⟩
  choose M M_eq using entry
  have eq : jacobian c.J c.J β = p • (of M).map (𝓑).subtype :=
    Matrix.ext fun i k ↦ (M_eq i k).trans (nsmul_eq_mul ..).symm
  let d := (of M).det
  have det : (jacobian c.J c.J β).det = p ^ D.dim * d := by
    rw [eq, det_smul_of_tower, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp [d]
  -- By the chain rule the inverse of the determinant `d` is a regular function `w`.
  let w := p ^ D.dim * ((jacobian c.J c.J β⁻¹).map (toRingHom _ _ β)).det
  have inverse : d * w = 1 := by
    simpa [det, w, mul_assoc, mul_left_comm] using
      congrArg Matrix.det (jacobian_mul_map c.J c.J (ψ := β))
  have regular : w ∈ c.functions ⊔ β • c.functions :=
    mul_mem (pow_mem (natCast_mem _ p) _) (det_mem_of_forall_mem (c.smul_jacobian_inv_mem β c))
  -- At a place with the parent `β o` the Jacobian determinant has the size of `p ^ N`.
  have size (V) (place : e.HasParent V (β • e.baseVertex)) : V.valuation d = 1 := by
    simpa [det, NeZero.ne p] using place.valuation_det_jacobian (J := c.J) h.mem
  have unit : IsUnit d := isUnit_of_dvd_one <|
    Point.dvd_of_valuation_le rfl regular inverse fun V place ↦ by simp [size V place]
  obtain ⟨U, U_eq⟩ := (isUnit_iff_isUnit_det _).2 unit
  exact ⟨U, by rwa [U_eq]⟩

/-- **Denominators can be taken `1` modulo `p`.** For each `f` in the ordinary ring there is a `g`
in it such that `g` and `(1 + p g) f` are regular on the whole generic fibre of the chart
(`c.functions`). A priori `f` is regular only on the intersection of the chart with its translate
by `β`; so its poles on the rest of the chart can be cleared without changing `f` modulo `p`. -/
theorem exists_mul_mem_functions (f : 𝓑) :
    ∃ g : 𝓑, g.1 ∈ c.functions ∧ ((1 + p * g) * f).1 ∈ c.functions := by
  -- The functions `w` with a multiple `t w = 1 + p g`, for a regular `t`, form a monoid `M`.
  let M : Submonoid T.FunctionField :=
    { carrier := {w | ∃ t ∈ c.functions, ∃ g : 𝓑, t * w = 1 + p * g}
      one_mem' := ⟨1, one_mem _, 0, by simp⟩
      mul_mem' := fun ⟨t, ht, g, eq⟩ ⟨t', ht', g', eq'⟩ ↦
        ⟨t * t', mul_mem ht ht', g + g' + p * g * g', by
          push_cast
          rw [mul_mul_mul_comm, eq, eq']
          ring⟩ }
  -- It contains `p`, a unit of the regular functions. It contains `a`, which the Hasse form
  -- inverts modulo `p`. So it contains `β θ₀ / θ₀ = p ^ (N k) a`.
  have prime : ↑p ∈ M := ⟨(↑p)⁻¹, c.inv_natCast_mem_functions, 0, by simp [NeZero.ne p]⟩
  obtain ⟨a, a_eq, b, hasse⟩ := h.exists_dvd_hasseTerm_pow_mul_sub_one c
  let s := e.hasseTerm β c ^ p * a ^ (p ^ D.dim - 1)
  have cofactor : s.1 ∈ c.functions :=
    mul_mem (pow_mem (c.apply_mem_functions _) p)
      (pow_mem (a_eq.symm ▸ c.apply_mem_functions _ : a.1 ∈ c.functions) _)
  have inverse : s * a = 1 + p * b := by
    rwa [mul_assoc, pow_sub_one_mul (NeZero.ne _), ← sub_eq_iff_eq_add']
  have divided : a.1 ∈ M := ⟨s, cofactor, b, congrArg Subtype.val inverse⟩
  have first : c.J.ξ (β • T.coord (c.J 0)) ∈ M := by
    simpa [a_eq, e.coordAt_smul_baseVertex h.mem, mul_div_cancel₀, NeZero.ne p] using
      mul_mem (pow_mem prime (D.dim * T.weight)) divided
  -- It contains `β δ ≡ δ ^ p`, as `δ` is a unit.
  obtain ⟨d, congruence⟩ := h.dvd_frobenius_sub_pow c (c.ofChartRing c.δ)
  have value : β • c.δ.1 = p * d + c.δ.1 ^ p :=
    congrArg Subtype.val (sub_eq_iff_eq_add.1 congruence)
  have equation : β • c.δ.1 ∈ M := ⟨c.δ.1⁻¹ ^ p, c.ring_le_functions (pow_mem c.inv_δ_mem p),
    ι ⟨_, c.inv_δ_mem⟩ ^ p * d, by simp [value, mul_add, c.δ_ne_zero, add_comm, mul_left_comm]⟩
  -- So `f` has a regular denominator `w` in `M`. Then `p g = t w - 1` is regular, hence so is `g`.
  obtain ⟨w, ⟨regular, t, ht, g, eq⟩, cleared⟩ := AffineChart.exists_mul_mem_of_mem_sup
    c.ring_le_functions le_rfl (fun _ _ ↦ c.apply_mem_functions _) first equation
    (mem_ordinaryRing.1 f.2).1
  have multiple : (p : T.FunctionField) * g ∈ c.functions := by
    simpa [eq] using sub_mem (mul_mem ht regular) (one_mem _)
  exact ⟨g, by simpa [NeZero.ne p] using mul_mem (c.inv_natCast_mem_functions (m := p)) multiple,
    by simpa [← eq, mul_assoc] using mul_mem ht cleared⟩

variable {c} in
/-- **The generic point modulo `p` extends to the ordinary ring.** Let `V` be any Gauss place, a
valuation ring of the function field over that point (the hypothesis named `chart`); it contains
the ring of the chart `c`. This inclusion extends to a ring map from the ordinary ring to `V`,
whichever vertex is the parent at `V`. For modular curves: the generic elliptic curve modulo `p` is
ordinary, so has a canonical subgroup. -/
theorem exists_apply_eq (chart : T.IsGaussPlace v V) :
    ∃ y : 𝓑 →+* V, ∀ a : c.ring, y (ι a) = a.1 := by
  -- The parent `φ o` at `V` is `κ β o` for some `κ ∈ H`. Let `y` be the action of `κ`.
  obtain ⟨φ, parent, -⟩ := e.exists_isExtremalIsometry_of_isGaussPlace chart
  obtain ⟨κ, hκ, vertex⟩ := e.exists_smul_eq_of_mem_below h.mem_below parent.mem_neighborsBelow
  rw [← vertex] at parent
  exact ⟨smulHom (S := V.toSubring) κ (e.smul_mem_of_hasParent hκ.1 parent),
    fun a ↦ (AffineChart.mem_ring.1 a.2).2 κ (h.inertiaGroup_le hκ)⟩

/-- The inclusion of the ring of the chart in the ordinary ring is injective modulo `p`. -/
theorem isInjectiveMod : (ι).IsInjectiveMod p := fun a ⟨b, eq⟩ ↦ by
  -- Let `a = p b` in the ordinary ring. At a Gauss place `a = p y(b)`.
  refine Point.dvd_of_valuation_le rfl (c.inv_natCast_mem_functions (m := p))
    (by simp [NeZero.ne p]) fun V chart ↦ ?_
  obtain ⟨y, extend⟩ := h.exists_apply_eq chart
  have moved : a.1 = p * y b := by simpa [extend] using congr((y $eq).1)
  grw [moved, map_mul, V.valuation_le_one, mul_one, Subring.coe_natCast]

variable {c} in
/-- **The generic point modulo `p` is ordinary.** Let `G` in the ring of the chart be a unit modulo
`p` in the ordinary ring, such as the substitute for the Hasse invariant of `exists_isDenseAway`.
Then `G` lies in no prime `𝔭` over the generic point of affine space modulo `p`, that is, with
`𝔭 ∩ Λ[t] = p Λ[t]` for the affine coordinates `t` and the base ring `Λ` (`IsGenericIdeal`). -/
theorem notMem_of_isCoprime {G : c.ring} (coprime : IsCoprime ↑p (ι G)) {𝔭 : Ideal c.ring}
    [𝔭.IsPrime] (generic : c.IsGenericIdeal 𝔭) : G ∉ 𝔭 := by
  -- In the residue field of a Gauss place `G` is prime to `p = 0`, so not zero.
  refine generic.notMem fun V chart ↦ ?_
  obtain ⟨y, extend⟩ := h.exists_apply_eq chart
  have := V.charP_residueField Fact.out chart.lt
  have reduced : IsCoprime 0 (IsLocalRing.residue V (y (ι G))) := by
    simpa using coprime.map ((IsLocalRing.residue V).comp y)
  simpa [isCoprime_zero_left, V.valuation_eq_one_iff, extend] using reduced

/-- **Poles of polynomial order.** Let `G` in the ring of the chart be congruent to `hasseTerm`
modulo `p`. For each `f` in the ordinary ring there is a polynomial `P` such that, for all `m`,
`G ^ P(m) * f` is congruent modulo `p ^ m` to an element of the ring of the chart. -/
theorem mem_polynomialPoles {G : c.ring} (near : ↑p ∣ ι G - e.hasseTerm β c) (f : 𝓑) :
    f ∈ (ι).polynomialPoles p G := by
  -- A regular function is integral up to a power of `p`, so has poles of polynomial order.
  have regular {g : 𝓑} (mem : g.1 ∈ c.functions) : g ∈ (ι).polynomialPoles p G := by
    obtain ⟨k, integral⟩ := c.exists_pow_mul_mem_integers mem
    exact (h.isInjectiveMod c).mem_polynomialPoles_of_pow_mul (k := k)
      (e.mem_polynomialPoles_of_mem_integers c near integral)
  -- In general divide a regular function by some `1 + p g`.
  obtain ⟨g, mem, product : ((1 + p * g) * f).1 ∈ c.functions⟩ := h.exists_mul_mem_functions c f
  exact RingHom.mem_polynomialPoles_of_mul (regular mem) (regular product)

/-- **Density on the ordinary locus.** Let `𝓞` be the ring of the affine open set `c`, and let
`𝓑 ⊇ 𝓞` be `ordinaryRing` (for modular curves, the functions on the canonical component of
`X₀(p)`). There is a substitute `G ∈ 𝓞` for the Hasse invariant: the inclusion `𝓞 → 𝓑` is injective
modulo `p`, the ring `𝓑 / p` is `𝓞 / p` with `G` inverted, and for each `f ∈ 𝓑` there is a
polynomial `P` with `G ^ P(m) f ∈ 𝓞 + p ^ m 𝓑` for all `m`. So a ring map from `𝓑` to a
`p`-adically complete ring takes `G` to a unit, that is, gives an *ordinary* point of `𝓞`, and it is
determined by that point (`RingHom.IsDenseAway.pow_dvd_sub`), as an ordinary elliptic curve has one
canonical subgroup. -/
theorem exists_isDenseAway :
    ∃ G : c.ring, (ι).IsDenseAway p G ∧ ∀ f, f ∈ (ι).polynomialPoles p G := by
  -- Let `G` be the trace of the Hasse form `w` of `β o`, so that `G ≡ w` modulo `p`.
  set w := e.hasseTerm β c
  obtain ⟨G, near⟩ : ∃ G, ↑p ∣ ι G - w := by
    simpa [RingHom.mem_rangeMod, dvd_sub_comm] using
      e.hasseTerm_pow_mul_mem_rangeMod c (m := 1) (f := 1) (one_mem _)
  have poles := h.mem_polynomialPoles c near
  -- Modulo `p` a multiple of the `p`-th power of `w` is one.
  obtain ⟨a, -, d, inverse⟩ := h.exists_dvd_hasseTerm_pow_mul_sub_one c
  have power : IsCoprime ↑p (w ^ p) := ⟨-d, a ^ p ^ D.dim, by linear_combination inverse⟩
  have coprime : IsCoprime ↑p (ι G) := by
    obtain ⟨b, eq⟩ := near
    rw [eq_add_of_sub_eq' eq]
    exact ((IsCoprime.pow_right_iff (NeZero.pos p)).1 power).add_mul_left_right b
  refine ⟨G, ⟨h.isInjectiveMod c, coprime, fun m f ↦ ?_⟩, poles⟩
  -- Modulo `p ^ m` the function `f` is a fraction with denominator `G ^ P(m)`.
  obtain ⟨P, pole⟩ := poles f
  exact ⟨P.eval m, RingHom.mem_rangeMod.1 (pole m)⟩

variable {c}

/-- **The ordinary ring is integral at a point with the parent `β o`.** Let `η` be a point of the
tower (a ring map from the forms of all levels to a field) and `O` a valuation ring of its field.
Suppose that each function `f` of the chart has the value `x f ∈ O` at `η` (`IsAbove`). Suppose that
`η` is an integral point over `v` for `O` (`IsIntegralOver`) and that
`β o` is the parent of `o` at `η`: for the homogeneous coordinates `θ` of weight `k` and the
dimension `N`, one has `|η (β θ)| = |p| ^ (N k) |η θ|`, the least possible ratio and that of a lift
of Frobenius (`IsExtremalNeighbour`). Then each function in the ordinary ring has a value in `O` at
`η`, and these values form a ring map `y`. For modular curves: such a pair `(E, C)` lies on the
ordinary part of the canonical component of `X₀(p)`. -/
theorem exists_isAbove_of_isExtremalNeighbour {x : c.ring →+* O} (near : η.IsAbove x)
    (parent : e.IsExtremalNeighbour O η (β • e.baseVertex) e.baseVertex) :
    ∃ y : 𝓑 →+* O, η.IsAbove y := by
  -- Regular functions have values. By the maximum principle those on `𝓑` are integral.
  have bounded {g : 𝓑} (mem : g.1 ∈ c.functions) :
      ∃ y : O, (g.1, ↑y) ∈ evaluationGraph η.toRingHom := by
    obtain ⟨_, chart⟩ := T.exists_isGaussPlace v
    refine c.exists_value_mem (c.valuation_coord near) (near (c.ofChartRing c.δ))
      (c.valuation_δ x) mem fun {m j F} hF eq ↦ ?_
    have divisible : η.IsDivisibleAt p O 0 j F :=
      parent.isDivisibleAt_of_parent chart (J := c.J) hF fun κ hκ here ↦ by
        simpa [Point.IsDivisibleAt, chart.norm_eq, ← c.J.smul_ξ hκ, eq,
          c.J.smul_chartRing hκ, chart.valuation_eq_one c.not_dvd] using
          e.smul_mem_of_hasParent hκ here g g.2
    simpa [Point.IsDivisibleAt] using divisible
  refine exists_isAbove_of_mem O.subtype_injective fun f ↦ ?_
  -- Divide `(1 + p g) f`, of value `a`, by `1 + p g`, whose value `1 + p y` is a unit.
  obtain ⟨g, regular, product⟩ := h.exists_mul_mem_functions c f
  obtain ⟨y, hy⟩ := bounded regular
  obtain ⟨a, ha⟩ := bounded product
  have unit : O.valuation (1 + p * y) = 1 := by
    rw [O.valuation.map_one_add_of_lt]
    grw [map_mul, O.valuation_le_one y, mul_one, parent.valuation_prime_lt_one]
  have denominator : (1 + p * g.1, 1 + p * y.1) ∈ evaluationGraph η.toRingHom :=
    add_mem (one_mem _) (mul_mem (natCast_mem _ p) hy)
  exact ⟨⟨a / (1 + p * y), O.mem_of_valuation_le_one _ (by simp [unit])⟩,
    evaluationGraph.div_mem ha denominator (O.ne_zero_of_valuation_eq_one unit)⟩

/-- **A point with a canonical subgroup extends to the ordinary ring**, so is ordinary. Suppose that
each function `f` of the chart has the value `x f ∈ O` at the point `η` of the tower (`IsAbove`),
and that `η` is an integral point over `v` for `O` (`IsIntegralOver`).
Let the vertex `z` be a parent of `o` at `η`, like `E / C` for the canonical subgroup `C`: a
neighbour above `o` whose coordinates `θ_z` have `|η θ_z| = |p| ^ (N k) |η θ|`, for the dimension
`N` and the weight `k` (`IsExtremalNeighbour`). Then there are `κ` in `inertiaGroup` (the Galois
group over the levels prime to `p`) and a ring map `y` from the ordinary ring to `O` such that
* `κ β o = z`;
* `y` extends `x`;
* each function `f` of the chart has the value `y (β f)` at the translate `η κ β`, the analogue
  of `E / C`. -/
theorem exists_extension_of_isExtremalNeighbour {x : c.ring →+* O} (values : η.IsAbove x) {z}
    (parent : e.IsExtremalNeighbour O η z e.baseVertex) :
    ∃ κ ∈ T.inertiaGroup p, (κ * β) • e.baseVertex = z ∧ ∃ y : 𝓑 →+* O, y.comp ι = x ∧
      (η.translate (κ * β)).IsAbove (y.comp (h.frobenius c)) := by
  -- Choose `κ` with `κ β o = z`. The point `η κ` has the values `x` and the parent `β o`.
  obtain ⟨κ, hκ, vertex⟩ := e.exists_smul_eq_of_mem_below h.mem_below parent.mem_neighborsBelow
  have away : κ ∈ T.integralAwayGroup p := deckGroup_le_integralAwayGroup hκ.1
  have moved : (η.translate κ).IsAbove x :=
    c.isAbove_translate values (h.inertiaGroup_le hκ)
  have parent' : e.IsExtremalNeighbour O (η.translate κ) (β • e.baseVertex) e.baseVertex :=
    (IsExtremalNeighbour.translate_iff away).2 (by rwa [vertex, e.smul_baseVertex_of_mem hκ.1])
  -- So the ordinary ring has integral values `y` there.
  obtain ⟨y, extended⟩ := h.exists_isAbove_of_isExtremalNeighbour moved parent'
  have restrict (a) : y (ι a) = x a :=
    Subtype.ext (evaluationGraph.unique (extended (ι a)) (moved a))
  refine ⟨κ, hκ, by rwa [mul_smul], y, RingHom.ext restrict, ?_⟩
  rw [Point.translate_mul]
  exact extended.translate _

end IsFrobeniusStep

end HermitianDatum.CongruenceTower.SplitPrime
