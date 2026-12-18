import New.Period.IntegralModel.Frobenius.Ordinary

/-!
# The levels prime to `p` are unramified; rigidity of canonical lifts

Main result (`isEtaleTower`, known): at a large split prime `p` of good reduction with the further
data of `SplitPrime`, the covers of level prime to `p` of a Shimura variety are unramified over the
generic point modulo `p`. By purity
(`EtaleTower`) they are then étale; in the words of the sources, the `ℓ`-adic local systems,
`ℓ ≠ p`, extend over the integral model. Indeed one symmetry lifts Frobenius on all these levels
(`exists_isFrobeniusStep`).

`T` is the tower of congruence covers, `μ` the Hodge cocharacter, `M` its centraliser and `o` the
base vertex of `G(ℚ_p) / G(ℤ_p)`. A symmetry is a Hecke map times a deck map. It is a Frobenius
element `β` of a Gauss place `O` of the function field (generic modulo `p`) if it has base level
away from `p`, is the `p`-th power on residues, and `β o` is the parent of `o`
(`IsExtremalNeighbour`), the analogue of the quotient by the canonical subgroup
(`IsCanonicalLift`). Each Gauss place has one.

Idea: a lift of Frobenius on the ordinary locus, divided by a Frobenius of the ring of values, keeps
residues and contracts, so it fixes its periodic points. At a Gauss place, if
`χ` commutes with a power of `β` up to a deck map, then the conjugates `β⁻ˢ χ βˢ` are periodic, so
`χ` commutes with `β` up to a deck map (`IsCanonicalLift.commutator_mem_deckGroup`). Taking `χ` at a
prime `q ≠ p` shows that `β` is trivial at `q`. An element of inertia is a quotient of two such `β`
(`IsCanonicalLift.mul`), so it lies in the group that they generate (`placeInertia_le`) and is
trivial away from `p`. After conjugation by a deck map `β` lies in `μ(p) M(ℤ_p)` at `p`
(`IsCanonicalLift.exists_conj_mul_stepDown_mem`). Taking `χ` in `M(ℚ_p)` then shows that `μ(p)⁻¹ β`
fixes all vertices of `M` (`IsCanonicalLift.conj_mul_stepDown_mem`), so every Frobenius element
fixes the factors on which `μ` vanishes (`IsCanonicalLift.mem_fixingCompact`). Read in `Main`,
`Display`, `Crystalline` and `GaloisImage`.

Reference: Klevdal, Patrikis, Compatibility of canonical l-adic local systems on adjoint Shimura
varieties, 2023, Thm 1.3(1); Bakker, Shankar, Tsimerman 2024, Lemma 5.1, Thm 6.2, Cor 8.6; Madapusi,
Youcis 2026, Rem 7.4.7.
-/

open Matrix MulSemiringAction

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {Ω : Type} [Field Ω]
  {ξ : T.Point Ω} {ψ ψ' κ β χ : T.Symmetry} [T.GoodReduction v]

/-! ### Stabilisers and markings -/

open FiniteAdele in
/-- If `κ` has base level away from `p` (integral, and congruent to `1` modulo the level of the
lowest model), so has the conjugate by `ψ` of some positive power of `κ`, as suitable powers are
close to one. -/
theorem exists_conj_pow_mem_integralAwayGroup (h : κ ∈ T.integralAwayGroup p) (ψ : T.Symmetry) :
    ∃ i > 0, ψ⁻¹ * κ ^ i * ψ ∈ T.integralAwayGroup p := by
  -- The component away from `p` lies in the adelic group of level `M`, which is compact and open.
  have level {χ : T.Symmetry} : χ ∈ T.integralAwayGroup p ↔
      (χ.away p).1 ∈ FiniteAdele.congruenceSubgroup _ T.M := coe_mem_K_iff (η := χ.away p)
  simpa [level] using (isCompact_congruenceSubgroup T.M.pos).exists_conj_pow_mem (level.1 h)
    (isOpen_congruenceSubgroup T.M.pos) (ψ.away p).1

namespace Point

/-- Two symmetries with the same effect on a point, up to scale, are equal if their components away
from `p` are equal. -/
theorem eq_of_isMultiple (multiple : (ξ.translate ψ).IsMultiple (ξ.translate ψ'))
    (away : ψ.away p = ψ'.away p) : ψ = ψ' := by
  -- The quotient fixes the point `ξ ψ` and is trivial at some prime `q`.
  obtain ⟨q, lt, prime⟩ := Nat.exists_infinite_primes (p + 1)
  have := Fact.mk prime
  have fixes : (ξ.translate ψ).IsMultiple ((ξ.translate ψ).translate (ψ⁻¹ * ψ')) := by
    rwa [← translate_mul, mul_inv_cancel_left]
  have same : ψ.component q = ψ'.component q := Symmetry.away_eq_away_iff.1 away q (by omega)
  exact inv_mul_eq_one.1 (eq_one_of_component_eq_one (l := q) fixes (by simp [same]))

/-- A symmetry that fixes the functions `θ_i / θ_(J 0)`, the values of the coordinates at the
generic point `ξ` of a chart `J`, is a deck map: it fixes the forms `θ_i` themselves. -/
theorem _root_.HermitianDatum.Model.WronskianChart.mem_deckGroup (J : T.WronskianChart)
    (fixes : ∀ i, ψ • J.ξ (T.coord i) = J.ξ (T.coord i)) : ψ ∈ T.deckGroup := by
  -- It multiplies the coordinates by one function `c`, and its Jacobian matrix is the identity.
  obtain ⟨c, ne, marking⟩ := (J.isMarking_ξ ψ).symm
  have scale (i) : J.ξ (ψ • T.coord i) = c * J.ξ (T.coord i) := by
    simpa [fixes] using marking 1 _ (isHomogeneous_coord i)
  have identity : jacobian J J ψ = 1 := jacobian_eq_one J fun l ↦ by rw [chartCoord_eq, fixes]
  -- Now read the Jacobian formula. The monomial `w` of the chart has the degree `m + 1`.
  let m := (D.dim + 1) * T.weight
  let w := ∏ l, J.ξ (T.coord (J.factor l))
  have formula : c ^ m * w = c ^ (m + 1) * w := by
    simpa [identity, Model.WronskianChart.monomial, Finset.smul_prod', scale,
      Finset.prod_mul_distrib, m, w] using det_jacobian_pow_mul_monomial_eq J (ψ := ψ) J
  have w_ne : w ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ ↦
    J.ξ_ne_zero (isHomogeneous_coord _) (coord_ne_zero _)
  have one : c = 1 := by simpa [pow_succ, ne, w_ne] using formula
  exact mem_deckGroup_iff_smul_coord.2 fun i ↦
    J.eq_of_ξ_eq ((isHomogeneous_coord i).smul ψ)
    (isHomogeneous_coord i) (by rw [scale, one, one_mul])

end Point

/-- The translate of the generic point by `ψ` lies above an `O`-valued point of a ring `S` of
functions if and only if `ψ` maps `S` into `O`, as the value of `a` there is `ψ a`. -/
theorem exists_isAbove_translate_iff {J : T.WronskianChart} {O : ValuationSubring T.FunctionField}
    {S : Subring T.FunctionField} :
    (∃ x : S →+* O, (J.ξ.translate ψ).IsAbove x) ↔ ∀ a ∈ S, ψ • a ∈ O := by
  refine ⟨fun ⟨x, above⟩ a ha ↦ ?_, fun mem ↦
    ⟨smulHom (S := O.toSubring) _ mem, (J.smul_mem_evaluationGraph _ ·)⟩⟩
  have value : ψ • a = x ⟨a, ha⟩ :=
    evaluationGraph.unique (J.smul_mem_evaluationGraph ..) (above ⟨a, ha⟩)
  exact value ▸ (x _).2

/-! ### Frobenius and the extremal neighbour -/

namespace SplitPrime

open MinusculeChevalleyLattice.Vertex CongruenceTower.SplitFrame

variable {e : T.SplitPrime v}

namespace IsCanonicalLift

variable {O : ValuationSubring T.FunctionField} {J : T.WronskianChart}
  (h : e.IsCanonicalLift O β)
include h

/-- Let `β` be a Frobenius element of a Gauss place. For every symmetry `ψ` the norm of `ξ β ψ`, the
largest valuation of a coordinate, is `|p| ^ (N k)` times that of `ξ ψ`. Here `N` is the dimension
and `k` the weight. -/
theorem norm_translate_mul (ψ : T.Symmetry) :
    (J.ξ.translate (β * ψ)).norm O =
      O.valuation p ^ (D.dim * T.weight) * (J.ξ.translate ψ).norm O := by
  -- Both sides are maxima over the coordinates; compare `β ψ θ_i` with `p ^ (N k) ψ θ_i`. Since
  -- `ψ θ_i` is a form of degree one, `β` scales its size by `|p| ^ (N k)`.
  rw [← Point.norm_pow_mul]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  simpa [mul_smul] using h.valuation_apply_smul (J := J) ((isHomogeneous_coord i).smul ψ)

/-- **Periodic points are ordinary.** Let `β` be a Frobenius element of the Gauss place `O`, and
`ξ` the generic point of a chart `J`. Let `γ 0, γ 1, …` be symmetries, each the conjugate
`γ (s + 1) = β⁻¹ (γ s) β` of the one before, and let `γ (i + 1) = (γ 0) κ` for a deck map `κ` (a
symmetry over the lowest level). Then for `s ≤ i` the vertex `β o` is a parent of the base vertex
`o` (`IsExtremalNeighbour`) at `O` and the translate `F ↦ ξ (γ s • F)` of `ξ`. A parent is the
analogue of the quotient by a canonical subgroup, which ordinary elliptic curves have. -/
theorem isExtremalNeighbour_translate {γ : ℕ → T.Symmetry}
    (next : ∀ s, β * γ (s + 1) = γ s * β) {i : ℕ}
    (deck : κ ∈ T.deckGroup) (returns : γ (i + 1) = γ 0 * κ) : ∀ s ≤ i,
    e.IsExtremalNeighbour O (J.ξ.translate (γ s)) (β • e.baseVertex) e.baseVertex := by
  -- The bound given by the different at `ξ γ s` says that the norms `N` of these translates
  -- increase, with equality where `β o` is a parent.
  intro s le
  let N (s : ℕ) := (J.ξ.translate (γ s)).norm O
  have above (s) : (J.ξ.translate (γ s)).IsIntegralOver v O :=
    (h.onChart J).toIsIntegralOver.translate _
  have norm_eq (s) : (J.ξ.translate (γ s)).norm O (e.coordAt (β • e.baseVertex)) =
      O.valuation p ^ (D.dim * T.weight) * N (s + 1) := by
    rw [e.norm_coordAt_smul h.mem_isometryGroup.1, coordAt_baseVertex, ← Point.translate_mul,
      ← next, h.norm_translate_mul]
  have monotone : Monotone N := monotone_nat_of_le_succ fun s ↦ by
    simpa [norm_eq, zero_lt_iff, NeZero.ne p] using
      e.pow_mul_norm_le_of_mem_below (above s) h.mem_isometryGroup.1 h.mem_neighborsBelow
  -- They also return, so they are constant.
  have period : N (i + 1) = N 0 := by
    simpa [N, returns, Point.translate_mul] using
      (J.ξ.translate (γ 0)).norm_translate_of_mem_deckGroup (O := O) deck
  have constant : N (s + 1) = N s := (monotone s.le_succ).antisymm' <| calc
    _ ≤ N (i + 1) := monotone (by omega)
    _ ≤ N s := period.trans_le (monotone s.zero_le)
  exact ⟨above s, h.mem_neighborsBelow, by simpa [constant] using norm_eq s⟩

/-- **Rigidity.** Let `β` be a Frobenius element of a Gauss place. If `χ` commutes with a power
`βⁱ`, `i > 0`, up to a deck map, then it commutes with `β` up to a deck map. -/
theorem commutator_mem_deckGroup {i : ℕ}
    (pos : 0 < i) (deck : χ⁻¹ * (β ^ i)⁻¹ * χ * β ^ i ∈ T.deckGroup) :
    χ⁻¹ * β⁻¹ * χ * β ∈ T.deckGroup := by
  -- The conjugates `γ s` of `χ` return up to the commutator `κ`.
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 pos
  have := h.isGauss.mulArchimedean
  let γ (s : ℕ) := (β ^ s)⁻¹ * χ * β ^ s
  have next (s) : β * γ (s + 1) = γ s * β := by simp [γ, pow_succ, mul_assoc]
  set κ := χ⁻¹ * (β ^ (i + 1))⁻¹ * χ * β ^ (i + 1)
  have returns : γ (i + 1) = γ 0 * κ := by simp [γ, κ, mul_assoc]
  obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
  have parent := h.isExtremalNeighbour_translate (J := J) next deck returns
  -- Take a chart `c` of the lowest level through `ξ χ`.
  have step : e.IsFrobeniusStep β T.deckGroup :=
    { exists_isCanonicalLift := ⟨_, h⟩
      inertiaGroup_le := inertiaGroup_le_deckGroup
      exists_eq_inf := ⟨⊤, by simp⟩ }
  obtain ⟨c, first⟩ :=
    exists_isAbove (H := T.deckGroup) le_rfl (parent 0 zero_le).toIsIntegralOver
  -- If `γ s` maps the ring of `c` into `O`, it maps the ordinary ring `B` into `O`, as `B` is
  -- integral at the point `ξ γ s` with the parent `β o`.
  let B := e.ordinaryRing β c
  have extend {s} (le : s ≤ i) (maps : ∀ a ∈ c.ring, γ s • a ∈ O) : ∀ f ∈ B, γ s • f ∈ O :=
    have ⟨_, near⟩ := exists_isAbove_translate_iff.2 maps
    exists_isAbove_translate_iff.1 (step.exists_isAbove_of_isExtremalNeighbour near (parent s le))
  have integral (s) (le : s ≤ i) : ∀ f ∈ B, γ s • f ∈ O := by
    induction s with
    | zero => exact extend le (exists_isAbove_translate_iff.1 first)
    | succ s ih =>
      -- For `a` in the ring of `c`, `β γ (s + 1) a = γ s β a` is integral, and `β` keeps `O`.
      refine extend le fun a ha ↦ ?_
      rw [← h.isFrobenius.smul_mem_iff, ← mul_smul, next, mul_smul]
      exact ih (by omega) _ (step.smul_mem c a ha)
  -- So the `γ s` give points `y s` of `B`.
  let y (s : Set.Iic i) : B →+* O := smulHom (S := O.toSubring) (γ s) (integral s s.2)
  -- They form a finite orbit of the lift of Frobenius, so `β` and `χ` commute on the ring of `c`.
  have back (s : Set.Iic i) : ∃ t : Set.Iic i, ∀ a : c.ring, β • γ s • a.1 = γ t • β • a.1 := by
    obtain ⟨_ | s, le⟩ := s
    · -- As `κ` fixes `a`, the symmetries `γ 0` and `γ (i + 1)` agree on it.
      refine ⟨⊤, fun a ↦ ?_⟩
      simpa [returns, mul_smul, (AffineChart.mem_ring.1 a.2).2 κ deck] using
        congr($(next i) • a.1)
    · exact ⟨⟨s, s.le_succ.trans le⟩, fun a ↦ by simp only [← mul_smul, next]⟩
  obtain ⟨_, dense, -⟩ := step.exists_isDenseAway c
  have commute (a : c.ring) : β • γ 0 • a.1 = γ 0 • β • a.1 :=
    dense.map_apply_eq_of_finite (step.dvd_frobenius_sub_pow c)
      h.isGauss.lt h.isFrobenius (h.isGauss.valuation_smul h.mem_isometryGroup.2)
      (y := y) back ⟨0, i.zero_le⟩ a
  exact c.J.mem_deckGroup fun b ↦ by
    simpa [γ, mul_smul, inv_smul_eq_iff] using (commute (c.ratio b)).symm

/-! ### Away from `p` -/

/-- A Frobenius element of a Gauss place has trivial components at all primes `q ≠ p`. -/
theorem away_eq_one : β.away p = 1 := by
  -- Show that its commutators with the symmetries `χ` at `q ≠ p` are deck maps.
  refine Symmetry.away_eq_one_iff.2 fun q _ ne ↦
    component_eq_one_of_forall_commutator q fun χ away ↦ ?_
  have base : β ∈ T.integralAwayGroup p := h.mem_isometryGroup.1
  -- Some `χ⁻¹ β⁻ⁱ χ` has base level away from `p`.
  obtain ⟨i, pos, integral⟩ : ∃ i > 0, χ⁻¹ * (β ^ i)⁻¹ * χ ∈ T.integralAwayGroup p := by
    simpa only [inv_pow] using exists_conj_pow_mem_integralAwayGroup (inv_mem base) χ
  -- At `p` the symmetry `χ` is trivial, and so is its commutator with `βⁱ`.
  have trivial : χ.component p = 1 := Symmetry.away_eq_one_iff.1 away p ne.symm
  have deck : χ⁻¹ * (β ^ i)⁻¹ * χ * β ^ i ∈ T.deckGroup :=
    mem_deckGroup_of_mem_integralGroup (l := p) (by simp [integralGroup, trivial])
      (mul_mem integral (pow_mem base i))
  -- By rigidity the commutator with `β` is a deck map too.
  exact deckGroup_le_integralGroup (h.commutator_mem_deckGroup pos deck)

/-- **Conjugates of a Frobenius element lead to parents.** Let `β` be a Frobenius element of a
Gauss place `O`. If `χ⁻¹ β χ` moves `o` to a neighbour above `o`, then this neighbour is a parent at
the place `χ⁻¹ O`. Examples are the `χ` that are integral at `p` and, if `β` lies in `μ(p) M(ℤ_p)`
at `p`, those that lie in the Levi subgroup `M` (`conj_mul_stepDown_mem`). -/
theorem comap (below : e.baseVertex ∈ e.neighborsBelow ((χ⁻¹ * β * χ) • e.baseVertex)) :
    e.IsExtremalNeighbour (O.comap (toRingHom _ _ χ)) J.ξ ((χ⁻¹ * β * χ) • e.baseVertex)
      e.baseVertex := by
  have mem : χ⁻¹ * β * χ ∈ T.integralAwayGroup p :=
    Symmetry.mem_integralAwayGroup_of_away_eq_one (by simp [h.away_eq_one])
  -- The neighbour is extremal at `ξ χ`, as `β` scales the norms of all translates alike.
  have parent : e.IsExtremalNeighbour O (J.ξ.translate χ) ((χ⁻¹ * β * χ) • e.baseVertex)
      e.baseVertex := by
    refine ⟨(h.onChart J).toIsIntegralOver.translate χ, below, ?_⟩
    rw [e.norm_coordAt_smul mem]
    simpa [← Point.translate_mul, mul_assoc] using h.norm_translate_mul χ
  exact (IsExtremalNeighbour.comap_iff (J.isMarking_ξ χ)).2 parent

/-- A deck map `κ` carries a Frobenius element `β` of a Gauss place `O` to the Frobenius element
`κ⁻¹ β κ` of the Gauss place `κ⁻¹ O`. -/
theorem comap_of_mem_deckGroup (deck : κ ∈ T.deckGroup) :
    e.IsCanonicalLift (O.comap (toRingHom _ _ κ)) (κ⁻¹ * β * κ) :=
  have power : (O.comap (toRingHom _ _ κ)).IsFrobenius p (κ⁻¹ * β * κ) :=
    h.isFrobenius.comap (by simp [mul_smul])
  have away : κ⁻¹ * β * κ ∈ T.integralAwayGroup p :=
    Symmetry.mem_integralAwayGroup_of_away_eq_one (by simp [h.away_eq_one])
  { isGauss := h.isGauss.comap_of_mem deck
    onChart _ :=
      h.comap (e.conj_smul_baseVertex_mem (deckGroup_le_integralGroup deck) h.mem_neighborsBelow)
    mem_isometryGroup := ⟨away, power.mem_stabilizer⟩
    isFrobenius := power }

end IsCanonicalLift

variable (e)

/-- **One symmetry lifts Frobenius on all levels prime to `p`**, as the quotient by the canonical
subgroup does for modular curves. Some `β` is a Frobenius element of a Gauss place, and
`inertiaGroup`, the Galois group of the tower over these levels, consists of the deck maps in a
group that contains the Frobenius elements of all Gauss places (`IsFrobeniusStep`). -/
theorem exists_isFrobeniusStep : ∃ β, e.IsFrobeniusStep β (T.inertiaGroup p) := by
  -- Take a Frobenius element of a Gauss place. All such elements are trivial away from `p`.
  obtain ⟨_, chart⟩ := T.exists_isGaussPlace v
  obtain ⟨β, lift⟩ := e.exists_isCanonicalLift chart
  have level : T.inertiaGroup p = T.deckGroup ⊓ (Symmetry.away p).ker :=
    Subgroup.ext fun _ ↦ .rfl
  exact ⟨β,
    { exists_isCanonicalLift := ⟨_, lift⟩
      inertiaGroup_le := le_rfl
      exists_eq_inf := ⟨_, level, fun lift ↦ lift.away_eq_one⟩ }⟩

include e in
/-- **The levels prime to a split prime are unramified** (cf. Klevdal–Patrikis): if `v` is a place
of good reduction over a large split prime `p` with the data of `SplitPrime`, the inertia group of
every place over the generic point modulo `p` is trivial away from `p`. -/
theorem isEtaleTower : T.IsEtaleTower v :=
  e.exists_isFrobeniusStep.elim fun _ step ↦ step.isEtaleTower

/-! ### At `p` -/

section

variable {e} {O : ValuationSubring T.FunctionField} {J : T.WronskianChart}
  (h : e.IsCanonicalLift O β)
include h

/-- Some conjugate under `deckGroup` of a Frobenius element lies in `μ(p) M(ℤ_p)` at `p`, where `M`
is the Levi subgroup. -/
theorem IsCanonicalLift.exists_conj_mul_stepDown_mem : ∃ ι ∈ T.deckGroup,
    e.localComponent (ι⁻¹ * β * ι) * e.stepDown p ∈ e.padicIntegralLevi p := by
  -- Let `a⁻¹ β a μ(p)⁻¹` lie in `M(ℤ_p)`, and write `a = ι u` with `u` in `M(ℤ_p)`.
  obtain ⟨a, ha, standard⟩ := h.exists_frame
  obtain ⟨ι, hι, unit⟩ := e.exists_inv_mul_mem_levi ha
  set u := (e.localComponent ι)⁻¹ * a
  -- Conjugate by `u`, which commutes with `μ(p)`.
  have eq : e.localComponent (ι⁻¹ * β * ι) * e.stepDown p =
      u * (a⁻¹ * e.localComponent β * a * e.stepDown p * u⁻¹) := by
    rw [(e.commute_stepDown unit.2).inv_right.right_comm]
    simp [u, mul_assoc]
  exact ⟨ι, hι.1, eq ▸ mul_mem unit (mul_mem standard (inv_mem unit))⟩

/-- Let `β` be a Frobenius element of a Gauss place `O`. If `χ⁻¹ β χ` lies in `G(ℤ_p) μ(p)` at `p`,
it moves `o` to a parent at the place `χ⁻¹ O`. -/
theorem IsCanonicalLift.comap_of_mul_stepDown_mem
    (mem : e.localComponent (χ⁻¹ * β * χ) * e.stepDown p ∈ e.padicIntegralGroup p) :
    e.IsExtremalNeighbour (O.comap (toRingHom _ _ χ)) J.ξ ((χ⁻¹ * β * χ) • e.baseVertex)
      e.baseVertex :=
  h.comap ⟨_, rfl, QuotientGroup.eq.2 (by simpa using inv_mem mem)⟩

/-- **Conjugates of a Frobenius element by the Levi subgroup.** Let the Frobenius element `β` of a
Gauss place lie in `μ(p) M(ℤ_p)` at `p`, and let `χ` lie in `M(ℚ_p)` at `p`.
Then `χ⁻¹ β χ` lies in `μ(p) M(ℤ_p)`. -/
theorem IsCanonicalLift.conj_mul_stepDown_mem
    (standard : e.localComponent β * e.stepDown p ∈ e.padicIntegralLevi p)
    (levi : e.localComponent χ ∈ e.levi ℚ_[p] e.μ) :
    e.localComponent (χ⁻¹ * β * χ) * e.stepDown p ∈ e.padicIntegralLevi p := by
  -- Write `β = m μ(p)` at `p`. As `μ(p)` is central in `M`, conjugation by `g = χ_p` acts on `m`
  -- only.
  set g := e.localComponent χ
  set m := e.localComponent β * e.stepDown p
  obtain ⟨integral, graded⟩ : m ∈ e.padicIntegralGroup p ∧ m ∈ e.levi ℚ_[p] e.μ := standard
  have eq : e.localComponent β = m * (e.stepDown p)⁻¹ := (mul_inv_cancel_right ..).symm
  clear_value m
  have central := e.commute_stepDown levi
  have conj_eq : e.localComponent (χ⁻¹ * β * χ) * e.stepDown p = g⁻¹ * m * g := by
    simp [g, eq, mul_assoc, ← central.eq]
  have conj_levi (j : ℕ) : g⁻¹ * m ^ j * g ∈ e.levi ℚ_[p] e.μ :=
    mul_mem (mul_mem (inv_mem levi) (pow_mem graded j)) levi
  -- Likewise `μ(p)` cancels in the commutator of `χ` and `βʲ`. So the commutator is a deck map if
  -- and only if `mʲ` fixes the vertex of `g`.
  let c (j : ℕ) := χ⁻¹ * (β ^ j)⁻¹ * χ * β ^ j
  have component (j : ℕ) : e.localComponent (c j) = (g⁻¹ * m ^ j * g)⁻¹ * m ^ j := by
    have commute := (e.commute_stepDown graded).inv_left
    simp [c, g, eq, ← commute.eq, commute.mul_pow, mul_assoc, (central.pow_left j).left_comm]
  have away (j) : c j ∈ T.integralAwayGroup p :=
    Symmetry.mem_integralAwayGroup_of_away_eq_one (by simp [c, h.away_eq_one])
  have deck_iff (j) : c j ∈ T.deckGroup ↔ g⁻¹ * m ^ j * g ∈ e.padicIntegralGroup p := by
    rw [← e.smul_baseVertex_eq_iff_mem_deckGroup (away j), smul_baseVertex_eq_iff, component,
      mul_mem_cancel_right (pow_mem integral j), inv_mem_iff]
  -- Some power `mⁱ` fixes it, by compactness. By rigidity so does `m`.
  have good := e.isLargeCharacteristic
  obtain ⟨i, pos, near⟩ := (e.isCompact_padicIntegralGroup good).exists_conj_pow_mem
    integral PadicInt.isOpen_generalLinear g
  have fixes : g⁻¹ * m ^ i * g ∈ e.padicIntegralGroup p :=
    good.mem_padicIntegralGroup (e.gradedAut_le_classStabilizer (conj_levi i)) near.1
  have rigid : c 1 ∈ T.deckGroup := by
    simpa [c] using h.commutator_mem_deckGroup pos ((deck_iff i).2 fixes)
  rw [conj_eq, ← pow_one m]
  exact ⟨(deck_iff 1).1 rigid, conj_levi 1⟩

open MinusculeChevalleyLattice in
/-- The component at `p` of a Frobenius element of a Gauss place fixes each vector of the compact
factors, those on which `μ` vanishes. -/
theorem IsCanonicalLift.mem_fixingCompact :
    e.localComponent β ∈ e.fixingCompact ℚ_[p] := by
  -- Let `ι⁻¹ β ι = m μ(p)`. All conjugates of `m` in `M(ℚ_p)` are integral, as each `t` is a
  -- component `g = χ_p` up to a unit `t⁻¹ g`.
  obtain ⟨ι, hι, standard⟩ := h.exists_conj_mul_stepDown_mem
  have lift : e.IsCanonicalLift _ (ι⁻¹ * β * ι) := h.comap_of_mem_deckGroup hι
  set m := e.localComponent (ι⁻¹ * β * ι) * e.stepDown p
  have conj (t) (ht : t ∈ e.levi ℚ_[p] e.μ) : t⁻¹ * m * t ∈ e.padicIntegralGroup p := by
    obtain ⟨χ, -, unit : t⁻¹ * e.localComponent χ ∈ e.padicIntegralLevi p⟩ :=
      e.exists_inv_mul_localComponent_mem_levi (e.gradedAut_le_classStabilizer ht)
    set g := e.localComponent χ
    have levi : g ∈ e.levi ℚ_[p] e.μ := (mul_mem_cancel_left (inv_mem ht)).1 unit.2
    have moved : g⁻¹ * m * g ∈ e.padicIntegralGroup p := by
      simpa [g, m, mul_assoc, (e.commute_stepDown levi).eq] using
        (lift.conj_mul_stepDown_mem standard levi).1
    rw [show t⁻¹ * m * t = t⁻¹ * g * (g⁻¹ * m * g) * (t⁻¹ * g)⁻¹ by group]
    exact mul_mem (mul_mem unit.1 moved) (inv_mem unit.1)
  -- So `m` fixes the vectors of degree zero. Remove `μ(p)⁻¹` and conjugate back by `ι`.
  have fixes : m ∈ e.fixingCompact ℚ_[p] := fun x ↦
    mulVec_eq_self_of_forall_conj_mem (fun t ht ↦ conj t ht.2) x
      (ChevalleyLattice.compactPart_le_weightSpace_degree_zero x.2)
  have fixes_conj : e.localComponent (ι⁻¹ * β * ι) ∈ e.fixingCompact ℚ_[p] :=
    (mul_mem_cancel_right cocharacter_mem_fixingCompact).1 fixes
  simpa [mul_assoc] using
    conj_mem_fixingCompact _ (e.localComponent_mem_conjClassStabilizer ι) _ fixes_conj

end

end SplitPrime

end HermitianDatum.CongruenceTower
