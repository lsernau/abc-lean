import New.Mixed.Descent.Arithmetic
import New.Mixed.Dichotomy.DegenerationDescends

/-!
# The dichotomy on a mixed Shimura variety: little ramification or a descent

This is the mixed form of the step Dichotomy (step 15); with the Szpiro inequality it bounds
heights in `New.Mixed.Heights.NoDescent`, on the way to Zilber–Pink. Theta functions embed the
variety in projective space over `ℚ(ζ)` (the theta tower `𝒯`). Let `p` have degree at most `A ≥ 2`
over a number field `K ∋ ζ`, let `c` be large in terms of `𝒯`, and let `T` bound the height of `p`
and `A ^ c`. A *descent* from `p` to `q` is a special correspondence whose fibre over `p` is a point
and whose fibre over `q` has dimension at most the drop in dimension from the special closure of `p`
to that of `q` (`IsDescent`). It imitates a map that contracts only directions in the closure of
`p`, like the quotient of a torus by a subtorus. The point *descends* (`Descends`) if, for some
Galois conjugate of it, one of complexity `A ^ c` lowers this dimension.

Main result (`ConstantsLE.outsideFewPlaces_of_not_descends`): if `p` does not descend, then outside
a set of places of mass `T / A` (`OutsideFewPlaces`; those above a prime `ℓ` have the mass `log ℓ`)
it is unramified and reduces off the boundary (`IsGoodAt`) wherever `K` is unramified. Indeed,
more ramification gives a Galois degeneration (`HasGaloisDegeneration`), hence a descent from a
conjugate of `p` (`descends_pow_of_galoisDegeneration`). The number `A`
is any upper bound for the degree, and its choice is a trade: the mass is the share `1 / A` of `T`,
at the price of excluding all descents of complexity `A ^ c`. A point that does descend has a
descent to a point that does not descend at a much larger complexity
(`exists_descendsTo_not_descends`), and the theorem applies to that point.
-/

open NumberField Module Set

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {σ : GrowthScale} {s : ℕ} {p : M.Point}

namespace ConstantsLE

/-! ### The dichotomy

Throughout, `σ s` bounds the constants of `𝒯` (`h`), in a growth scale `σ` (`GrowthScale`) in which
Ackermann's function `ack 9` costs one level (`hσ`), as the equations of special subvarieties
require. The term `σ.exp (A + 2) t = (A + 2) ^ σ t` plays the power `A ^ c` of the head. The
offsets are not sharp. Descents end on `𝒯.centralQuotientTower`, a second mixed Shimura variety that
receives all quotients of the first by subtori of its toric fibres. -/

variable (hσ : σ.Absorbs (ack 9)) (h : 𝒯.ConstantsLE (σ s))
include hσ h

/-- Let `p` have a Galois degeneration for the bound `(A + 2) ^ σ (s + 90)`, for a number `A`: a
degenerating family of pairs whose monodromy imitates the Galois group of `p` and has generators
within this bound (`HasGaloisDegeneration`). Then a special correspondence of complexity
`(A + 2) ^ σ (s + 100)` lowers the dimension of the special closure of `p` (`Descends`). -/
theorem descends_pow_of_galoisDegeneration {A : ℕ} {p : M.domain}
    (link : 𝒯.levelLattice.HasGaloisDegeneration p (σ.exp (A + 2) (s + 90))) :
    𝒯.Descends p (σ.exp (A + 2) (s + 100)) := by
  -- A finer scale `τ` has many levels between the two bounds. At its level `t` the constants of
  -- both towers count as exponents.
  obtain ⟨τ, le_size, le_pow : ∀ v ≤ σ (s + 90), τ v ≤ σ.exp (A + 2) (s + 100)⟩ :=
    (hσ.dimAbsorbs_pow A).two_pow_of_ack.exists_growthScale_between_levels (s + 90)
  let t := σ (s + 80)
  have exponent {a} (le : a ≤ σ (s + 80)) : a ≤ τ.dim t := τ.le_dim_of_le_add_two (le_add_right le)
  have source : 𝒯.ConstantsLE (τ.dim t) := h.mono (exponent (by small))
  have target : 𝒯.centralQuotientTower.ConstantsLE (τ.dim t) :=
    (h.centralQuotientTarget hσ).mono (exponent (by small))
  have rank_le : Fintype.card M.Index ≤ σ (s + 2) := h.datum.card_index_le (σ := σ.exp (A + 2))
  -- In this scale the descent costs a number of levels that is linear in `dim P`.
  have descends : 𝒯.Descends p (τ (t + 17 + 10 * Fintype.card M.Index + 230)) :=
    source.descends_of_galoisDegeneration (sq_le := exponent (by small)) (link.mono (le_size t))
      target
  exact descends.mono (le_pow _ (by unfold t; small))

/-- **A point with few conjugates descends or is rarely ramified.** Let `B ≥ (A + 2) ^ σ (s + 100)`.
Let `p` have degree at most `A` over `K ∋ ζ`, and let `T` bound `B` and the height of `p`. Suppose
that for no Galois conjugate of `p` does a special correspondence of complexity `B` that contracts
only directions in the least special subvariety through it lower its dimension (`Descends`). Then
outside a set of places of mass `T / A`, wherever `K` is unramified, `p` is unramified and reduces
off the boundary (`IsGoodAt`). -/
theorem outsideFewPlaces_of_not_descends {K : IntermediateField ℚ ℂ} [NumberField K]
    (ζ_mem : 𝒯.pureTower.ζ ∈ K) {A B : ℕ} (hB : (A + 2) ^ σ (s + 100) ≤ B)
    (hp : p ∈ M.domain) (few : 𝒯.model.PointDegreeLE K A p) (rigid : ¬ 𝒯.Descends p B)
    {T : ℝ} (height_le : 𝒯.model.height p ≤ T) (hT : B ≤ T) :
    OutsideFewPlaces (T / A) fun w => K ≤ w.v.inertiaField → 𝒯.IsGoodAt p w := by
  -- Work in the scale `ρ` of the powers of `A + 2`. The point has no Galois degeneration for the
  -- bound `ρ (s + 90)`, and the lattice has the size `σ (s + 50) = ρ.dim (s + 50)`.
  let ρ := σ.exp (A + 2)
  lift p to M.domain using hp
  have unlinked : ¬ 𝒯.levelLattice.HasGaloisDegeneration p (ρ (s + 90)) :=
    fun link => rigid ((h.descends_pow_of_galoisDegeneration hσ link).mono hB)
  have size : 𝒯.levelLattice.SizeLE (ρ.dim (s + 50)) := h.sizeLE_levelLattice hσ
  -- So the mass of the bad places is at most `T / ρ (s + 70) ≤ T / A`.
  obtain ⟨E, _, degree_le : finrank K E ≤ A, mem⟩ := few
  have A_le : A ≤ ρ (s + 70) := σ.le_pow ..
  have top : ρ (s + 90) ≤ T := hT.trans' (mod_cast (ρ.mono (by omega)).trans hB)
  have rare : OutsideFewPlaces (T / ρ (s + 70)) fun w => K ≤ w.v.inertiaField → 𝒯.IsGoodAt p w :=
    size.outsideFewPlaces_hasRatiosIn_inertiaField le_rfl (hσ.dimAbsorbs_pow A).two_pow_of_ack top
      height_le unlinked ζ_mem mem (degree_le.trans A_le)
  exact rare.trans_le <| div_le_div_of_nonneg_left (B.cast_nonneg.trans hT)
    (mod_cast finrank_pos.trans_le degree_le) (mod_cast A_le)

/-- **Every point has a descent to a point with no further small descent.** Let `σ s` bound
the constants of `𝒯`, let `p` lie in the mixed domain, and let `A` be given. Then `p` descends with
complexity `B` (`DescendsTo`, perhaps with no drop of dimension) to a point `q` of the second
variety `𝒯.centralQuotientTower` that does not descend to a smaller special closure with the
much larger complexity `B'` (`Descends`), where `A ≤ B ≤ B' ≤ (A + 2) ^ σ (s + 200)`. Precisely,
`B = ρ r` and `B' = ρ (r + 1000)` for a growth scale `ρ` whose bound for exponents `ρ.dim r` is at
least `σ (s + 130)`, so exceeds the constants of both towers. The gap of `1000` levels lets the
dichotomy be applied to `q`, whose degree and height may exceed those of `p` by powers of `B`. The
offsets are not sharp. -/
theorem exists_descendsTo_not_descends (A : ℕ) (hp : p ∈ M.domain) :
    ∃ (ρ : GrowthScale) (r : ℕ),
      (σ (s + 130) ≤ ρ.dim r ∧ A ≤ ρ r ∧ ρ (r + 1000) ≤ σ.exp (A + 2) (s + 200)) ∧
      ∃ q, 𝒯.DescendsTo 𝒯.centralQuotientTower p q (ρ r) ∧
        ¬ 𝒯.centralQuotientTower.Descends q (ρ (r + 1000)) := by
  -- Take a scale `ρ` with many levels between two powers of `A + 2`. Allow a descent to `q` the
  -- level `r q`, which grows as the dimension falls, and take `q` of the least dimension.
  obtain ⟨ρ, le_size, le_pow : ∀ v ≤ σ (s + 190), ρ v ≤ σ.exp (A + 2) (s + 200)⟩ :=
    (hσ.dimAbsorbs_pow A).two_pow_of_ack.exists_growthScale_between_levels (s + 190)
  let 𝒯' := 𝒯.centralQuotientTower
  let r (q : M.centralQuotientTarget.Point) :=
    σ (s + 130) + 230 + 1870 * (σ (s + 1) - specialDim q)
  have exponent {u v} (hu : u ≤ s + 130) (hv : σ (s + 130) ≤ v) : σ u ≤ ρ.dim v :=
    ρ.le_dim_of_le_add_two (le_add_right ((σ.mono hu).trans hv))
  have source : 𝒯.ConstantsLE (σ (s + 1)) := h.mono (by small)
  have target : 𝒯'.ConstantsLE (σ (s + 1)) := h.centralQuotientTarget hσ
  -- There is such a descent: contract the slice that is the point `p`.
  have data : σ (s + 1) ≤ ρ.dim (σ (s + 130)) := exponent (by omega) le_rfl
  obtain ⟨q₀, first, -⟩ := (source.mono data).exists_descendsTo_of_isSliceInClosure
    (target.mono data) (isSliceInClosure_bot hp) bot_le
  replace first : 𝒯.DescendsTo 𝒯' p q₀ (ρ (r q₀)) := first.mono (ρ.mono le_self_add)
  obtain ⟨q, least⟩ := exists_minimalFor_of_wellFoundedLT
    (fun q => 𝒯.DescendsTo 𝒯' p q (ρ (r q))) specialDim ⟨q₀, first⟩
  have q_le : specialDim q ≤ σ (s + 1) := target.specialDim_le least.prop.mem_domain.2
  have level_le := calc r q + 1000
    _ ≤ σ (s + 130) + 1230 + 1870 * σ (s + 1) := by grind
    _ ≤ σ (s + 190) := by small
  refine ⟨ρ, r q, ⟨exponent le_rfl (by grind), (σ.le_pow ..).trans (le_size _),
    le_pow _ level_le⟩, q, least.prop, fun second => ?_⟩
  -- If `q` descended, the two descents in a row could be replaced by one.
  obtain ⟨q', descent : 𝒯.DescendsTo 𝒯' p q' (ρ (r q + 1870)), lt : specialDim q' < specialDim q⟩ :=
    source.exists_descendsTo_of_descends hσ target (exponent (by omega) (by grind))
      (least.prop.mono (by small)) second
  have allowed : r q + 1870 ≤ r q' := by grind
  exact lt.not_ge (least.le (descent.mono (ρ.mono allowed)))

end ConstantsLE

end PolarizedMixedDatum.ThetaTower
