import New.Abelian.LangSilverman.BadPlaces
import New.Abelian.LangSilverman.GoodPlaces

/-!
# Many points of small height leave few ramified places

This file bounds the ramification of a torus that has many rational points of small height;
`ComplexTorus` combines the bound with Szpiro's inequality. Let `τ` be a principally polarised torus
of height `h`, defined with its level-`32` structure over the fixed field `k` of a group `E ≤ Aut ℂ`
of index `d ≤ σ s`. Put `Z = σ (s + 2)` and `C = σ (s + 45)`, two polynomials in `d`. Let `H` bound
`h + 1` and `C`, and let the points over `k` of canonical height at most `H / C` be dense up to
level `C` (see `Basic`). Call a place *ramified* if its inertia group moves `τ` or one of its
level-`6 ^ j` structures (`towerStabilizer`). Then the ramified places have mass (about `∑ log p`)
at most `H / Z` (`conductorLE_towerStabilizer`). `ComplexTorus` applies this with `s + 30` in place
of `s`; then `Z` exceeds the constant `σ (s + 30)` of Szpiro's inequality, which absorbs `h / Z`.

An inertia element `g` has `g a ≡ a` for each algebraic integer `a`; so by the product formula
inertia fixes an `a` of small height and small degree at all but few places.
The proof does the same for points. The
determinant inequality gives a projection that kills the small points and on whose kernel theta
functions have peaks at few places only. On `τ` the projection is zero by density, so few places are
bad (`BadPlaces`). All automorphisms `g` in one coset of `E` give the same conjugate `τ'` and the
same pairs `(a, g a)`. Apply the inequality again, on `τ × τ'`, to the group of these pairs. The
kernel holds the small pairs, so its identity component `U` projects onto `τ` by density. Take a
good place without peaks, prime to `6` and to the denominator of the projection,
and an inertia element `g` of the coset. The pairs `(a, g a)` are congruent, and a pair that is not
would give a peak over them; so `U` consists of congruent pairs. As reduction is injective on
torsion prime to `p`, `U` contains the graph of an isomorphism `τ ≃ τ'` that agrees with `g` on
this torsion, and `g` fixes `τ` (`GoodPlaces`). For an elliptic curve, `U` is a curve in
`τ × τ'` that reduces to the diagonal. There are few cosets.

In Lean the points may lie over the extension of `k` fixed by `E ⊓ G`, for any `G ≤ Aut ℂ`; then
the places with inertia not in `G` add their mass. `ComplexTorus` takes `G = ⊤`, and also a group
`G` that fixes the `6 ^ j`-torsion points of another torus.
-/

open Matrix ProfiniteInt NumberField Module AbsoluteValue

noncomputable section

namespace SiegelSpace.HasDefinitionFieldOfSmallDegree

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s p : ℕ}
  {E G : Subgroup (ℂ ≃+* ℂ)} {x H : ℝ}

variable (hτ : τ.HasDefinitionFieldOfSmallDegree E σ s)

/-! ### Peaks occur at few places -/

section

include hτ

/-- **The determinant inequality at all but few `p`-adic places**: theta functions are hardly larger
on a certain abelian subvariety `q ξ = 0` than on a given group `Γ` of points. Let `τ` have height
`h`, and let `E ≤ Aut ℂ` fix `τ` with its level-`32` structure and have index at most `σ s`; the
terms `σ (s + i)` act as polynomials in this index. Let `H ≥ h + 1`. Then there is an orthogonal
projection `q / N` with `N ≤ σ (s + 25)` such that `q` kills the points of `Γ` of height at most
`H / σ (s + 30)`, and two things hold outside a set of places of mass at most `H / σ (s + 9)`, where
all places above `p` together have mass `log p`.
* The bound `localHeightError` for the difference of canonical and naive local heights is at most
  `σ (s + 10) log p`.
* No `ξ` with `q ξ = 0` is far from `Γ`: no theta function of order `16`
  is `p ^ (1 / σ (s + 14))` times larger at a point `c + ξ` than on `c + Γ` (`HasPeakOverCoset`). -/
theorem determinant_inequality_outsideFewPlaces
    (height_le : absLogHeight (τ.thetaNull 4) + 1 ≤ H) (Γ : AddSubgroup (ι ⊕ ι → ℝ)) :
    ∃ q, ∃ N ≤ σ (s + 25), τ.IsProjection q N ∧
    (∀ x ∈ Γ, τ.CanonicalHeightLE x (H / σ (s + 30)) → x ∈ q.torusKer) ∧
    OutsideFewPlaces (H / σ (s + 9)) fun w =>
      τ.localHeightError w.v.abs 2 ≤ σ (s + 10) * Real.log w.l ∧ ∀ ξ, q.map (↑) *ᵥ ξ = 0 →
        ¬τ.HasPeakOverCoset w.v.abs (4 ^ 2) Γ ξ (Real.log w.l / σ (s + 14)) := by
  -- The bound `F` of `determinant_inequality` has degree `O(H)`. So it is below `σ (s + 10) log p`
  -- at most places, by Markov's inequality.
  obtain ⟨q, N, N_le, hq, kills, F, degree : arithmeticPlaces.DegreeLE F (σ (s + 7) * H),
    bounds : ∀ w, τ.localHeightError w 2 ≤ F w ∧
      ∀ ξ ε, q.map Int.cast *ᵥ ξ = 0 → τ.HasPeakOverCoset w (4 ^ 2) Γ ξ ε →
        σ (s + 15) * ε ≤ F w⟩ :=
    determinant_inequality hτ.hasAlgebraicModuli height_le hτ.card_le_dim Γ (D := 4 ^ 2) (by small)
  have nonneg (w) : 0 ≤ F w := localHeightError_nonneg.trans (bounds w).1
  have markov : OutsideFewPlaces (σ (s + 7) * H / σ (s + 10)) fun w =>
      F w.v.abs < σ (s + 10) * Real.log w.l :=
    .lt_mul_log nonneg degree (by small)
  -- The mass is at most `H / σ (s + 9)`, as `σ (s + 7) σ (s + 9) ≤ σ (s + 10)`.
  have few : OutsideFewPlaces (H / σ (s + 9)) fun w => F w.v.abs < σ (s + 10) * Real.log w.l :=
    markov.absorb (mul_div_assoc ..).le (show max (s + 7) (s + 9) < s + 10 by omega)
  refine ⟨q, N, N_le, hq, kills, few.mono ?_⟩
  rintro ⟨p, v⟩ (F_lt : F v.abs < σ (s + 10) * Real.log p)
  obtain ⟨error_le, gain_le⟩ := bounds v.abs
  refine ⟨(error_le.trans_lt F_lt).le, fun ξ zero peak => F_lt.not_ge ?_⟩
  -- A peak of gain `log p / σ (s + 14)` would make `F` too large.
  have gap : (σ (s + 10) * σ (s + 14) : ℝ) ≤ σ (s + 15) := by small
  calc σ (s + 10) * Real.log p = σ (s + 10) * σ (s + 14) * (Real.log p / σ (s + 14)) := by
        field [(σ.cast_pos _).ne']
    _ ≤ σ (s + 15) * (Real.log p / σ (s + 14)) := by gcongr
    _ ≤ F v.abs := gain_le ξ _ zero peak

/-- **Points fixed by much of inertia lie in a field of bounded ramification.** Let `E ≤ Aut ℂ` have
index at most `σ s` and fix `τ` with its level-`32` structure, and let `G` contain the inertia group
of the `p`-adic place `v` of `ℂ`. Then a group `Γ` of points fixed by `E ⊓ G` is defined over a
field `k` (in the proof, the fixed field of the inertia elements of `E`) of ramification index at
most `σ s` at `v`. -/
theorem exists_ramificationLE_hasRatiosIn [Fact p.Prime] {v : PadicPlace p}
    (inertia : v.inertia ≤ G) {Γ} (fixed : Γ ≤ τ.fixedBy (E ⊓ G)) : ∃ k : IntermediateField ℚ ℂ,
      v.RamificationLE k (σ s) ∧ ∀ x ∈ Γ, HasRatiosIn k (τ.thetaBasis 4 x) :=
  ⟨_, v.ramificationLE_of_index_mem hτ.index_mem, fun _ hx => hasRatiosIn_of_mem_fixedBy
    (fun g hg => fixed hx g ⟨hg.1, inertia hg.2⟩) (inf_le_of_left_le hτ.le)⟩

end

/-! ### Dense small points

From here on, the number `H` is at least the height of `τ` plus one (`height_le`), and no nonzero
projection with denominator at most `C = σ (s + 45)` kills the points of canonical height at most
`H / C` that `E ⊓ G` fixes (`dense`). Later `H` is also at least `C` (`top`), so that the divisors
of a small integer have mass a small fraction of `H`. -/

variable (height_le : absLogHeight (τ.thetaNull 4) + 1 ≤ H)
  (dense : τ.IsDenseUpToLevel (τ.pointsOfHeightLE (E ⊓ G) (H / σ (s + 45))) (σ (s + 45)))
include hτ height_le dense

/-- **Dense small points leave few bad places.** Let `H` bound the height of `τ` plus one, and let
no nonzero projection with denominator at most `C = σ (s + 45)` kill the points of canonical height
at most `H / C` that the group `E ⊓ G ≤ Aut ℂ` fixes. Then `τ` has good reduction, as shown by its
theta nulls, at the odd `p`-adic places with inertia group in `G`, outside a set of mass (about
`∑ log p`) at most `H / σ (s + 24)`. -/
theorem outsideFewPlaces_hasGoodThetaReduction : OutsideFewPlaces (H / σ (s + 24)) fun w =>
    w.l ≠ 2 → w.v.inertia ≤ G → τ.HasGoodThetaReduction w.v.valuation := by
  -- Take the projection of the determinant inequality for the group `Γ` that `E ⊓ G` fixes. It is
  -- zero, since the points of small height are dense.
  let Γ := τ.fixedBy (E ⊓ G)
  obtain ⟨q, N, N_le : N ≤ σ (s + 40), hq : τ.IsProjection q N,
      kills : ∀ x ∈ Γ, τ.CanonicalHeightLE x (H / σ (s + 45)) → x ∈ q.torusKer, few⟩ :=
    (hτ.add 15).determinant_inequality_outsideFewPlaces height_le Γ
  obtain rfl : q = 0 := dense hq (by small) fun x hx => kills x hx.1 hx.2
  -- At the other places no theta function has a peak of gain `log p / σ (s + 29)`, but at a bad
  -- place one does.
  refine few.mono ?_
  rintro ⟨p, v⟩ ⟨error_le : _ ≤ σ (s + 25) * Real.log p, no_peak⟩ odd inertia
  by_contra bad
  obtain ⟨k, ram : v.RamificationLE k (σ (s + 25)), coord⟩ :=
    (hτ.add 25).exists_ramificationLE_hasRatiosIn inertia le_rfl
  obtain ⟨y, peak⟩ := exists_hasPeakOverCoset odd ram bad error_le
    (show _ ≤ σ (s + 29) by small) coord
  exact no_peak y (by simp) peak

/-- **A subvariety of `τ × τ'` with a large image in `τ` and with peaks at few places.** Let `τ` be
defined over the fixed field of `E ≤ Aut ℂ`, of degree at most `σ s`; the terms `σ (s + i)` act as
polynomials in this degree. Let `H` bound the height of `τ` plus one. Let no nonzero projection with
denominator at most `σ (s + 45)` kill the points of height at most `H / σ (s + 45)` that `E ⊓ G`
fixes (`dense`). Let the automorphism `g` of `ℂ` carry `τ` to `τ'`, acting on torsion by the matrix
`u`, and let `Γ` be the group of the pairs `(a, g a)` with `a` fixed by `E ⊓ G`. Then `τ × τ'` has
an orthogonal projection `q / N`, with `q` integral and `N ≤ σ (s + 40)`, such that:
* the image in `τ` of the kernel of `q` is large: no nonzero projection of `τ` with denominator at
  most `N²` kills it;
* outside a set of places of mass (about `∑ log p`) at most `H / σ (s + 23)`, no theta function of
  order `16` is `p ^ (1 / σ (s + 29))` times larger at a point `c + ξ` with `q ξ = 0` than on
  `c + Γ`. -/
theorem exists_isProjection_not_hasPeakOverCoset_conjugatePairs {g τ' u} (hu : IsMarking g τ τ' u) :
    ∃ q, ∃ N ≤ σ (s + 40), (τ.prod τ').IsProjection q N ∧
    τ.IsDenseUpToLevel {x | ∃ x', pair x x' ∈ q.torusKer} (N * N) ∧
    OutsideFewPlaces (H / σ (s + 23)) fun w => ∀ ξ, q.map (↑) *ᵥ ξ = 0 →
      ¬(τ.prod τ').HasPeakOverCoset w.v.abs (4 ^ 2) (hu.conjugatePairs (τ.fixedBy (E ⊓ G))) ξ
        (Real.log w.l / σ (s + 29)) := by
  -- Apply the determinant inequality on `τ × τ'`, where all heights are doubled.
  let Γ := hu.conjugatePairs (τ.fixedBy (E ⊓ G))
  obtain ⟨E', hP, -⟩ := hτ.exists_prod_conjugate hu (Subgroup.mem_top g)
  have null_le : absLogHeight ((τ.prod τ').thetaNull 4) + 1 ≤ 2 * H := by
    linarith [hu.absLogHeight_thetaNull_prod_le hτ.hasAlgebraicModuli]
  obtain ⟨q, N, N_le : N ≤ σ (s + 40), hq,
      kills : ∀ z ∈ Γ, (τ.prod τ').CanonicalHeightLE z (2 * H / σ (s + 45)) → z ∈ q.torusKer,
      few⟩ :=
    (hP.add 14).determinant_inequality_outsideFewPlaces (s := s + 15) null_le Γ
  -- The projection kills the pairs over the small points, which are dense.
  have lifts (x) (hx : x ∈ τ.pointsOfHeightLE (E ⊓ G) (H / σ (s + 45))) :
      ∃ x', pair x x' ∈ q.torusKer := by
    obtain ⟨x', conj⟩ := hu.exists_isConjugatePoint x
    have low : (τ.prod τ').CanonicalHeightLE (pair x x') (H / σ (s + 45) + H / σ (s + 45)) :=
      hx.2.pair (conj.canonicalHeightLE hu hx.2)
    exact ⟨x', kills _ ⟨x, hx.1, x', conj, rfl⟩ (by rwa [two_mul, add_div])⟩
  -- The places with peaks have mass at most `2 H / σ (s + 24)` (`few`).
  have mass : 2 * H / σ (s + 24) ≤ H / σ (s + 23) := (mul_div_assoc ..).trans_le <|
    σ.mul_div_le (by linarith [absLogHeight_nonneg (τ.thetaNull 4)])
      (show 2 ≤ (σ (s + 23) : ℝ) by small) (by omega)
  refine ⟨q, N, N_le, hq, dense.mono lifts (by small), (few.trans_le mass).mono ?_⟩
  exact fun _ ⟨_, no_peak⟩ => no_peak

variable (top : σ (s + 45) ≤ H)
include top

/-- **At most places the inertia elements of one coset fix `τ` with its `6 ^ j`-torsion.** Let
`g ∈ G` have cyclotomic character `1` modulo `32`, that is, fix the roots of unity of order `32`
(`fixes`); so it has a marking `≡ 1` modulo `32`. The coset `g E` stands for the automorphisms
that agree with `g` on the fixed field of `E`. Leave out a set of places of mass (about
`∑ log p`) at most `H / σ (s + 22)`. At each other place that has its inertia group in `G`, every
inertia element in the coset fixes `τ` with its level-`6 ^ j` structures (`towerStabilizer`). Here
`E` fixes `τ`, the number `H` bounds `C = σ (s + 45)` and the height of `τ` plus one, and no nonzero
projection with denominator at most `C` kills the points of height at most `H / C` that `E ⊓ G`
fixes. -/
theorem outsideFewPlaces_mem_towerStabilizer {g} (hg : g ∈ G)
    (fixes : reduce 32 (cyclotomic g) = 1) :
    OutsideFewPlaces (H / σ (s + 22)) fun w => w.v.inertia ≤ G →
      ∀ g' ∈ w.v.inertia, g⁻¹ * g' ∈ E → g' ∈ τ.towerStabilizer := by
  -- Let `g` carry `τ` to `τ'`. Take the projection `q` for the group `Γ` of the conjugate pairs:
  -- its kernel projects onto `τ` (`onto`), and has peaks over `Γ` at few places only (`few`).
  obtain ⟨τ', u, hu, congr⟩ : ∃ τ' u, IsMarking g τ τ' u ∧ u.map (reduce 32) = 1 :=
    exists_isMarking_reduce_eq_one fixes τ
  let Γ := hu.conjugatePairs (τ.fixedBy (E ⊓ G))
  obtain ⟨q, N, N_le, hq, onto, few⟩ :=
    hτ.exists_isProjection_not_hasPeakOverCoset_conjugatePairs height_le dense hu
  -- Leave out the primes of `6 N` and the bad places, each of mass `H / σ (s + 24)`, together of
  -- mass `H / σ (s + 23)`. The places with peaks have no more, so all have mass `H / σ (s + 22)`.
  have primes : OutsideFewPlaces (H / σ (s + 24)) (¬·.l ∣ 6 * N) :=
    .not_dvd_of_le (q := s + 41) top (by positivity [hq.pos])
      (show 6 * N ≤ 2 ^ σ (s + 41) by small) (by omega)
  have reduction : OutsideFewPlaces (H / σ (s + 23)) fun w => ¬w.l ∣ 6 * N ∧
      (w.l ≠ 2 → w.v.inertia ≤ G → τ.HasGoodThetaReduction w.v.valuation) :=
    primes.and_of_lt (hτ.outsideFewPlaces_hasGoodThetaReduction height_le dense) (by omega)
  refine (few.and_of_lt reduction (by omega)).mono ?_
  -- Take one of the other places `v`, over `p`. It is odd, so `τ` has good reduction.
  rintro ⟨p, v⟩ ⟨no_peak, coprime : ¬ p ∣ 6 * N, good_of_odd⟩ inertia g' inertial coset
  have not_dvd_six : ¬ p ∣ 6 := fun dvd => coprime (dvd.mul_right N)
  have not_dvd : ¬ p ∣ N := fun dvd => coprime (dvd.mul_left 6)
  have good : τ.HasGoodThetaReduction v.valuation :=
    good_of_odd (by rintro (rfl : p = 2); omega) inertia
  -- Write `g' = g ρ`. The pairs in `Γ` are conjugate under `g'` too; so one exceptional set of
  -- places serves the whole coset.
  obtain ⟨ρ, rfl : g * ρ = g'⟩ := mul_left_surjective g g'
  have hρ : ρ ∈ E ⊓ G := ⟨by simpa using coset, (G.mul_mem_cancel_left hg).1 (inertia inertial)⟩
  obtain ⟨u', marking : IsMarking (g * ρ) τ τ' u', level : u'.map (reduce 32) = 1,
      conj : Γ ≤ marking.conjugatePairs ⊤⟩ :=
    hu.exists_isMarking_mul congr (inf_le_of_left_le hτ.le) hρ
  -- The pairs are fixed by `E' ⊓ G`, for a group `E'` of small index. So they are defined over a
  -- field of small ramification index.
  obtain ⟨E', hP, pairs : Γ ≤ (τ.prod τ').fixedBy (E' ⊓ G)⟩ := hτ.exists_prod_conjugate hu hg
  obtain ⟨L, ram : v.RamificationLE L (σ (s + 29)),
      coord : ∀ z ∈ Γ, HasRatiosIn L ((τ.prod τ').thetaBasis 4 z)⟩ :=
    (hP.add 28).exists_ramificationLE_hasRatiosIn inertia pairs
  -- The kernel of `q` consists of congruent pairs, as any other pair has a peak over `Γ`.
  have same (x x') (zero : q.map (↑) *ᵥ pair x x' = 0) :
      v.valuation.SameReduction (τ.thetaBasis 4 x) (τ'.thetaBasis 4 x') := by
    by_contra far
    exact no_peak _ zero
      (marking.hasPeakOverCoset_of_not_sameReduction level inertial good conj ram coord far)
  -- So it holds the graph of an isomorphism, and `g'` fixes all torsion prime to `p`.
  exact Subgroup.mem_iInf.2 fun j : ℕ => marking.mem_levelStabilizer_of_sameReduction level
    inertial good hq not_dvd onto same (mt (Nat.Prime.dvd_of_dvd_pow Fact.out) not_dvd_six)

/-- **Few places are ramified.** Let `H` bound `C = σ (s + 45)` and the height of `τ` plus one, and
let no nonzero projection with denominator at most `C` kill the points of canonical height at most
`H / C` that `E ⊓ G` fixes. Let `G` have conductor at most `x`; the conductor is one plus the mass
(about `∑ log p`) of the places whose inertia group is not in the group. Then `τ.towerStabilizer`,
which fixes `τ` and its points of order dividing a power of `6`, has conductor at most
`x + H / σ (s + 2)`. -/
theorem conductorLE_towerStabilizer (few : G.ConductorLE x) :
    τ.towerStabilizer.ConductorLE (x + H / σ (s + 2)) := by
  -- The elements of `G` that fix the `32`nd roots of unity lie in at most `σ s` cosets of `E`.
  let G' := G ⊓ ((reduce 32).toMonoidHom.comp cyclotomic).ker
  let C := G' ⧸ E.subgroupOf G'
  obtain ⟨pos, card_le⟩ : Nat.card C ∈ Set.Icc 1 (σ s) :=
    E.index_comap_mem_Icc G'.subtype hτ.index_mem
  have := Nat.finite_of_card_ne_zero (Nat.ne_zero_of_lt pos)
  have := Fintype.ofFinite C
  -- Leave out the places of each coset and the places above `2`.
  have fixed : OutsideFewPlaces (H / σ (s + 3)) fun w => ∀ c : C, w.v.inertia ≤ G →
      ∀ g ∈ w.v.inertia, c.out.1⁻¹ * g ∈ E → g ∈ τ.towerStabilizer :=
    .forall_of_card_le
      (fun c => hτ.outsideFewPlaces_mem_towerStabilizer height_le dense top c.out.2.1 c.out.2.2)
      ((σ.cast_pos _).le.trans top) (Fintype.card_eq_nat_card.trans_le card_le) (by omega)
  have odd : OutsideFewPlaces (H / σ (s + 3)) (¬·.l ∣ 2 ^ 5) :=
    .not_dvd_of_le (q := s + 5) top (by norm_num) (by small) (by omega)
  -- They add mass `H / σ (s + 2)` to the mass `x - 1` of the places with inertia group not in `G`.
  suffices mass : OutsideFewPlaces (x - 1 + H / σ (s + 2)) (·.v.inertia ≤ τ.towerStabilizer) from
    mass.trans_le (add_sub_right_comm ..).ge
  refine (few.and (odd.and_of_lt fixed (by omega))).mono ?_
  -- Let `g` be an inertia element at one of the remaining places. As `p` is odd, `g` fixes the
  -- roots of unity, so it lies in one of the cosets.
  rintro ⟨p, v⟩ ⟨inertia, odd, fixed⟩ g inertial
  have fixes : reduce 32 (cyclotomic g) = 1 := v.reduce_cyclotomic_eq_one inertial odd
  let g' : G' := ⟨g, inertia inertial, fixes⟩
  have coset : (g' : C).out⁻¹ * g' ∈ E.subgroupOf G' := QuotientGroup.eq.1 (Quotient.out_eq _)
  exact fixed g' inertia g inertial coset

end SiegelSpace.HasDefinitionFieldOfSmallDegree
