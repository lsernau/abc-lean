import Lib.Definable.RamifiedPoint
import New.Mixed.Dichotomy.Main

/-!
# Transcendental points descend

This file lets `New.Mixed.Optimal` reduce optimal subvarieties of positive dimension to points; it
takes the place of the finiteness of weakly optimal subvarieties in the usual proofs. The mixed
Shimura variety is embedded in projective space by theta functions (the theta tower `𝒯`). Main
result (`ConstantsLE.descends_of_isSmallFamily`): the generic point `p` of a subvariety over `ℚ̄` of
positive dimension and degree `D`, of any height, *descends* with complexity polynomial in `D`
(`Descends`). That is, a special correspondence of this complexity that contracts only directions in
the special closure of `p` (`IsDescent`) takes `p` to a point whose special closure is smaller. Let
`p` be the generic point of a curve `C` in `𝔾ₘ²`. If `C` is a torsion coset `ζ H`, the degree bounds
the subtorus `H` but not the order of `ζ`, and the descent is the quotient by `H`. Otherwise the
special closure is `𝔾ₘ²`, and the descent contracts all of it.

Specialise `p` to a point `p'` of bounded degree over a number field `K` that is much ramified over
`K` compared with a bound for its height (`IsSmallFamily.exists_not_outsideFewPlaces`).
On a line take `√ℓ`, for a large prime `ℓ`:
its height is `(log ℓ) / 2`, and it is ramified above `ℓ`, a prime of weight `log ℓ`. By the
dichotomy (`Main`) `p'` descends, so it lies on a weakly special subvariety inside its special
closure, the slice of a small subalgebra `U`. If `p'` is general enough, the slice of the same `U`
through `p`, like a second coset of one subtorus, lies in the special closure of `p`; contract it
(`exists_forall_descends_of_specialization`).

Reference: pure case, degrees polynomial in deg V: Binyamini, Daw, Effective computations for weakly
optimal subvarieties, 2021, Thms 4, 5; finiteness: Daw, Ren, Applications of the hyperbolic
Ax-Schanuel conjecture, 2018, Prop. 6.3 (as Thm 2 there).
-/

open Filter Module NumberField Set Size

namespace PolarizedMixedDatum.ThetaTower.ConstantsLE

/-! ### Specialisation to a ramified point

Throughout, `σ s` bounds the constants of `𝒯` (`h`), in a growth scale `σ` (`GrowthScale`) in which
Ackermann's function `ack 9` costs one level (`hσ`). The results are stated in a second scale `ρ`,
whose bound `ρ.dim r` for exponents exceeds these constants (`hr`). For `ρ r = (D + 2) ^ σ r` and
`ρ.dim r = σ r` (`GrowthScale.exp`) this says `r ≥ s + 100`, and all bounds `ρ (r + c)` are
polynomial in `D`. The *size* of an integer polynomial bounds its degree and logarithmic height. A
polynomial of size `g` *over `ℚ̄`* arises from one of size `g` by substituting any algebraic numbers
for some variables, so in effect only its degree is bounded. -/

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {σ ρ : GrowthScale} {s r : ℕ} {p : M.Point}
  (hσ : σ.Absorbs (ack 9)) (h : 𝒯.ConstantsLE (σ s)) (hr : σ (s + 100) ≤ ρ.dim r)
include hσ h hr

/-- **Descending passes from a specialisation to the point.** For each point `p` of the domain
there is a finite family `𝓕` of special subvarieties as follows. Let `p'` lie in the special closure
of `p`, and let each member of `𝓕` through `p'` pass through `p`. If `p'` descends with complexity
`ρ r` (`Descends`), then `p` descends with complexity `ρ (r + 850)`. The family only says how
general `p'` must be. It depends on the complexity of the special closure of `p`, on which there is
no bound, and it does not enter the conclusion. -/
theorem exists_forall_descends_of_specialization (hp : p ∈ M.domain) :
    ∃ 𝓕 ⊆ {T | IsSpecial 𝒯.Γ T}, 𝓕.Finite ∧ ∀ p' ∈ specialClosure 𝒯.Γ p,
      (∀ T ∈ 𝓕, p' ∈ T → p ∈ T) → 𝒯.Descends p' (ρ r) → 𝒯.Descends p (ρ (r + 850)) := by
  -- The descent of `p'` gives a small subalgebra `U` whose slice through `p'` lies in the special
  -- closure. As `p'` is general, `p` normalises `U` too; we contract its slice through `p`. The
  -- number `ρ.dim r` bounds the constants of `𝒯` and of the target of descents.
  have source : 𝒯.ConstantsLE (ρ.dim r) := h.mono (hr.trans' (by small))
  have target : 𝒯.centralQuotientTower.ConstantsLE (ρ.dim r) :=
    (h.centralQuotientTarget hσ).mono (hr.trans' (by small))
  -- Let `ρ t` bound the complexity of the special closure of `p`.
  obtain ⟨t, le_t : r ≤ t,
      closure : IsSpecialOfComplexityLE 𝒯.Γ (specialClosure 𝒯.Γ p) (ρ t)⟩ :=
    ((eventually_ge_atTop _).and
      (eventually_isSpecialOfComplexityLE_specialClosure 𝒯.Γ hp ρ)).exists
  -- The family comes from the normalisers of `U` in `V`, for the finitely many small `U` and `V`.
  let small := {U : LieSubalgebra ℚ (M.LieAlg ℚ) | U.SpanSizeLE (ρ (t + 620))}
  have finite : small.Finite :=
    finite_of_encard_le_coe (encard_spanSizeLE_le (source.datum.mono (by small)))
  let 𝓕 := image2 (fun U V => Zariski.orbit 𝒯.Γ (specialSubdomain (U.normalizer ⊓ V))) small small
  refine ⟨_ ∩ 𝓕, inter_subset_left, (finite.image2 _ finite).inter_of_right _,
    fun p' mem through descends => ?_⟩
  -- A reduced translate `x'` of `p'` lies on the slice of a small `U`, the fibre of the descent,
  -- and on a branch `X_V` of the special closure of `p`.
  have hp' : p' ∈ M.domain := descends.choose_spec.1.mem_domain.1
  obtain ⟨b, hb, reduced : b • p' ∈ M.reducedSet (ρ r)⟩ :=
    (source.mono (by small : _ ≤ ρ r)).exists_smul_mem_reducedSet hp'
  set x' := b • p'
  obtain ⟨U, inside' : IsSliceInClosure U x', U_small : U.SpanSizeLE (ρ (r + 620)),
      pos : 0 < sliceDim U⟩ :=
    h.exists_isSliceInClosure_of_descends hσ (hr.trans' (by small)) (descends.smul hb) reduced
  obtain ⟨V, V_small : V.SpanSizeLE (ρ (t + 300)), on_V' : x' ∈ specialSubdomain V,
      orbit : specialClosure 𝒯.Γ p = Zariski.orbit 𝒯.Γ (specialSubdomain V)⟩ :=
    closure.exists_small_branch_of_mem_reducedSet (source.datum.mono (by small))
      (Zariski.mapsTo_orbit hb mem) (reducedSet_mono (by small) reduced)
  -- For the normaliser `R` of `U` in `V`, the orbit of `X_R` is in the family. So `X_R` holds a
  -- translate `x` of `p`.
  let R := U.normalizer ⊓ V
  have mem_iff {z} : z ∈ specialSubdomain R ↔ IsNormalizedBy U z ∧ z ∈ specialSubdomain V := by
    simp [R, specialSubdomain_inf, isNormalizedBy_iff_mem_specialSubdomain_normalizer]
  have on_R : x' ∈ specialSubdomain R := mem_iff.2 ⟨inside'.isNormalizedBy, on_V'⟩
  have special : IsSpecial 𝒯.Γ (Zariski.orbit 𝒯.Γ (specialSubdomain R)) := ⟨R, ⟨x', on_R⟩, rfl⟩
  have member : Zariski.orbit 𝒯.Γ (specialSubdomain R) ∈ 𝓕 :=
    mem_image2_of_mem (U_small.mono (by small)) (V_small.mono (by small))
  obtain ⟨a, ha, x, hx, rfl : a • x = p⟩ : p ∈ Zariski.orbit 𝒯.Γ (specialSubdomain R) :=
    through _ ⟨special, member⟩ (Zariski.mem_orbit_of_smul_mem hb on_R)
  obtain ⟨stable : IsNormalizedBy U x, on_V : x ∈ specialSubdomain V⟩ := mem_iff.1 hx
  -- As `X_V` is the least special subdomain through `x`, it holds the parallel slice through `x`.
  have least : sliceDim V = specialDim x := by
    rw [← dim_smul_specialSubdomain on_V, ← orbit, dim_specialClosure hp,
      specialDim_smul ha hx.1]
  have inside : IsSliceInClosure U x := inside'.of_sliceDim_le on_V' on_V least.le stable
  -- Contract the slice, at the cost of `230` levels. Its dimension is positive.
  obtain ⟨q, contracts, le : specialDim q + sliceDim U ≤ specialDim x⟩ :=
    (source.mono (by small)).exists_descendsTo_of_isSliceInClosure (target.mono (by small)) inside
      U_small
  have descends : 𝒯.Descends x (ρ (r + 620 + 230)) := ⟨q, contracts, by omega⟩
  exact descends.smul ha

/-- **Transcendental points descend.** Let `σ s` bound the constants of `𝒯`, with
`σ (s + 100) ≤ ρ.dim r`. Let some ratio of coordinates of `p` be transcendental (`moves`), and let
each ratio be a root of a nonzero polynomial of size `ρ r` over a set `X` (`smallPolyRoots`; size
bounds degree and logarithmic height). Let `X` have at most `ρ.dim r` elements, each such a root
over `ℚ̄` and at most `ρ.dim r` algebraically independent parameters (`IsSmallFamily`, where `univ`
admits all algebraic numbers as constants). So the Zariski closure of `p` over `ℚ̄` has positive
dimension and a degree bounded in terms of `ρ r`; its height is unrestricted. Then a descent of
complexity at most `ρ (r + 904)` takes `p` to a point with a special closure of smaller dimension
(`Descends`). The offset `904` is not sharp. -/
theorem descends_of_isSmallFamily (hp : p ∈ M.domain) {X : Set ℂ}
    (family : IsSmallFamily ρ r (univ : Set AlgebraicNumber) X)
    (root : HasRatiosIn (smallPolyRoots (ρ r) X) (𝒯.model.coords p))
    (moves : ¬HasRatiosIn (algebraicClosure ℚ ℂ) (𝒯.model.coords p)) :
    𝒯.Descends p (ρ (r + 904)) := by
  -- Let `x` be the vector of `p` in the chart `i` of a transcendental ratio. Its entries form a
  -- small family. It is enough that a specialisation off a hypersurface `F = 0` descends; off it,
  -- the members of a finite family `𝓕` through the specialisation pass through `p`.
  let P := 𝒯.model
  obtain ⟨k, i, transcendental⟩ : ∃ k i, Transcendental ℚ (P.coords p k / P.coords p i) := by
    simpa [P, HasRatiosIn, mem_algebraicClosure_iff] using! moves
  have ne : P.coords p i ≠ 0 := fun zero => transcendental (by simp [zero, isAlgebraic_zero])
  set x := (P.coords p · / P.coords p i)
  have card : Fintype.card P.κ ≤ ρ.dim r := hr.trans' (by small [h.card_le])
  have both : IsSmallFamily ρ (r + 10) (univ : Set AlgebraicNumber) (X ∪ range x) :=
    family.union_smallPolyRoots (finite_range x) (by small [card])
      (range_subset_iff.2 fun j => smallPolyRoots_mono le_rfl subset_union_right (root j i))
  have entries : IsSmallFamily ρ (r + 10) (univ : Set AlgebraicNumber) (range x) :=
    both.mono le_rfl le_rfl subset_union_right
  have integral : IsIntegral ℚ 𝒯.pureTower.ζ := 𝒯.pureTower.isIntegral_ζ.tower_top
  obtain ⟨𝓕, special, finite, lifts⟩ : ∃ 𝓕 ⊆ {S | IsSpecial 𝒯.Γ S}, 𝓕.Finite ∧
      ∀ p' ∈ specialClosure 𝒯.Γ p, (∀ S ∈ 𝓕, p' ∈ S → p ∈ S) →
        𝒯.Descends p' (ρ (r + 54)) → 𝒯.Descends p (ρ (r + 54 + 850)) :=
    h.exists_forall_descends_of_specialization hσ (by small) hp
  obtain ⟨F, F_ne, general⟩ : ∃ F : MvPolynomial P.κ AlgebraicNumber, F.aeval x ≠ 0 ∧
      ∀ y : P.κ → AlgebraicNumber, SpecializesOver AlgebraicNumber x y → F.aeval y ≠ 0 →
        ∃ p' ∈ M.domain ∩ specialClosure 𝒯.Γ p, Proportional (P.coords p') (y ·) ∧
          ∀ S ∈ 𝓕, p' ∈ S → p ∈ S :=
    (𝒯.isDefinedOver_specialStructure integral).exists_forall_specializesOver (k := ℚ) hp
      (.div ne) finite fun _ mem => 𝒯.specialStructure.isClosed_of_special (special mem)
  -- Take a specialisation `y` of `x` of small degree over a number field `K`, with a large bound
  -- `T` for its height, such that at many places unramified in `K` inertia moves `y k`.
  obtain ⟨K, _, ζ_mem : 𝒯.pureTower.ζ ∈ K, T, large : (ρ (r + 54) : ℝ) ≤ T, y, to_y, off,
      y_root : ∀ j, (y j : ℂ) ∈ smallPolyRoots (ρ (r + 50)) (K : Set ℂ),
      height_le : absLogHeight y ≤ T,
      ramified : ¬OutsideFewPlaces (T / ρ (r + 51)) fun w =>
        K ≤ w.v.inertiaField → (y k : ℂ) ∈ w.v.inertiaField⟩ :=
    entries.exists_not_outsideFewPlaces transcendental F_ne (by small) ⟨_, integral⟩ (ρ (r + 54))
  -- It lies over a point `p'` of small degree and height at most `T`.
  obtain ⟨p', ⟨hp', mem⟩, above, through⟩ := general y to_y off
  have few : P.PointDegreeLE K (ρ (r + 51)) p' :=
    P.pointDegreeLE_of_mem_smallPolyRoots above y_root (by small)
  have low : P.height p' ≤ T := by
    grw [← height_le, ← absLogHeight_coe]
    exact above.absLogHeight_eq.ge
  -- The number `y k` is a ratio of coordinates of `p'`, as `x i = 1` specialises to `y i = 1`.
  have chart : P.coords p' k / P.coords p' i = y k := by
    have one : y i = 1 := by
      simpa [sub_eq_zero, show x i = 1 from div_self ne] using to_y (.X i - 1)
    simp [← above.div_eq, one]
  -- If `p'` did not descend, then by the dichotomy it would be good outside few places. At a good
  -- place inertia fixes the ratios of coordinates, among them `y k`.
  have descends : 𝒯.Descends p' (ρ (r + 54)) := by
    by_contra rigid
    have rare : OutsideFewPlaces (T / ρ (r + 51)) fun w =>
        K ≤ w.v.inertiaField → 𝒯.IsGoodAt p' w :=
      h.outsideFewPlaces_of_not_descends hσ ζ_mem (by small) hp' few rigid low large
    exact ramified (rare.mono fun _ good K_le => chart ▸ (good K_le).1 k i)
  exact lifts p' mem through descends

end PolarizedMixedDatum.ThetaTower.ConstantsLE
