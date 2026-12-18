import New.Shimura.CanonicalTower.QuasiSplit
import Lib.Hermitian.IntegralModel.SmoothModel
import New.Period.AlgebraicPoint.Height

/-!
# Extension of scalars to a quasi-split datum

This file shows that the hypothesis of the period bound on the tower, `IsSmall σ s`, can be met
after an extension of scalars. A datum `D` is a Lie algebra `𝔤` on `ℤⁿ` with a base point of
its hermitian symmetric domain `X`; it is *faithful* if no nonzero rational element commutes with
the whole domain. The hypothesis says that each `𝔤 ⊗ ℚ_l` has a Borel subalgebra, which gives the
unipotent Hecke maps used to build and study canonical models, and that a quotient of `X` has such a
model with its congruence covers, a *tower*. Its level and equations are bounded by the term `σ s`
of a fast growing sequence (`GrowthScale`).

For a totally real field `F`, the algebra `𝔤 ⊗ F` over `ℚ` with the lattice `𝔤 ⊗ 𝓞 F` is again a
datum (`E.datum`, with `F = E.F`): the restriction of scalars, with domain `X ^ [F : ℚ]` and the
diagonal base point. For example, the trace zero part of the quaternion algebra of discriminant `6`
is not quasi-split at `2` and `3`, but becomes `𝔰𝔩₂(F)` over `F = ℚ(√5)`, where both primes are
inert.

Main result (`IsFaithful.exists_weilRestriction_isSmall`): if `D` is faithful with a CM
base point, any finite set `S` of totally real numbers lies in a totally real field `F` such that
`𝔤 ⊗ F` satisfies the hypothesis. Indeed the field built in `CanonicalTower.QuasiSplit` contains all
totally real numbers with an equation of given size, and this size may be as large as we like.
`GaloisImage.Tate` takes for `S` numbers `l`-adically near the entries of a cocharacter with the
same centraliser as a given semisimple element, so that the cocharacter is defined over a completion
of `F`; `GaloisImage.AdjointCover` takes `S = ∅`.
In the same way, if one tower is small (`IsSmall`), there are small towers whose level is
divisible by any given `N > 0` (`exists_dvd_level`).
-/

open Filter

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

/-- **Quasi-split extensions that contain given numbers.** Let no nonzero rational element of `𝔤`
act trivially on the domain. Let the number `g` bound `𝔤`, the base point and a rational torus
through it (`pointed`). Let `S` be a finite set of totally real numbers. There is a totally real
number field `F ⊇ S` such that `𝔤 ⊗ F` (`E.datum`) is quasi-split at all primes and has a canonical
model with its congruence covers, whose level and equations are bounded by a term `σ t` of some
scale (`IsSmall`). -/
theorem IsFaithful.exists_weilRestriction_isSmall (faithful : D.IsFaithful) {g : ℕ}
    (pointed : D.IsSmallWithSpecialBasePoint g) {S : Set ℂ} (finite : S.Finite)
    (real : S ⊆ Complex.totallyReal) :
    ∃ (E : D.WeilRestriction) (T : E.datum.CongruenceTower) (σ : GrowthScale) (t : ℕ),
      S ⊆ E.F ∧ T.IsSmall σ t := by
  -- The numbers in `S` have equations of size `σ s ≥ g`, for some term of a fast scale `σ`.
  have numbers (z) (hz : z ∈ S) : ∀ᶠ s in atTop, z ∈ Size.smallPolyRoots s ∅ :=
    Size.eventually_mem_smallPolyRoots
      ((Complex.isAlgebraic_of_mem_totallyReal (real hz)).tower_top _)
  let σ := GrowthScale.ackermann 7 (by norm_num)
  have absorbs : σ.Absorbs (ack 7) := GrowthScale.absorbs_ackermann _
  obtain ⟨s, le : g ≤ σ s, numbers : S ⊆ Size.smallPolyRoots (σ s) ∅⟩ :=
    (σ.strictMono.tendsto_atTop.eventually
      ((eventually_ge_atTop g).and (finite.eventually_all.2 numbers))).exists
  obtain ⟨E, subset, -, pointed', good⟩ :=
    (pointed.mono le).exists_weilRestriction_isQuasiSplitAtAllPrimes absorbs
  obtain ⟨T, -, small⟩ :=
    pointed'.exists_congruenceTower_isSmall absorbs (E.isFaithful faithful) good
  exact ⟨E, T, σ, _, (Set.subset_inter numbers real).trans subset, small⟩

/-- **Towers of deeper level.** Let some tower of the datum be small (`IsSmall`). Then for
each `N > 0` the datum has such a tower whose level is a multiple of `N` and whose constants are
bounded in a scale `ρ` with all terms at least `N`. -/
theorem CongruenceTower.IsSmall.exists_dvd_level {T : D.CongruenceTower} {σ s} (hT : T.IsSmall σ s)
    {N} (pos : 0 < N) :
    ∃ (ρ : GrowthScale) (T' : D.CongruenceTower) (t : ℕ), (∀ i, N ≤ ρ i) ∧ N ∣ T'.M ∧
      T'.IsSmall ρ t := by
  -- Take a scale that starts above `N`. The level of the tower is the factorial of a term.
  let ρ := GrowthScale.ackermann (N + 7) le_add_self
  have le (i) : N ≤ ρ i := (add_add_one_le_ack ..).trans' (by omega)
  obtain ⟨T', level, small⟩ :=
    (hT.isSmallWithSpecialBasePoint.mono ρ.strictMono.le_apply).exists_congruenceTower_isSmall
      ((GrowthScale.absorbs_ackermann _).of_ack_le le_add_self) T.isFaithful
      hT.isQuasiSplitAtAllPrimes
  exact ⟨ρ, T', _, le, (Nat.dvd_factorial pos (le _)).trans level.symm.dvd, small⟩

end HermitianDatum


