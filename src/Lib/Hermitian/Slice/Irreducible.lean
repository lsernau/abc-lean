import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.BoundedDomain.Holomorphic
import Lib.Optimal.Projective.Analytic
import Lib.Optimal.Projective.Locus
import Lib.Hermitian.Model.Closed
import Lib.Hermitian.Datum.Image
import Lib.Optimal.Projective.Dimension
import Lib.Elimination.Ideal.ProjectiveNullstellensatz
import Lib.Complex.Variety.ZeroLocus
import Lib.Hermitian.Model.Image
import Lib.Hermitian.PeriodMap.Pullback
import Lib.Hermitian.PeriodMap.HodgeMetric
import Lib.Hermitian.SymmetricSpace.Geodesic
import Lib.Complex.Variety.EtaleModelExistence

/-!
# Analytically irreducible subsets of the domain

This file provides generic points for subsets of the hermitian symmetric domain of a datum `D`. A
set is analytic (`PeriodDomain.IsAnalytic`) if, within the domain, it is the common zero set of
holomorphic functions on the whole domain. A set `B` is analytically irreducible if, given countably
many analytic sets, some point of `B` lies only on those that contain `B`. By Baire's theorem this
holds for the image of a Baire space on which the identity theorem holds
(`isAnalyticallyIrreducible_range`). A slice, the weakly special subdomain defined by a rational
subalgebra and a point that normalises it, is both analytic
(`IsNormalisedSubalgebra.isAnalytic_slice`) and analytically irreducible
(`IsNormalisedSubalgebra.isAnalyticallyIrreducible_slice`). So an analytically irreducible set
inside the union of the translates of a slice by a group of integral automorphisms lies in one of
them. Generic points are used for the branches of subvarieties and for Galois conjugates of slices.
-/

open Matrix MvPolynomial Set Filter Topology

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}
  {B : Set (Fin n → ℝ)}

/-- The slice of a subalgebra normalised by `y` is analytic. -/
theorem IsNormalisedSubalgebra.isAnalytic_slice (hU : D.IsNormalisedSubalgebra U y) :
    D.periodDomain.IsAnalytic (D.slice U y) :=
  slice_periodDomain ▸ (isNormalisedSubalgebra_periodDomain_iff.2 hU).isAnalytic_slice

variable (D) in
/-- A subset `B` of the domain is analytically irreducible if it has generic points: given countably
many analytic sets, some point of `B` lies only on those that contain `B`. A connected complex
submanifold is an example. -/
structure IsAnalyticallyIrreducible (B : Set (Fin n → ℝ)) : Prop where
  subset_domain : B ⊆ D.domain
  /-- Among countably many analytic sets, some point of `B` lies only on those containing `B`. -/
  exists_generic : ∀ {ι : Type} [Countable ι] {Z : ι → Set (Fin n → ℝ)},
    (∀ i, D.periodDomain.IsAnalytic (Z i)) → ∃ b ∈ B, ∀ i, b ∈ Z i → B ⊆ Z i

/-- Let `f` be a continuous map from a nonempty Baire space to the domain. Suppose that for every
holomorphic `g` the function `g ∘ f` vanishes everywhere once it vanishes near one point. Then the
image of `f` is analytically irreducible. -/
theorem isAnalyticallyIrreducible_range {Y : Type} [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y]
    {f : Y → Fin n → ℝ} (hf : Continuous f) (mem : ∀ p, f p ∈ D.domain)
    (identity : ∀ g, D.IsHolomorphic g → ∀ p, (∀ᶠ q in 𝓝 p, g (f q) = 0) → ∀ q, g (f q) = 0) :
    D.IsAnalyticallyIrreducible (range f) where
  subset_domain := range_subset_iff.2 mem
  exists_generic {_ _ Z} analytic := by
    -- Otherwise the sets `Z i` that do not contain the image cover it. Their preimages `F i` are
    -- closed, as common zeros of the equations `g i j ∘ f`.
    by_contra! covered
    choose _ g (hg : ∀ i j, D.IsHolomorphic (g i j)) mem_iff using analytic
    let F (i : {i // ¬range f ⊆ Z i}) := ⋂ j, {p | g i j (f p) = 0}
    have closed (i) : IsClosed (F i) := isClosed_iInter fun j ↦
      isClosed_eq ((hg i j).continuousOn.comp_continuous hf mem) continuous_const
    have cover : ⋃ i, F i = univ := eq_univ_of_forall fun p ↦
      have ⟨i, hi, misses⟩ := covered _ (mem_range_self p)
      mem_iUnion.2 ⟨⟨i, misses⟩, mem_iInter.2 ((mem_iff _ _ (mem p)).1 hi)⟩
    -- By Baire's theorem the equations of some `Z i` vanish near a point, so everywhere.
    obtain ⟨i, p, hp⟩ := nonempty_interior_of_iUnion_of_closed closed cover
    refine i.2 (range_subset_iff.2 fun q ↦ (mem_iff _ _ (mem q)).2 fun j ↦ ?_)
    exact identity _ (hg i j) p
      (mem_of_superset (mem_interior_iff_mem_nhds.1 hp) (iInter_subset _ j)) q

/-- The slice of a subalgebra normalised by `y` is analytically irreducible. -/
theorem IsNormalisedSubalgebra.isAnalyticallyIrreducible_slice (hU : D.IsNormalisedSubalgebra U y) :
    D.IsAnalyticallyIrreducible (D.slice U y) := by
  -- The slice is complete, and the identity theorem holds in its chart.
  have : CompleteSpace (D.slice U y) := isClosed_slice.completeSpace_coe
  have : Nonempty (D.slice U y) := ⟨⟨y, self_mem_slice hU.mem⟩⟩
  obtain ⟨c⟩ := hU.nonempty_sliceChart
  rw [← Subtype.range_coe (s := D.slice U y)]
  exact isAnalyticallyIrreducible_range continuous_subtype_val (·.2.1) fun g hg p zero q =>
    c.eqOn_zero (hg.mono (sep_subset ..)) p.2
      ((eventually_nhds_subtype_iff _ p (g · = 0)).1 zero) q.2

/-- An analytically irreducible set that lies in the union of the translates of a slice by a group
`Γ` of integral automorphisms lies in one of these translates. -/
theorem IsAnalyticallyIrreducible.exists_subset_slice (hB : D.IsAnalyticallyIrreducible B)
    (hU : D.IsNormalisedSubalgebra U y) {Γ : Subgroup D.aut}
    (subset : B ⊆ Zariski.orbit Γ (D.slice U y)) :
    ∃ γ : Γ, B ⊆ D.slice (γ.1 • U) (γ.1 • y) :=
  have ⟨_, hb, generic⟩ :=
    hB.exists_generic fun γ : Γ => (hU.smul γ.1).isAnalytic_slice
  have ⟨γ, hγ, mem⟩ := subset hb
  ⟨⟨γ, hγ⟩, generic _ ((slice_smul γ).ge mem)⟩

end HermitianDatum
