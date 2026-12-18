import Lib.Hermitian.ArithmeticGroup.BorelDensity
import Lib.Hermitian.Slice.Commutant
import New.Period.Translates.SliceIsogeny.SliceCount
import New.Period.Translates.SliceIsogeny.Hypersurfaces

/-!
# The least slice through a share of points

This file proves the zero estimate that carries vanishing from many Hecke translates of a point to a
whole subdomain, in the determinant method for the two translates lemma (`SliceIsogeny.Main`). A
*slice* is a weakly special subdomain `𝔛 ∩ (p + V_ℝ)` of the hermitian domain `𝔛` of the Lie algebra
`D`, for a rational subalgebra `V` that `p` normalises. A *share* `1 / ρ` of a finite set is a
subset with at least that proportion of its elements (`IsShare`). A slice through finitely many
points is *least*, for a fixed `ρ`, if it lies in each slice through a share `1 / ρ` of them.

Some share `1 / ρ ^ dim V` of a finite set of points on the slice of `V` has a least slice
(`IsNormalisedSubalgebra.exists_isLeastSlice`). Let the points be Hecke translates of denominator
`d` of one point, in one Siegel set. Let a form of any level and weight `l` have zeros of order
`l + 1` on the orbits, under a congruence subgroup, of a share `1 / K` of them. If `ρ` is a large
enough polynomial in `K`, `log d` and the other data, the form vanishes on the least slice
(`IsLeastSlice.forcesVanishing`). Otherwise `SliceIsogeny.Hypersurfaces` gives a hypersurface of
bounded degree through these points but not through the slice. `SliceCount` puts a smaller share,
still at least `1 / ρ`, on a slice inside the hypersurface, and that slice contains the least one.
-/

open Khovanskii Matrix Matrix.GeneralLinearGroup Module Set Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {ι : Type} {ω : ι → Fin n → ℝ} {I I' : Finset ι}
  {V : Submodule ℚ (Fin n → ℚ)} {p : Fin n → ℝ} {ρ : ℕ}

variable (D ω I V p ρ) in
/-- The slice `𝔛 ∩ (p + V_ℝ)`, which spans `V` (`IsSliceDirection`), is a *least slice* of the
points `ω i`, `i ∈ I`: it contains them, and it lies in every slice that contains at least the
proportion `1 / ρ` of them. It is a weakly special closure of the points that does not shrink when
most of them are dropped.

For example, the diagonal of `ℍ × ℍ` is a least slice of any set of more than `ρ` distinct points on
it. If a few points off the diagonal are added, so that it still holds the proportion `1 / ρ`, there
is no least slice until these are discarded again. -/
structure IsLeastSlice : Prop extends D.IsSliceDirection V p where
  /-- All points lie on the slice. -/
  mem_slice : ∀ i ∈ I, ω i ∈ D.slice V p
  /-- The slice lies in each slice through a share of the points. -/
  slice_subset : ∀ I', IsShare ρ I' I → ∀ U q, D.IsNormalisedSubalgebra U q →
    (∀ i ∈ I', ω i ∈ D.slice U q) → D.slice V p ⊆ D.slice U q

/-- **Existence of a least slice.** If finitely many points lie on the slice of `V`, then at least
the proportion `1 / ρ ^ dim V` of them has a least slice for `ρ` (`IsLeastSlice`): a slice through
them that lies in each slice through a share `1 / ρ` of them. -/
theorem IsNormalisedSubalgebra.exists_isLeastSlice (hV : D.IsNormalisedSubalgebra V p)
    (on_V : ∀ i ∈ I, ω i ∈ D.slice V p) (nonempty : I.Nonempty) (pos : 0 < ρ) :
    ∃ I' V' p', IsShare (ρ ^ finrank ℚ V) I' I ∧ D.IsLeastSlice ω I' V' p' ρ := by
  -- Descend on `V`: either its slice is least, or a share lies on the slice of a smaller algebra.
  induction V using WellFoundedLT.induction generalizing I p with | _ V ih => ?_
  by_cases! least : ∀ I', IsShare ρ I' I → ∀ U q, D.IsNormalisedSubalgebra U q →
      (∀ i ∈ I', ω i ∈ D.slice U q) → D.slice V p ⊆ D.slice U q
  · -- The slice of `V` is least. Its direction has the same slice.
    rw [← slice_rationalDirection_slice hV.mem] at on_V least
    exact ⟨I, _, p, ⟨subset_rfl, Nat.le_mul_of_pos_left _ (pow_pos pos _)⟩,
      hV.isSliceDirection, on_V, least⟩
  -- The slice of some `U` holds a share `1 / ρ` but not the slice of `V`. Both slices pass through
  -- some `ω i`, so `V ⊓ U` is smaller than `V`, and its slice holds the share.
  obtain ⟨I', share, U, q, hU, on_U, not_subset⟩ := least
  obtain ⟨i, hi⟩ := share.nonempty nonempty
  have at_V : ω i ∈ D.slice V p := on_V i (share.subset hi)
  have at_U : ω i ∈ D.slice U q := on_U i hi
  rw [← slice_eq_of_mem at_V] at on_V not_subset
  rw [← slice_eq_of_mem at_U] at on_U not_subset
  have lt : V ⊓ U < V := inf_lt_left.2 fun le ↦ not_subset (slice_mono le)
  have on_inf (j) (hj : j ∈ I') : ω j ∈ D.slice (V ⊓ U) (ω i) := by
    refine ⟨(on_U j hj).1, piBaseChange_inf.ge ?_⟩
    exact ⟨(on_V j (share.subset hj)).2, (on_U j hj).2⟩
  obtain ⟨I'', V', p', share', least⟩ :=
    ih _ lt ((hV.of_mem_slice at_V).inf (hU.of_mem_slice at_U)) on_inf ⟨i, hi⟩
  refine ⟨I'', V', p', (share'.trans share).mono ?_, least⟩
  rw [← pow_succ']
  exact pow_le_pow_right₀ pos (finrank_lt_finrank_of_lt lt)

/-- **Zero estimate for Hecke translates.** Let the points `α i y`, for rational automorphisms `α i`
of one denominator `d ≤ 2 ^ σ s`, lie in the Siegel set of one basis `P` and have the least slice
`W = 𝔛 ∩ (p + V_ℝ)` for `ρ = σ (s + 5000)` (`IsLeastSlice`). Let `I'` be a nonempty share `1 / σ s`
of them. Then a form of weight `l`, for any arithmetic group, that vanishes to order `l + 1` on the
`Γ(M)`-orbits of the points of `I'` vanishes on `W`; this is `ForcesVanishing` with the slope `1`.

Here `σ s` also bounds the discriminant, the constant of the Siegel set and the level `M`, and the
exponents `σ.dim` grow exponentially at each step (`hσ`). Read `ρ` as a polynomial in `σ s`
(`GrowthScale`). It is larger than `σ s` because the proof passes to a smaller share of `I'`; the
offset 5000 is not sharp. -/
theorem IsLeastSlice.forcesVanishing {σ : GrowthScale} {s M : ℕ} {y : Fin n → ℝ} {P}
    {α : ι → GL (Fin n) ℚ} (least : D.IsLeastSlice (fun i ↦ α i • y) I V p (σ (s + 5000)))
    (hσ : σ.DimAbsorbs (2 ^ ·)) (disc : D.DiscrLE σ s)
    {d} (d_le : d ≤ 2 ^ σ s) (hecke : ∀ i, D.IsHecke d (α i))
    (reduced : ∀ i ∈ I, α i • y ∈ D.siegelSet P (σ s)) (share : IsShare (σ s) I' I)
    (nonempty : I'.Nonempty) (hM : M ∈ Ioc 0 (σ s)) : D.ForcesVanishing 1
      (Zariski.orbit (D.congruenceSubgroup M) ((fun i ↦ α i • y) '' I')) (D.slice V p) := by
  -- Embed the quotient by some `Γ ≤ Γ(M)` by `r` forms `θ`. The offsets add up the costs of the
  -- steps: the embedding has the size `σ (s + 1100)`; the hypersurface adds 200, the count 706.
  set ω := fun i ↦ α i • y
  obtain ⟨Γ, Γ_le : Γ ≤ D.congruenceSubgroup M, w, r, θ,
      hθ : D.IsEmbeddingOfSizeLE Γ w (σ (s + 1100)) θ⟩ :=
    exists_isEmbeddingOfSizeLE_congruenceSubgroup disc hM
  have inside : ω '' I' ⊆ D.slice V p :=
    forall_mem_image.2 fun i hi ↦ least.mem_slice i (share.subset hi)
  -- It is enough to use the zeros on the smaller orbits under `Γ`.
  suffices D.ForcesVanishing 1 (Zariski.orbit Γ (ω '' I')) (D.slice V p) from
    this.mono (smul_subset_smul_right Γ_le) subset_rfl
  -- It suffices that a hypersurface `Q = 0` of degree `σ (s + 1300)` through these points (`zero`)
  -- contains each point `q` of the slice.
  refine least.forcesVanishing_of_hypersurfaces (d := σ (s + 1300)) (disc.mono le_self_add)
    inside hθ (fun Q hQ (zero : ∀ x ∈ ω '' I', Q.eval (θ x) = 0) q hq ↦ ?_) (by simp)
  show Q.eval (θ q) = 0
  -- Let `R` be the model of the quotient given by `θ`, and `B` the hypersurface in it.
  have := hθ.finiteIndex
  let R := hθ.generatesFormsLocally.toModel
  let B := R.toQuasiProjectiveModel.zeroSet {Q}
  have cut : R.toQuasiProjectiveModel.IsCutOut univ (σ (s + 1300)) B :=
    ⟨{Q}, by simpa using ⟨hQ.totalDegree_le, by simp⟩, rfl⟩
  have mem_B {x} : x ∈ B ↔ x ∈ D.domain ∧ Q.eval (θ x) = 0 :=
    QuasiProjectiveModel.mem_zeroSet_singleton hQ
  have through : ω '' I' ⊆ B := fun x hx ↦ mem_B.2 ⟨(inside hx).1, zero x hx⟩
  -- By the count, a share `I₂` of them lies on a slice inside the hypersurface `B`.
  have raise : σ s ≤ σ (s + 1300) := σ.mono le_self_add
  have index : R.Γ.index ≤ σ (s + 1300) := hθ.index_le.trans (by small)
  have growth (j) : (θ · j) ∈ D.growthLE (σ (s + 1300)) :=
    growthLE_mono
      (by small [hθ.weight_le, disc.dim_le])
      (automorphicForms_le_growthLE _ (hθ.mem_automorphicForms j))
  have mem (i) (hi : i ∈ I') : ω i ∈ B ∩ D.siegelSet P (σ (s + 1300)) :=
    ⟨through ⟨i, hi, rfl⟩, siegelSet_mono (mod_cast raise) (reduced i (share.subset hi))⟩
  obtain ⟨I₂, share₂, U, p', hU, subset, on⟩ : ∃ I₂, IsShare (σ (s + 1300 + 706)) I₂ I' ∧
      ∃ U p', D.IsNormalisedSubalgebra U p' ∧ D.slice U p' ⊆ B ∧ ∀ i ∈ I₂, ω i ∈ D.slice U p' :=
    R.exists_isShare_mem_slice hσ (disc.mono le_self_add) index growth cut nonempty
      (by grw [d_le, raise]) hecke mem
  -- That slice contains the least slice, and so `q`.
  have total : IsShare (σ (s + 5000)) I₂ I := (share₂.trans share).mono (by small)
  have at_q : q ∈ B := subset (least.slice_subset I₂ total U p' hU on hq)
  exact (mem_B.1 at_q).2

end HermitianDatum
