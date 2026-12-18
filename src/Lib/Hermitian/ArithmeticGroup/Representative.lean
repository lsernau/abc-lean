import Lib.Growth.Ackermann
import Lib.Hermitian.Thick.SiegelSet

/-!
# Effective reduction theory

This file bounds a fundamental set for an arithmetic group `Γ`
acting on a hermitian symmetric domain. Let the term `σ s` of a fast growing sequence `σ` (a
`GrowthScale` with `σ.Absorbs id`) bound the rank and the structure constants of the Lie algebra,
the norm of the base point and the index of `Γ` (`IsSmallQuotient`). *Small* means at most
`σ (s + c)`, with `c` absolute.

Every `Γ`-orbit meets the Siegel set of the standard basis with a small constant
(`siegelSetCovers`). Indeed, few Siegel sets meet all orbits, the constant changes by a
small factor inside one Siegel set, and few such steps exhaust a connected set with a small cover
(`IsPreconnected.subset_of_finite_cover`). `New.Shimura` and `New.Period` use these bounds.

Reference: Witte Morris, Introduction to arithmetic groups, 2015, Thm 4.7.10, 19.2.6; Mohammadi,
Salehi Golsefidy, Thilmany, Diameter of homogeneous spaces: an effective account, arXiv 1811.06253,
Thm 1.7; Grunewald, Segal, Some general algorithms I, 1980.
-/

open Matrix

/-- **Exhausting a connected set.** Let each point of a connected set `X` have a neighbourhood in
`X` that lies in one of finitely many sets `S i`. Let the sets `A j` increase, let `A 0` meet `X`,
and let `A (j + 1)` contain each `S i` that meets `A j`. Then `A j` contains `X` for `j` the number
of sets. -/
theorem IsPreconnected.subset_of_finite_cover {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {X : Set α} (connected : IsPreconnected X) {S : ι → Set α}
    (cover : ∀ z ∈ X, ∃ i, ∀ᶠ w in nhdsWithin z X, w ∈ S i) {A : ℕ → Set α} (mono : Monotone A)
    (step : ∀ {i j z}, z ∈ S i → z ∈ A j → S i ⊆ A (j + 1)) {x} (hx : x ∈ X) (start : x ∈ A 0) :
    X ⊆ A (Fintype.card ι) := by
  -- Each `S i` enters the chain at most once. So at some step `j` none enters.
  obtain ⟨j, le, pause⟩ : ∃ j ≤ Fintype.card ι, ∀ i, S i ⊆ A (j + 1) → S i ⊆ A j :=
    mono.exists_gap S
  -- Then `A j` holds all or nothing of each `S i`, so it is open and closed in `X`.
  have close (z) (hz : z ∈ X) : ∀ᶠ w in nhdsWithin z X, z ∈ A j ↔ w ∈ A j := by
    obtain ⟨i, near⟩ := cover z hz
    have here : z ∈ S i := near.self_of_nhdsWithin hz
    exact near.mono fun w there ↦
      ⟨fun h ↦ pause i (step here h) there, fun h ↦ pause i (step there h) here⟩
  intro y hy
  have same : x ∈ A j ↔ y ∈ A j :=
    connected.induction₂ _ close (fun _ _ _ _ _ _ ↦ .trans) (fun _ _ _ _ ↦ .symm) hx hy
  exact mono le (same.1 (mono j.zero_le start))

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {σ : GrowthScale}
    {s : ℕ}
  {Γ : Subgroup D.aut}

variable (D Γ) in
/-- One number `g` bounds all the data of the quotient of the domain by the arithmetic group `Γ`:
the rank and the structure constants of the Lie algebra, the norm of the base point, and the index
of `Γ` in the group of integral automorphisms. This is the standing hypothesis of effective
reduction theory. There `g = σ s` is a term of a sequence that grows at least exponentially in two
steps, and the bounds are terms `σ (s + c)` with `c` an absolute constant. -/
structure IsSmallQuotient [Γ.FiniteIndex] (g : ℕ) : Prop where
  /-- The rank, the structure constants and the norm of the base point are at most `g`. -/
  sizeLE : D.SizeLE g
  /-- The index of `Γ` in the group of integral automorphisms of the domain is at most `g`. -/
  index_le : Γ.index ≤ g

namespace IsSmallQuotient

variable [Γ.FiniteIndex]

theorem mono {g g' : ℕ} (hΓ : D.IsSmallQuotient Γ g) (le : g ≤ g') : D.IsSmallQuotient Γ g' :=
  ⟨hΓ.sizeLE.mono le, hΓ.index_le.trans le⟩

variable (hΓ : D.IsSmallQuotient Γ (σ s)) (hσ : σ.Absorbs id)
include hΓ hσ

/-- The rank is at most `σ.dim (s + 1)`, and the structure constants are at most `σ (s + 1)`. -/
theorem sizeIn : D.SizeIn σ (s + 1) := hΓ.sizeLE.toSizeLE.sizeIn_succ hσ

/-- The power `3 ^ n` of the rank is at most `σ.dim (s + 10)`, and the determinant of the Killing
form is at most `σ (s + 10)` in absolute value. -/
theorem discrLE : D.DiscrLE σ (s + 10) :=
  ⟨by small [hΓ.sizeLE.dim_le], by small [(hΓ.sizeIn hσ).natAbs_det_killing_le]⟩

/-- The whole domain, as a weakly special subdomain through any of its points, satisfies the bounds
`IsSmallSlice` at step `s + 10`. -/
theorem isSmallSlice (hy : y ∈ D.domain) : D.IsSmallSlice ⊤ y σ (s + 10) :=
  isSmallSlice_top (hΓ.discrLE hσ) hy

/-- **Reduction theory.** Let the term `σ s` of a scale with `σ.Absorbs id` bound the rank, the
structure constants, the base point and the index of the arithmetic group `Γ` (`IsSmallQuotient`).
Then every point of the domain has a `Γ`-translate in the Siegel set of the standard basis with
constant `σ (s + 100)`. This term exceeds `σ (s + 22) σ (s + 21) ^ σ (s + 90)`: the constant at the
base point times one factor for each of the Siegel sets that together meet all orbits. In the upper
half plane the Siegel set is like a union of regions `|Re z| ≤ C`, `Im z ≥ 1 / C` moved to the cusps
of small height. -/
theorem siegelSetCovers : D.SiegelSetCovers Γ (σ (s + 100)) := fun y hy ↦ by
  -- Let `S P` be the union of the translates of the Siegel set of `P`. Among few of these sets,
  -- one holds all points near a given one.
  have disc := hΓ.discrLE hσ
  have dim_le := disc.dim_le
  let S (P) := {z | ∃ γ ∈ Γ, γ • z ∈ D.siegelSet P (σ (s + 15))}
  obtain ⟨T, card_T : T.card ≤ σ (s + 90), classes⟩ :=
    exists_finset_mul_mem_of_mem_siegelSet (by small [hΓ.index_le]) disc
  have cover (z) (hz : z ∈ D.domain) : ∃ P : T, ∀ᶠ w in nhdsWithin z D.domain, w ∈ S P := by
    obtain ⟨P, near⟩ := exists_eventually_mem_siegelSet dim_le hz
    obtain ⟨γ, hγ, mem⟩ := classes P z (near.self_of_nhdsWithin hz)
    exact ⟨⟨_, mem⟩, near.mono fun _ hw => ⟨γ, hγ, (act_mem_siegelSet_iff γ).2 hw⟩⟩
  -- Let `A j` be the union of the translates of the Siegel set of `1` with constant
  -- `σ (s + 22) b ^ j`. The base point lies in `A 0`, and passing to another point of `S P` costs a
  -- factor `b`.
  let b : ℝ := σ (s + 21)
  let A (j : ℕ) := {z | ∃ γ ∈ Γ, γ • z ∈ D.siegelSet 1 (σ (s + 22) * b ^ j)}
  have base : D.base ∈ A 0 := ⟨1, one_mem _, by
    simpa using domainNormLE_subset_siegelSet_one (hΓ.sizeIn hσ)
      ⟨base_mem_domain, by small [hΓ.sizeLE.norm_base_le]⟩⟩
  have one_le : 1 ≤ b := σ.one_le_cast _
  have mono : Monotone A := fun j k le z ⟨γ, hγ, reduced⟩ ↦
    ⟨γ, hγ, siegelSet_mono (by gcongr) reduced⟩
  have step {P j x} : x ∈ S P → x ∈ A j → S P ⊆ A (j + 1) := by
    rintro ⟨α, hα, hx⟩ ⟨γ, hγ, reduced⟩ z ⟨β, hβ, hz⟩
    -- The points `γ x` and `γ α⁻¹ β z` lie in the Siegel set of `γ α⁻¹ P`.
    rw [← act_mem_siegelSet_iff (γ * α⁻¹), ← mul_smul] at hx hz
    rw [inv_mul_cancel_right] at hx
    refine ⟨_, mul_mem (mul_mem hγ (inv_mem hα)) hβ, ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact mem_siegelSet_mul (by small) hx hz reduced (by positivity)
  -- The domain is connected, so few steps exhaust it.
  obtain ⟨γ, hγ, reduced⟩ : y ∈ A (σ (s + 90)) := mono (by simpa) <|
    isPreconnected_connectedComponentIn.subset_of_finite_cover cover mono step
      base_mem_domain base hy
  exact ⟨γ, hγ, siegelSet_mono (by small [b]) reduced⟩

/-- A thick point, at which every nonzero integer vector has squared Hodge norm at least
`1 / σ (s + 100)`, has a `Γ`-translate of norm at most `σ (s + 140)`. -/
theorem exists_act_mem_domainNormLE_of_isThick (hy : D.IsThick (σ (s + 100)) y) :
    ∃ γ ∈ Γ, γ • y ∈ D.domainNormLE (σ (s + 140)) := by
  obtain ⟨γ, hγ, reduced⟩ := hΓ.siegelSetCovers hσ hy.mem
  obtain ⟨mem, le⟩ := (hy.act_of_mem_aut γ).mem_domainNormLE_of_mem_siegelSet_one reduced
    ((hΓ.sizeIn hσ).mono (by omega)).rank_le
  exact ⟨γ, hγ, mem, by small⟩

/-- If nonzero integer vectors have squared Hodge norm at least `1 / σ (s + 40)` at `x`, and the
Hodge norms at `y` and at `x` agree up to `κ`, then `y` has a `Γ`-translate of norm at most
`σ (s + 200) κ`. -/
theorem exists_norm_act_le {x κ} (thick : D.IsThick (σ (s + 40)) x)
    (near : D.HodgeNormsComparable κ x y) : ∃ γ ∈ Γ, ‖γ • y‖ ≤ σ (s + 200) * κ := by
  obtain ⟨γ, hγ, -, x_le⟩ := hΓ.exists_act_mem_domainNormLE_of_isThick hσ (thick.mono (by small))
  refine ⟨γ, hγ, ?_⟩
  calc ‖γ • y‖ ≤ σ (s + 10) * (1 + ‖γ • x‖) * κ :=
        (near.mulVec (isRealAut_coe γ)).norm_right_le_mul_one_add_norm_left (hΓ.sizeIn hσ)
    _ ≤ σ (s + 200) * κ := mul_le_mul_of_nonneg_right (by small) near.pos.le

end IsSmallQuotient

/-! ### All arithmetic quotients are small -/

variable (Γ) [Γ.FiniteIndex]

/-- Every arithmetic quotient is small: the late terms of any scale `σ` bound the datum and the
index of `Γ` (`IsSmallQuotient`). -/
theorem eventually_isSmallQuotient (σ : GrowthScale) :
    ∀ᶠ s in .atTop, D.IsSmallQuotient Γ (σ s) := by
  filter_upwards [D.eventually_sizeLE σ, σ.eventually_le ‖D.base‖, σ.eventually_le Γ.index]
    with s size base index_le
  exact ⟨⟨size.mono (σ.dim_le_size s), base⟩, mod_cast index_le⟩

/-- The translates of a large Siegel set cover the domain. -/
theorem eventually_siegelSetCovers (σ : GrowthScale) :
    ∀ᶠ s in .atTop, D.SiegelSetCovers Γ (σ s) := by
  obtain ⟨r, small⟩ := (eventually_isSmallQuotient Γ Size.𝒮).exists
  exact (σ.strictMono.tendsto_atTop.eventually_ge_atTop _).mono
    fun _ ↦ (small.siegelSetCovers Size.absorbs_id).mono

/-- The rank and the determinant of the Killing form are small at some step of some scale. -/
theorem exists_discrLE (D : HermitianDatum n) : ∃ (τ : GrowthScale) (s : ℕ), D.DiscrLE τ s :=
  ⟨.slowest, (D.eventually_discrLE _).exists⟩

end HermitianDatum

