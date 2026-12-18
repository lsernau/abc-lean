import Lib.NumberField.Galois.Complex
import Lib.Hermitian.PeriodPoint
import Lib.Hermitian.Model.Basic
import Lib.Hermitian.Adele.ProfiniteMatrix

/-!
# Galois conjugates of points: markings and fields of definition

This file derives the basic rules for the action of `Aut ℂ` on the points of an arithmetic quotient
`Γ \ X` and of its congruence covers. A tower `T` is a projective model of `Γ \ X` (the lowest
model), defined over `ℚ(ζ)`, together with such an action. The relation `T.Marking σ y y' u` says
that `σ` carries the point `y` of `X` to `y'` and moves the level structures by the automorphism `u`
of `𝔤 ⊗ ℤ̂`, called a marking. Markings lie in `T.K`, a principal congruence subgroup of
`Aut (𝔤 ⊗ ℤ̂)` that contains `Γ` (`markingOfΓ`).

Markings have inverses (`marking_symm`). For given `σ` and `y`, any two pairs `(y', u)` differ by an
element of `Γ` (`exists_eq_act_of_marking`), because the model separates the orbits of `Γ`. An
automorphism that fixes a field of definition of `y` has a marking from `y` to itself
(`IsDefinedOver.exists_marking`). A point with at most `N` conjugates over a number field `k` that
contains `ζ` is defined over an extension of `k` of degree at most `N`
(`exists_isDefinedOver_of_encard_le`). These rules are used for the action of markings on rational
subspaces (`Lib.Hermitian.Adele.Marking`), for congruence covers and for the degrees of
isolated points (`New.Shimura.GaloisOrbit.Descent`).
-/

open Matrix

namespace HermitianDatum.CongruenceTower

variable {n N : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {u u' : T.K} {y y' : Fin n → ℝ}
  {σ : ℂ ≃+* ℂ}

/-! ### Markings and the arithmetic group -/

/-- The closure of a set consists of the markings that are congruent to one of its members modulo
every level. -/
theorem mem_closure_iff {A : Set T.K} :
    u ∈ closure A ↔ ∀ N : ℕ+, ∃ v ∈ A, (u : T.K ⧸ T.K.level N) = v := by
  simp only [closure_subtype, FiniteAdele.mem_closure_iff, Set.exists_mem_image, QuotientGroup.eq]
  exact Subtype.forall'

variable (T) in
/-- The inclusion of the arithmetic group `Γ` in the group of markings. -/
noncomputable def markingOfΓ : T.Γ →* T.K :=
  ((GeneralLinearGroup.map (Int.castRingHom FiniteAdele)).comp
    (D.aut.subtype.comp T.Γ.subtype)).codRestrict _ fun γ ↦ ⟨γ.1.2.1.map _,
      FiniteAdele.map_intCast_mem_congruenceSubgroup_iff.2 (T.le_congruenceSubgroup_M γ.2)⟩

theorem coe_markingOfΓ (γ : T.Γ) : (T.markingOfΓ γ).1.1 = γ.1.1.1.map (↑) := rfl

/-- An element of `Γ` has level `N` if and only if it has level `N` as a marking. -/
theorem markingOfΓ_mem_level [NeZero N] {γ : T.Γ} :
    T.markingOfΓ γ ∈ T.K.level N ↔ γ.1 ∈ D.congruenceSubgroup N :=
  FiniteAdele.map_intCast_mem_congruenceSubgroup_iff

/-- An element `γ` of `Γ` is a marking from `y` to `γ y` for the identity of `ℂ`. -/
theorem marking_refl_act (hy : y ∈ D.domain) (γ : T.Γ) :
    T.Marking 1 y (γ.1 • y) (T.markingOfΓ γ) :=
  T.marking_refl y hy γ γ.2 _ rfl

/-- If `u` is a marking of `σ` from `y` to `y'`, then `γ u` is one from `y` to `γ y'`. -/
theorem marking_act_right (marking : T.Marking σ y y' u) (γ : T.Γ) :
    T.Marking σ y (γ.1 • y') (T.markingOfΓ γ * u) :=
  T.marking_trans marking (marking_refl_act (T.mem_of_marking marking).2 γ)

/-- If `σ` fixes `ζ` and takes the image of `y` in the lowest model to that of `y'`, then it has a
marking from `y` to `y'`. -/
theorem exists_marking_of_proportional (hσ : σ T.ζ = T.ζ) (hy : y ∈ D.domain) (hy' : y' ∈ D.domain)
    (same : Proportional (σ ∘ T.θ y) (T.θ y')) : ∃ u, T.Marking σ y y' u := by
  -- There is a marking to some `x`, which has the same image as `y'`.
  obtain ⟨x, u, marking⟩ := T.exists_marking σ hσ y hy
  obtain ⟨γ, hγ, rfl⟩ := (T.proportional_iff x (T.mem_of_marking marking).2 y' hy').1
    ((T.proportional_of_marking marking).symm.trans same)
  exact ⟨_, marking_act_right marking ⟨γ, hγ⟩⟩

variable (T) in
/-- The inverse automorphism carries `y'` back to `y`, with the inverse marking. -/
theorem marking_symm (marking : T.Marking σ y y' u) : T.Marking σ⁻¹ y' y u⁻¹ := by
  -- It has some marking `v` from `y'` to `y`, and `v u` is a marking of the identity.
  obtain ⟨hy, hy'⟩ := T.mem_of_marking marking
  have same : Proportional (σ.symm ∘ T.θ y') (T.θ y) := by
    simpa [Function.comp_def] using ((T.proportional_of_marking marking).map σ.symm).symm
  obtain ⟨v, back : T.Marking σ⁻¹ y' y v⟩ := exists_marking_of_proportional
    (σ.symm_apply_eq.2 (T.map_ζ_of_marking marking).symm) hy' hy same
  have inverse : v * u = 1 := T.eq_one_of_marking (by simpa using T.marking_trans marking back)
  rwa [eq_inv_of_mul_eq_one_left inverse] at back

/-- If `u` is a marking of `σ` from `y` to `y'`, then `u γ⁻¹` is one from `γ y` to `y'`. -/
theorem marking_act_left (marking : T.Marking σ y y' u) (γ : T.Γ) :
    T.Marking σ (γ.1 • y) y' (u * (T.markingOfΓ γ)⁻¹) :=
  T.marking_trans (T.marking_symm (marking_refl_act (T.mem_of_marking marking).1 γ)) marking

/-- If `u` is the marking of `σ` from `y` to `y`, then `u ^ m` is that of `σ ^ m`. -/
theorem marking_pow (hu : T.Marking σ y y u) (m : ℕ) :
    T.Marking (σ ^ m) y y (u ^ m) := by
  induction m with
  | zero => simpa using T.marking_refl_act (T.mem_of_marking hu).1 1
  | succ m ih => simpa only [pow_succ] using T.marking_trans hu ih

/-- An automorphism has at most one marking from `y` to `y'`. -/
theorem eq_of_marking (marking : T.Marking σ y y' u) (marking' : T.Marking σ y y' u') : u = u' :=
  mul_inv_eq_one.1 <| T.eq_one_of_marking <| by
    simpa using T.marking_trans (T.marking_symm marking') marking

/-- If `σ` carries `y` to `y'` with the marking `u`, and to `y''` with the marking `u'`, then
`y'' = γ y'` and `u' = γ u` for some `γ` in `Γ`. -/
theorem exists_eq_act_of_marking {y'' : Fin n → ℝ} (marking : T.Marking σ y y' u)
    (marking' : T.Marking σ y y'' u') : ∃ γ : T.Γ, y'' = γ.1 • y' ∧ u' = T.markingOfΓ γ * u := by
  obtain ⟨γ, hγ, rfl⟩ := (T.proportional_iff _ (T.mem_of_marking marking).2 _
    (T.mem_of_marking marking').2).1
      ((T.proportional_of_marking marking).symm.trans (T.proportional_of_marking marking'))
  exact ⟨⟨γ, hγ⟩, rfl, eq_of_marking marking' (marking_act_right marking ⟨γ, hγ⟩)⟩

/-! ### Components -/

variable (T) in
/-- The `l`-component of a marking, as an invertible matrix over `ℚ_l`. -/
noncomputable def padic (l : ℕ) [Fact l.Prime] : T.K →* GL (Fin n) ℚ_[l] :=
  (FiniteAdele.localPart l).comp (Subgroup.subtype _)

/-! ### Fields of definition -/

variable {k : IntermediateField ℚ ℂ}

/-- If a point is defined over `k`, so are its translates under `Γ`. -/
theorem IsDefinedOver.act (hy : T.IsDefinedOver k y) (γ : T.Γ) :
    T.IsDefinedOver k (γ.1 • y) where
  __ := hy
  mem := act_mem_domain γ.1 hy.mem
  hasRatiosIn := hy.hasRatiosIn.of_proportional (f := id)
    (T.proportional_of_marking (marking_refl_act hy.mem γ)).symm

theorem IsDefinedOver.mono (hy : T.IsDefinedOver k y) {k' : IntermediateField ℚ ℂ} (le : k ≤ k')
    [FiniteDimensional ℚ k'] : T.IsDefinedOver k' y where
  mem := hy.mem
  finiteDimensional := inferInstance
  ζ_mem := le hy.ζ_mem
  hasRatiosIn := hy.hasRatiosIn.mono le

/-- If `y` is defined over `k`, every automorphism of `ℂ` over `k` has a marking from `y` to `y`. -/
theorem IsDefinedOver.exists_marking (hy : T.IsDefinedOver k y)
    (fixes : σ ∈ fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ)) : ∃ u, T.Marking σ y y u :=
  have same : Proportional (T.θ y) (σ ∘ T.θ y) := hy.hasRatiosIn.proportional_comp fixes
  exists_marking_of_proportional (fixes ⟨_, hy.ζ_mem⟩) hy.mem hy.mem same.symm

open Module in
/-- Let `k` be a number field that contains `ζ`, and let `𝔉` meet every orbit of `Γ`. Suppose that
all conjugates of `y` over `k` have the property `P`, and that at most `N` points of `𝔉` have it.
Then `y` is defined over an extension of `k` of degree at most `N`. -/
theorem exists_isDefinedOver_of_encard_le [FiniteDimensional ℚ k] (hζ : T.ζ ∈ k) (hy : y ∈ D.domain)
    {𝔉 : Set (Fin n → ℝ)} (meets : ∀ x ∈ D.domain, ∃ γ ∈ T.Γ, γ • x ∈ 𝔉)
    {P : (Fin n → ℝ) → Prop} {N : ℕ} (few : {x ∈ 𝔉 | P x}.encard ≤ N)
    (conjugates : ∀ σ ∈ fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ), ∀ x u, T.Marking σ y x u → P x) :
    ∃ k₁ ≥ k, T.IsDefinedOver k₁ y ∧ finrank ℚ k₁ ≤ N * finrank ℚ k := by
  -- Each conjugate over `k` of the image of `y` is the image of a point of `𝔉` that satisfies `P`.
  have among (σ : Gal(ℂ/k)) : ℂ ∙ (σ ∘ T.θ y) ∈ (ℂ ∙ T.θ ·) '' {x ∈ 𝔉 | P x} := by
    obtain ⟨x, u, marking⟩ := T.exists_marking σ (σ.commutes ⟨_, hζ⟩) y hy
    obtain ⟨γ, hγ, mem⟩ := meets x (T.mem_of_marking marking).2
    have moved := marking_act_right marking ⟨γ, hγ⟩
    exact ⟨_, ⟨mem, conjugates σ σ.commutes _ _ moved⟩,
      (proportional_iff_span_eq.1 (T.proportional_of_marking moved)).symm⟩
  obtain ⟨E, _, degree_le, ratios⟩ :=
    exists_hasRatiosIn_of_encard_le ((Set.encard_image_le ..).trans few) among
  have le : k ≤ E.restrictScalars ℚ := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  refine ⟨_, le, ⟨hy, .trans ℚ k E, le hζ, ratios⟩, ?_⟩
  calc finrank ℚ E = finrank ℚ k * finrank k E := (finrank_mul_finrank ℚ k E).symm
    _ ≤ N * finrank ℚ k := by grw [degree_le, mul_comm]

end HermitianDatum.CongruenceTower
