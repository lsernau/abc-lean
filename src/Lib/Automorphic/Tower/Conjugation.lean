import Lib.Automorphic.Tower.Monodromy
import Lib.Automorphic.Tower.Hecke
import Lib.Hermitian.Adele.Correspondence

/-!
# Conjugating the tower by an automorphism of `ℂ`

This file lifts an automorphism `τ` of `ℂ` to the ring `R` of cusp forms over `ℚ̄` of all levels and
constants (`formRing`). Let forms `θ` embed the quotient of level `M` of the domain `X`, with
`3 ∣ M` (`IsPrincipal`), let `𝒜` be the closure in `G(𝔸_f)` of `G(ℚ)`, which here means the rational
automorphisms of the Lie algebra that preserve `X` (`rationalGroup`), and `K ≤ 𝒜` the subgroup of
level `M`. Let the datum be faithful, with such embeddings at all levels divisible by `3`, and let
each factor of the level be detected by some denominator (`HasPrincipalModels`, `DetectsLevel`). Let
`τ` carry a generic point, with its Hecke translates of a denominator `N` that detects the factor
`2` of the level, to another. Then `τ` has a marking: an automorphism `κ` of `R` with
`(κ F)(x) = τ (F(y))` up to scale, which permutes the translates of `θ` by `𝒜` as an adelic matrix
`u ≡ 1` modulo `M` does (`exists_isMarking`). This is a case of the theorem of Borovoi and Milne on
conjugates of Shimura varieties, in which the datum is not twisted and the behaviour on a few Hecke
translates is assumed.

Let `χ = τ ∘ ev_y` and `ξ = ev_x` embed `R` in `ℂ` and agree on `θ`. Write `a ~ a'`, for
`a, a' ∈ 𝒜`, if `ρ χ = χ a` and `ρ ξ = ξ a'` for one automorphism `ρ` of `ℂ` (`jointTranslations`).
The relation keeps `K` and reaches the elements of denominator `N`, so at the prime `2` it is a
conjugation (`Lib.Hermitian.Adele.Correspondence`). Hence if `σ χ = χ a`, the Galois actions at `ξ`
and `σ ξ` are conjugate at `2`, and `σ ξ` is a translate of `ξ` (`Tower.Monodromy`). So the relation
is defined on all of `𝒜`, and it is the conjugation by one adelic `u`. As `R` is normal and integral
over the translates of `θ`, both `ξ⁻¹ χ` and `χ⁻¹ ξ` map `R` to `R`; so `κ = ξ⁻¹ χ` is an
automorphism. Read by `New.Shimura.CanonicalTower.Existence`.

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, II Theorem 4.2; cf. Milne, Kazhdan's theorem on arithmetic varieties, 1984; Varshavsky, On the
characterization of complex Shimura varieties, 1999.
-/

open Matrix FiniteAdele

/-- Let the normal domain `R` be embedded in `ℂ`. A complex number belongs to `R` if it is integral
over `R` and fixed by every automorphism of `ℂ` that fixes `R` pointwise. -/
theorem Complex.mem_range_algebraMap_of_isIntegral {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra R ℂ] [FaithfulSMul R ℂ] {z : ℂ} (integral : IsIntegral R z)
    (fixed : ∀ ρ : ℂ ≃+* ℂ, (∀ r, ρ (algebraMap R ℂ r) = algebraMap R ℂ r) → ρ z = z) :
    z ∈ (algebraMap R ℂ).range := by
  -- By Galois theory it lies in the field of fractions `K`, in which `R` is integrally closed.
  let K := FractionRing R
  let := FractionRing.liftAlgebra R ℂ
  obtain ⟨q, rfl⟩ := mem_range_of_forall_ringEquiv_eq (algebraMap K ℂ) fun ρ fixes ↦
    fixed ρ fun r ↦ by rw [IsScalarTower.algebraMap_apply R K ℂ, fixes]
  rw [isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at integral
  obtain ⟨r, rfl⟩ := integral
  exact ⟨r, IsScalarTower.algebraMap_apply R K ℂ r⟩

noncomputable section

namespace HermitianDatum.CongruenceTower

open Model

variable {n k M : ℕ} {D : HermitianDatum n} {P : D.Model} {ζ : algebraicClosure ℚ ℂ}
  {χ ξ : D.formRing k →+* ℂ} {ρ τ : ℂ ≃+* ℂ} {a a' : D.adelicClosure} {w x : D.domain × ℂˣ}

/-! ### Joint translations -/

/-- The relation of joint translation is symmetric in the two complex points. -/
theorem swap_mem_jointTranslations (mem : (a, a') ∈ jointTranslations χ ξ) :
    (a', a) ∈ jointTranslations ξ χ :=
  mem.imp fun _ ↦ .symm

/-- An automorphism of `ℂ` that translates one complex point fixes the values of the constants at
all complex points. -/
theorem apply_algebraMap_eq (right : ∀ F, ρ (ξ F) = ξ (a • F)) (c : algebraicClosure ℚ ℂ) :
    ρ (χ (algebraMap _ _ c)) = χ (algebraMap _ _ c) := by
  obtain ⟨σ, eq⟩ := exists_apply_algebraMap_eq ξ χ
  rw [← eq, right, adelic_smul_algebraMap]

variable [h : D.HasPrincipalModels k] [hP : P.IsPrincipal k M]

local notation "ev" => evalForm (D := D) (k := k)
local notation τ:max "∘ev" z:max => RingHom.comp (RingEquiv.toRingHom τ) (ev z)

variable (P) in
include hP in
/-- **Embeddings with conjugate Galois actions are Hecke translates.** Let `𝒜` be the closure of
`G(ℚ)` in `G(𝔸_f)`, and `𝔤` the Lie algebra of `G`. Let the embeddings `χ`, `ξ` of the ring of forms
in `ℂ` agree on the constants. Consider the pairs `(a, a')` in `𝒜` with `a ≡ 1` modulo the level `M`
of a principal model, such that `ρ (ξ F) = ξ (a F)` and `ρ (χ F) = χ (a' F)` for one `ρ ∈ Aut ℂ` and
all forms `F`. If an automorphism `η` of `𝔤 ⊗ ℚ₂` has `η a = a' η` for their components at `2`, then
`χ` is the translate `F ↦ ξ (b F)` of `ξ` by some `b ∈ 𝒜`, up to scale. -/
theorem exists_isScalarMultiple_compSMul_of_semiconj (hχ : Function.Injective χ)
    (hξ : Function.Injective ξ)
    (constants : ∀ c : algebraicClosure ℚ ℂ, χ (algebraMap _ _ c) = ξ (algebraMap _ _ c)) {η}
    (aut : η ∈ D.autGroup ℚ_[2]) (semiconj : ∀ p ∈ jointTranslations ξ χ,
      p.1 ∈ D.adelicClosure.level M → η * localPart 2 p.1.1 = localPart 2 p.2.1 * η) :
    ∃ b : D.adelicClosure, IsScalarMultiple (ξ.compSMul b) χ := by
  -- An automorphism `π` of `ℂ` takes `ξ` to the evaluation at a generic point `x`. It takes `χ` to
  -- the translate by some `c` of the evaluation at a point `x'`.
  obtain ⟨x, generic⟩ := exists_injective_evalForm D k
  obtain ⟨π, hπ⟩ : ∃ π : ℂ ≃+* ℂ, ∀ F, π (ξ F) = ev x F :=
    Complex.exists_ringEquiv_apply_eq_of_injective hξ generic
  obtain ⟨x', c, -, eq : ∀ F, π (χ F) = ev x' (c • F)⟩ :=
    exists_eq_evalForm_smul (P := P) (χ := π.toRingHom.comp χ) (by simp [constants, hπ])
      (exists_chart_of_injective (π.injective.comp hχ)) one_pos
  -- So `η' = c η` conjugates the joint translations of `ev_x` and `ev_x'`.
  let η' := localPart 2 c.1 * η
  have conj (p) (mem : p ∈ jointTranslations (ev x) (ev x'))
      (level : p.1 ∈ D.adelicClosure.level M) :
      η' * localPart 2 p.1.1 = localPart 2 p.2.1 * η' := by
    have moved : (p.1, c⁻¹ * p.2 * c) ∈ jointTranslations ξ χ :=
      have ⟨ρ, left, right⟩ := mem
      ⟨π⁻¹ * ρ * π, by simp [π.symm_apply_eq, hπ, left],
        by simp [π.symm_apply_eq, eq, right, mul_smul]⟩
    simpa [η', mul_assoc] using congr(localPart 2 c.1 * $(semiconj _ moved level))
  -- Hence a rational `α` takes `x` to `x'`, and `χ` is the translate of `ξ` by `α⁻¹ c`.
  obtain ⟨α, moves⟩ : ∃ α : D.rationalGroup, α.1 • x.1.1 = x'.1 := exists_ratAct_eq_of_semiconj
    P h.isFaithful generic (mul_mem (localPart_mem_autGroup c.2) aut) conj
  obtain ⟨r, ne, scale⟩ : IsScalarMultiple ((ev x).compSMul (D.toAdelicClosure α⁻¹)) (ev x') :=
    isScalarMultiple_compSMul_of_ratAct_eq (inv_smul_eq_iff.2 moves.symm)
  refine ⟨D.toAdelicClosure α⁻¹ * c, π.symm r, by simpa, fun j F hF ↦ π.injective ?_⟩
  simpa [eq, hπ, mul_smul] using scale j _ (hF.adelic_smul c)

variable (P χ ξ) in
/-- Two embeddings of the ring of forms in `ℂ` are *conjugate* if they agree on the coordinates `θ`,
and up to scale on enough Hecke translates `b θ`. The ring is algebraic over `ℤ[θ]`, so they are
Galois conjugates of each other. -/
structure IsConjugateEmbedding : Prop where
  /-- The second map is injective, hence so is the first (`IsConjugateEmbedding.symm`). -/
  injective : Function.Injective ξ
  coord : ∀ i, χ (P.coord i) = ξ (P.coord i)
  /-- Their values on `b θ` are proportional if `N b` and `N b⁻¹` are integral, for some `N` such
  that commutators with these `b` improve congruences by the factor `2`. -/
  translates : ∃ N, D.DetectsLevel 2 N ∧ ∀ b : D.adelicClosure, HasDenominator N b.1 →
    Proportional (ξ ∘ (b • P.coord)) (χ ∘ (b • P.coord))

namespace IsConjugateEmbedding

variable (conj : IsConjugateEmbedding P χ ξ)
include conj

omit h in
theorem symm : IsConjugateEmbedding P ξ χ :=
  have ⟨N, detects, near⟩ := conj.translates
  ⟨injective_of_coord_eq conj.injective conj.coord, fun i ↦ (conj.coord i).symm, N, detects,
    fun b den ↦ (near b den).symm⟩

omit h in
/-- If `a ~ a'`, then `χ (a θ) = ξ (a' θ)`: both are the image of `χ θ = ξ θ` under one
automorphism of `ℂ`. -/
theorem apply_smul_coord_eq (mem : (a, a') ∈ jointTranslations χ ξ) (i) :
    χ (a • P.coord i) = ξ (a' • P.coord i) := by
  obtain ⟨ρ, left, right⟩ := mem
  rw [← left, ← right, conj.coord]

/-- Both entries of a joint translation are `1` modulo `M`, or neither is: this says that the
automorphism of `ℂ` fixes the values of the coordinates. -/
theorem mem_level_iff (p) (mem : p ∈ jointTranslations χ ξ) :
    p.1 ∈ D.adelicClosure.level M ↔ p.2 ∈ D.adelicClosure.level M := by
  -- Level `M` means fixing the coordinates, and both embeddings are injective.
  simp only [← smul_coord_eq_iff_mem_congruenceSubgroup (P := P)]
  refine forall_congr' fun i ↦ ?_
  calc
    _ ↔ χ (p.1 • P.coord i) = χ (P.coord i) := conj.symm.injective.eq_iff.symm
    _ ↔ ξ (p.2 • P.coord i) = ξ (P.coord i) := by rw [conj.apply_smul_coord_eq mem, conj.coord]
    _ ↔ _ := conj.injective.eq_iff

omit h in
/-- An automorphism `ρ` of `ℂ` that translates the embedding `ξ` also translates the conjugate
embedding `χ`. Let `a, a' ∈ 𝒜` have `χ (a θ) = ξ (a' θ)` for the coordinates `θ`. If `ρ ξ = ξ a'`,
then `ρ χ = χ a c` for some `c ∈ 𝒜` that is `1` modulo `M`. -/
theorem exists_apply_eq_mul_smul (right : ∀ F, ρ (ξ F) = ξ (a' • F))
    (image : ∀ i, χ (a • P.coord i) = ξ (a' • P.coord i)) :
    ∃ c ∈ D.adelicClosure.level M, ∀ F, ρ (χ F) = χ ((a * c) • F) := by
  -- The embedding `ρ χ` agrees with `χ` on the constants, and with `χ a` on the coordinates.
  have coords (i) : ρ (χ (P.coord i)) = χ (a • P.coord i) := by rw [conj.coord, right, image]
  exact exists_eq_apply_mul_smul_of_injective P (χ' := ρ.toRingHom.comp χ) conj.symm.injective
    (apply_algebraMap_eq right) coords

/-- Let `χ`, `ξ` be conjugate embeddings, and let the values of `χ` on the translate `a θ` of the
coordinates be proportional to those of `ξ` on `a' θ`. Then one automorphism of `ℂ` translates `χ`
by `a c` and `ξ` by `a'`, for some `c` that is `1` modulo the level `M` of `θ`. -/
theorem exists_mul_mem_jointTranslations
    (near : Proportional (ξ ∘ (a' • P.coord)) (χ ∘ (a • P.coord))) :
    ∃ c ∈ D.adelicClosure.level M, (a * c, a') ∈ jointTranslations χ ξ := by
  -- The Wronskians force the scale to be `1`.
  have image : ∀ i, χ (a • P.coord i) = ξ (a' • P.coord i) :=
    apply_smul_coord_eq_of_proportional conj.injective conj.coord near
  -- The maps `ξ` and `ξ a'` are both injective, so they differ by an automorphism `ρ` of `ℂ`.
  obtain ⟨ρ, right⟩ : ∃ ρ : ℂ ≃+* ℂ, ∀ F, ρ (ξ F) = ξ (a' • F) :=
    Complex.exists_ringEquiv_apply_eq_of_injective (ι' := ξ.compSMul a') conj.injective
      (conj.injective.comp (MulAction.injective a'))
  exact (conj.exists_apply_eq_mul_smul right image).imp fun _ ↦ .imp_right (⟨ρ, ·, right⟩)

/-- One automorphism `u` of `𝔤 ⊗ ℚ₂` has `u a = a' u` for all joint translations of two conjugate
embeddings. -/
theorem exists_semiconj : ∃ u ∈ D.autGroup ℚ_[2], ∀ p ∈ jointTranslations χ ξ,
    u * localPart 2 p.1.1 = localPart 2 p.2.1 * u :=
  -- The relation keeps the level `M` and reaches each `b` of a denominator `N` that detects `2`.
  have ⟨N, detects, near⟩ := conj.translates
  have onto b (den : HasDenominator N b.1) : ∃ a, (a, b) ∈ jointTranslations χ ξ :=
    have ⟨_, _, mem⟩ := conj.exists_mul_mem_jointTranslations (near b den)
    ⟨_, mem⟩
  h.isFaithful.exists_semiconj_localPart hP.level_pos conj.mem_level_iff detects onto

/-- **The conjugate of a Hecke correspondence is a Hecke correspondence.** Let the embeddings `χ`,
`ξ` of the ring of forms in `ℂ` be conjugate, and let `a` lie in the adelic closure `𝒜` of `G(ℚ)`.
There are `b ∈ 𝒜` and an automorphism `σ` of `ℂ` with `σ (χ F) = χ (a F)` and `σ (ξ F) = ξ (b F)`
for all forms `F` (`jointTranslations`). So `χ (a θ) = ξ (b θ)`: for `χ = τ ∘ ev_y` and `ξ = ev_x`,
the automorphism `τ` takes the Hecke translate of `y` by `a` to that of `x` by `b`. -/
theorem exists_mem_jointTranslations (a) : ∃ b, (a, b) ∈ jointTranslations χ ξ := by
  -- Some `σ` translates `χ` by `a`; it will translate `ξ` too.
  obtain ⟨σ, left⟩ : ∃ σ : ℂ ≃+* ℂ, ∀ F, σ (χ F) = χ (a • F) :=
    Complex.exists_ringEquiv_apply_eq_of_injective (ι' := χ.compSMul a) conj.symm.injective
      (conj.symm.injective.comp (MulAction.injective a))
  let σξ := σ.toRingHom.comp ξ
  -- At the prime `2` let `u` conjugate the joint translations of `χ` and `ξ`. Then `u a⁻¹ u⁻¹`
  -- conjugates those of `ξ` and `σ ξ`.
  obtain ⟨u, hu, semiconj⟩ := conj.exists_semiconj
  let atTwo (b : D.adelicClosure) := localPart 2 b.1
  have both (p) (mem : p ∈ jointTranslations ξ σξ) (level : p.1 ∈ D.adelicClosure.level M) :
      u * atTwo a⁻¹ * u⁻¹ * atTwo p.1 = atTwo p.2 * (u * atTwo a⁻¹ * u⁻¹) := by
    -- Let `ρ` translate `ξ` by `p.1` and `σ ξ` by `p.2`. It translates `χ` by some `e`.
    obtain ⟨ρ, hρ, hρ' : ∀ F, ρ (σ (ξ F)) = σ (ξ (p.2 • F))⟩ := mem
    obtain ⟨e, -, moves⟩ : ∃ e ∈ D.adelicClosure.level M, ∀ F, ρ (χ F) = χ (e • F) := by
      have image (i) : χ (P.coord i) = ξ (p.1 • P.coord i) := by
        rw [conj.coord, hasLevel_coord i _ level]
      simpa only [one_mul] using conj.exists_apply_eq_mul_smul hρ (a := 1) (by simpa using image)
    -- So `σ⁻¹ ρ σ` translates `χ` by `a⁻¹ e a` and `ξ` by `p.2`.
    have conjugate : (a⁻¹ * e * a, p.2) ∈ jointTranslations χ ξ :=
      ⟨σ⁻¹ * ρ * σ, by simp [σ.symm_apply_eq, left, moves, mul_smul], by simp [hρ']⟩
    have first : atTwo p.1 = u * atTwo e * u⁻¹ :=
      eq_mul_inv_of_mul_eq (semiconj (e, p.1) ⟨ρ, moves, hρ⟩).symm
    have second : atTwo p.2 = u * atTwo (a⁻¹ * e * a) * u⁻¹ :=
      eq_mul_inv_of_mul_eq (semiconj (_, _) conjugate).symm
    rw [first, second]
    simp [atTwo, mul_assoc]
  -- As `σ` also fixes the constants, it translates `ξ` by some `b`, up to scale.
  obtain ⟨b, multiple : IsScalarMultiple (ξ.compSMul b) σξ⟩ :=
    exists_isScalarMultiple_compSMul_of_semiconj P (χ := σξ) (σ.injective.comp conj.injective)
      conj.injective (apply_algebraMap_eq left)
      (mul_mem (mul_mem hu (localPart_mem_autGroup a⁻¹.2)) (inv_mem hu)) both
  -- So `χ (a θ)` is proportional to `ξ (b θ)`.
  have near : Proportional (ξ ∘ (b • P.coord)) (χ ∘ (a • P.coord)) := by
    simpa [Function.comp_def, ← left, conj.coord] using! multiple.proportional isHomogeneous_coord
  obtain ⟨c, -, mem : (b * c, a) ∈ jointTranslations ξ χ⟩ :=
    conj.symm.exists_mul_mem_jointTranslations near.symm
  exact ⟨b * c, swap_mem_jointTranslations mem⟩

/-- By symmetry each element of `𝒜` is also the second entry of a joint translation. -/
theorem exists_mem_jointTranslations_snd (a') : ∃ a, (a, a') ∈ jointTranslations χ ξ :=
  (conj.symm.exists_mem_jointTranslations a').imp fun _ ↦ swap_mem_jointTranslations

/-- One adelic automorphism `u ≡ 1` modulo `M` has `u a = a' u` for all joint translations of two
conjugate embeddings. -/
theorem exists_adelic_semiconj : ∃ u ∈ D.adelicCongruenceSubgroup M,
    ∀ p ∈ jointTranslations χ ξ, u * p.1.1 = p.2.1 * u := by
  -- A group of pairs in `𝒜` is the graph of a conjugation if it keeps the level `M`, is onto `𝒜`,
  -- and relates each `b` of denominator `N` to a matrix congruent to it. Here `N` must detect the
  -- factor `1` of the level; it even detects `2`.
  obtain ⟨N, detects : D.DetectsLevel 2 N, near⟩ := conj.translates
  have congruent (b : D.adelicClosure) (den : HasDenominator N b.1) :
      ∃ c ∈ D.adelicClosure.level M, (b * c, b) ∈ jointTranslations χ ξ :=
    conj.exists_mul_mem_jointTranslations (near b den)
  exact h.isFaithful.exists_semiconj hP.level_pos
    (level := conj.mem_level_iff) (onto := conj.exists_mem_jointTranslations_snd)
    (detects := h.exists_detectsLevel) (hN := detects.of_dvd (one_dvd 2)) (small := congruent)

/-- The values of the embedding `χ` are values of the conjugate embedding `ξ`, so `χ = ξ ∘ κ` for an
endomorphism `κ` of the ring. -/
theorem exists_endomorphism_apply_eq :
    ∃ κ : D.formRing k →+* D.formRing k, ∀ F, ξ (κ F) = χ F := by
  refine RingHom.exists_comp_eq_of_forall_mem_range conj.injective χ fun F ↦ ?_
  -- Write `a ~ a'` for joint translations. What fixes the values of `ξ` moves `χ` by some `c ~ 1`,
  -- and `u c = u` gives `c = 1`.
  obtain ⟨u, -, semiconj : ∀ p ∈ jointTranslations χ ξ, u * p.1.1 = p.2.1 * u⟩ :=
    conj.exists_adelic_semiconj
  have fixed (ρ : ℂ ≃+* ℂ) (fixes : ∀ G, ρ (ξ G) = ξ G) : ρ (χ F) = χ F := by
    have right (G) : ρ (ξ G) = ξ ((1 : D.adelicClosure) • G) := by rw [one_smul, fixes]
    obtain ⟨c, -, left : ∀ G, ρ (χ G) = χ ((1 * c) • G)⟩ :=
      conj.exists_apply_eq_mul_smul right (a := 1) (by simp [conj.coord])
    obtain rfl : c = 1 := by simpa using semiconj (_, _) ⟨ρ, left, right⟩
    simpa using left F
  -- Also `χ F` is integral over the values of `ξ`, as `χ (a θ) = ξ (a' θ)` if `a ~ a'`.
  let := ξ.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective _ ℂ).2 conj.injective
  have constants (c : algebraicClosure ℚ ℂ) : IsIntegral (D.formRing k) (χ (algebraMap _ _ c)) :=
    (exists_apply_algebraMap_eq ξ χ).elim fun _ eq ↦ eq c ▸ isIntegral_algebraMap
  have translates (a : D.adelicClosure) (i) : IsIntegral (D.formRing k) (χ (a • P.coord i)) := by
    obtain ⟨a', mem⟩ := conj.exists_mem_jointTranslations a
    rw [conj.apply_smul_coord_eq mem]
    exact isIntegral_algebraMap
  have integral : IsIntegral (D.formRing k) (χ F) :=
    (isIntegral_adjoin_smul_coord F).map_of_generators
    χ constants (Set.forall_mem_range.2 fun x ↦ translates x.1 x.2)
  exact Complex.mem_range_algebraMap_of_isIntegral integral fixed

end IsConjugateEmbedding

/-- **An automorphism of `ℂ` lifts to the ring of forms.** Let `τ` fix `ζ`, and let `τ ∘ ev_w` and
`ev_x` be conjugate embeddings, for points `w`, `x` of the cone over points `y`, `y'` of the domain.
There are a number `c ≠ 0` and an automorphism `κ` of the ring with `τ (F(y)) = c ^ j (κ F)(y')` for
all `F` of degree `j`, where `κ` fixes `ζ` and the coordinates and permutes their Hecke translates
as an adelic matrix `u ≡ 1` modulo `M` does (`IsMarking`). -/
theorem exists_isMarking (zeta : τ ζ = ζ) (conj : IsConjugateEmbedding P (τ ∘ev w) (ev x)) :
    ∃ p : hP.Symmetry ζ, p.IsMarking τ w.1 x.1 := by
  set χ := τ ∘ev w
  set ξ := ev x
  -- The relation `a ~ a'` of joint translation is the conjugation by an adelic matrix `u`. Also
  -- `χ = ξ φ`, and by symmetry `ξ = χ ψ`.
  obtain ⟨u, hu, semiconj : ∀ p ∈ jointTranslations χ ξ, u * p.1.1 = p.2.1 * u⟩ :=
    conj.exists_adelic_semiconj
  obtain ⟨φ, hφ : ∀ F, ξ (φ F) = χ F⟩ := conj.exists_endomorphism_apply_eq
  obtain ⟨ψ, hψ : ∀ F, χ (ψ F) = ξ F⟩ := conj.symm.exists_endomorphism_apply_eq
  let κ := RingEquiv.ofRingHom φ ψ (RingHom.ext fun F ↦ conj.injective ((hφ _).trans (hψ F)))
    (RingHom.ext fun F ↦ conj.symm.injective ((hψ _).trans (hφ F)))
  -- If `a ~ a'`, then `κ a θ = a' θ`, as both have the values `χ (a θ)` under `ξ`. Also
  -- `u a = a' u` is congruent to `a'`. So `(κ, u)` is a symmetry.
  have forms {a a'} (mem : (a, a') ∈ jointTranslations χ ξ) : a' • P.coord = κ • a • P.coord :=
    funext fun i ↦ conj.injective ((conj.apply_smul_coord_eq mem i).symm.trans (hφ _).symm)
  have classes {a a'} (mem : (a, a') ∈ jointTranslations χ ξ) :
      ↑a'.1 = u • (a.1 : _ ⧸ FiniteAdele.congruenceSubgroup (Fin n) M) :=
    QuotientGroup.eq.2 (by simpa [semiconj _ mem] using hu.2)
  have symmetry : hP.IsSymmetry ζ (κ, u) := by
    refine ⟨conj.injective ((hφ _).trans (by simpa [χ, ξ] using zeta)), hu.1, fun η c ↦ ?_⟩
    -- Each element of `𝒜` occurs on both sides of `~`, and along `~` the two conditions agree.
    have total : Relator.BiTotal fun a' a ↦ (a, a') ∈ jointTranslations χ ξ :=
      ⟨conj.exists_mem_jointTranslations_snd, conj.exists_mem_jointTranslations⟩
    exact total.rel_exists fun a' a mem ↦ by
      simp only [forms mem, classes mem, smul_left_cancel_iff]
  -- It is a marking, as `ξ κ = χ`.
  exact ⟨⟨_, symmetry⟩, .of_cone hu.2 (.of_forall_eq fun F ↦ (hφ F).symm)⟩

end HermitianDatum.CongruenceTower
