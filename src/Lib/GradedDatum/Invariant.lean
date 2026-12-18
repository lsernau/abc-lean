import Definitions.Size.Coefficients
import Lib.GradedDatum.Closed

/-!
# Invariant sets modulo a subspace of `P₂`

This file prepares the quotient of a mixed Shimura variety `Γ \ X` by a subtorus of its toric
fibres. Here `X` is the domain of a graded Shimura datum `D` with Lie algebra `P = P₀ ⊕ P₁ ⊕ P₂`,
and the subtorus is given by a rational subspace `u ⊆ P₂`. The points of the quotient are the sets
`Γ (μ + u_ℂ)`.

An eigenform is a sum of automorphic forms on which `u_ℂ` acts by one character, so that its zero
set is a union of such sets; its indices are measured by heights (`HeightAtMost`).
For a sum of forms `f` there are eigenforms whose common zeros in `X` are the `μ` with `f = 0` on
`μ + u_ℂ`, as characters are independent (`exists_eigenforms_eqOn_coset_iff`). A special set is the
union of the translates by `Γ` of `X ∩ U_ℂ`, for a rational subalgebra `U`; if it contains a coset
of `u_ℂ`, then `u ⊆ U` (`le_of_coset_subset`). `Lib.GradedDatum.Dictionary` and
`MixedShimuraDatum.isOpenQuotient` use this for the theorems on mixed Shimura varieties in
`Theorems.ZilberPink`, whose data come with such a `u`.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, 2.9; Gao, Towards
the André-Oort conjecture for mixed Shimura varieties, 2017 (arXiv 1310.1302), §2.1 Fact 1, Prop.
2.6(2); Dedekind, Artin.
-/

open Matrix Set Zariski

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} (D : GradedShimuraDatum n) (Γ : Subgroup D.aut)
    (u : Submodule ℚ (Fin n → ℚ))

/-- The character `s ↦ exp (2 π i χ(s))` of the additive group `u_ℂ`, for a rational linear form
`χ`. -/
def characterOn (χ : Fin n → ℚ) : AddChar u.complexSpan ℂ where
  toFun s := character χ s
  map_zero_eq_one' := by simp [character]
  map_add_eq_mul' _ _ := by simp [character, mul_add, Complex.exp_add]

/-- The sums of automorphic forms of weight `k` whose Jacobi indices have numerators and
denominators at most `δ` and give the character `ψ` of `u_ℂ`. Translations by `u_ℂ` act on them
through `ψ`. -/
def eigenforms (k δ : ℕ) (ψ : AddChar u.complexSpan ℂ) : Submodule ℂ ((Fin n → ℂ) → ℂ) :=
  ⨆ (χ) (_ : HeightAtMost δ χ ∧ characterOn u χ = ψ), D.automorphicFormsOfIndex Γ k χ

variable {D Γ u} {U : Submodule ℚ (Fin n → ℚ)} {k δ : ℕ} {χ χ' : Fin n → ℚ} {μ : Fin n → ℂ}
  {Y : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} {ψ : AddChar u.complexSpan ℂ}

/-! ### Eigenforms -/

/-- An index whose numerators and denominators are at most `δ` in absolute value has
size at most `δ`. -/
theorem IndexSizeLE.of_heightAtMost (h : HeightAtMost δ χ) : IndexSizeLE δ χ := fun i => by
  grw [(h i).1, (h i).2, ← two_mul, Nat.mul_le_pow (by decide)]

/-- The numerators and denominators of an index of size at most `δ` are at most `δ'` in absolute
value, if `2 ^ δ ≤ δ'`. -/
theorem IndexSizeLE.heightAtMost {δ' : ℕ} (h : IndexSizeLE δ χ) (hδ : 2 ^ δ ≤ δ') :
    HeightAtMost δ' χ := fun i => by
  have := h i
  omega

/-- Two rational linear forms give the same character of `u_ℂ` if and only if they agree on `u`. -/
theorem characterOn_eq_iff : characterOn u χ = characterOn u χ' ↔ ∀ x ∈ u, χ ⬝ᵥ x = χ' ⬝ᵥ x := by
  refine ⟨fun eq x hx => ?_, fun eq => AddChar.ext _ _ fun s => ?_⟩
  · -- At `i x` the characters have norms `exp (-2 π χ ⬝ᵥ x)` and `exp (-2 π χ' ⬝ᵥ x)`.
    let s := Complex.I • fun i => (x i : ℂ)
    have mem : s ∈ u.complexSpan := Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    have norm (χ) : ‖character χ s‖ = Real.exp (-2 * Real.pi * (χ ⬝ᵥ x : ℚ)) := by
      simp [s, character, Complex.norm_exp, dotProduct, Finset.mul_sum]
    have norm_eq : ‖character χ s‖ = ‖character χ' s‖ := congr(‖$eq ⟨s, mem⟩‖)
    simpa [norm] using norm_eq
  · -- The linear forms in the exponents agree on `u`, hence on `u_ℂ`.
    have exponent_eq : (fun i => (χ i : ℂ)) ⬝ᵥ s.1 = (fun i => (χ' i : ℂ)) ⬝ᵥ s.1 := by
      refine LinearMap.eqOn_span (f := dotProductBilin ℂ ℂ _) (g := dotProductBilin ℂ ℂ _) ?_ s.2
      rintro _ ⟨x, hx, rfl⟩
      simpa [dotProduct] using congrArg ((↑) : ℚ → ℂ) (eq x hx)
    simp [characterOn, character, exponent_eq]

theorem mem_eigenforms (hf : D.IsAutomorphicForm Γ k χ f) (size : HeightAtMost δ χ)
    (eq : characterOn u χ = ψ) : f ∈ D.eigenforms Γ u k δ ψ :=
  Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem ⟨size, eq⟩ hf)

/-- An eigenform is a finite sum of forms with distinct small indices that all give its
character. -/
theorem exists_sum_eq_of_mem_eigenforms (hf : f ∈ D.eigenforms Γ u k δ ψ) :
    ∃ (I : Finset (Fin n → ℚ)) (g : _ → _), ∑ χ ∈ I, g χ = f ∧
      ∀ χ ∈ I, (HeightAtMost δ χ ∧ characterOn u χ = ψ) ∧ D.IsAutomorphicForm Γ k χ (g χ) := by
  -- The term of an index that is large, or gives another character, is zero.
  obtain ⟨g, mem, sum_eq⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hf
  refine ⟨g.support, g, sum_eq, fun χ hχ => ?_⟩
  by_cases small : HeightAtMost δ χ ∧ characterOn u χ = ψ
  · have form : g χ ∈ D.automorphicFormsOfIndex Γ k χ := by simpa [small] using mem χ
    exact ⟨small, form⟩
  · have zero : g χ = 0 := by simpa [small] using mem χ
    exact absurd zero (g.mem_support_iff.1 hχ)

theorem eigenforms_le : D.eigenforms Γ u k δ ψ ≤ D.automorphicForms Γ (k, δ) :=
  iSup₂_le fun χ ⟨size, _⟩ _ form => Submodule.subset_span ⟨χ, .of_heightAtMost size, form⟩

variable (hu : u ≤ D.gradedPiece ℚ 2)
include hu

/-- Translation by `-s`, for `s ∈ u_ℂ`, multiplies an eigenform by the value of its character. -/
theorem apply_sub_of_mem_eigenforms (hf : f ∈ D.eigenforms Γ u k δ ψ) (hμ : μ ∈ D.domain)
    (s : u.complexSpan) : f (μ - s) = ψ s * f μ := by
  have le : D.eigenforms Γ u k δ ψ ≤ (LinearMap.proj (μ - s)).eqLocus (ψ s • .proj μ) :=
    iSup₂_le fun χ ⟨_, ψ_eq⟩ g form =>
      ψ_eq ▸ IsAutomorphicForm.index form _ (piBaseChange_le_gradedPiece hu s.2) μ hμ
  exact le hf

/-- Integral automorphisms permute the cosets of `u_ℂ`, as they fix `u`. -/
theorem act_image_coset (γ : D.aut) : γ • coset u μ = coset u (γ • μ) := by
  have translates (ν) : coset u ν = (ν + ·) '' u.complexSpan := by
    simp [coset, Set.ext_iff, neg_add_eq_sub]
  simp only [translates, ← image_smul, image_image]
  exact image_congr fun s hs => act_add_of_mem_gradedPiece_two γ (piBaseChange_le_gradedPiece hu hs)

/-- The zero set of an eigenform is a union of sets `Γ (μ + u_ℂ)`. -/
theorem orbit_coset_subset_zeros (hf : f ∈ D.eigenforms Γ u k δ ψ) (hμ : μ ∈ D.zeros f) :
    orbit Γ (coset u μ) ⊆ D.zeros f := by
  -- Translations by `u_ℂ` and elements of `Γ` only multiply the form by a factor.
  rintro _ ⟨γ, hγ, ν, hν, rfl⟩
  have mem : ν ∈ D.domain := coset_subset_domain hu hμ.1 hν
  have zero : f ν = 0 := by simpa [hμ.2] using apply_sub_of_mem_eigenforms hu hf hμ.1 (-⟨_, hν⟩)
  refine ⟨act_mem_domain γ mem, (slash_apply_eq_zero_iff (k := k) (γ := toRealAut γ) mem).1 ?_⟩
  rwa [slash_apply_of_mem_automorphicForms (eigenforms_le hf) hγ mem]

/-- **Eigenforms test vanishing on a coset.** Let `f` be a sum of forms with indices of size at most
`b`, and let `2 ^ b ≤ δ`. There are eigenforms `g ψ` (in the proof, the parts of `f` with the
characters `ψ`) such that, for `μ` in the domain, `f` vanishes on `μ + u_ℂ` if and only if they all
vanish at `μ`. -/
theorem exists_eigenforms_eqOn_coset_iff {b} (hf : f ∈ D.automorphicForms Γ (k, b))
    (hδ : 2 ^ b ≤ δ) : ∃ g : AddChar u.complexSpan ℂ → _, (∀ ψ, g ψ ∈ D.eigenforms Γ u k δ ψ) ∧
      ∀ μ ∈ D.domain, EqOn f 0 (coset u μ) ↔ ∀ ψ, g ψ μ = 0 := by
  -- Group the forms in the sum by their characters.
  have le : D.automorphicForms Γ (k, b) ≤ ⨆ ψ, D.eigenforms Γ u k δ ψ :=
    Submodule.span_le.2 fun _ ⟨_, size, form⟩ =>
      Submodule.mem_iSup_of_mem _ (mem_eigenforms form (size.heightAtMost hδ) rfl)
  obtain ⟨g, mem : ∀ ψ, g ψ ∈ D.eigenforms Γ u k δ ψ, sum_eq : ∑ ψ ∈ g.support, g ψ = f⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (le hf)
  refine ⟨g, mem, fun μ hμ => ?_⟩
  -- Along the coset `f` is a combination of characters, and these are independent.
  have expansion (s : u.complexSpan) : f (μ - s) = ∑ ψ ∈ g.support, g ψ μ * ψ s := by
    simp [← sum_eq, apply_sub_of_mem_eigenforms hu (mem _) hμ s, mul_comm]
  have independent : LinearIndependent ℂ fun ψ : AddChar u.complexSpan ℂ => ⇑ψ :=
    (linearIndependent_monoidHom _ ℂ).comp AddChar.toMonoidHom AddChar.toMonoidHomEquiv.injective
  refine ⟨fun zero => ?_, fun zero ν hν => by simpa [zero] using expansion (-⟨_, hν⟩)⟩
  have relation : ∑ ψ ∈ g.support, g ψ μ • ⇑ψ = 0 := funext fun s => by
    simpa [expansion] using zero (x := μ - s) (by simp [coset])
  exact linearIndependent_iff''.1 independent _ _ (by simp +contextual) relation

/-- Let `Y` be cut out in weight `b` for an arithmetic group `Γ₀` of index `m`, and let
`Γ (μ + u_ℂ)` not lie in `Y`. If `2 ^ (m b) ≤ δ`, then some eigenform for `Γ`, of weight and indices
at most `δ`, vanishes on the sets `Γ (ν + u_ℂ)` that lie in `Y` and not at `μ`. -/
theorem IsCutOutByForms.exists_mem_eigenforms {Γ₀ b} (hY : D.IsCutOutByForms Γ₀ b Y)
    [Γ₀.FiniteIndex]
    (hδ : 2 ^ (Γ₀.index * b) ≤ δ) (hμ : μ ∈ D.domain) (notMem : ¬orbit Γ (coset u μ) ⊆ Y) :
    ∃ k ≤ δ, ∃ ψ, ∃ g ∈ D.eigenforms Γ u k δ ψ,
      {ν | orbit Γ (coset u ν) ⊆ Y} ⊆ D.zeros g ∧ μ ∉ D.zeros g := by
  -- First change the group: the union `Z` of the orbits of `Γ` in `Y` is cut out for `Γ`.
  let Z := {ν | ∀ γ ∈ Γ, γ • ν ∈ Y}
  have hZ : D.IsCutOutByForms Γ _ Z := hY.setOf_forall_smul_mem
  have fibre_iff (ν) : orbit Γ (coset u ν) ⊆ Y ↔ coset u ν ⊆ Z := smul_subset_iff.trans forall₂_comm
  simp only [fibre_iff] at notMem ⊢
  -- A sum of forms `f` vanishes on `Z` and not on the coset of `μ`. Take one of its eigenforms.
  obtain ⟨ξ, hξ, off⟩ := not_subset.1 notMem
  obtain ⟨k, hk, f, hf, vanish, ne⟩ := hZ.exists_eqOn_zero ξ (coset_subset_domain hu hμ hξ) off
  obtain ⟨g, eigen, zero_iff⟩ := exists_eigenforms_eqOn_coset_iff hu hf hδ
  obtain ⟨ψ, term_ne⟩ : ∃ ψ, g ψ μ ≠ 0 :=
    not_forall.1 fun zero => ne ((zero_iff μ hμ).2 zero hξ)
  refine ⟨k, by grw [hk, ← hδ, ← Nat.lt_two_pow_self], ψ, g ψ, eigen ψ,
    fun ν hν => ?_, fun root => term_ne root.2⟩
  have mem : ν ∈ D.domain := hZ.subset (hν (by simp [coset]))
  exact ⟨mem, (zero_iff ν mem).1 (vanish.mono hν) ψ⟩

/-! ### Special sets -/

/-- If `u ⊆ U`, then `Γ X_U` is the union of the sets `Γ (μ + u_ℂ)` through the points of any set
between `X_U` and `Γ X_U`. -/
theorem biUnion_orbit_coset (le : u ≤ U) (lower : D.subdomain U ⊆ Y)
    (upper : Y ⊆ orbit Γ (D.subdomain U)) :
    ⋃ μ ∈ Y, orbit Γ (coset u μ) = orbit Γ (D.subdomain U) := by
  refine subset_antisymm (iUnion₂_subset fun μ hμ => ?_) ?_
  · -- A point of `Y` is a translate of some `ξ ∈ X_U`, whose coset lies in `X_U`.
    obtain ⟨γ, hγ, ξ, hξ, rfl⟩ := upper hμ
    have subset : coset u ξ ⊆ D.subdomain U := fun ν hν => ⟨coset_subset_domain hu hξ.1 hν,
      by simpa using add_mem hξ.2 (Submodule.span_mono (image_mono le) hν)⟩
    rw [← act_image_coset hu γ, orbit_image hγ]
    exact smul_subset_smul_left subset
  · -- A point `μ ∈ X_U` lies in `Y` and in its own coset.
    rintro _ ⟨γ, hγ, μ, hμ, rfl⟩
    exact mem_biUnion (lower hμ) ⟨γ, hγ, μ, by simp [coset], rfl⟩

/-- If the union of the translates by `Γ` of the subdomain of `U` contains a coset of `u_ℂ`,
then `u ⊆ U`. -/
theorem le_of_coset_subset (subset : coset u μ ⊆ orbit Γ (D.subdomain U)) : u ≤ U := by
  -- As `Γ` is countable, two points of the complex line `μ + t x` lie in the same translate of
  -- `U_ℂ`. Their difference is a nonzero multiple of `x`, which `Γ` fixes.
  intro x hx
  let z : Fin n → ℂ := algebraMap ℚ ℂ ∘ x
  have hz (t : ℂ) : t • z ∈ u.complexSpan :=
    Submodule.smul_mem _ t (Submodule.subset_span ⟨x, hx, rfl⟩)
  have exists_translate (t : ℂ) : ∃ γ : D.aut, γ • μ + t • z ∈ U.complexSpan := by
    obtain ⟨γ, -, ν, hν, eq⟩ := subset (a := μ + t • z) (by simp [coset, hz])
    refine ⟨γ⁻¹, ?_⟩
    rw [← act_add_of_mem_gradedPiece_two γ⁻¹ (piBaseChange_le_gradedPiece hu (hz t)), ← eq,
      inv_smul_smul]
    exact hν.2
  choose γ hγ using exists_translate
  obtain ⟨t, t', eq, ne⟩ := Function.not_injective_iff.1 (not_injective_uncountable_countable γ)
  rw [← Submodule.algebraMap_comp_mem_piBaseChange_iff (L := ℂ),
    ← Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)]
  simpa [eq, sub_smul] using sub_mem (hγ t) (hγ t')

end GradedShimuraDatum
