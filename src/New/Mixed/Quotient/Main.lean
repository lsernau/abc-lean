import New.Mixed.Quotient.Heights

/-!
# Zilber–Pink for mixed Shimura varieties

This file proves the theorems of `Theorems.ZilberPink` on mixed Shimura varieties: finiteness
(`IsArithmetic.finite_isOptimal`), an effective bound (`IsArithmetic.encard_isOptimal_le`) and a
bound for heights (`SizeLE.exists_isModel_heights`). Galois orbits are large on the pure
Shimura variety below, but not always in the fibres; there *descents* take their place, special
correspondences of bounded complexity that lower the dimension of the special closure
(`New.Mixed.Descent.Basic`). With height bounds, Ax–Schanuel and a point count of Pila–Wilkie type
they prove the theorem on models by theta functions (`New.Mixed.Optimal`), and this folder reduces
all cases to it.

A datum models the Lie algebra of a mixed Shimura datum, with a lattice: `P = P₀ ⊕ P₁ ⊕ P₂`, of
Hodge weights `0`, `-1`, `-2`, with a subspace `u ⊆ P₂`. The variety is `Γ \ X / u_ℂ`, for a
component `X` of the set of Hodge cocharacters and a group `Γ` of finite index in the *integral
automorphisms*, those that preserve `X` and fix `P₂` pointwise; for `𝔤𝔰𝔭_2g ⊕ ℚ^2g ⊕ ℚ` and `u = P₂`
it is, at neat level, a family of abelian varieties over a Siegel modular variety. A rational
subalgebra `U ⊇ u` gives the special subvariety `Γ X_U` if `X_U = X ∩ U_ℂ` is not empty. The
comparison with the data of Pink is not formalised. The *defect* of a subvariety is its codimension
in the least special subvariety that contains it; a subvariety of `Y` is *optimal* if every larger
one has larger defect. Subsets of the variety are handled as subsets of `X` stable under `Γ` and
`u_ℂ`. A set *has weight* `δ` if it is cut out by sums of automorphic forms, each sum of one weight
at most `δ`, with Jacobi indices (characters of `P₂`) that agree on `u` and have height at most `δ`.

In an embedding of a cover `Γ₀ \ X` by forms (`Weight`), a set of small weight is a linear section,
so its optimal subvarieties are few and of small degree (`Uniform`). The variety is an open quotient
of this model (`ChangeOfGroup`), so the bounds pass to it. The bounds for heights are proved in
`Heights`. Bounds are terms `σ (s + c)` of a sequence below row `13` of the Ackermann function
(`exists_absorbs_le_ack`); the numerals `c` are crude.
-/

open Set Zariski

namespace MixedShimuraDatum

open GradedShimuraDatum

variable {n s : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)} {Y : Set (Fin n → ℂ)}

namespace IsArithmetic

variable (arithmetic : D.IsArithmetic Γ)
include arithmetic

/-- **Effective Zilber–Pink**, with no bound on `u`. Let `s` bound the graded datum (dimension,
structure constants, logarithmic height of the grading element `w`) and the index of `Γ`. Then every
closed set has some weight `δ`. For each such `δ` it has at most `ack 13 (δ + s + 1)` optimal
subvarieties, and each has at most this weight. -/
theorem encard_isOptimal_le_of_toGraded (size : D.toGraded.SizeLE s)
    (index_le : Γ.relIndex D.aut ≤ s) (hY : D.IsZariskiClosed Γ Y) :
    (∃ δ, D.IsCutOutInWeight Γ δ Y) ∧ ∀ δ, D.IsCutOutInWeight Γ δ Y →
      {Z | D.IsOptimal Γ Y Z}.encard ≤ ack 13 (δ + s + 1) ∧
        ∀ Z, D.IsOptimal Γ Y Z → D.IsCutOutInWeight Γ (ack 13 (δ + s + 1)) Z := by
  obtain ⟨Γ, rfl, _, index_eq⟩ := arithmetic.exists_eq_map
  rw [← index_eq] at index_le
  obtain ⟨σ, hσ, le⟩ := GrowthScale.exists_absorbs_le_ack 11 13
  have absorbs : σ.Absorbs (ack 9) := hσ.of_ack_le (by norm_num)
  refine ⟨?_, fun δ cut => ?_⟩
  · -- A closed set has a degree in an embedding, so a weight, and it is a union of fibres.
    obtain ⟨R, Γ₀, sub, r, z, hz, -⟩ := size.exists_isAutomorphicEmbedding absorbs index_le
    have quotient := isOpenQuotient D hz sub
    obtain ⟨d, degree⟩ := (quotient.isClosed_of_quotient hY).exists_isCutOut
    exact quotient.setOf_eq hY ▸ ⟨_, cutOutInWeight_of_model D hz degree le_rfl⟩
  -- In an embedding for the bound `δ + s` the set `Y` is a linear section, so its optimal
  -- subvarieties are few and of small degree.
  obtain ⟨R, Γ₀, sub, r, z, hz, card_le, linear⟩ :=
    (size.mono (Nat.le_add_left s δ)).exists_isAutomorphicEmbedding absorbs
      (index_le.trans le_add_self)
  set t := δ + s + 11900
  have linear_section : hz.model.IsCutOut univ 1 Y :=
    linear Y ((isCutOutByForms_of_cutOutInWeight D cut).mono sub le_self_add)
  have upstairs : hz.model.FamilySizeLE (σ (t + 821)) {Z | hz.model.IsOptimal _ Y Z} univ :=
    hz.familySizeLE_isOptimal hσ card_le (linear_section.mono le_rfl (σ.one_le t))
  -- So are those in the quotient.
  have quotient := isOpenQuotient D hz sub
  have few := upstairs.of_isOpenQuotient hσ.id_of_ack (card_le.trans (by small)) quotient hY
  have budget {a} (ha : a ≤ σ (t + 900)) : a ≤ ack 13 (δ + s + 1) := ha.trans (le (by omega))
  refine ⟨encard_le_coe_iff_finite_ncard_le.2
    ⟨few.finite, budget (few.ncard_le.trans (by small))⟩, fun Z hZ => ?_⟩
  -- An optimal `Z` has small degree and is a union of fibres, so has small weight.
  have degree : hz.model.IsCutOut univ (σ (t + 844)) Z :=
    (few.small Z hZ).mono (subset_univ _) le_rfl
  rw [← quotient.setOf_eq hZ.isSubvariety.isClosed]
  exact cutOutInWeight_of_model D hz degree (budget (by small [hσ.id_of_ack]))

/-- **Effective Zilber–Pink** for a datum of size at most `s` and a group of index at most `s`. -/
theorem encard_isOptimal_le (size : D.SizeLE s) (index_le : Γ.relIndex D.aut ≤ s)
    (hY : D.IsZariskiClosed Γ Y) :
    (∃ δ, D.IsCutOutInWeight Γ δ Y) ∧ ∀ δ, D.IsCutOutInWeight Γ δ Y →
      {Z | D.IsOptimal Γ Y Z}.encard ≤ ack 13 (δ + s + 1) ∧
        ∀ Z, D.IsOptimal Γ Y Z → D.IsCutOutInWeight Γ (ack 13 (δ + s + 1)) Z :=
  arithmetic.encard_isOptimal_le_of_toGraded size.toGraded index_le hY

/-- **The Zilber–Pink conjecture** for mixed Shimura varieties: a closed subset of `Γ \ X / u_ℂ` has
finitely many optimal subvarieties. -/
theorem finite_isOptimal (hY : D.IsZariskiClosed Γ Y) : {Z | D.IsOptimal Γ Y Z}.Finite := by
  obtain ⟨b, size⟩ := D.toGraded.exists_sizeLE
  obtain ⟨⟨δ, cut⟩, bound⟩ :=
    arithmetic.encard_isOptimal_le_of_toGraded (size.mono le_self_add) le_add_self hY
  exact finite_of_encard_le_coe (bound δ cut).1

/-- The variety `Γ \ X / u_ℂ` is an open quotient, with fibres of dimension `dim u`, of an
irreducible space of the dimension of `X`: a projective model of a cover `Γ₀ \ X`. -/
theorem exists_isOpenQuotient : ∃ C Special F,
    IsOpenQuotient D.domain C Special (D.IsZariskiClosed Γ) (D.IsSpecial Γ) F
      (Module.finrank ℚ D.u) ∧ IsSubvariety C D.domain ∧ Zariski.dim C D.domain = D.dim ∧
      ∀ Y ⊆ D.domain, D.saturation Γ Y = ⋃ μ ∈ Y, F μ := by
  obtain ⟨Γ, rfl, _, -⟩ := arithmetic.exists_eq_map
  obtain ⟨b, size⟩ := D.toGraded.exists_sizeLE
  obtain ⟨R, Γ₀, le, r, z, hz, -⟩ := (size.mono le_self_add).exists_isAutomorphicEmbedding (Γ := Γ)
    (GrowthScale.absorbs_ackermann (by norm_num)) le_add_self
  obtain ⟨irreducible, dim_eq⟩ : hz.model.IsSubvariety D.toGraded.domain ∧
      hz.model.dim D.toGraded.domain = D.toGraded.dim := by
    simpa only [orbit_domain] using hz.isSubvariety_orbit_and_dim_eq isWeaklySpecial_domain
  rw [domain_eq_toGraded, dim_eq_toGraded]
  exact ⟨_, _, _, D.isOpenQuotient hz le, irreducible, dim_eq, fun _ => D.saturation_eq_biUnion⟩

/-- The variety `Γ \ X / u_ℂ` is a noetherian space of finite dimension. -/
theorem isNoetherian : IsNoetherian (D.IsZariskiClosed Γ) D.domain :=
  have ⟨_, _, _, quotient, _⟩ := arithmetic.exists_isOpenQuotient
  quotient.isNoetherian

/-- Special sets are subvarieties, and every subvariety lies in a least special one. -/
theorem hasSpecialClosures : HasSpecialClosures (D.IsZariskiClosed Γ) (D.IsSpecial Γ) :=
  have ⟨_, _, _, quotient, _⟩ := arithmetic.exists_isOpenQuotient
  quotient.hasSpecialClosures

/-- A point of `Γ \ X / u_ℂ` is a subvariety. -/
theorem isSubvariety_saturation {μ} (hμ : μ ∈ D.domain) :
    D.IsSubvariety Γ (D.saturation Γ {μ}) := by
  obtain ⟨_, _, _, quotient, -, -, fibres⟩ := arithmetic.exists_isOpenQuotient
  rw [fibres _ (singleton_subset_iff.2 hμ), biUnion_singleton]
  exact quotient.isSubvariety_fibre hμ

/-- A closed set is stable under `Γ` and `u_ℂ`. -/
theorem saturation_eq (hY : D.IsZariskiClosed Γ Y) : D.saturation Γ Y = Y := by
  obtain ⟨_, _, _, quotient, -, -, fibres⟩ := arithmetic.exists_isOpenQuotient
  rw [fibres _ (quotient.isNoetherian.subset Y hY)]
  exact (quotient.biUnion_subset hY subset_rfl).antisymm quotient.subset_biUnion

/-- The Krull dimension of `Γ \ X / u_ℂ` is `dim X - dim u`. -/
theorem isGreatest_chainLengths :
    IsGreatest (chainLengths (D.IsZariskiClosed Γ) D.domain) (D.dim - Module.finrank ℚ D.u) := by
  obtain ⟨_, _, _, quotient, irreducible, dim_eq, -⟩ := arithmetic.exists_isOpenQuotient
  rw [← dim_eq]
  exact quotient.isGreatest_chainLengths_sub irreducible

end IsArithmetic

/-- **Heights of optimal subvarieties** in a model of a mixed Shimura variety. Equations have *size*
`b` if they are polynomials `F(η, θ)` in the coordinates `θ` and one algebraic number `η`, where `F`
and an equation of `η` are integer polynomials of degree and coefficients at most `b`. For a datum
of size at most `s` and `0 < N ≤ s` there are a group `Λ` of integral automorphisms congruent to `1`
modulo `N`, of index at most `ack 13 (s + 1)` in all of them, and a projective model `θ` of `Λ \ X`
of that size such that:
* the set `Λ (X ∩ U_ℂ)` has equations of size `ack 13 (ω + s + 1)` if the subalgebra `U` is spanned
  by vectors of height at most `ω`;
* for arithmetic `Γ ⊇ Λ`, a closed subset of `Γ \ X / u_ℂ` whose preimage in `Λ \ X` has equations
  of size `b` has at most `ack 13 (b + s + 1)` optimal subvarieties, each with equations of that
  size. -/
theorem SizeLE.exists_isModel_heights {N : ℕ} (small : D.SizeLE s) (pos : 0 < N)
    (N_le : N ≤ s) :
    ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ),
      D.IsArithmetic Λ ∧ Λ.relIndex D.aut ≤ ack 13 (s + 1) ∧
      (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ D.IsModel Λ θ (ack 13 (s + 1)) ∧
      (∀ ω U, D.IsRationalSubalgebra U → U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost ω x} →
        D.IsCutOutOfSize θ (ack 13 (ω + s + 1)) (Λ.translates (D.subdomain U))) ∧
      ∀ Γ, Λ ≤ Γ → D.IsArithmetic Γ → ∀ V b, D.IsZariskiClosed Γ V →
        D.IsCutOutOfSize θ b V →
          {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (b + s + 1) ∧
            ∀ W, D.IsOptimal Γ V W → D.IsCutOutOfSize θ (ack 13 (b + s + 1)) W := by
  obtain ⟨σ, absorbs, le⟩ := GrowthScale.exists_absorbs_le_ack 11 13
  have hσ : σ.Absorbs (ack 9) := absorbs.of_ack_le (by norm_num)
  have s_le : s ≤ σ s := σ.strictMono.le_apply
  -- Take a small theta model `R` of level `N`; it gives the group `Λ` and the coordinates `θ`.
  obtain ⟨R, size : R.SizeLE (σ (s + 10 ^ 4)), rfl : R.N = N⟩ :=
    (small.toGraded.mono s_le).exists_thetaModel hσ pos (N_le.trans s_le)
  have := size.finiteIndex
  -- Each part below costs at most another `10 ^ 4` levels of `σ`, which row `13` allows.
  have budget (b) : σ (b + (s + 10 ^ 4) + 10 ^ 4) ≤ ack 13 (b + s + 1) := le (by omega)
  refine ⟨R.Λ.map (Subgroup.subtype _), R.model.κ, inferInstance, R.model.coords,
    D.isArithmetic_map, D.relIndex_map.trans_le (size.index_le.trans (le (by omega))), ?_,
    isModel_thetaModel R hσ size (le (by omega)),
    fun ω _ => isCutOutOfSize_translates R hσ size (budget ω),
    fun _ Λ_le arithmetic _ b =>
      encard_isOptimal_le_of_isCutOutOfSize R size absorbs (budget b) Λ_le arithmetic⟩
  -- The elements of `Λ` are congruent to `1` modulo `N`.
  rintro _ ⟨γ, hγ, rfl⟩
  exact MonoidHom.mem_congruenceSubgroup_iff.1 (R.Λ_le_level hγ)

end MixedShimuraDatum
