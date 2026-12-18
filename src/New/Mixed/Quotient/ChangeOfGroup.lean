import Lib.GradedDatum.Dictionary
import New.Mixed.Quotient.Uniform

/-!
# Change of group and division by `u`

The Zilber–Pink bounds are proved on a projective model of `Γ₀ \ X`, for a suitable group `Γ₀`.
This file is the step that carries them to the variety `Γ \ X / u_ℂ` of
`Definitions.Shimura.Mixed`, where `Γ ⊇ Γ₀` is any arithmetic group. A datum `D` is
a Lie lattice `P = P₀ ⊕ P₁ ⊕ P₂`, the parts of Hodge weights `0`, `-1`, `-2` in Pink's datum, with a
rational subspace `u ⊆ P₂`. The part `P₂` gives the torus fibres, and `u` a subtorus that is divided
out: for `u = P₂`, a `𝔾_m`-torsor over a family of abelian varieties becomes that family. Without
`u` the datum is a graded datum `G` with the same domain `X` of Hodge cocharacters.

Subsets of quotients are handled as stable subsets of `X`; the closed ones are zero sets of sums of
automorphic forms. Main result (`isOpenQuotient`): if forms `z` embed `Γ₀ \ X` in projective space
(`IsAutomorphicEmbedding`), the map to `Γ \ X / u_ℂ` is open, has fibres of pure dimension `dim u`
and respects special subvarieties. Indeed the sets `Γ (μ + u_ℂ)` and `Γ X_U` have the form `Γ S`
with `S` weakly special, and `Γ S` is a finite union of sets `Γ₀ γ S`, which are subvarieties of the
model of the dimension of `S`. Used in `Heights` and `Main`.
-/

open Matrix Set Zariski

variable {n : ℕ} {Y : Set (Fin n → ℂ)}

/-- Let `z` embed `Γ₀ \ X`, let `Γ₀ ≤ Γ`, and let `S` be weakly special of dimension `d`. Then `Γ S`
is closed in the model, and each of its components is a set `Γ₀ γ S`, of dimension `d`. -/
theorem GradedShimuraDatum.ThetaModel.IsAutomorphicEmbedding.isUnionOf_orbit
    {D : GradedShimuraDatum n} {R : D.ThetaModel} {Γ Γ₀ : Subgroup D.aut} {δ d ι z S} [Fintype ι]
    (hz : R.IsAutomorphicEmbedding Γ₀ δ (ι := ι) z) (le : Γ₀ ≤ Γ) (hS : D.IsWeaklySpecial S d) :
    IsUnionOf hz.model.IsClosed (fun Y => hz.model.dim Y = d ∧ ∃ γ : D.aut, Y = orbit Γ₀ (γ • S))
      (orbit Γ S) := by
  -- The translates `γ S` are weakly special of dimension `d`.
  have := hz.finiteIndex
  refine hz.model.isNoetherian.isUnionOf_orbit le fun γ _ => ?_
  obtain ⟨subvariety, dim_eq⟩ := hz.isSubvariety_orbit_and_dim_eq (hS.smul γ)
  exact ⟨subvariety, dim_eq, γ, rfl⟩

namespace MixedShimuraDatum

open GradedShimuraDatum

variable (D : MixedShimuraDatum n) {Γ Γ₀ : Subgroup D.toGraded.aut}

local notation "G" => D.toGraded
/-- The group `Γ` as a group of integer matrices. -/
local notation "Γ'" => Γ.map (Subgroup.subtype _)

/-- A point `μ` is equivalent to the points `γ (1 + ad t) μ` with `γ ∈ Γ` and `t ∈ u_ℂ`. These form
the set `Γ (μ + u_ℂ)`, and the saturation of `Y` is the union of these sets over `μ ∈ Y`. -/
theorem saturation_eq_biUnion (subset : Y ⊆ (G).domain) :
    D.saturation Γ' Y = ⋃ μ ∈ Y, orbit Γ (coset D.u μ) := by
  -- On the domain `1 + ad t` is the translation by `t`.
  simp only [Set.ext_iff, mem_iUnion, exists_prop]
  refine fun ν => exists_congr fun μ => and_congr_right fun hμ => ?_
  have translation (γ : (G).aut) {t} (ht : t ∈ D.u.complexSpan) :
      (γ.1.1.map (↑) * (1 + (G).ad ℂ t)) *ᵥ μ = γ • (μ + t) := by
    rw [← mulVec_mulVec, add_mulVec, one_mulVec, ad_mulVec, lie_eq_left_of_mem_gradedPiece_two
      (domain_subset_periodPoints (subset hμ))
      (piBaseChange_le_gradedPiece (u_le_gradedPiece_two D) ht)]
    rfl
  refine exists_mem_image.trans <| exists_congr fun γ => and_congr_right fun _ =>
    ⟨fun ⟨t, ht, eq⟩ => ?_, fun ⟨ξ, hξ, eq⟩ => ?_⟩
  · exact ⟨μ + t, by simpa [coset], (eq.trans (translation γ ht)).symm⟩
  · have shifted : ν = γ • (μ + (ξ - μ)) := by rwa [add_sub_cancel, eq_comm]
    exact ⟨ξ - μ, hξ, shifted.trans (translation γ hξ).symm⟩

/-- A set `Y` is special if and only if it is the union `Γ X_U` of the `Γ`-translates of a nonempty
subdomain `X_U = X ∩ U_ℂ`, for a rational subalgebra `U ⊇ u`. -/
theorem special_iff :
    letI := (G).toLieLattice
    D.IsSpecial Γ' Y ↔ ∃ U, U.IsSubalgebra ∧ D.u ≤ U ∧ ((G).subdomain U).Nonempty ∧
      Y = orbit Γ ((G).subdomain U) := by
  refine exists_congr fun U => and_congr_right fun _ => and_congr_right fun u_le => ?_
  -- The saturation of `X_U` is the union of the `Γ (μ + u_ℂ)` over `μ ∈ X_U`. As
  -- `u ⊆ U`, this union is `Γ X_U`.
  have saturated : D.saturation Γ' ((G).subdomain U) = orbit Γ ((G).subdomain U) :=
    (saturation_eq_biUnion D fun _ => And.left).trans
      (biUnion_orbit_coset (u_le_gradedPiece_two D) u_le le_rfl subset_orbit)
  rw [subdomain_eq_toGraded D, saturated]

variable {R : D.toGraded.ThetaModel} {δ : ℕ} {ι : Type} [Fintype ι]
  {z : (Fin n → ℂ) → ι → ℂ} (hz : R.IsAutomorphicEmbedding Γ₀ δ z)

/-- **From degree to weight.** Let `Y` be cut out in degree `d` in an embedding `z` of
size `δ`. The union of the fibres `Γ (μ + u_ℂ)` that lie in `Y` is cut out by equations of
weight at most `2 ^ (δ² d)`. One factor `δ` bounds the weight of `z`, and the other the index of its
group, which bounds the power whose trace is taken. -/
theorem cutOutInWeight_of_model {d ω} (hY : hz.model.IsCutOut univ d Y)
    (hω : 2 ^ (δ * (δ * d)) ≤ ω) :
    D.IsCutOutInWeight Γ' ω {μ | orbit Γ (coset D.u μ) ⊆ Y} :=
  have := hz.finiteIndex
  cutOutInWeight_setOf D (hz.isCutOutByForms_of_model hY) (by grw [hz.index_le, hω])

/-- A point `μ` of the domain outside a closed set `Y` of the quotient is separated from it by a
hypersurface of the model that is a union of fibres `Γ (ν + u_ℂ)`. -/
theorem exists_isHypersurface_of_closed {μ} (le : Γ₀ ≤ Γ)
    (hY : D.IsZariskiClosed Γ' Y) (hμ : μ ∈ (G).domain) (notMem : μ ∉ Y) :
    ∃ H, IsHypersurface hz.model.IsClosed H ∧
      (∀ ν ∈ H, orbit Γ (coset D.u ν) ⊆ H) ∧ Y ⊆ H ∧ μ ∉ H := by
  -- Take an equation `g` of `Y` that is nonzero at `μ`. It has the zeros of an eigenform
  -- `f`, a sum of forms on which the shifts by `u_ℂ` act by one character.
  obtain ⟨g, hg, zero, ne⟩ := ((closed_iff_zeros D).1 hY).2 μ hμ notMem
  obtain ⟨δ, small⟩ := mem_equations_iff.1 hg
  obtain ⟨k, -, ψ, f, eigen, zeros_eq : (G).zeros g = (G).zeros f⟩ := D.mem_equationsLE_iff.1 small
  have hypersurface : IsHypersurface hz.model.IsClosed ((G).zeros f) := hz.isHypersurface
    (automorphicForms_le_automorphicForms le le_rfl (eigenforms_le eigen))
  rw [zeros_eq] at zero ne
  exact ⟨(G).zeros f, hypersurface,
    fun _ => orbit_coset_subset_zeros (u_le_gradedPiece_two D) eigen, zero, ne⟩

/-- **Change of group and division by `u`.** Let the forms `z` embed `Γ₀ \ X` in projective space,
and let `Γ₀ ≤ Γ`. Then the variety `Γ \ X / u_ℂ` is an open quotient of this model
(`IsOpenQuotient`):
* the fibres `Γ (μ + u_ℂ)` are closed, and their components have dimension `dim u`;
* the map is open: the fibres that lie in a closed set form a closed set of the quotient;
* closed sets of the quotient are cut out by hypersurfaces that are unions of fibres;
* a special set of the quotient has special components, and is the union of the fibres through a
  special set of the model;
* if a special set of the model contains a component of a fibre, the fibres through it form a
  special set of the quotient, of no larger dimension.

So dimensions drop by `dim u`, and the components in the model of an optimal subvariety are
optimal (`IsOpenQuotient.isOptimal_of_isComponent`). -/
theorem isOpenQuotient (le : Γ₀ ≤ Γ) :
    IsOpenQuotient (G).domain hz.model.IsClosed ((G).IsSpecialSubvariety Γ₀)
      (D.IsZariskiClosed Γ') (D.IsSpecial Γ')
      (orbit Γ <| coset D.u ·) (Module.finrank ℚ D.u) := by
  have hu := u_le_gradedPiece_two D
  let F (μ) := orbit Γ (coset D.u μ)
  -- The fibre of `γ ν` holds the coset of `ν`.
  have symm {μ ξ} : ξ ∈ F μ → μ ∈ F ξ := by
    rintro ⟨γ, hγ, ν, hν, rfl⟩
    simp only [F, ← act_image_coset hu γ, orbit_image hγ]
    exact subset_orbit (by simpa [coset] using neg_mem hν.out)
  -- If `u ⊆ U`, the fibres through `Γ₀ X_U` form the set `Γ X_U`.
  have union_eq {U} (u_le : D.u ≤ U) :
      ⋃ μ ∈ orbit Γ₀ ((G).subdomain U), F μ = orbit Γ ((G).subdomain U) :=
    biUnion_orbit_coset hu u_le subset_orbit (subset_orbit.trans_eq (orbit_orbit le))
  -- If `Γ₀ X_U` contains a component of a fibre, so a coset, then `u ⊆ U`.
  have u_le {U ν Y} (hν : ν ∈ (G).domain) (hY : hz.model.IsComponent Y (F ν))
      (subset : Y ⊆ orbit Γ₀ ((G).subdomain U)) : D.u ≤ U := by
    obtain ⟨-, γ, rfl⟩ := (hz.isUnionOf_orbit le (isWeaklySpecial_coset hu hν)).of_isComponent Y hY
    rw [act_image_coset hu] at subset
    exact le_of_coset_subset hu (subset_orbit.trans subset)
  exact { hz.model.isNoetherian, hz.hasSpecialClosures with
    self_mem μ := subset_orbit (by simp [coset])
    mem_symm := symm
    isUnionOf_fibre μ hμ :=
      (hz.isUnionOf_orbit le (isWeaklySpecial_coset hu hμ)).mono fun _ => And.left
    isClosed_setOf Y hY :=
      have ⟨_, cut⟩ := hY.exists_isCutOut
      closed_of_cutOutInWeight (cutOutInWeight_of_model D hz cut le_rfl)
    exists_isHypersurface hW :=
      ⟨((closed_iff_zeros D).1 hW).1, fun _ => exists_isHypersurface_of_closed D hz le hW⟩
    of_special T hT := by
      -- The set is `Γ X_U`, the union of the fibres through `Γ₀ X_U`.
      obtain ⟨U, hU, u_le, ⟨μ, hμ⟩, rfl⟩ := (special_iff D).1 hT
      have union := hz.isUnionOf_orbit le (isWeaklySpecial_subdomain hU hμ)
      -- A component is a set `Γ₀ γ X_U = Γ₀ X_(γ U)`.
      have special (γ : (G).aut) :
          (G).IsSpecialSubvariety Γ₀ (orbit Γ₀ (γ • (G).subdomain U)) :=
        ⟨γ • U, isSubalgebra_smul γ hU, ⟨γ • μ, (smul_subdomain γ).le (smul_mem_smul_set hμ)⟩,
          by rw [smul_subdomain]⟩
      refine ⟨union.mono ?_, orbit Γ₀ ((G).subdomain U), ⟨U, hU, ⟨μ, hμ⟩, rfl⟩,
        (union_eq u_le).symm⟩
      rintro _ ⟨-, γ, rfl⟩
      exact special γ
    special_biUnion := by
      rintro _ ⟨U, hU, ⟨μ, hμ⟩, rfl⟩ ν hν Y hY subset
      replace u_le : D.u ≤ U := u_le hν hY subset
      -- The set `Γ₀ X_U` and the components of `Γ X_U` have the dimension of `X_U`.
      have weakly := isWeaklySpecial_subdomain hU hμ
      obtain ⟨-, dim_eq⟩ := hz.isSubvariety_orbit_and_dim_eq weakly
      obtain ⟨-, components⟩ := hz.isUnionOf_orbit le weakly
      have dim_le : hz.model.dim (orbit Γ ((G).subdomain U)) ≤
          hz.model.dim (orbit Γ₀ ((G).subdomain U)) :=
        hz.model.isNoetherian.dim_le_of_forall fun S hS => (components S hS).1.trans_le dim_eq.ge
      rw [union_eq u_le, special_iff D]
      exact ⟨⟨U, hU, u_le, ⟨μ, hμ⟩, rfl⟩, dim_le⟩ }

end MixedShimuraDatum
