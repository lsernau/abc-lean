import Lib.GradedDatum.Form
import Lib.GradedDatum.EmbeddingLevel
import New.Mixed.ThetaModel.Heisenberg
import Lib.MixedDomain.Model.SpecialStructure
import New.Mixed.Optimal

/-!
# The theta model of a graded Shimura datum

This folder carries the Zilber–Pink theorem for theta towers (`New.Mixed.Optimal`) over to the
mixed Shimura varieties of `Definitions.Shimura.Mixed`: any datum, any arithmetic group, closed sets
defined by automorphic forms. In reading
order: this file gives a projective model; `Series`, `Forms`, `FewForms` and `Weight` compare the
weight of forms with degree in it; `Uniform` proves the bounds on a model; `ChangeOfGroup`
and `Heights` pass to any group; `Main` has the main theorems.

Here `D` is a graded Shimura datum: a Lie lattice `P = P₀ ⊕ P₁ ⊕ P₂` of rank `n`, the parts of Hodge
weights `0`, `-1`, `-2` of a mixed Shimura datum, with a domain `X ⊆ P_ℂ` of Hodge cocharacters `μ`,
on which an integral automorphism `γ` acts as `γ • μ`. A subalgebra `U` has the special subdomain
`X_U = X ∩ U_ℂ`. For `𝔤𝔩₂ ⊕ ℚ² ⊕ ℚ` the quotients of `X` by neat groups are `𝔾_m`-torsors over
families of elliptic curves.
Main result (`GradedShimuraDatum.SizeLE.exists_thetaModel`): for small `D` and small `N > 0`
there is a group `Λ` of level `N` and small index such that theta functions embed `Λ \ X`. Embed `X`
in the domain of a Heisenberg datum (Pink), and take there a group `Γ` whose own level `M` is a
multiple of a large factorial.
An element `a` of `Γ` that takes one point of the image of `X` into the image
preserves the image. Indeed, on `𝔢` and on `V`, the reflection `ρ` in the part of the image of `P`
is an isometry of the Hodge forms at both points and has small denominator. For the linear
part `a₀ ≡ 1` modulo `M` of `a`, the
commutator `a₀⁻¹ ρ a₀ ρ` is then an integral isometry that is `1` modulo `3`, so `1` by Minkowski's
lemma. These elements act on `X` as the group `Λ`.

## Terms

* three forms of a datum: a `MixedShimuraDatum` is `P₀ ⊕ P₁ ⊕ P₂` with a subspace `u ⊆ P₂`; a
  `GradedShimuraDatum` forgets `u`; it embeds in a `PolarizedMixedDatum`, for which the theorem is
  proved. There the Lie algebra is `ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, with the graded parts `ℚ w ⊕ 𝔢`, `V` and `W`.
* Heisenberg datum (`ambientDatum`): a mixed datum whose variety is a torus torsor over a power of
  the universal abelian variety, over Siegel space times another hermitian domain.
* ambient tower (`ambient`): an embedding of that variety by products `θ` of theta functions and
  coordinates of the pure Shimura variety below (a *theta tower*). Its group is `Γ`.
* level `N` (`D.level N`): congruent to `1` modulo `N`. The level `N` of `Λ` is prescribed; the
  level `M` of `Γ`, which constrains only linear parts, is chosen much more divisible.
* restricts (`RestrictsTo`): an ambient automorphism `a` restricts to `γ` if the embedding
  intertwines them, `γ` keeps the component in its kernel, and `a` fixes a certain central element
  of the image algebra. So `a` determines `γ`, and acts on the image of `X` as `γ` does on `X`.
* theta model (`ThetaModel`): an embedding of `X` with an ambient tower and the group `Λ` of the `γ`
  to which some `a ∈ Γ` restricts. The quasi-projective variety `model` is `Λ \ X` with the
  coordinates `θ`.
* size (`SizeLE b`): `b` bounds the numbers that define the object. For `D` these are the rank, the
  structure constants and the grading element; for an embedding, both data and its matrices; for a
  theta model, the embedding, the constants of the tower (`ConstantsLE`) and the index of `Λ`; for
  `model`, the number of coordinates and the equations. The size of an embedding by forms
  (`FewForms`) includes that of its theta model.
* small: at most `σ (s + c)` for a numeral `c`, when the data are at most `σ s`. Here `σ` is a
  fast-growing sequence, a *scale* (`GrowthScale`); `σ.Absorbs (ack 9)` says that applying row 9
  of the Ackermann function costs one step in `s`. The numerals are crude and immaterial.
* orbit: `Zariski.orbit Γ S` is the union `Γ S` of the translates of `S`.
-/

open Matrix Module Set
open scoped Pointwise

noncomputable section

/-! ### Construction -/

namespace GradedShimuraDatum

variable {n : ℕ} {D : GradedShimuraDatum n} {σ : GrowthScale} {s N : ℕ} {μ ν : Fin n → ℂ}
  {U : Submodule ℚ (Fin n → ℚ)} {Y Z : Set (Fin n → ℂ)}

variable (D) in
/-- A theta model of `D`: an embedding of the domain `X` in that of a Heisenberg datum and a theta
tower on this datum with group `Γ`. The automorphisms of `D` that are induced by (restrictions of)
elements of `Γ` form a group `Λ` of level `N`, and `Λ \ X` injects into the quotient by
`Γ`. So the ambient theta functions are projective coordinates on `Λ \ X`, as the theta
nulls are on a Shimura subvariety of a Siegel modular variety. -/
structure ThetaModel extends D.Embedding where
  /-- The theta tower of the Heisenberg datum; it gives the ambient group and projective model. -/
  ambient : toEmbedding.ambientDatum.ThetaTower
  /-- The elements of `Λ` are congruent to `1` modulo `N`. -/
  N : ℕ
  /-- The embedding has *depth* `N`: a vector of `P₁ ⊕ P₂` whose ambient image is integral is `2 N`
  times an integral vector of `P₁ ⊕ P₂`, as for the map `x ↦ x / (2 N)` on `P₂ = ℚ`. So integral
  translations along the image of `X` come from automorphisms of level `N`. -/
  isDeep : toEmbedding.IsDeep N
  /-- An element `a` of the ambient group that takes one point of the image of `X` into the image
  *restricts* to an automorphism `γ` of level `N`: the embedding intertwines `γ` and `a`. -/
  exists_mem_level : ∀ a ∈ ambient.Γ, ∀ μ ∈ D.domain, ∀ ν ∈ D.domain,
    a • toEmbedding μ = toEmbedding ν → ∃ γ ∈ D.level N, toEmbedding.RestrictsTo a (γ • ·)

namespace ThetaModel

variable (R : D.ThetaModel)

/-- The group of integral automorphisms of `D` whose quotient is embedded: the restrictions of the
elements of the ambient group `Γ`. -/
def Λ : Subgroup D.aut where
  carrier := {γ | ∃ a ∈ R.ambient.Γ, R.RestrictsTo a (γ • ·)}
  mul_mem' := fun ⟨_, ha, h⟩ ⟨_, ha', h'⟩ => ⟨_, mul_mem ha ha', h.mul h' fun _ => (mul_smul ..) ..⟩
  one_mem' := ⟨1, one_mem _, by constructor <;> simp [one_smul]⟩
  inv_mem' := fun ⟨_, ha, h⟩ => ⟨_, inv_mem ha, h.inv (by simp [← mul_smul, one_smul])⟩

/-- The group `Λ` has level `N`, as restrictions are unique. -/
theorem Λ_le_level : R.Λ ≤ D.level R.N := fun γ ⟨a, ha, restricts⟩ => by
  obtain ⟨β, hβ, same⟩ := R.exists_mem_level a ha _ basePoint_mem _
    (act_mem_domain γ basePoint_mem) (restricts.toFun_apply basePoint_mem).symm
  rwa [restricts.unique same]

/-- The translates of the image of `X` have the same cone as the image. -/
theorem cone_orbit_image :
    R.ambient.model.cone (Zariski.orbit R.ambient.Γ (R.toFun '' D.domain)) =
      coneOver (R.ambient.θ ∘ R.toFun) D.domain :=
  (PolarizedMixedDatum.ThetaTower.cone_orbit R.mapsTo.image_subset).trans (coneOver_image ..)

/-- The quasi-projective model of `Λ \ X`: the ambient theta coordinates, composed with the
embedding of `X`. Two points have proportional coordinates exactly if they lie in one orbit of `Λ`
(`proportional_iff`). -/
def model : QuasiProjectiveModel (Fin n → ℂ) where
  κ := R.ambient.model.κ
  carrier := D.domain
  coords μ := R.ambient.θ (R.toFun μ)
  ne_zero _ hμ := R.ambient.model.ne_zero _ (R.mapsTo hμ)
  locallyClosed := by
    -- The image of `X` is special, so its translates form a closed subset of the ambient model.
    have closed := (R.ambient.isSubvariety_and_dim_smul_specialSubdomain
      (R.toFun_mem_specialSubdomain_imageAlgebra basePoint_mem)).1.isClosed
    rw [← R.image_domain] at closed
    simpa only [QuasiProjectiveModel.ideal, R.cone_orbit_image] using! closed.isZariskiOpenIn_cone

/-- The preimage of a set that is cut out in degree `δ` over `K` in the ambient model is cut out by
the same equations in the theta model. -/
theorem isCutOut_preimage {K δ W} (hW : R.ambient.model.IsCutOut K δ W) :
    R.model.IsCutOut K δ (D.domain ∩ R.toFun ⁻¹' W) := by
  obtain ⟨𝒢, bound, rfl⟩ := hW
  refine ⟨𝒢, bound, Set.ext fun μ => and_congr_right fun hμ => ?_⟩
  -- A point and its image have the same coordinates, so the same ideal.
  have same : R.model.ideal {μ} = R.ambient.model.ideal {R.toFun μ} :=
    congrArg (MvPolynomial.vanishingIdeal ℂ)
      (by simp [coneOver, model, PolarizedMixedDatum.ThetaTower.model])
  exact same ▸ and_iff_right (R.mapsTo hμ)

/-- The theta model has size at most `b`; the effective bounds for its equations and forms depend on
`b` only. -/
structure SizeLE (b : ℕ) : Prop where
  /-- The two data and the rational matrices of the embedding have entries of logarithmic height at
  most `b`. -/
  embedding : R.toEmbedding.SizeLE b
  /-- The constants of the reduction theory, heights and level covers of the tower are at most
  `b`. -/
  constantsLE : R.ambient.ConstantsLE b
  /-- The group `Λ` has finite index in the group of integral automorphisms. -/
  finiteIndex : R.Λ.FiniteIndex
  /-- This index is at most `b`. -/
  index_le : R.Λ.index ≤ b

/-- A theta model of size `σ s` has at most `σ t` coordinates, at every level `t ≥ s`. -/
theorem SizeLE.card_le {R : D.ThetaModel} (size : R.SizeLE (σ s)) (t) (ht : s ≤ t := by omega) :
    Fintype.card R.model.κ ≤ σ t :=
  σ.le_size_of_level_le size.constantsLE.card_le ht

end ThetaModel

/-- **Small theta models exist.** Let `σ s` bound the dimension, the structure constants and the
height of the grading element of `D`, for a scale `σ` that absorbs the Ackermann function `ack 9`.
For every `0 < N ≤ σ s` some arithmetic group `Λ` of level `N` has a quasi-projective model of
`Λ \ X` by theta functions (`ThetaModel`) of size at most `σ (s + 10 ^ 4)`; this bounds its
constants and the index of `Λ` in the integral automorphisms. -/
theorem SizeLE.exists_thetaModel (hσ : σ.Absorbs (ack 9)) (size : D.SizeLE (σ s)) (pos : 0 < N)
    (hN : N ≤ σ s) : ∃ R : D.ThetaModel, R.SizeLE (σ (s + 10 ^ 4)) ∧ R.N = N := by
  -- Take a small symplectic sum `H` of depth `N`, on which `P₀` acts through `P₁`, and the
  -- semisimple factor `S` of `P` that this action does not see (the pure factor). Bounded towers
  -- exist over algebras that are quasi-split at all primes, so extend the scalars of `S` to a
  -- suitable totally real field. The offsets of `s` are those of the lemmas used; only their order
  -- matters, and `small` compares them.
  obtain ⟨H₀, H₀_size : H₀.SizeLE (σ (s + 900))⟩ := size.exists_symplecticSum hσ.id_of_ack
  obtain ⟨H, deep : H.IsDeep N, H_size : H.SizeLE (σ (s + 2000))⟩ :=
    H₀_size.exists_isDeep hσ.id_of_ack pos (by small)
  obtain ⟨S, pure : S.IsPure, S_size, pointed⟩ := size.exists_isPure hσ.id_of_ack
  obtain ⟨E, -, diagonal, special : E.datum.IsSmallWithSpecialBasePoint (σ (s + 1900)), split⟩ :=
    pointed.exists_weilRestriction_isQuasiSplitAtAllPrimes (hσ.of_ack_le (by omega))
  -- These choices are bounded by `σ (s + 2000)`. So they define a small embedding `e`.
  let e : D.Embedding := ⟨H, S, pure, E⟩
  have le {t} (ht : t ≤ s + 2000 := by omega) : σ t ≤ σ (s + 2000) := σ.mono ht
  have e_size : e.SizeLE (σ (s + 3500)) := e.sizeLE hσ.id_of_ack (size.mono le) H_size
    (S_size.mono le) (special.sizeLE.mono le) (diagonal.mono le)
  -- Take a small tower `𝒯` of very divisible level (`multiple`). Its group holds all pairs of a
  -- symplectic and a pure automorphism of level `L` (`pairs`).
  let L := (σ (s + 3901)).factorial
  have large : e.SizeLE (σ (s + 3900)) := e_size.mono (by small)
  obtain ⟨𝒯, bounded : 𝒯.ConstantsLE (σ (s + 3901)),
      multiple : (σ (s + 3900)).factorial ∣ 𝒯.pureTower.M.val,
      pairs : ∀ δ ∈ symplecticGroup.congruenceSubgroup _ L, ∀ ε ∈ E.datum.congruenceSubgroup L,
        (PolarizedMixedDatum.universalFamilyAut δ ε).heisenberg _ ∈ 𝒯.Γ⟩ :=
    PolarizedMixedDatum.exists_thetaTower_heisenberg_constantsLE (special.mono (by small))
      (E.isFaithful pure.isFaithful) split
      ((Fintype.card_fin _).trans_le large.g_le) hσ large.datum
  -- The level of the tower is so divisible that an element of its group that takes one image point
  -- to another restricts to an automorphism of `D` of level `N`.
  let R : D.ThetaModel :=
    { toEmbedding := e, ambient := 𝒯, N, isDeep := deep
      exists_mem_level a ha μ hμ ν hν moved :=
        e_size.exists_restrictsTo hσ.id_of_ack pos (by small) multiple ha hμ hν moved deep }
  -- All automorphisms of level `N'` extend to the group of the tower; the second factor of `N'`
  -- clears the denominators of `e`. This bounds the index of the group `Λ` of the restrictions.
  let N' := L * (2 ^ σ (s + 3500 + 211)).factorial ^ 2
  have level_le : D.level N' ≤ R.Λ := fun _ =>
    e_size.exists_restrictsTo_of_mem_level hσ.id_of_ack (Nat.dvd_factorial four_pos (by small))
      pairs
  have : NeZero N' := ⟨by positivity⟩
  have index_le := calc R.Λ.index
    _ ≤ (D.level N').index := Subgroup.index_antitone level_le
    _ ≤ N' ^ Fintype.card (Fin n) ^ 2 := (MonoidHom.index_congruenceSubgroup_mem_Icc this.pos).2
    _ ≤ σ (s + 4000) := by
      unfold N' L
      rw [Fintype.card_fin]
      small [size.dim_le]
  exact ⟨R,
    { embedding := e_size.mono (by small)
      constantsLE := bounded.mono (by small)
      finiteIndex := Subgroup.finiteIndex_of_le level_le
      index_le := index_le.trans (by small) }, rfl⟩

namespace ThetaModel

variable (R : D.ThetaModel)

theorem SizeLE.mono {R : D.ThetaModel} {b b' : ℕ} (size : R.SizeLE b) (le : b ≤ b') : R.SizeLE b' :=
  ⟨size.embedding.mono le, size.constantsLE.mono le, size.finiteIndex, size.index_le.trans le⟩

/-! ### Orbits -/

/-- The orbits of the ambient group `Γ` meet the image of `X` in orbits of `Λ`: the image of a point
of `X` lies in `Γ` times the image of `Y ⊆ X` exactly if the point lies in `Λ Y`. -/
theorem inter_preimage_orbit (subset : Y ⊆ D.domain) :
    D.domain ∩ R.toFun ⁻¹' Zariski.orbit R.ambient.Γ (R.toFun '' Y) = Zariski.orbit R.Λ Y := by
  apply Subset.antisymm
  · -- An element `a` that takes one image point to another restricts to some `γ ∈ Λ`.
    rintro ν ⟨hν, a, ha, _, ⟨μ, hμ, rfl⟩, moved⟩
    obtain ⟨γ, -, restricts⟩ := R.exists_mem_level a ha μ (subset hμ) ν hν moved
    have image_eq : R.toFun (γ • μ) = R.toFun ν := (restricts.toFun_apply (subset hμ)).trans moved
    exact ⟨γ, ⟨a, ha, restricts⟩, μ, hμ, R.injOn (act_mem_domain γ (subset hμ)) hν image_eq⟩
  · -- Every `γ ∈ Λ` is the restriction of an element `a` of the ambient group.
    rintro _ ⟨γ, ⟨a, ha, restricts⟩, μ, hμ, rfl⟩
    exact ⟨act_mem_domain γ (subset hμ), a, ha, _, ⟨μ, hμ, rfl⟩,
      (restricts.toFun_apply (subset hμ)).symm⟩

/-- Two points of `X` have proportional theta coordinates if and only if they lie in one orbit of
`Λ`. -/
theorem proportional_iff (hμ : μ ∈ D.domain) (hν : ν ∈ D.domain) :
    Proportional (R.model.coords μ) (R.model.coords ν) ↔ ∃ γ ∈ R.Λ, ν = γ • μ := by
  -- In the ambient model proportional coordinates mean one orbit of the ambient group. These orbits
  -- meet the image of `X` in the orbits of `Λ`.
  have orbits := R.inter_preimage_orbit (singleton_subset_iff.2 hμ)
  calc _ ↔ ∃ a ∈ R.ambient.Γ, R.toFun ν = a • R.toFun μ :=
        R.ambient.proportional_iff (R.mapsTo hμ) (R.mapsTo hν)
    _ ↔ ∃ γ ∈ R.Λ, ν = γ • μ := by simpa [hν, eq_comm] using Set.ext_iff.1 orbits ν

/-- The theta coordinates of `μ` and of `γ μ` are proportional, for `γ ∈ Λ`. -/
theorem proportional_act {γ} (hγ : γ ∈ R.Λ) (hμ : μ ∈ D.domain) :
    Proportional (R.model.coords μ) (R.model.coords (γ • μ)) :=
  (R.proportional_iff hμ (act_mem_domain γ hμ)).2 ⟨γ, hγ, rfl⟩

/-! ### Sizes -/

variable (hσ : σ.Absorbs (ack 9)) (size : R.SizeLE (σ s))
include hσ size

/-- Let the theta model `R` have size at most `σ s` (`size`), for a scale `σ` that absorbs `ack 9`,
and let the subalgebra `U` be spanned by integral vectors with entries at most `σ s`. Then the
translates of the image of `X_U` are cut out in the ambient model by equations of size
`σ (s + 353)`: this bounds the degrees and the size of the algebraic coefficients. -/
theorem hasEquationsOfSize_orbit (hU : U.IsSubalgebra) (spanned : U.SpanSizeLE (σ s)) :
    R.ambient.model.HasEquationsOfSize (σ (s + 353))
      (Zariski.orbit R.ambient.Γ (R.toFun '' D.subdomain U)) := by
  -- The image is the subdomain of the image of `U`, which has small generators.
  rw [R.image_specialSubdomain hU]
  obtain empty | nonempty := (PolarizedMixedDatum.specialSubdomain (R.map hU)).eq_empty_or_nonempty
  · rw [empty, Zariski.orbit, Set.smul_empty]
    exact QuasiProjectiveModel.isCutOut_empty
      (Size.mem_smallPolyRoots_of_mem_smallPolyValues Size.one_mem_smallPolyValues)
  exact (size.constantsLE.mono (σ.mono (by omega))).hasEquationsOfSize_special hσ
    ⟨R.map hU, nonempty, size.embedding.spanSizeLE_map hσ.id_of_ack hU spanned, rfl⟩

/-- Let the theta model `R` have size at most `σ s` (`size`), for a `GrowthScale` `σ` on which
applying `ack 9` costs one level (`hσ`). Then its model `Λ \ X` has size at most `g = σ (s + 1000)`:
at most `g` coordinates, and a cone given by equations and inequations of degree at most `g` whose
coefficients are roots of integer polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`.
The numeral `1000` is crude; it exceeds the `353` of `hasEquationsOfSize_orbit`. -/
theorem sizeLE_model : R.model.SizeLE (σ (s + 1000)) := by
  let P := R.ambient.model
  have ambient : P.SizeLE (σ (s + 1000)) :=
    (size.constantsLE.sizeLE_model hσ).mono (σ.mono (by omega))
  -- The domain is `X_U` for the whole Lie algebra `U`, so the translates `Z` of its image have
  -- small equations.
  let Z := Zariski.orbit R.ambient.Γ (R.toFun '' D.domain)
  have equations : P.HasEquationsOfSize (σ (s + 1000)) Z := by
    simpa [subdomain] using (R.hasEquationsOfSize_orbit hσ size Submodule.isSubalgebra_top
      Submodule.spanSizeLE_top).of_le (σ.mono (by omega))
  have same : R.model.cone R.model.carrier = P.cone Z := R.cone_orbit_image.symm
  refine ⟨ambient.card_le, ?_⟩
  rw [same]
  exact (equations.sizeLE ambient).locallyClosed

end ThetaModel

end GradedShimuraDatum
