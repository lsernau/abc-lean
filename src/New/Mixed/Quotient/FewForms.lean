import New.Mixed.Quotient.Forms

/-!
# Embeddings by automorphic forms

The coordinates `θ` of a theta model `R` embed `Λ \ X`, so they do not separate the orbits of a
smaller group `Γ` of finite index, which need not be a congruence subgroup. `Weight` embeds `Γ \ X`
by forms for `Γ`, as one passes from a modular curve to a cover by modular forms for the smaller
group; this file shows that few forms are needed. A *sum of forms* (`automorphicForms Γ (k, δ)`) is
a linear combination of forms of weight `k` whose Jacobi indices may differ and have *size* at most
`δ`: entries `a / b` with `|a| + b ≤ 2 ^ δ`. An *automorphic embedding* `z`
(`IsAutomorphicEmbedding`), *embedding* for short, is a family, perhaps infinite, of sums of forms
of one weight that separates the orbits of `Γ` and contains at each point a *column* `t θ` with
`t ≠ 0` there (`RefinesCoords`). The example is a matrix `θ ⊗ ψ = (θ_i ψ_o)`. Bounds are terms `σ s`
of a fast-growing sequence (`GrowthScale`); the numerals added to `s` are crude.

Main result (`IsAutomorphicEmbedding.exists_spanning_columns`): few columns of an embedding `θ ⊗ ψ`
span all its coordinates, and so are an embedding too. Forms have moderate growth, so an embedding
is a linear system of sections (`isLinearSystem`), and by Siegel's count the degree `d` forms in it
span `O(d ^ dim X)` dimensions (`Lib.MixedDomain.Model.Degree`). The cone of a finite embedding is
closed off the boundary (`mem_coneOver`), so it gives a quasi-projective model
(`IsAutomorphicEmbedding.model`).

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10; Pink 1990, 9.24 (via Pink 2005, Facts 2.3).
-/

open Matrix MvPolynomial Set
open scoped Pointwise

noncomputable section

namespace GradedShimuraDatum.ThetaModel

open Zariski

variable {n : ℕ} {D : GradedShimuraDatum n} (R : D.ThetaModel) {Γ : Subgroup D.aut}
  {σ : GrowthScale} {s k δ : ℕ} {S : Set (Fin n → ℂ)} {μ ν : Fin n → ℂ} {γ : D.aut}
  {ι : Type} {z : (Fin n → ℂ) → ι → ℂ}

variable (Γ δ z) in
/-- An *automorphic embedding*: projective coordinates `z` that map `Γ \ X` injectively, refine `θ`
and are sums of automorphic forms for `Γ` of one positive weight, as in the theorem of Baily and
Borel. There may be infinitely many. The number `δ`, the *size* of the embedding, bounds the theta
model, the index of `Γ`, the weight and the Jacobi indices. -/
structure IsAutomorphicEmbedding : Prop where
  /-- The theta model has size at most `δ`. -/
  size : R.SizeLE δ
  /-- The group is arithmetic. -/
  [finiteIndex : Γ.FiniteIndex]
  /-- Its index in the integral automorphisms is at most `δ`. -/
  index_le : Γ.index ≤ δ
  /-- The coordinates are sums of forms of one positive weight. -/
  exists_mem : ∃ k ∈ Ioc 0 δ, ∀ c, (z · c) ∈ D.automorphicForms Γ (k, δ)
  /-- For each point some coordinates form a column, a multiple of `θ` that is not zero there. -/
  refines : RefinesCoords D.domain z R.model.coords
  /-- Two points with the same image lie in one orbit. -/
  separates : ∀ μ ∈ D.domain, ∀ ν ∈ D.domain, Proportional (z μ) (z ν) → ∃ γ ∈ Γ, ν = γ • μ

/-- The cone of `z` over `S`, the set of nonzero multiples of the vectors `z μ` with `μ ∈ S`, can be
read in the ambient domain. Here `R.back` inverts the embedding `R.toFun` on its image. -/
theorem coneOver_comp_back (subset : S ⊆ D.domain) :
    coneOver (z ∘ R.back) (R.toFun '' S) = coneOver z S := by
  rw [← coneOver_image, R.back_toFun.image_image' subset]

variable {R}

theorem IsAutomorphicEmbedding.mono (hz : R.IsAutomorphicEmbedding Γ δ z) {δ'} (le : δ ≤ δ') :
    R.IsAutomorphicEmbedding Γ δ' z :=
  have ⟨k, ⟨pos, hk⟩, forms⟩ := hz.exists_mem
  { hz with
    size := hz.size.mono le
    index_le := hz.index_le.trans le
    exists_mem :=
      ⟨k, ⟨pos, hk.trans le⟩, fun c => automorphicForms_le_automorphicForms le_rfl le (forms c)⟩ }

/-- An element of `Γ` multiplies `z` by a nonzero scalar. -/
theorem IsAutomorphicEmbedding.proportional_act (hz : R.IsAutomorphicEmbedding Γ δ z) (hγ : γ ∈ Γ)
    (hμ : μ ∈ D.domain) : Proportional (z μ) (z (γ • μ)) := by
  obtain ⟨k, -, forms⟩ := hz.exists_mem
  have ne := automorphyFactor_ne_zero hμ (toRealAut γ)
  exact .symm ⟨_, pow_ne_zero k ne,
    funext fun c => (slash_apply_of_mem_automorphicForms (forms c) hγ hμ).symm⟩

/-- Two points have the same image under `z` exactly if they lie in one orbit of `Γ`. -/
theorem IsAutomorphicEmbedding.proportional_iff (hz : R.IsAutomorphicEmbedding Γ δ z) (μ)
    (hμ : μ ∈ D.domain) (ν) (hν : ν ∈ D.domain) : Proportional (z μ) (z ν) ↔ ∃ γ ∈ Γ, ν = γ • μ :=
  ⟨hz.separates μ hμ ν hν, fun ⟨_, hγ, eq⟩ => eq ▸ hz.proportional_act hγ hμ⟩

namespace IsAutomorphicEmbedding

variable (hz : R.IsAutomorphicEmbedding Γ (σ s) z)
include hz

/-- Read the embedding `z` on the image of a non-empty set `S ⊆ X` in the domain of the Heisenberg
datum. It is a *linear system* there (`IsLinearSystem`), the notion, free of forms, to which the
degree bounds apply: its coordinates are sections of one degree, at each point some of them are a
nonzero multiple of `θ`, and its symmetries have finite index among the elements of `R.ambient.Γ`
that keep the image. If `z` has size `σ s`, then `σ (s + 20)` bounds the degree and this
index. -/
theorem isLinearSystem (hσ : σ.Absorbs id) (subset : S ⊆ D.domain) (nonempty : S.Nonempty) :
    R.ambient.IsLinearSystem (R.toFun '' S) (σ (s + 20)) (z ∘ R.back) := by
  have back {μ} (hμ : μ ∈ S) : R.back (R.toFun μ) = μ := R.back_toFun (subset hμ)
  refine ⟨fun c => ?sections, ?refines, ?symmetries⟩
  case sections =>
    obtain ⟨k, ⟨-, hk⟩, forms⟩ := hz.exists_mem
    exact hz.size.embedding.mem_sections hσ hk (forms c) subset
  case refines =>
    simpa +contextual [RefinesCoords, back] using! hz.refines.comp (f := id) subset
  case symmetries =>
    -- An ambient `a` that keeps the image of `S` moves a point of `X` into `X`, so it restricts to
    -- an integral automorphism `γ a`.
    let H := R.ambient.Γ ⊓ MulAction.stabilizer _ (R.toFun '' S)
    have restriction (a : H) : ∃ γ ∈ D.level R.N, R.RestrictsTo a (γ • ·) := by
      obtain ⟨a, ha, keeps⟩ := a
      obtain ⟨μ, hμ⟩ := nonempty
      obtain ⟨ν, hν, moves⟩ : ∃ ν ∈ S, R.toFun ν = a • R.toFun μ :=
        keeps.le (smul_mem_smul_set ⟨μ, hμ, rfl⟩)
      exact R.exists_mem_level a ha μ (subset hμ) ν (subset hν) moves.symm
    choose γ _ restricts using restriction
    -- Restrictions are unique, so restriction is a homomorphism `ρ`. The preimage of `Γ` consists
    -- of symmetries, and its index is at most that of `Γ`.
    let ρ : H →* D.aut := .mk' γ fun a b =>
      (restricts (a * b)).unique ((restricts a).mul (restricts b) (mul_smul _ _))
    have le : Γ.comap ρ ≤
        (PolarizedMixedDatum.symmetries (R.toFun '' S) (z ∘ R.back)).subgroupOf H := by
      refine fun a (mem : γ a ∈ Γ) => ⟨a.prop.right, forall_mem_image.2 fun μ hμ => ?_⟩
      simpa [← (restricts a).toFun_apply (subset hμ), back hμ,
        R.back_toFun (act_mem_domain _ (subset hμ))] using hz.proportional_act mem (subset hμ)
    have := hz.finiteIndex
    exact Subgroup.index_mem_Icc_of_le le
      (Subgroup.index_comap_mem_Icc ρ ⟨Subgroup.index_pos, hz.index_le.trans (by small)⟩)

/-- **The image of the domain `X` is a small slice.** In the ambient domain it is the *slice* of a
rational subalgebra `U` through a point `p`, that is the set of points whose cocharacters differ
from that of `p` by an element of `U_ℂ`. It is small (`IsSmallSlice`): `σ (s + 75)` bounds integer
generators of `U`, the imaginary part of the toric coordinate `p.s` and the Siegel set whose
translates cover the pure domain below. On the slice `z` is a linear system of the same size. -/
theorem exists_isSmallSlice (hσ : σ.Absorbs (ack 9)) :
    ∃ U p, R.toFun '' D.domain = PolarizedMixedDatum.slice U p ∧
      R.ambient.IsSmallSlice U p σ (s + 75) ∧
      R.ambient.IsLinearSystem (PolarizedMixedDatum.slice U p) (σ (s + 75)) (z ∘ R.back) := by
  -- The image is the special subdomain of a small algebra `U`, so the slice through a small point.
  let U := R.imageAlgebra
  obtain ⟨p, eq, small⟩ : ∃ p, PolarizedMixedDatum.specialSubdomain U =
      PolarizedMixedDatum.slice U p ∧
      R.ambient.IsSmallSlice U p σ (s + 75) :=
    (hz.size.constantsLE.mono (by small)).exists_isSmallSlice
      hσ.dimAbsorbs.two_pow_of_ack
      (hz.size.embedding.spanSizeLE_imageAlgebra hσ.id_of_ack)
      (R.toFun_mem_specialSubdomain_imageAlgebra basePoint_mem)
  have image := R.image_domain.trans eq
  have system := hz.isLinearSystem hσ.id_of_ack subset_rfl ⟨_, basePoint_mem⟩
  rw [image] at system
  exact ⟨U, p, image, small, system.mono (by small)⟩

end IsAutomorphicEmbedding

namespace IsAutomorphicEmbedding

variable (hz : R.IsAutomorphicEmbedding Γ δ z) {d : ℕ}
include hz

/-! ### The model -/

/-- Read on the image of a weakly special set `S` through the inverse `R.back` of the embedding, `z`
is a linear system (`IsLinearSystem`) of some size `b`. -/
theorem exists_isLinearSystem (hS : D.IsWeaklySpecial S d) :
    ∃ b, R.ambient.IsLinearSystem (R.toFun '' S) b (z ∘ R.back) :=
  -- The size `δ` is at most the term `𝒮 δ` of the fixed scale.
  ⟨_, (hz.mono Size.𝒮.strictMono.le_apply).isLinearSystem Size.absorbs_id hS.subset hS.nonempty⟩

variable [Fintype ι]

/-- **The cone over a weakly special set `S` is closed away from the boundary.** The *cone* of the
embedding `z` over `S` is the set of nonzero multiples of the vectors `z μ`, `μ ∈ S`. Let `j` pick a
*column* of `z`, coordinates `z ∘ j` that are a multiple of the theta coordinates `θ` (`row`). Let
`y ∘ j` be nonzero wherever some vector `x` on the cone of `θ` is (`ne`); this keeps `y` off the
boundary of the compactified variety. If `y` is in the Zariski closure of the cone of `z` over `S`,
it lies on this cone. For `𝔾_m ⊆ ℙ¹` the cone is the set of `(a, b)` with `a b ≠ 0`, and its closure
is the plane. -/
theorem mem_coneOver_of_column (hS : D.IsWeaklySpecial S d) {j : R.model.κ → ι}
    (row : ∀ ν ∈ D.domain, z ν ∘ j ∈ ℂ ∙ R.model.coords ν) {x y}
    (hx : x ∈ R.model.cone D.domain) (ne : ∀ i, x i ≠ 0 → y (j i) ≠ 0) :
    y ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver z S)) → y ∈ coneOver z S := by
  -- Pass to the ambient model. The image of `S` is a weakly special subdomain (`slice`), and off
  -- the boundary the cone of a linear system on it is closed.
  obtain ⟨b, system⟩ := hz.exists_isLinearSystem hS
  obtain ⟨U, p, stable, image : R.toFun '' S = PolarizedMixedDatum.slice U p, -⟩ :=
    hS.exists_image_eq R.toEmbedding
  have refines : ∀ q ∈ R.toFun '' S, (z ∘ R.back) q ∘ j ∈ ℂ ∙ R.ambient.θ q :=
    forall_mem_image.2 fun ν hν => by
      simpa [R.back_toFun (hS.subset hν)] using! row ν (hS.subset hν)
  have cone_eq : coneOver z S = coneOver (z ∘ R.back) (R.toFun '' S) :=
    (R.coneOver_comp_back hS.subset).symm
  have off : IsOffZeroLocus R.ambient.boundary (y ∘ j) :=
    R.ambient.isBoundary.isOffZeroLocus_of_forall
      (hx.imp' R.toFun fun _ => .imp_left (R.mapsTo ·)) ne
  rw [image] at system refines cone_eq
  exact cone_eq ▸ system.mem_coneOver_of_mem_zeroLocus stable refines off

/-- The same holds if the entries of `y` are nonzero wherever those of a vector `x` on the cone of
`z` are. -/
theorem mem_coneOver (hS : D.IsWeaklySpecial S d) {x y} (hx : x ∈ coneOver z D.domain)
    (ne : ∀ c, x c ≠ 0 → y c ≠ 0) :
    y ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver z S)) → y ∈ coneOver z S := by
  -- Let `x` lie above `z μ`. Some column of `z μ` is a nonzero multiple of `θ μ`.
  obtain ⟨μ, hμ, above⟩ := hx
  obtain ⟨j, z_ne, row⟩ := hz.refines μ hμ
  exact hz.mem_coneOver_of_column hS row ⟨μ, hμ, .of_mem_span (row μ hμ) z_ne⟩
    fun i z_ne => ne _ (above.apply_ne_zero z_ne)

open Classical in
/-- The quasi-projective model with the coordinates `z`. Its cone is locally closed: near `x`, ask
that the product of the coordinates that are nonzero at `x` be nonzero. -/
abbrev model : QuasiProjectiveModel (Fin n → ℂ) where
  κ := ι
  carrier := D.domain
  coords := z
  ne_zero := hz.refines.ne_zero
  locallyClosed x hx := ⟨∏ c with x c ≠ 0, X c, by simp [Finset.prod_ne_zero_iff],
    fun y closure off => hz.mem_coneOver isWeaklySpecial_domain hx
      (by simpa [Finset.prod_ne_zero_iff] using off) closure⟩

end IsAutomorphicEmbedding

/-! ### Few columns -/

/-- **Few columns suffice.** Let the matrix `θ ⊗ ψ = (θ_i ψ_t)` be an embedding, with any number of
columns `θ ψ_t`, and let the term `σ s` of a fast-growing sequence bound its size. Then at most
`σ (s + 775)` columns, those of `ψ ∘ o`, are an embedding already, and every entry `θ_i ψ_t` of the
whole matrix is a linear form in their entries. -/
theorem IsAutomorphicEmbedding.exists_spanning_columns (hσ : σ.Absorbs (ack 9))
    {ψ : (Fin n → ℂ) → ι → ℂ}
    (hz : R.IsAutomorphicEmbedding Γ (σ s) fun μ => segreProduct (R.model.coords μ) (ψ μ)) :
    ∃ r ≤ σ (s + 775), ∃ o : Fin r → ι,
      (R.IsAutomorphicEmbedding Γ (σ s) fun μ => segreProduct (R.model.coords μ) (ψ μ ∘ o)) ∧
      ∀ i t, ∃ L : MvPolynomial (R.model.κ × Fin r) ℂ, L.IsHomogeneous 1 ∧ ∀ μ ∈ D.domain,
        eval (segreProduct (R.model.coords μ) (ψ μ ∘ o)) L = R.model.coords μ i * ψ μ t := by
  -- Few coordinates `z ∘ c` of `z = θ ⊗ ψ` span the others.
  let z (μ) := segreProduct (R.model.coords μ) (ψ μ)
  obtain ⟨r, r_le, c, A, spans⟩ : ∃ r ≤ σ (s + 775), ∃ (c : Fin r → R.model.κ × ι)
      (A : Matrix (R.model.κ × ι) (Fin r) ℂ), ∀ μ ∈ D.domain, A *ᵥ z μ ∘ c = z μ := by
    obtain ⟨U, p, image, small, linear⟩ := hz.exists_isSmallSlice hσ
    simpa +contextual [← image, R.back_toFun.eq] using small.exists_spanning_subfamily linear
  -- Let `w` consist of the columns through these coordinates. Then `z` is a linear image of `w`.
  let o := Prod.snd ∘ c
  let w (μ) := segreProduct (R.model.coords μ) (ψ μ ∘ o)
  let j (a : Fin r) := ((c a).1, a)
  replace spans : ∀ μ ∈ D.domain, A *ᵥ w μ ∘ j = z μ := spans
  have ne (μ) (hμ : μ ∈ D.domain) : w μ ≠ 0 := fun zero =>
    hz.refines.ne_zero μ hμ ((spans μ hμ).symm.trans (by simp [zero]))
  have embedding : R.IsAutomorphicEmbedding Γ (σ s) w := { hz with
    exists_mem := hz.exists_mem.imp fun _ => .imp_right fun forms a => forms (a.1, o a.2)
    refines := .segreProduct ne
    separates := fun μ hμ ν hν ⟨t, t_ne, eq⟩ => hz.separates μ hμ ν hν ⟨t, t_ne,
      show z ν = t • z μ by rw [← spans ν hν, eq, Pi.smul_comp, mulVec_smul, spans μ hμ]⟩ }
  refine ⟨r, r_le, o, embedding, fun i t => ?_⟩
  -- The linear form is the row `(i, t)` of `A`.
  refine ⟨rename j (A.toMvPolynomial (i, t)),
    (A.toMvPolynomial_isHomogeneous _).rename_isHomogeneous, fun μ hμ => ?_⟩
  rw [eval_rename, toMvPolynomial_eval_eq_apply]
  exact congrFun (spans μ hμ) (i, t)

end GradedShimuraDatum.ThetaModel
