import New.Mixed.Quotient.Weight

/-!
# Uniform bounds for optimal subvarieties in a model by forms

This file bounds the optimal subvarieties in a projective model of a mixed Shimura variety `Γ \ X`,
for `Heights` and `Main`. Here `X` is the domain of a mixed Shimura datum `D`. A *theta model*
`R` embeds `Λ \ X`, for an arithmetic group `Λ`, in an *ambient* variety, a torus torsor over a
family of abelian varieties; `θ` are the ambient theta coordinates restricted to `X`. The group
`Γ ⊆ Λ` has finite index, and sums `z` of automorphic forms that refine `θ` embed `Γ \ X`
(`IsAutomorphicEmbedding`). Bounds are terms `σ s` of a sequence that *absorbs* a row `ack k` of the
Ackermann function: applying `ack k` raises the index `s` by one; *small* means at most `σ (s + c)`
for a fixed number `c`.

Call `Z ⊆ Y` *optimal* if every larger subvariety of `Y` has larger codimension in its special
closure. If the data are small and `Y` has small degree, its optimal subvarieties are small in
number and degree (`IsAutomorphicEmbedding.familySizeLE_isOptimal`). In the coordinates `θ`, bounds
for the heights of coefficients also pass from `Y` to them (`optimalLE_of_hasEquationsOfSize`). The
input is Pink's form of the conjecture with heights (`HasSmallHulls`), proved for the ambient
variety in `New.Mixed.Optimal`. Write `d p` for the dimension of the special closure (`hull`) of a
point `p`. If `p` has small equations over a set `E` of numbers, it lies on a set with small
equations over `ℚ̄` on which `d ≤ d p + #E - trdeg E`. `Lib.Optimal.UniformBounds` cuts `Y` by such
sets. To remove the dependence on the coefficients of `Y` one applies the bound to long tuples of
points, so on powers of the variety, reached by repeated squaring. All this carries over to `Γ \ X`
because a point and its ambient image have the same `d` (`exists_specialStructure`).
-/

open MvPolynomial Set Size Zariski

noncomputable section

namespace GradedShimuraDatum.ThetaModel

variable {n : ℕ} {D : GradedShimuraDatum n} {R : D.ThetaModel} {Γ : Subgroup D.aut}
  {σ : GrowthScale} {s δ : ℕ} {Y : Set (Fin n → ℂ)} {μ : Fin n → ℂ} {ι : Type} [Fintype ι]
  {z : (Fin n → ℂ) → ι → ℂ}

/-- **An embedding has equations of small degree.** Let `σ s` bound the size of the embedding `z`
and the number of its coordinates, for a sequence `σ` that grows as fast as `hσ` says. Then the cone
over the image of `X` under `z` is given by equations and inequations of degree at most
`σ (s + 800)`, with arbitrary complex coefficients (`univ`). This is the hypothesis on the model in
the uniform bound `familySizeLE_isOptimal_of_hasSparseGaps`. -/
theorem IsAutomorphicEmbedding.sizeLE_model (hz : R.IsAutomorphicEmbedding Γ (σ s) z)
    (hσ : σ.Absorbs (ack 9))
    (card_le : Fintype.card ι ≤ σ s) : hz.model.SizeLE (σ (s + 800)) univ := by
  -- It suffices to show that `y` is on the cone if it is a zero of all small equations of the
  -- cone (`zero`) and its coordinates are nonzero where those of a vector `x` of the cone are.
  refine QuasiProjectiveModel.sizeLE_of_forall_ne_zero (card_le.trans (by small))
    fun x hx y ne zero => ?_
  -- The image of `X` is a small slice. Its cone is immersed of some dimension `e`, and any `e + 1`
  -- linear forms satisfy an equation of small degree on it. So such equations cut out its closure.
  have equations : (vanishingIdeal ℂ (coneOver z D.domain)).IsCutOutBy
      {F | ∃ d ≤ σ (s + 75 + 700), F.IsHomogeneous d} := by
    obtain ⟨U, p, image : R.toFun '' D.domain = PolarizedMixedDatum.slice U p, small, system⟩ :=
      hz.exists_isSmallSlice hσ
    rw [← R.coneOver_comp_back subset_rfl, image]
    exact (system.isImmersed_cone small.isNormalizedBy).isCutOutBy_forms
      (small.projectsToDegree system)
  have closure : y ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver z D.domain)) :=
    equations y fun F hF ⟨_, le, form⟩ => zero F
      ⟨hF, form.totalDegree_le.trans
        (le.trans (by small)), fun _ _ => mem_smallPolyRoots_of_mem trivial⟩
  -- Like `x`, the vector `y` lies off the boundary, so on the cone itself.
  exact hz.mem_coneOver isWeaklySpecial_domain hx ne closure

namespace IsAutomorphicEmbedding

variable (hz : R.IsAutomorphicEmbedding Γ δ z)
include hz

/-- For a rational subalgebra `U` of the Lie algebra of `D`, let `X_U` be the set of points of `X`
whose Hodge cocharacter lies in `U_ℂ`. The nonempty sets `Γ X_U` are the special subvarieties of a
`SpecialStructure` on the model given by `z`, and on each model `P` with the same closed sets. The
least one through a point, its special closure (`hull`), has the same dimension as that of the image
of the point in the ambient model. -/
theorem exists_specialStructure {P : QuasiProjectiveModel (Fin n → ℂ)}
    (carrier : P.carrier = D.domain)
    (closed : P.IsClosed = hz.model.IsClosed) : ∃ G : P.SpecialStructure,
    G.Special = D.IsSpecialSubvariety Γ ∧ ∀ {μ}, μ ∈ D.domain →
      G.hullDim μ = R.ambient.specialStructure.hullDim (R.toFun μ) := by
  -- The special closure of `μ` is `Γ (S μ)`, where `S μ` has the dimension of the least special
  -- subdomain through the image of `μ`.
  choose! S slice least using fun μ => R.exists_isSpecialHull Γ (μ := μ)
  have countable : {S | D.IsSpecialSubvariety Γ S} ⊆ range (orbit Γ ∘ D.subdomain) :=
    fun _ ⟨U, _, _, eq⟩ => ⟨U, eq.symm⟩
  let G : P.SpecialStructure := {
    Special := D.IsSpecialSubvariety Γ
    hull μ := orbit Γ (S μ)
    isSubvariety := by
      rintro _ ⟨U, hU, ⟨μ, hμ⟩, rfl⟩
      rw [QuasiProjectiveModel.IsSubvariety, closed]
      exact (hz.isSubvariety_orbit_and_dim_eq (isWeaklySpecial_subdomain hU hμ)).1
    isLeast_hull μ hμ := least μ (carrier.le hμ)
    countable_special := (countable_range _).mono countable }
  refine ⟨G, rfl, fun {μ} hμ => ?_⟩
  calc G.hullDim μ = hz.model.dim (orbit Γ (S μ)) := congrArg (Zariski.dim · _) closed
    _ = PolarizedMixedDatum.specialDim (R.toFun μ) :=
      (hz.isSubvariety_orbit_and_dim_eq (slice μ hμ)).2
    _ = _ := (R.ambient.dim_hull (R.mapsTo hμ)).symm

/-- The Segre square of the ambient model can play the part of the square of `Γ \ X` (`IsSquare`),
so that Pink's form on the ambient powers serves for tuples of points of `X`. Let `G` be a choice of
special subvarieties of `Γ \ X`, write `d` for the dimension of the special closure of a point, and
let a point of `X` and its ambient image have the same `d` (`dim_eq`). Send a pair of points to the
pair of their images. For each pair some products `z_a(μ) z_b(ν)`, not all zero there, form on
`X × X` a vector proportional to the coordinates of the square (`RefinesCoords`). If the image of
`(p, q)` lies in the special closure of the image of `(x, y)`, then
`d (p, q) - d p ≤ d (x, y) - d x` and `d (p, q) - d q ≤ d (x, y) - d y`: the right sides are
dimensions of fibres of that closure. For example, in `𝔾_m²` the special closure of `(2, 4)` is the
curve `y = x²`, with finite fibres, and on it `d (p, p²) - d p = 0`. -/
theorem isSquare {G : hz.model.SpecialStructure} (dim_eq : ∀ {μ}, μ ∈ D.domain →
      G.hullDim μ = R.ambient.specialStructure.hullDim (R.toFun μ)) :
    G.IsSquare (R.ambient.prod R.ambient).specialStructure
      fun μ ν => (R.toFun μ).pair (R.toFun ν) where
  pair_mem hμ hν := R.ambient.isSquare.pair_mem (R.mapsTo hμ) (R.mapsTo hν)
  dim_hull_le hp hq hx hy mem := by
    -- All four dimensions are those of the ambient model, whose square is a product.
    rw [dim_eq hp, dim_eq hq, dim_eq hx, dim_eq hy]
    exact R.ambient.isSquare.dim_hull_le
      (R.mapsTo hp) (R.mapsTo hq) (R.mapsTo hx) (R.mapsTo hy) mem
  -- The products `z ⊗ z` refine `θ ⊗ θ`, which refine the coordinates of the ambient square.
  segre := (hz.refines.prod hz.refines).trans <| by
    simpa only [Function.comp_def, Prod.map] using!
      R.ambient.isSquare.segre.comp (R.mapsTo.prodMap R.mapsTo)

/-- In the model given by `z` the nonempty sets `Γ X_U` are subvarieties, and every subvariety lies
in a least one of them. -/
theorem hasSpecialClosures : HasSpecialClosures hz.model.IsClosed (D.IsSpecialSubvariety Γ) :=
  have ⟨G, special, _⟩ := hz.exists_specialStructure rfl rfl
  special ▸ G.hasSpecialClosures

end IsAutomorphicEmbedding

/-- **Effective Zilber–Pink in a model by forms.** Let `σ` absorb `ack 11`, and let `σ s` bound the
size of the embedding `z` and the number of its coordinates. A set cut out by polynomials in `z` of
degree at most `σ s`, with any complex coefficients, has at most `σ (s + 821)` optimal subvarieties,
each cut out in degree `σ (s + 821)`. -/
theorem IsAutomorphicEmbedding.familySizeLE_isOptimal (hz : R.IsAutomorphicEmbedding Γ (σ s) z)
    (hσ : σ.Absorbs (ack 11)) (card_le : Fintype.card ι ≤ σ s)
    (hY : hz.model.IsCutOut univ (σ s) Y) :
    hz.model.FamilySizeLE (σ (s + 821))
      {Z | hz.model.IsOptimal (D.IsSpecialSubvariety Γ) Y Z} univ := by
  obtain ⟨G, special : G.Special = D.IsSpecialSubvariety Γ, dim_eq⟩ :=
    hz.exists_specialStructure rfl rfl
  rw [← special]
  have model : hz.model.SizeLE (σ (s + 800)) univ :=
    hz.sizeLE_model (hσ.of_ack_le (by norm_num)) card_le
  -- It suffices to show that the points of gap one are sparse, for each finite set of constants.
  suffices sparse : ∀ T : Finset ℂ,
      G.HasSparseGaps univ 1 T (ack 10 (σ (s + 800) + 100 * T.card)) from
    G.familySizeLE_isOptimal_of_hasSparseGaps hσ model (fun T _ => sparse T)
      (QuasiProjectiveModel.hasEquationsOfSize_univ_iff.2 (hY.mono le_rfl (by small)))
  -- This descends from gap two in the ambient square `𝒯`, which plays the part of the square of
  -- the model. There it holds by Pink's form on `𝒯 ^ 2 ^ #T`, counted in the scale `ρ = ack 10`.
  intro T
  let 𝒯 := R.ambient.prod R.ambient
  let ρ := GrowthScale.ackermann 9 (by norm_num)
  have ambient := hz.size.constantsLE
  have square : 𝒯.ConstantsLE (ρ (σ (s + 800))) :=
    (ambient.prod (hσ.of_ack_le (by norm_num)) ambient).mono
      (ρ.strictMono.le_apply.trans' (by small))
  have gap_two : 𝒯.specialStructure.HasSparseGaps univ (2 * 1) T (ρ (σ (s + 800) + 100 * T.card)) :=
    square.hasSparseGaps (GrowthScale.absorbs_ackermann _) (by small)
      (Nat.lt_two_pow_self.trans_le (by omega))
  exact (hz.isSquare dim_eq).hasSparseGaps gap_two

/-- **Heights of optimal subvarieties** of `Λ \ X`, in the coordinates `θ`. Equations have *size*
`g` if their degrees are at most `g` and their coefficients are roots of nonzero integer
polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Let `σ` absorb `ack 11`, and let
`σ s` bound the size of the theta model, so that `σ (s + 1000)` bounds the equations of the model.
If `Y` is cut out by equations of size `σ s`, then `σ (s + 1021)` bounds the number of its optimal
subvarieties and the size of their equations. -/
theorem optimalLE_of_hasEquationsOfSize (R : D.ThetaModel) (hσ : σ.Absorbs (ack 11))
    (size : R.SizeLE (σ s)) (hY : R.model.HasEquationsOfSize (σ s) Y) :
    R.model.FamilySizeLE (σ (s + 1021))
      {Z | R.model.IsOptimal (D.IsSpecialSubvariety R.Λ) Y Z} := by
  obtain ⟨_, _, _, hz, closed⟩ := R.exists_isClosed_model_eq size
  obtain ⟨G, special : G.Special = D.IsSpecialSubvariety R.Λ, dim_eq⟩ :=
    hz.exists_specialStructure (P := R.model) rfl closed
  have model : R.model.SizeLE (σ (s + 1000)) := R.sizeLE_model (hσ.of_ack_le (by norm_num)) size
  rw [← special]
  suffices pink : G.HasSmallHulls (σ (s + 1000)) from
    G.hasEquationsOfSize_of_isOptimal hσ model pink (hY.of_le (σ.mono le_self_add))
  -- Pink's form passes from the ambient model to `Λ \ X`. Let the ratios of the coordinates of `μ`
  -- be roots of size `g` over `E`. Its image has the same coordinates, so lies on a small set `T`
  -- on which the dimension of special closures grows by at most the corank of `E`.
  intro g hg μ E hμ (root : HasRatiosIn (smallPolyRoots g E) (R.model.coords μ))
  have bounded : R.ambient.ConstantsLE (σ (s + 1000)) := size.constantsLE.mono (by small)
  obtain ⟨T, small, mem : R.toFun μ ∈ T,
      dim_le : ∀ q ∈ T, R.ambient.specialStructure.hullDim q ≤
        R.ambient.specialStructure.hullDim (R.toFun μ) + E.corank⟩ :=
    bounded.hasSmallHulls g hg (R.mapsTo hμ) root
  -- The preimage of `T` has the same equations, and its points the same dimensions.
  refine ⟨D.domain ∩ R.toFun ⁻¹' T, R.isCutOut_preimage small, ⟨hμ, mem⟩, fun ν ⟨hν, on_T⟩ => ?_⟩
  rw [dim_eq hμ, dim_eq hν]
  exact dim_le _ on_T

end GradedShimuraDatum.ThetaModel
