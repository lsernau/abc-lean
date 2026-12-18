import Lib.Complex.Multivalued.Galois
import Lib.Complex.Variety.ZeroLocus
import Lib.Hermitian.Slice.Irreducible
import Lib.Hermitian.Model.Product
import Lib.Hermitian.Cusp.Reduction

/-!
# Branches and monodromy of a subvariety of an arithmetic quotient

This file proves a linear substitute for the monodromy theorem of Deligne and André, for a
subvariety `W` of `Γ \ X` in the projective model `P`. The hermitian symmetric domain `X` lies in a
real Lie algebra `𝔤 ⊗ ℝ`, and `W` is identified with its preimage in `X`. A branch `B` (`IsBranch`)
plays the part of an analytic component of this preimage: it is analytically irreducible, and
`ad (x - x')`, for `x` and `x'` in `B`, is a real combination of the `γ - 1` with `γ ∈ Γ` and
`γ B = B`. The direction of `B`, the least rational subspace whose real span contains the
differences of its points, is a subalgebra normalised by them (`IsBranch.isSliceDirection`).

To find a dense branch in `W`, lift to `X` a chart of a dense part of the affine cone over `W`, and
apply the theorem of the fixed part (`Model.exists_isBranch`). So `W` lies in a weakly special
subvariety with the direction of the branch (`IsBranch.subset_orbit_slice`). A weakly special
subdomain is itself a branch (`isBranch_slice`); this is a linear form of Borel's density theorem
for its stabiliser. The results are also used for Galois conjugates of weakly special subvarieties.

Reference: André, Mumford-Tate groups of mixed Hodge structures and the theorem of the fixed part,
1992, §5, Thm 1; Milne, Shimura varieties and moduli, 2011, Thms 6.19, 6.25; Moonen 1998, 3.6, 3.7.
-/

open Matrix Set Submodule MvPolynomial

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Λ : Subgroup D.aut} {W B : Set (Fin n → ℝ)}
  {b : Fin n → ℝ}

variable (D Λ B) in
/-- `B` is a *branch* for the group `Λ`: an analytically irreducible set that satisfies a linear
form of the conclusion of the theorem of the fixed part. It imitates an irreducible analytic
component of the preimage in the domain of a subvariety of `Λ \ X`. -/
structure IsBranch : Prop extends D.IsAnalyticallyIrreducible B where
  /-- The differences of points of `B` act by real combinations of the `γ - 1`, for the `γ ∈ Λ` with
  `γ B = B`. These `γ` form the monodromy group. -/
  ad_sub_mem : ∀ x ∈ B, ∀ x' ∈ B, D.ad ℝ (x - x') ∈
    span ℝ ((D.autMatrix ℝ · - 1) '' ↑(Λ ⊓ MulAction.stabilizer D.aut B))

/-- Let `B` be a branch and `U` its direction, the least rational subspace whose real span contains
`B - B`. For a `ℚ`-algebra `R` and `z ∈ U ⊗ R`, the matrix `ad z` is an `R`-combination of the
`γ - 1` with `γ` in the monodromy group. -/
theorem IsBranch.ad_mem (branch : D.IsBranch Λ B) {R : Type} [CommRing R] [Algebra ℚ R] {z}
    (hz : z ∈ (rationalDirection B).piBaseChange R) :
    D.ad R z ∈ span R ((D.autMatrix R · - 1) '' ↑(Λ ⊓ MulAction.stabilizer D.aut B)) := by
  -- Let `G K` be the set of the `γ - 1` over `K`. Its span is the extension of the rational span.
  let G (K : Type) [CommRing K] := (D.autMatrix K · - 1) '' ↑(Λ ⊓ MulAction.stabilizer D.aut B)
  have extension (K : Type) [CommRing K] [Algebra ℚ K] :
      spanOver ℚ K (span ℚ (G ℚ)) = span K (G K) := by
    let ι := (Algebra.ofId ℚ K).mapMatrix (m := Fin n).toLinearMap
    change span K ((span ℚ (G ℚ)).map ι).carrier = _
    simp [G, ι, autMatrix, map_span, image_image, Matrix.map_sub _ (map_sub _), Function.comp_def]
  -- So `B - B` lies in the real span of the rational `a` with `ad a` in the span of `G ℚ`.
  have rational : rationalDirection B ≤ (span ℚ (G ℚ)).comap (D.ad ℚ) :=
    rationalDirection_le_iff.2 fun x hx x' hx' ↦
      D.mem_piBaseChange_comap_ad_iff.2 ((extension ℝ).ge (branch.ad_sub_mem x hx x' hx'))
  exact (extension R).le (D.mem_piBaseChange_comap_ad_iff.1 (piBaseChange_mono rational hz))

/-- The same for vectors: a module that contains `γ ξ - ξ` for all `γ` in the monodromy group of the
branch `B` contains `[z, ξ]` for all `z` in the span of the direction of `B`. -/
theorem IsBranch.lie_mem (branch : D.IsBranch Λ B) {R : Type} [CommRing R] [Algebra ℚ R]
    {V : Submodule R (Fin n → R)} {ξ z}
    (mem : ∀ γ ∈ Λ ⊓ MulAction.stabilizer D.aut B, D.autMatrix R γ *ᵥ ξ - ξ ∈ V)
    (hz : z ∈ (rationalDirection B).piBaseChange R) : ⁅z, ξ⁆ ∈ V :=
  span_le (p := V.comap ((mulVecBilin R R).flip ξ)).2
    (forall_mem_image.2 fun γ hγ ↦ by simpa [sub_mulVec] using mem γ hγ) (branch.ad_mem hz)

/-- **A linear substitute for the monodromy theorem.** The direction of a branch, the least rational
subspace whose real span contains the differences of its points, is a Lie subalgebra. Every point
`b` of the branch normalises it, so it is a sub-Hodge structure at `b`, and it is the direction of
its slice. The classical theorem, that the connected algebraic monodromy group is normal in the
derived generic Mumford–Tate group, is not stated here. -/
theorem IsBranch.isSliceDirection (branch : D.IsBranch Λ B) (hb : b ∈ B) :
    D.IsSliceDirection (rationalDirection B) b :=
  -- For `x ∈ B` the vectors `γ x - x` are differences of points of `B`.
  isSliceDirection_rationalDirection branch.subset_domain hb fun _ ha x hx ↦ branch.lie_mem
    (fun _ ⟨_, keeps⟩ ↦ sub_mem_realSpan_rationalDirection (keeps.le ⟨x, hx, rfl⟩) hx) ha

/-- **Theorem of the fixed part, in a linear form, on a hypersurface complement.** Let `Y` be the
universal cover of the complement of a hypersurface in affine space, and let `G` have finite index
in its deck group. Let `f` be a holomorphic map from `Y` to the hermitian symmetric domain,
equivariant for a homomorphism `ρ` from `G` to `Λ`. Its image `B` is a branch (`IsBranch`): it is
analytically irreducible, and for two of its points, which are vectors of `𝔤 ⊗ ℝ`, the matrix
`ad (b - b')` is a real combination of the `γ - 1` with `γ ∈ Λ` and `γ B = B`. -/
theorem isBranch_range {ι : Type} [Fintype ι] {p : UniversalCover ι}
    {G : Subgroup (deck p)} [G.FiniteIndex] {f : p.Y → D.domain}
    (holomorphic : ∀ x, D.IsHolomorphicMap ((f ·) ∘ p.sheet x) (p.sheet x).source)
    {ρ : G →* Λ} (equivariant : ∀ δ x, f (δ • x) = ρ δ • f x) : D.IsBranch Λ (range (f ·)) where
  toIsAnalyticallyIrreducible := by
    -- The identity theorem holds on the cover, a connected Baire space.
    have analytic : p.Analytic ℝ (f · |>.1) := fun x ↦
      (holomorphic x).analyticOnNhd _ (p.mem_sheet_source x)
    refine isAnalyticallyIrreducible_range analytic.continuous (f · |>.2) fun g hg _ => ?_
    have pulled : p.Holomorphic (g ∘ (f ·)) := hg.holomorphic_comp holomorphic
    exact pulled.eq_of_eventually_eq
  ad_sub_mem := by
    -- The monodromy keeps the image.
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
    have keeps (δ) : (ρ δ).1 • range (f · |>.1) = range (f · |>.1) := by
      rw [smul_set_range, ← (MulAction.surjective δ).range_comp (f · |>.1)]
      exact congrArg range (_root_.funext fun z ↦ congrArg Subtype.val (equivariant δ z).symm)
    -- Apply the theorem to the Hodge local system on `𝔤`, whose operators are `2 ad (f x)`.
    have double : (2 : ℝ) • D.ad ℝ (f x) - (2 : ℝ) • D.ad ℝ (f x') ∈ _ :=
      (hodgeSystem (ρ := Λ.subtype.comp ρ) equivariant holomorphic).K_sub_mem_span x x'
    rw [← smul_sub, ← map_sub, smul_mem_iff _ two_ne_zero] at double
    refine span_mono (range_subset_iff.2 fun δ ↦ ?_) double
    exact ⟨ρ δ, ⟨(ρ δ).2, keeps δ⟩, rfl⟩

/-- Let the branch `B` be Zariski dense in `W`: every closed subset of `Γ \ X` that contains `B`
contains `W`. Then `W` lies in the union of the translates of the slice through a point of `B` in
the direction of `B`, as this union is closed. -/
theorem IsBranch.subset_orbit_slice {P : D.Model} (branch : D.IsBranch Λ B) (hb : b ∈ B)
    (dense : ∀ V, P.toQuasiProjectiveModel.IsClosed V → B ⊆ V → W ⊆ V) :
    W ⊆ Zariski.orbit P.Γ (D.slice (rationalDirection B) b) :=
  dense _ (P.isClosed_orbit_slice (branch.isSliceDirection hb).1)
    ((subset_slice_rationalDirection branch.subset_domain hb).trans Zariski.subset_orbit)

/-- **A dense branch has the direction of the slice.** Let `U` be the direction of its slice
`S = X ∩ (y + U_ℝ)`. A branch `B ⊆ S` that is Zariski dense in `S` has the direction `U`. -/
theorem IsBranch.rationalDirection_eq {P : D.Model} {U y} (branch : D.IsBranch Λ B) (hb : b ∈ B)
    (hU : D.IsSliceDirection U y) (inside : B ⊆ D.slice U y)
    (dense : ∀ V, P.toQuasiProjectiveModel.IsClosed V → B ⊆ V → D.slice U y ⊆ V) :
    rationalDirection B = U := by
  -- The translates of the slice in the direction of `B` cover `S`, which is irreducible. So one
  -- translate covers it. Compare dimensions.
  obtain ⟨γ, covers⟩ := hU.isAnalyticallyIrreducible_slice.exists_subset_slice
    (branch.isSliceDirection hb).1 (branch.subset_orbit_slice hb dense)
  have ge : U ≤ γ.1 • rationalDirection B :=
    hU.rationalDirection_eq.ge.trans (rationalDirection_le_of_subset_slice covers)
  exact eq_of_le_of_finrank_le (rationalDirection_le_of_subset_slice inside)
    ((finrank_mono ge).trans_eq finrank_smul)

namespace Model

variable {P : D.Model}

/-- Let `Z` be a chart of the zero set of the homogeneous ideal of `W`, that
is, the complement of a hypersurface in it, presented as a finite unramified cover. If every point
of `Z` lies on the affine cone over the Zariski closed set `V`, then `W ⊆ V`. -/
theorem subset_of_etaleChart {V : Set (Fin n → ℝ)} (hV : P.toQuasiProjectiveModel.IsClosed V)
    (subset : W ⊆ D.domain) (Z : EtaleChart (P.toQuasiProjectiveModel.ideal W))
    (above : ∀ z, ∃ p ∈ V, Proportional (P.θ p) (Z.φ.coords z)) : W ⊆ V := by
  -- An equation `F` of `V` vanishes on the chart, so lies in the ideal by the Nullstellensatz.
  refine fun x hx => hV.mem_of_proportional_of_mem_zeroLocus (subset hx) .rfl fun F hF => ?_
  have := Z.finiteEtale.etale.smooth
  have zero : Z.φ F = 0 := IsAlgClosed.eq_zero_of_forall_algHom_eq_zero (k := ℂ)
    fun z => (Z.φ.eval_coords z F).symm.trans (hF _ (above z))
  exact Z.ker_eq.le zero _ ⟨x, hx, .rfl⟩

/-- Let the preimage `W` in the domain of an irreducible subvariety of `Γ \ X` lie in the union of
the `Γ`-translates (`Zariski.orbit`) of a weakly special subdomain: `S = X ∩ (y + U_ℝ)` for a
rational subalgebra `U` normalised by `y ∈ X`, for example `S = X`. Then `W ∩ S` contains a
nonempty branch `B` (`IsBranch`) that is Zariski dense in `W`. -/
theorem exists_isBranch (hW : P.toQuasiProjectiveModel.IsSubvariety W) {U y}
    (hU : D.IsNormalisedSubalgebra U y) (covers : W ⊆ Zariski.orbit P.Γ (D.slice U y)) :
    ∃ B ⊆ W ∩ D.slice U y, D.IsBranch P.Γ B ∧ B.Nonempty ∧
      ∀ V, P.toQuasiProjectiveModel.IsClosed V → B ⊆ V → W ⊆ V := by
  -- A chart `Z` maps onto a dense part of the cone over `W`. Lift this map from the universal cover
  -- `e` of `Z` to the domain.
  have subset_domain : W ⊆ D.domain := hW.isClosed.subset
  have : (P.toQuasiProjectiveModel.ideal W).IsPrime :=
    (QuasiProjectiveModel.isSubvariety_iff.1 hW).2
  obtain ⟨Z, mem_cone, -⟩ :=
    P.toQuasiProjectiveModel.exists_etaleChart (coneOver_mono subset_domain)
  obtain ⟨e⟩ := ComplexPoint.nonempty_cover Z.finiteEtale
  obtain ⟨z₀⟩ : Nonempty e.Y := inferInstance
  obtain ⟨x₀, mem₀, start⟩ := mem_cone (e z₀)
  obtain ⟨F, ρ, -, equivariant : ∀ δ z, F (δ • z) = ρ δ • F z,
      lift : ∀ z, Proportional (P.θ (F z)) (Z.φ.coords (e z)), holomorphic⟩ :=
    P.isLocalEmbedding.exists_equivariant_lift P.isUniformization e mem_cone
      (x₀ := ⟨x₀, mem₀⟩) start
  -- The image of the lift is irreducible and lies in `W`, so in some translate `γ S`.
  have mem {z} {p : D.domain} (above : Proportional (P.θ p) (Z.φ.coords z)) : p.1 ∈ W :=
    hW.isClosed.mem_of_proportional_of_mem_zeroLocus p.2 above (Z.coords_mem_zeroLocus z)
  obtain ⟨γ, inside⟩ := (isBranch_range holomorphic equivariant).1
    |>.exists_subset_slice hU (range_subset_iff.2 fun z ↦ covers (mem (lift z)))
  rw [slice_smul γ.1] at inside
  -- The map `f = γ⁻¹ F` is a lift too, for the conjugate monodromy. Its image `B` lies in `S`.
  let f (z) : D.domain := γ⁻¹ • F z
  let B := range (f · |>.1)
  replace lift (z) : Proportional (P.θ (f z)) (Z.φ.coords (e z)) :=
    (P.proportional_act γ⁻¹.2 (F z).2).symm.trans (lift z)
  have branch : D.IsBranch P.Γ B := isBranch_range (ρ := (MulAut.conj γ⁻¹).toMonoidHom.comp ρ)
    (fun z ↦ (holomorphic z).mulVec (isRealAut_coe γ⁻¹.1).toIsMorphism)
    (by simp [f, equivariant, mul_smul])
  replace inside (z) : (f z).1 ∈ D.slice U y := mem_smul_set_iff_inv_smul_mem.1 (inside ⟨z, rfl⟩)
  refine ⟨B, range_subset_iff.2 fun z ↦ ⟨mem (lift z), inside z⟩, branch, range_nonempty _, ?_⟩
  -- All of `Z` lies over `B`, hence over any closed set `V` that contains `B`.
  exact fun V closed contains ↦ subset_of_etaleChart closed subset_domain Z
    (e.surjective.forall.2 fun z ↦ ⟨f z, contains ⟨z, rfl⟩, lift z⟩)

variable (P) in
/-- A weakly special subdomain `S = X ∩ (y + U_ℝ)`, given by its direction `U`, is a branch: it is
irreducible, and each `ad (x - x')` with `x, x' ∈ S` is a combination of the `γ - 1` with `γ S = S`.
This is Borel's density theorem for the stabiliser of `S`, in a linear form. -/
theorem isBranch_slice {U y} (hU : D.IsSliceDirection U y) : D.IsBranch P.Γ (D.slice U y) := by
  -- Let `B ⊆ S` be a dense branch of `Γ S`. It has the direction `U`.
  obtain ⟨B, inside, branch, ⟨b, hb⟩, dense⟩ :=
    exists_isBranch (P.isSubvariety_orbit_slice hU.1) hU.1 subset_rfl
  replace inside : B ⊆ D.slice U y := inside.trans inter_subset_right
  have same : rationalDirection B = U := branch.rationalDirection_eq hb hU inside
    fun V closed contains ↦ Zariski.subset_orbit.trans (dense V closed contains)
  -- What keeps `B` keeps its direction `U`, hence the slice `S` through its points.
  have keeps : MulAction.stabilizer D.aut B ≤ MulAction.stabilizer D.aut (D.slice U y) := by
    intro ε (keeps : ε • B = B)
    have stable : ε • U = U := by
      rw [← same, Subgroup.smul_def, int_smul_eq_map, ← rationalDirection_image,
        map_intCast_map_ratCast]
      exact congrArg rationalDirection keeps
    calc ε • D.slice U y
      _ = D.slice U (ε • b) := by
        rw [← slice_eq_of_mem (inside hb), ← slice_smul ε, stable]
      _ = D.slice U y := slice_eq_of_mem (inside (keeps.le ⟨b, hb, rfl⟩))
  refine ⟨hU.isAnalyticallyIrreducible_slice, fun x hx x' hx' ↦
    span_mono (image_mono (inf_le_inf_left _ keeps)) (branch.ad_mem ?_)⟩
  simpa [same] using! sub_mem hx.2 hx'.2

end Model

end HermitianDatum
