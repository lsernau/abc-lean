import Lib.MixedDomain.Model.Product
import Lib.Hermitian.PeriodMap.Branch
import Lib.Optimal.PilaZannier.Conjugates
import Lib.Hermitian.SliceConjugation.SpecialDim
import Lib.Automorphic.BailyBorel.EtaleLocus
import Lib.Optimal.FormModel.Rigidity

/-!
# Special subvarieties of a theta model

This file shows that Galois conjugation respects the special subvarieties of a mixed Shimura variety
in its theta model, with effective bounds. The mixed datum `M` has Lie algebra `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`
and domain `X × V_ℝ × W_ℂ`, with `X` hermitian symmetric and points `p = (y, v, s)`. The theta tower
`𝒯` embeds the quotient by an arithmetic group `Γ` in projective space over `ℚ(ζ)`, and `τ` is an
automorphism of `ℂ` that fixes `ζ`.

It is known that special sets are subvarieties (`specialStructure`) and that conjugate
points have special closures of equal dimension (`specialDim_eq_of_isConjugate`), so conjugates of
special sets are special (`isSpecial_conjugate`). The effective form
is that a reduced conjugate of a point of a small special subdomain lies on a small one of no larger
dimension (`exists_spanSizeLE_of_isConjugate`): conjugate the parts of the subalgebra in `𝔢`,
`V` and `W` and the torsion coset of the point separately. The outcome,
`ThetaTower.specialStructure`, is the setting of the counting, period and height arguments of
`New.Mixed`.

## Glossary

* *theta tower* (`ThetaTower`): principally polarised tori `A_y` over `X` with an algebraic model of
  the pure Shimura variety (the *pure tower*, over `ℚ(ζ)`).
* *model* (`𝒯.model`, coordinates `𝒯.θ`): the embedding by products of a level-four theta coordinate
  (`thetaCoord`) and a coordinate of the pure model.
* *kind*: a coordinate of `W`, or none; it indexes the blocks of theta coordinates.
* *boundary* (`boundary`): where all theta coordinates of one kind vanish or `y` is at a cusp;
  a point is *good* at a `p`-adic place (`IsGoodAt`) if inertia fixes it and it reduces off this.
* *special subdomain* `X_U` (`specialSubdomain`): the points whose Hodge cocharacter `μ` lies in
  `U_ℂ`, for a rational subalgebra `U`; a *special set* is a `Γ`-orbit of a nonempty one.
* *slice* (`slice U p`): the points `q` with `μ q - μ p ∈ U_ℂ`; weakly special if `μ p` normalises
  `U_ℂ`.
* *special dimension* (`specialDim p`): the dimension of `X_U` for the Mumford–Tate algebra `U` of
  `p`, the least `U` with `p ∈ X_U`.
* *complexity at most `B`* (`IsSpecialOfComplexityLE`): `U` is spanned by integral vectors with
  entries at most `B` in absolute value.
* *scale* (`GrowthScale`): sequences `σ.dim s ≤ σ s`, so fast growing that an arithmetic operation
  costs one step of `s`; *small* means at most `σ (s + c)` for a numeral `c`.
* *reduced point* (`reducedSet b`): `y` lies in a Siegel set with constant `b`, and `‖v‖` and
  `|Re s|` are at most `b`.
* *conjugate* (`IsConjugate τ p p'`): `τ` carries the image of `p` to that of `p'`; the *conjugate
  set* (`conjugate`) consists of the conjugates of the points of a set.
* *marking* (`IsMarking`): a matrix over `ℤ̂` by which `τ` carries the torsion points of `A_y` to
  those of `A_y'`.
* *defined over `k`* (`IsDefinedOver`): the number field `k` contains `ζ` and all ratios of
  coordinates of the point.
* *bounded tower* (`ConstantsLE b`): the datum, the number of coordinates and the constants of the
  effective theory of the pure tower are at most `b`.
* *special structure* (`specialStructure`): the special subvarieties with the special closures of
  points.
* *marked model* (`uniformizedModel`): the domain as a covering, with group `Γ`, of its image, with
  boundary monomials and conjugation of points.
* *universal tower* (`universalThetaTower`): the tower of the universal abelian variety over Siegel
  space times a domain `S`.

Reference: Gao, Towards the André-Oort conjecture for mixed Shimura varieties, 2017, Remark 5.5,
Lemma 5.11; Pink 2005, Remark 4.9; Daw, Ren, Applications of the hyperbolic Ax-Schanuel conjecture,
2018, §11 (pure case).
-/

open Matrix MvPolynomial Set Topology Module
open scoped Pointwise

noncomputable section

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {p p' : M.Point} {τ : ℂ ≃+* ℂ}
      {S : Set M.Point}

/-! ### Special subvarieties -/

/-- The dimension in the model of the `Γ`-orbit of a nonempty `X_U` is the complex dimension of
`X_U`. -/
theorem dim_smul_specialSubdomain {U} (hp : p ∈ specialSubdomain U) :
    𝒯.model.dim (Zariski.orbit 𝒯.Γ (specialSubdomain U)) = sliceDim U :=
  (isSubvariety_and_dim_smul_specialSubdomain hp).2

/-- The dimension in the model of the special closure of `p` is that of the least special subdomain
through `p`. -/
theorem dim_specialClosure (hp : p ∈ M.domain) :
    𝒯.model.dim (specialClosure 𝒯.Γ p) = specialDim p :=
  dim_smul_specialSubdomain (mem_specialSubdomain_mumfordTateAlgebra hp)

/-- The whole domain is a special set of complexity at most one. -/
theorem isSpecialOfComplexityLE_domain : IsSpecialOfComplexityLE 𝒯.Γ M.domain 1 := by
  refine ⟨⊤, ?_, Submodule.spanSizeLE_top, ?_⟩ <;> rw [specialSubdomain_top]
  · exact ⟨(M.pure.base, 0, 0), M.pure.base_mem_domain⟩
  · exact (Zariski.orbit_eq_self_iff.2 fun a _ p => (a.smul_mem_domain_iff p).2).symm

variable (𝒯) in
/-- **The special structure of a theta tower**: the special sets as subvarieties of the model. The
hull of a point is its special closure. In this form the general theory of optimal points and
subvarieties applies to the mixed Shimura variety. -/
def specialStructure : 𝒯.model.SpecialStructure where
  Special := IsSpecial 𝒯.Γ
  hull := specialClosure 𝒯.Γ
  isSubvariety := by
    rintro _ ⟨U, ⟨p, hp⟩, rfl⟩
    exact (isSubvariety_and_dim_smul_specialSubdomain hp).1
  isLeast_hull _ := isLeast_specialClosure
  countable_special := by
    refine (countable_range (Zariski.orbit 𝒯.Γ ∘ specialSubdomain)).mono ?_
    exact fun _ ⟨U, _, eq⟩ => ⟨U, eq.symm⟩

/-- The hull of `p` in the special structure has dimension `specialDim p`. -/
theorem dim_hull (hp : p ∈ M.domain) : 𝒯.specialStructure.hullDim p = specialDim p :=
  dim_specialClosure hp

/-! ### Conjugation -/

variable (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ) (h : 𝒯.model.IsConjugate τ p p')
include fix h

/-- **A Galois conjugate of a point of a small special subvariety lies on a small one.** Let `τ` fix
the field of definition and carry the image of `p` to that of `p'`. Let the datum have size
`σ.dim s`, let `p` lie on a special set `S` of complexity at most `σ s`, and let `p'` be a reduced
point with constant `σ s` (`reducedSet`). Then `p' ∈ X_U'` for some `U'` spanned by integral vectors
with entries at most `σ (s + 300)`, and `dim X_U' ≤ dim S`. -/
theorem exists_spanSizeLE_of_isConjugate {σ : GrowthScale} {s} (size : M.SizeLE (σ.dim s))
    (hS : IsSpecialOfComplexityLE 𝒯.Γ S (σ s)) (hp : p ∈ S)
    (reduced : p' ∈ M.reducedSet (σ s)) : ∃ U', U'.SpanSizeLE (σ (s + 300)) ∧
      p' ∈ specialSubdomain U' ∧ sliceDim U' ≤ 𝒯.model.dim S := by
  -- Let `S` be the orbit of `X_U`. Conjugate the parts of `U` and the torsion coset of `p`. The
  -- projectors onto the parts have the same denominators after conjugation, so the parts are small
  -- at a reduced point; the order of the coset does not change.
  obtain ⟨U, -, small, rfl⟩ := hS
  -- Translate `p` into `X_U`.
  obtain ⟨a, ha, p, hp, rfl⟩ := hp
  replace h : 𝒯.model.IsConjugate τ p p' := (isConjugate_smul ha hp.1).trans h
  rw [dim_smul_specialSubdomain hp]
  obtain ⟨u, g, marking, isMarking⟩ := exists_marking_of_isConjugate fix h
  have stable := isNormalizedBy_of_mem_specialSubdomain hp
  -- The pure and abelian parts are carried to `H` and `B`, with the same denominators.
  obtain ⟨H, hH, carries, dim_le⟩ : ∃ H, M.pure.IsNormalisedSubalgebra H p'.y ∧
      (purePart U).IsAdelicImage u.1 H ∧
      M.pure.sliceDim H.normalizer ≤ M.pure.sliceDim (purePart U) :=
    𝒯.pureTower.exists_sliceDim_normalizer_le marking stable.purePart (y_mem_realSpan_purePart hp)
  obtain ⟨B, image, hB : M.IsAbelianSubspace p'.y B⟩ :=
    isMarking.exists_isAdelicImage stable.isAbelianSubspace_abelianPart h.right_mem
  obtain ⟨H_small, abelian⟩ : H.SpanSizeLE (σ (s + 50)) ∧ B.SpanSizeLE (σ (s + 50)) :=
    size.spanSizeLE_of_den_eq small hH hB reduced.1 carries.den_eq
      (isMarking.den_orthogonalProj_eq image)
  have pure : H.normalizer.SpanSizeLE (σ (s + 60)) :=
    LieLattice.spanSizeLE_normalizer (size.pure.toSizeLE.mono (by small)) H_small
  -- The brackets of `B` lie in the toric part.
  have pairs : Submodule.map₂ (M.pairing ℚ) B B ≤ toricPart U :=
    (isMarking.map₂_pairing_le_of_isAdelicImage image).trans map₂_pairing_le_toricPart
  -- Its stabiliser `Z` in the normalizer of `H` is small.
  obtain ⟨Z, le : Z ≤ H.normalizer, Z_small : Z.SpanSizeLE (σ (s + 100)), subalgebra, y_mem,
      acts⟩ := hB.exists_stabilizing_subalgebra_mem_realSpan (size.mono (by small))
    (abelian.mono (by small)) hH.normalizer.isSubalgebra hH.mem_realSpan_normalizer pure
  -- The point `p` lies on a torsion coset of the parts in `V` and `W`, of small order `q`.
  obtain ⟨c, c_mem, ne, c_x, c_le⟩ := small.exists_t_ne_zero hp size
  obtain ⟨q, ⟨pos, q_le⟩, z, w, on_coset⟩ : ∃ q ∈ Icc 1 (σ (s + 12)), ∃ z w,
      M.intTranslation z w • p.dilate q ∈ M.coset (abelianPart U) (toricPart U) p.y :=
    PolarizedMixedDatum.exists_bounded_dilate_mem_coset hp c_mem ne c_x c_le
  -- So does `p'`: the multiple `q p` has the conjugate `q p'` and a conjugate `x` on the coset of
  -- `B`, and these differ by an integral translation.
  obtain ⟨x, on_coset' : x ∈ M.coset B (toricPart U) p'.y, to_x⟩ :=
    exists_isConjugate_mem_coset marking isMarking image hB pairs on_coset
  have multiple : 𝒯.model.IsConjugate τ (p.dilate q) (p'.dilate q) := isConjugate_dilate fix h q
  have same : Proportional (𝒯.θ (p'.dilate q)) (𝒯.θ x) := multiple.proportional
    ((isConjugate_smul (intTranslation_mem_Γ z w) multiple.left_mem).trans to_x)
  obtain ⟨l, m, rfl⟩ : ∃ l m, x = M.intTranslation l m • p'.dilate q :=
    M.exists_eq_intTranslation_smul on_coset'.1
      ((proportional_comp_θ_iff (σ := .refl ℂ) multiple.right_mem).1 same).1
  obtain ⟨U', small', hp', rfl, rfl, toric_eq⟩ : ∃ U', U'.SpanSizeLE (σ (s + 155)) ∧
      p' ∈ specialSubdomain U' ∧ purePart U' = Z ∧ abelianPart U' = B ∧
        toricPart U' = toricPart U :=
    exists_spanSizeLE_of_mem_coset (size.mono (by small)) (t_le := by small) pos
      (reducedSet_mono (by small) reduced) (abelian.mono (by small))
      ((small.toricPart size).mono (by small)) pairs on_coset' subalgebra acts y_mem Z_small
  refine ⟨U', small'.mono (by small), hp', ?_⟩
  -- The dimension is a sum over the three parts, and only the pure one can change.
  have stable' := isNormalizedBy_of_mem_specialSubdomain hp'
  have pure_le : M.pure.sliceDim (purePart U') ≤ M.pure.sliceDim H.normalizer :=
    PeriodDomain.sliceDim_mono le
  grw [stable'.sliceDim_eq_pure_add_abelian_add_toric,
    stable.sliceDim_eq_pure_add_abelian_add_toric, toric_eq, image.finrank_eq, ← dim_le, pure_le]

omit fix h in
/-- The model with its collection of special subvarieties is defined over each field `K` that
contains `ζ` (`IsDefinedOver`). So the automorphisms of `ℂ` over `K` permute the special
subvarieties. -/
theorem isDefinedOver_specialStructure {K : Subfield ℂ} (hζ : 𝒯.pureTower.ζ ∈ K) :
    𝒯.specialStructure.IsDefinedOver K := fun τ p hp => by
  have fix : (τ : ℂ ≃+* ℂ) 𝒯.pureTower.ζ = 𝒯.pureTower.ζ := τ.commutes ⟨_, hζ⟩
  obtain ⟨q, h⟩ := exists_isConjugate fix hp
  -- At a large enough step `s` of any scale the datum and the hull of `p` are small and `q` is
  -- reduced. So `q` lies on a special subdomain `X_U` of no larger dimension.
  obtain ⟨s, size, small, reduced⟩ := ((M.eventually_sizeLE .slowest).and <|
    (eventually_isSpecialOfComplexityLE_specialClosure 𝒯.Γ hp _).and <|
      eventually_mem_reducedSet h.right_mem _).exists
  obtain ⟨U, -, mem : q ∈ specialSubdomain U, dim_le⟩ :=
    exists_spanSizeLE_of_isConjugate fix h size small (𝒯.specialStructure.mem_hull hp) reduced
  refine ⟨q, h, ?_⟩
  calc _ = specialDim q := dim_hull mem.1
    _ ≤ sliceDim U := sliceDim_mono (mumfordTateAlgebra_le mem)
    _ ≤ _ := dim_le

/-- If `τ` fixes `ζ` and carries `p` to `p'`, the least special subdomains through `p` and `p'` have
the same dimension. -/
theorem specialDim_eq_of_isConjugate : specialDim p' = specialDim p := by
  -- `τ` is an automorphism over its fixed field, which contains `ζ`.
  rw [← 𝒯.dim_hull h.left_mem, ← 𝒯.dim_hull h.right_mem]
  exact (isDefinedOver_specialStructure (K := FixedBy.subfield ℂ τ) fix).dim_hull_eq_of_isConjugate
    (τ := .ofRingEquiv Subtype.property) h

/-- If `τ` fixes `ζ` and carries `p` to `p'`, it carries the special closure of `p` onto that of
`p'`. -/
theorem conjugate_specialClosure :
    𝒯.model.conjugate τ (specialClosure 𝒯.Γ p) = specialClosure 𝒯.Γ p' :=
  (isDefinedOver_specialStructure (K := FixedBy.subfield ℂ τ) fix).conjugate_hull
    (τ := .ofRingEquiv Subtype.property) h

omit h in
/-- If `τ` fixes `ζ`, the conjugate of a special subvariety is special of the same dimension. -/
theorem isSpecial_conjugate {S} (hS : IsSpecial 𝒯.Γ S) : IsSpecial 𝒯.Γ (𝒯.model.conjugate τ S) ∧
    𝒯.model.dim (𝒯.model.conjugate τ S) = 𝒯.model.dim S :=
  (isDefinedOver_specialStructure (K := FixedBy.subfield ℂ τ) fix).special_conjugate
    (.ofRingEquiv Subtype.property) hS

end PolarizedMixedDatum.ThetaTower


