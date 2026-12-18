import Lib.Hermitian.Datum.Product
import Lib.GradedDatum.EmbeddingExistence

/-!
# The image of an embedding of a graded Shimura datum

This file identifies the domain of a mixed Shimura datum with a special subdomain of an ambient
datum, of Siegel type times a pure factor. The datum `D` is a Lie lattice `P = P₀ ⊕ P₁ ⊕ P₂`
graded by `w`. An
embedding `e` (`GradedShimuraDatum.Embedding`) gives a homomorphism `e.hom` from `P` to the ambient
Lie algebra, a map `e` of domains, and a linear "map back" `e.mapBack` that inverts `e.hom` modulo
its kernel. The image algebra is spanned by the image of `P` and the shift `δ = w' - e.hom w`, where
`w'` is the ambient grading element; its special subdomain is called the leaf.

The embedding maps the domain bijectively onto the leaf (`injOn`, `image_domain`), and the subdomain
of a rational subalgebra onto a special subdomain (`image_specialSubdomain`), because `e.mapBack` is
a homomorphism on the image algebra and recovers a point from the Hodge cocharacter of its image.
The heights of these ambient subalgebras are bounded by terms of a fast-growing sequence `σ`
(`GrowthScale`). An ambient automorphism restricts to at most one integral automorphism of `D`
(`RestrictsTo.unique`), and a restriction that is an invertible integral matrix is such an
automorphism (`RestrictsTo.mem_aut`). An integral translation by `e.hom x`, with `x ∈ P₁ ⊕ P₂`,
restricts to `exp (ad x)`. Up to `P₂ ⊗ ℂ` the real automorphisms act transitively on the domain
(`exists_eq_smul_basePoint_sub`). `Lib.GradedDatum.Chart` and `Lib.GradedDatum.EmbeddingLevel`
continue from here.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, 2.26; Gao, Towards
the André-Oort conjecture for mixed Shimura varieties, 2017 (arXiv 1310.1302), Lemma 2.12, Prop.
2.6(1), Def. 2.7.
-/

open Matrix PolarizedMixedDatum Set LieLattice

noncomputable section

namespace GradedShimuraDatum

namespace Embedding

variable {n : ℕ} {D : GradedShimuraDatum n} (e : D.Embedding) {μ ν x : Fin n → ℂ}
  {U : Submodule ℚ (Fin n → ℚ)} {σ : GrowthScale} {s : ℕ}

/-! ### The image algebra -/

section Algebra

variable {K : Type} [Field K] [CharZero K] {a b : e.ambientDatum.LieAlg K}

/-- The bracket of `e.hom x + t δ` and `e.hom y + t' δ` is the image of the bracket of `x` and
`y`. -/
theorem hom_add_lie (x y : Fin n → K) (t t' : K) :
    ⁅e.hom K x + t • e.shift K, e.hom K y + t' • e.shift K⁆ = e.hom K ⁅x, y⁆ := by
  simp [hom_ad, shift_lie, ← lie_skew (e.hom K x) (e.shift K), -lie_skew]

/-- The image algebra: the rational subalgebra of the ambient Lie algebra spanned by the image of
`P` and the shift `δ`. Its special subdomain, the leaf, is the image of the domain. -/
def imageAlgebra : LieSubalgebra ℚ (e.ambientDatum.LieAlg ℚ) where
  toSubmodule := (e.hom ℚ).range ⊔ ℚ ∙ e.shift ℚ
  lie_mem' := by
    simp only [Submodule.mem_carrier, SetLike.mem_coe, Submodule.mem_sup,
      Submodule.mem_span_singleton]
    rintro _ _ ⟨_, ⟨x, rfl⟩, _, ⟨t, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, _, ⟨t', rfl⟩, rfl⟩
    exact ⟨_, ⟨_, (e.hom_add_lie x y t t').symm⟩, 0, ⟨0, zero_smul ..⟩, add_zero _⟩

theorem imageAlgebra_le : e.imageAlgebra.toSubmodule ≤ e.imageAlgebra.piBaseChange ℚ :=
  fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩

theorem mem_imageAlgebraSpan_iff :
    a ∈ e.imageAlgebra.piBaseChange K ↔ ∃ x, ∃ t : K, e.hom K x + t • e.shift K = a := by
  simp [imageAlgebra, hom, shift, Submodule.piBaseChange_sup, apply_ite,
    Submodule.piBaseChange_range, Submodule.piBaseChange_span, Submodule.mem_sup,
    Submodule.mem_span_singleton]
  rfl

theorem hom_mem_imageAlgebraSpan (x : Fin n → K) : e.hom K x ∈ e.imageAlgebra.piBaseChange K :=
  e.mem_imageAlgebraSpan_iff.2 ⟨x, 0, by simp⟩

/-- The map back recovers the bracket `[x, y]` from its image if `x` has no component in the kernel
of `e.hom`. -/
theorem mapBack_hom_lie {x : Fin n → K} (hx : e.kernelProj.map (↑) *ᵥ x = 0) (y : Fin n → K) :
    e.mapBack K (e.hom K ⁅x, y⁆) = ⁅x, y⁆ := by
  rw [mapBack_hom, e.isEndomorphism_kernel.mulVec_lie, hx, zero_lie, sub_zero]

variable {e} (ha : a ∈ e.imageAlgebra.piBaseChange K)
include ha

/-- For `a` in the image algebra, `e.mapBack a` has no component in the kernel of `e.hom`. -/
theorem kernel_mulVec_mapBack : e.kernelProj.map (↑) *ᵥ e.mapBack K a = 0 := by
  obtain ⟨x, t, rfl⟩ := e.mem_imageAlgebraSpan_iff.1 ha
  simp [mapBack_hom, mapBack_shift, mulVec_sub, ← map_mul_ratCast, e.isIdempotentElem_kernel.eq]

/-- An element `a` of the image algebra is determined by `e.mapBack a` and its coefficient `t` of
the ambient grading element `w'`: it is `e.hom (e.mapBack a) + t δ`. -/
theorem hom_mapBack_add : e.hom K (e.mapBack K a) + a.t • e.shift K = a := by
  obtain ⟨x, t, rfl⟩ := e.mem_imageAlgebraSpan_iff.1 ha
  -- The shift is zero unless no image has a component along `w'`.
  have coefficient : (e.hom K x + t • e.shift K).t • e.shift K = t • e.shift K := by
    by_cases zero : D.w = 0 <;> simp [shift, zero, t_hom, gradingCoeff]
  rw [coefficient]
  simp [mapBack_hom, mapBack_shift, hom_kernel]

/-- If `a` lies in the image algebra and has no component along `w'`, then `e.hom (e.mapBack a) =
a`. -/
theorem hom_mapBack (t_eq : a.t = 0) : e.hom K (e.mapBack K a) = a := by
  simpa [t_eq] using hom_mapBack_add ha

/-- An element of the image algebra with no component along `w'` is an image. -/
theorem exists_hom_eq (t_eq : a.t = 0) : ∃ x, e.hom K x = a := ⟨_, hom_mapBack ha t_eq⟩

/-- **The map back is a homomorphism** of Lie algebras on the image algebra. -/
theorem mapBack_lie (hb : b ∈ e.imageAlgebra.piBaseChange K) :
    e.mapBack K ⁅a, b⁆ = ⁅e.mapBack K a, e.mapBack K b⁆ := by
  have image : ⁅a, b⁆ = e.hom K ⁅e.mapBack K a, e.mapBack K b⁆ := by
    rw [← e.hom_add_lie _ _ a.t b.t, hom_mapBack_add ha, hom_mapBack_add hb]
  rw [image, e.mapBack_hom_lie (kernel_mulVec_mapBack ha)]

end Algebra

/-! ### The map of domains -/

section Point

variable {J v : Fin n → ℝ} (hJ : D.IsPurePoint (D.gradingElement ℝ) J) (hv : v ∈ D.gradedPiece ℝ 1)
    (hx : x ∈ D.gradedPiece ℂ 2)
include hJ hv hx

/-- The image of the point `(J, v, x)`, less half the shift `δ = w' - e.hom w`, is the cocharacter
of the ambient point whose components are the images of `J`, `v` and `x`. -/
theorem hom_point_sub_shift : e.hom ℂ (D.point J v x) - (2⁻¹ : ℂ) • e.shift ℂ =
    (Point.mk (e.hom ℝ J).x (e.hom ℝ v).v (e.hom ℂ x).s : e.ambientDatum.Point).μ := by
  -- This is clear for `(J, 0, 0)`. Apply the exponential of the image of `y = v + x`, which fixes
  -- `δ`.
  have pure : e.hom ℂ (D.point J 0 0) - (2⁻¹ : ℂ) • e.shift ℂ =
      .mk (-1 / 2) (-Complex.I • Complex.ofReal ∘ (e.hom ℝ J).x) 0 0 := by
    rw [point_zero_zero_eq_smul_sub_gradingElement, map_sub, map_smul, map_smul, sub_sub,
      ← smul_add, hom_add_shift, hom_ofReal, e.hom_of_mem_gradedPiece_zero hJ.mem, t_hom,
      gradingCoeff_dotProduct_of_isPurePoint hJ]
    ext1 <;> norm_num
  let y := Complex.ofReal ∘ v + x
  have hy : y ∈ D.unipotentRadicalOf ℂ := add_mem_radical (ofReal_mem_degrees hv) hx
  have image : e.hom ℂ y = .mk 0 0 (Complex.ofReal ∘ (e.hom ℝ v).v) (e.hom ℂ x).s := by
    rw [e.hom_add_of_mem (ofReal_mem_degrees hv) hx, hom_ofReal]
    rfl
  calc _ = e.ambientDatum.expAd (e.hom ℂ y).v (e.hom ℂ y).s
        (e.hom ℂ (D.point J 0 0) - (2⁻¹ : ℂ) • e.shift ℂ) := by
        rw [map_sub, map_smul, e.expAd_shift hy, ← e.hom_innerAut hy, point_eq_innerAut hv hx]
    _ = _ := by
        rw [pure, image]
        exact (Point.μ_eq_expAd (.mk _ _ _)).symm

/-- The embedding maps the point `(J, v, x)` to the ambient point whose components are the images of
`J`, `v` and `x`. -/
theorem toFun_point : e (D.point J v x) = .mk (e.hom ℝ J).x (e.hom ℝ v).v (e.hom ℂ x).s := by
  rw [toFun, e.hom_point_sub_shift hJ hv hx, Point.ofCocharacter_μ]

end Point

/-- For `μ` in the domain, the Hodge cocharacter of `e μ` is `e.hom μ - δ / 2`. -/
theorem μ_toFun (hμ : μ ∈ D.domain) : (e μ).μ = e.hom ℂ μ - (2⁻¹ : ℂ) • e.shift ℂ := by
  obtain ⟨J, v, z, hJ, hv, hz, rfl⟩ := domain_subset_periodPoints hμ
  rw [e.toFun_point hJ hv hz, e.hom_point_sub_shift hJ hv hz]

/-- The linear map `e.mapBack` inverts the map of domains: it sends the Hodge cocharacter of the
ambient point `e μ` back to the point `μ` of the domain. -/
theorem mapBack_μ (hμ : μ ∈ D.domain) : e.mapBack ℂ (e μ).μ = μ := by
  simp [e.μ_toFun hμ, mapBack_hom, mapBack_shift, e.kernel_mulVec_of_mem_domain hμ]

/-- The map `e.hom` sends the difference of two points of the domain to the difference of the Hodge
cocharacters of their images. -/
theorem hom_sub_eq_μ_sub_μ (hμ : μ ∈ D.domain) (hν : ν ∈ D.domain) :
    e.hom ℂ (μ - ν) = (e μ).μ - (e ν).μ := by
  simp [e.μ_toFun hμ, e.μ_toFun hν]

/-- The ambient pure point of a point of the domain is the component in `𝔰𝔭(H) ⊕ 𝔰_F` of the
image of its pure part. -/
theorem toPure_eq (hμ : μ ∈ D.domain) : e.toPure μ = (e.hom ℝ (D.purePart μ)).x := by
  obtain ⟨J, v, z, hJ, hv, hz, rfl⟩ := domain_subset_periodPoints hμ
  rw [toPure, e.toFun_point hJ hv hz, purePart_point hJ hv hz, Point.y_mk]

/-- The ambient space `V` has two copies of the standard representation for each polarisation `o`.
The image of a point of the domain has no component in the second copy. -/
theorem v_toFun_inr (hμ : μ ∈ D.domain) (o) : (e μ).v ∘ powerSummand (.inr o) = 0 := by
  obtain ⟨J, v, z, hJ, hv, hz, rfl⟩ := domain_subset_periodPoints hμ
  rw [e.toFun_point hJ hv hz, Point.v_mk, v_hom_inr]

/-- For `μ` in the domain, `e.hom` intertwines `ad μ` with the adjoint action of the Hodge
cocharacter of `e μ`. -/
theorem hom_lie (hμ : μ ∈ D.domain) (x : Fin n → ℂ) :
    e.hom ℂ ⁅μ, x⁆ = ⁅(e μ).μ, e.hom ℂ x⁆ := by
  rw [e.μ_toFun hμ, sub_lie, smul_lie, shift_lie, smul_zero, sub_zero, hom_ad]

/-- The embedding maps the domain into the ambient domain. -/
theorem mapsTo : MapsTo e D.domain e.ambientDatum.domain := fun μ hμ => by
  refine HermitianDatum.mem_domain_prod.2 ?_
  simpa [e.toPure_eq hμ, x_hom, Function.comp_def] using
    And.intro (e.ofMatrix_rep_purePart_mem_domain hμ)
      (e.extension.mapsTo_diagonal (e.factor.mapsTo μ hμ))

/-- A left inverse of the embedding of the domain in the ambient domain. It serves to read a
function on the domain as a function on its image; its values off the image play no part. -/
def back (p : e.ambientDatum.Point) : Fin n → ℂ := e.mapBack ℂ p.μ

/-- The map `e.back` is a left inverse of the embedding on the domain. -/
theorem back_toFun : LeftInvOn e.back e D.domain := fun _ => e.mapBack_μ

/-- The embedding is injective on the domain. -/
theorem injOn : InjOn e D.domain := e.back_toFun.injOn

/-- Translating a point by `-x`, for `x ∈ P₂ ⊗ ℂ`, subtracts the image of `x` from the central
component of the ambient point and leaves its other components unchanged. -/
theorem toFun_sub (hx : x ∈ D.gradedPiece ℂ 2) :
    e (μ - x) = .mk (e μ).y (e μ).v ((e μ).s - (e.hom ℂ x).s) := by
  rw [toFun, map_sub, e.hom_of_mem_gradedPiece_two hx]
  ext1 <;> simp [toFun, Point.ofCocharacter]
  abel

/-! ### The leaf -/

/-- The embedding maps the domain into the leaf, the special subdomain of the image algebra. -/
theorem toFun_mem_specialSubdomain_imageAlgebra (hμ : μ ∈ D.domain) :
    e μ ∈ PolarizedMixedDatum.specialSubdomain e.imageAlgebra :=
  ⟨e.mapsTo hμ,
    e.mem_imageAlgebraSpan_iff.2 ⟨μ, -2⁻¹, by rw [e.μ_toFun hμ, neg_smul, sub_eq_add_neg]⟩⟩

/-- For `μ` in the domain, the Hodge cocharacter of `e μ` normalises the image algebra. -/
theorem isNormalizedBy_imageAlgebra (hμ : μ ∈ D.domain) : IsNormalizedBy e.imageAlgebra (e μ) :=
  isNormalizedBy_of_mem_specialSubdomain (e.toFun_mem_specialSubdomain_imageAlgebra hμ)

/-- On the image algebra the map back intertwines the adjoint actions of `μ` and of the Hodge
cocharacter of `e μ`. -/
theorem mapBack_lie_μ (hμ : μ ∈ D.domain) {b} (hb : b ∈ e.imageAlgebra.complexSpan) :
    e.mapBack ℂ ⁅(e μ).μ, b⁆ = ⁅μ, e.mapBack ℂ b⁆ := by
  rw [mapBack_lie (e.toFun_mem_specialSubdomain_imageAlgebra hμ).2 hb, e.mapBack_μ hμ]

/-- The image algebra contains the ambient grading element `w'`. -/
theorem weight_mem_imageAlgebraSpan :
    (.mk 1 0 0 0 : e.ambientDatum.LieAlg ℂ) ∈ e.imageAlgebra.complexSpan :=
  e.mem_imageAlgebraSpan_iff.2 ⟨D.gradingElement ℂ, 1, by simp [hom_add_shift]⟩

/-- The step that gives both `image_domain` and transitivity. Every point of the leaf, the special
subdomain of the algebra spanned by the image of `P` and the shift, is the image under the
embedding of some `a μ₀ + z`, where `μ₀` is the base point of the domain, `a` a real automorphism
and `z ∈ P₂ ⊗ ℂ`. -/
theorem exists_isRealAut_of_mem_specialSubdomain {p : e.ambientDatum.Point}
    (hp : p ∈ PolarizedMixedDatum.specialSubdomain e.imageAlgebra) : ∃ a, D.IsRealAut a ∧
      ∃ z ∈ D.gradedPiece ℂ 2, e (a.map Complex.ofReal *ᵥ D.basePoint + z) = p := by
  -- The leaf is the slice through the image `(y₀, 0, 0)` of the base point. By its equations
  -- `p = (exp (ad b.x) y₀, c.v, d.s)` for elements `b`, `c`, `d` of the image algebra.
  have base := e.toFun_mem_specialSubdomain_imageAlgebra basePoint_mem
  rw [basePoint, e.toFun_point D.base_mem (zero_mem _) (zero_mem _)] at base
  have stable := isNormalizedBy_of_mem_specialSubdomain base
  obtain ⟨pure, abelian, toric⟩ := (mem_specialSubdomain_iff_of_mem base).1 hp
  obtain ⟨_, ⟨mem, -⟩, y_eq⟩ := stable.purePart.mem_slice_iff_exists_innerAut.1 pure
  obtain ⟨b, ⟨hb, b_t⟩, rfl⟩ := piBaseChange_parts.1.le mem
  obtain ⟨c, ⟨hc, c_t, -⟩, c_v : c.v = p.v⟩ := piBaseChange_parts.2.1.le (by simpa using abelian)
  obtain ⟨d, ⟨hd, ⟨d_t, -⟩, -⟩, d_s : d.s = p.s⟩ :=
    piBaseChange_parts.2.2.le (by simpa using toric)
  -- They have no component along `w'`, so are images. Take the components `x ∈ P₀`, `v ∈ P₁` and
  -- `z ∈ P₂ ⊗ ℂ` of their preimages.
  obtain ⟨b, rfl⟩ := exists_hom_eq hb b_t
  obtain ⟨c, rfl⟩ := exists_hom_eq hc c_t
  obtain ⟨d, rfl⟩ := exists_hom_eq hd d_t
  let x := D.proj ℝ 0 *ᵥ b
  let v := D.proj ℝ 1 *ᵥ c
  let z := D.proj ℂ 2 *ᵥ d
  have hv : v ∈ D.gradedPiece ℝ 1 := proj_mulVec_mem _ _
  have hz : z ∈ D.gradedPiece ℂ 2 := proj_mulVec_mem _ _
  -- As `x` has no component along `w`, the map `g = exp (ad x)` is a graded automorphism. Take
  -- `a = exp (ad v) g`.
  let g := D.innerAut ℝ x
  have zero : (↑) ∘ D.gradingCoeff ⬝ᵥ x = 0 := (gradingCoeff_dotProduct_proj b).trans b_t
  have graded : D.IsGradedAut g :=
    ⟨isRealAut_innerAut fun t ht => by simp [lie_of_mem_gradedPiece_two x ht, zero],
      innerAut_mulVec_of_commute (by simp [lie_gradingElement_of_mem (proj_mulVec_mem 0 _), x])⟩
  have real : D.IsRealAut (D.innerAut ℝ v * g) :=
    (isRealAut_innerAut_of_mem_unipotentRadicalOf (mem_degrees_of_subset hv)).mul graded.1
  have point_eq : (D.innerAut ℝ v * g).map Complex.ofReal *ᵥ D.basePoint + z =
      D.point (g *ᵥ D.base) v z := by
    simp [point_eq_mulVec_add graded.isPurePoint hv hz (zero_mem _), map_ofReal_mul,
      ← mulVec_mulVec, basePoint, mulVec_point_zero_zero graded.mulVec_w]
  refine ⟨_, real, z, hz, ?_⟩
  rw [point_eq, e.toFun_point graded.isPurePoint hv hz]
  refine Point.ext ?_ ((e.v_hom_proj c).trans c_v) ((e.s_hom_proj d).trans d_s)
  calc (e.hom ℝ (g *ᵥ D.base)).x
      = e.ambientDatum.pure.innerAut ℝ (e.hom ℝ x).x *ᵥ (e.hom ℝ D.base).x :=
        e.isHom_pure.mulVec_innerAut_mulVec x D.base
    _ = p.y := by rw [y_eq, ← e.x_hom_proj b, Point.y_mk]

/-- **The image of the domain is the leaf**, the special subdomain of the image algebra. -/
theorem image_domain : e '' D.domain = PolarizedMixedDatum.specialSubdomain e.imageAlgebra :=
  subset_antisymm
    (image_subset_iff.2 fun _ => e.toFun_mem_specialSubdomain_imageAlgebra) fun _ hp =>
    have ⟨_, ha, _, hz, image⟩ := e.exists_isRealAut_of_mem_specialSubdomain hp
    ⟨_, add_mem_domain (ha.mulVec_mem_domain basePoint_mem) hz, image⟩

/-- The map back is the inverse of the embedding: the points of the domain in a set `T` are mapped
onto the points of the leaf whose Hodge cocharacter is mapped back into `T`. -/
theorem image_domain_inter (T : Set (Fin n → ℂ)) : e '' (D.domain ∩ T) =
    {p ∈ PolarizedMixedDatum.specialSubdomain e.imageAlgebra | e.mapBack ℂ p.μ ∈ T} := by
  rw [inter_comm, e.back_toFun.image_inter', e.image_domain, inter_comm]
  rfl

/-- The image of the domain is the slice (weakly special subdomain) in the direction of the image
algebra through the image of any of its points. -/
theorem image_domain_eq_slice (hμ : μ ∈ D.domain) : e '' D.domain = slice e.imageAlgebra (e μ) := by
  rw [slice_eq_specialSubdomain (e.toFun_mem_specialSubdomain_imageAlgebra hμ), e.image_domain]

/-! ### Restriction of ambient automorphisms -/

/-- The ambient automorphism `a` restricts to the map `f` of `P_ℂ` to itself: the map `Λ = e.hom` of
Lie algebras intertwines them, `f` does not change the component in the kernel of `Λ`, and `a` fixes
the central element `w' - Λ w` of the image algebra. -/
structure RestrictsTo (a : e.ambientDatum.Aut) (f : (Fin n → ℂ) → Fin n → ℂ) : Prop where
  /-- We have `Λ f = a Λ`. -/
  hom_apply : ∀ x, e.hom ℂ (f x) = e.ambientDatum.adjointRep ℂ a *ᵥ e.hom ℂ x
  /-- We have `κ f = κ`, for the projection `κ` onto the kernel of `Λ`. -/
  kernel_apply : ∀ x, e.kernelProj.map (↑) *ᵥ f x = e.kernelProj.map (↑) *ᵥ x
  /-- The automorphism fixes `w' - Λ w`. -/
  map_shift : e.ambientDatum.adjointRep ℂ a *ᵥ e.shift ℂ = e.shift ℂ

/-- Let the image of a real `x ∈ P₁ ⊕ P₂` be `(4 l, m)`, with `l` and `m` integral. Then the
translation by `(4 l, m)` restricts to `exp (ad x)`. -/
theorem restrictsTo_translation {x : Fin n → ℝ} (hx : x ∈ D.unipotentRadicalOf ℝ) {l m}
    (v_eq : (e.hom ℝ x).v = (4 : ℝ) • (↑) ∘ l) (s_eq : (e.hom ℝ x).s = (↑) ∘ m) :
    e.RestrictsTo (e.ambientDatum.intTranslation l m) ((D.innerAut ℝ x).map (↑)).mulVec := by
  have complex := ofReal_mem_degrees hx
  replace v_eq : Complex.ofReal ∘ (e.hom ℝ x).v = (4 : ℂ) • (↑) ∘ l := funext (by simp [v_eq])
  rw [D.map_innerAut]
  refine ⟨?_, fun z => ?_, ?_⟩
  · -- The map `Λ` intertwines the exponentials.
    simpa only [adjointRep_intTranslation, hom_ofReal, LieAlg.v_comp, LieAlg.s_comp, v_eq, s_eq]
      using! e.hom_innerAut complex
  · -- The homomorphism `κ` vanishes on `w`.
    rw [mulVec_mulVec, mul_innerAut_of_isHom complex e.isEndomorphism_kernel e.kernel_mulVec_w]
  · -- The shift commutes with `Λ x`.
    simpa only [adjointRep_intTranslation, hom_ofReal, LieAlg.v_comp, LieAlg.s_comp, v_eq, s_eq]
      using! e.expAd_shift complex

/-- The linear part of `a` fixes the shift. So it restricts to every map `f` that `Λ` intertwines
with it and that does not change the component in the kernel of `Λ`. -/
theorem restrictsTo_linearPart {a : e.ambientDatum.Aut} {f : (Fin n → ℂ) → Fin n → ℂ}
    (hom : ∀ x, e.hom ℂ (f x) = a.linearMatrix ℂ *ᵥ e.hom ℂ x)
    (kernel : ∀ x, e.kernelProj.map (↑) *ᵥ f x = e.kernelProj.map (↑) *ᵥ x) :
    e.RestrictsTo a.linearPart f :=
  ⟨by simpa only [adjointRep_linearPart], kernel,
    by simp [adjointRep_linearPart, Aut.linearMatrix_mulVec, shift]⟩

namespace RestrictsTo

variable {e} {a a' : e.ambientDatum.Aut} {f f' f'' : (Fin n → ℂ) → Fin n → ℂ}
  (h : e.RestrictsTo a f)
include h

/-- The inverse of `a` restricts to a right inverse of `f`. -/
theorem inv (right : ∀ x, f (f' x) = x) : e.RestrictsTo a⁻¹ f' := by
  have cancel (c) : e.ambientDatum.adjointRep ℂ a⁻¹ *ᵥ e.ambientDatum.adjointRep ℂ a *ᵥ c = c := by
    simp [← map_mul]
  exact {
    hom_apply x := by simpa only [← h.hom_apply, right] using (cancel (e.hom ℂ (f' x))).symm
    kernel_apply x := by simpa only [right] using (h.kernel_apply (f' x)).symm
    map_shift := by simpa only [h.map_shift] using cancel (e.shift ℂ) }

theorem mul (h' : e.RestrictsTo a' f') (comp : ∀ x, f'' x = f (f' x)) :
    e.RestrictsTo (a * a') f'' where
  hom_apply x := by rw [comp, h.hom_apply, h'.hom_apply, map_mul, mulVec_mulVec]
  kernel_apply x := by rw [comp, h.kernel_apply, h'.kernel_apply]
  map_shift := by rw [map_mul, ← mulVec_mulVec, h'.map_shift, h.map_shift]

/-- If `a` restricts to `f`, the cocharacter of `a (e μ)` is given by the formula for `e (f μ)`. -/
theorem μ_smul (hμ : μ ∈ D.domain) : (a • e μ).μ = e.hom ℂ (f μ) - (2⁻¹ : ℂ) • e.shift ℂ := by
  rw [Aut.μ_smul, e.μ_toFun hμ, mulVec_sub, mulVec_smul, h.map_shift, h.hom_apply]

/-- If `a` restricts to `f`, then `e (f μ) = a (e μ)` for all points `μ` of the domain. -/
theorem toFun_apply (hμ : μ ∈ D.domain) : e (f μ) = a • e μ := by
  rw [toFun, ← h.μ_smul hμ, Point.ofCocharacter_μ]

/-- A restriction maps the domain into itself. -/
theorem mapsTo : MapsTo f D.domain D.domain := fun μ hμ => by
  -- The point `a (e μ)` lies on the leaf, so it is the image of a point `ν` of the domain.
  have leaf : a • e μ ∈ PolarizedMixedDatum.specialSubdomain e.imageAlgebra :=
    ⟨(a.smul_mem_domain_iff _).2 (e.mapsTo hμ),
      e.mem_imageAlgebraSpan_iff.2 ⟨f μ, -2⁻¹, by rw [h.μ_smul hμ, neg_smul, sub_eq_add_neg]⟩⟩
  obtain ⟨ν, hν, image : e ν = a • e μ⟩ := e.image_domain.ge leaf
  -- It is mapped back to `ν`, and also to `f μ`, which like `μ` has no component in the kernel.
  have back : e.mapBack ℂ (e ν).μ = f μ := by
    simp [image, h.μ_smul hμ, mapBack_hom, mapBack_shift, h.kernel_apply,
      e.kernel_mulVec_of_mem_domain hμ]
  rwa [← back, e.mapBack_μ hν]

omit h

/-- An ambient automorphism restricts to at most one integer matrix. -/
theorem matrix_eq {A A' : Matrix _ _ ℤ} (h : e.RestrictsTo a (A.map (↑)).mulVec)
    (h' : e.RestrictsTo a (A'.map (↑)).mulVec) : A = A' :=
  map_injective Int.cast_injective <| ext_iff_mulVec.2 fun x =>
    e.ext_of_hom (by rw [h.hom_apply, h'.hom_apply]) (by rw [h.kernel_apply, h'.kernel_apply])

/-- An ambient automorphism restricts to at most one integral automorphism. -/
theorem unique {γ γ' : D.aut} (h : e.RestrictsTo a (γ • ·)) (h' : e.RestrictsTo a (γ' • ·)) :
    γ = γ' :=
  Subtype.ext (Units.ext (h.matrix_eq h'))

/-- **Restrictions are automorphisms.** If `a` restricts to the invertible integral matrix `γ`, then
`γ` is an integral automorphism of the datum. -/
theorem mem_aut {γ : GL (Fin n) ℤ} (h : e.RestrictsTo a (γ • ·)) : γ ∈ D.aut := by
  -- Each identity is checked after applying the homomorphisms `Λ` and `κ`.
  let g := γ.1.map ((↑) : ℤ → ℝ)
  have act (x) : g.map Complex.ofReal *ᵥ x = γ • x := by simp [g, int_smul_def, Function.comp_def]
  have endo : D.IsEndomorphism (g.map Complex.ofReal) :=
    LieLattice.isHom_iff_mulVec.2 fun x y => e.ext_of_hom
      (by simp only [act, h.hom_apply, hom_ad, adjointRep_mulVec_lie])
      (by simp only [act, h.kernel_apply, e.isEndomorphism_kernel.mulVec_lie])
  have fixes {z} (hz : z ∈ D.gradedPiece ℂ 2) : γ • z = z := e.ext_of_hom
    (by
      rw [h.hom_apply, e.hom_of_mem_gradedPiece_two hz]
      simp [adjointRep_mulVec, Aut.linearMatrix_mulVec])
    (h.kernel_apply z)
  have bijective : BijOn (γ • ·) D.domain D.domain :=
    (MulAction.toPerm γ).bijOn' h.mapsTo (h.inv (smul_inv_smul γ)).mapsTo
  exact {
    isUnit := γ.isUnit.map (Int.castRingHom ℝ).mapMatrix
    isHom := .of_map (f := Complex.ofRealHom) endo Complex.ofReal_injective
    mulVec_eq z hz := Complex.ofReal_injective.comp_left <|
      (ofReal_comp_mulVec ..).trans ((act _).trans (fixes (ofReal_mem_degrees hz)))
    image_eq := by simpa only [← act] using! bijective.image_eq }

end RestrictsTo

/-! ### Special subdomains -/

/-- The ambient subalgebra that corresponds to a rational subalgebra `U` of `P`: the preimage of `U`
under `e.mapBack`, taken in the image algebra. Its special subdomain is the image of the subdomain
of `U`, the set of points of the domain in `U ⊗ ℂ`. -/
def map (hU : U.IsSubalgebra) : LieSubalgebra ℚ (e.ambientDatum.LieAlg ℚ) where
  toSubmodule := e.imageAlgebra.toSubmodule ⊓ U.comap (e.mapBack ℚ)
  lie_mem' ha hb := ⟨e.imageAlgebra.lie_mem ha.1 hb.1,
    (mapBack_lie (e.imageAlgebra_le ha.1) (e.imageAlgebra_le hb.1) ▸ hU _ ha.2 _ hb.2 :)⟩

theorem mem_complexSpan_map (hU : U.IsSubalgebra) {a} : a ∈ (e.map hU).complexSpan ↔
    a ∈ e.imageAlgebra.complexSpan ∧ e.mapBack ℂ a ∈ U.complexSpan := by
  rw [Submodule.complexSpan, map, Submodule.piBaseChange_inf]
  exact and_congr_right' Submodule.mem_piBaseChange_comap_iff

/-- The embedding maps the subdomain of a rational subalgebra `U` onto the special subdomain of the
corresponding ambient subalgebra `e.map hU`. -/
theorem image_specialSubdomain (hU : U.IsSubalgebra) :
    e '' D.subdomain U = PolarizedMixedDatum.specialSubdomain (e.map hU) :=
  (e.image_domain_inter U.complexSpan).trans <| by
    simp [PolarizedMixedDatum.specialSubdomain, mem_complexSpan_map, and_assoc]

/-! ### Sizes -/

variable {e}

theorem SizeLE.mono {b b' : ℕ} (size : e.SizeLE b) (le : b ≤ b') : e.SizeLE b' :=
  ⟨size.source.mono le, size.sum.mono le, size.datum.mono le, size.matrix.mono le,
    size.mapBackMatrix.mono le, size.factor.mono le⟩

/-- The image algebra has small height: if `σ` absorbs exponentials (`σ.Absorbs id`) and the
dimensions and heights of the embedding are at most `σ s` (`Embedding.SizeLE`), it is spanned by
integer vectors with entries at most `σ (s + 50)` in absolute value. -/
theorem SizeLE.spanSizeLE_imageAlgebra (hσ : σ.Absorbs id) (size : e.SizeLE (σ s)) :
    e.imageAlgebra.SpanSizeLE (σ (s + 50)) := by
  -- It is the sum of the range of the matrix of the embedding and the line through the shift.
  have image : e.matrix.mulVecLin.range.SpanSizeLE (σ (s + 50)) :=
    spanSizeLE_range hσ (size.matrix.mono (by small))
  have shift_le (i) : (e.shift ℤ i).natAbs ≤ σ (s + 50) := by
    unfold shift
    split_ifs <;> revert i <;> simp [LieAlg.mk, σ.one_le]
  exact image.sup (by simpa [shift] using! Submodule.spanSizeLE_span_singleton shift_le)

/-- Let the sequence of bounds `σ` absorb exponentials (`σ.Absorbs id`). If the embedding has size
at most `σ s` (`Embedding.SizeLE`) and the subalgebra `U` is spanned by integer vectors with entries
at most `σ s` in absolute value, then the corresponding ambient subalgebra (`Embedding.map`) is
spanned by integer vectors with entries at most `σ (s + 100)`, crudely, in absolute value. -/
theorem SizeLE.spanSizeLE_map (hσ : σ.Absorbs id) (size : e.SizeLE (σ s))
    (hU : U.IsSubalgebra) (small : U.SpanSizeLE (σ s)) :
    (e.map hU).SpanSizeLE (σ (s + 100)) := by
  -- Intersect the image algebra with the preimage of `U`, in a space of small dimension.
  have card : Fintype.card e.ambientDatum.Index ≤ σ.dim (s + 1 + 2) :=
    (size.datum.mono (hσ.le_dim_succ_of_le_size le_rfl)).card_index_le
  have preimage : (U.comap e.mapBackMatrix.mulVecLin).SpanSizeLE (σ (s + 50)) :=
    (small.mono (by small)).comap_of_ratSizeLE hσ (size.mapBackMatrix.mono (by small))
      (card := by small) (card' := by small [size.dim_le])
  have inf : (e.map hU).SpanSizeLE (σ (s + 50 + 6)) :=
    .inf (size.spanSizeLE_imageAlgebra hσ) preimage (card := by small)
  exact inf.mono (by small)

end Embedding

/-- **Transitivity.** Every point of the domain is the image of the base point under a real
automorphism followed by a translation by a vector of `P₂ ⊗ ℂ`. -/
theorem exists_eq_smul_basePoint_sub {n : ℕ} {D : GradedShimuraDatum n} {μ} (hμ : μ ∈ D.domain) :
    ∃ a : D.realAut, ∃ s ∈ D.gradedPiece ℂ 2, μ = a • D.basePoint - s := by
  obtain ⟨e⟩ := D.nonempty_embedding
  obtain ⟨a, ha, s, hs, eq⟩ :=
    e.exists_isRealAut_of_mem_specialSubdomain (e.toFun_mem_specialSubdomain_imageAlgebra hμ)
  lift a to D.realAut using ha
  have μ_eq : μ = a • D.basePoint + s :=
    e.injOn hμ (add_mem_domain (realAut_smul_mem a basePoint_mem) hs) eq.symm
  exact ⟨a, -s, neg_mem hs, μ_eq.trans (sub_neg_eq_add ..).symm⟩

end GradedShimuraDatum
