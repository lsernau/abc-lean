import Lib.Analysis.PolyBounded
import Lib.Polynomial.Norm.RootBound

/-!
# Complex points of an algebra

This file defines the space of complex points of an affine scheme, with its Euclidean topology,
without a choice of coordinates.

Let `k` be a commutative ring with a homomorphism to `ℂ`, and `A` a `k`-algebra. `ComplexPoint k A`
is the set of `k`-homomorphisms `x : A → ℂ` with the topology of pointwise convergence; `x a` is the
value of the function `a` at the point `x`. By Tychonoff's theorem a closed set on which every
function is bounded is compact (`isCompact_of_norm_le`). So a continuous map from this space
to a locally compact Hausdorff or metrisable space is proper if it bounds every function
(`isProperMap_of_norm_le`). In particular finitely many generators of `A` embed it as a closed
subset of affine space (`isClosedEmbedding_generators`), so the topology is the usual one of the
variety. The points of `A[1/c]` form the subspace `c ≠ 0` (`isEmbedding_domRestrict`,
`range_domRestrict_away`). An element that is integral over `k[z]` grows at most polynomially in the
values of `z` (`isPolyBounded_apply_of_isIntegralElem`).

The other files on complex varieties, such as `Lib.Complex.Variety.Etale`, build on this definition.
-/

open AlgHom MvPolynomial Topology

/-- The complex points of a `k`-algebra `A`: the `k`-homomorphisms `A → ℂ`. -/
abbrev ComplexPoint (k A : Type*) [CommRing k] [Algebra k ℂ] [CommRing A] [Algebra k A] :=
  A →ₐ[k] ℂ

namespace ComplexPoint

variable {k A B : Type*} [CommRing k] [Algebra k ℂ] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B]

/-- The topology of pointwise convergence. -/
noncomputable instance : TopologicalSpace (ComplexPoint k A) :=
  .induced (fun x a ↦ x a) Pi.topologicalSpace

/-! ### The topology -/

/-- The complex points form a closed subspace of the functions `A → ℂ` with the product topology. -/
theorem isClosedEmbedding_coe :
    IsClosedEmbedding fun (x : ComplexPoint k A) (a : A) ↦ x a := by
  -- They are the functions that are linear and multiplicative, and these are closed conditions.
  refine ⟨⟨⟨rfl⟩, DFunLike.coe_injective⟩, ?_⟩
  convert (LinearMap.isClosed_range_coe A ℂ (.id k)).inter (MonoidHom.isClosed_range_coe A ℂ)
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x ↦ ⟨⟨x.toLinearMap, rfl⟩, x, rfl⟩) ?_
  rintro _ ⟨⟨L, rfl⟩, M, eq⟩
  exact ⟨.ofLinearMap L (by simp [← eq]) (by simp [← eq]), rfl⟩

instance : T2Space (ComplexPoint k A) := isClosedEmbedding_coe.isEmbedding.t2Space

@[fun_prop] theorem continuous_apply (a : A) : Continuous fun x : ComplexPoint k A ↦ x a :=
  (_root_.continuous_apply a).comp isClosedEmbedding_coe.continuous

/-- A map to the complex points is continuous if and only if the value of each element of `A`
depends continuously on the argument. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → ComplexPoint k A} :
    Continuous f ↔ ∀ a, Continuous fun y ↦ f y a :=
  isClosedEmbedding_coe.isInducing.continuous_iff.trans continuous_pi_iff

/-- Complex points tend to `x` if and only if their values on each `a ∈ A` tend to `x a`. -/
theorem tendsto_iff {Y : Type*} {l : Filter Y} {f : Y → ComplexPoint k A} {x : ComplexPoint k A} :
    Filter.Tendsto f l (𝓝 x) ↔ ∀ a, Filter.Tendsto (fun y ↦ f y a) l (𝓝 (x a)) :=
  isClosedEmbedding_coe.isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- A homomorphism of algebras induces a continuous map of complex points. -/
@[fun_prop] theorem continuous_comp (f : A →ₐ[k] B) :
    Continuous fun x : ComplexPoint k B ↦ x.comp f :=
  continuous_iff.2 fun a ↦ continuous_apply (f a)

/-- A closed set of complex points on which each element of `A` is bounded is compact. -/
theorem isCompact_of_norm_le {S : Set (ComplexPoint k A)} (closed : IsClosed S)
    (bound : ∀ a, ∃ M, ∀ x ∈ S, ‖x a‖ ≤ M) : IsCompact S := by
  -- It lies in a product of closed discs, which is compact by Tychonoff's theorem.
  choose M le using bound
  have tychonoff := (isClosedEmbedding_coe (k := k)).isCompact_preimage
    (isCompact_univ_pi fun a ↦ isCompact_closedBall 0 (M a))
  exact tychonoff.of_isClosed_subset closed fun x hx a _ ↦ mem_closedBall_zero_iff.2 (le a x hx)

/-- A continuous map `p` from the complex points to a compactly coherent Hausdorff space (for
example a locally compact Hausdorff or a metrisable one) is proper if the modulus of each element of
`A` is at most `g ∘ p` for some continuous function `g`. -/
theorem isProperMap_of_norm_le {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [CompactlyCoherentSpace Z] {p : ComplexPoint k A → Z} (hp : Continuous p)
    (bound : ∀ a, ∃ g : Z → ℝ, Continuous g ∧ ∀ x, ‖x a‖ ≤ g (p x)) : IsProperMap p := by
  -- Over a compact set `K` each `a` is bounded by a bound `R` of `g` on `K`.
  refine isProperMap_iff_isCompact_preimage.2
    ⟨hp, fun K hK ↦ isCompact_of_norm_le (hK.isClosed.preimage hp) fun a ↦ ?_⟩
  obtain ⟨g, hg, le⟩ := bound a
  obtain ⟨R, largest⟩ := hK.bddAbove_image hg.continuousOn
  exact ⟨R, fun x hx ↦ (le x).trans (largest ⟨p x, hx, rfl⟩)⟩

/-! ### Embedding in affine space -/

/-- A polynomial over `k` is a continuous function on complex affine space. -/
@[fun_prop] theorem continuous_aeval {ι : Type*} (P : MvPolynomial ι k) :
    Continuous fun ξ : ι → ℂ ↦ aeval ξ P := by
  simpa only [aeval_def, eval_map] using continuous_eval (map (algebraMap k ℂ) P)

/-- An element that is integral over `k[z]` grows at most polynomially in the coordinates `z`. -/
theorem isPolyBounded_apply_of_isIntegralElem {σ : Type*} [Fintype σ] {z : σ → B} {b : B}
    (integral : (aeval (R := k) z).toRingHom.IsIntegralElem b) :
    IsPolyBounded ⊤ (fun x : ComplexPoint k B ↦ x b) (· ∘ z) := by
  -- By Cauchy's bound its modulus is at most a sum of moduli of polynomials `Q i`.
  obtain ⟨m, Q, cauchy⟩ := integral.exists_norm_le ℂ
  have growth (i) : IsPolyBounded ⊤ (fun x : ComplexPoint k B ↦ x (aeval z (Q i))) (· ∘ z) := by
    simpa only [comp_aeval_apply] using! isPolyBounded_self.aeval_mvPolynomial _
  exact (IsPolyBounded.sum fun i _ ↦ (growth i).norm).of_le (.of_forall (cauchy ·))

/-- The zero locus of an ideal is closed in complex affine space. -/
theorem isClosed_zeroLocus {k ι : Type*} [Field k] [Algebra k ℂ] (I : Ideal (MvPolynomial ι k)) :
    IsClosed (zeroLocus ℂ I) := by
  simp only [zeroLocus, Set.ofPred_forall]
  exact isClosed_biInter fun P _ ↦ isClosed_eq (continuous_aeval P) continuous_const

/-- If finitely many elements `y i` generate `A`, their values embed the complex points as a closed
subset of affine space. -/
theorem isClosedEmbedding_generators {ι : Type*} [Finite ι] {y : ι → A}
    (hy : Algebra.adjoin k (Set.range y) = ⊤) :
    IsClosedEmbedding fun (x : ComplexPoint k A) (i : ι) ↦ x (y i) := by
  -- Each element is a polynomial in `y`, so the map is proper and injective.
  have proper : IsProperMap fun (x : ComplexPoint k A) i ↦ x (y i) := by
    refine isProperMap_of_norm_le (by fun_prop) fun a ↦ ?_
    obtain ⟨P, rfl : aeval y P = a⟩ := (Algebra.adjoin_range_eq_range_aeval k y).le (hy.ge trivial)
    exact ⟨(‖aeval · P‖), by fun_prop, fun x ↦ by rw [comp_aeval_apply]⟩
  refine .of_continuous_injective_isClosedMap proper.continuous (fun x x' same ↦ ?_)
    proper.isClosedMap
  exact AlgHom.ext_of_adjoin_eq_top hy (Set.forall_mem_range.2 (congrFun same))

/-- The points of a variety are separable and completely metrisable, so Baire's theorem holds. -/
instance [Algebra.FiniteType k A] : PolishSpace (ComplexPoint k A) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  exact (isClosedEmbedding_generators (y := ((↑) : s → A)) (by simpa using hs)).polishSpace

/-- The complex points of a polynomial ring in variables indexed by `σ` form the space `ℂ^σ`. -/
theorem isHomeomorph_aeval (k σ : Type*) [CommRing k] [Algebra k ℂ] :
    IsHomeomorph (aeval : (σ → ℂ) → ComplexPoint k (MvPolynomial σ k)) :=
  -- The inverse sends a point to the values of the variables.
  isHomeomorph_iff_exists_inverse.2 ⟨continuous_iff.2 continuous_aeval, (· ∘ X),
    fun ξ ↦ funext (aeval_X ξ), fun x ↦ (aeval_unique x).symm, by fun_prop⟩

/-! ### Localisation -/

variable [Algebra A B] [IsScalarTower k A B]

/-- A point of `A` extends to `A[1/c]` exactly when it does not vanish at `c`. -/
theorem range_domRestrict_away (c : A) [IsLocalization.Away c B] :
    Set.range (domRestrict A : ComplexPoint k B → _) = {x | x c ≠ 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ((IsLocalization.Away.algebraMap_isUnit c).map y).ne_zero
  · intro hx
    exact ⟨IsLocalization.Away.liftAlgHom c (Ne.isUnit hx), AlgHom.ext (by simp [domRestrict])⟩

/-- Restriction to `A` embeds the complex points of a localisation of `A` in those of `A`. -/
theorem isEmbedding_domRestrict (S : Submonoid A) [IsLocalization S B] :
    IsEmbedding (domRestrict A : ComplexPoint k B → _) := by
  -- Points tend to `y` if their restrictions do, as the value of `b = a / s` is a continuous
  -- function of the values of `a` and `s`.
  let π : ComplexPoint k B → _ := domRestrict A
  refine IsInducing.isEmbedding (isInducing_iff_nhds.2 fun y ↦ ?_)
  refine ((continuous_comp _).tendsto y).le_comap.antisymm
    (Filter.tendsto_id'.1 (tendsto_iff.2 fun b ↦ ?_))
  obtain ⟨⟨a, s⟩, hb⟩ := IsLocalization.surj S b
  have ne (x) : π x s ≠ 0 := ((IsLocalization.map_units B s).map x).ne_zero
  have value (x : ComplexPoint k B) : x b = π x a / π x s :=
    eq_div_of_mul_eq (ne x) ((map_mul ..).symm.trans (congrArg x hb))
  have restricted := tendsto_iff.1 (Filter.tendsto_comap (f := π) (x := 𝓝 (π y)))
  simpa only [value] using! (restricted a).div (restricted s) (ne y)

/-! ### Extension of the constants -/

variable {k' K K' : Type*} [CommRing k'] [CommRing K] [CommRing K'] [Algebra k' ℂ] [Algebra k k']
  [Algebra k K] [Algebra k' K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k k' ℂ]
  [IsScalarTower k k' K'] [IsScalarTower k K K'] {R : Subalgebra k K} {R' : Subalgebra k' K'}

/-- Let `K' / k'` extend `K / k`, and let the ring `R' ⊆ K'` contain the ring `R ⊆ K`. A complex
point of `R'` over `k'` restricts to a complex point of `R` over `k`. -/
noncomputable def restrict (le : Set.MapsTo (algebraMap K K') R R') :
    C(ComplexPoint k' R', ComplexPoint k R) where
  toFun y := (y.restrictScalars k).comp <|
    ((IsScalarTower.toAlgHom k K K').comp R.val).codRestrict (R'.restrictScalars k) fun a ↦ le a.2
  continuous_toFun := continuous_iff.2 fun a ↦ continuous_apply (⟨_, le a.2⟩ : R')

end ComplexPoint
