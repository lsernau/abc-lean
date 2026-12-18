import Lib.CommAlg.Generators
import Lib.CommAlg.Smooth.Normal
import Lib.Derivation.Taylor
import Lib.Field.Adjoin
import Lib.LinearAlgebra.Subspace.EchelonBasis
import Lib.Valuation.Derivation.LogDual
import Lib.Valuation.Place.ResIndependent

/-!
# Local (étale) coordinates on a ring of functions

This file treats local coordinates on an algebraic variety, for a ring of functions inside its
function field. Let `K` be a field over a base ring `A`, and `B` an `A`-subalgebra of `K`,
essentially of finite type, with fraction field `K`. *Local coordinates* on `B`
(`IsLocalCoordinates`), or *coordinates* for short, are algebraically independent members `zᵢ` of
`B` whose differentials generate `Ω[B⁄A]`; they form a transcendence basis
(`IsLocalCoordinates.basis`). In the later sections `k` is the fraction field of `A`.

Coordinates make `B` formally unramified over `A[z]`, hence formally étale if `A` is normal; so `B`
is formally smooth (`IsLocalCoordinates.formallySmooth`). Conversely, on a formally smooth local
ring over a domain `A`,
any functions whose differentials generate include coordinates (`exists_isLocalCoordinates_comp`),
because some of these differentials form a basis. So do those of a local ring whose tangent space
has the right dimension (`exists_isLocalCoordinates_of_finrank_le`). Coordinates pass to
localisations, base changes and products (`IsLocalCoordinates.prod`). They are used for local
uniformisation, for divisorial valuations and for expansions in power series.
-/

namespace FunctionField

open MvPolynomial Set KaehlerDifferential

section

variable {A k K ι : Type*} [CommRing A] [Field k] [Field K] [Algebra A K]
    {B : Subalgebra A K} {z : ι → K}

/-- The functions `z` are *local coordinates*, or *coordinates*, on `B`: the ring `B` is essentially
of finite type over `A` with fraction field `K`, and the `z i` are algebraically independent members
of `B` whose differentials generate `Ω[B⁄A]`. So `B` is formally unramified over `A[z]`. The
simplest example is the polynomial ring `A[z]` with its variables. `B` need not be local. -/
structure IsLocalCoordinates (B : Subalgebra A K) (z : ι → K) : Prop where
  [essFiniteType : Algebra.EssFiniteType A B]
  [isFractionRing : IsFractionRing B K]
  /-- The `z i` are algebraically independent over `A`. -/
  independent : AlgebraicIndependent A z
  /-- The `z i` lie in `B`. -/
  mem (i : ι) : z i ∈ B
  /-- The `d zᵢ` generate the differentials of `B`. -/
  span_eq_top : Submodule.span B (range fun i ↦ D A B ⟨z i, mem i⟩) = ⊤

namespace IsLocalCoordinates

variable (hz : IsLocalCoordinates B z)
include hz

/-- Coordinates on `B` are a transcendence basis of `K` over `A`: since their differentials generate
`Ω[B⁄A]`, the ring `B` is algebraic over `A[z]`. -/
theorem basis : IsTranscendenceBasis A z := by
  obtain ⟨independent, mem, span⟩ := hz
  have := (algebraMap A K).domain_nontrivial
  have := IsLocalization.isAlgebraic K (nonZeroDivisors B)
  replace independent : AlgebraicIndependent A fun i ↦ (⟨z i, mem i⟩ : B) :=
    .of_comp B.val independent
  have basis := independent.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_of_span_eq_top span)
  exact basis.algebraMap_comp (A := K)

/-- Coordinates on `B` are coordinates on the localisation `localAt B O` of `B` at the centre of a
valuation ring `O`. -/
protected theorem localAt (O : ValuationSubring K) : IsLocalCoordinates (localAt B O) z := by
  obtain ⟨independent, mem, span⟩ := hz
  exact ⟨independent, fun j ↦ le_localAt B O (mem j), (span_range_D_localAt span :)⟩

/-- Coordinates may be numbered in another way. -/
theorem comp_equiv {σ : Type*} (e : σ ≃ ι) : IsLocalCoordinates B (z ∘ e) :=
  { hz with
    independent := hz.independent.comp e e.injective
    mem i := hz.mem (e i)
    span_eq_top := (congrArg _ (e.surjective.range_comp _)).trans hz.span_eq_top }

variable [IsDomain A] [IsIntegrallyClosed A] [Finite ι]

/-- A ring with finitely many coordinates `z` over a normal domain `A` is formally étale over
`A[z]`. -/
theorem formallyEtale : (aeval (R := A) fun i ↦ (⟨z i, hz.mem i⟩ : B)).toRingHom.FormallyEtale :=
  have := hz.essFiniteType
  (formallyEtale_and_isIntegrallyClosed hz.span_eq_top (.of_comp B.val hz.independent)).1

/-- A ring with finitely many coordinates over a normal domain `A` is formally smooth over `A`. -/
theorem formallySmooth : Algebra.FormallySmooth A B := by
  have etale := hz.formallyEtale
  algebraize [(aeval (R := A) fun i ↦ (⟨z i, hz.mem i⟩ : B)).toRingHom]
  exact .comp A (MvPolynomial ι A) B

/-- A ring with finitely many coordinates over a normal domain is normal. -/
theorem isIntegrallyClosed : IsIntegrallyClosed B :=
  have := hz.essFiniteType
  (formallyEtale_and_isIntegrallyClosed hz.span_eq_top (.of_comp B.val hz.independent)).2

end IsLocalCoordinates

/-! ### Over the field of constants -/

variable [Algebra A k] [Algebra k K] [IsScalarTower A k K]

/-- A derivation of `K / k` that maps the coordinates of `B` into `B` maps all of `B` into `B`. -/
theorem IsLocalCoordinates.derivation_apply_mem_of_forall_apply_mem (hz : IsLocalCoordinates B z)
    (δ : Derivation k K K) (hδ : ∀ i, δ (z i) ∈ B) (a : K) (ha : a ∈ B) : δ a ∈ B :=
  δ.map_mem_of_span_eq_top hz.span_eq_top B.subtype (fun b _ ↦ mul_mem b.2)
    (fun c ↦ mem_of_eq_of_mem ((δ.restrictScalars A).map_algebraMap c) (zero_mem B)) hδ ⟨a, ha⟩

variable [IsDomain A] [IsFractionRing A k]

/-- Coordinates over `A` are a transcendence basis of `K` over the fraction field `k` of `A`. -/
theorem IsLocalCoordinates.isTranscendenceBasis (hz : IsLocalCoordinates B z) :
    IsTranscendenceBasis k z :=
  have := IsLocalization.isAlgebraic k (nonZeroDivisors A)
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff A k).1 hz.basis

/-- In characteristic zero the partial derivatives `∂/∂zᵢ` map a ring with coordinates `z` into
itself. -/
theorem IsLocalCoordinates.partials_mem [CharZero k] (hz : IsLocalCoordinates B z) (i : ι) {a : K}
    (ha : a ∈ B) : partials k z i a ∈ B := by
  classical
  exact hz.derivation_apply_mem_of_forall_apply_mem _
    (fun l ↦ by simp [hz.isTranscendenceBasis.1.partials_apply, ite_mem]) a ha

end

variable {A k K ι : Type} [CommRing A] [Field k] [Field K] [Algebra A K] [Algebra A k] [Algebra k K]
  [IsScalarTower A k K] [IsDomain A] [IsFractionRing A k] [Fintype ι] {B : Subalgebra A K}
  {z : ι → K}

/-- Coordinates can be indexed by any finite type that has `trdeg k K` elements. -/
theorem IsLocalCoordinates.exists_equiv {σ : Type} [Fintype σ] (hz : IsLocalCoordinates B z)
    (dim : Algebra.trdeg k K = Fintype.card σ) : ∃ e : σ ≃ ι, IsLocalCoordinates B (z ∘ e) :=
  have ⟨e⟩ := Fintype.card_eq.1
      (mod_cast dim.symm.trans hz.isTranscendenceBasis.trdeg_eq_fintypeCard)
  ⟨e, hz.comp_equiv e⟩

variable [Algebra.EssFiniteType A B]

/-- Let `B` be essentially of finite type over `A`, with fraction field `K`. Members of `B` whose
differentials generate `Ω[B⁄A]` are coordinates, if their number is at most the transcendence degree
of `K / k`. -/
theorem IsLocalCoordinates.of_span_eq_top_of_card_le_trdeg [IsFractionRing B K] {u : ι → B}
    (le : Fintype.card ι ≤ Algebra.trdeg k K)
    (span : Submodule.span B (range fun i ↦ D A B (u i)) = ⊤) : IsLocalCoordinates B
      (B.val ∘ u) := by
  have : FaithfulSMul A K := .trans A k K
  have : FaithfulSMul A B := .tower_bot A B K
  have dim : Algebra.trdeg k K ≤ Algebra.trdeg A B := by
    rw [Algebra.trdeg_eq_of_isFractionRing A B K, ← trdeg_add_eq A k]
    exact le_add_self
  have basis : IsTranscendenceBasis A u :=
    (isAlgebraic_of_span_eq_top span).isTranscendenceBasis_of_le_trdeg_of_finite A u
      (by simpa using le.trans dim)
  exact ⟨basis.1.map' Subtype.val_injective, fun i ↦ (u i).2, span⟩

/-- **The Jacobian criterion at a point, with weights.** Let `B` be local, essentially of finite
type over `A` with fraction field `K` and with a local map to a field `F`, and let the differentials
of the `y j` generate `Ω[B⁄A]`. Let a space `W` of dimension at
most `n ≤ trdeg k K` contain each vector `ξ` such that `d yⱼ = cⱼ ξⱼ` for some derivation
`d : B → F`. Then `n` of the `y j`, with the indices `q i`, are coordinates on `B`, and the weights
`c j` of the others are units. For `c = 1` the `ξ` are the tangent vectors, and for `c = y` the
logarithmic ones. -/
theorem exists_isLocalCoordinates_of_finrank_le [IsFractionRing B K] {F J : Type} [Field F]
    [Algebra A F]
    [Algebra B F] [IsScalarTower A B F] [IsLocalHom (algebraMap B F)] [Finite J] {y c : J → B}
    (generate : Submodule.span B (range fun j ↦ D A B (y j)) = ⊤) {W : Submodule F (J → F)}
    (mem : ∀ ξ (d : Derivation A B F), (∀ j, d (y j) = c j • ξ j) → ξ ∈ W)
    (few : Module.finrank F W ≤ Fintype.card ι) (le : Fintype.card ι ≤ Algebra.trdeg k K) :
    ∃ q : ι → J, IsLocalCoordinates B (B.val ∘ y ∘ q) ∧ ∀ j ∉ range q, IsUnit (c j) := by
  -- Take the pivots `q` of an echelon basis: a member of `W` that vanishes there is zero.
  classical
  obtain ⟨E⟩ := W.nonempty_echelonBasis
  let q := E.pivot
  have pivots {ξ} (mem : ξ ∈ W) (zero : ∀ j ∈ range q, ξ j = 0) : ξ = 0 :=
    E.eq_zero_of_pivot mem (forall_mem_range.1 zero)
  -- Where `c j` vanishes, the unit vector lies in `W`, so `j` is a pivot.
  have unit (j) (hj : j ∉ range q) : algebraMap B F (c j) ≠ 0 := fun vanishes ↦ by
    have zero : Pi.single j (1 : F) = 0 :=
      pivots (mem _ 0 (by simp +contextual [Algebra.smul_def, Pi.single_apply, vanishes]))
        fun l hl ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hl hj) 1
    simp at zero
  -- A derivation that vanishes on the `y (q i)` gives a member of `W`, which is zero.
  have span : Submodule.span B (range fun i ↦ D A B ((y ∘ q) i)) = ⊤ := by
    refine span_range_D_eq_top_of_separates_tangents (F := F) fun d kills ↦ ?_
    have on_q : ∀ j ∈ range q, d (y j) = 0 := forall_mem_range.2 kills
    let ξ (j) := d (y j) / algebraMap B F (c j)
    have tangent (j) : d (y j) = c j • ξ j := by
      by_cases hj : j ∈ range q <;> simp [ξ, Algebra.smul_def, mul_div_cancel₀, on_q, unit, hj]
    have zero : ξ = 0 := pivots (mem ξ d tangent) fun j hj ↦ by simp [ξ, on_q j hj]
    exact d.eq_zero_of_span_eq_top generate (by simp [tangent, zero])
  -- So they are coordinates, `n` in number.
  rw [← Fintype.card_fin (Module.finrank F W), ← Nat.cast_le (α := Cardinal)] at few
  have chart : IsLocalCoordinates B (B.val ∘ y ∘ q) :=
    .of_span_eq_top_of_card_le_trdeg (few.trans le) span
  obtain ⟨ε, coordinates⟩ := chart.exists_equiv <|
    le.antisymm' (chart.isTranscendenceBasis.trdeg_eq_fintypeCard.trans_le few)
  exact ⟨q ∘ ε, coordinates, fun j hj ↦ .of_map _ _ (unit j (by simpa using hj)).isUnit⟩

/-- Let `z` be finitely many coordinates on a `k`-algebra `B`, for a field `k`. If each `u i` is
`z i` or `1 + z i`, then the `u i` are coordinates on `B` too. -/
theorem IsLocalCoordinates.of_eq_or_eq_one_add {B : Subalgebra k K} (hz : IsLocalCoordinates B z)
    {u : ι → K} (shift : ∀ i, u i = z i ∨ u i = 1 + z i) : IsLocalCoordinates B u := by
  obtain ⟨-, mem, span⟩ := id hz
  -- Each `u i` is a member of `B` with the differential of `z i`; their number is `trdeg k K`.
  have same (i) : ∃ v : B, v = u i ∧ D k B v = D k B ⟨z i, mem i⟩ := by
    obtain eq | eq := shift i
    · exact ⟨_, eq.symm, rfl⟩
    · exact ⟨1 + ⟨z i, mem i⟩, eq.symm, by simp⟩
  choose v value same using same
  obtain rfl : B.val ∘ v = u := funext value
  exact .of_span_eq_top_of_card_le_trdeg hz.basis.trdeg_eq_fintypeCard.ge (by simp [same, span])

/-- **Étale coordinates.** Let `B` be a local ring with fraction field `K`, formally smooth and
essentially of finite type over a domain `A`. Every family in `B` whose differentials generate
`Ω[B⁄A]` has a subfamily of `trdeg k K` members that are coordinates on `B`. -/
theorem exists_isLocalCoordinates_comp [IsFractionRing B K] [IsLocalRing B]
    [Algebra.FormallySmooth A B]
    {κ : Type} {y : κ → B} (span : Submodule.span B (range fun l ↦ D A B (y l)) = ⊤)
    (dim : Algebra.trdeg k K = Fintype.card ι) :
      ∃ I : ι → κ, IsLocalCoordinates B (B.val ∘ y ∘ I) := by
  have : FaithfulSMul A K := .trans A k K
  have : FaithfulSMul A B := .tower_bot A B K
  obtain ⟨τ, _, I, independent, spans⟩ :=
    Algebra.FormallySmooth.exists_algebraicIndependent_span_eq_top span
  have chart : IsLocalCoordinates B (B.val ∘ y ∘ I) :=
    ⟨independent.map' Subtype.val_injective, fun i ↦ (y (I i)).2, spans⟩
  exact (chart.exists_equiv dim).elim fun e reindexed ↦ ⟨I ∘ e, reindexed⟩

variable (B) in
/-- A local ring with fraction field `K`, formally smooth and essentially of finite type over `A`,
has `trdeg k K` coordinates: choose them among all its elements. -/
theorem exists_isLocalCoordinates_of_formallySmooth [IsFractionRing B K] [IsLocalRing B]
    [Algebra.FormallySmooth A B] (dim : Algebra.trdeg k K = Fintype.card ι) :
    ∃ T : ι → K, IsLocalCoordinates B T :=
  (exists_isLocalCoordinates_comp (span_range_derivation A B) dim).elim fun _ chart ↦ ⟨_, chart⟩

/-! ### Fibrations, base change and products -/

omit [Fintype ι] [Algebra.EssFiniteType A B] in
/-- **Coordinates on a fibration.** Let `k ⊆ F ⊆ K`, where the base `F / k` is finitely generated
of characteristic zero with a transcendence basis `t`. If `v` are coordinates on a ring `R` of
functions on the generic fibre `K / F`, then `(t, v)` are coordinates on `R` over `k`. -/
theorem IsLocalCoordinates.sumElim {F σ : Type} [CharZero k] [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] [Algebra.EssFiniteType k F] {R : Subalgebra F K} {v : ι → K}
    (hv : IsLocalCoordinates R v) {t : σ → F} (ht : IsTranscendenceBasis k t) :
    IsLocalCoordinates (R.restrictScalars k) (Sum.elim (algebraMap F K ∘ t) v) := by
  -- The span `N` of the `dt` and `dv` contains the differentials of the members of `F`, then all.
  have basis := ht.sumElim_algebraMap hv.basis
  obtain ⟨-, mem, fibre⟩ := hv
  have regular : ∀ q, Sum.elim (algebraMap F K ∘ t) v q ∈ R :=
    Sum.rec (R.algebraMap_mem <| t ·) mem
  let d := D k R
  let N := Submodule.span R (range fun q ↦ d ⟨_, regular q⟩)
  have on_F : ∀ c, d (algebraMap F R c) ∈ N :=
    d.map_mem_of_span_eq_top ht.span_range_kaehlerDifferential_eq_top (algebraMap F R)
      (stable := fun _ _ ↦ N.smul_mem _) (const_mem := by simp [← IsScalarTower.algebraMap_apply])
      (coord_mem := fun i ↦ Submodule.subset_span ⟨.inl i, rfl⟩)
  have on_R : ∀ a, d a ∈ N :=
    d.map_mem_of_span_eq_top fibre (.id R) (stable := fun _ _ ↦ N.smul_mem _) (const_mem := on_F)
      (coord_mem := fun i ↦ Submodule.subset_span ⟨.inr i, rfl⟩)
  exact
    { essFiniteType := Algebra.EssFiniteType.comp k F R
      isFractionRing := ‹_›
      independent := basis.1
      mem := regular
      span_eq_top := eq_top_of_forall_D_mem on_R }

variable {A₀ K₀ : Type} [CommRing A₀] [Field K₀] [Algebra A₀ K₀] [Algebra A₀ A] [Algebra A₀ K]
    [IsScalarTower A₀ A K]

section Product

variable {I σ : Type} {C : I → Subalgebra A₀ K₀} {u : I → σ → K₀}
  (hu : ∀ a, IsLocalCoordinates (C a) (u a)) {j : I → K₀ →ₐ[A₀] K}
include hu

open IntermediateField in
/-- Let the subrings `C a` of `K₀` have coordinates, so that `K₀` is their field of fractions, and
let the images of embeddings `j a : K₀ → K` generate `K` over `k`. Then each set `S` that contains
all `j a (C a)` generates `K` over `k`. -/
theorem IsLocalCoordinates.adjoin_eq_top_of_forall_mem (top : adjoin k (⋃ a, range (j a)) = ⊤)
    {S : Set K} (mem : ∀ a, ∀ c ∈ C a, j a c ∈ S) : adjoin k S = ⊤ := by
  rw [eq_top_iff, ← top, adjoin_le_iff]
  refine iUnion_subset fun a ↦ range_subset_iff.2 fun f ↦ ?_
  have := (hu a).isFractionRing
  obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (C a) f
  rw [map_div₀]
  exact div_mem (subset_adjoin k _ (mem a r r.2)) (subset_adjoin k _ (mem a s s.2))

omit [IsDomain A] [Fintype ι] [Algebra.EssFiniteType A B] in
/-- Let rings `C a ⊆ K₀` have coordinates `u a` (`IsLocalCoordinates`), and let their images under
embeddings `j a` generate the ring `B`. Then the differentials of each family `w` in `B` that
includes the images of the coordinates generate `Ω[B⁄A]`. -/
theorem IsLocalCoordinates.span_eq_top_of_eq_adjoin (hB : B = Algebra.adjoin A (⋃ a, j a '' C a))
    {w : ι → B} (hw : ∀ a i, ∃ q, w q = j a (u a i)) :
    Submodule.span B (range fun q ↦ D A B (w q)) = ⊤ := by
  -- The derivation `d ∘ φ a` of `C a` maps constants and coordinates into the span `N` of the
  -- `d w`, so everything.
  set N := Submodule.span B (range fun q ↦ D A B (w q))
  let φ (a) : C a →+* B := ((j a).comp (C a).val).toRingHom.codRestrict B
    fun c ↦ hB.ge (Algebra.subset_adjoin (mem_iUnion_of_mem a ⟨c, c.2, rfl⟩))
  have constants (a c) : φ a (algebraMap A₀ _ c) = algebraMap A B (algebraMap A₀ A c) :=
    Subtype.ext (((j a).commutes c).trans (IsScalarTower.algebraMap_apply ..))
  have factor (a) : ∀ c, D A B (φ a c) ∈ N :=
    (D A B).map_mem_of_span_eq_top (hu a).span_eq_top (φ a)
      (stable := fun b _ ↦ N.smul_mem _) (const_mem := by simp [constants])
      (coord_mem := fun i ↦ (hw a i).elim fun q eq ↦
        Submodule.subset_span ⟨q, congrArg _ (Subtype.ext eq)⟩)
  -- So `N` contains the differentials of the generators of `B`.
  refine eq_top_of_eq_adjoin hB ?_
  rintro ⟨_, _⟩ ⟨_, ⟨a, rfl⟩, c, hc, rfl⟩
  exact factor a ⟨c, hc⟩

/-- **Coordinates on a product.** Let finitely many rings `C a ⊆ K₀` have coordinates `u a`. Let the
images of embeddings `j a : K₀ → K` generate `K` over `k`, and let there be at most `trdeg k K`
coordinates in all. Then their images are coordinates on the ring generated by the images of the
`C a`. -/
theorem IsLocalCoordinates.prod [Fintype I] [Fintype σ]
    (top : IntermediateField.adjoin k (⋃ a, range (j a)) = ⊤)
    (le : Fintype.card (I × σ) ≤ Algebra.trdeg k K) :
    IsLocalCoordinates (Algebra.adjoin A (⋃ a, j a '' C a)) fun q : I × σ ↦ j q.1 (u q.1 q.2) := by
  -- The ring `B` has the field of fractions `K`, and the differentials of the images span its
  -- module of differentials.
  set B := Algebra.adjoin A (⋃ a, j a '' C a)
  have : Algebra.EssFiniteType A B := .adjoin_iUnion_image (hu · |>.essFiniteType) j
  have maps (a c) (hc : c ∈ C a) : j a c ∈ B :=
    Algebra.subset_adjoin (mem_iUnion_of_mem a ⟨c, hc, rfl⟩)
  have : IsFractionRing B K :=
    B.isFractionRing_of_adjoin_eq_top (adjoin_eq_top_of_forall_mem hu top maps) subset_rfl
  let w (q : I × σ) : B := ⟨_, maps q.1 _ ((hu q.1).mem q.2)⟩
  exact .of_span_eq_top_of_card_le_trdeg (u := w) le
    (span_eq_top_of_eq_adjoin hu rfl fun a i ↦ ⟨(a, i), rfl⟩)

end Product

/-- **Base change.** Let the image of `j : K₀ → K` generate `K` over `k`, and let `C ⊆ K₀` have
coordinates `u`, at most `trdeg k K` in number. Then `j ∘ u` are coordinates on `A[j(C)]`. -/
theorem IsLocalCoordinates.adjoin {C : Subalgebra A₀ K₀} {u : ι → K₀}
    (hu : IsLocalCoordinates C u) {j : K₀ →ₐ[A₀] K}
    (top : IntermediateField.adjoin k (range j) = ⊤) (le : Fintype.card ι ≤ Algebra.trdeg k K) :
    IsLocalCoordinates (Algebra.adjoin A (j '' C)) (j ∘ u) := by
  -- This is a product with one factor.
  have product := prod (A := A) (j := fun _ : Unit ↦ j) (fun _ ↦ hu) (by rwa [iUnion_const])
    (by simpa)
  simpa only [iUnion_const] using! product.comp_equiv (Equiv.punitProd ι).symm

end FunctionField
