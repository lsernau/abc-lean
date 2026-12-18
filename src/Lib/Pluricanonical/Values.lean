import Lib.Birational.BaseChange
import Lib.Birational.Canonical
import Lib.Field.PointSpecialization
import Lib.Pluricanonical.Logarithmic
import Lib.Resolution.LocalUniformization

/-!
# Values of regular pluricanonical forms on vector fields

This file proves the basic facts on regular pluricanonical forms without choosing a smooth model.
Let `K / k` be a function field in characteristic zero, with a transcendence basis `y`. A function
`f` stands for the form `f (dy)^m`, which is regular if it has no pole at any prime divisor
(`pluriforms`). Vector fields are derivations.

The values of regular forms on vector fields that preserve a chart lie in it
(`IsLocalCoordinates.mul_jacobian_pow_mem`). So every valuation ring `O` over `k` contains a
transcendence basis `u` for which all regular forms are `O`-multiples of `(du)^m`
(`exists_forall_mul_jacobian_pow_mem`). Hence regular forms and their wedge products pull back
(`prod_map_mem_formsAt`, `map_mem_formsAt`), and the regular forms of `K` span those of a base
change to larger constants (`pluriforms_baseChange`). The files on moduli and on fibre powers in
this folder use these facts.

Reference: Iitaka, Algebraic Geometry, 1982; Ueno, Classification Theory of Algebraic Varieties and
Compact Complex Spaces, 1975.
-/

namespace FunctionField

variable {k K F L σ : Type} [Field k] [CharZero k] [Field K] [Field F] [Field L] [Algebra k K]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [Fintype σ] [DecidableEq σ]
  {y : σ → K} {m : ℕ} {f : K}

section Chart

variable {A ι : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Algebra A K] {B : Subalgebra A K}

omit [CharZero k] in
/-- **Hartogs.** Let `B` have étale coordinates over a normal noetherian domain. If a form has no
pole at the discrete valuation rings that are localisations of `B`, its value on vector fields that
preserve `B` lies in `B`. -/
theorem IsLocalCoordinates.mul_jacobian_pow_mem [Fintype ι] {u : ι → K} (h : IsLocalCoordinates B u)
    {v : σ → Derivation k K K} (hv : ∀ i, ∀ a ∈ B, v i a ∈ B)
    (hf : ∀ O, (localAt B O : Set K) = O → IsDiscreteValuationRing O → f ∈ formsAt k ∅ O y m) :
    f * jacobian v y ^ m ∈ B := by
  -- By Krull's theorem it is enough to test at the local rings `O` of `B`. The fields preserve
  -- them.
  refine h.mem_of_forall_isDiscreteValuationRing fun O local_eq discrete ↦
    hf O local_eq discrete v fun l ↦ isTangentAt_empty_iff.2 fun _ ↦ ?_
  exact derivation_mem_of_localAt_eq local_eq fun b hb ↦ local_eq.le (le_localAt B O (hv l b hb))

/-- **Hartogs' theorem in coordinates.** Let `A` be a normal noetherian domain with fraction field
`k`. If the form `f (dy)^m` has no pole at any discrete valuation ring that contains `A`, and `B`
has étale coordinates `u` over `A`, then the form is a multiple of `(du)^m` by a member of `B`. -/
theorem IsLocalCoordinates.exists_eq_mul_jacobian_pow [Algebra A k] [IsScalarTower A k K]
    [IsFractionRing A k] {u : σ → K} (h : IsLocalCoordinates B u) (hy : IsTranscendenceBasis k y)
    (hf : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → O.IsOver A →
      f ∈ formsAt k ∅ O y m) : ∃ b ∈ B, f = b * jacobian (partials k y) u ^ m := by
  -- The coefficient is the value of the form on the derivations `∂/∂uᵢ`, which preserve `B`.
  have hu : IsTranscendenceBasis k u := h.isTranscendenceBasis
  have value : f * jacobian (partials k u) y ^ m ∈ B :=
    h.mul_jacobian_pow_mem (fun i _ ↦ h.partials_mem i)
      fun O local_eq discrete ↦ hf O discrete fun a ↦ local_eq.le (algebraMap_mem _ a)
  exact ⟨_, value, by simp [mul_assoc, ← mul_pow, ← hy.jacobian_chain_rule, hu.jacobian_self]⟩

end Chart

/-- **Hartogs' theorem over a field.** If `B` has étale coordinates `u`, it contains the coefficient
of every regular form with respect to `(du)^m`, its value on the fields `∂/∂u`. -/
theorem IsLocalCoordinates.mul_jacobian_partials_pow_mem {B : Subalgebra k K} {u : σ → K}
    (h : IsLocalCoordinates B u)
    (hf : ∀ O, IsDivisorial k O → (B : Set K) ⊆ O → f ∈ formsAt k ∅ O y m) :
    f * jacobian (partials k u) y ^ m ∈ B :=
  h.mul_jacobian_pow_mem (fun i _ ↦ h.partials_mem i)
    fun O eq _ ↦ hf O (h.isDivisorial eq) (subset_trans (le_localAt B O) eq.le)

variable (fg : Algebra.EssFiniteType k K) (hy : IsTranscendenceBasis k y)
include fg hy

/-- Every valuation ring `O` over `k`, divisorial or not, contains a transcendence basis `u` for
which, for all `m`, every regular `m`-canonical form is an `O`-multiple of `(du)^m`. The coefficient
of `f (dy)^m` with respect to `(du)^m` is its value `f (∂y/∂u)^m` on the fields `∂/∂u`. -/
theorem exists_forall_mul_jacobian_pow_mem {O : ValuationSubring K} (hO : O.IsOver k) :
    ∃ u : σ → K, IsTranscendenceBasis k u ∧ (∀ i, u i ∈ O) ∧
      ∀ m : ℕ, ∀ f ∈ pluriforms k y m, f * jacobian (partials k u) y ^ m ∈ O := by
  -- Take the coordinates `u` of a uniformising chart, and apply Hartogs' theorem.
  obtain ⟨_, _, u, chart⟩ := exists_isLogResolutionChart hy Set.finite_empty hO
  have hu := chart.isLocalCoordinates
  have centre := chart.dominates.subset
  exact ⟨u, hu.basis, fun i ↦ centre (hu.mem i),
    fun m f hf ↦ centre (hu.mul_jacobian_partials_pow_mem fun V hV _ ↦ hf V hV)⟩

/-- The wedge product of the pull-backs of regular forms `f i (dy)^m` along embeddings `ε i` of
`K / k` in `L / F` is regular at every valuation ring `O ⊇ F`. Its coefficient is the product of the
`ε i (f i)`. -/
theorem prod_map_mem_formsAt {I : Type} [Fintype I] [DecidableEq I] {ε : I → K →ₐ[k] L}
    {O : ValuationSubring L} (hO : O.IsOver F) {f : I → K} (hf : ∀ i, f i ∈ pluriforms k y m) :
    ∏ i, ε i (f i) ∈ formsAt F ∅ O (Function.uncurry (ε · ∘ y)) m := by
  -- Each copy has coordinates `u i` in `O`. Together they are functions `v` in `O`, and the form is
  -- an `O`-multiple of `(dv)^m`.
  intro δ tangent
  have below (i) : (O.comap (ε i).toRingHom).IsOver k := (O.isOver_comap_iff _).2 (hO.of_tower k)
  choose u hu mem form using fun i ↦ exists_forall_mul_jacobian_pow_mem fg hy (below i)
  let v := Function.uncurry fun i ↦ ε i ∘ u i
  let J (i) := jacobian (partials k (u i)) y
  have coefficient : ∏ i, ε i (f i * J i ^ m) ∈ O := prod_mem fun i _ ↦ form i m (f i) (hf i)
  have regular : ∏ i, ε i (f i * J i ^ m) ∈ formsAt F ∅ O v m :=
    mem_formsAt_of_mem coefficient fun q ↦ mem q.1 q.2
  have chain_rule : jacobian δ (Function.uncurry (ε · ∘ y)) = (∏ i, ε i (J i)) * jacobian δ v :=
    IsTranscendenceBasis.jacobian_uncurry_map hu ε (δ · |>.restrictScalars k) y
  simpa [chain_rule, mul_pow, mul_assoc, Finset.prod_mul_distrib, Finset.prod_pow] using
    regular δ tangent

/-- **Pull-back of regular forms.** Let `j` embed `K / k` in `L / F`. A regular form of `K` has
regular values on the vector fields of `L / F` that preserve a valuation ring `O ⊇ F`. -/
theorem map_mem_formsAt (j : K →ₐ[k] L) {O : ValuationSubring L} (hO : O.IsOver F)
    (hf : f ∈ pluriforms k y m) : j f ∈ formsAt F ∅ O (j ∘ y) m := by
  -- This is the case of one factor.
  rw [← formsAt_comp_equiv (.uniqueProd σ Unit)]
  simpa using! prod_map_mem_formsAt fg hy (ε := fun _ : Unit ↦ j) hO fun _ ↦ hf

variable {j : K →ₐ[k] L} (hj : IsFieldBaseChange F j)
include hj

/-- Let `L / F` be a base change of `K / k`. Each regular `m`-canonical form of `L` is a combination
over `F` of regular forms of `K`. -/
theorem pluriforms_le_span_image : pluriforms F (j ∘ y) m ≤ .span F (j '' pluriforms k y m) := by
  -- Local coordinates `u` at a divisor `O` of `K` are coordinates on `F[j O]`. By Hartogs' theorem
  -- this ring contains the quotient of a regular form on `L` by `(du)^m`.
  intro f hf
  have : CharZero F := Algebra.charZero_of_charZero k F
  refine mem_span_of_forall_isDivisorial (S := (formsAt k ∅ · y m)) hj fun O hO ↦ ?_
  obtain ⟨u, -, hu, -⟩ := hO.exists_isLocalCoordinates hy.trdeg_eq_fintypeCard
  have chart : IsLocalCoordinates (Algebra.adjoin F (j '' O)) (j ∘ u) := hu.baseChange hj
  let J := jacobian (partials k u) y
  have ne : J ≠ 0 := (hu.basis.jacobian_ne_zero_iff _).2 hy
  have quotient : f * jacobian (partials F (j ∘ u)) (j ∘ y) ^ m ∈ Algebra.adjoin F (j '' O) :=
    chart.mul_jacobian_partials_pow_mem fun E hE _ ↦ hf E hE
  -- So `J ^ m` is a local equation at `O` for the poles that are allowed.
  refine ⟨J ^ m, pow_ne_zero m ne, fun c (hc : J ^ m * c ∈ O) ↦ ?_, ?_⟩
  · exact hu.mem_formsAt_iff.2 (by rwa [mul_comm])
  · simpa [jacobian_hom_comp (hu.basis.partials_algHom chart.basis.1), mul_comm f] using quotient

/-- **Flat base change.** Let `L / F` be a base change of `K / k`. The regular `m`-canonical
forms of `K` span those of `L` over `F`. -/
theorem pluriforms_baseChange : pluriforms F (j ∘ y) m = .span F (j '' pluriforms k y m) :=
  (pluriforms_le_span_image fg hy hj).antisymm <| Submodule.span_le.2 <|
    Set.forall_mem_image.2 fun _ hf _ hE ↦ map_mem_formsAt fg hy j hE.isOver hf

end FunctionField
