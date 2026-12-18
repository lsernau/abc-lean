import Lib.Field.Automorphism.GenericPoint
import Lib.Complex.Variety.Finite
import Lib.Field.Automorphism.Complex
import Lib.Field.Transcendence.Basis
import Lib.Elimination.Size

/-!
# Generic complex points are dense

This file shows that the generic points of a variety over a countable field are dense in the
Euclidean topology, so that a closed condition can be tested on them.

Let `k` be a countable subfield of `ℂ` and `A` a finitely generated domain over `k`. A complex point
of `A` is a `k`-homomorphism `A → ℂ`; it is generic if it is injective. The other points lie on
countably many hypersurfaces, so by Baire's theorem the generic points are dense
(`ComplexPoint.dense_injective`). For `A ⊆ ℂ` they are the restrictions of the automorphisms of `ℂ`
over `k` (`ComplexPoint.denseRange_conjugate`). A tuple `q` is a specialisation of `p` over `k`
(`SpecializesOver`) if every polynomial over `k` that vanishes at `p` vanishes at `q`. It follows
that such a `q` is a limit of conjugates of `p` under automorphisms of `ℂ` over `k`
(`SpecializesOver.mem_closure_conjugates`). In affine space the generic points are dense as soon as
`ℂ / k` has infinite transcendence degree (`dense_setOf_algebraicIndependent`).

The results are used, among other places, in `Lib.Complex.Multivalued.RiemannExistence` and
`Lib.Elimination`.
-/

section

variable {k A : Type*} [Field k] [Countable k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- The injective complex points of a finitely generated domain over a countable field are dense. -/
theorem ComplexPoint.dense_injective : Dense {x : ComplexPoint k A | Function.Injective x} := by
  -- The ring is countable, so by Baire's theorem most points kill no element but zero.
  have : Countable A := by
    obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k A›
    exact hf.countable
  simpa [injective_iff_map_eq_zero] using dense_forall_eq_zero (A := A) Set.countable_univ

end

/-- An algebraically closed subfield of `ℂ` is dense. -/
theorem Complex.denseRange_algebraMap (k : Type*) [Field k] [IsAlgClosed k] [Algebra k ℂ] :
    DenseRange (algebraMap k ℂ) := by
  -- Its closure is a closed subfield, so `ℝ` or `ℂ`, and it contains `i`.
  let K := (algebraMap k ℂ).fieldRange
  have I_mem : I ∈ K := IsIntegrallyClosedIn.isIntegral_iff.1 (isIntegral_I k)
  obtain real | all := subfield_eq_of_closed K.isClosed_topologicalClosure
  · simpa [Complex.ext_iff] using real.le (K.le_topologicalClosure I_mem)
  · exact fun z ↦ all.ge trivial

/-- Let `σ` be finite. If `ℂ` has infinite transcendence degree over `k`, as it has for countable
`k`, the points of `ℂ^σ` whose coordinates are algebraically independent over `k` are dense. -/
theorem dense_setOf_algebraicIndependent (k σ : Type*) [Field k] [Algebra k ℂ]
    [large : Fact (Cardinal.aleph0 ≤ Algebra.trdeg k ℂ)] [Finite σ] :
    Dense {w : σ → ℂ | AlgebraicIndependent k w} := by
  -- Translate one such point `v` by the points with coordinates in the algebraic closure `K` of
  -- `k`.
  obtain ⟨v, free⟩ : ∃ v : σ → ℂ, AlgebraicIndependent k v :=
    have ⟨v, free⟩ := Algebra.exists_algebraicIndependent_of_le_trdeg (n := Nat.card σ)
      (Cardinal.natCast_le_aleph0.trans large.out)
    ⟨_, free.comp _ (Finite.equivFin σ).injective⟩
  let K := algebraicClosure k ℂ
  refine ((DenseRange.piMap fun _ ↦ Complex.denseRange_algebraMap K).vadd v).mono ?_
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  -- The point `v` is free over `K`, and so is its translate by `c`.
  have translate : AlgebraicIndependent K fun i ↦ v i + c i := by
    simpa using free.algebraicClosure.polynomial_aeval_of_transcendental
      (f := fun i ↦ .X + .C (c i)) fun _ ↦ Polynomial.transcendental _ (by simp) (by simp)
  exact translate.restrictScalars (algebraMap k K).injective

open Cardinal IntermediateField Set in
/-- Let `τ` be a countable type. Every countable subset of `ℂ` lies in an algebraically closed
subfield `K` of the cardinality of the continuum such that `ℂ` has a transcendence basis over `K`
indexed by `τ`. -/
theorem Complex.exists_subfield_isTranscendenceBasis (τ : Type) [Countable τ] {S : Set ℂ}
    (hS : S.Countable) :
    ∃ K : Subfield ℂ, S ⊆ K ∧ IsAlgClosed K ∧ #K = 𝔠 ∧ ∃ v : τ → ℂ, IsTranscendenceBasis K v := by
  -- A transcendence basis `s` over the field of `S` is infinite. Split off a part `v` indexed by
  -- `τ`.
  let k := Subfield.closure S
  have : Countable k := Subfield.countable_closure hS
  obtain ⟨s, hs⟩ := _root_.exists_isTranscendenceBasis k ℂ
  have infinite : ℵ₀ ≤ #s := le_of_le_of_eq Fact.out hs.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ : Nonempty (s ⊕ τ ≃ s) :=
    Cardinal.eq.1 (add_eq_left infinite (mk_le_aleph0.trans infinite))
  obtain ⟨y, v, basis⟩ : ∃ y v, IsTranscendenceBasis k (Sum.elim y v) :=
    ⟨_, _, (Sum.elim_comp_inl_inr _).symm.subst (hs.comp_equiv e)⟩
  -- It is a basis over the field `F` of the other members, hence over its algebraic closure `K`.
  let F := adjoin k (range y)
  let K := algebraicClosure F ℂ
  have over_K : IsTranscendenceBasis K v :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff F K).1 basis.adjoin_of_sumElim.2
  -- As the basis is countable, `K` is as large as `ℂ`.
  have large : 𝔠 ≤ #K := by
    simpa [aleph0_lt_continuum.not_ge, (mk_le_aleph0.trans_lt aleph0_lt_continuum).not_ge] using
      IsAlgClosed.cardinal_le_max_transcendence_basis' v over_K
  exact ⟨K.toSubfield, fun z hz ↦ K.algebraMap_mem (algebraMap k F ⟨z, Subfield.subset_closure hz⟩),
    inferInstance, large.antisymm' (by simpa using mk_subtype_le (· ∈ K)), v, over_K⟩

/-- An injective `k`-homomorphism to `ℂ` from a finitely generated `k`-subalgebra of `ℂ` extends to
an automorphism of `ℂ` over `k`. This is a consequence of Steinitz's theorem. -/
theorem ComplexPoint.exists_algEquiv {k : Type} [Field k] [Algebra k ℂ] {A : Subalgebra k ℂ}
    [Algebra.FiniteType k A] {x : ComplexPoint k A} (hx : Function.Injective x) :
    ∃ σ : Gal(ℂ/k), ∀ a : A, σ a = x a :=
  IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq (ι := A.val) (ι' := x)
    trdeg_lt_aleph0_of_finiteType (Ideal.ext fun a ↦ by simpa using (map_eq_zero_iff x hx).symm)

/-- Let `A ⊆ ℂ` be finitely generated over a countable field `k`. The restrictions to `A` of the
automorphisms of `ℂ` over `k` are dense among its complex points, as they are the generic points. -/
theorem ComplexPoint.denseRange_conjugate {k : Type} [Field k] [Countable k] [Algebra k ℂ]
    (A : Subalgebra k ℂ) [Algebra.FiniteType k A] :
    DenseRange fun σ : Gal(ℂ/k) ↦ (σ.toAlgHom.comp A.val : ComplexPoint k A) :=
  dense_injective.mono fun _ hx ↦ (exists_algEquiv hx).imp fun _ ↦ AlgHom.ext

/-- **Specialisations are limits of conjugates.** If the finite complex tuple `q` is a
specialisation of `p` over a countable field `k`, then `q` is a limit of images of `p` under
automorphisms of `ℂ` over `k`. -/
theorem SpecializesOver.mem_closure_conjugates {k : Type} [Field k] [Countable k] [Algebra k ℂ]
    {ι : Type*} [Finite ι] {p q : ι → ℂ} (h : SpecializesOver k p q) :
    q ∈ closure (Set.range fun σ : Gal(ℂ/k) => σ ∘ p) := by
  -- The tuple `q` gives a point `φ` of `k[p]`, which is a limit of conjugates of the inclusion.
  obtain ⟨φ, hφ⟩ := h.exists_algHom
  obtain rfl := funext hφ
  exact map_mem_closure (continuous_pi fun _ ↦ ComplexPoint.continuous_apply _)
    (ComplexPoint.denseRange_conjugate _ φ) (Set.forall_mem_range.2 fun σ ↦ ⟨σ, rfl⟩)
