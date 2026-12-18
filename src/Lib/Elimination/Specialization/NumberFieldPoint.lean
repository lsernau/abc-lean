import Lib.Elimination.Arithmetic.Height
import Lib.Elimination.Specialization.Dense
import Lib.Elimination.Specialization.Evaluation
import Lib.Field.Automorphism.GenericPoint

/-!
# Rational values of transcendental numbers

This file specializes numbers that are algebraic over a field `k(t)` of rational functions by giving
`t` values in `k`. The numbers lie in an algebraically closed field `L`, and places are taken over
the algebraic closure `k̄` of `k` in `L`. If `k` is infinite, some place takes finitely many
elements of `k(t)` to their values in `k` at a point off their denominators
(`AlgebraicIndependent.exists_placeOver_mem_range`). If these are the entries of the matrices of
multiplication by some numbers in a finite extension, the place is finite at the numbers and does
not raise their degree (`IntermediateField.exists_finite_forall_finrank_adjoin_le`).

So every finite subset of `ℚ(t)` lies in the domain of a specialization to `ℚ`
(`SpecializesToRat`, a hypothesis in `New.GeneralType.UniformBounds.Theorem`). In characteristic
zero, a point of `L ^ n` of degree `d` over `k(t)` specializes to points of degree at most `d` over
`k`, off any hypersurface over `k̄` that misses it
(`AlgebraicIndependent.exists_specializesOver_aeval_ne_zero`). This is used in
`Lib.Optimal.PilaZannier.LargeOrbits`.
-/

open IntermediateField MvPolynomial Set Module FunctionField

variable {k L τ : Type} [Field k] [Field L] [Algebra k L] {t : τ → L}

local notation "k̄" => algebraicClosure k L

/-- **Rational values of rational functions.** Let `t` be algebraically independent over the
infinite field `k`, in an algebraically closed field `L`. Some place over the algebraic closure `k̄`
of `k` in `L` takes a given finite subset of `k(t)` to `k`. -/
theorem AlgebraicIndependent.exists_placeOver_mem_range [Infinite k] [IsAlgClosed L]
    (ht : AlgebraicIndependent k t) {S : Set (adjoin k (range t))} (hS : S.Finite) :
    ∃ π : PlaceOver k̄ L k̄,
      ∀ c ∈ S, ↑c ∈ π.ring ∧ π.toSpecialization c ∈ (algebraMap k k̄).fieldRange := by
  -- Let `a` be a rational point off the denominators of the elements `c = p(t) / q(t)` of `S`.
  have := hS.fintype
  choose p q q_ne eq using fun c : S ↦ exists_aeval_ne_zero_eq_div c.1.2
  obtain ⟨a, off⟩ : ∃ a, ∀ c, eval a (q c) ≠ 0 := by
    simpa [Finset.prod_eq_zero_iff, fun c ↦ ne_zero_of_map (q_ne c)] using
      MvPolynomial.funext (p := ∏ c, q c) (q := 0)
  -- As `t` specializes to `a`, the `c` specialize to the `p(a) / q(a)`. These are rational, so this
  -- holds over `k̄`. Extend it to a place.
  have special : SpecializesOver k (fun c : S ↦ (c : L)) fun c ↦ eval a (p c) / eval a (q c) :=
    funext eq ▸ (ht.specializesOver a).aeval_div p q off
  obtain ⟨π, value⟩ := (special.baseChange (F := k̄) (.id k L)).exists_placeOver
  exact ⟨π, Subtype.forall'.2 fun c ↦ (value c).imp_right fun eq ↦ ⟨_, eq.symm⟩⟩

/-- **A place raises no degree.** Let the finitely many `x i` lie in a finite extension `M` of a
field `K ⊇ k`. There is a finite subset `S` of `K` such that every place over `k̄` that takes `S` to
`k` is finite at the `x i`, and their values generate a field of degree at most `[M : K]` over
`k`. -/
theorem IntermediateField.exists_finite_forall_finrank_adjoin_le {K : IntermediateField k L}
    {M : IntermediateField K L} [FiniteDimensional K M] {ι : Type} [Finite ι] {x : ι → L}
    (mem : ∀ i, x i ∈ M) : ∃ S : Set K, S.Finite ∧ ∀ π : PlaceOver k̄ L k̄,
      (∀ c ∈ S, ↑c ∈ π.ring ∧ π.toSpecialization c ∈ (algebraMap k k̄).fieldRange) →
      (∀ i, x i ∈ π.ring) ∧
        finrank k (adjoin k (range (π.toSpecialization ∘ x))) ≤ finrank K M := by
  -- Let `S` hold the matrices `c i` of multiplication by the `x i` in a basis `b` of `M`.
  have := Free.of_divisionRing K M
  let b := finBasis K M
  let c (i j) := b.repr (⟨x i, mem i⟩ * b j)
  refine ⟨⋃ i, ⋃ j, range (c i j), toFinite _, fun π rational ↦ ?_⟩
  simp only [forall_mem_iUnion, forall_mem_range] at rational
  choose c_mem γ c_value using rational
  -- Divide `b` by its largest member. The quotients `u j` are finite, and one of them is `1`. So
  -- the `x i` are finite.
  have := b.index_nonempty
  obtain ⟨m, largest⟩ := Finite.exists_max fun j ↦ π.ring.valuation (b j)
  let u (j) : L := b j / b m
  have u_mem (j) : u j ∈ π.ring := π.ring.div_mem_of_valuation_le (largest j)
  have one : u m = 1 := by simp [u, b.ne_zero]
  have mul (i j) : x i * u j = ∑ l, c i j l * u l := by
    have expand : ∑ l, c i j l • b l = ⟨x i, mem i⟩ * b j := b.sum_repr _
    simpa [u, mul_div_assoc, Finset.sum_div, Algebra.smul_def] using congr(($expand / b m : L)).symm
  have finite (i) : x i ∈ π.ring := by
    rw [← mul_one (x i), ← one, mul]
    exact sum_mem fun l _ ↦ mul_mem (c_mem ..) (u_mem l)
  -- The span `V` of the values of the `u j` contains `1` and is stable under the values of the
  -- `x i`.
  set z := π.toSpecialization
  let V := Submodule.span k (range (z ∘ u))
  have stable (i) : V ≤ V.comap (LinearMap.mulLeft k (z (x i))) := by
    refine Submodule.span_le.2 (range_subset_iff.2 fun j ↦ show z (x i) * z (u j) ∈ V from ?_)
    rw [← z.map_mul (finite i) (u_mem j), mul, z.map_sum_mul (c_mem i j) u_mem]
    exact sum_mem fun l _ ↦ by
      simpa [← c_value, Algebra.smul_def] using V.smul_mem _ (Submodule.subset_span ⟨l, rfl⟩)
  -- Hence it contains the field that these generate.
  have le : (adjoin k (range (z ∘ x))).toSubalgebra.toSubmodule ≤ V := by
    rw [adjoin_toSubalgebra_of_isAlgebraic fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a,
      Algebra.adjoin_toSubmodule_le]
    exact fun _ ↦ Submonoid.closure_induction_left (Submodule.subset_span ⟨m, by simp [one]⟩)
      (forall_mem_range.2 fun i _ _ mem ↦ stable i mem)
  have : Module.Finite k V := .span_of_finite k (finite_range _)
  exact ⟨finite, (Submodule.finrank_mono le).trans (by simpa using! finrank_range_le_card (z ∘ u))⟩

/-! ### Rational points -/

/-- The field `K` *specializes to* `ℚ`: every finite subset of `K` lies in the domain of a
specialization to `ℚ`. For the function field of a variety over `ℚ` this says that the rational
points are Zariski dense. -/
def SpecializesToRat (K : Type) [Field K] : Prop :=
  ∀ ⦃S : Set K⦄, S.Finite → ∃ z : Specialization K ℚ, S ⊆ z.domain

theorem Rat.specializesToRat : SpecializesToRat ℚ := fun _ _ ↦ ⟨.ofRingHom (.id ℚ), subset_univ _⟩

/-- Finitely many rational functions over `ℚ` are finite at some rational point. -/
theorem AlgebraicIndependent.specializesToRat [CharZero L] [IsAlgClosed L]
    (ht : AlgebraicIndependent ℚ t) : SpecializesToRat (adjoin ℚ (range t)) := fun _ finite ↦ by
  -- Restrict a place over `ℚ̄` to the elements of `ℚ(t)` with rational values.
  obtain ⟨π, rational⟩ := ht.exists_placeOver_mem_range finite
  let z := π.toSpecialization.comp (.ofRingHom (algebraMap (adjoin ℚ (range t)) L))
  obtain ⟨z', -, mem_domain⟩ := z.exists_map_eq (algebraMap ℚ _)
  exact ⟨z', fun c hc ↦ mem_domain c ⟨trivial, (rational c hc).1⟩ (rational c hc).2⟩

/-! ### Points of bounded degree -/

/-- **Points of bounded degree are dense.** Let `L` be algebraically closed of characteristic zero,
and let `M ⊆ L` have degree `d` over a field `k(t)` of rational functions. If a polynomial over `k̄`
is nonzero at a point `x ∈ M ^ n`, it is nonzero at some specialization of `x` over `k̄` that has
degree at most `d` over `k`. -/
theorem AlgebraicIndependent.exists_specializesOver_aeval_ne_zero [CharZero L] [IsAlgClosed L]
    (ht : AlgebraicIndependent k t) {M : IntermediateField (adjoin k (range t)) L}
    [FiniteDimensional (adjoin k (range t)) M] {ι : Type} [Finite ι] {x : ι → L}
    (mem : ∀ i, x i ∈ M) {F : MvPolynomial ι k̄} (ne : aeval x F ≠ 0) :
    ∃ y : ι → k̄, SpecializesOver k̄ x y ∧ aeval y F ≠ 0 ∧
      finrank k (adjoin k (range (y · : ι → L))) ≤ finrank (adjoin k (range t)) M := by
  -- The number `1 / F(x)` is algebraic over `E = k(t)`.
  have := (algebraMap k L).charZero
  let E := adjoin k (range t)
  have value : aeval x F ∈ algebraicClosure E L :=
    eval₂_mem (fun m _ ↦ IsIntegral.tower_top (F.coeff m).2)
      fun i ↦ (M.isAlgebraic_of_finiteDimensional (mem i)).isIntegral
  have : FiniteDimensional E E⟮(aeval x F)⁻¹⟯ := adjoin.finiteDimensional (inv_mem value)
  -- So some place `π` over `k̄` is finite at `x` and at `1 / F(x)`, and does not raise the degree:
  -- it is enough that it takes two finite subsets `S` and `S'` of `E` to `k`.
  obtain ⟨S, hS, at_x⟩ := exists_finite_forall_finrank_adjoin_le mem
  obtain ⟨S', hS', at_inverse⟩ := exists_finite_forall_finrank_adjoin_le
    fun _ : Unit ↦ mem_adjoin_simple_self E (aeval x F)⁻¹
  obtain ⟨π, rational⟩ := ht.exists_placeOver_mem_range (hS.union hS')
  let y := π.toSpecialization ∘ x
  obtain ⟨finite : ∀ i, x i ∈ π.ring, degree : finrank k (adjoin k (range y)) ≤ finrank E M⟩ :=
    at_x π fun c hc ↦ rational c (.inl hc)
  have inverse : (aeval x F)⁻¹ ∈ π.ring := (at_inverse π fun c hc ↦ rational c (.inr hc)).1 ()
  refine ⟨y, π.specializesOver finite, ?_, degree.trans_eq' ?_⟩
  · calc aeval y F = π.toSpecialization (aeval x F) := (π.toSpecialization_aeval finite F).symm
      _ ≠ 0 := π.toSpecialization.map_ne_zero (π.isAlgHomOn.aeval_mem finite F) inverse ne
  · -- The fields generated by `y` in `k̄` and in `L` are isomorphic.
    rw [(equivMap _ (k̄).val).toLinearEquiv.finrank_eq, adjoin_map, ← range_comp]
    rfl
