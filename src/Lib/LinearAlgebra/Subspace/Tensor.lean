import Lib.LinearAlgebra.Subspace.EchelonBasis

/-!
# Tensor products of spaces of functions

This file realises the tensor product of spaces of functions as a space of functions of several
variables. Let `K` be a field, `α` a set and `κ` a finite set, and let `S t`, for `t ∈ κ`, be spaces
of functions `α → K`. Their tensor product (`Submodule.tensor`) is the span of the functions
`p ↦ ∏ t, c t (p t)` on `α ^ κ` with `c t ∈ S t`. The tensor product of sums of subspaces lies in
the sum of the tensor products (`tensor_iSup_le`).

For finite `α` its dimension is the product of the dimensions of the `S t` (`finrank_tensor`). For
the proof, take in each `S t` an *echelon basis*: one that restricts to the unit vectors on a set of
points, the *pivots*. The products of these bases form an echelon basis of the tensor product.

The *jets* of a family of elements of an algebra along an ideal (`Ideal.jets`) are its images under
the linear forms that vanish on the ideal. Let `α` be finite. By duality, a space contains the jets
if and only if its linear equations are relations of the family modulo the ideal
(`Ideal.jets_le_iff_forall_sum_smul_mem`). Jets of products lie in the tensor product of the jets
(`Ideal.jets_prod_le_tensor`). If the columns of a matrix have few jets, the minors that use all
columns lie in a high power of the ideal (`Matrix.det_submatrix_mem_pow_of_jets_col_le`). The
results serve to count linear conditions for vanishing on a product, in
`New.Period.JetConditions.UpperBound`, `New.Period.Translates.Determinant.Main` and
`New.Period.Translates.SliceIsogeny.DeterminantOnPowers`.
-/

open Module

namespace Submodule

variable {K κ α : Type*} [Field K] [Fintype κ] {S S' : κ → Submodule K (α → K)}

/-- The tensor product of the spaces `S t` of functions on `α`, as a space of functions on `α ^ κ`:
the span of the functions `p ↦ ∏ t, c t (p t)` with `c t ∈ S t` for all `t`. -/
def tensor (S : κ → Submodule K (α → K)) : Submodule K ((κ → α) → K) :=
  span K {fun p ↦ ∏ t, c t (p t) | (c : κ → α → K) (_ : ∀ t, c t ∈ S t)}

theorem prod_mem_tensor {c : κ → α → K}
    (mem : ∀ t, c t ∈ S t) : (fun p ↦ ∏ t, c t (p t)) ∈ tensor S :=
  subset_span ⟨c, mem, rfl⟩

theorem tensor_mono (le : ∀ t, S t ≤ S' t) : tensor S ≤ tensor S' :=
  span_mono fun _ ⟨c, mem, eq⟩ ↦ ⟨c, fun t ↦ le t (mem t), eq⟩

/-- Let each `S t` lie in the span of a set `Φ t`. If a subspace `T` contains all functions
`p ↦ ∏ t, c t (p t)` with `c t ∈ Φ t`, then it contains the tensor product of the `S t`. -/
theorem tensor_le {Φ : κ → Set (α → K)} {T : Submodule K ((κ → α) → K)}
    (le : ∀ t, S t ≤ span K (Φ t))
    (mem : ∀ c : κ → α → K, (∀ t, c t ∈ Φ t) → (fun p ↦ ∏ t, c t (p t)) ∈ T) : tensor S ≤ T := by
  let product : (κ → α → K) →ₘₗ[K] (κ → α) → K :=
    .pi fun p ↦ (MultilinearMap.mkPiAlgebra K κ K).compLinearMap fun t ↦ .proj (p t)
  refine span_le.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  exact product.map_mem_of_mem_span mem fun t ↦ le t (hc t)

/-- Tensor products distribute over sums: the tensor product of the sums `⨆ i, U t i` lies in the
sum over all choices of indices `i t` of the tensor products of the `U t (i t)`. -/
theorem tensor_iSup_le {ι : κ → Type*} (U : ∀ t, ι t → Submodule K (α → K)) :
    tensor (fun t ↦ ⨆ i, U t i) ≤ ⨆ i : ∀ t, ι t, tensor fun t ↦ U t (i t) := by
  refine tensor_le (fun t ↦ (iSup_eq_span (U t)).le) fun c mem ↦ ?_
  choose i mem using fun t ↦ Set.mem_iUnion.1 (mem t)
  exact mem_iSup_of_mem i (prod_mem_tensor mem)

/-- The dimension of the tensor product is the product of the dimensions. -/
theorem finrank_tensor [Finite α] (S : κ → Submodule K (α → K)) :
    finrank K (tensor S) = ∏ t, finrank K (S t) := by
  -- The products `b` of echelon bases form an echelon basis.
  classical
  have E (t) := (S t).nonempty_echelonBasis.some
  let b (i : ∀ t, Fin (finrank K (S t))) (p : κ → α) := ∏ t, (E t).row (i t) (p t)
  have spans : tensor S = span K (Set.range b) := by
    refine le_antisymm (tensor_le (fun t ↦ (E t).span_eq.ge) fun c mem ↦ ?_)
      (span_le.2 <| Set.range_subset_iff.2 fun i ↦ prod_mem_tensor fun t ↦ (E t).mem _)
    choose i eq using mem
    exact subset_span ⟨i, by simp [b, eq]⟩
  -- At the tuples of pivots they are the unit vectors: evaluate a relation there.
  have independent : LinearIndependent K b := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    simpa [b, (E _).row_pivot, Fintype.prod_boole, ← funext_iff] using
      congrFun hc fun t ↦ (E t).pivot (i t)
  rw [spans, finrank_span_eq_card independent]
  simp

/-- The dimension of a finite sum of tensor products is at most the sum of the products of the
dimensions. -/
theorem finrank_biSup_tensor_le [Finite α] {P : Type*} (s : Finset P)
    (S : P → κ → Submodule K (α → K)) :
    finrank K (⨆ x ∈ s, tensor (S x) :) ≤ ∑ x ∈ s, ∏ t, finrank K (S x t) := by
  simp only [← finrank_tensor]
  rw [← Finset.sup_eq_iSup]
  exact Finset.apply_sup_le_sum (f := fun U : Submodule K ((κ → α) → K) ↦ finrank K U)
    (finrank_bot ..) (finrank_add_le_finrank_add_finrank ..) s

variable {R R' : Type*} [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R'] {I : Ideal R}
  {I' : Ideal R'} {f : α → R} {V : Submodule K (α → K)}

variable (K I f) in
/-- The jets of a family `f` in a commutative `K`-algebra `R` along an ideal `I`: the vectors
`φ (f a)`, for the linear forms `φ` on `R` that vanish on `I`. If `I` consists of the functions
with a zero of order at least `j` at a point, in characteristic zero, the `φ` are the combinations
of derivatives of order below `j` there; for `j = 1` the jets are the multiples of the vector of
values. -/
def _root_.Ideal.jets : Submodule K (α → K) :=
  (I.restrictScalars K).dualAnnihilator.map (.pi fun a ↦ Dual.eval K R (f a))

/-- A space contains the jets if and only if it contains the vector of values of each linear form
that vanishes on `I`. -/
theorem _root_.Ideal.jets_le_iff :
    I.jets K f ≤ V ↔ ∀ φ : Dual K R, (∀ r ∈ I, φ r = 0) → (φ <| f ·) ∈ V :=
  map_le_iff_le_comap.trans (forall_congr' fun φ ↦ imp_congr_left (mem_dualAnnihilator φ))

/-- **Jets by equations.** For finite `α`, a space contains the jets of `f` along `I` if and only if
each of its linear equations `c` is a linear relation of `f` modulo `I`. -/
theorem _root_.Ideal.jets_le_iff_forall_sum_smul_mem [Fintype α] :
    I.jets K f ≤ V ↔ ∀ c, (∀ v ∈ V, c ⬝ᵥ v = 0) → ∑ a, c a • f a ∈ I := by
  -- Both `I` and `V` are the annihilators of their annihilators.
  have value (φ : Dual K R) (c) : φ (∑ a, c a • f a) = c ⬝ᵥ (φ <| f ·) := by simp [dotProduct]
  refine ⟨fun le c zero ↦ ?_, fun mem ↦ Ideal.jets_le_iff.2 fun φ hφ ↦ ?_⟩
  · -- Test the combination with a form `φ` that vanishes on `I`. Its jet satisfies the equation.
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (I.restrictScalars K) _).1
      fun φ hφ ↦ ?_
    exact (value φ c).trans (zero _ (le (mem_map_of_mem hφ)))
  · -- Test the jet of `φ` with a form that vanishes on `V`, which is an equation `c`.
    classical
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun b hb ↦ ?_
    obtain ⟨c, rfl⟩ := (dotProductEquiv K α).surjective b
    have relation : ∑ a, c a • f a ∈ I := mem c ((mem_dualAnnihilator _).1 hb)
    exact (value φ c).symm.trans (hφ _ relation)

/-- If `P` takes `I` into `I'`, the jets of `P ∘ f` along `I'` are jets of `f` along `I`. -/
theorem _root_.Ideal.jets_comp_le {P : R →ₗ[K] R'} (hP : ∀ r ∈ I, P r ∈ I') :
    I'.jets K (P ∘ f) ≤ I.jets K f :=
  Ideal.jets_le_iff.2 fun ψ zero ↦ Ideal.jets_le_iff.1 le_rfl (ψ ∘ₗ P) fun r hr ↦ zero _ (hP r hr)

/-- Conversely, for finite `α`, if `P` takes only elements of `I` into `I'`, the jets of `f` along
`I` are jets of `P ∘ f` along `I'`. -/
theorem _root_.Ideal.jets_le_jets_comp [Fintype α] {P : R →ₗ[K] R'} (hP : ∀ r, P r ∈ I' → r ∈ I) :
    I.jets K f ≤ I'.jets K (P ∘ f) :=
  -- An equation of the jets along `I'` is a relation of `P ∘ f` modulo `I'`, so of `f` modulo `I`.
  Ideal.jets_le_iff_forall_sum_smul_mem.2 fun c zero ↦ hP _ <| by
    simpa using Ideal.jets_le_iff_forall_sum_smul_mem.1 le_rfl c zero

/-- Let `α` be finite, and let the common kernel of the linear forms `φ i` lie in `I`. Then the jets
along `I` are combinations of the vectors of their values on `f`. -/
theorem _root_.Ideal.jets_le_span [Fintype α] {ι : Type*} {φ : ι → Dual K R}
    (detects : ∀ r, (∀ i, φ i r = 0) → r ∈ I) :
    I.jets K f ≤ span K (.range fun i a ↦ φ i (f a)) :=
  -- An equation of the span gives a combination of the `f a` that all `φ i` kill.
  Ideal.jets_le_iff_forall_sum_smul_mem.2 fun c zero ↦ detects _ fun i ↦ by
    simpa [dotProduct] using zero _ (subset_span ⟨i, rfl⟩)

/-- If `V` contains the jets of `f` along `I`, then `f` has, modulo `I`, the expansion of the
vectors of `V` in an echelon basis. -/
theorem EchelonBasis.sub_sum_smul_mem (E : V.EchelonBasis) (le : I.jets K f ≤ V) (q : α) :
    f q - ∑ s, E.row s q • f (E.pivot s) ∈ I := by
  -- Test with a linear form `ψ` that vanishes on `I`, and expand its jet in the basis.
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (I.restrictScalars K) _).1
    fun ψ hψ ↦ ?_
  simpa [sub_eq_zero, mul_comm] using congrFun (E.eq_sum _ (le (mem_map_of_mem hψ))) q

/-- Let `T` be a matrix with `ρ` columns over a `K`-algebra and `I` an ideal. If a space `V` of
dimension `c` contains the jets along `I` of each column of `T`, then each minor of size `ρ` lies
in `I ^ (ρ - c)`. -/
theorem _root_.Matrix.det_submatrix_mem_pow_of_jets_col_le [Finite α] {ρ : ℕ}
    {T : Matrix α (Fin ρ) R} (columns : ∀ c, I.jets K (T.col c) ≤ V) (row : Fin ρ → α) :
    (T.submatrix row id).det ∈ I ^ (ρ - finrank K V) := by
  -- Modulo `I` each row is a combination of the rows at the pivots of `V`.
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  let C := Matrix.of fun r s ↦ algebraMap K R (E.row s (row r))
  have congruent (r c) : T.submatrix row id r c - (C * T.submatrix E.pivot id) r c ∈ I := by
    simpa [C, Matrix.mul_apply, Algebra.smul_def] using E.sub_sum_smul_mem (columns c) (row r)
  simpa using Matrix.det_mem_pow_of_sub_mul_mem congruent

/-- **Leibniz's rule for jets.** Let the families `f t` be indexed by a finite set `α`. The jets of
the products `∏ t, f t (p t)` lie in the tensor product of the jets of the `f t`. -/
theorem _root_.Ideal.jets_prod_le_tensor [Finite α] {f : κ → α → R} :
    I.jets K (fun p : κ → α ↦ ∏ t, f t (p t)) ≤ tensor fun t ↦ I.jets K (f t) := by
  -- Modulo `I`, each `f t` is a combination of a basis of its jets with coefficients in `R`.
  classical
  refine Ideal.jets_le_iff.2 fun φ zero ↦ ?_
  have E (t) := (I.jets K (f t)).nonempty_echelonBasis.some
  have product (p : κ → α) :
      ∏ t, f t (p t) - ∏ t, ∑ s, (E t).row s (p t) • f t ((E t).pivot s) ∈ I :=
    SModEq.sub_mem.1 (.prod fun t _ ↦ SModEq.sub_mem.2 ((E t).sub_sum_smul_mem le_rfl (p t)))
  have expand : (fun p : κ → α ↦ φ (∏ t, f t (p t))) =
      ∑ i : ∀ t, Fin _, φ (∏ t, f t ((E t).pivot (i t))) •
        fun p : κ → α ↦ ∏ t, (E t).row (i t) (p t) := by
    ext p
    simpa [sub_eq_zero, Fintype.prod_sum, Finset.prod_smul, mul_comm] using zero _ (product p)
  rw [expand]
  exact sum_smul_mem _ _ fun i _ ↦ prod_mem_tensor fun t ↦ (E t).mem _

end Submodule
