import Lib.Elimination.Ideal.ProjectiveNullstellensatz
import Lib.LinearAlgebra.Determinant.MaximalMinors

/-!
# The Plücker vector of the graph of a matrix

This is the first file of the folder `FarFromCommuting`, the algebraic half of the step *Large
orbits*. The two translates lemma gives a subalgebra `V` that nearly commutes, modulo primes `r`,
with the Galois conjugates of a matrix, the *mark*. The folder shows the opposite for a `V` that
acts nontrivially on a suitable module on which the mark has two values (`HasTwoValues`, which is
stronger than two eigenvalues): at suitable `r` it
does not nearly commute. The main theorem is `atSplitPlaces_isFarFromCommuting` in `Criterion`; read
`GraphPlucker`, `CrudeIdeal`, `Minors`, `Criterion`, `FixedSimpleIdeal`.

This file is the linear algebra. A square matrix `m` is replaced by the list `z` of its minors
(`graphPlucker`), the Plücker vector of its graph; these are the coordinates of the multilinear form
`det (b_l - m a_l)` in pairs of vectors (`pairForm_graphPlucker`). Invertible matrices act linearly
on lists, and on these lists by conjugating `m` (`minorAction`). Let `Z` be a set of matrices, and
let each subspace that is stable under given matrices `g t` be separated from all their graphs by
one subspace (`IsApartFromGraphs`). Then the `g t` fix no list `≠ 0` in the Zariski closure of the
cone over the `z`: by Plücker's relations it would belong to a stable limit of the graphs. Main
result (`exists_sum_mulVec_minorTensor_eq`): over an algebraically closed field, by the
Nullstellensatz, a high tensor power `w` of `z` is a linear function of the `g t · w - w`, the same
for all `m ∈ Z`, where the `g t` act on the last factor only. So in this action they fix no vector
but zero in the span of the `w`, and `Minors` reduces this identity modulo `r`.
-/

open Module Submodule
open MvPolynomial hiding funext_iff
open Function hiding eval

noncomputable section

namespace Matrix

variable {κ R S : Type} [Fintype κ] [DecidableEq κ] [CommRing R] [CommRing S]

variable (m : Matrix κ κ R)

/-- The *Plücker vector* of the graph of `m`: the maximal minors of the block matrix `(-m 1)`, whose
rows are the equations `b - m a = 0` of the graph. Each is zero or, up to sign, a minor of `m`, and
the minors of all sizes occur. -/
def graphPlucker : (κ → κ ⊕ κ) → R := (fromCols (-m) 1).maximalMinor

/-- The minor of size zero is `1`. -/
@[simp]
theorem graphPlucker_inr : m.graphPlucker Sum.inr = 1 := det_one

theorem map_graphPlucker (f : R →+* S) (J) : f (m.graphPlucker J) = (m.map f).graphPlucker J :=
  (f.map_det _).trans <| by
    simp [graphPlucker, maximalMinor, ← submatrix_map, fromCols_map, Matrix.map_neg]

/-- Lists `z` indexed like the minors are the same as multilinear forms in pairs `(a_l, b_l)`,
`l ∈ κ`, of vectors of `R ^ κ`: `z J` is the value of the form at the standard vectors `J l` of the
space of pairs. -/
def pairForm : ((κ → κ ⊕ κ) → R) ≃ₗ[R] (κ → (κ → R) × (κ → R)) →ₘₗ[R] R :=
  ((Basis.multilinearMap (fun _ ↦ (Pi.basisFun R κ).prod (Pi.basisFun R κ))
    (.singleton Unit R)).reindex (.prodUnique ..)).equivFun.symm

/-- The form (`pairForm`) of the Plücker vector of the graph of `m` takes the pairs
`v l = (a_l, b_l)` to `det (b_l - m a_l)`, the determinant of their images under the map
`(a, b) ↦ b - m a` whose kernel is the graph. -/
theorem pairForm_graphPlucker (v) :
    pairForm m.graphPlucker v = (Pi.basisFun R κ).det ((-m.mulVecLin).coprod .id ∘ v) := by
  -- Let `V` have the pairs as columns. Expand `det ((-m 1) V)` by the Cauchy–Binet formula.
  let V := ((Pi.basisFun R κ).prod (Pi.basisFun R κ)).toMatrix v
  calc _ = ∑ J : κ → _, (∏ l, V (J l) l) * m.graphPlucker J := by
        simp [pairForm, Basis.multilinearMap_apply_apply, V, Basis.toMatrix_apply, mul_comm]
    _ = (fromCols (-m) (1 : Matrix κ κ R) * V).det := (det_mul_eq_sum ..).symm
    _ = _ := congrArg det <| ext fun i l ↦ by
        -- The column `l` of the product is `b_l - m a_l`.
        simp [V, Matrix.mul_apply, Basis.toMatrix_apply, mulVec, dotProduct, Matrix.one_apply]

/-- **Plücker's relations** for the minors of a matrix `m`, in terms of their multilinear form
`ω v = det (b_l - m a_l)` in families of pairs `v l = (a_l, b_l)`. For all families `v`, `v'`, each
index `k` and each pair `u`, the form vanishes on `v'` with its `k`-th member replaced by
`ω v • u - ∑ l, ω (update v l u) • v l`; the statement is this, expanded by linearity. -/
theorem pairForm_graphPlucker_plucker (v v' k u) : letI ω := pairForm m.graphPlucker
    ω v * ω (update v' k u) = ∑ l, ω (update v l u) * ω (update v' k (v l)) := by
  -- Cramer's rule for the vectors `π (a, b) = b - m a`.
  let π := (-m.mulVecLin).coprod (.id (R := R))
  let e := Pi.basisFun R κ
  have cramer : e.det (π ∘ v) • π u = ∑ l, e.det (update (π ∘ v) l (π u)) • π (v l) :=
    e.det_smul_eq_sum ..
  -- The form is `det ∘ π`. Put both sides into the column `k` of `π ∘ v'` and expand by linearity.
  simpa only [pairForm_graphPlucker, comp_update, e.det.map_update_sum,
    e.det.map_update_smul] using!
    congr(e.det (update (π ∘ v') k $cramer))

/-- An invertible matrix `g` acts on forms by `ω ↦ det g * ω (g⁻¹ a_l, g⁻¹ b_l)`, and so on lists by
`pairForm`. It takes the list of minors of `m` to that of `g m g⁻¹` (`minorAction_graphPlucker`). -/
def minorAction : GL κ R →* End R ((κ → κ ⊕ κ) → R) :=
  pairForm.symm.conjRingEquiv.toMonoidHom.comp
    { toFun g := g.1.det • MultilinearMap.compLinearMapₗ fun _ ↦ DistribSMul.toLinearMap R _ g⁻¹
      map_one' := by ext; simp
      map_mul' g h := by ext; simp [mul_smul, mul_left_comm] }

theorem pairForm_minorAction (g : GL κ R) (z v) :
    pairForm (minorAction g z) v = g.1.det * pairForm z (g⁻¹ • v) := by
  simp [minorAction, Pi.smul_def, -map_smul, -LinearMap.smul_apply]

/-- The action conjugates matrices. -/
theorem minorAction_graphPlucker (g : GL κ R) :
    minorAction g m.graphPlucker = (g.1 * m * g⁻¹.1).graphPlucker := by
  -- The factor `det g` applies `g` to each vector, and `g (g⁻¹ b - m g⁻¹ a) = b - g m g⁻¹ a`.
  refine pairForm.injective (MultilinearMap.ext fun v ↦ ?_)
  rw [pairForm_minorAction, pairForm_graphPlucker, pairForm_graphPlucker, ← LinearMap.det_toLin',
    ← Basis.det_comp]
  refine congrArg _ (funext fun l ↦ ?_)
  change g.1 *ᵥ (-m.mulVecLin (g⁻¹.1 *ᵥ (v l).1) + g⁻¹.1 *ᵥ (v l).2) = _
  simp [mulVec_add, mulVec_neg, mul_assoc, -coe_units_inv]

variable (d : ℕ)

/-- The products of `d` minors of `m` and one minor of `m'`: the coordinates of `z ⊗ ⋯ ⊗ z ⊗ z'`,
where `z` and `z'` are the Plücker vectors of the graphs of `m` and `m'`. -/
def minorTensor (m' : Matrix κ κ R) (p : (Fin d → κ → κ ⊕ κ) × (κ → κ ⊕ κ)) : R :=
  (∏ j, m.graphPlucker (p.1 j)) * m'.graphPlucker p.2

theorem map_minorTensor (f : R →+* S) (m' p) :
    f (m.minorTensor d m' p) = (m.map f).minorTensor d (m'.map f) p := by
  simp [minorTensor, map_graphPlucker]

variable (κ R) in
/-- Conjugation of `m'` is a linear action on these products, the action on the last factor. -/
theorem exists_apply_minorTensor : ∃ ρ : GL κ R →* End R (_ → R), ∀ g (m m' : Matrix κ κ R),
    ρ g (m.minorTensor d m') = m.minorTensor d (g.1 * m' * g⁻¹.1) := by
  -- Read a tensor as a tuple of lists, on which matrices act entry by entry.
  let e := (LinearEquiv.curry R R (Fin d → κ → κ ⊕ κ) (κ → κ ⊕ κ)).symm
  have tuple (m m' : Matrix κ κ R) :
      m.minorTensor d m' = e fun μ ↦ (∏ j, m.graphPlucker (μ j)) • m'.graphPlucker := rfl
  let last : End R ((κ → κ ⊕ κ) → R) →+* _ := e.conjRingEquiv.toRingHom.comp (toModuleEnd R _)
  refine ⟨last.toMonoidHom.comp minorAction, fun g m m' ↦ ?_⟩
  -- The action is linear, so it passes the scalar and conjugates `m'` in each entry.
  calc last (minorAction g) (m.minorTensor d m')
    _ = e fun μ ↦ minorAction g ((∏ j, m.graphPlucker (μ j)) • m'.graphPlucker) := rfl
    _ = _ := by simp only [map_smul, minorAction_graphPlucker, tuple]

variable {K θ : Type} [Field K] {Z : Set (Matrix κ κ K)} {g : θ → GL κ K}

/-- Pairs on which the form of `m` is not zero span a complement of the graph of `m`. -/
theorem isCompl_graph_span {m : Matrix κ κ K} {v} (ne : pairForm m.graphPlucker v ≠ 0) :
    IsCompl m.mulVecLin.graph (span K (.range v)) := by
  -- The graph is the kernel of `π (a, b) = b - m a`, and the `π (v l)` form a basis.
  let π := (-m.mulVecLin).coprod .id
  obtain ⟨independent, spans⟩ := ((Pi.basisFun K κ).is_basis_iff_det (v := π ∘ v)).2
    ((m.pairForm_graphPlucker v).symm.trans_ne ne).isUnit
  rw [LinearMap.graph_eq_ker_coprod]
  refine .symm ⟨range_ker_disjoint independent, codisjoint_iff.2 ?_⟩
  rw [← comap_map_eq, map_span, ← Set.range_comp, spans, comap_top]

variable (Z) in
/-- The space `R` of pairs of vectors is *separated* from the graphs of the matrices in `Z` by a
subspace `S`: it is a complement of `S`, and no graph is. The complements of `S` form an affine
chart of the Grassmannian, so `R` is no limit of these graphs. For example, let each `m ∈ Z` fix a
vector `≠ 0`, and let `R` be the graph of `0`; then take the diagonal for `S`. -/
def IsApartFromGraphs (R : Submodule K ((κ → K) × (κ → K))) : Prop :=
  ∃ S, IsCompl S R ∧ ∀ m ∈ Z, ¬ IsCompl m.mulVecLin.graph S

variable (apart : ∀ R, (∀ t, ∀ u ∈ R, g t • u ∈ R) → IsApartFromGraphs Z R)
include apart

/-- **No limit of the Plücker vectors is fixed.** Let each subspace that is stable under the
invertible matrices `g t` be separated from all graphs of matrices in `Z` by one subspace
(`IsApartFromGraphs`). Let the list `z` satisfy the linear and quadratic homogeneous equations of
the lists of minors of the `m ∈ Z`. If the `g t` fix `z`, it is zero. -/
theorem eq_zero_of_minorAction_eq {z} (fixed : ∀ t, minorAction (g t) z = z)
    (limit : ∀ f ∈ vanishingIdeal K (graphPlucker '' Z),
      (∃ e ≤ 2, f.IsHomogeneous e) → f.eval z = 0) : z = 0 := by
  -- The `g t` keep the kernel `R` of the form `ω` of `z`. Let `S` separate it from the graphs.
  let ω := pairForm z
  let R := ⨅ (v) (l), (ω.toLinearMap v l).ker
  have mem_R {u} : u ∈ R ↔ ∀ v l, ω (update v l u) = 0 := by simp [R]
  have stable (t u) (hu : u ∈ R) : g t • u ∈ R := mem_R.2 fun v l ↦
    calc ω (update v l (g t • u)) = (g t).1.det * ω (update ((g t)⁻¹ • v) l u) := by
          unfold ω
          rw [← fixed t, pairForm_minorAction, fixed, ← update_smul, inv_smul_smul]
      _ = 0 := by rw [mem_R.1 hu, mul_zero]
  obtain ⟨S, compl, misses⟩ := apart R stable
  -- As `S` and `R` span, it suffices that `ω v = 0` for vectors `v l ∈ S`. Suppose not.
  refine pairForm.map_eq_zero_iff.1 <| MultilinearMap.ext fun v ↦ ω.map_mem_of_mem_span (W := ⊥)
    (G := fun _ ↦ S ∪ R) (fun v hv ↦ ?_) (by simp [span_union, compl.sup_eq_top])
  by_contra (ne : ω v ≠ 0)
  have le : span K (.range v) ≤ S := span_le.2 <| Set.range_subset_iff.2 fun l ↦
    (hv l).resolve_right fun kernel ↦ ne (by simpa using mem_R.1 kernel v l)
  -- The values of the form are linear polynomials `P v` in the list.
  let P := (of fun v (J : κ → κ ⊕ κ) ↦ pairForm (Pi.single J (1 : K)) v).toMvPolynomial
  have linear (v) : (P v).IsHomogeneous 1 := toMvPolynomial_isHomogeneous ..
  have value (z v) : (P v).eval z = pairForm z v := by
    conv_rhs => rw [pi_eq_sum_univ' z]
    simp [P, toMvPolynomial_eval_eq_apply, mulVec, dotProduct, mul_comm]
  -- So `ω` satisfies Plücker's relations, by which the `v l` span `S`.
  have plucker (u) : ω v • u - ∑ l, ω (update v l u) • v l ∈ R := mem_R.2 fun v' k ↦ by
    let Q := P v * P (update v' k u) - ∑ l, P (update v l u) * P (update v' k (v l))
    have quadratic : Q.IsHomogeneous 2 :=
      ((linear _).mul (linear _)).sub (.sum _ _ _ fun _ _ ↦ (linear _).mul (linear _))
    simpa [Q, value, ω.map_update_sum] using limit Q (Set.forall_mem_image.2 fun m _ ↦ by
      simp [Q, value, m.pairForm_graphPlucker_plucker v v' k u]) ⟨2, le_rfl, quadratic⟩
  have spans : span K (.range v) = S := le.antisymm fun u hu ↦ by
    have sum : ∑ l, ω (update v l u) • v l ∈ span K (.range v) :=
      (mem_span_range_iff_exists_fun K).2 ⟨_, rfl⟩
    have zero := disjoint_def.1 compl.disjoint _ (sub_mem (S.smul_mem _ hu) (le sum)) (plucker u)
    rwa [← smul_mem_iff _ ne, sub_eq_zero.1 zero]
  -- As `S` is a complement of no graph, the forms of all `m ∈ Z` vanish at `v`. Then so does `ω`.
  refine ne <| value z v ▸ limit (P v) (Set.forall_mem_image.2 fun m hm ↦ ?_) ⟨1, by simp, linear v⟩
  by_contra ne
  exact misses m hm (spans ▸ isCompl_graph_span (by simpa [value] using ne))

open Fintype in
/-- **One linear identity for all matrices in `Z`.** Let the field be algebraically closed. Let each
subspace that is stable under the `g t` be separated from all graphs of matrices in `Z` by one
subspace (`IsApartFromGraphs`), and let `d` be at least the degree in the effective Nullstellensatz
for quadrics. For `m ∈ Z` let `w = z ⊗ ⋯ ⊗ z` be the power of its list of minors with `d + 1`
factors, and let `g t` act on the last factor. Then `∑ t, L t (g t · w - w) = w` for matrices `L t`
that do not depend on `m`. So the `g t` fix no vector but zero in the span of the `w`, and unlike
this consequence the identity can be reduced modulo a prime. -/
theorem exists_sum_mulVec_minorTensor_eq [IsAlgClosed K] [Fintype θ] {d}
    (large : ((card (κ → κ ⊕ κ) + 1) * 5) ^ (card (κ → κ ⊕ κ) + 1) ≤ d) :
    ∃ L : θ → Matrix _ _ K, ∀ m ∈ Z,
      ∑ t, L t *ᵥ (m.minorTensor d ((g t).1 * m * (g t)⁻¹.1) - m.minorTensor d m) =
        m.minorTensor d m := by
  -- The common zeros of the coordinates `Φ p` of the `g t · z - z` are the fixed lists.
  let Φ (p : θ × _) : Dual K _ := .proj p.2 ∘ₗ (minorAction (g p.1) - 1)
  have Φ_eq (p z) : Φ p z = minorAction (g p.1) z p.2 - z p.2 := by simp [Φ]
  have only_zero (z) (zero : ∀ p, Φ p z = 0) :=
    eq_zero_of_minorAction_eq apart (z := z) fun t ↦
      funext fun J ↦ sub_eq_zero.1 ((Φ_eq (t, J) z).symm.trans (zero _))
  -- So by the Nullstellensatz each monomial `z ^ μ * z J` of degree `d + 1` is, on the lists of
  -- minors of the `m ∈ Z`, a combination of the `z ^ ν * Φ p z` with `z ^ ν` of degree `d`.
  have form (μ : Fin d → κ → κ ⊕ κ) (J) :
      IsHomogeneous (R := K) ((∏ j, X (μ j)) * X J) (d + 1) :=
    .mul (by simpa using IsHomogeneous.prod .univ _ _ fun j _ ↦ isHomogeneous_X K (μ j))
      (isHomogeneous_X ..)
  have identity (μ : Fin d → _) (J) : ∃ L : _ × _ × _ → K, ∀ z ∈ graphPlucker '' Z,
      ∑ ν : Fin d → _, ∑ t, ∑ I, L (ν, t, I) * ((∏ j, z (ν j)) * Φ (t, I) z) =
        (∏ j, z (μ j)) * z J := by
    simpa only [sum_prod_type, map_mul, map_prod, eval_X] using
      (form μ J).exists_sum_mul_eq_eval large only_zero
  choose L hL using identity
  -- Sort the terms by `t`. The product is the entry `(ν, I)` of `g t · w - w`.
  refine ⟨fun t p q ↦ L p.1 p.2 (q.1, t, q.2), fun m hm ↦ funext fun (μ, J) ↦ ?_⟩
  have entry (t ν I) :
      (m.minorTensor d ((g t).1 * m * (g t)⁻¹.1) - m.minorTensor d m) (ν, I) =
        (∏ j, m.graphPlucker (ν j)) * Φ (t, I) m.graphPlucker := by
    rw [Φ_eq, minorAction_graphPlucker, mul_sub]
    rfl
  simp only [Finset.sum_apply, mulVec, dotProduct, sum_prod_type, entry]
  exact Finset.sum_comm.trans (hL μ J _ ⟨m, hm, rfl⟩)

end Matrix
