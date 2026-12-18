import Mathlib

/-!
# Tate's abstract residue

This file contains the linear algebra behind Tate's definition of residues as traces. An
endomorphism of finite rank of any vector space over a field `k` has a trace (`finiteRankTrace`).
Let `K` be a commutative `k`-algebra, `W` a `K`-module and `T : W → K` a `k`-linear map whose
commutators `⁅T, g⁆` with the elements `g` of `K` have finite rank. For `w ∈ W`, viewed as a map
`K → W`, the residue of `w dg` is, up to sign, the trace of `⁅T, g⁆ w`. It obeys Leibniz' rule in
`g` (`finiteRankTrace_commutator_mul`), because a map of finite rank has no residues: this is
`tr (A B) = tr (B A)` for `A` of finite rank.
`Lib.Curve.Residue.Tate` deduces the residue theorem on a curve.

Reference: Tate, Residues of differentials on curves, Ann. Sci. École Norm. Sup. (4) 1, 1968, §1
(T5, Prop. 2), §2, Thm 1.
-/

open Module
open scoped LinearMap.FiniteRangeSetoid

noncomputable section

variable {k K V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

namespace LinearMap

/-! ### The trace of a map of finite rank

`T ≈ T'` says that `T - T'` has finite rank. -/

/-- The natural map `Dual k V ⊗ W → Hom(V, W)` is injective, also in infinite dimension. (Its image
consists of the maps of finite rank.) -/
theorem _root_.dualTensorHom_injective : Function.Injective (dualTensorHom k V W) := by
  -- Let `b` be a basis of `W`. The `i`-th coefficient of a tensor is the `i`-th coordinate of its
  -- map.
  classical
  let b := Basis.ofVectorSpace k W
  let coeff := TensorProduct.equivFinsuppOfBasisRight (M := Dual k V) b
  have coeff_eq (x i) : coeff x i = b.coord i ∘ₗ dualTensorHom k V W x := by
    induction x <;> simp [*, coeff, comp_add, LinearMap.ext_iff, mul_comm]
  exact fun x y eq ↦ coeff.injective (Finsupp.ext fun i ↦ by rw [coeff_eq, coeff_eq, eq])

/-- The trace of an endomorphism of finite rank of a vector space of any dimension: the contraction
of the corresponding tensor in `Dual k V ⊗ V`. It is extended linearly to all endomorphisms in an
arbitrary way, so its values in infinite rank have no meaning. -/
def finiteRankTrace : End k V →ₗ[k] k := contractLeft k V ∘ₗ (dualTensorHom k V V).leftInverse

/-- For `s : W → V` and `r : V → W` with `W` finite-dimensional, the trace of `s ∘ r` is the usual
trace of `r ∘ s` on `W`. -/
theorem finiteRankTrace_comp_eq_trace [FiniteDimensional k W] (s : W →ₗ[k] V) (r : V →ₗ[k] W) :
    finiteRankTrace (s ∘ₗ r) = trace k W (r ∘ₗ s) := by
  obtain ⟨x, rfl⟩ := dualTensorHom_bijective_of_finite_projective_right.surjective r
  induction x with
  | add x y hx hy => simp only [map_add, comp_add, add_comp, hx, hy]
  | tmul φ w =>
    calc _ = finiteRankTrace (dualTensorHom k V V (φ ⊗ₜ s w)) := by congr; ext; simp
      _ = φ (s w) := by
        rw [finiteRankTrace, comp_apply,
          leftInverse_apply_of_inj (ker_eq_bot.2 dualTensorHom_injective), contractLeft_apply]
      _ = trace k W ((φ ∘ₗ s).smulRight w) := (trace_smulRight (φ ∘ₗ s) w).symm

/-- An endomorphism with values in a finite-dimensional subspace has the trace of its restriction to
that subspace. -/
theorem finiteRankTrace_eq_trace_restrict {U : Submodule k V} [FiniteDimensional k U] {T : End k V}
    (mem : ∀ v, T v ∈ U) : finiteRankTrace T = trace k U (T.restrict fun v _ ↦ mem v) :=
  finiteRankTrace_comp_eq_trace U.subtype (T.codRestrict U mem)

/-- An endomorphism with values in a subspace `U` has, on each finite basis of `U`, a matrix with
the same trace. -/
theorem exists_matrix_finiteRankTrace_eq {ι : Type*} [Fintype ι] {U : Submodule k V}
    (e : Basis ι k U) {T : End k V} (mem : ∀ v, T v ∈ U) : ∃ m : Matrix ι ι k,
      (∀ i, T (e i) = ∑ j, m i j • (e j).1) ∧ finiteRankTrace T = m.trace := by
  classical
  have := e.finiteDimensional_of_finite
  let S : End k U := T.restrict fun v _ ↦ mem v
  refine ⟨(toMatrix e e S).transpose, fun i ↦ ?_, ?_⟩
  · simpa [toMatrix_apply, -Basis.sum_repr] using! congr($(e.sum_repr (S (e i))).1).symm
  · rw [finiteRankTrace_eq_trace_restrict mem, trace_eq_matrix_trace k e, Matrix.trace_transpose]

/-- Let `r` be a surjection onto a finite-dimensional space `W`. If `T` vanishes on the kernel of
`r` and induces `S` on `W`, then `T` and `S` have the same trace. -/
theorem finiteRankTrace_eq_trace [FiniteDimensional k W] {T : End k V} {S : End k W} {r : V →ₗ[k] W}
    (surjective : Function.Surjective r) (ker_le : ker r ≤ ker T)
    (induced : ∀ v, r (T v) = S (r v)) : finiteRankTrace T = trace k W S := by
  -- The map `T` factors as `s ∘ r`, and then `r ∘ s = S`.
  obtain ⟨s, rfl⟩ : ∃ s : W →ₗ[k] V, s ∘ₗ r = T :=
    ⟨liftOfSurjective surjective ⟨T, ker_le⟩, ext fun _ ↦ equivOfSurjective_apply _ ker_le⟩
  rw [finiteRankTrace_comp_eq_trace]
  exact congrArg (trace k W) (ext (surjective.forall.2 induced))

/-- If `x` has finite rank, then `tr (y ∘ x) = tr (x ∘ y)`. -/
theorem finiteRankTrace_comp_comm {x : V →ₗ[k] W} (hx : x ≈ 0) (y : W →ₗ[k] V) :
    finiteRankTrace (y ∘ₗ x) = finiteRankTrace (x ∘ₗ y) :=
  have : IsNoetherian k x.range := FiniteRangeSetoid.equiv_zero_iff_hasNoetherianRange.mp hx
  (finiteRankTrace_comp_eq_trace (y ∘ₗ x.range.subtype) x.rangeRestrict).trans
    (finiteRankTrace_comp_eq_trace x.range.subtype (x.rangeRestrict ∘ₗ y)).symm

/-- The trace of a product of three maps is invariant under rotation if one has finite rank. -/
theorem finiteRankTrace_cycle {U : Type*} [AddCommGroup U] [Module k U] {x : V →ₗ[k] W} (hx : x ≈ 0)
    (y : W →ₗ[k] U) (z : U →ₗ[k] V) :
    finiteRankTrace (y ∘ₗ x ∘ₗ z) = finiteRankTrace (x ∘ₗ z ∘ₗ y) :=
  finiteRankTrace_comp_comm (x := x ∘ₗ z) (by grw [hx, zero_comp]) y

namespace FiniteRangeSetoid

variable {a a' b b' : End k V}

@[gcongr] theorem equiv_mul (ha : a ≈ a') (hb : b ≈ b') : a * b ≈ a' * b' := equiv_comp hb ha

@[gcongr] theorem equiv_sub (ha : a ≈ a') (hb : b ≈ b') : a - b ≈ a' - b' := by
  rw [equiv_iff_hasFiniteRange] at *
  simpa only [sub_sub_sub_comm] using ha.sub hb

/-- The trace of the commutator `⁅a, b⁆` depends only on the class of `a` modulo maps of finite
rank. -/
theorem finiteRankTrace_lie_congr (ha : a ≈ a') :
    finiteRankTrace ⁅a, b⁆ = finiteRankTrace ⁅a', b⁆ := by
  have comm := finiteRankTrace_comp_comm (x := a - a') (by grw [ha, sub_self]) b
  simp only [comp_sub, sub_comp, map_sub, Ring.lie_def, End.mul_eq_comp] at comm ⊢
  linear_combination -comm

end FiniteRangeSetoid

/-! ### Traces of commutators -/

open FiniteRangeSetoid

variable [CommRing K] [Algebra k K] [Module K V] [IsScalarTower k K V] [Module K W]
  [IsScalarTower k K W] (x : K)

/-- The commutator `⁅T, x⁆ = T x - x T` of a `k`-linear map `T` between `K`-modules with the
multiplication by `x ∈ K`, as a `k`-bilinear function of `T` and `x`. -/
def commutator : (V →ₗ[k] W) →ₗ[k] K →ₗ[k] V →ₗ[k] W :=
  (llcomp k V V W).compl₂ (Algebra.lsmul k k V).toLinearMap - (Algebra.lsmul k k _).toLinearMap.flip

@[simp] theorem commutator_apply (T : V →ₗ[k] W) (v : V) :
    T.commutator x v = T (x • v) - x • T v := rfl

/-- The Jacobi identity: `⁅⁅T, x⁆, y⁆ = ⁅⁅T, y⁆, x⁆`, as `x` and `y` commute. -/
theorem commutator_commutator_comm (T : V →ₗ[k] W) (y : K) :
    (T.commutator x).commutator y = (T.commutator y).commutator x := by
  ext
  simp only [commutator_apply, smul_sub, smul_smul, mul_comm x y]
  abel

/-- Integration by parts: if `T` has finite rank, then `tr (⁅T, x⁆ P) = -tr (T ⁅P, x⁆)`. -/
theorem finiteRankTrace_commutator_comp {T : W →ₗ[k] V} (hT : T ≈ 0) (P : V →ₗ[k] W) :
    finiteRankTrace (T.commutator x ∘ₗ P) = -finiteRankTrace (T ∘ₗ P.commutator x) := by
  have leibniz : T.commutator x ∘ₗ P + T ∘ₗ P.commutator x =
      T ∘ₗ P ∘ₗ Algebra.lsmul k k V x - Algebra.lsmul k k V x ∘ₗ T ∘ₗ P := by
    ext
    simp
  rw [eq_neg_iff_add_eq_zero, ← map_add, leibniz, map_sub, finiteRankTrace_cycle hT, sub_self]

/-! ### The residue -/

/-- A map `T` of finite rank has no residues: the trace of `⁅T, x⁆ w` is zero, where `w ∈ W` is
viewed as the map `φ ↦ φ • w`. -/
theorem finiteRankTrace_commutator_smulRight {T : W →ₗ[k] K} (hT : T ≈ 0) (w : W) :
    finiteRankTrace (T.commutator x ∘ₗ smulRight .id w) = 0 := by
  -- Integrate by parts: the map `φ ↦ φ • w` commutes with `x`.
  have commutes : commutator (smulRight .id w) x = (0 : K →ₗ[k] W) := ext (by simp [mul_smul])
  rw [finiteRankTrace_commutator_comp x hT, commutes, comp_zero, map_zero, neg_zero]

/-- **Leibniz' rule for Tate's residue.** Write `res (w dg)` for the trace of `⁅T, g⁆ w`, where
`w ∈ W` is viewed as the map `φ ↦ φ • w`. If `⁅T, x⁆` has finite rank, then
`res (w d(y x)) = res (y w dx) + res (x w dy)`. The first and last traces may be junk values unless
`⁅T, y⁆` has finite rank too. -/
theorem finiteRankTrace_commutator_mul {T : W →ₗ[k] K} (hT : T.commutator x ≈ 0) (y : K) (w : W) :
    finiteRankTrace (T.commutator (y * x) ∘ₗ smulRight .id w) =
      finiteRankTrace (T.commutator x ∘ₗ smulRight .id (y • w)) +
        finiteRankTrace (T.commutator y ∘ₗ smulRight .id (x • w)) := by
  -- Leibniz' rule holds up to the residue of the map `⁅T, x⁆`, which has finite rank.
  have leibniz : T.commutator (y * x) ∘ₗ smulRight .id w =
      T.commutator x ∘ₗ smulRight .id (y • w) + T.commutator y ∘ₗ smulRight .id (x • w) -
        (T.commutator x).commutator y ∘ₗ smulRight (.id : End k K) w := by
    ext φ
    simp [smul_smul, mul_sub, mul_comm, mul_left_comm]
    ring
  rw [leibniz, map_sub, finiteRankTrace_commutator_smulRight y hT, sub_zero, map_add]

end LinearMap
