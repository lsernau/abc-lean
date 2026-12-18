import Lib.Elimination.Tactic
import Lib.LinearAlgebra.BaseChange.MatrixSpan
import Lib.LinearAlgebra.Spectrum.MinimalDegree
import Lib.LinearAlgebra.Denominator.Projector

/-!
# Denominators for the trace form

This file bounds the denominator of the projection onto the span of a ring `R` of integer matrices,
orthogonal for `tr (x y)`. Call `N` a trace denominator of `R` if `N` times the projection maps all
integer matrices into `R` (`HasTraceDenominator`); it stands in for the discriminant of `R`. The
commutant of a set of small matrices has a small one, if the trace form is nondegenerate on it: it
is cut out by small equations, so it has small generators, and Cramer's rule applies to their Gram
matrix (`exists_hasTraceDenominator_centralizer`). The statements record such bounds by the levels
`σ s` of a `GrowthScale`. Users include `Lib.Abelian.Period.Endomorphisms` and `New.Abelian`.

Reference: Cramer's rule for the trace form; compare Masser, Wüstholz, Endomorphism estimates for
abelian varieties, Math. Z. 215, 1994, §2.
-/

open Submodule
open scoped Kronecker

namespace Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [CommRing K] {S : Set (Matrix ι ι ℤ)}
  {x y : Matrix ι ι ℤ} {R : Subring (Matrix ι ι ℤ)} {N : ℕ} {σ : GrowthScale} {s : ℕ}

/-! ### Denominators -/

omit [DecidableEq ι] in
/-- If `tr (y w) = c tr (x w)` for all `w` in a set `S` of integer matrices, the same holds for all
`w` in the span of `S` over a commutative ring `K` (`spanOver ℤ K S`). -/
theorem trace_mul_eq_of_mem_span {c : ℤ} (eq : ∀ w ∈ S, (y * w).trace = c * (x * w).trace)
    {w : Matrix ι ι K} (hw : w ∈ spanOver ℤ K S) :
    (y.map (↑) * w : Matrix ι ι K).trace = c * (x.map (↑) * w : Matrix ι ι K).trace := by
  let form (x : Matrix ι ι ℤ) := traceLinearMap ι K K ∘ₗ .mulLeft K (x.map (↑))
  refine LinearMap.eqOn_span' (f := form y) (g := (c : K) • form x)
    (Set.forall_mem_image.2 fun w hw ↦ ?_) hw
  simpa [form, trace, Matrix.mul_apply] using congrArg (Int.cast (R := K)) (eq w hw)

variable (R N) in
/-- The positive integer `N` is a trace denominator of the ring `R` of integer matrices: `N` times
the projection onto the span of `R`, orthogonal for `tr (x y)`, maps all integer matrices into `R`.
Let `R` contain each integer matrix in its span over `ℚ`, as a commutant does. Then every linear
form on `R` is some `tr (x ·)`, and the condition says that `N` kills the discriminant group
`R^∨ / R` of the trace form. Its order, the absolute discriminant of `R`, is such an `N` if it is
finite, and it divides `N ^ rank R`. The ring of all integer matrices has trace denominator `1`. -/
structure HasTraceDenominator : Prop where
  /-- The denominator is positive. -/
  pos : 0 < N
  /-- For each integer matrix `x`, some `y ∈ R` has the same traces against `R` as `N x`. -/
  exists_projection : ∀ x, ∃ y ∈ R, ∀ w ∈ R, (y * w).trace = N * (x * w).trace

/-- Let `R` have a trace denominator, and let `u`, `v` lie in its span over a domain of
characteristic zero. If `tr (u w) = tr (v w)` for all `w ∈ R`, then `u = v`. -/
theorem HasTraceDenominator.eq_of_trace_mul_eq (den : HasTraceDenominator R N) [IsDomain K]
    [CharZero K] {u v : Matrix ι ι K} (hu : u ∈ spanOver ℤ K R) (hv : v ∈ spanOver ℤ K R)
    (eq : ∀ w ∈ R, (u * w.map (↑) : Matrix ι ι K).trace = (v * w.map (↑) : Matrix ι ι K).trace) :
    u = v := by
  -- The traces against the projection of a matrix unit are the entries, times `N`.
  ext i j
  obtain ⟨e, mem, projection⟩ := den.exists_projection (single j i 1)
  have entries := eq e mem
  rw [trace_mul_comm u, trace_mul_comm v, trace_mul_eq_of_mem_span projection hu,
    trace_mul_eq_of_mem_span projection hv] at entries
  simpa [den.pos.ne', ← Int.coe_castRingHom, map_single, trace_single_mul] using entries

/-! ### Commutants -/

variable (K) in
/-- An integer matrix commutes with a set `S` of integer matrices if and only if it commutes with
the algebra that `S` generates over a ring `K` of characteristic zero. -/
theorem mem_centralizer_iff_forall_mem_adjoin [CharZero K] : x ∈ Subring.centralizer S ↔
    ∀ v ∈ Algebra.adjoin K ((·.map Int.cast) '' S), Commute v (x.map (↑) : Matrix ι ι K) := by
  let cast := (Int.castRingHom K).mapMatrix (m := ι)
  constructor
  · refine fun hx v hv ↦ (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hv ?_).symm
    exact Set.forall_mem_image.2 fun t ht ↦ (Commute.map (hx t ht) cast).symm
  · exact fun commute t ht ↦ Commute.of_map (f := cast) (map_injective Int.cast_injective)
      (commute _ (Algebra.subset_adjoin ⟨t, ht, rfl⟩))

/-- A real matrix that commutes with a set `S` of integer matrices is a real combination of integer
matrices that commute with `S`. -/
theorem mem_spanOver_centralizer {w : Matrix ι ι ℝ} (hw : ∀ t ∈ S, Commute (t.map (↑)) w) :
    w ∈ spanOver ℤ ℝ (Subring.centralizer S) := by
  -- The rational components of `w` commute with `S`, and so do their numerators.
  let U : Subalgebra ℚ (Matrix ι ι ℚ) := .centralizer ℚ ((·.map (↑)) '' S)
  have components (φ : ℝ →ₗ[ℚ] ℚ) : w.map φ ∈ U.toSubmodule :=
    Set.forall_mem_image.2 fun t ht ↦ ext fun i j ↦ by
      simpa [Matrix.mul_apply, mul_comm (w _ _), mul_comm (φ _), ← zsmul_eq_mul] using
        congr(φ ($((hw t ht).eq) i j))
  refine span_le.2 (Set.forall_mem_image.2 fun v hv ↦ ?_) (mem_spanOver_iff.2 components)
  -- It remains to place a rational `v` that commutes with `S` in the span.
  have num_mem : v.num ∈ Subring.centralizer S := fun t ht ↦
    map_injective (Int.cast_injective (α := ℚ)) <| by
      simp [map_mul_intCast, map_num_eq_smul, hv _ ⟨t, ht, rfl⟩]
  exact (smul_mem_iff _ (mod_cast v.den_ne_zero)).1
    (subset_span ⟨v.num, num_mem, map_num_eq_smul v⟩)

/-- **The commutant of small matrices has a small trace denominator, if its trace form is
nondegenerate.** Let the `n × n` integer matrices in `S` have entries at most `σ s` in the basis
`a`, where `n² ≤ σ.dim s`. If the form `tr (x y)` is nondegenerate on the ring of the integer
matrices that commute with `S`, then this ring has a trace denominator at most `σ (s + 10)`. -/
theorem exists_hasTraceDenominator_centralizer {a : GL ι ℤ} (card : Fintype.card (ι × ι) ≤ σ.dim s)
    (small : ∀ t ∈ S, ∀ i j, ((a * t * a⁻¹.1) i j).natAbs ≤ σ s)
    (regular : ∀ z ∈ Subring.centralizer S,
      (∀ w ∈ Subring.centralizer S, (z * w).trace = 0) → z = 0) :
    ∃ N ≤ σ (s + 10), HasTraceDenominator (Subring.centralizer S) N := by
  -- List the entries of `z` in the basis `a` as a vector `v z`. The trace form has the matrix `G`.
  let e := MulSemiringAction.toRingEquiv _ (Matrix ι ι ℤ) (ConjAct.toConjAct a)
  let v (z) : ι × ι → ℚ := (↑) ∘ (e z).vec
  have onto (b : ι × ι → ℤ) : ∃ z, v z = (↑) ∘ b :=
    (vec_bijective.2.comp e.surjective b).imp fun _ ↦ congrArg (_ ∘ ·)
  let G : Matrix (ι × ι) (ι × ι) ℤ := submatrix 1 id Prod.swap
  have form (y z) : v y ⬝ᵥ G.map (↑) *ᵥ v z = (z * y).trace := by
    have trace_eq : (e z * e y).trace = (z * y).trace := map_mul e z y ▸ trace_units_conj a _
    rw [← trace_eq]
    simp [v, G, trace, Matrix.mul_apply, dotProduct, mulVec, Matrix.one_apply, ite_and,
      Fintype.sum_prod_type, mul_comm]
  -- The ring is the set of integral points of the common kernel `U` of the commutators with `S`.
  let commutator (t) := (1 : Matrix ι ι ℤ) ⊗ₖ e t - (e t)ᵀ ⊗ₖ (1 : Matrix ι ι ℤ)
  let A : Matrix (S × ι × ι) (ι × ι) ℤ := of fun p ↦ commutator p.1 p.2
  let U := (A.map ((↑) : ℤ → ℚ)).mulVecLin.ker
  have mem_iff {z} : v z ∈ U ↔ z ∈ Subring.centralizer S :=
    calc _ ↔ ∀ t ∈ S, commutator t *ᵥ (e z).vec = 0 := by
          simp [U, A, v, ← intCast_comp_mulVec, funext_iff, mulVec]
      _ ↔ _ := by
          simp [commutator, sub_mulVec, kronecker_mulVec_vec, sub_eq_zero, ← map_mul,
            vec_inj, Subring.mem_centralizer_iff]
  have A_le (p k) : (A p k).natAbs ≤ σ (s + 1) := by
    have t_le : ∀ i j, (e p.1 i j).natAbs ≤ σ s := small _ p.1.2
    refine (Int.natAbs_sub_le ..).trans (σ.add_le ?_ ?_) <;>
      simp [Matrix.one_apply, apply_ite (Int.natAbs · ≤ σ s), t_le]
  have spanned : U.SpanSizeLE (σ (s + 4)) :=
    spanSizeLE_of_mem_iff_mulVec_eq_zero (by small) A_le fun _ ↦ .rfl
  -- The form is nondegenerate on `U`, as each vector has an integral multiple.
  have nondegenerate : (G.map (↑)).NondegenerateOn U := disjoint_def.2 fun x hx perp ↦ by
    obtain ⟨m, pos, b, eq⟩ := exists_intCast_eq_nsmul x
    obtain ⟨z, hz : v z = m • x⟩ := eq ▸ onto b
    obtain rfl : z = 0 := regular z (mem_iff.1 (hz ▸ nsmul_mem hx m)) fun w hw ↦ by
      simpa [hz, mulVec_smul, mem_perp.1 perp _ (mem_iff.2 hw), -nsmul_eq_mul]
        using (form w z).symm
    simpa [v, pos.ne', -nsmul_eq_mul] using hz.symm
  -- So the orthogonal projection `π` onto `U` has a small denominator.
  let π := (G.map (↑)).orthogonalProj U
  have den_le : π.den ≤ σ (s + 10) :=
    (den_orthogonalProj_le_of_spanSizeLE rfl (by small) spanned
      fun i j ↦ (natAbs_one_apply_le i j.swap).trans (σ.one_le _)).1
  refine ⟨π.den, den_le, π.den_pos, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, v y = (π.den : ℚ) • π *ᵥ v x := by
    simpa [intCast_comp_mulVec, map_num_eq_smul, smul_mulVec] using onto (π.num *ᵥ (e x).vec)
  refine ⟨y, mem_iff.1 (hy ▸ U.smul_mem _ (orthogonalProj_mem _)), fun w hw ↦ ?_⟩
  qify
  rw [← form, ← form, hy, mulVec_smul, dotProduct_smul,
    nondegenerate.dotProduct_orthogonalProj (mem_iff.2 hw), smul_eq_mul]

end Matrix
