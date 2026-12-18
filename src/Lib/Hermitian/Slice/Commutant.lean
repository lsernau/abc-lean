import Lib.Hermitian.SymmetricSpace.KillingAdjoint
import Lib.Hermitian.Thick.SiegelSet
import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.Datum.Faithful

/-!
# Matrices that commute with a point of the domain

This file bounds the subalgebra that commutes with a Hodge class in `End 𝔤`, that is, with a
rational matrix that commutes with a point of the domain. Here `D` is a semisimple Lie algebra `𝔤`
on `ℤⁿ` with a hermitian symmetric domain in `𝔤_ℝ`, and `κ` is the Killing form. A point `y` of the
domain has a Cartan involution `θ` and a positive definite *Hodge form* `-κ(x, θ x)`. *Small* means
at most a term `τ s` of a fixed fast growing sequence of bounds (`GrowthScale`).

Let the rational matrix `M` commute with `ad y` and have a Hilbert–Schmidt norm of at most `√n` for
the Hodge form. Let its denominator and the discriminant of `κ` be small, and let `3 ^ n ≤ τ.dim s`.
Then the numerator of `M` has small entries in each basis of `ℤⁿ` in which the Hodge form is nearly
orthogonal (`siegelSet`), because a small multiple of the adjoint of `M` is integral
(`IsHodgeMatrix.natAbs_num_le`). So the `a` with `ad a` commuting with `M` form a subalgebra whose
Killing-orthogonal projection has small denominator (`IsHodgeMatrix.den_commutant_le`). Its real
span meets the domain in the weakly special subdomain of the points that commute with `M`
(`IsHodgeMatrix.mem_slice_iff`). The results are used in `New.Period.Translates` and
`New.Period.ToralLift`.
-/

open Matrix Matrix.GeneralLinearGroup Set LieLattice

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {τ : GrowthScale} {s : ℕ}

namespace LieLattice

variable {L : LieLattice n}

/-- Let the rank be at most `τ.dim s`, and let the structure constants and the entries of the
integer matrix `N` be at most `τ s` in absolute value. Then the commutant of `N` is spanned by
integer vectors with entries at most `τ (s + 8)`. -/
theorem SizeIn.spanSizeLE_commutant (size : L.SizeIn τ s) {N : Matrix (Fin n) (Fin n) ℤ}
    (small : ∀ i j, (N i j).natAbs ≤ τ s) :
    (L.commutant (N.map ((↑) : ℤ → ℚ))).SpanSizeLE (τ (s + 5 + 3)) := by
  -- It is the kernel of the matrix of the commutators with the basis, which is small.
  let A := of fun (p : Fin n × Fin n) k ↦ (L.c k * N) p.1 p.2 - (N * L.c k) p.1 p.2
  have A_le (p k) : (A p k).natAbs ≤ τ (s + 5) := by
    unfold A
    grw [of_apply, Int.natAbs_sub_le,
      natAbs_mul_apply_le (size.natAbs_le k) small, natAbs_mul_apply_le small (size.natAbs_le k)]
    small [size.rank_le]
  exact Submodule.spanSizeLE_of_mem_iff_mulVec_eq_zero (by small [size.rank_le]) A_le
    (by simp [A, commutant_eq_ker, funext_iff, mulVec, Ring.lie_def, Matrix.mul_apply])

end LieLattice

namespace HermitianDatum

variable {D : HermitianDatum n} {y : Fin n → ℝ} {M M' : Matrix (Fin n) (Fin n) ℚ}
  {α : GL (Fin n) ℚ} {P : GL (Fin n) ℤ}

variable (D) in
/-- The rational matrix `M` is a Hodge class in `End 𝔤` at the point `y`, and its Hilbert–Schmidt
norm for the Hodge form at `y` is at most that of the identity. Examples are the automorphisms that
fix `y` and the projections onto subalgebras that `y` normalises. -/
structure IsHodgeMatrix (M : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℝ) : Prop where
  /-- The point `y` lies in the domain. -/
  mem : y ∈ D.domain
  /-- The matrix `M` commutes with `ad y`. -/
  commute : Commute (D.ad ℝ y) (M.map (↑))
  /-- The squared norm `tr (M M')`, with `M'` the adjoint of `M` for the Killing form, is at most
  `n`. -/
  killingNormSq_le : D.killingNormSq M ≤ n

/-- A rational automorphism that fixes `y` is a Hodge class at `y`, of squared norm at most `n`. -/
theorem IsRealAut.isHodgeMatrix (hα : D.IsRealAut (α.1.map (↑))) (hy : y ∈ D.domain)
    (fixed : α • y = y) : D.IsHodgeMatrix α.1 y where
  mem := hy
  commute := by simpa only [← rat_smul_def, fixed] using! (hα.isHom y).symm
  killingNormSq_le := (D.isKilling.killingNormSq_of_mem_autGroup hα.isHom_rat).le

/-- The projection onto a subalgebra that `y` normalises is a Hodge class at `y`, of squared norm at
most `n`. -/
theorem IsNormalisedSubalgebra.isHodgeMatrix_proj {V} (hV : D.IsNormalisedSubalgebra V y) :
    D.IsHodgeMatrix (D.proj V) y where
  mem := hV.mem
  commute := hV.commute_ad_proj
  killingNormSq_le := by
    grw [D.isKilling.killingNormSq_proj, rank_le_width]

namespace IsHodgeMatrix

variable (hM : D.IsHodgeMatrix M y)
include hM

theorem mem_realSpan : y ∈ (D.commutant M).realSpan := mem_piBaseChange_commutant.2 hM.commute

/-- The points at which `M` is a Hodge class are those of the domain in `y + U_ℝ`, where `U` is the
commutant of `M`: they form the slice of `U` through `y`. -/
theorem mem_slice_iff {z} : z ∈ D.slice (D.commutant M) y ↔ D.IsHodgeMatrix M z :=
  ⟨fun hz ↦ ⟨hz.1, mem_piBaseChange_commutant.1
    ((Submodule.sub_mem_iff_left _ hM.mem_realSpan).1 hz.2), hM.killingNormSq_le⟩,
    fun hz ↦ ⟨hz.mem, sub_mem hz.mem_realSpan hM.mem_realSpan⟩⟩

/-- Let `α` be a rational automorphism of the domain and `M' = α M α⁻¹`. If `M` is a Hodge class at
`y`, then so is `M'` at `α y`. -/
theorem of_semiconjBy (hα : α ∈ D.rationalGroup) (eq : SemiconjBy α.1 M M') :
    D.IsHodgeMatrix M' (α • y) := by
  have hom := rationalGroup_le_autGroup hα
  have image : α • y ∈ D.commutant (M'.map (↑)) :=
    (hα.isHom.mulVec_mem_commutant_iff hα.isUnit (eq.map (Rat.castHom ℝ).mapMatrix)).2
      (mem_commutant.2 hM.commute)
  have same : D.killingNormSq M' = D.killingNormSq M := by
    rw [← D.isKilling.killingNormSq_mul_aut M' hom, ← eq, D.isKilling.killingNormSq_aut_mul M hom]
  exact ⟨ratAct_mem_domain hα hM.mem, mem_commutant.1 image,
    same.trans_le hM.killingNormSq_le⟩

/-- The adjoint of `M` for the Killing form is also its adjoint for the Hodge form at `y`. -/
theorem transpose_mul :
    (M.map (↑))ᵀ * D.hodgeForm y = D.hodgeForm y * D.killingAdjoint (M.map (↑)) := by
  -- The Cartan involution at `y` is a polynomial in `ad y`, so it commutes with `M`.
  set A := M.map ((↑) : ℚ → ℝ)
  have commute : Commute (D.cartanInvolution y) A := (D.mul_cartanInvolution hM.commute.symm).symm
  have := (D.isKilling.isUnit_killing ℝ).invertible
  -- The form is `-θᵀ κ`, and `Aᵀ θᵀ κ = (θ A)ᵀ κ = (A θ)ᵀ κ = θᵀ κ κ⁻¹ Aᵀ κ`.
  simp [hodgeForm_eq_transpose_mul, mul_assoc, ← mul_assoc Aᵀ, ← mul_assoc _ᵀ Aᵀ,
    ← Matrix.transpose_mul, commute.eq]

/-- The bound for the squared Hilbert–Schmidt norm of `M`, with the trace taken over `ℝ`. -/
theorem killingNormSq_map_le : D.killingNormSq (K := ℝ) (M.map (↑)) ≤ n :=
  (map_killingNormSq M (Rat.castHom ℝ)).ge.trans (by simpa using mod_cast hM.killingNormSq_le)

/-- For the Hodge form at `y`, the square of the operator norm of `M` is at most `n`. -/
theorem hodgeNormSq_mulVec_le (v) : D.hodgeNormSq y (M.map (↑) *ᵥ v) ≤ n * D.hodgeNormSq y v :=
  ((posDef_hodgeForm hM.mem).form_mulVec_le_trace_mul (posDef_hodgeForm hM.mem).posSemidef
    hM.transpose_mul v).trans
    (mul_le_mul_of_nonneg_right hM.killingNormSq_map_le (hodgeNormSq_nonneg hM.mem v))

variable (disc : D.DiscrLE τ s) (den : M.den ≤ τ s)
include disc den

/-- **A Hodge class of bounded norm has small entries in a reduced basis.** On the growth scale `τ`,
let `τ.dim s` bound `3 ^ n`, and let `τ s` bound the Killing discriminant and the denominator
of the Hodge class `M`, whose norm is at most that of the identity (`IsHodgeMatrix`). If `y` lies in
the Siegel set of the basis `P` with constant `τ s`, then in this basis the numerator of `M` has
entries at most `τ (s + 10)` in absolute value. -/
theorem natAbs_num_le (reduced : y ∈ D.siegelSet P (τ s)) (i j) :
    ((P⁻¹.1 * M.num * P.1) i j).natAbs ≤ τ (s + 10) := by
  -- For a small integer `d`, both `A = d M` and its adjoint `A'` are integral.
  let Δ := (D.killing ℤ).det
  let d : ℝ := Δ * M.den
  let A := Δ • M.num
  have A_eq : A.map (↑) = d • M.map ((↑) : ℚ → ℝ) := by
    simp [A, d, map_smul' _ _ _ Int.cast_mul, -zsmul_eq_mul, map_num_eq_smul, smul_smul]
  obtain ⟨A', A'_eq : _ = d • _⟩ := D.isKilling.exists_map_intCast_eq_smul_killingAdjoint (K := ℝ) M
  have adjoint : (A.map (↑))ᵀ * D.hodgeForm y = D.hodgeForm y * A'.map (↑) := by
    rw [A_eq, A'_eq, transpose_smul, smul_mul, hM.transpose_mul, Matrix.mul_smul]
  have trace_le : trace (R := ℝ) (A.map (↑) * A'.map (↑)) ≤ d ^ 2 * n := by
    grw [A_eq, A'_eq, smul_mul_smul, trace_smul, smul_eq_mul, ← sq, ← hM.killingNormSq_map_le,
      killingNormSq]
  -- So Siegel's bound applies to `A`.
  have siegel : |((P⁻¹.1 * A * P.1) i j : ℝ)| ≤ τ (s + 4) * τ s * (d ^ 2 * n) :=
    abs_le_of_adjoint disc.dim_le reduced reduced adjoint trace_le i j
  calc _ ≤ Δ.natAbs * ((P⁻¹.1 * M.num * P.1) i j).natAbs :=
        Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 D.isKilling)
    _ ≤ τ (s + 4) * τ s * ((Δ.natAbs * M.den) ^ 2 * n) := by
      simpa [A, d, ← Nat.cast_le (α := ℝ), mul_pow, -coe_units_inv, -zsmul_eq_mul] using siegel
    _ ≤ _ := by small [disc.natAbs_det_le, disc.dim_le]

/-- Let `3 ^ n ≤ τ.dim s`, and let the Killing discriminant and the denominator of the Hodge class
`M` be at most `τ s`. Then the Killing-orthogonal projection onto the commutant of `M` has
denominator at most `τ (s + 100)`. -/
theorem den_commutant_le : D.den (D.commutant M) ≤ τ (s + 100) := by
  -- In a basis `P` in which the Hodge form at `y` is reduced, the structure constants and the
  -- entries of the matrix `N` of the numerator are small.
  have dim_le := disc.dim_le
  obtain ⟨P, reduced⟩ := exists_mem_siegelSet dim_le hM.mem
  obtain ⟨D', hP, size, -⟩ := exists_isMorphism_sizeIn_of_mem_siegelSet disc reduced
  let N := P⁻¹.1 * M.num * P.1
  have entry_le (i j) : (N i j).natAbs ≤ τ (s + 15) :=
    hM.natAbs_num_le (disc.mono le_self_add) (by small) reduced i j
  -- The isomorphism `P⁻¹` from `D` to `D'` maps the commutant of `M` onto that of `N`.
  have back : D.IsMorphism D' (P⁻¹.1.map (↑)) := hP.of_mul_eq_one (by simp [← map_mul_intCast])
  have conj : SemiconjBy (P.1.map (↑)) (N.map (↑)) (M.num.map ((↑) : ℤ → ℚ)) := by
    simp [N, SemiconjBy, ← map_mul_intCast, ← mul_assoc]
  have image : P⁻¹ • D.commutant M = D'.commutant (N.map (↑)) := by
    ext a
    rw [← (hP.isHom_int.map (Int.castRingHom ℚ)).mulVec_mem_commutant_iff
      (isUnit_map_intCast P ℚ) conj]
    refine mem_inv_smul_set_iff.trans ?_
    simp [mem_commutant, map_num_eq_smul, M.den_pos.ne', int_smul_def]
  -- The latter is spanned by small vectors, so has a small denominator, which `P⁻¹` keeps.
  have spanned : (P⁻¹ • D.commutant M).SpanSizeLE (τ (s + 81)) :=
    image ▸ size.spanSizeLE_commutant fun i j ↦ (entry_le i j).trans (by small)
  calc _ = D'.den (P⁻¹ • D.commutant M) := back.den_smul.symm
    _ ≤ τ (s + 81 + 9) :=
      (D'.den_le_and_num_proj_le_of_spanSizeLE (size.mono (by omega)) spanned).1
    _ ≤ _ := by small

/-- **The locus of a Hodge class of bounded norm has bounded complexity.** Under the same bounds the
commutant of `M` is a subalgebra normalised by `y` of small denominator, and its real span contains
`y`. So the weakly special subdomain of the points that commute with `M` has bounded arithmetic
data (`IsSmallSlice`). -/
theorem isSmallSlice : D.IsSmallSlice (D.commutant M) y τ (s + 100) :=
  have stable : D.IsNormalisedSubalgebra (D.commutant M) y :=
    isNormalisedSubalgebra_of_mem_realSpan hM.mem (isSubalgebra_comap_ad _) hM.mem_realSpan
  stable.isSmallSlice (disc.mono le_self_add) hM.mem_realSpan (hM.den_commutant_le disc den)

end IsHodgeMatrix

end HermitianDatum
