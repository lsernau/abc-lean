import Lib.Elimination.Tactic
import Lib.Hermitian.PeriodMap.HodgeMetric
import Lib.Hermitian.Cusp.Positive
import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.ArithmeticGroup.Reduction

/-!
# Short integral vectors and thick points

This file collects the geometry of numbers of the lattice `ℤⁿ` under the Hodge norm at a point `y`
of the domain of a hermitian datum `D` (a Lie algebra on `ℤⁿ` with a hermitian symmetric domain). An
integral vector is short if its squared Hodge norm is at most a given bound, and `y` is thick
(`IsThick`) if the nonzero integral vectors have squared norm at least `1 / Z` for a given
`Z ≥ 1`. Bounds are sizes `σ s` of a growth scale, in which each step `s ↦ s + 1`
allows a power.

Brackets of short vectors are short. The Killing form is integral and identifies the lattice with
its dual up to the discriminant; so at a thick point the vectors of squared norm at most `Z`
times a bounded factor span (`IsThick.span_shortVectors_eq_top`). A thick point in the Siegel set of
the standard basis has bounded coordinates, as in Mahler's criterion
(`IsThick.mem_domainNormLE_of_mem_siegelSet_one`); points with bounded coordinates lie in such a
set. These facts are used in `Lib.Hermitian.Thick.ShortBasis` and `Lib.Hermitian.Cusp.Descent`,
those on Siegel sets in `Lib.Hermitian.ArithmeticGroup.Representative`.

Reference: Witte Morris, *Introduction to arithmetic groups*, 2015, Prop. 4.4.7 (Mahler); for
transference, Mahler, 1939.
-/

open Matrix Submodule

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s : ℕ} {y : Fin n → ℝ} {Z Z' ρ ρ' : ℝ}

/-! ### Short vectors and their brackets -/

/-- `y` is a point of the domain at which every nonzero integral vector has squared Hodge norm at
least `1 / Z`, where `Z ≥ 1`. Such points form the thick part, away from the cusps; in the modular
curve it is what remains when a neighbourhood of the cusp is removed. -/
structure IsThick (D : HermitianDatum n) (Z : ℝ) (y : Fin n → ℝ) : Prop where
  mem : y ∈ D.domain
  one_le : 1 ≤ Z
  /-- Every nonzero integral vector has squared Hodge norm at least `1 / Z` at `y`. -/
  le : ∀ a : Fin n → ℤ, a ≠ 0 → 1 ≤ Z * D.hodgeNormSq y ((↑) ∘ a)

theorem IsThick.pos (thick : D.IsThick Z y) : 0 < Z := one_pos.trans_le thick.one_le

/-- A point that is thick with bound `1 / Z` is thick with bound `1 / Z'` for `Z ≤ Z'`. -/
theorem IsThick.mono (thick : D.IsThick Z y) (le : Z ≤ Z') : D.IsThick Z' y :=
  ⟨thick.mem, thick.one_le.trans le, fun a ne => (thick.le a ne).trans
    (mul_le_mul_of_nonneg_right le (hodgeNormSq_nonneg thick.mem _))⟩

/-- Thickness may be tested on coordinates in any basis `P` of `ℤⁿ`. -/
theorem IsThick.of_act (hy : y ∈ D.domain) (one_le : 1 ≤ Z) (P : GL (Fin n) ℤ)
    (le : ∀ a : Fin n → ℤ, a ≠ 0 → 1 ≤ Z * D.hodgeNormSq y (P • (↑) ∘ a)) : D.IsThick Z y := by
  refine ⟨hy, one_le, fun a ne => ?_⟩
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 P.isUnit a
  rw [intCast_comp_mulVec]
  exact le a fun zero => ne (by simp [zero])

/-- The integral vectors of squared Hodge norm at most `ρ` at `y`, as a set of real vectors. -/
def shortVectors (D : HermitianDatum n) (y : Fin n → ℝ) (ρ : ℝ) : Set (Fin n → ℝ) :=
  {v | (∃ a : Fin n → ℤ, (↑) ∘ a = v) ∧ D.hodgeNormSq y v ≤ ρ}

theorem shortVectors_mono (le : ρ ≤ ρ') : D.shortVectors y ρ ⊆ D.shortVectors y ρ' :=
  fun _ => .imp_right (·.trans le)

/-- If two integral vectors have squared Hodge norms at most `ρ` and `ρ'`, their bracket is an
integral vector of squared Hodge norm at most `ρ ρ'`. -/
theorem lie_mem_shortVectors (hy : y ∈ D.domain) {u v : Fin n → ℝ}
    (hu : u ∈ D.shortVectors y ρ) (hv : v ∈ D.shortVectors y ρ') :
    ⁅u, v⁆ ∈ D.shortVectors y (ρ * ρ') := by
  obtain ⟨⟨⟨a, rfl⟩, a_le⟩, ⟨b, rfl⟩, b_le⟩ := And.intro hu hv
  exact ⟨⟨_, D.comp_lie a b (Int.castRingHom ℝ)⟩,
    (D.hodgeForm_lie_le (mem_periodPoints hy) _ _).trans <|
      mul_le_mul a_le b_le (hodgeNormSq_nonneg hy _) ((hodgeNormSq_nonneg hy _).trans a_le)⟩

/-- Let a rational matrix `M` have denominator `d` and squared operator norm at most `X`. Then `d M`
maps the short vectors with bound `ρ` to those with bound `d² X ρ`. -/
theorem den_smul_mulVec_mem_shortVectors {M : Matrix (Fin n) (Fin n) ℚ} {X : ℕ} {v}
    (norm_le : ∀ v, D.hodgeNormSq y (M.map (↑) *ᵥ v) ≤ X * D.hodgeNormSq y v)
    (hv : v ∈ D.shortVectors y ρ) :
    (M.den : ℝ) • M.map (↑) *ᵥ v ∈ D.shortVectors y (M.den ^ 2 * (X * ρ)) := by
  obtain ⟨⟨a, rfl⟩, short⟩ := hv
  exact ⟨⟨M.num *ᵥ a, by rw [intCast_comp_mulVec, map_num_eq_smul, smul_mulVec]⟩,
    by grw [hodgeNormSq_smul_eq, norm_le, short]⟩

/-! ### Transference -/

/-- If nonzero integral vectors have squared Hodge norm at least `1 / Z` and `n ≤ σ.dim s`, then in
some basis the standard form is at most `Z σ (s + 3)` times the Hodge form. -/
theorem IsThick.exists_dotProduct_le (thick : D.IsThick Z y) (dim_le : n ≤ σ.dim s) :
    ∃ P : GL (Fin n) ℤ, ∀ v : Fin n → ℝ, v ⬝ᵥ v ≤ Z * σ (s + 3) * D.hodgeNormSq y (P • v) := by
  have pos := thick.pos
  refine ((posDef_hodgeForm thick.mem).exists_dotProduct_le pos.le thick.le).imp
    fun P le v => ?_
  grw [le v, ← hodgeNormSq_act_eq_gramCols, reductionConstant_le σ (by simpa)]
  exact hodgeNormSq_nonneg thick.mem _

/-- **Transference.** A lattice with no very short vector is spanned by vectors that are not too
long. If nonzero integral vectors have squared Hodge norm at least `1 / Z` at `y`, then those of
squared norm at most `σ (s + 4) Z` span the whole space. Here `3 ^ n` and the determinant `d` of
the Killing form are bounded by the terms `σ.dim s` and `σ s` of two fast growing sequences. -/
theorem IsThick.span_shortVectors_eq_top (thick : D.IsThick Z y) (disc : D.DiscrLE σ s) :
    span ℝ (D.shortVectors y (σ (s + 4) * Z)) = ⊤ := by
  -- Let the coordinates in the basis `P` be bounded by the norm. Its dual basis for the Killing
  -- form `B`, multiplied by `d`, consists of integral vectors, the rows of `A`.
  have hy := thick.mem
  have pos := thick.pos
  obtain ⟨P, le⟩ := thick.exists_dotProduct_le disc.dim_le
  have coord_le (v : Fin n → ℝ) (j) : (P⁻¹ • v) j ^ 2 ≤ Z * σ (s + 3) * D.hodgeNormSq y v := by
    grw [← sq_abs, ← Real.norm_eq_abs, norm_le_pi_norm, pi_norm_sq_le_dotProduct, le, smul_inv_smul]
  let d := (D.killing ℤ).det
  let A := P⁻¹.1 * (D.killing ℤ).adjugate
  have product : A.map (↑) * D.killing ℝ = (d : ℝ) • P⁻¹.1.map (↑) := by
    rw [← D.map_intCast_killing, ← map_mul_intCast, mul_assoc, adjugate_mul, mul_smul_one]
    exact Matrix.ext fun _ _ => Int.cast_mul ..
  have dual (j) (v : Fin n → ℝ) : (↑) ∘ A j ⬝ᵥ D.killing ℝ *ᵥ v = d * (P⁻¹ • v) j := by
    simpa only [← mulVec_mulVec, smul_mulVec] using! congr(($product *ᵥ v) j)
  -- A row `w` is short, since `|w|² = -B(w, θ w)` is `-d` times a coordinate of `θ w`, and `θ w` is
  -- as long as `w`.
  have short (j) : D.hodgeNormSq y ((↑) ∘ A j) ≤ σ (s + 4) * Z := by
    set w : Fin n → ℝ := (↑) ∘ A j
    have d_le : |(d : ℝ)| ≤ σ s := Int.natAbs_le_iff_abs_cast_le.1 disc.natAbs_det_le
    have sq_le := calc D.hodgeNormSq y w ^ 2
      _ = |(d : ℝ)| ^ 2 * (P⁻¹ • D.cartanInvolution y *ᵥ w) j ^ 2 := by
        rw [D.hodgeNormSq_eq_neg_killing_cartanInvolution, dual, neg_sq, mul_pow, sq_abs]
      _ ≤ |(d : ℝ)| ^ 2 * σ (s + 3) * Z * D.hodgeNormSq y w := by
        grw [coord_le, D.hodgeNormSq_cartanInvolution (mem_periodPoints hy)]
        exact le_of_eq (by ring)
      _ ≤ σ (s + 4) * Z * D.hodgeNormSq y w := by
        grw [show |(d : ℝ)| ^ 2 * σ (s + 3) ≤ σ (s + 4) by small]
        exact hodgeNormSq_nonneg hy w
    -- Cancel one factor `|w|²`.
    by_contra! lt
    nlinarith [mul_pos (σ.cast_pos (s + 4)) pos]
  -- The rows are a basis of the real space.
  have unit : IsUnit (A.map ((↑) : ℤ → ℝ)) := Matrix.isUnit_map_intCast ℝ <| by
    simp [A, det_adjugate, D.isKilling.det_ne_zero, (isUnits_det_units P⁻¹).ne_zero, -coe_units_inv]
  rw [eq_top_iff,
    ← (linearIndependent_row_iff_isUnit.2 unit).span_eq_top_of_card_eq_finrank' (by simp)]
  exact span_mono (Set.range_subset_iff.2 fun j => ⟨⟨A j, rfl⟩, short j⟩)

/-! ### Thick points -/

/-- At a point that is thick with bound `1 / Z`, an integral vector of squared Hodge norm at most
`ρ < 1 / Z` is zero. -/
theorem IsThick.eq_zero_of_mem_shortVectors (thick : D.IsThick Z y) (lt : Z * ρ < 1) {v}
    (hv : v ∈ D.shortVectors y ρ) : v = 0 := by
  obtain ⟨⟨a, rfl⟩, short⟩ := hv
  by_contra ne
  exact lt.not_ge <| calc
    1 ≤ Z * D.hodgeNormSq y ((↑) ∘ a) := thick.le a fun zero => ne (by simp [zero])
    _ ≤ Z * ρ := mul_le_mul_of_nonneg_left short thick.pos.le

/-- If `y` has a short basis, one in which the Hodge form at `y` and the standard form agree up to
the factor `X`, then nonzero integral vectors have squared Hodge norm at least `1 / X` at `y`. -/
theorem IsShortBasis.isThick {P X} (hP : D.IsShortBasis P y X) : D.IsThick X y := by
  -- In the basis `P` a nonzero integral vector has standard length at least one.
  refine .of_act hP.mem hP.isComparable.one_le P fun a ne => ?_
  grw [hodgeNormSq_act_eq_gramCols, ← (hP.isComparable.le _).2, one_mulVec]
  exact one_le_intCast_dotProduct_self ne

/-- **A form of Mahler's criterion.** A point of the Siegel set of the standard basis at which no
integral vector is very short has a small norm. Here `σ s` is the constant of the Siegel set,
nonzero integral vectors have squared Hodge norm at least `1 / σ s`, and `n ≤ σ.dim s`, for terms of
two fast growing sequences. -/
theorem IsThick.mem_domainNormLE_of_mem_siegelSet_one (thick : D.IsThick (σ s) y)
    (reduced : y ∈ D.siegelSet 1 (σ s)) (dim_le : n ≤ σ.dim s) :
    y ∈ D.domainNormLE (σ (s + 20)) := by
  rw [mem_siegelSet_one_iff] at reduced
  -- The squared Hodge norm of `y` at `y` is at most `n`, so `y` lies in a multiple of its cell.
  have self_le : σ s * D.hodgeNormSq y y ≤ σ s ^ 2 := by
    grw [hodgeNormSq_self_le_rank reduced.1, show (n : ℝ) ≤ σ s by small, sq]
  have cell : y ∈ (D.hodgeForm y).cell (σ s) :=
    reduced.2.posDef.posSemidef.mem_cell thick.le self_le (by simp)
  exact ⟨reduced.1, (reduced.2.norm_le_mul (by simpa) cell (by simp)).trans (by small)⟩

/-- Points of small norm lie in a Siegel set. Let the rank of the Lie lattice be at most `σ.dim s`,
and its structure constants at most `σ s` in absolute value. Then every point of the domain of sup
norm at most `σ s` lies in the Siegel set of the standard basis (the matrix `1`) with the constant
`C = σ (s + 21)`. That is, its Hodge form has `|Q(m, e)| ≤ C Q(m, m)` for all integral `m` and all
standard basis vectors `e`. -/
theorem domainNormLE_subset_siegelSet_one (size : D.SizeIn σ s) :
    D.domainNormLE (σ s) ⊆ D.siegelSet 1 (σ (s + 21)) := fun y hy => by
  -- The standard basis is short at `y`.
  have short : D.IsShortBasis 1 y (σ (s + 10)) := isShortBasis_one_of_mem_domainNormLE size hy
  -- So no integral vector is very short, and the cell holds a ball that contains the basis.
  have thick : D.IsThick (σ (s + 10)) y := short.isThick
  have posDef := posDef_hodgeForm hy.1
  have reduced : y ∈ D.siegelSet 1 (σ (s + 10)) := ⟨hy.1, posDef.isWeaklyReduced_gramCols fun j =>
    posDef.posSemidef.mem_cell thick.le
      (by grw [sq, ← LieLattice.hodgeNormSq, short.hodgeNormSq_col_le]) thick.pos.le⟩
  exact siegelSet_mono (by small) reduced

/-- For an integral automorphism `γ`, the Hodge norm of `γ v` at `γ y` is that of `v` at `y`. -/
theorem hodgeNormSq_act (γ : D.aut) (y v : Fin n → ℝ) :
    D.hodgeNormSq (γ • y) (γ • v) = D.hodgeNormSq y v :=
  (isRealAut_coe γ).toIsAutomorphism.hodgeNormSq_mulVec y v

/-- An integral automorphism that preserves the domain takes thick points to thick points, with the
same bound. -/
theorem IsThick.act_of_mem_aut (thick : D.IsThick Z y) (γ : D.aut) : D.IsThick Z (γ • y) :=
  .of_act (act_mem_domain γ thick.mem) thick.one_le γ fun a ne =>
    (thick.le a ne).trans_eq (congrArg _ (hodgeNormSq_act γ y _).symm)

/-- A point with a small translate is thick. Let the rank be at most `σ.dim s` and the structure
constants at most `σ s`. If `‖γ y‖ ≤ σ s` for an integral automorphism `γ`, then the nonzero
integral vectors have squared Hodge norm at least `1 / σ (s + 10)` at `y`. -/
theorem isThick_of_norm_act_le (size : D.SizeIn σ s) (hy : y ∈ D.domain) (γ : D.aut)
    (le : ‖γ • y‖ ≤ σ s) : D.IsThick (σ (s + 10)) y := by
  -- The standard basis is short at `γ y`.
  have short : D.IsShortBasis 1 (γ • y) (σ (s + 10)) :=
    isShortBasis_one_of_mem_domainNormLE size ⟨act_mem_domain γ hy, le⟩
  simpa using short.isThick.act_of_mem_aut γ⁻¹

end HermitianDatum
