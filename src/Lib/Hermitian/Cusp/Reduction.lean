import Lib.Hermitian.Thick.ShortBasis

/-!
# Reduction of Hodge forms towards a cusp

This file shows that a basis that reduces `y` is short at `x`, when the point `y` is reached from
`x` by moving towards a cusp. `D` is a Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric domain,
and `Q_y` is the positive definite Hodge form at `y`. A vector is *short* if `Q_x` is bounded on it,
and a basis of `ℤⁿ` is *short* if it is orthonormal for `Q_x` up to a bounded factor. Bounds are
terms `τ s`, `τ (s + 1)`, … of a fast growing sequence `τ` (`GrowthScale`).

Let `y = exp (t ∑ ad H_k) x`, `t ≥ 0`, where `x` is thick (no nonzero integral vector is tiny) and
the `H_k` are commuting gradings of polydiscs at `x` whose parts of degree two have integral
generators with `Q_x ≤ 1` (`Lib.Hermitian.Cusp.Descent` writes each point in this way). Then, for
bounded rank and discriminant, the Voronoi cell of `y` holds a ball for `Q_x` (`IsThick.mem_cell`):
split an integral vector into joint weights; the parts of minimal weight are not small, and the
motion stretches them most. So a basis whose Siegel set holds `y` is short
(`IsThick.isShortBasis_of_mem_siegelSet`).

Reference: Bakker, Klingler, Tsimerman, *Tame topology of arithmetic quotients*, 2018, Def. 4.11 and
the claim after it; Borel, *Introduction aux groupes arithmétiques*, 1969, §12.
-/

open Matrix Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {s : ℕ} {x y : Fin n → ℝ}
  {M V : Submodule ℝ (Fin n → ℝ)}

/-! ### Subspaces spanned by short vectors -/

/-- An integral vector outside a subspace with short equations is far from it. Let the orthogonal
complement of `M` for the Killing form be spanned by integral vectors of squared Hodge norm at most
`ρ` at `x`. If `p ∉ M` is congruent modulo `M` to an integral vector `m`, its squared norm is at
least `1 / ρ`. -/
theorem one_le_mul_hodgeNormSq_of_notMem (hx : x ∈ D.domain) {ρ}
    (short : (D.killingPerp M).IsSpannedBy (· ∈ D.shortVectors x ρ)) {m : Fin n → ℤ}
    {p} (congruent : (↑) ∘ m - p ∈ M) (outside : p ∉ M) : 1 ≤ ρ * D.hodgeNormSq x p := by
  -- As `M` is the orthogonal of its orthogonal for the Killing form `B`, one generator `a` has
  -- `B(a, p) ≠ 0`.
  rw [← D.killingPerp_killingPerp (D.isKilling.isUnit_killing ℝ) M, ← short.span_eq,
    mem_perp_span] at outside
  push Not at outside
  obtain ⟨_, ⟨a_perp, ⟨a, rfl⟩, a_le⟩, a_ne : (↑) ∘ a ⬝ᵥ D.killing ℝ *ᵥ p ≠ 0⟩ := outside
  -- This number is the integer `B(a, m)`, and it is at most `|a| |p|`.
  let k := a ⬝ᵥ D.killing ℤ *ᵥ m
  have integer : (k : ℝ) = (↑) ∘ a ⬝ᵥ D.killing ℝ *ᵥ p :=
    (D.map_dotProduct_killing_mulVec a m (Int.castRingHom ℝ)).trans <| by
      simpa [D.killing_comm (Int.cast ∘ a), sub_eq_zero] using
        D.mem_killingPerp.1 a_perp _ congruent
  have k_ne : k ≠ 0 := mod_cast integer.trans_ne a_ne
  calc (1 : ℝ) ≤ k ^ 2 := mod_cast sq_pos_of_ne_zero k_ne
    _ ≤ D.hodgeNormSq x ((↑) ∘ a) * D.hodgeNormSq x p :=
      integer ▸ D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints hx) ..
    _ ≤ _ := mul_le_mul_of_nonneg_right a_le (hodgeNormSq_nonneg hx p)

variable (thick : D.IsThick (τ s) x) (disc : D.DiscrLE τ s)
include thick disc

/-- If a subspace `V` is spanned by short integral vectors, so is its orthogonal complement for the
Killing form. Bounds are terms of two sequences `τ.dim s ≤ τ s` with `τ s ^ τ.dim s ≤ τ (s + 1)`
(`GrowthScale`). Let nonzero integral vectors have squared Hodge norm at least `1 / τ s` at `x`
(`IsThick`), let `3 ^ n ≤ τ.dim s`, and let the discriminant be at most `τ s` (`DiscrLE`). From the
bound `τ t` for `V` one gets `τ (t + 7)` for the complement, which absorbs the `n`-th powers in
Cramer's rule. Here `t ≥ s + 8`, so that a basis of `ℤⁿ` is orthonormal up to the factor `τ t`. -/
theorem IsThick.isSpannedBy_killingPerp {t} (le : s + 8 ≤ t)
    (hV : V.IsSpannedBy (· ∈ D.shortVectors x (τ t))) :
    (D.killingPerp V).IsSpannedBy (· ∈ D.shortVectors x (τ (t + 7))) := by
  -- Let the short columns of `A` span `V`. In a short basis `P` the orthogonal is the kernel of the
  -- matrix `C` of pairings with these columns.
  obtain ⟨P, hP⟩ := thick.exists_isShortBasis disc
  replace hP : D.IsShortBasis P x (τ t) := hP.mono (by small)
  have dim_le : n ≤ τ.dim t := by small [disc.dim_le]
  obtain ⟨m, -, A, short, spans, -⟩ := hV.exists_matrix_range_eq
  let C := Aᵀ * D.killing ℤ * P.1
  have mem_iff (u) : P • u ∈ D.killingPerp V ↔ C.map (↑) *ᵥ u = 0 := by
    simp only [C, ← spans, mem_perp_range, map_mul_intCast, ← mulVec_mulVec]
    rfl
  -- An entry of `C` pairs two short vectors, so it is small by the Cauchy–Schwarz inequality.
  have entry_le (a i) : (C a i).natAbs ≤ τ t := by
    have entry : C a i = (↑) ∘ A.col a ⬝ᵥ D.killing ℝ *ᵥ (↑) ∘ P.1.col i :=
      (congrArg _ (dotProduct_mulVec ..).symm).trans
        (D.map_dotProduct_killing_mulVec _ _ (Int.castRingHom ℝ))
    refine Int.natAbs_le_iff_abs_cast_le.2 (abs_le_of_sq_le_sq ?_ (by positivity))
    calc (C a i : ℝ) ^ 2
      _ ≤ D.hodgeNormSq x ((↑) ∘ A.col a) * D.hodgeNormSq x ((↑) ∘ P.1.col i) := by
          grw [entry, D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints hP.mem)]
      _ ≤ τ t ^ 2 := by
          grw [short, hP.hodgeNormSq_col_le, sq]
          exact hodgeNormSq_nonneg hP.mem _
  -- By Cramer's rule small integer vectors `v` span the kernel, and the `P v` are short.
  let f := (P.1.map ((↑) : ℤ → ℝ)).mulVecLin
  have kernel : ((D.killingPerp V).comap f).SpanSizeLE (τ (t + 3)) :=
    spanSizeLE_of_mem_iff_mulVec_eq_zero (by simpa) entry_le mem_iff
  rw [← map_comap_eq_of_surjective (f := f) (MulAction.surjective P) (D.killingPerp V)]
  refine IsSpannedBy.map kernel f ?_
  rintro _ ⟨v, rfl, v_le⟩
  have short : D.hodgeNormSq x (P • ((↑) ∘ v)) ≤ τ (t + 7) := by
    grw [hP.hodgeNormSq_act_le, show ‖((↑) ∘ v : Fin n → ℝ)‖ ≤ τ (t + 3) by small]
    small
  exact ⟨⟨P.1 *ᵥ v, intCast_comp_mulVec ..⟩, short⟩

/-- A polydisc at `x`, a product of upper half planes in the domain, grades `𝔤 = 𝔤₋₂ ⊕ ⋯ ⊕ 𝔤₂`
(`Polydisc.isBoundedGrading`). Let nonzero integral vectors have squared Hodge norm at least
`1 / τ s` at `x` (`IsThick`), let `3 ^ n ≤ τ.dim s`, and let the discriminant be at most `τ s`, for
terms of a `GrowthScale`. If integral vectors of norm at most one span `𝔤₂`, then those of squared
norm at most `τ (s + 22)` span each step `𝔤_{≥ j}` of the filtration. The bound comes from two uses
of `IsThick.isSpannedBy_killingPerp`. -/
theorem IsThick.isSpannedBy_degreeGE {Q : D.Polydisc x}
    (short : Q.topPart.IsSpannedBy (· ∈ D.shortVectors x 1)) (j : ℤ) :
    (D.degreeGE Q.grading j).IsSpannedBy (· ∈ D.shortVectors x (τ (s + 22))) := by
  -- `𝔤_{≥ 1 - j}` is the orthogonal complement of `𝔤_{≥ j}`, and `𝔤_{≥ 1} = [e, 𝔤_{≥ -1}]` for the
  -- sum `e` of the vectors of the polydisc.
  have grading := Q.isBoundedGrading
  let Short (t j) := (D.degreeGE Q.grading j).IsSpannedBy (· ∈ D.shortVectors x (τ t))
  have perp {t j} (le : s + 8 ≤ t) (short : Short t j) : Short (t + 7) (1 - j) := by
    simp only [Short, ← grading.killingPerp_degrees (S := .Ici j) (T := .Ici (1 - j)) D.isKilling]
    exact thick.isSpannedBy_killingPerp disc le short
  have two {t} : Short t 2 := (congrArg (IsSpannedBy · _) grading.degreeGE_eq_degreePart).mpr
    (short.mono (shortVectors_mono (τ.one_le_cast t)))
  have neg_one : Short (s + 15) (1 - 2) := perp le_rfl two
  -- Brackets of short vectors of `𝔤₂` and `𝔤_{≥ -1}` are short, and they span `𝔤_{≥ 1}`.
  have one : Short (s + 15) 1 := by
    intro v hv
    obtain ⟨w, hw, rfl : ⁅Q.unit, w⁆ = v⟩ := Q.isNeutral.exists_lie_eq_of_mem_degreeGE grading hv
    refine lie_mem_of_mem_span (short Q.unit_mem_topPart) (neg_one hw) ?_
    rintro a ⟨a_degree, a_short⟩ b ⟨b_degree, b_short⟩
    refine subset_span ⟨D.lie_mem_degrees a_degree b_degree, ?_⟩
    simpa using lie_mem_shortVectors thick.mem a_short b_short
  -- The steps vanish above degree two; those with `j ≤ 0` are complements of positive steps.
  have positive (j) (pos : 1 ≤ j) : Short (s + 15) j := by
    obtain rfl | rfl | large : j = 1 ∨ j = 2 ∨ 2 < j := by omega
    · exact one
    · exact two
    · simp [Short, IsSpannedBy, grading.degreeGE_eq_bot large]
  obtain pos | nonpos := le_or_gt 1 j
  · exact (positive j pos).mono (shortVectors_mono (by small))
  · simpa using perp (by omega) (positive (1 - j) (by omega))

/-! ### The cell of a point near a cusp -/

variable {ι : Type} {Q : ι → D.Polydisc x}
  (short : ∀ k, (Q k).topPart.IsSpannedBy (· ∈ D.shortVectors x 1))
include short

/-- **A part of minimal weight is not small.** Let `H_k` be the gradings of polydiscs at `x` whose
parts of degree two are spanned by integral vectors of Hodge norm at most one. Let an integral
vector `m` be the sum of vectors `a μ` of degree `μ k` for each `H_k`. If `ν` is minimal, in the
componentwise order, among the weights with `a ν ≠ 0`, then `a ν` has squared norm at least
`1 / τ (s + 29)`. Here nonzero integral vectors have squared norm at least `1 / τ s` at `x`, and
rank and discriminant are small (`DiscrLE`), for a fast growing sequence `τ`. -/
theorem IsThick.one_le_mul_hodgeNormSq_of_minimal {a : (ι → ℤ) →₀ Fin n → ℝ} {m : Fin n → ℤ}
    (weight : ∀ μ k, a μ ∈ D.degreePart (Q k).grading (μ k))
    (sum_eq : ∑ μ ∈ a.support, a μ = (↑) ∘ m) {ν} (hν : Minimal (· ∈ a.support) ν) :
    1 ≤ τ (s + 29) * D.hodgeNormSq x (a ν) := by
  -- Let `S` be the set of the short integral vectors that are orthogonal to `a ν`.
  classical
  let S := {b ∈ D.shortVectors x (τ (s + 22)) | b ⬝ᵥ D.hodgeForm x *ᵥ a ν = 0}
  -- Each other weight `μ` exceeds `ν` at some `k`. The part of degree at least `μ k` for `H_k`
  -- holds `a μ`, has short generators and is orthogonal to `a ν`. So the span holds `m - a ν`.
  have congruent : (↑) ∘ m - a ν ∈ span ℝ S := by
    rw [← sum_eq, ← Finset.sum_erase_eq_sub hν.prop]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨other, mem⟩ := Finset.mem_erase.1 hμ
    obtain ⟨k, above⟩ : ∃ k, ¬μ k ≤ ν k := not_forall.1 fun le => other (hν.eq_of_le mem le)
    have generated := thick.isSpannedBy_degreeGE disc (short k) (μ k)
      (D.mem_degrees_of_subset (weight μ k))
    refine span_mono (fun b hb => ?_) generated
    exact ⟨hb.2, hodgeForm_eq_zero_of_mem_degrees thick.mem (Q k).grading_mem_tangent hb.1
      (weight ν k) above⟩
  -- It does not hold `a ν`, which is orthogonal to it and not zero.
  have orthogonal : a ν ∈ (D.hodgeForm x).perp (span ℝ S) := mem_perp_span.2 fun _ => And.right
  have outside : a ν ∉ span ℝ S := fun mem => Finsupp.mem_support_iff.1 hν.prop
    (eq_zero_of_hodgeNormSq_eq_zero thick.mem (mem_perp.1 orthogonal _ mem))
  exact one_le_mul_hodgeNormSq_of_notMem (M := span ℝ S) thick.mem
    (thick.isSpannedBy_killingPerp disc (by omega) (.span fun _ => And.left)) congruent outside

variable [Fintype ι] (commute : ∀ k l, ⁅(Q k).grading, (Q l).grading⁆ = 0)
  {t : ℝ} (ht : 0 ≤ t) (eq : D.innerAut ℝ (t • ∑ k, (Q k).grading) *ᵥ x = y)
include commute ht eq

/-- **The Voronoi cell holds a ball.** Write `⟨v, w⟩_y` for the Hodge form at `y`. Let
`⟨m, m⟩_x ≥ 1 / τ s` for nonzero integral `m`, let `3 ^ n ≤ τ.dim s`, and let the discriminant be at
most `τ s`, for terms of a `GrowthScale`. Let `y = exp (t ∑ ad H_k) x`, `t ≥ 0`, for commuting
gradings `H_k` of polydiscs at `x` whose parts of degree two are spanned by integral vectors of norm
at most one. Then `⟨v, m⟩_y ≤ C ⟨m, m⟩_y` for all integral `m`, where `C² = τ (s + 29) ⟨v, v⟩_x`.
For `C ≤ 1 / 2` this says that no lattice point is nearer to `v` than zero: the cell at `y` holds a
ball at `x`. -/
theorem IsThick.mem_cell (v) :
    v ∈ (D.hodgeForm y).cell √(τ (s + 29) * D.hodgeNormSq x v) := fun m => by
  -- Split `m` into its parts `a μ` of joint weight `μ`. One has `⟨·, m⟩_y = ⟨·, u⟩_x` for the image
  -- `u` of `m` under `exp (-2 t ∑ ad H_k)`, which multiplies `a μ` by `w μ`.
  have hx := thick.mem
  have tangent (k) := (Q k).grading_mem_tangent
  obtain ⟨a, weight, sum_eq⟩ :=
    D.exists_sum_eq_of_commute commute (Q · |>.isBoundedGrading) ((↑) ∘ m)
  let w (μ : ι → ℤ) := Real.exp (-2 * (t * (∑ k, μ k :)))
  have scaled (μ) : D.innerAut ℝ ((-2 : ℝ) • t • ∑ k, (Q k).grading) *ᵥ a μ = w μ • a μ :=
    D.innerAut_mulVec_of_lie_eq_smul
      (by simp [sum_lie, D.mem_degreePart.1 (weight μ _), mul_smul, Finset.sum_smul])
  let u := ∑ μ ∈ a.support, w μ • a μ
  have form : D.hodgeForm y *ᵥ (↑) ∘ m = D.hodgeForm x *ᵥ u := by
    rw [← eq, hodgeForm_innerAut_mulVec hx (smul_mem _ _ (sum_mem fun k _ => tangent k)),
      ← mulVec_mulVec, ← sum_eq, mulVec_sum]
    simp only [scaled, u]
  -- The parts are orthogonal, so `N = ⟨m, m⟩_y` is the sum of the `r μ = ⟨a μ, a μ⟩_y`.
  let r (μ) := w μ * D.hodgeNormSq x (a μ)
  have nonneg (μ) : 0 ≤ r μ := mul_nonneg (Real.exp_nonneg _) (hodgeNormSq_nonneg hx _)
  have part (μ) : a μ ⬝ᵥ D.hodgeForm x *ᵥ u = r μ := by
    simp only [u, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul]
    refine Finset.sum_eq_single μ (fun ν _ ne => smul_eq_zero_of_right _ ?_) (by simp +contextual)
    obtain ⟨k, ne⟩ := Function.ne_iff.1 ne
    exact hodgeForm_eq_zero_of_mem_degrees hx (tangent k) (weight μ k) (weight ν k) ne
  let N := ∑ μ ∈ a.support, r μ
  have length : (↑) ∘ m ⬝ᵥ D.hodgeForm x *ᵥ u = N := by simp [← sum_eq, sum_dotProduct, part, N]
  -- The factor is larger at a minimal weight `ν ≤ μ`, and there it is bounded by `r ν ≤ N`.
  have factor_le (μ) (hμ : μ ∈ a.support) : w μ ≤ τ (s + 29) * N := by
    obtain ⟨ν, le, hν⟩ := a.support.exists_le_minimal hμ
    have long := thick.one_le_mul_hodgeNormSq_of_minimal disc short weight sum_eq hν
    calc w μ ≤ w ν * 1 := by grw [mul_one, Real.exp_le_exp, neg_mul, neg_mul, le _]
      _ ≤ τ (s + 29) * r ν := by grw [long, mul_left_comm]
      _ ≤ τ (s + 29) * N := by grw [Finset.single_le_sum (fun μ _ => nonneg μ) hν.prop]
  have u_le := calc D.hodgeNormSq x u
    _ = ∑ μ ∈ a.support, w μ * r μ := (sum_dotProduct ..).trans (by simp [part])
    _ ≤ ∑ μ ∈ a.support, τ (s + 29) * N * r μ := by
        gcongr with μ hμ
        · exact nonneg μ
        · exact factor_le μ hμ
    _ = τ (s + 29) * N * N := (Finset.mul_sum ..).symm
  -- Apply the Cauchy–Schwarz inequality at `x`.
  rw [form, length]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun μ _ => nonneg μ))
  have v_nonneg := hodgeNormSq_nonneg hx v
  calc _ ≤ D.hodgeNormSq x v * D.hodgeNormSq x u :=
        (posDef_hodgeForm hx).posSemidef.dotProduct_mulVec_sq_le v u
    _ ≤ τ (s + 29) * D.hodgeNormSq x v * N ^ 2 := by linear_combination D.hodgeNormSq x v * u_le
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- **A basis that reduces `y` is short at `x`.** Write `⟨v, w⟩_y` for the Hodge form at `y`. Let
`⟨m, m⟩_x ≥ 1 / τ s` for nonzero integral `m`, let `3 ^ n ≤ τ.dim s`, and let the discriminant be at
most `τ s`, where `τ s ^ τ.dim s ≤ τ (s + 1)` (`GrowthScale`). Let `y = exp (t ∑ ad H_k) x`,
`t ≥ 0`, for commuting gradings `H_k` of polydiscs at `x` whose parts of degree two are spanned by
integral vectors of norm at most one. If `|⟨m, e⟩_y| ≤ τ (s + 30) ⟨m, m⟩_y` for all integral `m` and
all members `e` of a basis `B` of `ℤⁿ` (`siegelSet`), then `B` is orthonormal at `x` up to the
factor `τ (s + 41)`. -/
theorem IsThick.isShortBasis_of_mem_siegelSet {B} (hy : y ∈ D.siegelSet B (τ (s + 30))) :
    D.IsShortBasis B x (τ (s + 41)) := by
  -- It is enough to bound the coordinates `v` of a vector by its squared length `q` at `x`.
  refine isShortBasis_of_dotProduct_le (disc.mono (s.le_add_right 39)) thick.mem fun v => ?_
  have nonneg := hodgeNormSq_nonneg thick.mem (B • v)
  set q := D.hodgeNormSq x (B • v)
  -- The vector lies in a multiple of the cell of `y`, whose points have small coordinates in `B`.
  have cell : B • v ∈ (D.hodgeForm y).cell √(τ (s + 29) * q) :=
    thick.mem_cell disc short commute ht eq _
  calc v ⬝ᵥ v ≤ 4 * n * (2 * n * τ (s + 30)) ^ (n + n) * τ (s + 29) * q := by
        grw [hy.2.dotProduct_le_of_mem_cell (by positivity) (mem_cell_gramCols cell),
          Fintype.card_fin, two_mul n, ← mul_assoc]
    _ ≤ τ (s + 39) * q := mul_le_mul_of_nonneg_right (by small [disc.dim_le]) nonneg

end HermitianDatum
