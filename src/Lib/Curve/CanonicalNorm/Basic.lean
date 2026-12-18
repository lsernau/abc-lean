import Lib.Curve.Divisor.LinearSystem
import Lib.Curve.Residue.Branch
import Lib.Curve.CanonicalNorm.Disc
import Lib.Curve.Divisor.RiemannRoch
import Lib.Valuation.AbsoluteValue.NormedAlgClosed

/-!
# The canonical norm and the values of forms at points

This file compares the sup norm of a pluricanonical form on a curve with its values at points. Let
`F` be a function field of one variable over an algebraically closed field `Ω` with a nonarchimedean
absolute value `v`, and let `x ∈ F` have degree `d`. A *Gauss point* is an extension of `v` to `F`
with transcendental residue field extension. The *canonical norm* of a regular form `φ (dx)ⁿ` is the
supremum of its absolute values at all Gauss points. Let `b i` be finitely many constants. The
*weighted value* at a point `Q` is `|φ(Q)| δⁿ`, where `δ` is the distance from `x(Q)` to the nearest
`b i`.

For tame `x` (`IsTame`) the norm is finite, since one Gauss point bounds all others up to the factor
`1 / |d!| ^ n` (`exists_forall_size_le`). A bound for the weighted values bounds the norm
(`WeightedValuesLE.canonicalNorm_le`). Conversely, let `x` be tame, and let the `b i` be distinct,
at least two, and include the finite branch values of `x` (`IsBranchSet`). Then the weighted values
are at most the norm over `|d!| ^ n`, by the maximum principle on the tree of the `b i`. If `d ≤ n`,
they are even `O(δ)` and `O(1 / δ)` (both in `IsBranchSet.weightedValuesLE_canonicalNorm`).
For tame `x` and nontrivial `v`, the wedge product of a basis of the unit ball has norm one
(`wedgeNorm_canonicalNorm_eq_one`). The file also has the pencil trick for forms. It is used for
Hodge bundles and the canonical class inequality.
-/

open IntermediateField Module Real NormedLattice

namespace Curve

variable {Ω F : Type*} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
  [IsFunctionField Ω F] {v : AbsoluteValue Ω ℝ} {hv : IsNonarchimedean v} {x : F}
  {n n' : ℕ} {φ ψ : F}

/-! ### Products of forms -/

/-- On a curve of genus at least two, let `4 ≤ n`. The products of the regular forms of weights
`2` and `n` span the regular forms of weight `2 + n`. -/
theorem pluricanonical_mul_pluricanonical (hx : diff Ω x ≠ 0) (hg : 2 ≤ genus Ω F) (hn : 4 ≤ n) :
    pluricanonical Ω x 2 * pluricanonical Ω x n = pluricanonical Ω x (2 + n) := by
  -- The forms of weight `2` have no common zero, so the base-point-free pencil trick applies.
  zify at hg hn
  have deg := deg_nsmul_divForm hx
  have two : (2 • divForm (diff Ω x)).deg = 4 * genus Ω F - 4 := by grind [deg 2]
  have free : (2 • divForm (diff Ω x)).IsBasePointFree (pluricanonical Ω x 2) :=
    Divisor.isBasePointFree_sections (by omega)
  simpa only [pluricanonical, add_smul] using free.mul_sections (by nlinarith [deg n])

/-! ### The canonical norm -/

theorem canonicalNorm_nonneg : 0 ≤ canonicalNorm v x n φ :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ by positivity

theorem canonicalNorm_smul (c : Ω) :
    canonicalNorm v x n (c • φ) = v c * canonicalNorm v x n φ := by
  simp only [canonicalNorm, ConstantReduction.size_smul, Real.mul_iSup_of_nonneg (v.nonneg c)]

/-- A bound `B ≥ 0` for a form at all Gauss points bounds its canonical norm. -/
theorem canonicalNorm_le {B : ℝ} (hB : 0 ≤ B)
    (le : ∀ hv (V : ConstantReduction (v.valuationSubring hv) F), V.size x n φ ≤ B) :
    canonicalNorm v x n φ ≤ B :=
  Real.iSup_le (fun hv ↦ Real.iSup_le (le hv) hB) hB

/-- The product of integral forms of weights `n` and `n'` is an integral form of weight `n + n'`. -/
theorem mul_mem_canonicalBall {W : ValuationSubring Ω} (hφ : φ ∈ canonicalBall W x n)
    (hψ : ψ ∈ canonicalBall W x n') : φ * ψ ∈ canonicalBall W x (n + n') :=
  ⟨mul_mem_pluricanonical hφ.1 hψ.1, fun V ↦ by
    grw [map_mul, pow_add, mul_mul_mul_comm, hφ.2, hψ.2, one_mul]⟩

section

variable [IsTame Ω x] (hx : Transcendental Ω x)
include hx

/-- **One Gauss point bounds all sizes.** Let `x` be tame of degree `d`. For a regular form there is
a Gauss point whose size over `|d!| ^ n` bounds the sizes at all Gauss points. -/
theorem exists_forall_size_le (hv : IsNonarchimedean v) (hφ : φ ∈ pluricanonical Ω x n) :
    ∃ V₀ : ConstantReduction (v.valuationSubring hv) F,
      ∀ V : ConstantReduction (v.valuationSubring hv) F,
        V.size x n φ ≤ V₀.size x n φ / v (finrank Ω⟮x⟯ F).factorial ^ n := by
  -- The largest size at a vertex bounds the weighted values, and these bound all sizes.
  obtain ⟨s, b, hb, -⟩ := exists_isBranchSet hx
  obtain ⟨V₀, -, largest⟩ := (hb.treeModel (v.valuationSubring hv)).components.exists_max_image
    (fun V ↦ (V.size x n φ : ℝ)) (Model.components_nonempty _)
  -- For the exponent `m = n` the condition on `m` is void and `|b j - b i| ^ (m - n) = 1`.
  have values : WeightedValuesLE v x b n φ (V₀.size x n φ / v (finrank Ω⟮x⟯ F).factorial ^ n) := by
    simpa using hb.weightedValuesLE_of_size_le hφ (m := n) (R := 1) (hm := by simp)
      (hN := largest) (hR := by simp)
  exact ⟨V₀, values.size_le hx⟩

/-- If `(deg x)! ≠ 0` in `Ω`, the size `|φ| |dx|ⁿ` of a regular form at a Gauss point is at most
its canonical norm. The content is that the supremum defining the norm is finite. -/
theorem ConstantReduction.le_canonicalNorm (hφ : φ ∈ pluricanonical Ω x n)
    (V : ConstantReduction (v.valuationSubring hv) F) :
    V.size x n φ ≤ canonicalNorm v x n φ := by
  obtain ⟨V₀, bound⟩ := exists_forall_size_le hx hv hφ
  rw [canonicalNorm, ciSup_pos hv]
  exact le_ciSup ⟨_, Set.forall_mem_range.2 bound⟩ V

/-- If `x` is tame, a bound `B ≥ 0` for the canonical norm of a regular form can be tested at the
Gauss points. -/
theorem canonicalNorm_le_iff (hφ : φ ∈ pluricanonical Ω x n) {B : ℝ} (hB : 0 ≤ B) :
    canonicalNorm v x n φ ≤ B ↔
      ∀ V : ConstantReduction (v.valuationSubring hv) F, V.size x n φ ≤ B :=
  ⟨fun le V ↦ (V.le_canonicalNorm hx hφ).trans le, fun le ↦ canonicalNorm_le hB fun _ ↦ le⟩

/-- If `x` is tame, the integral forms over the valuation ring of `v` are exactly the
regular forms of canonical norm at most one. -/
theorem mem_canonicalBall_iff :
    φ ∈ canonicalBall (v.valuationSubring hv) x n ↔
      φ ∈ pluricanonical Ω x n ∧ canonicalNorm v x n φ ≤ 1 :=
  and_congr_right fun hφ ↦
    (forall_congr' fun V ↦ by simpa using (V.size_le_abs_iff (c := 1)).symm).trans
      (canonicalNorm_le_iff hx hφ zero_le_one).symm

/-- Let `x` be tame and let `v` be nontrivial. A regular form `φ (dx)ⁿ` of canonical norm
less than `B` is a member of the unit ball (`canonicalBall`) times a constant of absolute value less
than `B`. -/
theorem exists_mem_canonicalBall_smul_eq (hv : IsNonarchimedean v)
    (nontrivial : v.IsNontrivial) (hφ : φ ∈ pluricanonical Ω x n) {B : ℝ}
    (lt : canonicalNorm v x n φ < B) :
    ∃ c, v c < B ∧ ∃ ψ ∈ canonicalBall (v.valuationSubring hv) x n, c • ψ = φ := by
  -- Divide by a constant whose absolute value lies between the norm and `B`.
  obtain ⟨c, lower : canonicalNorm v x n φ < v c, upper⟩ :=
    nontrivial.exists_mem_Ioo (canonicalNorm_nonneg.trans_lt lt) lt
  have pos : 0 < v c := canonicalNorm_nonneg.trans_lt lower
  have le_one : canonicalNorm v x n (c⁻¹ • φ) ≤ 1 := by
    simp [canonicalNorm_smul, inv_mul_le_one₀ pos, lower.le]
  exact ⟨c, upper, _, (mem_canonicalBall_iff hx).2 ⟨Submodule.smul_mem _ _ hφ, le_one⟩,
    smul_inv_smul₀ (v.pos_iff.1 pos) φ⟩

/-- **A basis of the unit ball has volume one.** Let `x` be tame, let `v` be nontrivial
and nonarchimedean, and let the independent forms `e i` span the unit ball over the valuation ring
of `v`. Then the norm that the canonical norm induces on the wedge product of the `e i` is one. -/
theorem wedgeNorm_canonicalNorm_eq_one (hv : IsNonarchimedean v)
    (nontrivial : v.IsNontrivial) {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → F}
    (independent : LinearIndependent Ω e)
    (ball_eq : canonicalBall (v.valuationSubring hv) x n = .span _ (.range e)) :
    wedgeNorm Ω (canonicalNorm v x n) e = 1 := by
  have mem (i) : e i ∈ canonicalBall (v.valuationSubring hv) x n :=
    ball_eq.ge (Submodule.subset_span ⟨i, rfl⟩)
  -- It is enough that each coefficient is at most the norm of the combination.
  suffices le_norm : ∀ (a : ι → Ω) i, v (a i) ≤ canonicalNorm v x n (∑ j, a j • e j) from
    wedgeNorm_eq_one hv (fun _ ↦ canonicalNorm_nonneg)
      (fun i ↦ ((mem_canonicalBall_iff hx).1 (mem i)).2) Matrix.det_one
      (by simpa [Matrix.one_apply] using le_norm)
  -- Otherwise it is `c ψ` with `|c| < |a i|` and `ψ` integral.
  refine fun a i ↦ le_of_not_gt fun lt ↦ ?_
  obtain ⟨c, small : v c < v (a i), ψ, integral, eq : c • ψ = ∑ j, a j • e j⟩ :=
    exists_mem_canonicalBall_smul_eq hx hv nontrivial
      (Submodule.sum_smul_mem _ _ fun j _ ↦ (mem j).1) lt
  -- The form `ψ` has integral coefficients `b`, and coefficients are unique.
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (ball_eq.le integral)
  have unique : c * b i = a i := Fintype.linearIndependent_iffₛ.1 independent (c * b ·) a
    (by simpa [mul_smul, ← Finset.smul_sum] using! eq) i
  exact small.not_ge (by grw [← unique, map_mul, show v (b i) ≤ 1 from (b i).2, mul_one])

/-- If `x` is tame, the canonical norm of the `m`-th power of a regular form is at most
the `m`-th power of its norm. -/
theorem canonicalNorm_pow_le (hφ : φ ∈ pluricanonical Ω x n) (m : ℕ) :
    canonicalNorm v x (n * m) (φ ^ m) ≤ canonicalNorm v x n φ ^ m := by
  refine canonicalNorm_le (pow_nonneg canonicalNorm_nonneg m) fun _ V ↦ ?_
  grw [V.size_pow, NNReal.coe_pow, V.le_canonicalNorm hx hφ]

end

/-! ### The norm and the values at points -/

variable {σ : Type*} [Finite σ] {b : σ → Ω} {m : ℕ} {A R : ℝ}

/-- **The values at points bound the canonical norm**: if the weighted values of `φ` with exponent
`n` are at most `A ≥ 0`, then the canonical norm of `φ (dx)ⁿ` is at most `A`. -/
theorem WeightedValuesLE.canonicalNorm_le (le : WeightedValuesLE v x b n φ A)
    (hx : Transcendental Ω x) (hA : 0 ≤ A) : canonicalNorm v x n φ ≤ A :=
  Curve.canonicalNorm_le hA fun _ ↦ le.size_le hx

/-- **The canonical norm bounds the values at points.** Let `φ (dx)ⁿ` be a regular form of canonical
norm `N`, let `x` be tame of degree `d`, and let the `b i` be distinct, at least two, and include
the finite branch values of `x`. Write `δ` for the distance from `x(Q)` to the nearest `b i`. If
`|n - m| d ≤ n` and `|b j - b i| ^ (m - n) ≤ R` for all `i ≠ j`, then
`|φ(Q)| δ ^ m ≤ N R / |d!| ^ n` at all points `Q` with `0 < δ < ∞`. The factorial accounts for wild
ramification. The cases `m = n ± 1` show that the weighted value `|φ(Q)| δⁿ` decays near the `b i`
and near infinity. -/
theorem IsBranchSet.weightedValuesLE_canonicalNorm [IsTame Ω x] [Nontrivial σ]
    (hb : IsBranchSet x b) (hv : IsNonarchimedean v) (hφ : φ ∈ pluricanonical Ω x n)
    (hm : |(n - m : ℤ)| * finrank Ω⟮x⟯ F ≤ n)
    (hR : ∀ i j, v (b j - b i) ^ (m - n : ℤ) ≤ R) : WeightedValuesLE v x b m φ
      (canonicalNorm v x n φ / v (finrank Ω⟮x⟯ F).factorial ^ n * R) :=
  hb.weightedValuesLE_of_size_le (hv := hv) hφ hm
    (fun V _ ↦ V.le_canonicalNorm hb.transcendental hφ) hR

end Curve
