import Lib.Curve.CanonicalNorm.Defs
import Lib.StableReduction.Models.Differential
import Lib.StableReduction.Models.Tree

/-!
# Absolute values at Gauss points and values at places

This file bounds a pluricanonical form at the Gauss points of a curve by its values at ordinary
points. Let `F` be a function field of one variable over an algebraically closed field `Ω` with an
absolute value `v`. For nonarchimedean `v`, a Gauss point is an extension of `v` to `F` with a
transcendental residue field extension. Fix a nonconstant `x ∈ F` and finitely many constants
`b i`. The weighted value of a form `φ (dx)ⁿ` at a place `Q` is `|φ(Q)|` times the `n`-th power of
the distance from `x(Q)` to the nearest `b i` (`WeightedValuesLE`).

A bound for the weighted values bounds the form at every Gauss point (`WeightedValuesLE.size_le`),
since the absolute value of a function there is that of its value at a general place. Conversely,
let `x` be tame (`IsTame`), and let the `b i` be distinct, at least two, and include the finite
branch values of `x` (`IsBranchSet`). Then the maximum principle bounds the weighted values of a
regular form in terms of its sizes at the finitely many *vertices*
(`IsBranchSet.weightedValuesLE_of_size_le`). These are the Gauss points over the discs about some
`b i` through some `b j`, the components of a model (`IsBranchSet.treeModel`). The basic properties
of the canonical norm rest on these facts.
-/

open FunctionField IntermediateField Module

namespace Curve

variable {Ω F : Type*} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
  [IsFunctionField Ω F] {v : AbsoluteValue Ω ℝ} {hv : IsNonarchimedean v} {x φ : F}
  {σ : Type*} {b : σ → Ω} {m n : ℕ} {A : ℝ} {Q : Place Ω F} {z : Ω}

/-! ### Gauss points and general places -/

/-- A nonzero form has a positive size at every Gauss point. -/
theorem ConstantReduction.size_pos (V : ConstantReduction (v.valuationSubring hv) F)
    (hx : diff Ω x ≠ 0) (ne : φ ≠ 0) : 0 < V.size x n φ := by
  simp [size, formNorm, pos_iff_ne_zero, ne,
    formRatio_ne_zero hx V.isSeparating_red_separatingLift.diff_ne_zero_of_red]

/-- **General places.** For a Gauss point `V` and a finite set `s` of functions there is a place `Q`
at which each `f ∈ s` is regular and `|f(Q)|` is the absolute value of `f` at `V`. -/
theorem ConstantReduction.exists_valuation_value_eq {W : ValuationSubring Ω}
    (V : ConstantReduction W F) {s : Set F} (finite : s.Finite) :
    ∃ Q : Place Ω F, ∀ f ∈ s, Q.1 f ≤ 1 ∧ W.valuation (Q.value f) = V.norm f := by
  -- Take a place above a general point of `V` on some model.
  obtain ⟨M, hV⟩ := V.exists_model_mem_components
  obtain ⟨P, general⟩ :=
    (finite.eventually_all.2 fun f _ ↦ M.eventually_valuation_value_eq hV f).exists
  obtain ⟨Q, hQ⟩ := M.exists_sp_eq_point ⟨V, P⟩
  exact ⟨Q, fun f hf ↦ general f hf Q hQ⟩

/-! ### Weighted values of forms -/

omit [IsAlgClosed Ω] [IsFunctionField Ω F] in
theorem WeightedValuesLE.mono {B : ℝ} (h : WeightedValuesLE v x b m φ A) (le : A ≤ B) :
    WeightedValuesLE v x b m φ B :=
  fun z off Q above ↦ (h z off Q above).imp fun _ ↦ le.trans'

omit [IsAlgClosed Ω] [IsFunctionField Ω F] in
/-- A bound for the weighted values holds with the weight taken at any `b i` nearest to `x(Q)`. -/
theorem WeightedValuesLE.le_of_nearest (h : WeightedValuesLE v x b m φ A) (off : z ∉ Set.range b)
    (above : Q ∈ fibre Ω x z) {i} (nearest : ∀ j, v (z - b i) ≤ v (z - b j)) :
    v (Q.value φ) * v (z - b i) ^ m ≤ A :=
  (h z off Q above).elim fun j le ↦ by grw [nearest j, le]

/-- Let `x` be nonconstant and the `b i` finitely many constants. For a Gauss point `V` and a form
`φ (dx)ⁿ` there is a place `Q` above a constant `z` other than the `b i` such that the size
`|φ| |dx|ⁿ` at `V` is at most `|φ(Q)| |z - b i|ⁿ` for all `i`. So values at places bound the
size. -/
theorem ConstantReduction.exists_place_size_le_weighted_value [Finite σ]
    (V : ConstantReduction (v.valuationSubring hv) F) (hx : Transcendental Ω x) (b : σ → Ω)
    (n : ℕ) (φ : F) :
    ∃ z ∉ Set.range b, ∃ Q ∈ fibre Ω x z,
      ∀ i, V.size x n φ ≤ v (Q.value φ) * v (z - b i) ^ n := by
  -- Take a place that is general for `φ`, `x` and the `y i = x - b i`.
  let W := v.valuationSubring hv
  let y (i) := x - algebraMap Ω F (b i)
  have y_ne (i) : y i ≠ 0 := sub_algebraMap_ne_zero_of_transcendental hx (b i)
  obtain ⟨Q, general⟩ := V.exists_valuation_value_eq (s := {φ, x} ∪ Set.range y) (Set.toFinite _)
  have above : Q ∈ fibre Ω x (Q.value x) := Q.mem_fibre_value Q.deg_eq_one (general x (by simp)).1
  have value_eq : W.valuation (Q.value φ) = V.norm φ := (general φ (by simp)).2
  have dist_eq (i) : W.valuation (Q.value x - b i) = V.norm (y i) := by
    simpa [y] using (general (y i) (by simp)).2
  refine ⟨Q.value x, fun ⟨i, eq⟩ ↦ y_ne i (by simpa [eq] using (dist_eq i).symm), Q, above,
    fun i ↦ ?_⟩
  have diff_le : V.formNorm (diff Ω x) ≤ V.norm (y i) := by
    simpa [y, diff_sub_algebraMap] using V.formNorm_diff_le (y i)
  -- In the value group, `|φ| |dx|ⁿ ≤ |φ| |y i|ⁿ` at `V`, and these are the values at `Q`.
  rw [← map_pow, ← map_mul, V.size_le_abs_iff]
  grw [diff_le, map_mul, map_pow, dist_eq, value_eq]

/-- A bound for the weighted values of `φ` with exponent `n` bounds `|φ| |dx|ⁿ` at every Gauss
point. -/
theorem WeightedValuesLE.size_le [Finite σ] (le : WeightedValuesLE v x b n φ A)
    (hx : Transcendental Ω x) (V : ConstantReduction (v.valuationSubring hv) F) :
    V.size x n φ ≤ A := by
  obtain ⟨z, off, Q, above, size_le⟩ := V.exists_place_size_le_weighted_value hx b n φ
  obtain ⟨i, le⟩ := le z off Q above
  exact (size_le i).trans le

namespace IsBranchSet

variable (hb : IsBranchSet x b) (hφ : φ ∈ pluricanonical Ω x n)
include hb hφ

/-- Let `φ (dx)ⁿ` be a regular form, and let `Q` lie above a constant `z` other than the `b i`.
Then `φ (x - c)ᵐ` is regular at `Q`, with the value `φ(Q) (z - c)ᵐ`. -/
theorem mem_fibre_mul_pow (off : z ∉ Set.range b) (above : Q ∈ fibre Ω x z) (c : Ω) (m : ℕ) :
    Q ∈ fibre Ω (φ * (x - algebraMap Ω F c) ^ m) (Q.value φ * (z - c) ^ m) :=
  mul_mem_fibre (Q.mem_fibre_value Q.deg_eq_one (hb.valuation_le_one_of_mem_fibre hφ off above))
    (pow_mem_fibre (by simpa [mem_fibre] using above) m)

variable [Finite σ] [IsTame Ω x] (hm : |(n - m : ℤ)| * finrank Ω⟮x⟯ F ≤ n)
include hm

/-- **The sizes at the vertices bound the weighted values.** Let `x` have degree `d` with `d! ≠ 0`
in `Ω` (`IsTame`). Let the constants `b i` be distinct, finitely many and at least two, and let them
include the finite branch values of `x` (`IsBranchSet`). Let `φ (dx)ⁿ` be a regular
form with `|φ| |dx|ⁿ ≤ N` at all vertices, the Gauss points over the discs about some `b i` through
some `b j`. Let the exponent `m` have `|n - m| d ≤ n`, so that `φ (x - b l)ᵐ` has poles only above
the other `b k`, and let `|b j - b i| ^ (m - n) ≤ R` for all `i ≠ j`. Then
`|φ(Q)| δᵐ ≤ N R / |d!| ^ n` at each place `Q` where `x` is finite and has the distance `δ > 0` from
the nearest `b l`. The factorial accounts for wild ramification. -/
theorem weightedValuesLE_of_size_le [Nontrivial σ] {N R : ℝ}
    (hN : ∀ V ∈ (hb.treeModel (v.valuationSubring hv)).components, V.size x n φ ≤ N)
    (hR : ∀ i j, v (b j - b i) ^ (m - n : ℤ) ≤ R) :
    WeightedValuesLE v x b m φ (N / v (finrank Ω⟮x⟯ F).factorial ^ n * R) := by
  -- Let `b l` be nearest at the point below `Q`. Then `φ yᵐ` has no pole above this point, so by
  -- the maximum principle its value is bounded at a vertex `V` through it.
  intro z off Q above
  let W := v.valuationSubring hv
  let M := hb.treeModel W
  obtain ⟨l, nearest⟩ := hb.exists_nearest W (Q.compositeRing _)
  set y := x - algebraMap Ω F (b l)
  have regular (P) (hP : M.sp P = M.sp Q) : φ * y ^ m ∈ P.ring :=
    hb.mul_sub_pow_mem_ring_of_notMem_fibre hφ hm fun k on ↦
      hb.eq_of_div_mem on (M.sp_subset_ring P (hP.ge (nearest k)))
  obtain ⟨V, hV, through, le⟩ := M.exists_valuation_value_le regular
  rw [fibre.value_eq (hb.mem_fibre_mul_pow hφ off above (b l) m)] at le
  -- The vertex lies over a disc of radius `|r|`, and there `|y| ≤ |r|` and `|d!| |r| ≤ |dx|`.
  obtain ⟨i, j, gauss⟩ := hb.mem_treeModel_components.1 hV
  let r := b j - b i
  set d := finrank Ω⟮x⟯ F
  have radius : V.norm y ≤ W.valuation r := gauss.norm_le_of_div_mem (through (nearest _))
  have wild : W.valuation d.factorial * W.valuation r ≤ V.formNorm (diff Ω x) :=
    gauss.factorial_mul_le_formNorm hb.transcendental.diff_ne_zero
  have bound : W.valuation (Q.value φ * (z - b l) ^ m) *
      (W.valuation d.factorial * W.valuation r) ^ n ≤
      V.norm φ * V.formNorm (diff Ω x) ^ n * W.valuation r ^ m := by
    grw [le, map_mul, map_pow, radius, wild, mul_right_comm]
  -- Read this in `ℝ` and divide.
  replace bound : v (Q.value φ) * v (z - b l) ^ m * (v d.factorial * v r) ^ n ≤
      V.size x n φ * v r ^ m := by
    simpa [ConstantReduction.size, ← NNReal.coe_le_coe, W] using
      (v.isEquiv_toValuation hv).valueGroupHom_strictMono.monotone bound
  have pos : 0 < v r := v.pos gauss.radius_ne_zero
  have tame : 0 < v d.factorial := v.pos (NeZero.ne _)
  have nonneg : 0 ≤ N := (V.size x n φ).2.trans (hN V hV)
  refine ⟨l, ?_⟩
  calc v (Q.value φ) * v (z - b l) ^ m
    _ ≤ V.size x n φ / v d.factorial ^ n * v r ^ (m - n : ℤ) := by
      rwa [zpow_natCast_sub_natCast₀ pos.ne', div_mul_div_comm, le_div_iff₀ (by positivity),
        ← mul_pow]
    _ ≤ N / v d.factorial ^ n * R := by grw [hN V hV, hR]

end IsBranchSet

end Curve
