import Lib.Projective.Cone.Proportional
import Lib.Valuation.AbsoluteValue.Basic
import Lib.Valuation.Congruence

/-!
# The size of a vector and reduction in projective space

This file expresses in homogeneous coordinates that two points of projective space over a valued
field `(K, v)` have the same reduction. The size of a vector (`maxValue`) is the largest value of
its entries. Two vectors `x`, `y` have the same reduction (`SameReduction`) if some multiple of `y`
differs from `x` by less than the size of `x`; no chart has to be chosen.

The relation is transitive (`SameReduction.trans_left`), it says that the `2 × 2` minors of the two
vectors are small (`sameReduction_iff_minor_lt`), and inertia does not change the reduction of a
point (`sameReduction_of_inertial`). It is used for plane cubics and theta embeddings at
places of good reduction (`Lib.Elliptic.Reduction`, `Lib.Theta.Height.GoodReduction`).
-/

/-! ### The largest value of the entries -/

section MaxValue

variable {K Γ₀ κ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Fintype κ]
  (v : Valuation K Γ₀)

/-- The size of a vector: the largest value of the valuation `v` on its entries, and `0` if there
is no entry. -/
def maxValue (x : κ → K) : Γ₀ := Finset.univ.sup fun c => v (x c)

theorem le_maxValue (x : κ → K) (c : κ) : v (x c) ≤ maxValue v x :=
  Finset.le_sup (f := fun c => v (x c)) (Finset.mem_univ c)

theorem exists_eq_maxValue [Nonempty κ] (x : κ → K) : ∃ c, v (x c) = maxValue v x := by
  obtain ⟨c, -, eq⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty fun c => v (x c)
  exact ⟨c, eq.symm⟩

theorem maxValue_smul (μ : K) (x : κ → K) : maxValue v (μ • x) = v μ * maxValue v x := by
  simpa [maxValue] using! (Finset.apply_sup_eq_sup_comp_of_linearOrder (v μ * ·) mul_right_mono
    (by simp [bot_eq_zero])).symm

variable {v} {x : κ → K}

theorem maxValue_le_iff {γ : Γ₀} : maxValue v x ≤ γ ↔ ∀ c, v (x c) ≤ γ := by
  simp [maxValue]

theorem maxValue_eq_of_forall_le {o : κ} (largest : ∀ c, v (x c) ≤ v (x o)) :
    maxValue v x = v (x o) :=
  (maxValue_le_iff.2 largest).antisymm (le_maxValue v x o)

@[simp] theorem maxValue_eq_zero_iff : maxValue v x = 0 ↔ x = 0 := by
  rw [← le_zero_iff, maxValue_le_iff]
  simp [funext_iff]

variable (v) in
theorem maxValue_pos (ne : x ≠ 0) : 0 < maxValue v x := by
  simpa [zero_lt_iff] using ne

end MaxValue

/-! ### Points with the same reduction -/

namespace Valuation

variable {K : Type} {Γ κ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Fintype κ]
  {v : Valuation K Γ} {x y z : κ → K} {j : κ}

/-- A nonzero entry `x j` is largest if and only if all ratios `x c / x j` are integral. -/
theorem eq_maxValue_iff (ne : x j ≠ 0) : v (x j) = maxValue v x ↔ ∀ c, v (x c / x j) ≤ 1 := by
  simp [div_le_one₀ (v.pos_iff.2 ne), le_antisymm_iff, le_maxValue, maxValue_le_iff]

variable (v x y) in
/-- The points of projective space with homogeneous coordinates `x` and `y` reduce to the same point
over the residue field: some multiple of `y` differs from `x` by less than the size of `x`. It fails
if `x` or `y` is zero, unless there are no coordinates. -/
def SameReduction : Prop := ∃ μ, ∀ c, v (μ * y c - x c) < maxValue v x

theorem sameReduction_refl (hx : x ≠ 0) : v.SameReduction x x :=
  ⟨1, by simp [maxValue_pos v hx]⟩

/-- Two vectors have the same reduction if some multiples of them have. -/
theorem SameReduction.of_smul {a b : K} (h : v.SameReduction (a • x) (b • y)) :
    v.SameReduction x y := by
  obtain ⟨μ, close⟩ := h
  refine ⟨a⁻¹ * μ * b, fun c ↦ lt_of_mul_lt_mul_left (a := v a) ?_ zero_le⟩
  have ne : a ≠ 0 := fun zero ↦ (close c).ne_zero (by simp [zero])
  simpa [maxValue_smul, ← map_mul, mul_sub, mul_assoc, ne] using close c

/-- If `y` differs from `x` by less than the size of `x`, the two vectors have the same size. -/
theorem maxValue_eq_of_sub_lt (close : ∀ c, v (y c - x c) < maxValue v x) :
    maxValue v y = maxValue v x := by
  have le : maxValue v y ≤ maxValue v x := maxValue_le_iff.2 fun c ↦ by
    simpa using v.map_add_le (close c).le (le_maxValue v x c)
  -- If `y` were smaller, all entries of `x = y - (y - x)` would be below the size of `x`.
  refine le.eq_of_not_lt fun lt ↦ ((Finset.sup_lt_iff lt.bot_lt).2 fun c _ ↦ ?_).false
  simpa using v.map_sub_lt ((le_maxValue v y c).trans_lt lt) (close c)

/-- If `x` and `y` have the same reduction and the entry `j` is largest in `x`, it is largest in
`y`. -/
theorem SameReduction.eq_maxValue (h : v.SameReduction x y) (hx : v (x j) = maxValue v x) :
    v (y j) = maxValue v y := by
  obtain ⟨μ, close⟩ := h
  have ne : μ ≠ 0 := fun zero ↦ by simpa [zero, hx] using close j
  have entry : v (μ * y j) = maxValue v x := (v.map_eq_of_sub_lt (hx ▸ close j)).trans hx
  have size : maxValue v (μ • y) = maxValue v x := maxValue_eq_of_sub_lt close
  simpa [maxValue_smul, ne] using entry.trans size.symm

/-- If `y` and `z` both have the same reduction as `x`, they have the same reduction. -/
theorem SameReduction.trans_left (hy : v.SameReduction x y) (hz : v.SameReduction x z) :
    v.SameReduction y z := by
  obtain ⟨⟨μ, hy⟩, ν, hz⟩ := And.intro hy hz
  have size : maxValue v (μ • y) = maxValue v x := maxValue_eq_of_sub_lt hy
  exact .of_smul (a := μ) (b := ν) ⟨1, fun c ↦ by simpa [size] using v.map_sub_lt (hz c) (hy c)⟩

variable [Nonempty κ]

/-- Two vectors have the same reduction if and only if each `2 × 2` minor has a value less than the
product of their sizes. -/
theorem sameReduction_iff_minor_lt :
    v.SameReduction x y ↔ ∀ c d, v (x c * y d - x d * y c) < maxValue v x * maxValue v y := by
  obtain ⟨j, hy⟩ := exists_eq_maxValue v y
  refine ⟨fun ⟨μ, close⟩ c d ↦ ?_, fun small ↦ ⟨x j / y j, fun c ↦ ?_⟩⟩
  · -- Subtracting `μ y` from `x` does not change the minors.
    have size : maxValue v (μ • y) = maxValue v x := maxValue_eq_of_sub_lt close
    have ne : y ≠ 0 := fun zero ↦ (close c).ne_zero (by simp [← size, zero])
    have term (c d) : v ((μ * y c - x c) * y d) < maxValue v x * maxValue v y := by
      grw [map_mul, le_maxValue v y]
      exact mul_lt_mul_of_pos_right (close c) (maxValue_pos v ne)
    simpa [sub_mul, mul_right_comm μ (y c)] using v.map_sub_lt (term d c) (term c d)
  · -- Divide the minor at `(j, c)` by the largest entry `y j`.
    have ne : y j ≠ 0 := fun zero ↦ by simpa [← hy, zero] using small j j
    simpa [← hy, div_mul_eq_mul_div, div_sub' ne, div_lt_iff₀, zero_lt_iff, ne, mul_comm (y j)]
      using small j c

/-- Inertia does not change the reduction of a point. Let the endomorphism `g` of `K` fix each
integer modulo the maximal ideal, and take `x ≠ 0` to a vector proportional to `y`. Then `x` and `y`
have the same reduction. -/
theorem sameReduction_of_inertial (g : K →+* K) (inertial : ∀ a, v a ≤ 1 → v (g a - a) < 1)
    (hx : x ≠ 0) (conj : Proportional y (g ∘ x)) : v.SameReduction x y := by
  -- Divide by a largest entry `x j`. The quotients are integers, so `g` fixes their residues.
  obtain ⟨μ, -, conj : g ∘ x = μ • y⟩ := conj
  obtain ⟨j, largest⟩ := exists_eq_maxValue v x
  have ne : x j ≠ 0 := v.pos_iff.1 ((maxValue_pos v hx).trans_eq largest.symm)
  have close (c) : v (g (x c / x j) - x c / x j) < 1 :=
    inertial _ ((eq_maxValue_iff ne).1 largest c)
  have same : v.SameReduction ((x j)⁻¹ • x) (g ∘ x) := by
    use (g (x j))⁻¹
    simpa [maxValue_smul, ← largest, ne, div_eq_inv_mul] using close
  exact .of_smul (conj ▸ same)

end Valuation
