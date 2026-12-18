import Lib.Elimination.Polynomial.Support
import Lib.Elimination.Tactic
import Lib.Growth.Ackermann
import Lib.Growth.Exponential
import Lib.Polynomial.Norm.Growth
import New.Vojta.TangentVectors.Main

/-!
# Short log tangent vectors at points on no small hypersurface

This file gives the short tangent theorem (step 9 of the overview; `TangentVectors.Main`) the
simpler forms that later steps use. Let `x ∈ F ^ ι`, `F` a number field of degree `d`. A *relation
of size `g` over `C`* is a polynomial vanishing at `x` that is an integer polynomial of degree at
most `g` and `ℓ¹`-norm at most `2 ^ g` in the variables and the elements of `C`
(`HasSmallRelation` asks for a nonzero one); `HasBoundedHeightRelation` instead bounds the degree
and the heights of the
coefficients in `F`. A *log tangent vector* `u` is tangent to the relations
(`relationTangentSpace`); at `(t, 1 - t)` it has `u₀ + u₁ = 0`. It is *short* of log length `L`
(`IsShort x L u`) if `ξ = u / x` has `|ξ l| ≤ exp L` at infinity and lies in `𝓞_𝔭 ^ ι + 𝔭⁻¹ (ord_𝔭
(x l))ₗ` at each prime. `HasShortFamily` asks that the quotients `ξ` be independent. The error terms
are `degreeDiscrError F b = (1 + log d) ^ b + log |D_F| / d` and
`logDegreeRootDiscr F = 8 (1 + log d) + log |D_F| / d`. The class
`WittVanishing.HasSmallInterpolants F`, which the last two results take, holds for every number
field. In both, the unit `h` of the heights of `x` must be far above the low heights and
`degreeDiscrError`.

* `hasShortFamily_of_not_hasSmallRelation` (for `Foliation`): if `j` coordinates have no small
  relation over the numbers of low height, there are `j` short log tangent vectors with independent
  quotients and total log length a small share of the height.
* `exists_isShort_det_ne_zero_of_not_hasSmallRelation` (for `Inequality.Projective` and
  `BigPairs.DimensionInduction`): the same when the `j` coordinates are parameters of the variety.
-/

open MvPolynomial NumberField IsDedekindDomain LogTangent Module Growth Size Fintype
open Subring (logHouseBall)

/-! ### Numbers of low height as constants

A point of large height looks like a point over a function field, whose constants are the numbers of
far smaller height. This section restates the short tangent theorem for relations over them. The
sizes are terms of growth scales `σ`, `ρ`, and `ρ.exp 2 t = 2 ^ ρ t`. Now `κ` is the index type of
the chosen coordinates `x ∘ j`, `e` is a tangent vector, `h` (the `J` of `Foliation`) is the unit of
heights of the point and `H ≪ h` bounds the heights of the constants. -/

namespace LogTangent

variable {F ι κ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype κ] {σ ρ : GrowthScale}
  {s t i : ℕ} {H h : ℝ} {x : ι → F}

/-- **Clearing denominators.** A relation of size `ρ i` over the numbers of height at most `H` has a
multiple of size `ρ (i + 2)` over the integers of logarithmic house at most `2 ^ ρ (i + 6) H`. So a
vector tangent to relations of the second kind is tangent to those of the first. Here `#ι ≤ ρ i` and
`H ≥ 1 + log d + log |D_F| / d`, for `d` the degree of `F`. -/
theorem relationTangentSpace_houseBall_le (few : card ι ≤ ρ i) (error : degreeDiscrError F 1 ≤ H) :
    relationTangentSpace (ρ (i + 2)) x
        (algebraMap (𝓞 F) F '' logHouseBall ⊤ (ρ.exp 2 (i + 6) * H)) ≤
      relationTangentSpace (ρ i) x (numbersOfHeightLE F H) := fun e he P small zero ↦ by
  -- The coefficients of `P` are low, so some multiple `c P` is small over the integers of low
  -- house.
  have one_le : 1 ≤ H := (one_le_degreeDiscrError ..).trans error
  have coeff_le (a) : absLogHeight₁ (P.coeff a) ≤ ρ.exp 2 (i + 4) * H :=
    absLogHeight₁_le_two_pow_mul_of_mem_smallPolyRoots
      (mem_smallPolyRoots_of_mem_smallPolyValues
        (coeff_mem_smallPolyValues small a)) one_le fun _ ↦ id
  have factor : (ρ i + 1) ^ card ι * 2 ^ ρ (i + 4) + 8 ≤ 2 ^ ρ (i + 6) := by small
  have house_le := calc (ρ i + 1) ^ card ι * (ρ.exp 2 (i + 4) * H) + logDegreeRootDiscr F
    _ ≤ ((ρ i + 1) ^ card ι * ρ.exp 2 (i + 4) + 8) * H := by
      linarith [logDegreeRootDiscr_le_mul_degreeDiscrError F one_pos]
    _ ≤ ρ.exp 2 (i + 6) * H := mul_le_mul_of_nonneg_right (mod_cast factor) (by linarith)
  obtain ⟨c, ne, size⟩ := exists_C_mul_mem_smallPolysOver (g := ρ (i + 2))
    (totalDegree_le_of_mem_smallPolysOver small) coeff_le (by small) house_le
  -- The vector `e` is tangent to `c P = 0`, hence to `P = 0`.
  have tangent : derivAlong x e (C c * P) = 0 := he _ size (by rw [map_mul, zero, mul_zero])
  simpa [derivAlong_mul, ne] using tangent

/-- A hypersurface of degree at most `ρ i` in at most `ρ i` variables, with coefficients of
height at most `H`, is a relation of size `ρ (i + 2)` over the numbers of height at most
`H`. -/
theorem hasSmallRelation_of_hasBoundedHeightRelation {y : κ → F} (few : card κ ≤ ρ i)
    (relation : HasBoundedHeightRelation (ρ i) H y) :
    HasSmallRelation (ρ (i + 2)) (numbersOfHeightLE F H) y := by
  obtain ⟨P, ne, degree_le, coeff_le, zero⟩ := relation
  exact ⟨P, mem_smallPolysOver_of_coeff (by small) degree_le
    fun m ↦ mem_smallPolyValues_of_mem (coeff_le m), ne, zero⟩

variable [WittVanishing.HasSmallInterpolants F]

/-- **Short log tangent vectors over the numbers of low height.** If the coordinates `x ∘ j` of a
point of large height have no small relation over these numbers, its tangent space has `#κ`
independent short vectors.
* Counts: `x` has at most `a` coordinates, of height at most `a h`, where `a > 0`.
* Sizes are terms of the growth scale `ρ` at levels `i ≤ r ≤ t`: of the relations kept, of the
  relation excluded, and of the thresholds. Here `#ι ≤ ρ i`, `ρ (i + 2) ≤ 2 ^ 2 ^ L` (`tower 2 L`)
  and `ρ r ≥ 2 ^ 2 ^ ((8 a ^ 2) ^ 20 (L + 1))`, which the short tangent theorem with `B = a ^ 2`
  asks of its degree bound.
* Heights: `degreeDiscrError F (ρ t) ≤ H ≤ h / 2 ^ ρ (t + 9)`, far below `h / 2 ^ ρ t`.

Let `x ∘ j` have no relation of size `ρ (r + 2)` over the numbers of height at most `h / 2 ^ ρ t`.
Then `#κ` short vectors `e` of total log length at most `h / a`, with independent `e / x`, are
tangent to the relations of size `ρ i` over the numbers of height at most `H`. -/
theorem hasShortFamily_of_not_hasSmallRelation {a r L : ℕ} (pos : 0 < a) (count : card ι ≤ a)
    (few : card ι ≤ ρ i) (size_le : ρ (i + 2) ≤ tower 2 L)
    (degree : tower 2 ((8 * a ^ 2) ^ 20 * (L + 1)) ≤ ρ r) (le_r : i ≤ r) (r_le : r ≤ t)
    (error : degreeDiscrError F (ρ t) ≤ H) (large : ρ.exp 2 (t + 9) * H ≤ h)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ a * h) (j : κ ↪ ι)
    (generic : ¬ HasSmallRelation (ρ (r + 2)) (numbersOfHeightLE F (h / ρ.exp 2 t)) (x ∘ j)) :
    HasShortFamily κ x (relationTangentSpace (ρ i) x (numbersOfHeightLE F H)) (h / a) := by
  -- The short tangent theorem gives a relation, which `generic` excludes, or the short family.
  -- It is enough to keep the relations over the integers of logarithmic house `Λ`.
  have error_le {b} (hb : b ≤ ρ t) : degreeDiscrError F b ≤ H :=
    (degreeDiscrError_mono F hb).trans error
  have H_nonneg : 0 ≤ H := by linarith [one_le_degreeDiscrError F (ρ t)]
  have h_nonneg : 0 ≤ h := large.trans' (by positivity)
  let Λ := ρ.exp 2 (i + 6) * H
  have tangent : relationTangentSpace (ρ (i + 2)) x (algebraMap _ F '' logHouseBall ⊤ Λ) ≤
      relationTangentSpace (ρ i) x (numbersOfHeightLE F H) :=
    relationTangentSpace_houseBall_le few (error_le (ρ.one_le t))
  -- Apply the short tangent theorem with `B = a ^ 2`, the length `J = h / a`, the degree bound
  -- `ρ r` and `R = y = 2 ^ ρ t`. It asks that `y ^ ρ r (Λ + error) ≤ B J = a h`.
  let J := h / a
  have one_le : (1 : ℝ) ≤ a := mod_cast pos
  have mul_eq : a * h = (a ^ 2 : ℕ) * J := by simp [J, field]
  have factor : (2 ^ ρ t) ^ ρ r * (2 ^ ρ (i + 6) + 1) ≤ 2 ^ ρ (t + 9) := by small
  have threshold := calc ρ.exp 2 t ^ ρ r * (Λ + degreeDiscrError F (ρ r))
    _ ≤ ρ.exp 2 t ^ ρ r * (ρ.exp 2 (i + 6) + 1) * H := by
      grw [error_le (ρ.mono r_le), mul_assoc, add_one_mul]
    _ ≤ ρ.exp 2 (t + 9) * H := mul_le_mul_of_nonneg_right (mod_cast factor) H_nonneg
    _ ≤ (a ^ 2 : ℕ) * J := by grw [large, ← mul_eq, ← one_le, one_mul]
  have card_le : card ι ≤ a ^ 2 := count.trans (Nat.le_self_pow two_ne_zero a)
  have alternative : HasBoundedHeightRelation (ρ r) (J / ρ.exp 2 t) (x ∘ j) ∨ HasShortFamily κ x
      (relationTangentSpace (ρ (i + 2)) x (algebraMap _ F '' logHouseBall ⊤ Λ)) J :=
    hasBoundedHeightRelation_or_hasShortFamily (hΛ := by positivity) subset_rfl j card_le
      (height_le := by rwa [← mul_eq]) (g_pos := ρ.one_le _) (hg := size_le) (hκ := degree)
      (hR := (ρ.exp 2).two_le t) (hJ := threshold)
  obtain relation | family := alternative
  · -- A hypersurface of degree `ρ r` and height `J / y ≤ h / y` is a small relation.
    have share : J / ρ.exp 2 t ≤ h / ρ.exp 2 t :=
      div_le_div_of_nonneg_right (div_le_self h_nonneg one_le) (by positivity)
    have κ_le : card κ ≤ ρ r := by grw [card_le_of_embedding j, few, ρ.mono le_r]
    exact absurd (hasSmallRelation_of_hasBoundedHeightRelation κ_le
      (relation.mono le_rfl share)) generic
  · exact family.mono le_rfl tangent

/-- **Short vectors with an invertible matrix at the parameters.** Let `σ s ≤ σ.dim (s + 1)` for all
`s` (`Absorbs id`). Then `2 ^ σ n ≤ σ (n + 2)`, and `σ` bounds counts and sizes alike. Let
`t ≥ s + 32` and `(1 + log d) ^ σ t + log |D_F| / d ≤ H ≤ h / σ (t + 60)` for `d = [F : ℚ]`. Let `x`
have at most `σ s` coordinates, of height at most `σ s * h`. Let `x ∘ j` have no relation of size
`σ (s + 32)` over the numbers of height at most `h / σ t`. Let each `x l` be algebraic over `x ∘ j`
and the numbers of height at most `H`, by an equation of size `σ s` (`smallPolyRoots`); so the `x ∘
j` are parameters of the variety that the relations define. Then there are `#κ` vectors `u b`,
tangent to the relations of size `σ s` over these numbers, whose entries at the parameters form an
invertible matrix, and which are short of log lengths `ℓ b` (`IsShort`) with `∑ ℓ b ≤ h / σ s`.
Only the sum of the lengths is bounded; the short basis theorem (step 10) bounds each length. -/
theorem exists_isShort_det_ne_zero_of_not_hasSmallRelation [DecidableEq κ] (hσ : σ.Absorbs id)
    (count : card ι ≤ σ s) (le : s + 32 ≤ t) (error : degreeDiscrError F (σ t) ≤ H)
    (large : σ (t + 60) * H ≤ h) (height_le : ∀ l, absLogHeight₁ (x l) ≤ σ s * h) (j : κ ↪ ι)
    (generic : ¬ HasSmallRelation (σ (s + 32)) (numbersOfHeightLE F (h / σ t)) (x ∘ j))
    (root : ∀ l, x l ∈ smallPolyRoots (σ s) (numbersOfHeightLE F H ∪ .range (x ∘ j))) :
    ∃ (u : κ → ι → F) (ℓ : κ → ℝ),
      (∀ b, u b ∈ relationTangentSpace (σ s) x (numbersOfHeightLE F H)) ∧
      (Matrix.of fun b ↦ u b ∘ j).det ≠ 0 ∧ (∀ b, IsShort x (ℓ b) (u b)) ∧ ∑ b, ℓ b ≤ h / σ s := by
  -- The previous theorem gives a short family; it remains to see that its matrix is invertible.
  -- Take `a = σ s`; `i = s + 2`, the size at which the parameters determine a tangent vector;
  -- `L = σ (i + 2)`; and `r = s + 30`. An exponential costs two terms of `σ`.
  let i := s + 2
  let r := s + 30
  have H_nonneg : 0 ≤ H := by linarith [one_le_degreeDiscrError F (σ t)]
  have le_i : σ s ≤ σ i := σ.mono le_self_add
  have exponent_le : (8 * σ s ^ 2) ^ 20 * (σ (s + 4) + 1) ≤ σ (s + 26) := by small
  have degree : tower 2 ((8 * σ s ^ 2) ^ 20 * (σ (i + 2) + 1)) ≤ σ r := hσ.tower_le exponent_le 2
  have exp_le : σ.exp 2 (t + 9) ≤ σ (t + 60) :=
    calc 2 ^ σ (t + 9) ≤ σ (t + 11) := hσ.le_of_le_two_pow le_rfl
      _ ≤ _ := σ.mono (by omega)
  have lower : numbersOfHeightLE F (h / σ.exp 2 t) ⊆ numbersOfHeightLE F (h / σ t) := fun _ low ↦
    low.trans (div_le_div_of_nonneg_left (large.trans' (by positivity)) (σ.cast_pos t)
      (mod_cast (σ.exp 2).dim_le_size t))
  have no_relation : ¬ HasSmallRelation (σ (r + 2)) (numbersOfHeightLE F (h / σ.exp 2 t)) (x ∘ j) :=
    fun relation ↦ generic (relation.mono le_rfl lower)
  have exp_large : σ.exp 2 (t + 9) * H ≤ h := by grw [exp_le, large]
  let T := relationTangentSpace (σ i) x (numbersOfHeightLE F H)
  obtain ⟨u, ℓ, independent, mem, total⟩ : HasShortFamily κ x T (h / σ s) :=
    hasShortFamily_of_not_hasSmallRelation (σ.one_le s) count (few := count.trans le_i)
      (size_le := le_tower 2 _) degree (le_r := by omega) (r_le := by omega) error exp_large
      height_le j no_relation
  have tangent (b) : u b ∈ T := (mem b).1
  -- The parameters determine a tangent vector, so the entries of the `u b` there are independent.
  replace independent : LinearIndependent F u :=
    .of_comp (.mulRight F x⁻¹) (by simpa [div_eq_mul_inv] using! independent)
  have spanned : .span F (.range u) ≤ T := Submodule.span_le.2 (Set.range_subset_iff.2 tangent)
  have entries : LinearIndependent F (LinearMap.funLeft F F j ∘ u) :=
    independent.map_injOn _ ((injOn_funLeft_relationTangentSpace root).mono spanned)
  have det_ne : (Matrix.of fun b ↦ u b ∘ j).det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row entries)
  exact ⟨u, ℓ, fun b ↦ relationTangentSpace_anti le_i le_rfl (tangent b), det_ne,
    fun b ↦ (mem b).2, total⟩

end LogTangent
