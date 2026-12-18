import Lib.Hermitian.SpecialPoint.Basic
import Lib.GradedDatum.Basic
import Lib.LinearAlgebra.Small.RationalMatrix

/-!
# The grading of a mixed Shimura datum

This file sets out the structure of the graded Lie algebra of a mixed Shimura datum. Here
`D : GradedShimuraDatum n` is a Lie algebra `P` on `ℤⁿ` with a rational element `w`, the grading
element, and `Pₖ` is the eigenspace of `ad w` for the eigenvalue `k` over a field `K` of
characteristic zero.

The element `w` is a grading in the sense of `Lib.Lie.Grading.Basic`, with degrees `0, 1, 2`. So
`P = P₀ ⊕ P₁ ⊕ P₂` (`eq_proj_add_proj_add_proj`), brackets add degrees, and `P₁ ⊕ P₂` is
an ideal in which `P₂` is central. The Hodge form of the base point (the Killing form twisted by the
Cartan involution) is positive definite on the orthogonal complement `𝔤` of `w` in `P₀`. Hence
`P` has no centre; as `P₁` is polarised, `P₂` is not zero unless `w` is; and `P₀ = 𝔤 ⊕ K w`. An
element acts on `P₂` as twice its coefficient of `w` (`lie_of_mem_gradedPiece_two`), so that this
coefficient can be read off the action. `Lib.GradedDatum.Structure` uses this to describe the
domain.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, ch. 2; Gao, Towards
the André-Oort conjecture for mixed Shimura varieties, 2017 (arXiv 1310.1302), Def. 2.1, §2.2, Prop.
2.6(2).
-/

open Matrix LieLattice

namespace GradedShimuraDatum

variable {n : ℕ} {k : ℤ} {D : GradedShimuraDatum n} {K : Type} [Field K] [CharZero K]
  {x x' : Fin n → K}

/-! ### The graded pieces -/

variable (D K) in
/-- Over every field of characteristic zero, `w` is a grading with degrees `0, 1, 2`. -/
theorem isGradingElement : D.IsGradingElement (D.gradingElement K) (.Icc 0 2) :=
  D.isGradingElement_w.comp (Rat.castHom K)

omit [CharZero K] in
theorem gradingElement_eq_zero (zero : D.w = 0) : D.gradingElement K = 0 :=
  funext fun i => by simp [gradingElement, zero]

omit [CharZero K] in
/-- If `x` has degree `k`, then `⁅x, w⁆ = -k x`. -/
theorem lie_gradingElement_of_mem (hx : x ∈ D.gradedPiece K k) :
    ⁅x, D.gradingElement K⁆ = -((k : K) • x) := by
  rw [← lie_skew, mem_degreePart.1 hx]

/-- Two elements commute if their degrees always add up to more than `2`. -/
theorem lie_eq_zero_of_two_lt {S T} (hx : x ∈ D.degrees (D.gradingElement K) S)
    (hx' : x' ∈ D.degrees (D.gradingElement K) T) (lt : ∀ i ∈ S, ∀ j ∈ T, 2 < i + j := by grind) :
    ⁅x, x'⁆ = 0 :=
  (D.isGradingElement K).lie_eq_zero hx hx'

/-- The graded pieces are defined over `ℚ`: each is the span over `K` of its rational points. -/
theorem gradedPiece_eq_piBaseChange : D.gradedPiece K k = (D.gradedPiece ℚ k).piBaseChange K :=
  (piBaseChange_degrees (h := D.w) K).symm

/-- The span over `K` of a rational subspace of `Pₖ` lies in `Pₖ` over `K`. -/
theorem piBaseChange_le_gradedPiece {u : Submodule ℚ (Fin n → ℚ)} (hu : u ≤ D.gradedPiece ℚ k) :
    u.piBaseChange K ≤ D.gradedPiece K k :=
  (Submodule.piBaseChange_mono hu).trans gradedPiece_eq_piBaseChange.ge

/-! ### The projections -/

/-- The projection of index `k` takes its values in `Pₖ`. -/
theorem proj_mulVec_mem (k : ℤ) (x : Fin n → K) : D.proj K k *ᵥ x ∈ D.gradedPiece K k :=
  (D.isGradingElement K).degreeProj_mulVec_mem k x

/-- The projections over `K` have the same matrices as those over `ℚ`. -/
theorem map_proj : (D.proj ℚ k).map ((↑) : ℚ → K) = D.proj K k :=
  D.isGradingElement_w.map_degreeProj (Rat.castHom K) k

/-- The projection onto `Pₖ` is idempotent. -/
theorem proj_mul_self (k : ℤ) : D.proj K k * D.proj K k = D.proj K k := ext_iff_mulVec.2 fun x => by
  simp [← mulVec_mulVec, degreeProj_mulVec (proj_mulVec_mem k x)]

omit [CharZero K] in
/-- A matrix that commutes with `ad w` commutes with the projection onto each `Pₖ`. -/
theorem commute_proj {M : Matrix (Fin n) (Fin n) K} (h : Commute M (D.ad K (D.gradingElement K)))
    (k : ℤ) : Commute M (D.proj K k) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute degreeProj_mem_adjoin h

omit [CharZero K] in
/-- For `x` of degree zero, `ad x` commutes with the projection onto each `Pₖ`. -/
theorem commute_ad_proj (hx : x ∈ D.gradedPiece K 0) (k : ℤ) : Commute (D.ad K x) (D.proj K k) :=
  commute_proj (D.commute_ad_of_lie_eq_zero (mem_degreePart_zero.1 hx)).symm k

variable (D K) in
/-- The projections are quadratic polynomials in `A = ad w`, by Lagrange interpolation at the
eigenvalues `0, 1, 2`. -/
theorem proj_eq : let A := D.ad K (D.gradingElement K)
    D.proj K 0 = 1 - A + (2⁻¹ : K) • (A ^ 2 - A) ∧ D.proj K 1 = A - (A ^ 2 - A) ∧
      D.proj K 2 = (2⁻¹ : K) • (A ^ 2 - A) := by
  -- Evaluate both sides of each equation at a vector `v` of degree `k`, where `A v = k v`.
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine (D.isGradingElement K).matrix_ext fun k ⟨_, _⟩ v hv => ?_
    simp only [degreeProj_mulVec hv, sq, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
      one_mulVec, ad_mulVec, mem_degreePart.1 hv, lie_smul]
    interval_cases k <;> simp only [Int.reduceEq, ↓reduceIte] <;> module

/-- Every vector is the sum of its components in `P₀`, `P₁` and `P₂`. -/
theorem eq_proj_add_proj_add_proj (x : Fin n → K) :
    x = D.proj K 0 *ᵥ x + D.proj K 1 *ᵥ x + D.proj K 2 *ᵥ x := by
  simp only [D.proj_eq K, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
  module

/-- A homomorphism of Lie algebras that vanishes on `w` factors through the projection onto `P₀`. -/
theorem mul_proj_zero_of_isHom {m : ℕ} {L : LieLattice m} {M : Matrix (Fin m) (Fin n) K}
    (hom : D.IsHom L M) (w_eq : M *ᵥ D.gradingElement K = 0) : M * D.proj K 0 = M := by
  -- It vanishes on the image of `ad w`, and `proj 0 - 1` is a multiple of `ad w`.
  have kills : M * D.ad K (D.gradingElement K) = 0 := by
    simpa [w_eq] using hom (D.gradingElement K)
  simp [D.proj_eq K, Matrix.mul_add, Matrix.mul_sub, sq, ← Matrix.mul_assoc, kills]

/-- For `x` of degree `i`, the component of degree `k` of `[x, x']` is the bracket of `x` with the
component of degree `k - i` of `x'`. -/
theorem proj_mulVec_lie_of_mem {i : ℤ} (hx : x ∈ D.gradedPiece K i) (k : ℤ) (x' : Fin n → K) :
    D.proj K k *ᵥ ⁅x, x'⁆ = ⁅x, D.proj K (k - i) *ᵥ x'⁆ := by
  simpa [degreeProj] using
    eigenProj_mulVec_lie (D.isGradingElement K).isDiagonalizable (mem_degreePart.1 hx) k x'

/-- The component of degree `k` of a bracket is the sum of the brackets of the components whose
degrees add up to `k`. -/
theorem proj_mulVec_lie (k : ℤ) (x x' : Fin n → K) : D.proj K k *ᵥ ⁅x, x'⁆ =
    ⁅D.proj K 0 *ᵥ x, D.proj K k *ᵥ x'⁆ + ⁅D.proj K 1 *ᵥ x, D.proj K (k - 1) *ᵥ x'⁆ +
      ⁅D.proj K 2 *ᵥ x, D.proj K (k - 2) *ᵥ x'⁆ := by
  conv_lhs => rw [eq_proj_add_proj_add_proj (D := D) x]
  simp only [add_lie, mulVec_add, proj_mulVec_lie_of_mem (proj_mulVec_mem _ x), sub_zero]

/-- There are no components of negative degree. -/
theorem proj_eq_zero (neg : k < 0 := by omega) : D.proj K k = 0 :=
  (D.isGradingElement K).matrix_ext fun j ⟨_, _⟩ v hv => by
    rw [degreeProj_mulVec hv, ite_eq_right (by omega), zero_mulVec]

/-- The projection onto `P₀` is a homomorphism of Lie algebras. -/
theorem isEndomorphism_proj_zero : D.IsEndomorphism (D.proj K 0) :=
  isHom_iff_mulVec.2 fun x x' => by simp [proj_mulVec_lie, proj_eq_zero]

/-! ### The unipotent radical -/

omit [CharZero K] in
/-- A vector of `P₁` and a vector of `P₂` add up to a vector of the radical. -/
theorem add_mem_radical (hx : x ∈ D.gradedPiece K 1) (hx' : x' ∈ D.gradedPiece K 2) :
    x + x' ∈ D.unipotentRadicalOf K :=
  add_mem (mem_degrees_of_subset hx) (mem_degrees_of_subset hx')

/-- `P₁ ⊕ P₂` is the kernel of the projection onto `P₀`. -/
theorem mem_unipotentRadicalOf_iff : x ∈ D.unipotentRadicalOf K ↔ D.proj K 0 *ᵥ x = 0 := by
  refine ⟨fun hx => degreeProj_mulVec_eq_zero hx (by simp), fun zero => ?_⟩
  rw [D.eq_proj_add_proj_add_proj x, zero, zero_add]
  exact add_mem_radical (proj_mulVec_mem 1 x) (proj_mulVec_mem 2 x)

/-- `P₁ ⊕ P₂` is an ideal. -/
theorem lie_mem_radical (hx : x ∈ D.unipotentRadicalOf K) (y : Fin n → K) :
    ⁅x, y⁆ ∈ D.unipotentRadicalOf K :=
  lie_mem_degrees hx ((D.isGradingElement K).mem_degrees y .rfl)

/-! ### The Killing form -/

/-- A vector and its component in `P₀` have the same Killing product with `w`. -/
theorem proj_mulVec_dotProduct_killing (x : Fin n → K) :
    D.proj K 0 *ᵥ x ⬝ᵥ D.killing K *ᵥ D.gradingElement K =
      x ⬝ᵥ D.killing K *ᵥ D.gradingElement K := by
  simp [D.proj_eq K, sq, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
    D.lie_dotProduct_killing, lie_self]

/-- Let `V ⊆ P₀` be normalised by the base point. A vector of `V` that is orthogonal to `V` and to
`w` for the Killing form is zero. Indeed the Cartan involution preserves `V`, and the Hodge form is
positive definite on the orthogonal complement of `w` in `P₀`. -/
theorem eq_zero_of_mem_killingPerp {V} (le : V ≤ D.gradedPiece ℝ 0) (stable : D.base ∈ V.normalizer)
    {x} (hx : x ∈ V) (perp : x ∈ D.killingPerp V)
    (orthogonal : x ⬝ᵥ D.killing ℝ *ᵥ D.gradingElement ℝ = 0) : x = 0 := by_contra fun ne => by
  have cartan : x + (2 : ℝ) • ⁅D.base, ⁅D.base, x⁆⁆ ∈ V :=
    add_mem hx (V.smul_mem _ (stable _ (stable x hx)))
  have zero : x ⬝ᵥ D.hodgeForm D.base *ᵥ x = 0 := by
    rw [D.dotProduct_hodgeForm_mulVec, D.killing_comm, mem_perp.1 perp _ cartan, neg_zero]
  exact (D.base_mem.hodgeForm_pos x (le hx) ne orthogonal).ne' zero

omit [CharZero K] in
variable (D) in
/-- The Lie algebra `P` has no centre: over a subfield `K` of `ℝ` the adjoint representation is
injective. -/
theorem ad_injective [Algebra K ℝ] : Function.Injective (D.ad K) := by
  -- A real central vector `y` lies in `P₀` and is orthogonal to all vectors for the Killing form.
  -- So the Hodge form vanishes at `y`, where it would be positive if `y ≠ 0`.
  refine (injective_iff_map_eq_zero (D.ad K)).2 fun x (zero : D.ad K x = 0) => ?_
  let y := algebraMap K ℝ ∘ x
  have central : D.ad ℝ y = 0 := by simp [y, ← D.map_ad, zero]
  have mem : y ∈ D.gradedPiece ℝ 0 :=
    mem_degreePart_zero.2 (lie_eq_zero_comm.1 (by simp [← ad_mulVec, central]))
  simpa [D.dotProduct_hodgeForm_mulVec, D.dotProduct_killing_mulVec_eq_trace, central,
    funext_iff, y] using D.base_mem.hodgeForm_pos y mem

/-- If the grading element is not zero, then neither is `P₂`. -/
theorem gradedPiece_two_ne_bot (ne : D.w ≠ 0) : D.gradedPiece K 2 ≠ ⊥ := fun zero => by
  -- Otherwise `P₁ = 0` too, as it is polarised. So `w` is central, but `P` has no centre.
  have two : D.gradedPiece ℝ 2 = ⊥ := by
    rw [gradedPiece_eq_piBaseChange, ← le_bot_iff, ← Submodule.piBaseChange_bot (K := ℚ),
      Submodule.piBaseChange_le_piBaseChange_iff] at zero ⊢
    exact zero
  obtain ⟨χ, pos⟩ := D.base_mem.exists_polarisation
  have one {v} (hv : v ∈ D.gradedPiece ℝ 1) : v = 0 := by
    have bracket : ⁅v, ⁅D.base, v⁆⁆ = 0 :=
      two.le (lie_mem_degrees (T := {1}) hv (lie_mem_degrees D.base_mem.mem hv))
    simpa [bracket, -mulVec_mulVec] using pos v hv
  have central : D.ad ℝ (D.gradingElement ℝ) = D.ad ℝ 0 := ext_iff_mulVec.2 fun x => by
    rw [D.eq_proj_add_proj_add_proj x, one (proj_mulVec_mem 1 x), two.le (proj_mulVec_mem 2 x)]
    simpa [-mulVec_mulVec] using mem_degreePart_zero.1 (proj_mulVec_mem 0 x)
  exact ne (by simpa [funext_iff] using D.ad_injective central)

/-! ### The coefficient of the grading element -/

variable (D) in
/-- The linear form `x ↦ B(x, w) / B(w, w)`, with `B` the Killing form, as a row vector. It gives
the coefficient of `w` in the decomposition `P = 𝔤 ⊕ K w ⊕ P₁ ⊕ P₂`, and is zero if `w = 0`. -/
noncomputable def gradingCoeff : Fin n → ℚ := (D.w ⬝ᵥ D.killing ℚ *ᵥ D.w)⁻¹ • D.killing ℚ *ᵥ D.w

/-- Over `K`, the coefficient of `w` in `x` is `B(x, w) / B(w, w)`, with `B` the Killing form. -/
theorem cast_gradingCoeff_dotProduct (x : Fin n → K) : (↑) ∘ D.gradingCoeff ⬝ᵥ x =
    x ⬝ᵥ D.killing K *ᵥ D.gradingElement K /
      D.gradingElement K ⬝ᵥ D.killing K *ᵥ D.gradingElement K := by
  have cast : D.killing K *ᵥ D.gradingElement K = (↑) ∘ (D.killing ℚ *ᵥ D.w) := by
    rw [ratCast_comp_mulVec, ← D.map_killing (Rat.castHom K)]
    rfl
  -- Write out the scalar products: the two sides are the same sum.
  simp [cast, gradingCoeff, dotProduct, div_eq_mul_inv, Finset.sum_mul, mul_assoc, mul_comm]

/-- A vector and its component in `P₀` have the same coefficient of `w`. -/
theorem gradingCoeff_dotProduct_proj (x : Fin n → K) :
    (↑) ∘ D.gradingCoeff ⬝ᵥ D.proj K 0 *ᵥ x = (↑) ∘ D.gradingCoeff ⬝ᵥ x := by
  rw [cast_gradingCoeff_dotProduct, proj_mulVec_dotProduct_killing, cast_gradingCoeff_dotProduct]

/-- The coefficient of `w` in a bracket is zero. -/
theorem gradingCoeff_dotProduct_ad (x x' : Fin n → K) :
    (↑) ∘ D.gradingCoeff ⬝ᵥ ⁅x, x'⁆ = 0 := by
  rw [← gradingCoeff_dotProduct_proj, isEndomorphism_proj_zero.mulVec_lie,
    cast_gradingCoeff_dotProduct, D.lie_dotProduct_killing,
    lie_gradingElement_of_mem (proj_mulVec_mem 0 x)]
  simp

/-- **The action on `P₂`.** An element `x` acts on `P₂` as a scalar: twice the coefficient
`gradingCoeff` of the grading element `w` in `x`. -/
theorem lie_of_mem_gradedPiece_two (x : Fin n → K) (hx' : x' ∈ D.gradedPiece K 2) :
    ⁅x, x'⁆ = (2 * ((↑) ∘ D.gradingCoeff ⬝ᵥ x)) • x' := by
  -- A rational vector that is orthogonal to `w` centralises `P₂`: its component in `P₀` does by
  -- assumption, and the others by degree.
  have rational : D.killingPerp (ℚ ∙ D.w) ≤ (D.gradedPiece ℚ 2).centralizer := by
    refine fun y hy => Submodule.mem_centralizer_iff'.2 fun s hs => ?_
    rw [D.eq_proj_add_proj_add_proj y, add_assoc, add_lie, lie_eq_zero_of_two_lt
      (add_mem_radical (proj_mulVec_mem 1 y) (proj_mulVec_mem 2 y)) hs, add_zero]
    refine D.ad_eq_zero _ (proj_mulVec_mem 0 y) ((proj_mulVec_dotProduct_killing y).trans ?_) s hs
    simpa [mem_perp_span, D.killing_comm y] using! hy
  -- The same holds over `K`, where the vectors orthogonal to `w` are spanned by the rational ones.
  have central {y} (orthogonal : y ⬝ᵥ D.killing K *ᵥ D.gradingElement K = 0) : ⁅y, x'⁆ = 0 := by
    refine lie_eq_zero_comm.1
      (lie_eq_zero_of_le_centralizer rational (gradedPiece_eq_piBaseChange.le hx') ?_)
    rw [← killingPerp_piBaseChange, Submodule.piBaseChange_span, Set.image_singleton]
    simpa [mem_perp_span, D.killing_comm y] using! orthogonal
  by_cases isotropic : D.gradingElement K ⬝ᵥ D.killing K *ᵥ D.gradingElement K = 0
  · -- Then `w` itself centralises `P₂`, which is zero.
    obtain rfl : x' = 0 := by simpa [mem_degreePart.1 hx'] using central isotropic
    simp
  -- Without its component along `w`, the vector `x` is orthogonal to `w`.
  have rest : ⁅x - ((↑) ∘ D.gradingCoeff ⬝ᵥ x) • D.gradingElement K, x'⁆ = 0 :=
    central (by simp [cast_gradingCoeff_dotProduct, isotropic])
  rw [sub_lie, smul_lie, mem_degreePart.1 hx'] at rest
  linear_combination (norm := module) rest

/-- If `w` is not zero, the coefficient of `w` in `x` can be read off the action of `x` on `P₂`. -/
theorem gradingCoeff_dotProduct_eq (ne : D.w ≠ 0) {t : K}
    (acts : ∀ s ∈ D.gradedPiece K 2, ⁅x, s⁆ = (2 * t) • s) : (↑) ∘ D.gradingCoeff ⬝ᵥ x = t := by
  obtain ⟨s, hs, s_ne⟩ := (D.gradedPiece K 2).ne_bot_iff.1 (gradedPiece_two_ne_bot ne)
  simpa [lie_of_mem_gradedPiece_two x hs, s_ne] using acts s hs

/-- A nonzero grading element has the coefficient one. -/
theorem gradingCoeff_dotProduct_w (ne : D.w ≠ 0) :
    (↑) ∘ D.gradingCoeff ⬝ᵥ D.gradingElement K = 1 :=
  gradingCoeff_dotProduct_eq ne fun s hs => by simp [mem_degreePart.1 hs]

/-- The coefficient of the grading element `w` in a pure point is zero, as it centralises `P₂`. -/
theorem gradingCoeff_dotProduct_of_isPurePoint {J} (hJ : D.IsPurePoint (D.gradingElement ℝ) J) :
    (↑) ∘ D.gradingCoeff ⬝ᵥ J = 0 := by
  by_cases zero : D.w = 0
  · simp [gradingCoeff, zero]
  · exact gradingCoeff_dotProduct_eq zero fun s hs => by simp [hJ.ad_eq_zero s hs]

/-! ### Sizes

Sizes bound dimensions and heights. They are measured on a growth scale `σ`, a fast increasing
sequence of bounds `σ s`. The hypothesis `σ.Absorbs id` says that a size at step `s` may serve as
a dimension at step `s + 1`. -/

/-- A datum of size at most `b` has size at most any `b' ≥ b`. -/
theorem SizeLE.mono {b b' : ℕ} (size : D.SizeLE b) (le : b ≤ b') : D.SizeLE b' :=
  ⟨size.toSizeLE.mono le, fun i => Size.smallPolyRoots_mono le subset_rfl (size.heightLE i)⟩

variable (D) in
/-- Every datum has a finite size: some integer bounds its dimension, its structure constants and
the heights of the coordinates of `w`. -/
theorem exists_sizeLE : ∃ b, D.SizeLE b := by
  obtain ⟨g, size⟩ := D.toLieLattice.exists_sizeLE
  obtain ⟨b, le⟩ := Finite.exists_le fun i => max (D.w i).num.natAbs (D.w i).den
  exact ⟨max g b, size.mono (le_max_left g b),
    fun i => Size.mem_smallPolyRoots_of_num_den_le (max_le_iff.mp (le_max_of_le_right (le i)))⟩

variable {σ : GrowthScale} {s : ℕ} (hσ : σ.Absorbs id) (size : D.SizeLE (σ s))
include hσ size

/-- If the datum and the coordinates of a rational vector `x` have size at most `σ s`, then the
entries of the matrix `ad x` have size at most `σ (s + 30)`. -/
theorem SizeLE.ratSizeLE_ad {x : Fin n → ℚ} (small : ∀ i, x i ∈ Size.smallPolyRoots (σ s) ∅) :
    (D.ad ℚ x).RatSizeLE (σ (s + 30)) := by
  simp only [LieLattice.ad_eq_sum]
  small [size.natAbs_le, size.dim_le]

/-- Let `σ 0, σ 1, …` be a rapidly increasing sequence of bounds (`GrowthScale`) whose terms serve
as exponents a step later (`σ.Absorbs id`). If `σ s` bounds the dimension, the structure constants
and the logarithmic heights of the coordinates of `w` (`SizeLE`), then `σ (s + 100)` bounds the
logarithmic heights of the entries of the projection onto `Pₖ`, for `k = 0, 1, 2`, in the sense of
`Matrix.RatSizeLE`. The `100` is a crude count of the steps needed to evaluate a quadratic
polynomial in `ad w`. -/
theorem SizeLE.ratSizeLE_proj (k : ℤ) (hk : k ∈ Set.Icc 0 2 := by simp) :
    (D.proj ℚ k).RatSizeLE (σ (s + 100)) := by
  -- Each projection is built from the small `1`, `1 / 2` and `ad w` by sums and products.
  have ad_small : (D.ad ℚ (D.gradingElement ℚ)).RatSizeLE (σ (s + 30)) :=
    size.ratSizeLE_ad hσ size.heightLE
  have half : (2⁻¹ : ℚ) ∈ Size.smallPolyRoots (σ (s + 30)) ∅ :=
    Size.mem_smallPolyRoots_of_num_den_le (by simpa using ⟨σ.one_le _, σ.two_le _⟩)
  obtain ⟨_, _⟩ := hk
  interval_cases k <;> simp only [D.proj_eq ℚ, sq] <;>
    small [size.dim_le, ratSizeLE_one (ι := Fin n) (σ := σ) (s := s)]

end GradedShimuraDatum
