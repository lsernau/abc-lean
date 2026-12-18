import Lib.Hermitian.BoundedDomain.Holomorphic
import Lib.LinearAlgebra.BaseChange.RealSpan
import Lib.MixedDomain.RationalSubalgebra

/-!
# The Hodge decomposition at a point of a mixed domain

This file computes the Hodge decomposition that a point of a mixed Shimura domain defines on the Lie
algebra `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W` of the mixed datum `M`. A point is a triple `p = (y, v, s)` with `y`
in the hermitian domain, `μ ∈ P_ℂ` is its Hodge cocharacter, and `ρ` is the action of `𝔢` on `V`.
The operator `ad μ` is diagonalisable with eigenvalues among `-1`, `0` and `1` (`Point.isShort`).
Its eigenspace for `-1` is the tangent space, which has explicit equations that depend only on `y`
(`Point.mem_tangent_μ_iff`), and the sum of the other two is the step `F⁰` of the Hodge filtration
(`Point.expAd_mem_filtrationZero_iff`). All three facts are read off one formula: up to the
translation by `(v, s)`, the operator `ad μ` preserves `𝔢`, `V` and `W` (`Point.μ_lie_expAd`). We
have `V_ℂ = V^{-1} ⊕ F⁰ V`, where `ρ(-i y)` is `-1/2` on the first summand (`fibreTangent y`) and
`1/2` on the second (`fibreTangent (-y)`). `Lib.MixedDomain.Graded` and the files on weakly special
subdomains build on these formulas.

Reference: Gao, *Towards the André-Oort conjecture for mixed Shimura varieties*, 2017 (arXiv
1310.1302), Def. 2.1(2), §4.
-/

open Matrix Complex Module Cocharacter
open HermitianDatum (hodgeCocharacter hodgeCocharacter_apply)

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {y o : Fin n → ℝ} {z : α ⊕ α → ℂ}

/-! ### The Hodge filtration of `V` -/

variable (M) in
/-- The eigenspace `V^{-1}` of `ρ(-i y)` in `V_ℂ` for `-1 / 2`. For `y` in the hermitian domain it
is the holomorphic tangent space of the abelian fibre over `y`, as `pMinus y` is that of the domain.
Its complex conjugate `fibreTangent (-y)`, the eigenspace for `1 / 2`, is then the step `F⁰ V` of
the Hodge filtration at `y`. -/
def fibreTangent (y : Fin n → ℝ) : Submodule ℂ (α ⊕ α → ℂ) :=
  End.eigenspace (M.rep ℂ (hodgeCocharacter y)).mulVecLin (-1 / 2)

theorem mem_fibreTangent_iff :
    z ∈ M.fibreTangent y ↔ M.rep ℂ (hodgeCocharacter y) *ᵥ z = (-1 / 2 : ℂ) • z :=
  End.mem_eigenspace_iff

theorem rep_hodgeCocharacter : M.rep ℂ (hodgeCocharacter y) = -I • (M.rep ℝ y).map ofReal := by
  rw [hodgeCocharacter_apply, map_smul]
  exact congrArg _ (M.map_rep y ofRealHom).symm

section Square

variable (square : M.rep ℝ y * M.rep ℝ y = (-1 / 4 : ℝ) • 1)
include square

/-- If `ρ(y)² = -1/4`, as for `± y` in the hermitian domain, `V^{-1}` consists of the vectors
`a + 2 i ρ(y) a` with `a` real. -/
theorem mem_fibreTangent_iff_re :
    z ∈ M.fibreTangent y ↔ im ∘ z = (2 : ℝ) • M.rep ℝ y *ᵥ re ∘ z := by
  -- Split the equation of `V^{-1}` into its two parts. The first one implies the second.
  have parts : z ∈ M.fibreTangent y ↔
      im ∘ z = (2 : ℝ) • M.rep ℝ y *ᵥ re ∘ z ∧ re ∘ z = (-2 : ℝ) • M.rep ℝ y *ᵥ im ∘ z := by
    simp [mem_fibreTangent_iff, rep_hodgeCocharacter, funext_iff, Complex.ext_iff, forall_and,
      mulVec, dotProduct]
    -- The equations of the entries differ only by the factors `2` and `-2`.
    grind
  refine parts.trans (and_iff_left_of_imp fun eq => ?_)
  norm_num [eq, mulVec_smul, square, smul_mulVec, smul_smul, -neg_smul]

/-- If `ρ(y)² = -1/4`, then `ρ(-i y)² = 1/4`. -/
theorem rep_hodgeCocharacter_mulVec_mulVec :
    M.rep ℂ (hodgeCocharacter y) *ᵥ M.rep ℂ (hodgeCocharacter y) *ᵥ z = (1 / 4 : ℂ) • z := by
  rw [mulVec_mulVec, rep_hodgeCocharacter, smul_mul_smul, ← map_ofReal_mul, square]
  simp [Matrix.map_smul, smul_mulVec, neg_mulVec]
  module

variable {Z : Fin n → ℂ} (hZ : Z ∈ M.pure.pMinus y) (l : α ⊕ α → ℂ)
include hZ

/-- If `ρ(y)² = -1/4` and `Z ∈ 𝔢_ℂ` has degree `-1` for `-i y`, then `ρ(Z)` maps `V_ℂ` into
`V^{-1}`. -/
theorem rep_mulVec_mem_fibreTangent : M.rep ℂ Z *ᵥ l ∈ M.fibreTangent y := by
  -- The operator `R` has the eigenvalues `± 1/2`, and `N` lowers them by one. So `R N = -N / 2`.
  let R := M.rep ℂ (hodgeCocharacter y)
  let N := M.rep ℂ Z
  have twice (l) : R *ᵥ R *ᵥ l = (1 / 4 : ℂ) • l := rep_hodgeCocharacter_mulVec_mulVec square
  have lowers (l) : R *ᵥ N *ᵥ l - N *ᵥ R *ᵥ l = -(N *ᵥ l) := by
    simp [R, N, ← sub_mulVec, ← rep_lie_eq_commutator, mem_tangent_iff.1 hZ, neg_mulVec]
  -- Multiply `R N - N R = -N` by `R` on either side, and add.
  have anticommute : 0 = -(R *ᵥ N *ᵥ l) + -(N *ᵥ R *ᵥ l) := by
    simpa only [mulVec_sub, mulVec_neg, mulVec_smul, twice, sub_add_sub_cancel, sub_self] using
      congr(R *ᵥ $(lowers l) + $(lowers (R *ᵥ l)))
  rw [mem_fibreTangent_iff]
  linear_combination (norm := module) (1 / 2 : ℂ) • (anticommute + lowers l)

/-- Under the same hypotheses `1/2 - ρ(-i y + Z)` maps `V_ℂ` into `V^{-1}`. -/
theorem half_sub_mem_fibreTangent :
    (1 / 2 : ℂ) • l - M.rep ℂ (hodgeCocharacter y + Z) *ᵥ l ∈ M.fibreTangent y := by
  -- This holds for `ρ(Z)`, and `R (1/2 - R) = -(1/2 - R) / 2` for `R = ρ(-i y)`, as `R² = 1/4`.
  rw [map_add, add_mulVec, ← sub_sub,
    Submodule.sub_mem_iff_left _ (rep_mulVec_mem_fibreTangent square hZ l), mem_fibreTangent_iff,
    mulVec_sub, mulVec_smul, rep_hodgeCocharacter_mulVec_mulVec square]
  module

end Square

/-- For `y` in the hermitian domain, a vector `z` of `V_ℂ` is congruent modulo `F⁰ V` to exactly one
real vector, namely `Re z - 2 ρ(y) Im z`. -/
theorem ofReal_sub_mem_fibreTangent_neg_iff (hy : y ∈ M.pure.domain) {v : α ⊕ α → ℝ} :
    ofReal ∘ v - z ∈ M.fibreTangent (-y) ↔ v = re ∘ z - (2 : ℝ) • M.rep ℝ y *ᵥ im ∘ z := by
  -- Multiplication by `i` exchanges the real and imaginary parts.
  have re_eq : re ∘ (I • (ofReal ∘ v - z)) = im ∘ z := by simp [funext_iff]
  have im_eq : im ∘ (I • (ofReal ∘ v - z)) = v - re ∘ z := by simp [funext_iff]
  rw [← Submodule.smul_mem_iff _ I_ne_zero,
    mem_fibreTangent_iff_re (by simpa using rep_mul_self_of_mem_domain hy), re_eq, im_eq]
  simp [neg_mulVec, sub_eq_iff_eq_add', ← sub_eq_add_neg]

/-- For two points `o` and `y` of the hermitian domain, `V^{-1}` at `o` meets `F⁰ V` at `y` only in
zero. -/
theorem disjoint_fibreTangent_neg (ho : o ∈ M.pure.domain) (hy : y ∈ M.pure.domain) :
    Disjoint (M.fibreTangent o) (M.fibreTangent (-y)) := by
  -- The sum of the Hodge forms is positive definite, so `ρ(o) + ρ(y)` is invertible.
  have posDef : ((2 : ℝ) • -J α ℝ * (M.rep ℝ o + M.rep ℝ y)).PosDef := by
    simpa only [mul_add, fibreHodgeForm] using
      (posDef_fibreHodgeForm ho).add (posDef_fibreHodgeForm hy)
  have unit : IsUnit ((M.rep ℝ o + M.rep ℝ y).map ofReal) :=
    (isUnit_of_mul_isUnit_right posDef.isUnit).map ofRealHom.mapMatrix
  -- It kills a common vector, on which `ρ(o)` is `-i / 2` and `ρ(y)` is `i / 2`.
  refine Submodule.disjoint_def.2 fun z at_o at_y => mulVec_injective_of_isUnit unit ?_
  rw [mem_fibreTangent_iff, rep_hodgeCocharacter] at at_o at_y
  simpa [Matrix.map_add, Matrix.map_neg, add_mulVec, neg_mulVec, smul_mulVec, ← smul_add,
    add_comm] using congr($at_y - $at_o)

/-! ### The grading defined by `μ` -/

namespace Point

variable {p : M.Point} {a : M.LieAlg ℂ}

/-- Up to the translation by `(v, s)`, the operator `ad μ` at `(y, v, s)` preserves the summands. It
is `0` on `w`, `-i ad y` on `𝔢`, `ρ(-i y) - 1/2` on `V` and `-1` on `W`. -/
theorem μ_lie_expAd : ⁅p.μ, M.expAd (ofReal ∘ p.v) p.s a⁆ = M.expAd (ofReal ∘ p.v) p.s
    (.mk 0 ⁅hodgeCocharacter p.y, a.x⁆
      (M.rep ℂ (hodgeCocharacter p.y) *ᵥ a.v - (1 / 2 : ℂ) • a.v) (-a.s)) := by
  rw [p.μ_eq_expAd, ← LieEquiv.map_lie, ← hodgeCocharacter_apply]
  congr 1
  ext1 <;> norm_num [neg_add_eq_sub]

variable (hp : p ∈ M.domain)
include hp

/-- The component in `V` of the Hodge cocharacter lies in `V^{-1}`. -/
theorem v_μ_mem_fibreTangent : p.μ.v ∈ M.fibreTangent p.y := by
  simpa [μ, hodgeCocharacter_apply, ofReal_comp_rep_mulVec, neg_mulVec, smul_mulVec] using
    half_sub_mem_fibreTangent (rep_mul_self_of_mem_domain hp) (zero_mem _) (ofReal ∘ p.v)

/-- **The Hodge grading is short.** At every point of the domain `(ad μ)³ = ad μ`, that is, `ad μ`
is diagonalisable with eigenvalues among `-1`, `0` and `1`. -/
theorem isShort : IsShort p.μ := fun b => by
  -- This holds on each summand. On `V` use `ρ(-i y)² = 1/4`.
  obtain ⟨a, rfl : M.expAd (ofReal ∘ p.v) p.s a = b⟩ := (M.expAd ..).surjective b
  simp only [μ_lie_expAd]
  refine congrArg _ (LieAlg.ext rfl (M.pure.isShort_hodgeCocharacter hp a.x) ?_ (neg_neg _))
  simp only [LieAlg.v_mk, mulVec_sub, mulVec_smul,
    rep_hodgeCocharacter_mulVec_mulVec (rep_mul_self_of_mem_domain hp)]
  module

/-- **The tangent space at a point** `(y, v, s)` of the domain. A vector of `P_ℂ` is tangent if and
only if its coefficient of `w` is zero, its component in `𝔢` lies in the eigenspace of `ad y` for
`-i`, and its component in `V` lies in `V^{-1}`. The component in `W` is arbitrary. -/
theorem mem_tangent_μ_iff :
    a ∈ tangent p.μ ↔ a.t = 0 ∧ a.x ∈ M.pure.pMinus p.y ∧ a.v ∈ M.fibreTangent p.y := by
  -- Write `a` as the translate of `b`, and read `[μ, a] = -a` on each component of `b`.
  obtain ⟨b, rfl : M.expAd (ofReal ∘ p.v) p.s b = a⟩ := (M.expAd ..).surjective a
  let μ₀ := hodgeCocharacter p.y
  have abelian : M.rep ℂ μ₀ *ᵥ b.v - (1 / 2 : ℂ) • b.v = -b.v ↔ b.v ∈ M.fibreTangent p.y := by
    rw [mem_fibreTangent_iff, sub_eq_iff_eq_add]
    exact Eq.congr_right (by module)
  calc _ ↔ LieAlg.mk 0 ⁅μ₀, b.x⁆ (M.rep ℂ μ₀ *ᵥ b.v - (1 / 2 : ℂ) • b.v) (-b.s) = -b := by
        rw [mem_tangent_iff, ← map_neg, μ_lie_expAd, EmbeddingLike.apply_eq_iff_eq]
    _ ↔ b.t = 0 ∧ b.x ∈ M.pure.pMinus p.y ∧ b.v ∈ M.fibreTangent p.y := by
        simp [LieAlg.ext_iff, mem_tangent_iff, ← abelian, μ₀]
    -- The translation changes `b.v` by a value of `ρ(b.x)`, which lies in `V^{-1}`.
    _ ↔ _ := by
        simp +contextual [Submodule.sub_mem_iff_left,
          rep_mulVec_mem_fibreTangent (rep_mul_self_of_mem_domain hp)]

/-- **The step `F⁰` at a point** `(y, v, s)` of the domain consists of the translates by `(v, s)` of
the vectors whose components in `𝔢` and `V` lie in `F⁰` at `y` and whose component in `W` is
zero. -/
theorem expAd_mem_filtrationZero_iff : M.expAd (ofReal ∘ p.v) p.s a ∈ filtrationZero p.μ ↔
    a.x ∈ M.pure.hodgeFiltration p.y ∧ a.v ∈ M.fibreTangent (-p.y) ∧ a.s = 0 := by
  -- Read the equation `A² = A` of `F⁰` on each summand. On `W` it says `a.s = -a.s`.
  rw [(isShort hp).mem_filtrationZero_iff, μ_lie_expAd, μ_lie_expAd, EmbeddingLike.apply_eq_iff_eq,
    (M.pure.isShort_hodgeCocharacter hp).mem_filtrationZero_iff, LieAlg.ext_iff]
  refine (and_iff_right rfl).trans (and_congr_right' (and_congr ?_ (by simp [self_eq_neg])))
  -- On `V` we have `A = R - 1/2` with `R² = 1/4`, so that `A² - A = 1 - 2 R`.
  simp only [LieAlg.v_mk, mem_fibreTangent_iff, map_neg, neg_mulVec,
    mulVec_sub, mulVec_smul, rep_hodgeCocharacter_mulVec_mulVec (rep_mul_self_of_mem_domain hp)]
  exact ⟨fun eq => by linear_combination (norm := module) (1 / 2 : ℂ) • eq,
    fun eq => by linear_combination (norm := module) (2 : ℂ) • eq⟩

end Point

end PolarizedMixedDatum
