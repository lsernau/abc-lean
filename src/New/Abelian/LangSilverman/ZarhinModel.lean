import Lib.Theta.Height.Canonical
import Lib.Abelian.Height.NeronTate
import New.Abelian.LangSilverman.ComplexTorus
import Lib.Height.Regulator
import New.Abelian.FaltingsHeight.ZarhinHeight

/-!
# From the abelian variety to a principally polarised torus

This file carries the two theorems of `ComplexTorus` from principally polarised tori to all abelian
varieties, by Zarhin's trick; `Main` and `SmallPoints` read it. Let `A` be an abelian variety over a
number field `K` and `c` a projective embedding with canonical height `ĥ`, given by
theta functions on `A(ℂ)` (`c.toMorphism.theta`). The *Zarhin model* `W = (A^∨)⁴ × A⁴`,
built in `Lib.Abelian.Galois.Zarhin`, is principally polarised. Let `h` be the height of its theta
nulls of level four, and let `C` denote polynomials in `[K : ℚ]` that depend on `dim A` only; in
Lean they are terms `σ r` of a scale (`hasDefinitionFieldOfSmallDegree`). If rational points with `ĥ
≤ t`
*generate* `A ≠ 0` (the division points of their module over `End A` are Zariski dense), then
`h + 1 ≤ C t` (`heightDiffBound_le_of_generates`). If `C t < 1`, one integer `1 ≤ n ≤ C` kills all
points with `ĥ ≤ t` (`exists_nsmul_eq_zero_of_canonicalHeight_le`). `ComplexTorus` has the same two
results for `W`.

A point `P` is given by a logarithm `x ∈ ℝ^{2 dim A}`, in the basis of periods
(`exp x = P`), and `ZarhinModel.incl` is the matrix of the inclusion `A → W`. It preserves
canonical heights, by Néron's decomposition of `ĥ` into the canonical local heights of `W`
(`Embedding.hasDegree_canonicalHeight`, in `Lib.Abelian.Height.NeronTate`). The torus `W` is defined
over `K(A[2 N²])`, the fixed field of `modelGroup`, where the theta level `N`
(`zarhinLevel`) depends on `dim A` only.
-/

open Matrix NumberField Module ComplexTorus ProfiniteInt SiegelSpace AlgebraicNumbers

noncomputable section

namespace AbelianVariety

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K] {A : AbelianVariety K}
  {m : ℕ} {c : Embedding A m} {σ : GrowthScale} {s : ℕ} {S : Set (RationalPoint A)} {t : ℝ}

namespace Embedding

variable (c)

/-! ### The Zarhin model, its points and their heights -/

/-- Let `P` be a rational point of canonical height at most `t`, with logarithm `x` (`lift`). Its
image `incl x` in the Zarhin model `W = (A^∨)⁴ × A⁴` has height at most `t` and is fixed by
`modelGroup`, the automorphisms of `ℂ` over `K(A[2 N²])` for the theta level `N = zarhinLevel`. -/
theorem incl_mem_pointsOfHeightLE {x} {P : RationalPoint A}
    (lift : expRealCoord x = P.toComplex) (le : c.canonicalHeight P ≤ t) :
    c.toMorphism.zarhinModel.incl.map (↑) *ᵥ x ∈
      c.toMorphism.zarhinModel.periodMatrix.pointsOfHeightLE A.modelGroup t :=
  -- The point is defined over `K(A[2 N²])`, as `32 ∣ 2 N²`, and `A → W` preserves heights.
  ⟨c.incl_mem_fixedBy (thirtyTwo_dvd_two_mul_sq (four_dvd_largeThetaLevel _)) lift,
    (c.hasDegree_canonicalHeight lift).upper.trans_le le⟩

/-- Let the module over `End A` spanned by rational points of canonical height at most `t` be
Zariski dense up to a multiple (`Generates`). Then no nonzero endomorphism of the Zarhin model
`W = (A^∨)⁴ × A⁴` kills the module over `End W` spanned by the points of height at most `t` that are
defined over `K(A[2 N²])`, the fixed field of `modelGroup`. This property (`IsGeneratedBy`) is the
form of generation that the inequality for tori in `ComplexTorus` assumes. -/
theorem isGeneratedBy_pointsOfHeightLE (generates : Generates S)
    (small : ∀ P ∈ S, c.canonicalHeight P ≤ t) :
    c.toMorphism.zarhinModel.periodMatrix.IsGeneratedBy
    (c.toMorphism.zarhinModel.periodMatrix.pointsOfHeightLE A.modelGroup t) := by
  -- If `a` kills this module, then the homomorphisms `a ψ` from `A` to `W` kill that of `S`, so
  -- they vanish. For `ψ φ x` is the image of `incl x` under the endomorphism `ψ φ proj` of `W`,
  -- with `proj` the projection from `W` to `A`.
  intro a ha kills
  set Z := c.toMorphism.zarhinModel
  refine Z.eq_zero_of_forall_mul_eq_zero fun ψ hψ => ?_
  refine c.eq_zero_of_generates
    (IsComplexTorusHom.mul ha hψ) generates fun φ hφ P hP x _ lift _ => ?_
  have killed : Z.incl.map (↑) *ᵥ x ∈ (a * (ψ * φ * Z.proj)).torusKer :=
    kills _ ((hψ.mul hφ).mul Z.isComplexTorusHom_proj)
      (c.incl_mem_pointsOfHeightLE lift (small P hP))
  simpa only [← Matrix.mul_assoc, mem_torusKer_mul, Z.proj_mulVec_incl_mulVec] using killed

/-! ### Consequences of the inequality for tori

The induction in `ComplexTorus`, for the dimension `8 dim A`, needs an index
`r ≥ s + 300 (8 dim A + 1)`; the round bound `s + 6000 (dim A + 1)` covers this. -/

variable (model : c.toMorphism.zarhinModel.periodMatrix.HasDefinitionFieldOfSmallDegree
    A.modelGroup σ s)
  {r : ℕ} (hr : s + 6000 * (A.dim + 1) ≤ r)
include model hr

/-- **The Lang–Silverman inequality for the Zarhin model** `W = (A^∨)⁴ × A⁴`. If rational points of
canonical height at most `t` generate `A ≠ 0`, then the theta height of `W` is at most the constant
`σ (r + 10)` times `t`. The height `h` of the theta nulls of level four enters through
`heightDiffBound = 4 ^ (dim W + 1) (h + 1)`. This number bounds the difference of naive and
canonical heights on `W`, and `Main` uses it in place of `h`. -/
theorem heightDiffBound_le_of_generates [NeZero A.dim] (generates : Generates S) (nonneg : 0 ≤ t)
    (small : ∀ P ∈ S, c.canonicalHeight P ≤ t) :
    c.toMorphism.zarhinModel.periodMatrix.heightDiffBound ≤ σ (r + 10) * t := by
  set Z := c.toMorphism.zarhinModel
  have core : absLogHeight (Z.periodMatrix.thetaNull 4) + 1 ≤ σ (r + 5) * t :=
    model.absLogHeight_thetaNull_le_of_isGeneratedBy nonneg Z.isReduced (by simp; lia)
      (c.isGeneratedBy_pointsOfHeightLE generates small)
  grw [heightDiffBound, core, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by small [model.card_le_dim]) nonneg

/-- Let the Zarhin model be defined over a field of degree at most `σ s` (`model`), and let
`r ≥ s + 6000 (dim A + 1)`, a crude bound for the steps of the scale `σ` that the proof needs
(`hr`). If `t ≥ 0` and `σ r · t < 1`, one integer `1 ≤ n ≤ σ r` kills all rational points of
canonical height at most `t`. -/
theorem exists_nsmul_eq_zero_of_canonicalHeight_le (nonneg : 0 ≤ t) (small : σ r * t < 1) :
    ∃ n ∈ Set.Icc 1 (σ r), ∀ P, c.canonicalHeight P ≤ t → n • P = 0 := by
  obtain ⟨n, hn, kills⟩ :=
    model.exists_nsmul_mem_of_lt_one nonneg c.toMorphism.zarhinModel.isReduced (by simp; lia) small
  refine ⟨n, hn, fun P le => ?_⟩
  -- The image in `W` of the multiple `n x` of a lift is a period, so `n x` lifts zero.
  obtain ⟨x, lift⟩ := expRealCoord_surjective P.toComplex
  have zero : expRealCoord (n • x) = expRealCoord 0 := by
    rw [← c.toMorphism.zarhinModel.incl_sub_mem_iff, mulVec_smul, mulVec_zero, sub_zero]
    exact kills _ (c.incl_mem_pointsOfHeightLE lift le)
  rw [map_zero, map_nsmul, lift, ← map_nsmul] at zero
  exact (map_eq_zero_iff _ (AbelianVariety.pointsMap_injective (RingHom.injective _) _)).1 zero

end Embedding

end AbelianVariety

end

