import Lib.Automorphic.Jet.GradientPoles
import Lib.Elimination.Specialization.Reduction
import New.Shimura.SmallForms.Model.Size
import New.Shimura.SmallForms.Main

/-!
# Equations of a projective model from values at special points

This file passes from bounds for the values of automorphic forms to bounds for the equations of the
Shimura variety, by the known device of Cramer's rule. Let `X` be a hermitian symmetric domain, `y₀`
a special point, and let cusp forms `θ_i` be the coordinates of a projective model `P` of `Γ \ X`. A
*Hecke map* `w` is a rational automorphism of `X`, like `τ ↦ N τ` (of denominator `N`). Let the
values `(θ_i ∣ w)(y₀)` be algebraic, of degree and logarithmic height at most `2 ^ σ s`, for enough
`w` to determine a form (`HasSmallTestValues`); here `σ` is a fast growing sequence (`GrowthScale`).
*Small* means of degree and logarithmic height at most a fixed later term `σ (s + c)`; under the
hypothesis of the main result these values are small.

The model is *small* (`Model.IsSmall`) if moreover `σ s` bounds the datum, the index of `Γ` and the
weight and number of the `θ_i`, these span the cusp forms of their (large) weight, and étale charts
`θ_i ≠ 0` (`Model.WronskianChart`) cover it, where each such `θ_i` vanishes on the
boundary (`Model.IsAutomorphic`).

Main result (`Model.IsSmall.sizeLE_toQuasiProjectiveModel`): if `σ r ≤ σ.dim (r + 1)` for all `r`,
the cone over the image of a small model is a difference of zero sets of small polynomials.
Reason: a homogeneous `F` of small degree has `F(θ) = 0` if and only if `F(θ)` vanishes at all
`w y₀` with `w` of small denominator. This is a linear system for the coefficients of `F`, whose
entries are small by rigidity (`SmallForms.Main`), so its solutions are spanned by small ones. The
image has small degree, so relations of small degree cut out its closure. The file is used in
`Model.Existence`, `CanonicalTower` and `New.Period`.

Reference: step of Model.Existence: relations read off the values at special points (Cramer's rule),
routine.
-/

open Matrix MvPolynomial Size

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s t k : ℕ} {P : D.Model}

/-- A *small model* of weight `k`, with bound `σ s`. The coordinates `θ_i` span the cusp forms of
large weight `k`, and affine étale charts `θ_i ≠ 0` (`WronskianChart`) cover it (`IsAutomorphic`).
The term `σ s` bounds the datum with its special point `y₀`, the index of `Γ`, the weight and the
number of the `θ_i`. The values `θ_i(y₀)` and `(θ_i ∣ w)(y₀)`, for enough `w` of denominator at most
`σ s` that a cusp form vanishing at all `w y₀` is zero, are roots of nonzero integer polynomials of
degree and logarithmic height at most `2 ^ σ s` (`HasSmallTestValues`). If `σ.Absorbs id`, its
equations are then small (`sizeLE_toQuasiProjectiveModel`). It is an effective version of the
Baily–Borel embedding over `ℚ̄`, like the embedding of a modular curve by forms with algebraic
values at CM points. -/
structure Model.IsSmall (P : D.Model) (k : ℕ) (σ : GrowthScale) (s : ℕ) :
    Prop extends P.IsAutomorphic k, D.HasSmallTestValues P.Γ k P.θ σ s

namespace Model.IsSmall

variable (hP : P.IsSmall k σ s)
include hP

theorem mono (le : s ≤ t) : P.IsSmall k σ t :=
  { hP.toIsAutomorphic, hP.toHasSmallTestValues.mono le with }

/-- Let `σ` grow so fast that a term may serve as an exponent (`hσ`). Then the Zariski closure of
the cone over the image of `P` is cut out by the polynomials that vanish on it and have degree and
coefficients of size `σ (s + 4000)` (`smallPolys`). -/
theorem isCutOutBy_smallPolys (hσ : σ.Absorbs id) :
    (vanishingIdeal ℂ P.cone).IsCutOutBy (smallPolys (σ (s + 4000)) P.κ) := by
  -- The model is an immersion, and its values at test points are small numbers.
  have values (w) (hw : w ∈ D.autDenLE (σ (s + 920))) (i) :
      D.heckeValue k (P.θ · i) w ∈ smallPolyRoots (σ (s + 4000)) ∅ :=
    hP.heckeValue_mem_smallPolyRoots le_self_add hw (by small) i
  -- Cramer's rule costs `8` steps, so it starts from the level `s + 3992`.
  have card : Fintype.card P.κ ≤ σ.dim (s + 3992) := by small [hP.card_le]
  have degree : σ (s + 216) ≤ σ (s + 3992) := by small
  exact hP.isCutOutBy_smallPolysOver hP.dimAbsorbs hP.index_le hP.weight_le
    hP.mem_automorphicForms values
    card degree P.isImmersed_cone

/-- **Small values give small equations.** The image of a small model is given by equations
and inequations whose degrees, and the degrees and logarithmic heights of whose coefficients, are
at most `σ (s + 4020)`. The hypothesis `hσ` says that `σ r ≤ σ.dim (r + 1)` for all `r`. -/
theorem sizeLE_toQuasiProjectiveModel (hσ : σ.Absorbs id) :
    P.toQuasiProjectiveModel.SizeLE (σ (s + 4020)) := by
  -- Let `v` solve the small equations, and be nonzero where the vector `c θ(y)` of the cone is.
  refine QuasiProjectiveModel.sizeLE_of_forall_ne_zero (by small [hP.card_le]) ?_
  rintro _ ⟨y, hy, above⟩ v off equations
  -- The polynomials that cut out the closure of the cone are small, so `v` lies in this closure.
  have size (G) (small : G ∈ smallPolys (σ (s + 4000)) P.κ) : G.AlgebraicSizeLE (σ (s + 4020)) :=
    algebraicSizeLE_of_mem_smallPolysOver hσ small
  have closure : v ∈ zeroLocus ℂ (vanishingIdeal ℂ P.cone) :=
    hP.isCutOutBy_smallPolys hσ v fun G mem small => equations G ⟨mem, size G small⟩
  -- It also lies in a chart `J` at `y`, in which the cone is closed.
  obtain ⟨J, ne⟩ := hP.exists_wronskianChart y hy
  exact hP.mem_cone J (off _ (above.apply_ne_zero ne)) closure

/-- If a term of `σ` may serve as an exponent one step later (`σ.Absorbs id`), all data of a small
model have size `σ (s + 4030)`. -/
theorem sizeLE_model (hσ : σ.Absorbs id) : P.SizeLE (σ (s + 4030)) :=
  P.sizeLE_of_mem_automorphicForms hP.mem_automorphicForms (.mono { hP with } (by small))
    (by small [hP.weight_le]) (hP.sizeLE_toQuasiProjectiveModel hσ)

end Model.IsSmall

end HermitianDatum
