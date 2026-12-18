import Lib.Polynomial.Homogeneous.Basic
import Lib.Elimination.Variety.Component
import Lib.Elimination.Tactic
import Lib.Theta.SiegelSpace.Reduction
import Lib.Theta.Identities.Level
import Lib.Theta.Transformation.ConstantBound
import Lib.Theta.Estimates.Size

/-!
# The cone of theta nulls

This file sets up the map from Siegel space to projective space given by theta constants. The degree
is `g = |ι|`. The theta nulls of level `M` of a period matrix `τ` are the values at `0` of the theta
functions with characteristics `c / M`, for `c ∈ (ℤ/M)^{2g}`. The nonzero multiples of these
vectors, as `τ` varies, form the cone `thetaNullCone`.

A level is called large if it is a multiple of `largeThetaLevel g = 6^(32 (2 + g)²)`. For
such levels the theta nulls immerse Siegel space, injectively modulo their stabiliser; the files
of `Lib.Theta.NullCone` that build on this one prove that. Here we bound this number by the
Ackermann function (`largeThetaLevel_le_ack`), and by a term of a `GrowthScale`, a sequence of
bounds in which passing to the next term allows taking a power. We also show that the theta nulls
are holomorphic in `τ` and compute their derivative by the heat equation (`thetaNullDeriv_apply`).
-/

open Complex
open scoped Real

noncomputable section

variable (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ)

/-- A level is called large in dimension `g` if it is a multiple of this number. The theta nulls
then immerse Siegel space, injectively modulo their stabiliser. The prime `3` makes the stabiliser
congruent to `1` modulo `3`; the power of two is what the proof of injectivity needs
(`mul_self_lt_of_largeThetaLevel_dvd`). -/
def largeThetaLevel (g : ℕ) : ℕ := 6 ^ (32 * (2 + g) ^ 2)

/-- The cone of theta nulls of level `M`: the nonzero multiples of the vectors of theta nulls, as
the period matrix ranges over Siegel space. -/
abbrev thetaNullCone : Set (ThetaChar ι M → ℂ) :=
  coneOver (fun τ : SiegelSpace ι => τ.thetaNull M) Set.univ

variable {ι M}

/-! ### Large levels -/

/-- A large level in dimension `g` is divisible by `2 ^ e` for every `e ≤ 32 (2 + g)²`. -/
theorem two_pow_dvd_of_largeThetaLevel_dvd {g : ℕ} (large : largeThetaLevel g ∣ M) {e : ℕ}
    (le : e ≤ 32 * (2 + g) ^ 2) : 2 ^ e ∣ M :=
  (pow_dvd_pow_of_dvd_of_le (by decide : 2 ∣ 6) le).trans large

theorem four_dvd_largeThetaLevel (g : ℕ) : 4 ∣ largeThetaLevel g :=
  two_pow_dvd_of_largeThetaLevel_dvd dvd_rfl (e := 2) (by lia)

instance (g : ℕ) : NeZero (largeThetaLevel g) := ⟨by simp [largeThetaLevel]⟩

/-- A level that is large in some dimension is large in every smaller dimension. -/
theorem largeThetaLevel_dvd_of_le {g g' : ℕ} (h : g ≤ g') :
    largeThetaLevel g ∣ largeThetaLevel g' :=
  pow_dvd_pow 6 (by gcongr)

section Large

variable {g : ℕ} (large : largeThetaLevel g ∣ M)
include large

/-- A level that is large in dimension `g` is at least `g`. -/
theorem le_of_largeThetaLevel_dvd [NeZero M] : g ≤ M :=
  (Nat.lt_of_pow_dvd_right (NeZero.ne M) le_rfl
    (two_pow_dvd_of_largeThetaLevel_dvd large (by lia))).le

theorem four_dvd_of_largeThetaLevel_dvd : 4 ∣ M := (four_dvd_largeThetaLevel g).trans large

theorem three_le_two_mul_of_largeThetaLevel_dvd [NeZero M] : 3 ≤ 2 * M := by
  grind [four_dvd_of_largeThetaLevel_dvd large, NeZero.ne M]

theorem even_of_largeThetaLevel_dvd : Even M := by
  grind [four_dvd_of_largeThetaLevel_dvd large]

/-- At a level that is large in some dimension the theta nulls have no common zero. -/
theorem SiegelSpace.thetaNull_ne_zero [NeZero M] (τ : SiegelSpace ι) : τ.thetaNull M ≠ 0 :=
  τ.thetaNull_ne_zero_of_even (even_of_largeThetaLevel_dvd large)

end Large

/-! ### The size of the least large level -/

/-- Let `σ` be a scale on which a size may serve as an exponent one step later. If `g ≤ σ s`, the
least large level in dimension `g` is at most `σ (s + 9)`. -/
theorem largeThetaLevel_le_growthScale {σ : GrowthScale} (hσ : σ.Absorbs id) {s g : ℕ}
    (hg : g ≤ σ s) :
    largeThetaLevel g ≤ σ (s + 9) := by
  unfold largeThetaLevel
  small

namespace Siegel

/-- The least large level in dimension `g` is at most `ack 5 (g + 9)`. -/
theorem largeThetaLevel_le_ack (g : ℕ) : largeThetaLevel g ≤ ack 5 (g + 9) :=
  largeThetaLevel_le_growthScale Size.absorbs_id (lt_ack_right 5 g).le

end Siegel

/-- Let `σ` be a scale whose exponents absorb `ack 5`. If `g ≤ σ.dim s`, the least large level in
dimension `g` is at most `σ.dim (s + 6)`. -/
theorem GrowthScale.DimAbsorbs.largeThetaLevel_le {σ : GrowthScale} (hσ : σ.DimAbsorbs (ack 5))
    {s g : ℕ} (hg : g ≤ σ.dim s) : largeThetaLevel g ≤ σ.dim (s + 6) :=
  (Siegel.largeThetaLevel_le_ack g).trans (hσ (s + 5) _ (by small))

/-! ### The derivative of the theta nulls -/

namespace SiegelSpace

open MvPolynomial (X)

variable (τ : SiegelSpace ι)

variable (M) in
/-- The derivative at `τ` of the map from period matrices to their vectors of theta nulls of level
`M`. A tangent vector is a symmetric matrix, given by its entries indexed by unordered pairs. -/
def thetaNullDeriv : (Sym2 ι → ℂ) →L[ℂ] (ThetaChar ι M → ℂ) :=
  fderiv ℂ (fun s ↦ (coord.invFun s).thetaNull M) τ.coord

variable [NeZero M]

/-- The theta nulls are holomorphic functions of the entries of the period matrix. -/
theorem analyticAt_thetaNull : AnalyticAt ℂ (fun s => (coord.invFun s).thetaNull M) τ.coord := by
  refine analyticAt_pi_iff.2 fun c => ?_
  simpa only [weightedTheta_one, thetaNull] using τ.analyticAt_weightedTheta 1 c.toReal 0

/-- **The heat equation** for the theta nulls. The derivative of the theta null `c` in the direction
of a symmetric matrix `B` is `π i ∑ B_jk θ_jk`, where `θ_jk` is its series with the term of index
`u` multiplied by `u_j u_k`. -/
theorem thetaNullDeriv_apply (B : Sym2 ι → ℂ) (c : ThetaChar ι M) : τ.thetaNullDeriv M B c =
    π * I * ∑ j, ∑ k, B s(j, k) * τ.weightedTheta (X j * X k) c.toReal 0 :=
  (hasDerivAt_pi.1 (τ.analyticAt_thetaNull.differentiableAt.hasFDerivAt.hasLineDerivAt B) c).unique
    (by simpa [thetaNull, Finset.mul_sum] using τ.hasDerivAt_weightedTheta 1 c.toReal 0 B 0)

end SiegelSpace

end
