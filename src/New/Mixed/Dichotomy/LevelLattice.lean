import New.Mixed.Dichotomy.InvariantMetric
import New.Mixed.Dichotomy.LevelCovers
import New.Mixed.ThetaModel.Effective
import New.Mixed.ThetaModel.DiscGrowth

/-!
# The lattice of a theta tower satisfies the hypotheses of the dichotomy

Step 15 of the overview (Dichotomy) holds on any quotient `Γ \ X` with a lattice that satisfies a
list of effective hypotheses (`LevelLattice.SizeLE`): the field of a point of small degree is
little ramified compared with its height, or the point has a Galois degeneration
(`LevelLattice.SizeLE.outsideFewPlaces_hasRatiosIn_inertiaField`). This file verifies these
hypotheses for a mixed Shimura variety, embedded in projective space by theta functions (a theta
tower `𝒯`); `DegenerationDescends` and `Main` use it. The lattice is the integral Lie algebra `P_ℤ`
of the datum, with the adjoint action of `Γ` (`levelLattice`).

Main result (`ConstantsLE.sizeLE_levelLattice`): the variety has equations, congruence covers of
level `2 ^ j` and a `Γ`-invariant metric on `P_ℤ` that is nearly a Hodge metric (`IsHodgeMetricAt`),
all effectively bounded in terms of the constants of `𝒯`. The covers come from `LevelCovers` and the
metric from `InvariantMetric`. A holomorphic disc far from the boundary has a `Γ`-translate that is
bounded on the disc of half the radius, and there the scaling in the metric makes its unipotent part
negligible (`ConstantsLE.exists_isLatticeMetric`). Bounds are terms of a growth scale
(`GrowthScale`): `σ t` bounds degrees and heights, and `σ.dim t ≤ σ t` bounds exponents. The index
`t` is no congruence level, and the offsets in `σ (t + c)` are not sharp.
-/

open Matrix Metric

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {σ : GrowthScale} {t : ℕ}

namespace ThetaTower

variable (𝒯) in
/-- The lattice on which monodromy and Galois action are compared. It imitates the homology of the
fibres of a universal abelian variety, whose reduction modulo `r` is the `r`-torsion. The lattice is
the integral Lie algebra `P_ℤ`, with the adjoint action `φ` of `Γ`. The admitted changes of basis
are the elements of `Γ`, so they respect the bracket. The relation `IsConjugateMod`
says that `τ ∈ Aut ℂ` carries `p` to `p'` compatibly with level `r` structures
(`IsConjugateAtLevel`). If the identity carries each `p` to `γ p` in this way, `γ` acts trivially on
`P_ℤ / r` (`map_eq_one`). All of `Γ` acts trivially modulo `4` on the sublattice `16 (ℤ w ⊕ 𝔢_ℤ) ⊕ 4
V_ℤ ⊕ W_ℤ`. -/
def levelLattice : 𝒯.uniformizedModel.LevelLattice M.Index where
  φ := (M.adjointRep ℤ).comp 𝒯.Γ.subtype
  frames := 𝒯.Γ.map (M.adjointRep ℤ).toHomUnits
  -- The sublattice is `16 D⁻¹ P_ℤ` for the dilation `D` by `4`. On `𝔢` and `V` the group is trivial
  -- modulo the level, which `4` divides.
  exists_sublattice := ⟨M.dilation 4, by simp [dilation, LieAlg.mk],
    fun γ ↦ have ⟨pure, level⟩ := map_γ_eq_one_and_map_g_eq_one γ.2 𝒯.pureTower.four_dvd
      exists_conj_dilation_modEq_one pure level⟩
  IsConjugateMod := 𝒯.IsConjugateAtLevel
  map_eq_one := map_adjointRep_eq_one_of_isConjugateAtLevel

/-- **A `Γ`-invariant metric on `P_ℤ` that is nearly a Hodge metric away from the boundary.** Let
`σ.dim t` bound the constants of `𝒯` (`ConstantsLE`). Then there are forms `H p` on `P_ℝ` with the
following properties (`IsLatticeMetric`), where `T = σ t` and `N = σ (t + 250)`.
* They are positive definite, continuous in `p` and `Γ`-invariant.
* Take a holomorphic disc on which each coordinate that is not zero at the centre is at least
  `exp (-T)` times every other. On its inner half they agree with a Hodge metric up to the factor
  `(1 + 1 / T) ^ 8`.
* At the centre `p` of such a disc there is a `γ ∈ Γ` with `|γ z|² / N ≤ H p (z) ≤ N |γ z|²` for all
  `z ∈ P_ℝ`. -/
theorem ConstantsLE.exists_isLatticeMetric (bounded : 𝒯.ConstantsLE (σ.dim t)) :
    ∃ H, 𝒯.levelLattice.IsLatticeMetric H (σ t) (σ (t + 250)) := by
  -- Take the invariant metric for a small `ε`, and the dilation `D` by `ε`.
  let ε := (σ (t + 195) : ℝ)⁻¹
  have pos : 0 < ε := inv_pos.2 (σ.cast_pos _)
  let D := M.dilation ε
  have scale : IsUnit D := isUnit_dilation pos.ne'
  have injective := mulVec_injective_of_isUnit scale
  let H (p : M.domain) := invariantMetric p.1 ε
  have invariant (g : 𝒯.Γ) (p : M.domain) : (H (g • p)).gramCols (M.adjointRep ℤ g) = H p :=
    gramCols_invariantMetric_smul_adjointRep g.1
  use H
  refine
    { continuous := continuous_invariantMetric.comp continuous_subtype_val
      posDef p := (posDef_gradedHodgeForm p.2).conjTranspose_mul_mul_same
        (mulVec_injective_of_isUnit (scale.mul p.1.isUnit_gauge))
      invariant
      disc f := fun ⟨hf, far⟩ ↦ ?_ }
  -- The disc has a small translate by some `a ∈ Γ`. Compare with the scaled graded form `Q` along
  -- it, pulled back by the matrix `A` of `a`.
  have holomorphic : M.IsHolomorphicMap ((↑) ∘ f) (ball 0 1) :=
    𝒯.isLocalEmbedding.isHolomorphicMap hf
  obtain ⟨a, ha, norm_le : ∀ u ∈ closedBall 0 2⁻¹, ‖a • (f u).1‖ ≤ σ (t + 155)⟩ :=
    bounded.exists_forall_norm_smul_le holomorphic far
  have pure := (holomorphic.smul a).pure
  have disc (u) := isHodgeMetricAt_gradedHodgeForm pure (z := u)
  lift a to 𝒯.Γ using ha
  let A := (M.adjointRep ℤ).toHomUnits a
  let Q (u) := Dᵀ * M.gradedHodgeForm (a • f u).1.y * D
  have unit : IsUnit (A.1.map ((↑) : ℤ → ℝ)) := A.isUnit.map (Int.castRingHom ℝ).mapMatrix
  have hodge (u hu) : IsHodgeMetricAt 8 _ (fun u ↦ (Q u).gramCols A.1) u :=
    ((disc u hu).changeBasis scale.mul_val_inv injective).changeBasis unit.mul_val_inv
      (mulVec_injective_of_isUnit unit)
  -- This form varies slowly by the Schwarz–Pick lemma.
  have slow (u) (hu : u ∈ closedBall 0 2⁻¹) : IsComparable ((1 + ‖u‖) ^ 8) (Q 0) (Q u) :=
    ((isComparable_gradedHodgeForm (pure.hodgeNormsComparable_exp hu)).mono
      (pow_mul _ 4 2).ge).transpose_mul_mul_of_injective injective
  -- It is near the metric, since the translate has small norm.
  have close (u) (hu : u ∈ closedBall 0 2⁻¹) :
      IsComparable ((1 + (σ t : ℝ)⁻¹) ^ 8) (H (a • f u)) (Q u) :=
    (isComparable_invariantMetric (bounded.datum.mono (by small)) (a • f u).2 (norm_le u hu) pos
      le_rfl).mono <| (le_self_pow₀ (by simp) (by simp)).trans' <| by
        grw [inv_anti₀ (σ.cast_pos t) (by small)]
  -- At the centre it is comparable with the standard form, and so is the metric.
  have graded : IsComparable (σ (t + 166) * σ (t + 195) ^ 4) (Q 0) 1 :=
    ((isComparable_gradedHodgeForm_one (bounded.datum.mono (by small)) (a • f 0).2
      (norm_le 0 (by simp))).transpose_mul_mul_of_injective injective).trans
      (isComparable_dilation (σ.one_le_cast _))
  have standard : IsComparable (σ (t + 250)) (H (a • f 0)) 1 := by
    refine ((close 0 (by simp)).trans graded).mono ?_
    grw [Nat.cast_inv_le_one]
    small
  -- Pull everything back by `A`, under which the metric is invariant.
  exact ⟨⟨_, _, hodge, fun u hu ↦ (slow u hu).of_gramCols_eq rfl,
    fun u hu ↦ (close u hu).of_gramCols_eq (invariant a _)⟩,
    A, ⟨a, a.2, rfl⟩, standard.of_gramCols_eq (invariant a _)⟩

/-- **The theta model satisfies the hypotheses of the dichotomy** (`LevelLattice.SizeLE`), with a
bound that is effective in the constants of `𝒯`. Precisely, let `σ t` bound these (`ConstantsLE`)
and put `e = σ (t + 50)`. Let `σ` absorb Ackermann's function `ack 9`: `x ≤ σ t` implies
`ack 9 x ≤ σ.dim (t + 1)`. The equations of the model use this, to fit many steps of a slower scale
into one step of `σ` (`New.Mixed.ThetaModel.Effective`). The bounds are as follows.
* The variety has equations of degree and logarithmic height at most `e`, and `P_ℤ` has rank at most
  `e`.
* In every scale `ρ` with `e ≤ ρ.dim s` there are invariant metrics on `P_ℤ` as in
  `exists_isLatticeMetric`, with `ρ` and `s` for `σ` and `t`. They bound the monodromy of families.
* There are covers of degree at most `(2 · 2 ^ j) ^ e` on which conjugate points are conjugate at
  level `2 ^ j` (`IsConjugateAtLevel`). They compare monodromy with the Galois action. -/
theorem ConstantsLE.sizeLE_levelLattice (hσ : σ.Absorbs (ack 9)) (bounded : 𝒯.ConstantsLE (σ t)) :
    𝒯.levelLattice.SizeLE (σ (t + 50)) where
  toHasEquationsOfSize := (bounded.hasEquationsOfSize hσ).mono (by small)
  rank_le := by
    small [(bounded.datum.mono (hσ.id_of_ack.le_dim_succ_of_le_size le_rfl)).card_index_le]
  exists_isLatticeMetric ρ s (le : σ (t + 50) ≤ ρ.dim s) :=
    (bounded.mono ((σ.mono le_self_add).trans le)).exists_isLatticeMetric
  hasLevelCovers := bounded.hasLevelCovers.mono (by small)

end PolarizedMixedDatum.ThetaTower

