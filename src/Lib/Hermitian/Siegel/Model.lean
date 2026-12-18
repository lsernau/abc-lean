import Lib.Elimination.Ideal.ProjectiveNullstellensatz
import Lib.Hermitian.Siegel.Holomorphic
import Lib.Hermitian.Siegel.Reduction
import Lib.Automorphic.Series.Poincare
import Lib.Hermitian.Model.Basic
import Lib.Theta.Height.Canonical
import Lib.Abelian.Torus.Rosati
import Lib.Theta.Estimates.Size
import Lib.Theta.NullCone.ModularFamily
import Lib.Theta.NullCone.Injective

/-!
# The theta-null model of Siegel space

This file embeds a quotient of Siegel space of genus `g = |ι|` in projective space by theta
constants. The *theta nulls* of level `M` are the values at `0` of the theta functions with
characteristics `c / M`; the level is *large* if `largeThetaLevel g` divides it. A *model*
(`HermitianDatum.Model`) is a projective embedding of an arithmetic quotient `Γ \ X` by holomorphic
functions of polynomial growth, with locally closed image.

For a large level the theta nulls give a model of the hermitian domain of `𝔰𝔭(ℤ)` (`Siegel.model`).
Here `Γ` is the image of the stabiliser `thetaNullStabilizer` of the theta nulls, and products of
theta nulls that are cusp forms cut out the boundary (`isBoundary_cuspSupports`). Each property is
carried over from Siegel space by the period matrix of a point of the domain.
`Lib.Hermitian.Siegel.Tower` adds the Galois action.

Reference: Igusa, Theta Functions, 1972, Chapter V; Mumford, On the equations defining abelian
varieties II, 1967, §6.
-/

open Matrix MvPolynomial HermitianDatum NumberField

noncomputable section

namespace Siegel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

/-! ### Theta constants on the domain -/

/-- On the domain of `𝔰𝔭_{2g}` each theta constant is holomorphic and bounded by a constant times
`(1 + ‖y‖) ^ g`. -/
theorem theta_periodMatrix_mem_growthLE (x : ι ⊕ ι → ℝ) :
    (fun y => (periodMatrix y).theta x 0) ∈ (datum ι).growthLE (Fintype.card ι) := by
  have holomorphic : (datum ι).IsHolomorphic fun y => (periodMatrix y).theta x 0 := by
    -- Along a holomorphic map `β` the periods are holomorphic, and so is theta in the periods.
    refine .of_differentiableOn fun hs hβ => ?_
    simpa using! SiegelSpace.differentiableOn_weightedTheta 1 x hs
      (isHolomorphic_coord_periodMatrix.analyticOnNhd_comp hβ).differentiableOn
      (differentiableOn_const 0)
  -- A theta constant is bounded in terms of the entries of the complex structure.
  have entry_le {y} (hy : y ∈ (datum ι).domain) (a b) :
      |(periodMatrix y).complexStructure a b| ≤ 2 * ‖y‖ := by
    simpa [complexStructure_periodMatrix hy] using norm_toMatrix_apply_le y a b
  exact mem_growthLE_of_le holomorphic _ fun y hy =>
    ((periodMatrix y).norm_theta_le_thetaMax x).trans
      ((periodMatrix y).thetaMax_le_mul_one_add_pow (c := 2) (norm_nonneg y) (entry_le hy))

/-! ### The model -/

omit [NeZero M] in
/-- The group of the nulls of level `M` is congruent to `1` modulo every divisor of `2 M`. -/
theorem map_thetaNullStabilizer_le_congruenceSubgroup {N : ℕ} (dvd : N ∣ 2 * M) :
    (thetaNullStabilizer ι M).map symplecticAut ≤ (datum ι).congruenceSubgroup N := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact congruenceSubgroup_anti dvd
    (conjMatrix_map_eq_one (f := Int.castRingHom (ZMod (2 * M))) (SymplecticGroup.isUnit γ) hγ.1)

variable (large : largeThetaLevel (Fintype.card ι) ∣ M)
include large

/-- The monomials in the theta nulls of a large level `M` that are indexed by `cuspSupports` cut out
the boundary of the image of the Siegel domain. That is, they have no common zero on the domain; and
near a vector at which one of them is nonzero, the points of the image in projective space come from
one compact subset of the domain (`IsSemiproperAt`). -/
theorem isBoundary_cuspSupports :
    IsBoundary (fun y => (periodMatrix y).thetaNull M) (datum ι).domain (cuspSupports ι M) := by
  -- This holds on Siegel space, which `periodPoint` identifies with the domain.
  rw [← isEmbedding_periodPoint.isInducing.isBoundary_comp_iff
    (Set.image_univ.trans range_periodPoint)]
  simpa [Function.comp_def] using isBoundary_thetaNull (four_dvd_of_largeThetaLevel_dvd large)

/-- The theta nulls of a large level are holomorphic on the hermitian domain of `𝔰𝔭`, have no common
zero, and immerse it in projective space. -/
theorem isLocalEmbedding : ChartedSet.IsLocalEmbedding (datum ι).domain (datum ι).harishChandraCoord
    fun y => (periodMatrix y).thetaNull M := by
  -- Siegel space parametrises the domain, with the period matrix as inverse, and the theta nulls
  -- immerse Siegel space.
  refine .of_comp (π := periodPoint ∘ SiegelSpace.coord.invFun)
    (ψ := fun y => (periodMatrix y).coord) ?hθ isHolomorphic_coord_periodMatrix ?hπ ?inverse
    ?immersion
  case hθ => exact fun c => (theta_periodMatrix_mem_growthLE c.toReal).1
  case hπ => exact fun y _ => (analyticAt_periodPoint (periodMatrix y)).differentiableAt
  case inverse => exact fun y hy => by simp [periodPoint_periodMatrix hy]
  case immersion =>
    intro y _
    simpa [Function.comp_def] using (periodMatrix y).isProjectiveImmersionAt_thetaNull
      (four_dvd_of_largeThetaLevel_dvd large)

/-- **The theta-null model.** For a multiple `M` of `largeThetaLevel g`, the theta constants with
characteristics `c / M` embed the quotient of Siegel space by their stabiliser in projective space.
-/
def model : (datum ι).Model where
  κ := ThetaChar ι M
  θ y := (periodMatrix y).thetaNull M
  Γ := (thetaNullStabilizer ι M).map symplecticAut
  le_congruenceSubgroup := map_thetaNullStabilizer_le_congruenceSubgroup <|
    ((dvd_pow (by decide : 3 ∣ 6) (by positivity)).trans large).mul_left 2
  finiteIndex := ⟨Nat.ne_of_gt (index_map_thetaNullStabilizer Size.absorbs_id
    (le_self_add.trans Size.𝒮.strictMono.le_apply)
    (le_add_self.trans Size.𝒮.strictMono.le_apply)).1⟩
  exists_mem_growthLE := ⟨_, fun c => theta_periodMatrix_mem_growthLE c.toReal⟩
  proportional_iff y hy y' hy' := by
    obtain ⟨⟨τ, rfl⟩, τ', rfl⟩ := range_periodPoint.ge hy, range_periodPoint.ge hy'
    simp only [periodMatrix_periodPoint, Subgroup.mem_map, exists_exists_and_eq_and,
      symplecticAut_smul_periodPoint, isEmbedding_periodPoint.injective.eq_iff, eq_comm (a := τ')]
    exact SiegelSpace.proportional_thetaNull_iff large
  isLocalEmbedding := isLocalEmbedding large
  exists_isSemiproperAt_off_hypersurface :=
    (isBoundary_cuspSupports large).exists_isSemiproperAt_off_hypersurface

end Siegel
