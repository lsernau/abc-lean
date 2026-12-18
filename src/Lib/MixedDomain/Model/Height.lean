import Lib.Abelian.Height.TinyHeightTorsion
import Lib.MixedDomain.Model.QuasiProjective
import Lib.Optimal.PilaZannier.LargeOrbits
import Lib.Projective.Cone.BoundedEquations
import Lib.NumberField.Discriminant.SmallField

/-!
# Fields of definition and heights of the points of a theta tower

This file compares the field of definition and the height of a point of a mixed Shimura variety with
those of the pure point, the abelian variety and the points on it that lie below. Here `M` is a
mixed datum, with domain `X × V_ℝ × W_ℂ` (`X` hermitian symmetric) and points `p = (y, v, s)`; the
theta tower `𝒯` embeds the quotient by an arithmetic group `Γ` in projective space over `ℚ(ζ)`. The
coordinates `θ` are products of a level-four theta function on a principally polarised torus `A_y`,
a character of `W_ℂ` and a coordinate of a model of the pure Shimura variety.

A point is defined over a number field `k ∋ ζ` (`IsDefinedOver`) if the ratios of its coordinates
lie in `k`; then so are `y` and `A_y` with its level structure. As the embedding is a Segre product,
the height `h p` is the height of the theta coordinates plus `h y` (`height_eq`). The theta nulls of
`A_y` have height at most `g h y`, with `g = dim A_y` (`absLogHeight_thetaNull_le`), since they are
monomials in the coordinates of `y`. So `h p` bounds the Néron–Tate height of the abelian part up to
an error that is small when `h y` is (`v_mem_pointsOfHeightLE`, `heightDiffBound_le`); such
comparisons are known. The period bound and the heights of torsion points over special points use
them.

Reference: David, Philippon, Minorations des hauteurs normalisées des sous-variétés de variétés
abéliennes II, 2002, Prop. 3.9; Pazuki, Theta height and Faltings height, 2012, Lemma 5.2; Segre
part routine.
-/

open Matrix Module Complex NumberField Set SiegelSpace
open scoped Real

noncomputable section

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {p : M.Point} {y : Fin n → ℝ}
  {k K : IntermediateField ℚ ℂ} {σ : GrowthScale} {s : ℕ}

/-! ### Fields of definition -/

variable (𝒯) in
/-- The point `p` is defined over `k`: the subfield `k` of `ℂ` contains the generator `ζ` of the
field of the model, and the image of `p` in projective space is a `k`-point. -/
structure IsDefinedOver (k : IntermediateField ℚ ℂ) (p : M.Point) : Prop where
  /-- The point lies in the mixed domain. -/
  mem : p ∈ M.domain
  ζ_mem : 𝒯.pureTower.ζ ∈ k
  /-- The ratios of the coordinates `θ p` lie in `k`. -/
  hasRatiosIn_θ : HasRatiosIn k (𝒯.θ p)

/-- If `p` is defined over a number field `k`, so is the pure point `y` below it: the ratios of the
pure coordinates are ratios of coordinates of the model. -/
theorem IsDefinedOver.pure [NumberField k] (hp : 𝒯.IsDefinedOver k p) :
    𝒯.pureTower.IsDefinedOver k p.y :=
  { hp with
    finiteDimensional := inferInstance
    hasRatiosIn := (hp.hasRatiosIn_θ.of_segreProduct (θ_ne_zero hp.mem)).2 }

theorem IsDefinedOver.smul (hp : 𝒯.IsDefinedOver k p) {a : M.Aut} (ha : a ∈ 𝒯.Γ) :
    𝒯.IsDefinedOver k (a • p) :=
  { hp with
    mem := (a.smul_mem_domain_iff p).2 hp.mem
    hasRatiosIn_θ := hp.hasRatiosIn_θ.of_proportional (f := id)
      (proportional_θ_smul ha hp.mem).symm }

/-- Let the number field `K` contain the generator `ζ` of the field of the model, and let the
projective point `θ p` have coordinates in an extension of `K` of degree at most `d`. Then `p` is
defined (`IsDefinedOver`) over the least field `k` that contains `K` and the ratios of the
coordinates, and `[k : ℚ] ≤ d [K : ℚ]`. -/
theorem exists_isDefinedOver_of_pointDegreeLE [NumberField K] (ζ_mem : 𝒯.pureTower.ζ ∈ K)
    (hp : p ∈ M.domain) {d : ℕ}
    (few : 𝒯.model.PointDegreeLE K d p) : ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k),
      IsLeast {L : IntermediateField ℚ ℂ | K ≤ L ∧ HasRatiosIn L (𝒯.θ p)} k ∧
        finrank ℚ k ≤ d * finrank ℚ K ∧ 𝒯.IsDefinedOver k p := by
  -- Adjoin the ratios to `K`. This gives a subfield of the given field `L` of degree at most `d`.
  obtain ⟨L, _, degree_le, mem⟩ := few
  let E := IntermediateField.adjoin K (range fun (i, j) ↦ 𝒯.θ p i / 𝒯.θ p j)
  have le : E ≤ L := by simpa [E, range_subset_iff, HasRatiosIn] using! mem
  have : FiniteDimensional K E :=
    .of_injective (E.inclusion le).toLinearMap (E.inclusion_injective le)
  let k := E.restrictScalars ℚ
  have finrank_le : finrank ℚ k ≤ d * finrank ℚ K := by
    grw [← degree_le, ← E.finrank_le_of_le_right le, mul_comm]
    exact (finrank_mul_finrank ℚ K E).ge
  have le_iff (F) : k ≤ F ↔ K ≤ F ∧ HasRatiosIn F (𝒯.θ p) := by
    simp [k, E, IntermediateField.restrictScalars_adjoin, range_subset_iff, HasRatiosIn]
  obtain ⟨K_le, ratios⟩ := (le_iff k).1 le_rfl
  exact ⟨k, .of_module_finite K E, ⟨⟨K_le, ratios⟩, fun F ↦ (le_iff F).2⟩, finrank_le, hp,
    K_le ζ_mem, ratios⟩

/-! ### The torus over a point -/

/-- If `y` is defined over `k`, every automorphism of `ℂ` over `k` fixes the torus `A_y` with its
structure of level `32`. -/
theorem fixingSubgroup_le_levelStabilizer (hy : 𝒯.pureTower.IsDefinedOver k y) :
    fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) ≤ (M.τ y).levelStabilizer 32 := fun _ fixes =>
  -- The Galois action at `y` lifts to a matrix over `ℤ̂` on the torsion of the torus (a marking),
  -- which is `1` modulo `32`.
  have ⟨_, marking⟩ := 𝒯.exists_isMarking (hy.exists_marking fixes).choose_spec
  ⟨_, marking.isMarking, marking.level⟩

theorem fieldOfModuli_le (hy : 𝒯.pureTower.IsDefinedOver k y) : (M.τ y).fieldOfModuli 32 ≤ k :=
  fixedPoints_le_of_fixingSubgroup_le (fixingSubgroup_le_levelStabilizer hy)

/-- If `y` is defined over a number field, then the polarised torus `A_y` has finitely many
conjugates. -/
theorem hasAlgebraicModuli (hy : 𝒯.pureTower.IsDefinedOver k y) : (M.τ y).HasAlgebraicModuli :=
  have := hy.finiteDimensional
  hasAlgebraicModuli_of_fixingSubgroup_le (fixingSubgroup_le_levelStabilizer hy)

/-- **The height of the theta nulls.** If `y` is defined over a number field, the vector of theta
nulls of level four of `A_y` has height at most `g h y`, where `g = |α|` is the dimension of
`A_y`. -/
theorem absLogHeight_thetaNull_le (hy : 𝒯.pureTower.IsDefinedOver k y) :
    absLogHeight ((M.τ y).thetaNull 4) ≤
      Fintype.card α * absLogHeight (𝒯.pureTower.θ y) := by
  -- Up to a factor, the nulls are monomials of degree `|α|` in the coordinates `θ` of `y`.
  have := hy.finiteDimensional
  obtain ⟨B, hB, off⟩ := 𝒯.pureTower.isBoundary.isOffZeroLocus y hy.mem
  obtain ⟨f, monomial⟩ := 𝒯.hasMonomialNulls.exists_proportional hB
  rw [← (monomial y (off · · |>.1)).absLogHeight_eq]
  exact absLogHeight_prod_le hy.hasRatiosIn fun l c => f c l

/-- The bound `heightDiffBound` for the difference between the naive and the Néron–Tate height on
`A_y` is small in the scale `σ` (`GrowthScale`): it is at most `σ (s + 10)` if the datum has size
`σ.dim s` and `y` is defined over a number field and has height at most `σ s`. -/
theorem heightDiffBound_le (datum : M.SizeLE (σ.dim s)) (hy : 𝒯.pureTower.IsDefinedOver k y)
    (height_le : absLogHeight (𝒯.pureTower.θ y) ≤ σ s) :
    (M.τ y).heightDiffBound ≤ σ (s + 10) :=
  calc _ ≤ 4 ^ (Fintype.card α + 1) * (Fintype.card α * σ s + 1 : ℝ) := by
        grw [heightDiffBound, absLogHeight_thetaNull_le hy, height_le]
    _ ≤ _ := by small [datum.genus_le]

namespace IsDefinedOver

variable (hp : 𝒯.IsDefinedOver k p)
include hp

/-! ### The coordinates of a point -/

/-- The ratios of the theta coordinates of `p` lie in `k`. -/
theorem hasRatiosIn_coord : HasRatiosIn k (M.thetaCoord p) :=
  (hp.hasRatiosIn_θ.of_segreProduct (θ_ne_zero hp.mem)).1

variable [NumberField k]

/-- The model is a Segre product, so the height of a point is that of its theta coordinates plus
that of the pure point. -/
theorem height_eq :
    𝒯.model.height p = absLogHeight (M.thetaCoord p) + absLogHeight (𝒯.pureTower.θ p.y) :=
  absLogHeight_segreProduct hp.hasRatiosIn_coord
    hp.pure.hasRatiosIn coord_ne_zero
    (𝒯.pureTower.ne_zero _ hp.mem)

/-- The height of the pure point is at most that of `p`. -/
theorem base_height_le : absLogHeight (𝒯.pureTower.θ p.y) ≤ 𝒯.model.height p :=
  hp.height_eq ▸ le_add_of_nonneg_left (absLogHeight_nonneg _)

/-- The height of the vector of theta coordinates is at most that of `p`. -/
theorem absLogHeight_coord_le : absLogHeight (M.thetaCoord p) ≤ 𝒯.model.height p :=
  hp.height_eq ▸ le_add_of_nonneg_right (absLogHeight_nonneg _)

/-- **The height bounds the Néron–Tate height.** For `p = (y, v, s)` defined over `k`, the point `v`
of the abelian variety `A_y` is defined over `k` and has canonical height at most
`h p + heightDiffBound`. -/
theorem v_mem_pointsOfHeightLE {B : ℝ} (le : 𝒯.model.height p + (M.τ p.y).heightDiffBound ≤ B) :
    p.v ∈ (M.τ p.y).pointsOfHeightLE (fixingSubgroup _ (k : Set ℂ)) B := by
  -- The theta coordinates of kind `none` are the projective coordinates of a point `x` with
  -- `4 x = v`. They have ratios in `k`, and their height bounds the canonical height.
  have row : Proportional ((M.τ p.y).unitaryThetaVector 4 p.v) fun c =>
      M.thetaCoord p (none, c) := by
    simpa [torusPoint_apply, ε_none] using M.proportional_coord p none
  have ratios : HasRatiosIn k ((M.τ p.y).unitaryThetaVector 4 p.v) :=
    hp.hasRatiosIn_coord.of_proportional row
  have fixed : p.v ∈ (M.τ p.y).fixedBy (fixingSubgroup _ (k : Set ℂ)) := by
    obtain ⟨x, eq : 4 • x = p.v⟩ := nsmul_surjective 4 p.v
    have coord : HasRatiosIn k ((M.τ p.y).thetaBasis 4 x) := by rwa [← eq] at ratios
    exact eq ▸ nsmul_mem
      ((mem_fixedBy_fixingSubgroup_iff (fixingSubgroup_le_levelStabilizer hp.pure)).2 coord) 4
  have height_le : absLogHeight ((M.τ p.y).unitaryThetaVector 4 p.v) ≤ 𝒯.model.height p :=
    (hp.hasRatiosIn_coord.absLogHeight_le_of_proportional row).trans hp.absLogHeight_coord_le
  refine ⟨fixed, (degree_bounds_canonicalLocalHeight (hasAlgebraicModuli hp.pure) (by decide)
    (ratios.mono (le_algebraicClosure ℚ ℂ k))).2.trans_le ?_⟩
  grw [height_le, le]

end IsDefinedOver

end PolarizedMixedDatum.ThetaTower

end
