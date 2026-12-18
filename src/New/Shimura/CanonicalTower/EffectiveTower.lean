import Lib.Optimal.Complexity.Small
import New.Shimura.CanonicalTower.SpecialEquations
import New.Shimura.CanonicalTower.Existence
import New.Shimura.CanonicalTower.EffectiveProperness
import New.Shimura.CanonicalTower.LevelCover
import New.Shimura.CanonicalTower.Szpiro
import New.Shimura.GaloisOrbit.SmallSlice
import New.Shimura.GaloisOrbit.UniformizedModel.Covers
import New.Shimura.SmallForms.Model.Size

/-!
# Effective towers

This is the main file of the folder: it collects the explicit bounds that the dichotomy and the
lower bound for Galois orbits need, and meets them. Let `X` be a hermitian symmetric domain in a Lie
algebra `𝔤` over `ℤ`. A *tower* (`CongruenceTower`) is a projective embedding of a quotient `Γ \ X`
of level `M` over a number field `ℚ(ζ)`, with a Galois action on *level structures*: an automorphism
of `ℂ` over `ℚ(ζ)` that takes one point to another acts on each `𝔤 / N 𝔤`, as on the `N`-torsion of
elliptic curves over `Y(M)`. It is *effective* (`IsEffective`) if one number `g` bounds `ζ` and the
equations; the norm of a representative of a point, given its distance from the boundary
(`EffectiveProperness`); covers that determine the level structures modulo `2 ^ j` (`LevelCover`);
and the constant in the *Szpiro bound* `g ((1 + log d) ^ g + log |disc k| / d)` for heights over a
field `k` of degree `d` (`Szpiro`).

**Main result** (`IsSmall.isEffective`). A small canonical tower (`CongruenceTower.IsSmall`) with
bound `σ s`, a term of a fast growing sequence (`GrowthScale`), is effective, with `g` a later term
of `σ`. Such a tower exists if the base point is special (CM) and `𝔤` has no compact rational
factor and is *quasi-split at all primes*, that is, has a Borel subalgebra over each `ℚ_l`
(`CanonicalTower.Existence`). The product of two effective towers is effective
(`IsEffective.prod`).
-/

open Matrix Set Size NumberField IntermediateField

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'} {T : D.CongruenceTower}
    {T' : D'.CongruenceTower}
  {σ : GrowthScale} {s g g' : ℕ}

variable (T g) in
/-- The tower `T` is *effective* with bound `g`: the one integer `g` bounds all
constants of `T` that enter the height estimates. These are the rank and structure constants of `𝔤`;
the index of `Γ`, the number and order of growth of the coordinates `θ` of `Γ \ X` and the degrees
and logarithmic heights of its equations (`Model.SizeLE`); and the constants in the fields below,
for the generator `ζ` of the field of definition, points near the boundary, covers of level `2 ^ j`
and heights of algebraic points. Theta functions on Siegel space give an example. -/
structure IsEffective : Prop extends sizeLE_baseModel : T.baseModel.SizeLE g where
  /-- `ζ` is a root of a nonzero integer polynomial of degree at most `g` and `ℓ¹`-norm at most
  `2 ^ g`. -/
  ζ_mem_smallPolyRoots : T.ζ ∈ Size.smallPolyRoots g ∅
  /-- A point at distance at least `exp (-Y)` from the boundary has a translate of norm at most
  `g (1 + Y) ^ g` under an integral automorphism. -/
  exists_norm_le : T.IsEffectivelyProper g
  /-- For each `j` there is a finite cover, with degree and growth bounded by `(2 · 2 ^ j) ^ g`,
  such that an automorphism of `ℂ` over `ℚ(ζ)` that takes one point of it to another preserves the
  level structure modulo `2 ^ j`. -/
  hasLevelCovers : T.HasLevelCovers g
  /-- A point over a number field `k` of degree `d` has height at most
  `g ((1 + log d) ^ g + log |disc k| / d)`. -/
  hasSzpiroBound : HasSzpiroBound T.toUniformizedModel.θ g

/-- **Small towers are effective.** Let the tower be small with bound `σ s` (`IsSmall`): canonical,
of deep level over a quasi-split datum, with `σ s` bounding the level, `ζ` and the equations. Then
`σ (s + 10 ^ 7)` bounds all its constants in the height estimates, among them those of the norm
bound near the boundary, the level covers and the Szpiro bound. The offset is a crude count of
steps. -/
theorem IsSmall.isEffective (hT : T.IsSmall σ s) : T.IsEffective (σ (s + 10 ^ 7)) := by
  -- The Szpiro bound holds as the level is deep compared with the size `σ t` of the datum.
  obtain ⟨t, le : t + 15000 ≤ s, hD, -, dvd⟩ := hT.exists_factorial_dvd
  have deep : T.Γ ≤ D.congruenceSubgroup (σ (t + 15000)).factorial :=
    T.le_congruenceSubgroup_M.trans (D.congruenceSubgroup_anti dvd)
  have size : T.baseModel.SizeLE (σ s) := hT.sizeLE_baseModel
  exact
    { sizeLE_baseModel := size.of_le le_self_add
      ζ_mem_smallPolyRoots := (hT.mono le_self_add).ζ_mem_smallPolyRoots
      exists_norm_le := hT.isEffectivelyProper.mono (σ.mono (by omega))
      hasLevelCovers := hT.hasLevelCovers.mono (σ.mono (by omega))
      hasSzpiroBound := size.hasSzpiroBound (hT.absorbs.of_ack_le (by norm_num)) hD le deep }

namespace IsEffective

theorem mono (hT : T.IsEffective g) (le : g ≤ g') : T.IsEffective g' :=
  ⟨hT.sizeLE_baseModel.mono le, smallPolyRoots_mono le subset_rfl hT.ζ_mem_smallPolyRoots,
    hT.exists_norm_le.mono le, hT.hasLevelCovers.mono le, hT.hasSzpiroBound.mono le⟩

/-- **The product of two effective towers is effective.** Let each term of `σ` be at most the next
exponent, `σ u ≤ σ.dim (u + 1)` (`Absorbs`). If two towers are effective with bound `σ s`, their
product is effective with bound `σ (s + 100)`. -/
theorem prod (hσ : σ.Absorbs id) (hT : T.IsEffective (σ s)) (hT' : T'.IsEffective (σ s)) :
    (T.prod T').IsEffective (σ (s + 100)) where
  sizeLE_baseModel := hT.sizeLE_baseModel.prod hσ hT'.sizeLE_baseModel
  ζ_mem_smallPolyRoots :=
    mem_smallPolyRoots_of_le
      (prodζ_mem_smallPolyRoots hT.ζ_mem_smallPolyRoots hT'.ζ_mem_smallPolyRoots) (by omega)
  exists_norm_le := (hT.exists_norm_le.prod hT'.exists_norm_le).mono (σ.mono le_self_add)
  hasLevelCovers := by
    -- Add the pull-backs of the covers of the factors, and pair their markings of level `r`.
    have covers := hT.hasLevelCovers.comap (T.fst T')
    have covers' := hT'.hasLevelCovers.comap (T.snd T')
    refine ((covers.and covers').imp ?_).mono (by small)
    rintro r _ τ x x' - ⟨⟨u, marking, level⟩, u', marking', level'⟩
    have marking_pair : (T.prod T').Marking τ x x' (T.prodMarking T' (u, u')) :=
      ⟨u, marking, u', marking', rfl⟩
    exact ⟨_, marking_pair, FiniteAdele.directSum_mem_congruenceSubgroup level level'⟩
  hasSzpiroBound k _ z ratios := by
    -- The coordinates are the products of those of two points `y` and `y'`. These are defined over
    -- `k`, and their heights add up.
    let y := T.fst T' z
    let y' := T.snd T' z
    obtain ⟨left : HasRatiosIn k (T.toUniformizedModel.θ y),
        right : HasRatiosIn k (T'.toUniformizedModel.θ y')⟩ :=
      ratios.of_segreProduct ((T.prod T').toUniformizedModel.ne_zero z)
    calc _ = absLogHeight (T.toUniformizedModel.θ y) + absLogHeight (T'.toUniformizedModel.θ y') :=
          absLogHeight_segreProduct left right (T.toUniformizedModel.ne_zero y)
            (T'.toUniformizedModel.ne_zero y')
      _ ≤ ↑(σ s + σ s) * degreeDiscrError k (σ s) := by
          grw [hT.hasSzpiroBound k y left, hT'.hasSzpiroBound k y' right, Nat.cast_add, add_mul]
      _ ≤ _ := mul_degreeDiscrError_mono (by small) (by small)

/-- The variation of Hodge structure of the adjoint representation over `Γ \ X`
(`adjointHodgeVariation`: the lattice `𝔤` with the operators `2 ad y`) satisfies the effective
hypotheses `LevelLattice.SizeLE` of the Galois orbit bounds. If `T` is effective with bound `g`,
then `g` bounds the degrees and logarithmic heights of the equations of `Γ \ X`, the rank `n`, the
constants of the covers of level `2 ^ j`, and the exponent in the comparison of the Hodge metric
with the standard one. -/
theorem sizeLE_adjointHodgeVariation (hT : T.IsEffective g) : T.adjointHodgeVariation.SizeLE g :=
  have lattice := hT.sizeLE.toSizeLE
  { hT with
    isSmallConstructible := by simpa [coneOver] using! hT.isSmallConstructible
    rank_le := by simpa using lattice.dim_le
    exists_isLatticeMetric τ r (t_le : g ≤ τ.dim r) := by
      refine ⟨_, T.adjointHodgeVariation.isLatticeMetric fun y far ↦ ?_⟩
      -- A point at distance `exp (-τ r)` from the boundary has a translate of small norm.
      obtain ⟨γ, norm_le : ‖γ • y.1‖ ≤ g * (1 + (τ r : ℝ)) ^ g⟩ :=
        hT.exists_norm_le y y.2 _ (by positivity) far
      -- Comparing the Hodge form costs `10` levels of the scale, which leaves `240` for the norm.
      have small : ‖γ • y.1‖ ≤ τ (r + 240) := norm_le.trans (by small)
      have short : D.IsShortBasis 1 (γ • y.1) (τ (r + 250)) :=
        isShortBasis_one_of_mem_domainNormLE
          (lattice.mono (by small)).sizeIn ⟨act_mem_domain γ y.2, small⟩
      exact ⟨γ, γ.2, short.isComparable_one.of_gramCols_eq (transpose_mul_hodgeForm_act_mul γ)⟩ }

end IsEffective

end HermitianDatum.CongruenceTower
