import Lib.Theta.Marking.Existence
import Lib.Theta.Marking.FieldOfModuli
import Lib.Hermitian.Siegel.Model
import New.Shimura.GaloisOrbit.Families.SubHodgeStructure
import New.Shimura.GaloisOrbit.UniformizedModel.Division

/-!
# The theta null model of Siegel space and its period lattice

This folder presents the moduli space of principally polarised abelian varieties of dimension `g` in
the form that the step *Dichotomy* needs (`height_le_or_hasGaloisDegeneration`: a point has
height polynomial in its degree, or a Galois degeneration). This file builds the objects; `Bounds`
bounds them and has the main results. The bound for torsion points over CM fields (`CMTorsion`)
uses both files; the tower of theta nulls (`CanonicalTower.Theta`) uses the model and the covers of
this one.

Let `ι` have `g` elements, and let `M` be a large level. The theta nulls `θ(τ; c / M; 0)`,
`c ∈ (ℤ/M)^{2g}`, embed a quotient of Siegel space in projective space, over `ℚ(ζ)` with
`ζ = exp (2 π i / 2 M²)` (`thetaNullModel`). Over it the periods form a lattice `ℤ^{2g}` with
monodromy, complex structure and Hodge metric (`periodVariation`). The theta coordinates of torsion
points give covers of degree polynomial in `2 ^ j` that see level structures, like the modular
curves `Y(2 ^ j)` (`hasLevelCovers`). All are known objects. The proofs rest on rigidity: two
markings of one automorphism from `τ` to `τ'` that agree modulo some `n ≥ 3` are equal.

## Glossary

* large level: a multiple of `largeThetaLevel g = 6 ^ (32 (2 + g)²)`. The prime `3` makes the
  stabiliser of the nulls congruent to `1` modulo `3`, and the power of two is what the proof of
  injectivity needs.
* uniformised model (`UniformizedModel`): a space with a free group action, and an embedding of the
  quotient in projective space whose image is stable under `Aut (ℂ / ℚ(ζ))`.
* theta null model (`thetaNullModel`): Siegel space modulo the stabiliser of the nulls of level `M`.
* boundary (`cuspSupports`): the points of projective space where, for some class modulo `2`, all
  coordinates of level `4` in this class vanish.
* conjugate points (`IsConjugate`): an automorphism `σ` of `ℂ` fixes `ζ` and carries the projective
  point of the nulls of `τ` to that of `τ'`.
* marking (`IsMarking`): a symplectic similitude over `ℤ̂` along which `σ` carries the theta values
  at torsion points of `τ` to those of `τ'`. For `g = 1` it is the matrix of `σ` on the torsion
  points of an elliptic curve. It has level `N` if it is `1` modulo `N`.
* Hodge variation (`HodgeVariation`): a lattice with a monodromy action `φ`, at each point an
  operator `K` that gives the Hodge structure and a metric `H`, and a relation `IsConjugateMod r` of
  being conjugate with the same level structure modulo `r`.
* section of the theta bundle (`ThetaBundleSection`): a point on each abelian variety, with theta
  coordinates that are coordinates of the model.
* level covers (`HasLevelCovers`): finite covers, of degree polynomial in `2 ^ j`, on which
  conjugate points have a marking of level `2 ^ j`.

Reference: Igusa, Theta Functions, 1972, ch. V (theta constants); Griffiths' variation of Hodge
structure of periods.
-/

open Matrix ProfiniteInt SiegelSpace Filter Topology

noncomputable section

namespace Siegel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
  (large : largeThetaLevel (Fintype.card ι) ∣ M)

/-- **The theta null model.** Siegel space with the theta nulls of a large level `M` as projective
coordinates and their stabiliser (`thetaNullStabilizer`, between the congruence groups of levels
`2 M²` and `2 M`) as covering group. It is a uniformised model over `ℚ(ζ)`,
`ζ = exp (2 π i / 2 M²)`, and the products of nulls over `cuspSupports` cut out its boundary. For
`g = 1` it is a modular curve without its cusps. -/
@[reducible] def thetaNullModel : UniformizedModel (SiegelSpace ι) where
  κ := ThetaChar ι M
  θ := (·.thetaNull M)
  boundary := cuspSupports ι M
  Γ := thetaNullStabilizer ι M
  ζ := thetaRootOfUnity M
  isUniformization := isUniformization_thetaNull large
  isBoundary := isBoundary_thetaNull (four_dvd_of_largeThetaLevel_dvd large)
  isIntegral_ζ := (isPrimitiveRoot_thetaRootOfUnity (M := M)).isIntegral (NeZero.pos _)
  exists_proportional _ fixed τ :=
    have ⟨τ', _, marking, congr⟩ := exists_isMarking_reduce_eq_one
      ((reduce_cyclotomic_eq_one_iff isPrimitiveRoot_thetaRootOfUnity).2 fixed) τ
    ⟨τ', (marking.proportional_thetaNull congr).symm⟩

/-- Let `σ t` serve as an exponent at step `t + 1` of a fast growing sequence (`hσ`), and let
`g, M ≤ σ s`. Then `σ (s + 150)` bounds the number of theta nulls and the degree and logarithmic
height of equations for `ζ` and for the image of the theta null model. -/
theorem hasEquationsOfSize_thetaNullModel {σ : GrowthScale} {s} (hσ : σ.Absorbs id)
    (hι : Fintype.card ι ≤ σ s) (hM : M ≤ σ s) :
    (thetaNullModel large).HasEquationsOfSize (σ (s + 150)) where
  card_le := σ.le_size_of_level_le (card_thetaChar_le hσ hι hM) (by omega)
  ζ_mem_smallPolyRoots :=
    Size.mem_smallPolyRoots_of_le (thetaRootOfUnity_mem_smallPolyRoots hM) (by omega)
  isSmallConstructible :=
    isSmallConstructible_thetaNullCone (four_dvd_of_largeThetaLevel_dvd large) hσ hι hM

/-- Conjugate points of the theta null model have a marking that is congruent to `1` modulo `2 M`,
hence modulo `2 · 4²`. -/
theorem exists_isMarking_of_isConjugate {σ τ τ'} (h : (thetaNullModel large).IsConjugate σ τ τ') :
    ∃ u, IsMarking σ τ τ' u ∧ u.map (reduce (2 * M)) = 1 ∧ u.map (reduce (2 * 4 ^ 2)) = 1 :=
  have ⟨u, marking, base⟩ := exists_isMarking_of_map_thetaNull large h.map_ζ h.proportional.symm
  ⟨u, marking, base, map_reduce_eq_one_of_dvd
    (mul_dvd_mul_left 2 (two_pow_dvd_of_largeThetaLevel_dvd large (e := 4) (by lia))) base⟩

/-- **The Hodge variation of periods**, the first homology of the universal abelian variety. The
monodromy `φ` is the action of the stabiliser of the nulls on `ℤ^{2g}` by its matrices. At `τ` the
operator `K` is `-J` and the metric `H` is the polarisation form `E(J x, y)`, for the complex
structure `J` of `τ`; the sign is the one for which `dH(w) = H dK(i w)`. Two points are conjugate
modulo `r` under `σ` if `σ` has a marking between them that is `1` modulo `2 M` and modulo `r`.
Every change of basis is admitted. -/
def periodVariation : (thetaNullModel large).HodgeVariation (ι ⊕ ι) where
  φ := (Submonoid.subtype _).comp (thetaNullStabilizer ι M).subtype
  frames := ⊤
  exists_sublattice := ⟨1, by simp, fun γ ↦ by
    -- The stabiliser of the nulls is trivial modulo `2 M`, so modulo `4`.
    have four : 4 ∣ 2 * M := (four_dvd_of_largeThetaLevel_dvd large).mul_left 2
    simpa using! map_intCast_eq_one_of_dvd four γ.2.1⟩
  IsConjugateMod r _ σ τ τ' :=
    ∃ u, IsMarking σ τ τ' u ∧ u.map (reduce (2 * M)) = 1 ∧ u.map (reduce r) = 1
  D := datum ι
  π := isEmbedding_periodPoint.toHomeomorph.trans (.setCongr range_periodPoint)
  isHolomorphicMap hf := (isLocalEmbedding large).isHolomorphicMap
    { continuousAt z hz := (Homeomorph.continuous _).continuousAt.comp (hf.continuousAt z hz)
      exists_analyticAt := by simpa [Homeomorph.setCongr] using hf.exists_analyticAt }
  K τ := -τ.complexStructure
  H := polarizationForm
  map_eq_one {_ _ γ} h := by
    -- By rigidity the marking at any point is that of `γ`.
    obtain ⟨u, marking, base, level⟩ := h (Classical.arbitrary _)
    obtain rfl := marking.eq_of_reduce_eq (isMarking_one_smul _ γ.1 :)
      (three_le_two_mul_of_largeThetaLevel_dvd large)
      (base.trans (map_reduce_thetaNullStabilizer γ.2).symm)
    simpa [Function.comp_def] using level
  continuous_K := continuous_complexStructure.neg
  continuous_H := continuous_const.matrix_mul continuous_complexStructure
  posDef := posDef_polarizationForm
  equivariant γ τ := by simpa using! τ.isComplexTorusHom_smul γ.1
  invariant γ τ := τ.polarizationForm_smul γ.1
  isHodgeMetricAt {_ _ _ τ Ω _} (hτ : (datum ι).IsHolomorphicMap (periodPoint ∘ τ) Ω) hz := by
    simpa [toMatrix_periodPoint, smul_smul] using! isPolarizedRep_toMatrix.isHodgeMetricAt hτ hz
  isComparable {c τ τ'}
      (near : (datum ι).HodgeNormsComparable c (periodPoint τ) (periodPoint τ')) := by
    simpa only [mul_toMatrix_periodPoint] using isPolarizedRep_toMatrix.isComparable near

/-- The origin of the universal torus over Siegel space, as a point of the theta line bundle. Its
coordinates are the theta nulls of level four. Its division points are the torsion points, from
which `hasLevelCovers` builds the covers. -/
def zeroSection : (thetaNullModel large).ThetaBundleSection ι Unit :=
  have four := four_dvd_of_largeThetaLevel_dvd large
  { τ τ := τ
    point _ := 1
    continuous_τ := continuous_id
    continuous_vector _ := continuous_const
    continuous_central _ := continuous_const
    isMonomialIn B hB := ⟨fun c _ ↦ c.2.raiseLevel M,
      fun τ ↦ ⟨1, by simp [bundleCoord_one, τ.thetaNull_raiseLevel four]⟩,
      by simpa using (hB 0).imp fun _ ↦ And.right⟩
    hasMonomialNulls := hasMonomialNulls_thetaNull four
    exists_isMarking h :=
      (exists_isMarking_of_isConjugate large h).imp fun _ ↦ .imp_right And.right }

/-- **Level covers.** Let `b = 40 (g + 1)²`. For each `j` the theta null model has a finite cover
whose number of sheets and whose degree of growth (`Cover.size`) are at most `(2 · 2 ^ j) ^ b`,
and which is unramified off the boundary at the places prime to some `N ≤ 2 ^ b`. Points that are
conjugate on the cover have a marking congruent to `1` modulo `2 M` and modulo `2 ^ j`. -/
theorem hasLevelCovers : (thetaNullModel large).HasLevelCovers
    (periodVariation large).IsConjugateMod (40 * (Fintype.card ι + 1) ^ 2) :=
  (zeroSection large).hasLevelCovers.imp fun _ _ _ _ _ h keeps ↦
    have ⟨u, marking, base, level⟩ := exists_isMarking_of_isConjugate large h
    ⟨u, marking, base, keeps.map_reduce_eq_one marking level⟩

end Siegel



