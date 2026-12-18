import Lib.Hermitian.Slice.Irreducible
import Lib.Hermitian.Adele.Marking
import Lib.Optimal.Special
import Lib.Hermitian.Model.TowerProduct
import New.Shimura.GaloisOrbit.UniformizedModel.Covers
import Lib.Hermitian.Model.Image

/-!
# A tower as a uniformised model

This file makes pure Shimura varieties an instance of the setting of the step "Dichotomy". Let
`X ⊆ 𝔤_ℝ` be a Hermitian symmetric domain, for a Lie algebra `𝔤` on `ℤⁿ` (`HermitianDatum`): a point
is the generator of the rotations about it, and for `𝔰𝔩₂` they form a sheet of a hyperboloid. A
*tower* `T` (`CongruenceTower`, whose axioms are in `Lib.Hermitian.Model.Basic`) imitates the
canonical models of all congruence covers of `Γ\X`, such as the modular curves `Y(N)`. It has a
projective embedding of `Γ\X` over `ℚ(ζ)`, the *base model* `T.baseModel`, and *markings*: if `σ ∈
Aut (ℂ / ℚ(ζ))` takes the image of `x` to that of `x'`, then `T.Marking σ x x' u` holds for one
automorphism `u` of `𝔤 ⊗ ℤ̂`. For `Y(N)` it is conjugation by the map that `σ` induces from the Tate
module at `x` to that at `x'`.

The base model is a `UniformizedModel` (`CongruenceTower.toUniformizedModel`). The group `Γ` acts
freely: by an axiom of models it is `1` modulo `3` on `𝔤`, so it is torsion free (Minkowski). The
relation `IsConjugateAtLevel r` says that the marking is `1` modulo `r`; covers on which conjugate
points satisfy it (`HasLevelCovers`) are built in `CanonicalTower.LevelCover`. The base model of a
product of towers is the Segre product, and covers pull back along its projections
(`CongruenceTower.fst`, `CongruenceTower.snd`).
-/

open Matrix

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} (T : D.CongruenceTower)

/-- The base model of the tower `T`, the arithmetic quotient `Γ\X`, as a `UniformizedModel`: the
Hermitian symmetric domain `X`, the group `Γ` acting freely on it, the projective embedding `θ` of
the quotient, its boundary and its field of definition `ℚ(ζ)`. This forgets the Galois action on
level structures (the markings, automorphisms of `𝔤 ⊗ ℤ̂`), which is used here only to show that the
image is stable under `Aut (ℂ / ℚ(ζ))`. It makes the results on uniformised models apply to Shimura
varieties. -/
@[reducible] def toUniformizedModel : UniformizedModel D.domain where
  κ := T.baseModel.κ
  θ x := T.baseModel.θ x
  boundary := T.boundary
  Γ := T.baseModel.Γ
  ζ := T.ζ
  isUniformization := T.baseModel.isUniformization
  isBoundary := (Topology.IsInducing.subtypeVal.isBoundary_comp_iff (by simp)).2 T.isBoundary
  isIntegral_ζ := T.isIntegral_ζ
  exists_proportional σ fixed x :=
    have ⟨x', _, marking⟩ := T.exists_marking σ fixed x x.2
    ⟨⟨x', (T.mem_of_marking marking).2⟩, T.proportional_of_marking marking⟩

/-- The points are *conjugate at level* `r`, by `σ`, if `σ` takes `x` to `x'` and preserves the
level structure modulo `r`: some marking of `σ` from `x` to `x'`, an automorphism of the Lie lattice
`𝔤 ⊗ ℤ̂`, lies in the group `T.K.level r` of those that are the identity modulo `r`. -/
def IsConjugateAtLevel (r : ℕ) [NeZero r] (σ : ℂ ≃+* ℂ) (x x' : D.domain) : Prop :=
  ∃ u, T.Marking σ x x' u ∧ u ∈ T.K.level r

/-- The tower has *level covers* with exponent `b`, one number for all `j`. For each `j` the base
model has a finite cover of size at most `(2 · 2 ^ j) ^ b` (`UniformizedModel.Cover.size` bounds the
number of points in a fibre and the order of growth of the coordinates), unramified at the primes
that do not divide some integer at most `2 ^ b`, with this property: an automorphism of `ℂ` that
takes `x` to `x'` on the cover has a marking from `x` to `x'` that is congruent to `1` modulo
`2 ^ j`. The picture is the cover `Y(M 2 ^ j) → Y(M)` of modular curves. -/
abbrev HasLevelCovers (b : ℕ) : Prop := T.toUniformizedModel.HasLevelCovers T.IsConjugateAtLevel b

variable {T} {n' : ℕ} {D' : HermitianDatum n'} {T' : D'.CongruenceTower} {σ : ℂ ≃+* ℂ}

/-- If `σ` fixes `ζ` and takes the image of `x` in the base model to that of `x'`, then `σ` has a
marking from `x` to `x'`. -/
theorem exists_marking_of_isConjugate {x x'} (h : T.toUniformizedModel.IsConjugate σ x x') :
    ∃ u, T.Marking σ x x' u :=
  exists_marking_of_proportional h.map_ζ x.2 x'.2 h.proportional

variable (T T')

/-- The first projection `X × X' → X`, as a map of models. The product is embedded by the Segre
coordinates `θ_i θ'_j`, whose ratios with `j` fixed are the affine coordinates of the first factor.
-/
def fst : (T.prod T').toUniformizedModel.Projection T.toUniformizedModel where
  toFun p := ⟨p.1 ∘ Fin.castAdd n', (mem_domain_prod.1 p.2).1⟩
  chart := Prod.fst
  index i₀ i := (i, i₀.2)
  continuous := ((Pi.continuous_precomp _).comp continuous_subtype_val).subtype_mk _
  map_ζ fixes := (map_prodζ_iff.1 fixes).1
  θ_ne_zero := left_ne_zero_of_mul
  ratio_eq ne _ := mul_div_mul_right _ _ (right_ne_zero_of_mul ne)
  isOffZeroLocus off := (off.of_segreProduct T.isBoundary.nonempty T'.isBoundary.nonempty).1

/-- The second projection `X × X' → X'`, as a map of models. The product is embedded by the Segre
coordinates `θ_i θ'_j`, whose ratios with `i` fixed are the affine coordinates of the second factor.
-/
def snd : (T.prod T').toUniformizedModel.Projection T'.toUniformizedModel where
  toFun p := ⟨p.1 ∘ Fin.natAdd n, (mem_domain_prod.1 p.2).2⟩
  chart := Prod.snd
  index i₀ i := (i₀.1, i)
  continuous := ((Pi.continuous_precomp _).comp continuous_subtype_val).subtype_mk _
  map_ζ fixes := (map_prodζ_iff.1 fixes).2
  θ_ne_zero := right_ne_zero_of_mul
  ratio_eq ne _ := mul_div_mul_left _ _ (left_ne_zero_of_mul ne)
  isOffZeroLocus off := (off.of_segreProduct T.isBoundary.nonempty T'.isBoundary.nonempty).2

end HermitianDatum.CongruenceTower
