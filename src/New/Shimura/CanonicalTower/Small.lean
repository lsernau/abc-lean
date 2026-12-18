import Lib.Automorphic.Tower.Canonical
import New.Shimura.CanonicalTower.LevelDetection
import New.Shimura.GaloisOrbit.UniformizedModel.Tower
import New.Shimura.SmallForms.Model.Existence

/-!
# Small canonical towers

This folder builds a weak form (see `Existence`) of the canonical models of Shimura varieties, with
the explicit bounds that steps 15 (Dichotomy) and 16 (Large orbits) need; the picture is the modular
curve `Y(M)` over `ℚ(ζ_M)` with its covers `Y(2 ^ j M)`. The main theorem is in `EffectiveTower`.
Read this file, `LevelDetection` (Hecke maps see the level), `SpecialEquations` and `Graph` (special
subvarieties, Hecke maps), `Existence` (the models and their Galois action), `LevelCover` (the
covers), `EffectiveProperness` (the boundary), `Szpiro` (heights), then `EffectiveTower` and
`Theta`. Small towers need a principal congruence subgroup and a faithful datum that is quasi-split
at all primes. Any datum with a special base point maps to such a one (`QuasiSplit`), and `Graph`
carries points of a model with any arithmetic group along this map. `Extras.ArithmeticQuotients` has
corollaries.

This file defines the notion that records the size of the equations and of the field of definition.
Let `X` be a hermitian symmetric domain with Lie algebra `𝔤` over `ℤ` and base point `y₀`, and
`Γ(M)` the principal congruence subgroup of level `M`. A *tower* (`CongruenceTower`) has a *lowest
model* (`baseModel`), a projective embedding `θ` of a quotient of level `M`; an algebraic integer
`ζ`; and an action of `Aut(ℂ / ℚ(ζ))` on points and level structures: a relation "`τ` carries `y` to
`y'` with the adelic matrix `u ≡ 1` modulo `M`" that respects products and inverses. It is
*canonical* (`CongruenceTower.IsCanonical`) if the group is `Γ(M)`, the `θ_i` span the cusp forms of
one weight (`weight`) and are algebraic at the Hecke translates of `y₀`, and each `u` comes from an
automorphism of the ring of forms of all levels. The example is `Y(M)` with the Galois action on
torsion points. But here `ζ` need not be a root of unity: `ℚ(ζ)` is enlarged until it contains every
number needed to write the model down.

The tower is *small* (`CongruenceTower.IsSmall`) if `𝔤` is quasi-split at all primes, if one number
`σ s` bounds `M`, `ζ` and the lowest model, if `ℚ(ζ)` contains all algebraic numbers up to a bound
far above that for the model, and if `M` is deep. In `Existence` the bounds come in this order:
datum and weight, `M`, the model, the numbers in `ℚ(ζ)`, then `ζ` and `σ s`. The margins between
them are crude counts of steps.

## Glossary

* *scale* (`GrowthScale`): fast growing sequences `σ.dim s ≤ σ s` of bounds, the first for
  exponents. A *step* is the passage from `s` to `s + 1`, and `σ.Absorbs f` says that `x ≤ σ s`
  implies `f x ≤ σ.dim (s + 1)`. If `σ s` bounds the data, *small* means bounded by `σ (s + c)`, `c`
  absolute.
* *size* `g` of an integer polynomial: degree at most `g` and `ℓ¹`-norm at most `2 ^ g`; of an
  algebraic number (`Size.smallPolyRoots g ∅`): it is a root of a nonzero polynomial of size `g`.
* *faithful* (`IsFaithful`): no nonzero rational element of `𝔤` acts trivially on `X`; this excludes
  compact rational factors.
* *Hecke map*: a rational automorphism of `𝔤` that preserves `X`; `𝒜` is the closure of their group
  `G(ℚ)` in `GL_n(𝔸_f)`.
* *denominator* `q` (`HasDenominator`): `q a` and `q a⁻¹` are integral; *level* `L`: `a ≡ 1` modulo
  `L`.
* `q` *detects the factor* `m` (`DetectsLevel m q`): level `L` of the commutators with all `a ∈ 𝒜`
  of denominator `q` forces level `L m` (`LevelDetection`).
* *deep* level `M`: all integers up to a bound far above that for the datum divide `M`.
* *model* (`Model`): a projective embedding `θ` of `Γ \ X`. It has *size* `g` (`Model.SizeLE`) if
  `g` bounds the datum, its base point, and the index, growth and equations of `θ`.
* *small model* (`Model.IsSmall`): a model by all cusp forms of one small weight, of small index,
  with small algebraic values at *test points*, Hecke translates of `y₀` that determine a form; its
  size is then small.
* *effective tower* (`CongruenceTower.IsEffective`): one number bounds the model, `ζ`, the norm
  bound near the boundary, the level covers and the Szpiro bound.
* *symmetry* (`CongruenceTower.Symmetry`): an automorphism of the ring of forms that fixes `ζ`,
  with an adelic matrix.
* *adelic Hecke map* (`Symmetry.adelicHecke`): an element of `𝒜` as a symmetry; it fixes `ℚ̄`.
* *deck group* (`CongruenceTower.deckGroup`): the symmetries of level `M`, equivalently those that
  fix `θ`.
* *boundary form* (`IsBoundaryForm`): a cusp form `β` with `|β| ≤ C |θ|²` in Petersson norms, off
  whose zeros all forms are polynomials in cusp forms.
* *chart* (`CongruenceTower.WronskianChart`): an affine open set `θ_b ≠ 0` with étale coordinates
  `θ_i / θ_b`; the *boundary coordinate* `θ_b` is a boundary form of level `3`.
* *point* (`CongruenceTower.Point`): a ring homomorphism `ξ` from the forms to a field that lies in
  a chart; its *translate* by `ψ` is `F ↦ ξ (ψ F)`.
* *integral point* (`Point.IsIntegral`): a point that reduces into a chart at a given place.
* *marking* (`Point.IsMarking`): a symmetry that translates a point to its conjugate under `τ`.
* *iterated Hecke translate* (`CongruenceTower.IsIteratedHeckeTranslate`): the image of a `θ_i`
  under `j` symmetries of denominator `q`, multiplied after each by a power of a boundary
  coordinate.
* *level cover* (`HasIntegralTranslates.cover`): the finite cover of the lowest model with the
  iterated Hecke translates of length at most `j` as coordinates; it determines markings modulo
  `2 ^ j`.
-/

open Matrix IntermediateField

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

namespace CongruenceTower

variable (T : D.CongruenceTower)

/-- A *small tower*: a canonical tower over a quasi-split datum whose level, lowest model and
generator `ζ` are bounded by the term `σ s` of a scale, whose level is deep, and whose field `ℚ(ζ)`
contains the algebraic numbers needed to write the lowest model down. It makes the field of
definition of a canonical model effective. The indices `t` in two of the fields are independent of
each other. -/
structure IsSmall (σ : GrowthScale) (s : ℕ) : Prop extends T.IsCanonical where
  /-- One step of `σ` outgrows Ackermann's function `ack 7`: if `x ≤ σ t`, then
  `ack 7 x ≤ σ.dim (t + 1)`, where `σ.dim ≤ σ` is the sequence that bounds exponents. This is
  crude: the Szpiro bound needs `ack 6`, and most other uses need only `ack 4`. -/
  absorbs : σ.Absorbs (ack 7)
  /-- The level `M` is at most `σ s`. -/
  level_le : (T.M : ℕ) ≤ σ s
  /-- For each prime `l` the algebra `𝔤 ⊗ ℚ_l` has a grading with commutative centraliser, and so a
  Borel subalgebra. -/
  isQuasiSplitAtAllPrimes : D.IsQuasiSplitAtAllPrimes
  /-- The level is *deep*: for some `t ≤ s - 15000` the term `σ t` bounds the datum, its special
  base point and the weight, and `M` is a multiple of `(σ (t + 15000))!`, as the Szpiro bound
  asks. -/
  exists_factorial_dvd : ∃ t, t + 15000 ≤ s ∧ D.IsSmallWithSpecialBasePoint (σ t) ∧ T.weight ≤ σ t ∧
    (σ (t + 15000)).factorial ∣ T.M.val
  /-- For some `t ≤ s - 5000` the lowest model is a small model with bound `σ t` (`Model.IsSmall`),
  and `ℚ(ζ)` contains all roots of nonzero integer polynomials of degree at most `σ (t + 5000)` and
  `ℓ¹`-norm at most `2 ^ σ (t + 5000)`. The margin of `5000` steps leaves room for the numbers that
  are computed from the model. -/
  exists_smallPolyRoots_subset : ∃ t, t + 5000 ≤ s ∧ T.baseModel.IsSmall T.weight σ t ∧
    Size.smallPolyRoots (σ (t + 5000)) ∅ ⊆ (ℚ⟮T.ζ⟯ : Set ℂ)
  /-- The generator `ζ` is a root of a nonzero integer polynomial of degree at most `σ s` and
  `ℓ¹`-norm at most `2 ^ σ s`. -/
  ζ_mem_smallPolyRoots : T.ζ ∈ Size.smallPolyRoots (σ s) ∅

namespace IsSmall

variable {T} {σ : GrowthScale} {s t : ℕ} (hT : T.IsSmall σ s)
include hT

/-- A tower that is small for one term of the scale is small for the later ones. -/
theorem mono (le : s ≤ t) : T.IsSmall σ t :=
  { hT with
    level_le := σ.le_size_of_level_le hT.level_le le
    exists_factorial_dvd := hT.exists_factorial_dvd.imp fun _ => .imp_left le.trans'
    exists_smallPolyRoots_subset := hT.exists_smallPolyRoots_subset.imp fun _ => .imp_left le.trans'
    ζ_mem_smallPolyRoots := Size.mem_smallPolyRoots_of_le hT.ζ_mem_smallPolyRoots le }

/-- In the scale of a small tower, applying the slower function `ack 4` also costs one step. -/
theorem absorbs_ack_four : σ.Absorbs (ack 4) := hT.absorbs.of_ack_le (by norm_num)

/-- **A deep level leaves room for Hecke translates.** Let `σ t` bound the datum, and let `M` be a
multiple of `(σ (t + 15000))!`, as in `exists_factorial_dvd`. Each positive `m ≤ σ (t + 450)`
is *detected* by a `q` with `3 q² ∣ M`: an automorphism of `𝔤 ⊗ ℚ_l` is `1` modulo `L m` if its
commutators with the Hecke maps `g` of denominator `q` are `1` modulo `L`. For these `g` one has
`g Γ(M) g⁻¹ ⊆ Γ(3)`, and `Γ(3)` acts freely. So `j` successive Hecke translates give a cover that
determines level structures modulo `M m ^ j`.
`CanonicalTower.LevelCover` takes `m = 2`; good reduction at large primes
(`Period.IntegralModel.GoodPrimes.Main`) takes all primes `m ≤ σ (t + 450)`. -/
theorem exists_detectsLevel_dvd (hD : D.IsSmallWithSpecialBasePoint (σ t))
    (dvd : (σ (t + 15000)).factorial ∣ T.M.val) {m : ℕ} (hm : m ∈ Set.Ioc 0 (σ (t + 450))) :
    ∃ q, D.DetectsLevel m q ∧ q ^ 2 * 3 ∣ T.M.val := by
  -- The detector `q` of `m` costs `100` levels, and `3 q²` is still far below `σ (t + 15000)`. The
  -- level is a multiple of every number up to this bound.
  have hσ : σ.Absorbs id := hT.absorbs.id_of_ack
  obtain ⟨q, q_le, detects⟩ : ∃ q ≤ σ (t + 450 + 100), D.DetectsLevel m q :=
    hT.isFaithful.exists_le_detectsLevel hT.isQuasiSplitAtAllPrimes hσ
      (hD.of_le le_self_add).sizeLE hm
  have sq_le : q ^ 2 * 3 ≤ σ (t + 15000) := by small
  exact ⟨q, detects, (Nat.dvd_factorial (by positivity [detects.1]) sq_le).trans dvd⟩

/-- The lowest model of a small tower is a small model (`Model.IsSmall`): its coordinates span the
cusp forms of its weight, and `σ s` controls its values at special points. -/
theorem isSmall_baseModel : T.baseModel.IsSmall T.weight σ s :=
  hT.exists_smallPolyRoots_subset.elim fun _ ⟨le, small, _⟩ => small.mono (le_of_add_le_left le)

/-- The lowest model of a small tower has size `σ s`: the margin of `5000` steps covers its
equations. -/
theorem sizeLE_baseModel : T.baseModel.SizeLE (σ s) := by
  obtain ⟨t, le, small, -⟩ := hT.exists_smallPolyRoots_subset
  exact (small.sizeLE_model hT.absorbs.id_of_ack).of_le (by omega)

/-- The datum of a small tower has size `σ s`, and its base point is a special point of that
size. -/
theorem isSmallWithSpecialBasePoint :
    D.IsSmallWithSpecialBasePoint (σ s) := hT.isSmall_baseModel.toIsSmallWithSpecialBasePoint

end IsSmall

end CongruenceTower

end HermitianDatum
