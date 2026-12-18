import Lib.Growth.Ackermann
import Lib.Theta.SmallHeight.MatrixLemma
import New.Shimura.SiegelVariety.Basic
import New.Abelian.ThetaBound.Szpiro

/-!
# Effective bounds for the Siegel modular variety

This file shows that one number `b`, depending on `g` only, bounds the data that describe the moduli
space of principally polarised abelian varieties of dimension `g`. These bounds are the hypotheses
of the step *Dichotomy* (`height_le_or_hasGaloisDegeneration`): a point has height polynomial
in its degree, or a Galois degeneration. The theta nulls of level `M = largeThetaLevel g` map a
quotient of Siegel space injectively onto a quasi-projective variety `V` (`Basic`). Let
`b = ack 5 (ack 5 (g + 80))`; this Ackermann value exceeds all bounds that occur. The first two
claims are part of `sizeLE_periodVariation`, which also uses the third (`exists_isComparable`); the
last is `hasSzpiroBound`.

* The variety `V` has equations of degree and logarithmic height at most `b`.
* On a cover of `V` of degree at most `(2 · 2 ^ j) ^ b` the `2 ^ j`-torsion points become rational.
* At projective distance `exp (-T)` from the boundary of `V`, the period lattice has a basis in
  which the form `Q` of the polarisation has `c⁻¹ ∑ xᵢ² ≤ Q ≤ c ∑ xᵢ²`, with `c` polynomial in `T`.
* A point of `V` over a field of degree `d` and discriminant `D` has height at most
  `b ((1 + log d) ^ b + log |D| / d)`, where `log |D| / d` is the log of the root discriminant.

So the dichotomy reads here: let the theta nulls of `τ` have their ratios in a number field of
degree `d`. Then their height is at most a polynomial in `d` that depends on `g` only, or `τ` has a
Galois degeneration with generators of that size (`HasGaloisDegeneration`): `τ` and a
second torus move in a family of pairs until they meet or `τ` runs to the boundary, and the
quotients of their monodromies lie in the span of the Galois action on the torsion of `τ`. For
`g = 1` no CM point has one. `CMTorsion.Antilinear` applies it in this form.

The third claim holds for every fast growing sequence `σ` (`GrowthScale`) with `g ≤ σ.dim s`, so
a bound `σ (s + c)` stands for a power of `T = σ s` whose exponent is bounded through the companion
sequence `σ.dim`.
To prove it, move the period matrix into a fundamental domain, where the distance bounds the
entries of the complex structure.
-/

open Matrix NumberField Module SiegelSpace

noncomputable section

namespace Siegel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "M" => largeThetaLevel (Fintype.card ι)

/-- Let `σ` be a fast growing sequence with `g ≤ σ.dim s`, and let the theta nulls of `τ` of level
`M` have distance at least `exp (-σ s)` from the boundary. This means that in each class modulo `2`
some null of level `4` is at least `exp (-σ s)` times the largest null. Then for some `a ∈ GL(ℤ)`
the polarisation form `E(J x, y)` of `τ` and the form `aᵀ a` are each at most `σ (s + 250)` times
the other. -/
theorem exists_isComparable {σ : GrowthScale} {s : ℕ} (g_le : Fintype.card ι ≤ σ.dim s)
    {τ : SiegelSpace ι} (far : IsFarFromZeroLocus (cuspSupports ι M) (τ.thetaNull M) (σ s)) :
    ∃ a ∈ (⊤ : Subgroup (GL _ ℤ)), IsComparable (σ (s + 250)) τ.polarizationForm
      (gramCols 1 a.1) := by
  -- Move `τ` into the fundamental domain. There the distance bounds the entries of `J`.
  obtain ⟨δ, reduced⟩ := τ.exists_isReduced_smul
  have entry_le (i j) : |(δ • τ).complexStructure i j| ≤ σ (s + 30) :=
    (reduced.abs_complexStructure_le_of_isFarFromZeroLocus (four_dvd_largeThetaLevel _) g_le
      (by positivity) far i j).trans (by small)
  -- So the form `Q` and its inverse have small diagonals, and `Q` is nearly Euclidean.
  let Q := (δ • τ).polarizationForm
  have le (i) : |Q i i| ≤ _ ∧ |Q⁻¹ i i| ≤ _ := abs_polarizationForm_apply_le entry_le i i
  have standard : IsComparable (σ (s + 250)) Q 1 :=
    (δ • τ).posDef_polarizationForm.isComparable_one_of_diag_le_of_inv_diag_le
      (fun i ↦ le_of_abs_le (le i).1) (fun i ↦ le_of_abs_le (le i).2) (by small) (σ.one_le_cast _)
  -- The form of `τ` is `δᵀ Q δ`.
  exact ⟨(SymplecticGroup.isUnit δ).unit, trivial,
    standard.of_gramCols_eq (τ.polarizationForm_smul δ)⟩

/-- **The Siegel moduli space has complexity bounded in the dimension `g`.** Embed it by the theta
nulls of level `M = largeThetaLevel g` (`thetaNullModel`), take the lattice `ℤ^{2g}` of periods over
it (`periodVariation`), and let `b` be the Ackermann value `ack 5 (ack 5 (g + 80))`. Model and
lattice have size at most `b` (`SizeLE`), which says the following.

* `b` bounds the rank `2 g` and the degree and logarithmic height of equations of the image.
* Covers of degree at most `(2 · 2 ^ j) ^ b` give the level-`2 ^ j` structures.
* For each fast growing sequence `σ` with `σ.dim s ≥ b`, there is a lattice metric
  (`IsLatticeMetric`) for the distance `exp (-σ s)` and the factor `σ (s + 250)`. The proof takes
  the polarisation form: at this distance from the boundary it is Euclidean in some basis, up to
  this factor (`exists_isComparable`). -/
theorem sizeLE_periodVariation :
    (periodVariation (dvd_refl M)).SizeLE (ack 5 (ack 5 (Fintype.card ι + 80))) := by
  -- In the scale `σ = ack 5` the level is at most `σ s` for `s = g + 9`. Each bound is below
  -- `σ (s + 150)`, which is at most `b`.
  let σ := Size.𝒮
  let s := Fintype.card ι + 9
  set b := ack 5 (ack 5 (Fintype.card ι + 80))
  have g_le : Fintype.card ι ≤ σ s := le_self_add.trans σ.strictMono.le_apply
  have hσ : σ.Absorbs id := Size.absorbs_id
  have level_le : M ≤ σ s := largeThetaLevel_le_growthScale hσ σ.strictMono.le_apply
  have equations : (thetaNullModel (dvd_refl M)).HasEquationsOfSize (σ (s + 150)) :=
    hasEquationsOfSize_thetaNullModel _ hσ g_le level_le
  have size_le : σ (s + 150) ≤ b :=
    ack_mono_right 5 (le_trans (by omega) (Growth.add_le_ack_five _))
  have dim_le : Fintype.card ι ≤ b := size_le.trans' (by small)
  have rank_le : Fintype.card (ι ⊕ ι) ≤ b := size_le.trans' (by small)
  have covers_le : 40 * (Fintype.card ι + 1) ^ 2 ≤ b := size_le.trans' (by small)
  refine
    { toHasEquationsOfSize := equations.mono size_le
      rank_le
      hasLevelCovers := (hasLevelCovers dvd_rfl).mono covers_le
      exists_isLatticeMetric σ' s' b_le := ?_ }
  -- The metric on the lattice is the polarisation form; here `σ'` is any scale with
  -- `b ≤ σ'.dim s'`.
  exact ⟨_, (periodVariation (dvd_refl M)).isLatticeMetric fun _ ↦
    exists_isComparable (dim_le.trans b_le)⟩

/-- **The inequality of Szpiro type for the theta nulls.** Put `b = ack 5 (ack 5 (g + 80))`. Let a
number field of degree `d` and discriminant `D` contain the ratios of the theta nulls of a point.
Then the logarithmic height of the nulls is at most `b ((1 + log d) ^ b + log |D| / d)`. This is the
arithmetic hypothesis of the dichotomy. -/
theorem hasSzpiroBound :
    HasSzpiroBound (thetaNullModel (dvd_refl M)).θ (ack 5 (ack 5 (Fintype.card ι + 80))) :=
  fun _ _ _ ↦ absLogHeight_thetaNull_le_degreeDiscrError

end Siegel

