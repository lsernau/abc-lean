import Lib.Lie.Padic.Borel
import Lib.Abelian.Galois.Zarhin
import Lib.Hermitian.Datum.Product
import Lib.LinearAlgebra.Integral.SymplecticBasis
import Lib.Padic.Place.Basic
import Lib.Hermitian.Siegel.Datum
import Lib.Optimal.Complexity.Small
import New.Shimura.CanonicalTower.SpecialEquations
import New.Shimura.CanonicalTower.EffectiveTower
import Lib.Hermitian.SliceConjugation.Stable
import Lib.Growth.Ackermann
import Lib.Hermitian.Model.GaloisLie

/-!
# The standing hypothesis of the bound for Galois orbits

The folder `New.Period` proves the step *large orbits*, on which the Zilber–Pink theorems rest: the
complexity of a point `y` of degree `d` of a Shimura variety is at most `(d + 2) ^ c` (`Main`).
An induction reduces this to points of small height. For these there is a *period bound*, an
analogue of the Masser–Wüstholz isogeny theorem: the orthogonal projection onto `[mt, mt]`, for the
Mumford–Tate algebra `mt` of `y`, has a denominator polynomial in the degree and height of `y`. To
prove it, `y` is shown to be isogenous modulo a small prime to a point fixed by a rational torus,
and an interpolation determinant compares the Hecke translates of the two points.

Read from the top: this file, `Main`, then `Denominator.Main`, which states the period bound and
names the folder for each of its four steps. Below them lie the isogenous point (`ToralLift`, from
the reduction modulo `p` in `IntegralModel`, `Display` and `Crystalline`), the Galois image
(`GaloisImage`) and the determinant (`Translates`, `JetConditions`, `TransfersVanishing`). The
folders `AlgebraicPoint` (height, fields and Galois action of one point) and `SplitPrimes` (small
primes with given splitting) are read when cited. This file
defines the standing hypothesis `IsBoundedQuasiSplit` and the bound `DegreeHeightLE` on a point.

## Glossary

* *datum* `D` (`HermitianDatum`): a Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric domain
  `X ⊆ 𝔤_ℝ`. A point of `X` is the generator of the circle that defines its Hodge structure.
* *tower* `T` (`CongruenceTower`): a quasi-projective model of `Γ \ X`, the *lowest model*
  (`baseModel`), with the action of `Aut(ℂ / ℚ(ζ))` on its congruence covers; `ζ` is an algebraic
  integer that generates the field of definition. The example is the tower of modular curves `X(N)`
  over `X(M)`.
* *marking* (`CongruenceTower.Marking`, in `Lib.Hermitian.Model.Basic`): the automorphism of `𝔤 ⊗
  𝔸_f` by which an automorphism of `ℂ` moves level structures, as Galois acts on the endomorphisms
  of a Tate module. The markings from `y` to itself over a field `k` form the *Galois image*
  (`galoisImage`).
* *complexity* (`complexity`): the denominator of the Killing-orthogonal projection onto the
  normaliser of `mt y`, which cuts out the least special subdomain through `y`.
* *scale* (`GrowthScale`): increasing sequences of bounds, `τ s` for quantities and `τ.dim s` for
  exponents, with `τ s ^ τ.dim s ≤ τ (s + 1)`. So a polynomial loss raises the *index* `s` (its
  *level* in `Lib.Growth.Scale`, not that of a congruence group) by a constant, and the numerals
  added to `s` only count such losses. The scale `σ` bounds the constants of `D` and `T`; the scale
  `τ` bounds what depends on the point. For a point of degree `d` the
  example is `τ s = (d + σ.dim 0) ^ σ.dim s ^ s` (`GrowthScale.polySameDim`), a polynomial in `d`.
* *small*, for a quantity attached to the point: at most `τ (s + c)` for an explicit numeral `c`.
* *size hypotheses*. For the datum: `SizeLE` bounds rank, structure constants and base point,
  `IsSmallWithSpecialBasePoint` adds a bounded rational torus through the base point, and
  `HasSmallSpecialBasePoint` adds bounds on `3 ^ n` and the Killing discriminant. For the tower:
  `CongruenceTower.IsSmall` means quasi-split, canonical, of deep level and bounded by `σ s`; so a
  later term bounds all constants of the height estimates (`IsEffective`); `IsBoundedQuasiSplit`
  only adds the scale `τ`.
* The words of the determinant method are in `Translates.Defs`.
-/

open Matrix

noncomputable section

namespace HermitianDatum.CongruenceTower

/-! ### Towers -/

variable {n : ℕ} {D : HermitianDatum n} (T : D.CongruenceTower)

/-- The standing hypothesis of the folder: `𝔤` is quasi-split at every prime, and `T` is a canonical
model with its congruence covers, whose level and equations are bounded by the term `σ s` of the
scale `σ` (`IsSmall`); and the scale `τ` has the same bounds for exponents as `σ`. The model case is
the tower of modular curves over `X(M)` for a deep (highly divisible) level `M`.
* The parent `IsSmall` says that `𝔤` is quasi-split, that the Galois action on `T` comes from
  modular forms, that the level is deep, that `σ s` bounds the level, the equations and `ζ`, and
  that each step of `σ` outgrows the function `ack 7`.
* The constants in the height estimates, such as that of the bound of Szpiro type
  (`HasSzpiroBound`), are then bounded by a later term of `σ` (`IsSmall.isEffective`).
* Quasi-splitness gives unipotent Hecke elements. It holds after an extension of scalars
  (`IsFaithful.exists_weilRestriction_isSmall`).

The second scale `τ` is for the degrees and heights of points; typically `τ s` is a polynomial in
the degree (`σ.polySameDim`). -/
structure IsBoundedQuasiSplit (σ τ : GrowthScale) (s : ℕ) : Prop extends T.IsSmall σ s where
  /-- The two scales have the same bounds for exponents. -/
  dim_eq : τ.dim = σ.dim

/-! ### Points -/

/-- The point `y` of the domain is defined over the number field `k` (which contains `ζ` and the
affine coordinates of `y`), and both `[k : ℚ]` and the logarithmic height of `y` in the lowest model
are at most the given number. -/
structure DegreeHeightLE (k : IntermediateField ℚ ℂ) (y : Fin n → ℝ) (X : ℕ) : Prop
    extends T.IsDefinedOver k y where
  finrank_le : Module.finrank ℚ k ≤ X
  height_le : NumberField.absLogHeight (T.θ y) ≤ X

/-! ### Consequences of the bounds -/

variable {T} {σ τ : GrowthScale} {s t : ℕ}

namespace IsBoundedQuasiSplit

variable (hT : T.IsBoundedQuasiSplit σ τ s)
include hT

/-- The hypothesis at the index `s` implies it at every later index `t`. -/
theorem mono (hst : s ≤ t) : T.IsBoundedQuasiSplit σ τ t :=
  ⟨hT.toIsSmall.mono hst, hT.dim_eq⟩

/-- If `x ≤ τ.dim t` then `ack 4 x ≤ τ.dim (t + 1)`, where `ack` is the Ackermann function. So an
exponent may be replaced by any function of it that is bounded by `ack 4`, at the cost of one step.
Such functions arise when a bound is iterated a number of times that depends on the datum. -/
theorem dimAbsorbs_ack_four : τ.DimAbsorbs (ack 4) := by
  simpa only [GrowthScale.DimAbsorbs, hT.dim_eq] using hT.absorbs_ack_four.dimAbsorbs

/-- If `x ≤ τ.dim t` then `2 ^ x ≤ τ.dim (t + 1)`. -/
theorem dimAbsorbs_two_pow : τ.DimAbsorbs (2 ^ ·) := hT.dimAbsorbs_ack_four.two_pow_of_ack

/-- The constant `σ t` may serve as an exponent for `τ` at the next index. -/
theorem size_le_dim (t : ℕ) : σ t ≤ τ.dim (t + 1) :=
  hT.dim_eq ▸ hT.absorbs.id_of_ack t _ le_rfl

/-- A number at most `σ t` may serve as an exponent for `τ` at the next index. -/
theorem le_dim_succ {a : ℕ} (le : a ≤ σ t) : a ≤ τ.dim (t + 1) :=
  le.trans (hT.size_le_dim t)

/-- The rank and the structure constants of `𝔤` are at most `τ.dim (s + 1)` in absolute value. -/
theorem sizeLE_dim : D.toLieLattice.SizeLE (τ.dim (s + 1)) :=
  hT.isSmallWithSpecialBasePoint.sizeLE.toSizeLE.mono (hT.size_le_dim s)

/-- The rank and the structure constants of `𝔤` are small at every later index. -/
theorem sizeIn (lt : s < t := by omega) : D.SizeIn τ t := hT.sizeLE_dim.sizeIn.mono lt

/-- The rank and the Killing discriminant of `𝔤` are small at the index `s + 6`. -/
theorem discrLE : D.DiscrLE τ (s + 6) := hT.sizeLE_dim.discrLE hT.dimAbsorbs_two_pow

/-- The constant `σ t` is at most the bound `τ (t + 1)`. -/
theorem size_le (t : ℕ) : σ t ≤ τ (t + 1) :=
  (hT.size_le_dim t).trans (τ.dim_le_size _)

/-- The structure constants of `𝔤`, its base point, which is a special (CM) point, and generators of
a rational torus through that point are bounded by `τ (s + 64)`. So is the absolute value of the
Killing discriminant, and the rank is small (`DiscrLE`). -/
theorem hasSmallSpecialBasePoint : D.HasSmallSpecialBasePoint τ (s + 64) :=
  ⟨(hT.isSmallWithSpecialBasePoint.mono (hT.size_le s)).of_le
    (by omega), hT.discrLE.mono (by omega)⟩

/-- **Reduction theory.** Every point of the domain has a translate under the arithmetic group of
the lowest model that lies in the Siegel set with constant `τ (s + 101)` (`siegelSet`). -/
theorem siegelSetCovers : D.SiegelSetCovers T.Γ (τ (s + 101)) :=
  (hT.sizeLE_baseModel.siegelSetCovers hT.absorbs.id_of_ack).mono (hT.size_le _)

end IsBoundedQuasiSplit

/-- A bound on degree and height may be enlarged. -/
theorem DegreeHeightLE.mono {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {X X' : ℕ}
    (hy : T.DegreeHeightLE k y X) (le : X ≤ X') : T.DegreeHeightLE k y X' where
  toIsDefinedOver := hy.toIsDefinedOver
  finrank_le := hy.finrank_le.trans le
  height_le := hy.height_le.trans (mod_cast le)

end HermitianDatum.CongruenceTower
