import Lib.Automorphic.Degree.ParameterEquation
import Lib.Derivation.DifferentialPower
import Lib.Elimination.Arithmetic.SmallDenominator
import New.Period.TransfersVanishing

/-!
# Forms with small values on a Hecke orbit

The step Large orbits uses a determinant whose columns are automorphic forms and whose rows are
their derivatives at Hecke translates of an algebraic point (the picture is in the next file,
`JetConditions.Defs`). Liouville's inequality bounds a nonzero minor from below if its entries are
*dominated*: integral over the ring of projective coordinates, and bounded like polynomials in them
(`IsDominatedForm`). This file states the condition on the columns from which that follows, small
values on the Hecke orbit of one point (`HasSmallHeckeValues`). `Translates.AuxiliaryForms`
constructs such forms as products of `heckeTranslates` and proves that their derivatives are
dominated (`HasDominatedCoordinates.hasDominatedJets`).

A datum `D` is a Lie algebra `𝔤` of rank `n` over `ℤ` with a base point `x₀` of its hermitian
symmetric domain `𝒳`. Forms are holomorphic automorphic forms on `𝒳`, `D.congruenceSubgroup M` is
the principal congruence subgroup of level `M`, and `F ∣ β` is the slash action. A *Hecke map of
denominator `N`* (`IsHecke`) is a rational automorphism `β` of `𝔤` that preserves `𝒳`, with `N β`
and `N β⁻¹` integral. The *value* of `F` at `β` is `(F ∣ β)(x₀)`. `HasSmallDenominator e` is a
height bound: some algebraic integer `d ≠ 0` and its products with the given numbers are algebraic
integers with all conjugates at most `2 ^ e`. The letters `X` and `Y` are numbers that bound binary
logarithms.
-/

open Matrix Pointwise Size

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

variable {D} in
theorem IsHecke.isRealAut {N η} (hη : D.IsHecke N η) : D.IsRealAut (η.1.map (↑)) := hη.mem

/-- The Hecke translates of functions `u i`: the family of all `u i ∣ η`, for the slash action in
weight `w` and the Hecke maps `η` of denominator `N`. The columns of the determinant
(`IsAuxiliaryFamily`) are products of such translates of projective coordinates. -/
def heckeTranslates (w : ℕ) {κ : Type} (u : κ → D.holomorphic) (N : ℕ)
    (p : {η // D.IsHecke N η} × κ) : D.holomorphic :=
  p.1.2.isRealAut.slashHom w (u p.2)

/-- The `F i` are forms of weight `w` for one principal congruence subgroup, of a level `M` with
`0 < M ≤ 2 ^ X`. -/
def HasLogLevelLE (w X : ℕ) {ι : Type} (F : ι → D.holomorphic) : Prop :=
  ∃ M ∈ Set.Ioc 0 (2 ^ X), ∀ i, F i ∈ D.formSpace (D.congruenceSubgroup M) w

/-- The `F i` are forms of weight `w` and of one level at most `2 ^ X`, whose values `(F i ∣ β)(x₀)`
on the Hecke orbit of the base point have small height. If the maps `β` have a common denominator at
most `2 ^ Y`, the logarithmic height is at most `m (X + Y)`. So `X` bounds `log₂` of the level, `Y`
that of the denominator, and `m` is the rate at which the height grows with them. We ask
`0 < w ≤ m ≤ 2 ^ X`, so that `m` also bounds the weight and `X` bounds `log₂ m`.

The consequence is `HasDominatedCoordinates.hasDominatedJets`: differential operators that detect
zeros of order `m` take such forms to dominated forms whose degree and logarithmic size are `m`
times a small factor. One letter can serve as rate and as order because the condition persists when
`m` grows (`HasSmallHeckeValues.of_le`): one raises the rate to the order that is wanted.

The classical example is `Δ / Δ(x₀)` for a CM point `x₀`, with `w = 6`, half the classical weight.
Its value at a point that is isogenous to `x₀` by an isogeny of degree `N` is a unit away from `N`,
of logarithmic height `O(log N)`. -/
structure HasSmallHeckeValues {ι : Type} (w : ℕ) (F : ι → D.holomorphic) (m X : ℕ) : Prop where
  hasLogLevelLE : D.HasLogLevelLE w X F
  weight_mem : w ∈ Set.Ioc 0 m
  le_two_pow : m ≤ 2 ^ X
  /-- For the Hecke maps `β` of one denominator `N ≤ 2 ^ Y`, the values `(F i ∣ β)(x₀)` have a
  common denominator and conjugates at most `2 ^ (m (X + Y))`. -/
  hasSmallDenominator_heckeTranslates : ∀ ⦃Y N⦄, N ∈ Set.Ioc 0 (2 ^ Y) →
    HasSmallDenominator (m * (X + Y)) fun p => evalAtPoint D.basePoint (D.heckeTranslates w F N p)

end HermitianDatum
