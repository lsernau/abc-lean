import Lib.Birational.Effective.Theorem
import Lib.Pluricanonical.FibrePower.Additivity
import New.GeneralType.UniformBounds.ModuliHeight

/-!
# A uniform degree for a hypersurface through the rational points

This is the main file of the folder. It proves the uniform Bombieri–Lang statement for rational
points, from the general type bound: over a field such as `ℚ` or `ℚ(t)`,
the rational points of a variety that dominates one of general type and positive dimension lie on a
proper hypersurface whose degree is bounded in terms of the number of coordinates and the degrees of
the equations, whatever the coefficients. Let `z` generate the function field `K / k` of a
geometrically irreducible variety in characteristic zero. Bounds are values `σ s` of a sequence
(`GrowthScale`) that *absorbs* a row of Ackermann's function: `ack m (σ s) ≤ σ.dim (s + 1)`, where
`σ.dim ≤ σ` bounds numbers of variables; for `m ≥ 4` an example is `σ = σ.dim = ack (m + 1)`. The
index `s` is the *level*, and offsets are crude counts of steps. The hypothesis
`IsSmallFamily σ s univ` says that there are at most `σ.dim s` distinct coordinates, each with an
equation over at most `σ.dim s` independent parameters, like `y² = f(t)`: a sum of at most
`2 ^ σ s` signed products of at most `σ s` factors, where any element of `k` counts as one factor.
The docstrings call this an equation of degree at most `σ s` (`IsSmallFamily`).

Main result (`not_isDenseUpToDegree_of_hasGeneralTypeQuotient`): if every finite subset of `k`
*specialises to `ℚ`*, that is, lies in a subring with a homomorphism to `ℚ` (`SpecializesToRat`;
true of `ℚ(t)`, false of `ℚ(√2)`), the degree `σ (s + 2000)` serves. By effective bigness and the
boundedness step of Severi's theorem, it suffices to treat a variety whose `l`-canonical map is
generically finite for a bounded `l`.
The argument then follows Caporaso, Harris and Mazur (1997), with bounds in place
of Noetherian induction. If the points are dense, many of them are values of independent generic
points (`SpreadOutPoints`); this step alone costs a row of `ack`. By correlation the moduli of the
variety with these points marked are a general point of a variety of general type over `ℚ`, so they
have small height (`ModuliHeight`). Over `ℚ` this makes the variety a point. Over a number field
the cross-ratios with the generic point give a model of small height
(`exists_isSmallFamily_of_isDenseUpToDegree`). `Cover` uses the main result, `Curve` the model.
The letters differ from those of `SpreadOutFamily`: here `k`, `K`, `z` stand for its `K`, `R`, `x`,
and `τ` is a scale.
-/

namespace Uniform

open MvPolynomial IntermediateField Set FunctionField Size NumberField

variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [IsIntegrallyClosedIn k K]
  [Fintype ι] {σ : GrowthScale} {s l : ℕ} {z : ι → K} (top : adjoin k (range z) = ⊤)
  (card : Fintype.card ι ≤ σ s) (small : IsSmallFamily σ s (univ : Set k) (range z))
  (big : HasBigPluricanonicalSystem k K l) (hl : l ≤ σ s)
include top card small big hl

open Shafarevich

/-- **Dense rational points are values of independent generic points.** Let the sequence of bounds
`σ` grow so fast that `ack 7 (σ s) ≤ σ.dim (s + 1)`. Let the generic point `z` have at most `σ s`
coordinates, with equations of degree at most `σ s` (`IsSmallFamily`), and let the `l`-canonical map
be generically finite, `l ≤ σ s`. Let each hypersurface of degree at most `B = σ (s + 90)` through
the `k`-points contain the variety. Then the variety, whose coefficients are `𝔠`, is a member of a
family over `ℚ`, and `z` together with `τ (t + 210)` rational points is a point of a fibre power of
this family that lies on no small hypersurface (`SpreadOutPoints`). Here `τ` is a slower sequence of
bounds, with `ack 6 (τ t) ≤ τ.dim (t + 1)`, and `τ t` bounds the degrees and logarithmic heights of
the equations of the family. The degree `τ (t + 7130)` that lifting the points needs is at most
`σ (s + 80)`, ten levels below `B`. -/
theorem exists_spreadOutPoints_of_isDenseUpToDegree (hσ : σ.Absorbs (ack 7))
    (dense : IsDenseUpToDegree k (σ (s + 90)) z (rationalPoints k z)) :
    ∃ (τ : GrowthScale) (t : ℕ) (𝔠 : Finset k),
      τ.Absorbs (ack 6) ∧ τ (t + 7130) ≤ σ (s + 80) ∧ Nonempty (SpreadOutPoints τ t 𝔠 z) := by
  -- Spreading out raises a level `u` to about `τ u`, on any scale `τ` that absorbs `ack 6`. Choose
  -- `τ` so slow that applying it costs only one level of `σ` (`jump`).
  have : CharZero K := Algebra.charZero_of_charZero k K
  obtain ⟨τ, hτ : τ.Absorbs (ack 6), jump : σ.Absorbs τ⟩ :=
    hσ.exists_absorbed_growthScale_of_ack_succ (by norm_num)
  -- A small model `Z` has the level `u` on the scale `τ`. It is a member of a family `𝓕` over `ℚ`
  -- of a level `t`.
  obtain ⟨𝔠, Z, rfl, hZ : Z.IsSmallModel σ (s + 70)⟩ :=
    small.exists_isSmallModel hσ.id_of_ack top card
  let u := σ (s + 70)
  obtain ⟨t, -, room : t + 13000 ≤ τ (u + 2940), ⟨𝓕⟩⟩ := exists_spreadOutFamily
    (hZ.of_size_le le_rfl) (hτ.of_ack_le (by norm_num)) big
    (hl := by small [τ.strictMono.le_apply (x := u)])
  -- Its bounds come from `u + 2940 ≤ σ (s + 78)` by applying `τ` twice, which costs two levels.
  have bound : τ (t + 7130) ≤ σ (s + 80) :=
    calc τ (t + 7130) ≤ τ (τ (u + 2940)) := τ.mono (le_trans (by omega) room)
      _ ≤ σ (s + 78 + 2) := jump.iterate_le (by small [u]) 2
  -- So the points are dense up to the degree `τ (t + 7130)` that lifting them needs.
  have le : τ (t + 7130) ≤ σ (s + 90) := bound.trans (σ.mono (by omega))
  exact ⟨τ, t, 𝔠, hτ, bound, 𝓕.nonempty_spreadOutPoints (dense.mono le subset_rfl)⟩

omit big hl in
/-- **Uniform Bombieri–Lang for rational points.** Let `k` be a field such as `ℚ` or `ℚ(t)`: every
finite subset lies in a subring with a homomorphism to `ℚ` (`hk`). Let the sequence of bounds `σ`
grow so fast that `ack 7 (σ s) ≤ σ.dim (s + 1)`. Let the generic point `z` have at most `σ s`
coordinates, with equations of degree at most `σ s` (`IsSmallFamily`). If the variety is
geometrically irreducible and dominates one of general type and positive dimension, then its
rational points lie on a hypersurface of degree at most `σ (s + 2000)` that does not contain it. No
bound on the target or on the map is assumed. -/
theorem not_isDenseUpToDegree_of_hasGeneralTypeQuotient (hk : SpecializesToRat k)
    (hσ : σ.Absorbs (ack 7)) (quotient : HasGeneralTypeQuotient k K) :
    ¬ IsDenseUpToDegree k (σ (s + 2000)) z (rationalPoints k z) := fun dense ↦ by
  obtain ⟨V, _, _, j : V →ₐ[k] K, dim, general : IsOfLogGeneralType k V⟩ := quotient
  -- By effective bigness the `l`-canonical map of `V` is generically finite for a bounded `l`.
  have dim_le : Algebra.trdeg k V ≤ σ s := (trdeg_le_of_injective j j.injective).trans
    (trdeg_le_of_adjoin_eq_top top (by simpa using card))
  obtain ⟨l, l_le : l ≤ ack 6 (σ s + 3), big : HasBigPluricanonicalSystem k V l⟩ :=
    general.exists_hasBigPluricanonicalSystem dim_le
  replace l_le : l ≤ σ (s + 10) := by
    small [l_le.trans (hσ.of_ack_le (by norm_num) (s + 5) _ (by small))]
  -- By the boundedness step of Severi's theorem, which costs `1450` levels, `V` has small
  -- generators `y` of level `u`, and these are fractions of degree `σ u` in `z`.
  let u := s + 10 + 1450
  obtain ⟨μ, _, y, few : Fintype.card μ ≤ σ u, top_y : adjoin k (range y) = ⊤,
      small_y : IsSmallFamily σ u univ (range y), P, degree : ∀ o, (P o).totalDegree ≤ σ u, ne,
      fractions : j ∘ y = fun a ↦ aeval z (P (some a)) / aeval z (P none)⟩ :=
    big.effective_severi (hσ.of_ack_le (by norm_num)) j l_le (card := by small) top
      (small.mono le_self_add subset_rfl subset_rfl)
  -- So the rational points of `V` are dense up to the degree that the lifting theorem needs.
  have budget : (1 + σ (u + 90)) * σ u ≤ σ (s + 2000) := by small [u]
  have dense_y : IsDenseUpToDegree k (σ (u + 90)) y (rationalPoints k y) :=
    dense.image j degree ne fractions budget
  -- Many of them are values of independent generic points, and so `V` is a point.
  have : IsIntegrallyClosedIn k V := j.isIntegrallyClosedIn j.injective ‹_›
  obtain ⟨τ, t, 𝔠, hτ, -, ⟨𝓕 : SpreadOutPoints τ t 𝔠 y⟩⟩ :=
    exists_spreadOutPoints_of_isDenseUpToDegree top_y few small_y big
      (hl := by small [u]) hσ dense_y
  exact dim (𝓕.dim_eq_zero hτ hk)

/-- **Dense rational points give a model of small height.** Let `k` be a number field of degree `d`
and discriminant `D`. Let the bounds `σ` grow so fast that `ack 7 (σ s) ≤ σ.dim (s + 1)`, and put
`B = σ (s + 90)`, which does not depend on `k`. Let the generic point `z` have at most `σ s`
coordinates, with equations of degree at most `σ s` (`IsSmallFamily`), and let the
`l`-canonical map be generically finite, `l ≤ σ s`. Let each hypersurface of degree at most `B`
through the `k`-points contain the variety. Then `K` has boundedly many generators with equations of
small height (`IsSmallFamily`): each is a root of an integer polynomial, of degree and logarithmic
height at most `B`, in independent parameters and in numbers of `k` of height at most
`B ((1 + log d) ^ B + log |D| / d)`. For a curve with many points this gives the plane model of
small height in `UniformBounds.Curve`. -/
theorem exists_isSmallFamily_of_isDenseUpToDegree [NumberField k] (hσ : σ.Absorbs (ack 7))
    (dense : IsDenseUpToDegree k (σ (s + 90)) z (rationalPoints k z)) :
    ∃ W : Set K, adjoin k W = ⊤ ∧ IsSmallFamily σ (s + 90)
      (numbersOfHeightLE k (σ (s + 90) * degreeDiscrError k (σ (s + 90)))) W := by
  -- The generic point spreads out together with rational points. This gives a model of small
  -- height, with the bound `τ (t + 310)` on a slower scale `τ`, and that bound lies ten levels
  -- below `B`, which leaves room for the number of generators.
  obtain ⟨τ, t, _, hτ, bound : τ (t + 7130) ≤ σ (s + 80), ⟨𝓕⟩⟩ :=
    exists_spreadOutPoints_of_isDenseUpToDegree top card small big hl hσ dense
  obtain ⟨W, generates, family : IsSmallFamily τ (t + 310) _ W⟩ := 𝓕.exists_isSmallFamily hτ
  replace bound : τ (t + 310) ≤ σ (s + 80) := bound.trans' (τ.mono (by omega))
  have le : τ (t + 310) ≤ σ (s + 90) := by small
  exact ⟨W, generates, family.of_le (dim_le := by small [bound]) (size_le := le)
    (fun _ low ↦ le_trans low (mul_degreeDiscrError_mono le le)) subset_rfl⟩

end Uniform
