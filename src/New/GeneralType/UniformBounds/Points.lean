import Lib.Pluricanonical.Transport
import New.GeneralType.UniformBounds.Cover

/-!
# Uniform bounds for the points over a field of bounded degree

This file draws the three uniform Bombieri–Lang theorems from the cover of `UniformBounds.Cover`.
Let `k` be an algebraic closure of a field `k₀` such as `ℚ` or `ℚ(t)` (`SpecializesToRat`), let
`Ω ⊆ k` span a space of dimension at most `g` over `k₀`, and let `X ⊆ kᴺ`, with `N ≤ g`, be cut out
in degree at most `g`. If `X` dominates a variety of general type and positive dimension, its points
over `Ω` lie on a proper hypersurface of bounded degree
(`exists_hypersurface_of_dominatesGeneralType`). In general they are covered by boundedly many
subvarieties that dominate none (`exists_cover_not_dominatesGeneralType`). If all subvarieties are
of general type, the members of the cover are points (`encard_points_le_of_isGeneralType`). A field
of bounded degree over a purely transcendental extension of `ℚ` is such an `Ω`
(`exists_specializesToRat_rank_span_le`). Used in `Theorems.UniformBombieriLang`.
-/

namespace Uniform

open MvPolynomial IntermediateField Set FunctionField AffineVariety

variable {k L : Type} [Field k] [Field L] [Algebra k L] {N : ℕ} {w : Fin N → L}
  {X : Set (Fin N → k)}

/-- If `k(w) = k`, then the variety with generic point `w` has at most one point. -/
theorem subsingleton_rationalPoints (bot : adjoin k (range w) = ⊥) :
    (rationalPoints k w).Subsingleton := by
  -- The coordinates of `w` are constants `c`.
  choose c eq using fun i ↦ mem_bot.1 (adjoin_eq_bot_iff.1 bot ⟨i, rfl⟩)
  exact subsingleton_of_forall_eq c fun v hv ↦ funext fun i ↦
    SpecializesOver.apply_eq_algebraMap hv (eq i).symm

variable [CharZero k] [IsAlgClosed k]

omit [CharZero k] in
/-- A variety of Lang dimension zero is irreducible. -/
theorem HasLangDimensionZero.isPrime (zero : HasLangDimensionZero X) :
    (vanishingIdeal k X).IsPrime := by
  obtain ⟨L, _, _, w, rfl, -⟩ := zero
  exact vanishingIdeal_setOf_specializesOver (K := k) k w ▸ RingHom.ker_isPrime _

/-- A variety of Lang dimension zero dominates no variety of general type and positive
dimension. -/
theorem HasLangDimensionZero.not_dominatesGeneralType (zero : HasLangDimensionZero X) :
    ¬ DominatesGeneralType X := by
  rintro ⟨E, _, _, η, W, generic, le, free, general⟩
  have ker : vanishingIdeal k X = RingHom.ker (aeval η) :=
    generic ▸ Ideal.ext (mem_vanishingIdeal_singleton_iff η)
  exact Algebra.transcendental_iff_not_isAlgebraic.1 free
    (zero.isAlgebraic ker (inclusion le) general.isOfLogGeneralType)

/-- Let `k` be algebraically closed, and let `K ⊆ k` have degree at most `g` over a purely
transcendental extension `ℚ(t)`. Then `K` spans a space of dimension at most `g` over some
field `k₀ ⊇ ℚ(t)`, over which `k` is algebraic and which satisfies `SpecializesToRat`: each finite
subset of `k₀` can be specialised to `ℚ`.
Indeed `k₀ = ℚ(t')` for a transcendence basis `t' ⊇ t`, and one substitutes rational numbers for
`t'`. The theorem on covers needs such a `k₀` in order to turn points over `k₀` into points over
`ℚ`. -/
theorem exists_specializesToRat_rank_span_le {g : ℕ} {t : Set k} (ht : AlgebraicIndepOn ℚ id t)
    {K : IntermediateField (adjoin ℚ t) k} (hK : Module.rank (adjoin ℚ t) K ≤ g) :
    ∃ (k₀ : IntermediateField (adjoin ℚ t) k) (_ : Algebra.IsAlgebraic k₀ k),
      SpecializesToRat k₀ ∧ Module.rank k₀ (Submodule.span k₀ (K : Set k)) ≤ g := by
  -- Complete `t` to a transcendence basis `t'`. Then `k₀ = ℚ(t')` is an extension of `ℚ(t)`.
  obtain ⟨t', subset, basis⟩ := exists_isTranscendenceBasis_superset ht
  have le : adjoin ℚ t ≤ adjoin ℚ (range ((↑) : t' → k)) := adjoin.mono _ _ _ (by simpa)
  let k₀ := extendScalars le
  exact ⟨k₀, basis.isAlgebraic_field, basis.1.specializesToRat,
    (Submodule.rank_span_le_rank K.toSubalgebra.toSubmodule).trans hK⟩

variable {k₀ : Type} [Field k₀] [CharZero k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
  (rational : SpecializesToRat k₀) {g : ℕ} {Ω : Set k}
  (hΩ : Module.rank k₀ (Submodule.span k₀ Ω) ≤ g) (card : N ≤ g) (hX : IsCutOutInDegree g X)
include rational hΩ card hX

/-- If `X` is irreducible and dominates a variety of general type and positive dimension, a
hypersurface of degree at most `ack 9 (g + 2)` contains its points over `Ω` but not `X`. -/
theorem exists_hypersurface_of_dominatesGeneralType (dominates : DominatesGeneralType X) :
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ ack 9 (g + 2) ∧ P ∉ vanishingIdeal k X ∧
      P ∈ vanishingIdeal k (points Ω X) := by
  -- If the points were dense at the generic point `ξ`, then `X` would have Lang dimension zero.
  obtain ⟨E, _, _, ξ, -, generic, -⟩ := id dominates
  have zero_iff (P) : aeval ξ P = 0 ↔ P ∈ vanishingIdeal k X :=
    generic ▸ (mem_vanishingIdeal_singleton_iff ξ P).symm
  have on : X ⊆ rationalPoints k ξ := fun x hx P zero ↦ (zero_iff P).1 zero x hx
  have sparse : ¬ IsDenseUpToDegree k (ack 9 (g + 2)) ξ (points Ω X) := fun dense ↦
    (hasLangDimensionZero_of_isDenseUpToDegree rational hΩ card hX on
      dense).not_dominatesGeneralType dominates
  -- So some `P` of small degree vanishes at the points and not at `ξ`, that is, not on `X`.
  simp only [IsDenseUpToDegree, zero_iff, not_forall] at sparse
  obtain ⟨P, vanishes, degree, ne⟩ := sparse
  exact ⟨P, degree, ne, vanishes⟩

/-- The points of `X` over `Ω` are covered by at most `b = ack 9 (g + 1)` irreducible subvarieties,
cut out in degree at most `b`, that dominate no variety of general type and positive dimension. -/
theorem exists_cover_not_dominatesGeneralType :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ack 9 (g + 1) ∧ points Ω X ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, Z ⊆ X ∧ (vanishingIdeal k Z).IsPrime ∧ IsCutOutInDegree (ack 9 (g + 1)) Z ∧
        ¬ DominatesGeneralType Z := by
  obtain ⟨𝒵, few, cover, members⟩ := exists_cover_dominatesNoGeneralType rational hΩ card hX le_rfl
  refine ⟨𝒵, few, cover, fun Z hZ ↦ ?_⟩
  obtain ⟨inside, cut, zero⟩ := members Z hZ
  exact ⟨inside, zero.isPrime, cut, zero.not_dominatesGeneralType⟩

/-- If every irreducible subvariety of `X` is of general type, then `X` has at most `ack 9 (g + 1)`
points over `Ω`. -/
theorem encard_points_le_of_isGeneralType
    (general : ∀ (L : Type) [Field L] [Algebra k L], ∀ ξ ∈ zeroLocus L (vanishingIdeal k X),
      IsGeneralType k (adjoin k (range ξ))) :
    (points Ω X).encard ≤ ack 9 (g + 1) := by
  -- The members of the cover are points.
  obtain ⟨𝒵, few, cover, members⟩ := exists_cover_dominatesNoGeneralType rational hΩ card hX le_rfl
  have point (Z) (hZ : Z ∈ 𝒵) : Z.Subsingleton := by
    obtain ⟨inside, -, zero⟩ := members Z hZ
    obtain ⟨L, _, _, w, rfl : Z = rationalPoints k w, -⟩ := id zero
    have generic : vanishingIdeal k (rationalPoints k w) = RingHom.ker (aeval w) :=
      vanishingIdeal_setOf_specializesOver k w
    -- The generic point `w` satisfies the equations of `X`, so `k(w)` is of general type.
    have general_w : IsGeneralType k (adjoin k (range w)) :=
      general L w fun P hP ↦ generic.le fun z hz ↦ hP z (inside hz)
    have := zero.isAlgebraic generic (.id ..) general_w.isOfLogGeneralType
    exact subsingleton_rationalPoints (eq_bot_of_isAlgClosed_of_isAlgebraic _)
  -- So `y ↦ {y}` maps the points injectively into the cover.
  have maps : MapsTo singleton (points Ω X) 𝒵 := fun y hy ↦ by
    obtain ⟨Z, hZ, mem⟩ := cover hy
    rwa [(point Z hZ).eq_singleton_of_mem mem] at hZ
  exact (encard_le_encard_of_injOn maps singleton_injective.injOn).trans few

end Uniform
