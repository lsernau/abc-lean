import New.GeneralType.UniformBounds.Points

/-!
# Uniform Bombieri–Lang

The rational points of a variety of general type and positive dimension are degenerate uniformly:
they lie on a hypersurface, not containing the variety, whose degree is bounded in terms of the
degree of the field, the number of variables and the degrees of the equations, whatever their
coefficients. One number `d` bounds all three (for curves, bounds in terms of the genus are in
`Theorems.mordell_uniform`). The equations may have coefficients outside the field.

Varieties are sets of points `X ⊆ kᴺ` over an algebraically closed field `k` of characteristic
zero, and `X(K)` is the set of points with coordinates in `K ⊆ k`. The explicit forms allow `K`
finite over `ℚ(t)`, for any set `t` of algebraically independent elements, on which the bounds do
not depend. This covers all finitely generated fields; for number fields `t` is empty.
The bounds are values of Ackermann's function `ack`.
-/

open MvPolynomial IntermediateField AffineVariety FunctionField

namespace Theorems

/-- **Uniform Bombieri–Lang.** For each `d` there is a bound `B` with the following property. Let
`X` be an irreducible affine variety over `ℂ`, cut out by polynomials of degree at most `d` in at
most `d` variables, that is of general type and positive dimension or dominates such a variety. For
each number field `K ⊆ ℂ` of degree at most `d`, a hypersurface of degree at most `B` contains
`X(K)` but not `X`. The hypersurface may depend on `K`. For a fixed field, uniformity of this kind
was deduced from Lang's conjecture by Caporaso, Harris and Mazur (1997) for curves, and by Hassett
(1996) and Abramovich (1997) in higher dimension. -/
theorem bombieri_lang_uniform (d : ℕ) :
    ∃ B : ℕ, ∀ N ≤ d, ∀ X : Set (Fin N → ℂ), IsCutOutInDegree d X → DominatesGeneralType X →
      ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ], Module.finrank ℚ K ≤ d →
        ∃ P : MvPolynomial (Fin N) ℂ, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
          ∀ x ∈ X, (∀ i, x i ∈ Set.range (algebraMap K ℂ)) → eval x P = 0 := by
  refine ⟨ack 9 (d + 2), fun N N_le X cutOut dominates K _ _ _ degree_le ↦ ?_⟩
  -- The field `ℂ` is algebraic over some purely transcendental extension `ℚ(t)`.
  obtain ⟨t, basis⟩ := exists_isTranscendenceBasis ℚ ℂ
  have := basis.isAlgebraic_field
  let Ω := (IsScalarTower.toAlgHom ℚ K ℂ).toLinearMap.range
  have rank_le : Module.rank ℚ Ω ≤ d := by
    grw [rank_range_le, ← Module.finrank_eq_rank, Nat.cast_le, degree_le]
  obtain ⟨P, degree, ne, vanishes⟩ := Uniform.exists_hypersurface_of_dominatesGeneralType
    basis.1.specializesToRat (Ω.rank_span_le_rank.trans rank_le) N_le cutOut dominates
  exact ⟨P, degree, by simpa using ne, fun x on mem ↦ vanishes x ⟨on, mem⟩⟩

/-- **Uniform Bombieri–Lang, explicit and over larger fields.** Let `X ⊆ kᴺ` be cut out in degree at
most `d ≥ N`, and let `K ⊆ k` have degree at most `d` over a purely transcendental extension `ℚ(t)`.
If `X` is irreducible and dominates a variety of general type and positive dimension, then a
hypersurface of degree at most `ack 9 (d + 2)` contains `X(K)` but not `X`. No bound for the height
of the hypersurface is claimed. -/
theorem bombieri_lang_uniform_explicit {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {d N : ℕ} (N_le : N ≤ d) {t : Set k} (independent : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (adjoin ℚ t) k) (degree_le : Module.rank (adjoin ℚ t) K ≤ d)
    {X : Set (Fin N → k)} (cutOut : IsCutOutInDegree d X) (dominates : DominatesGeneralType X) :
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ ack 9 (d + 2) ∧
      (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ X, (∀ i, x i ∈ K) → eval x P = 0 := by
  obtain ⟨k₀, _, rational, rank_le⟩ :=
    Uniform.exists_specializesToRat_rank_span_le independent degree_le
  obtain ⟨P, degree, ne, vanishes⟩ :=
    Uniform.exists_hypersurface_of_dominatesGeneralType rational rank_le N_le cutOut dominates
  exact ⟨P, degree, by simpa using ne, fun x on mem ↦ vanishes x ⟨on, mem⟩⟩

/-- **A uniform cover of the rational points.** Let `X ⊆ kᴺ` be any closed set cut out in degree at
most `d ≥ N`, and let `K ⊆ k` have degree at most `d` over a purely transcendental extension `ℚ(t)`.
Then `X(K)` is covered by at most `ack 9 (d + 1)` irreducible subvarieties of `X`, each cut out in
degree at most `ack 9 (d + 1)`, none of which dominates a variety of general type and positive
dimension. Points are such subvarieties. The cover may depend on `K`. -/
theorem bombieri_lang_uniform_cover {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {d N : ℕ} (N_le : N ≤ d) {t : Set k} (independent : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (adjoin ℚ t) k) (degree_le : Module.rank (adjoin ℚ t) K ≤ d)
    {X : Set (Fin N → k)} (cutOut : IsCutOutInDegree d X) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ack 9 (d + 1) ∧
      {x ∈ X | ∀ i, x i ∈ K} ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, Z ⊆ X ∧ (vanishingIdeal k Z).IsPrime ∧ IsCutOutInDegree (ack 9 (d + 1)) Z ∧
        ¬ DominatesGeneralType Z := by
  obtain ⟨k₀, _, rational, rank_le⟩ :=
    Uniform.exists_specializesToRat_rank_span_le independent degree_le
  exact Uniform.exists_cover_not_dominatesGeneralType rational rank_le N_le cutOut

/-- **Uniform boundedness of the number of rational points.** Let `X ⊆ kᴺ` be cut out in degree at
most `d ≥ N`, and let `K ⊆ k` have degree at most `d` over a purely transcendental extension `ℚ(t)`.
Let every irreducible subvariety of `X`, given by its generic point `ξ`, be of general type, as for
a curve of genus at least two. Then `X(K)` has at most `ack 9 (d + 1)` points. A uniform bound was
deduced from Lang's conjecture by Caporaso, Harris and Mazur (1997) and Pacelli (1997) for curves,
and by Abramovich and Voloch (1996) with Abramovich (1997) for such varieties. -/
theorem bombieri_lang_uniform_count {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {d N : ℕ} (N_le : N ≤ d) {t : Set k} (independent : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (adjoin ℚ t) k) (degree_le : Module.rank (adjoin ℚ t) K ≤ d)
    {X : Set (Fin N → k)} (cutOut : IsCutOutInDegree d X)
    (generalType : ∀ (L : Type) [Field L] [Algebra k L], ∀ ξ ∈ zeroLocus L (vanishingIdeal k X),
      IsGeneralType k (adjoin k (Set.range ξ))) :
    {x ∈ X | ∀ i, x i ∈ K}.encard ≤ ack 9 (d + 1) := by
  obtain ⟨k₀, _, rational, rank_le⟩ :=
    Uniform.exists_specializesToRat_rank_span_le independent degree_le
  exact Uniform.encard_points_le_of_isGeneralType rational rank_le N_le cutOut generalType

end Theorems
