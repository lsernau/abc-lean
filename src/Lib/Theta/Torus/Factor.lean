import Lib.Theta.LineBundle.Lefschetz

/-!
# Polarised quotients of a principally polarised torus

This file realises each abelian subvariety, up to isogeny, as a principally polarised quotient. Let
`τ` and `W` be points of Siegel space. Homomorphisms between their tori are integer matrices on the
period lattices, and `π†` is the adjoint for the standard symplectic forms. A *polarised quotient*
of level `n` (`IsPolarizedQuotient`) is a homomorphism `π : τ → W` with `π π† = n`. Then `π† π` is a
projection of level `n`, that is, `n` times an orthogonal projection.

Conversely every projection is `π† π` for a polarised quotient whose target is reduced
(`IsProjection.exists_isPolarizedQuotient`), by Frobenius' theorem for the form `E(x, e y)` of a
projection `e`. The file also defines two weak forms of generating a dense subgroup, for a set `S`
of points: no nonzero endomorphism kills all images of `S` under endomorphisms (`IsGeneratedBy`),
and no nonzero projection of level at most `B` kills `S` (`IsDenseUpToLevel`). Polarised quotients
are used in inductions on the dimension.

Reference: Birkenhake, Lange, Complex Abelian Varieties, 2004; Frobenius's normal form.
-/

open Matrix Module

namespace SiegelSpace

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {τ : SiegelSpace ι}
  {W : SiegelSpace ι'} {S : Set (ι ⊕ ι → ℝ)} {π : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ} {n B : ℕ}

/-! ### Polarised quotients -/

variable (τ W π n) in
/-- The matrix `π` makes `W` a *polarised quotient* of `τ` of level `n`: it is a homomorphism of
principally polarised tori with `π π† = n`, so that `π† π / n` is an orthogonal projection. The map
from a product to one of its two factors is an example of level one. -/
structure IsPolarizedQuotient : Prop where
  /-- The matrix `π` is a homomorphism of complex tori. -/
  hom : IsComplexTorusHom τ.complexStructure W.complexStructure π
  /-- The level is positive. -/
  pos : 0 < n
  /-- The composite `π π†` is multiplication by `n` on `W`. -/
  mul_adjoint : π * π† = n • 1

/-- For a polarised quotient `π` of level `n`, the endomorphism `π† π` is a projection of level
`n`. -/
theorem IsPolarizedQuotient.isProjection (h : τ.IsPolarizedQuotient W π n) :
    τ.IsProjection (π† * π) n :=
  ⟨h.hom.symplecticAdjoint.mul h.hom,
    h.pos, by rw [symplecticAdjoint_mul, symplecticAdjoint_symplecticAdjoint],
    by simp [Matrix.mul_assoc, ← π.mul_assoc, h.mul_adjoint, -nsmul_eq_mul, -nsmul_one]⟩

/-- The dimension of a polarised quotient is at most that of the torus, as the projection `n - π† π`
has the trace `2 n (dim τ - dim W) ≥ 0`. -/
theorem IsPolarizedQuotient.card_le (h : τ.IsPolarizedQuotient W π n) :
    Fintype.card ι' ≤ Fintype.card ι := by
  simpa [trace_mul_comm π†, h.mul_adjoint, h.pos, ← two_mul, ← diagonal_natCast] using
    h.isProjection.compl.trace_nonneg

/-- If `π† π ≠ n`, the quotient has smaller dimension than the torus. -/
theorem IsPolarizedQuotient.card_lt (h : τ.IsPolarizedQuotient W π n) (ne : π† * π ≠ n • 1) :
    Fintype.card ι' < Fintype.card ι := by
  simpa [trace_mul_comm π†, h.mul_adjoint, h.pos, ← two_mul, ← diagonal_natCast] using
    h.isProjection.compl.trace_pos (sub_ne_zero.2 ne.symm)

/-- **Every projection comes from a polarised quotient.** Let `e` be an endomorphism such that
`e / n` is an orthogonal projection. Then `e = ρ† ρ` for a homomorphism `ρ` with `ρ ρ† = n` onto a
principally polarised torus `V`. The period matrix `V` can be taken reduced: its real part is at
most `1 / 2` entrywise and its imaginary part is bounded below. -/
theorem IsProjection.exists_isPolarizedQuotient {e} (he : τ.IsProjection e n) :
    ∃ (c : ℕ) (V : SiegelSpace (Fin c)) (ρ : _), V.IsReduced ∧
      τ.IsPolarizedQuotient V ρ n ∧ ρ† * ρ = e := by
  -- The form `E(x, e y)` is semipositive, so it is a pull-back along some `ρ`. This says
  -- `ρ† ρ = e`.
  let c := ((-J ι ℤ * e).map ((↑) : ℤ → ℝ)).rank / 2
  have skew : (-J ι ℤ * e)ᵀ = -(-J ι ℤ * e) := by
    simp [J_transpose, ← J_mul_symplecticAdjoint, he.adjoint]
  have nonneg : (τ.complexStructureᵀ * (-J ι ℤ * e).map ((↑) : ℤ → ℝ)).PosSemidef := by
    simpa [polarizationForm, Matrix.map_neg, map_mul_intCast, ← mul_assoc, map_intCast_J,
      transpose_complexStructure_mul_J] using he.posSemidef
  obtain ⟨V, ρ, reduced, hom, form_eq : -J ι ℤ * e = ρᵀ * -J (Fin c) ℤ * ρ⟩ :=
    exists_eq_pullback_principal_of_posSemidef τ.complexStructure_mul_self skew nonneg
      (Fintype.card_fin c).symm
  have left : ρ† * ρ = e := by
    simpa [symplecticAdjoint_mul_self, ← mul_assoc, J_squared] using congr(J ι ℤ * $form_eq.symm)
  -- As `ρ` has at most `rank e` rows, `e² = n e` gives `ρ ρ† = n`.
  have right : ρ.map ((↑) : ℤ → ℝ) * ρ†.map ((↑) : ℤ → ℝ) = (n : ℝ) • 1 := by
    refine mul_eq_smul_one_of_card_le_rank ?_ ?_
    · simp only [← map_mul_intCast, left, he.mul_self, map_intCast_nsmul_eq_smul]
    · grw [← map_mul_intCast, left, ← rank_mul_le_right ((-J ι ℤ).map (↑)), ← map_mul_intCast,
        Fintype.card_sum, Fintype.card_fin]
      omega
  refine ⟨c, V, ρ, reduced, ⟨hom, he.pos, ?_⟩, left⟩
  apply map_injective (Int.cast_injective (α := ℝ))
  simpa [map_mul_intCast, map_intCast_nsmul_eq_smul, -nsmul_eq_mul, -nsmul_one] using right

/-! ### Generating sets and dense sets -/

variable (τ S) in
/-- The set `S` generates the torus over its endomorphisms: only the zero endomorphism annihilates,
modulo periods, all images of points of `S` under endomorphisms. -/
def IsGeneratedBy : Prop :=
  ∀ a ∈ τ.endomorphismRing, (∀ b ∈ τ.endomorphismRing, S ⊆ (a * b).torusKer) → a = 0

variable (τ S B) in
/-- The set `S` is *dense up to level* `B`: no nonzero projection `q` of level `n ≤ B` annihilates
`S` modulo periods. This is a quantitative form of generating a Zariski dense subgroup. For example,
the `m`-torsion points are dense up to level `B` if `2 g B < m` in genus `g`
(`isDenseUpToLevel_torsion_of_lt`). -/
def IsDenseUpToLevel : Prop :=
  ∀ ⦃q n⦄, τ.IsProjection q n → n ≤ B → S ⊆ q.torusKer → q = 0

theorem IsDenseUpToLevel.mono (dense : τ.IsDenseUpToLevel S B) {S' B'} (subset : S ⊆ S')
    (le : B' ≤ B) :
    τ.IsDenseUpToLevel S' B' :=
  fun _ _ hq n_le kills => dense hq (n_le.trans le) (subset.trans kills)

end SiegelSpace
