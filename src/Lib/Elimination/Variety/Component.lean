import Lib.Elimination.Derivation.Tangent
import Lib.CommAlg.Affine.Nullstellensatz
import Lib.Elimination.Ideal.Relation
import Lib.Field.Transcendence.RelationDegree
import Lib.Field.PointSpecialization
import Lib.Elimination.Specialization.GenericUpTo
import Lib.Elimination.Variety.Bezout

/-!
# Irreducible components of a variety with small equations

This file bounds the degree and height of equations for the coordinates of the generic points of
the irreducible components of an affine algebraic set over
a field `k` in terms of those of its equations and the number of variables. A polynomial has *size*
`g` over a set `S ⊆ k` if it is an integer polynomial of degree at most `g` and `ℓ¹`-norm at most
`2 ^ g` in the variables and members of `S`. *Small* means of size `σ s`, for a sequence `σ` of
bounds (`GrowthScale`) in which each term is at least a power of the one before; results raise the
*level* `s` by constants. A *small root* is a root of a nonzero small polynomial in one variable. A
point is a *small family* if its coordinates are small roots over `S` and boundedly many
algebraically independent parameters.

The generic point of a component of the zeros of small polynomials in at most `σ.dim s` variables is
a small family (`isSmallFamily_of_mem_minimalPrimes`), since dependent coordinates of it satisfy a
small relation. These bounds are used for specializations, Zariski density, components of
projective sets and base loci.

Reference: Breuillard, Green, Tao, Approximate subgroups of linear groups, 2011, Lemma A.4; for
heights, Krick, Pardo, Sombra, Sharp estimates for the arithmetic Nullstellensatz, 2001, §1.2.4; cf.
van den Dries, Schmidt 1984.
-/

open MvPolynomial Set

namespace Size

/-! ### Ideals cut out by a set of equations -/

/-- The ideal `I` of polynomials over `K` is *cut out by* `A`: a point over `K` at which the members
of `I` that lie in `A` vanish is a zero of `I`. If `A` is the set of polynomials of degree at most
`d`, this says that the zero set of `I` is defined by members of `I` of degree at most `d`. -/
def _root_.Ideal.IsCutOutBy {K κ : Type*} [Field K] (I : Ideal (MvPolynomial κ K))
    (A : Set (MvPolynomial κ K)) : Prop :=
  ∀ x, (∀ P ∈ I, P ∈ A → eval x P = 0) → x ∈ zeroLocus K I

/-- Over an algebraically closed field, equations that cut out `I` do so also for points `w` in an
extension. For by the Nullstellensatz it suffices to test the specializations of `w`. -/
theorem _root_.Ideal.IsCutOutBy.mem_zeroLocus {K L : Type*} {κ : Type} [Finite κ] [Field K]
    [IsAlgClosed K] [Field L] [Algebra K L] {I : Ideal (MvPolynomial κ K)}
    {A : Set (MvPolynomial κ K)} (cut : I.IsCutOutBy A) {w : κ → L}
    (zero : ∀ P ∈ I, P ∈ A → aeval w P = 0) : w ∈ zeroLocus L I := by
  refine fun F hF ↦ (vanishingIdeal_setOf_specializesOver K w).le fun x special ↦ ?_
  exact cut x (fun P mem hP ↦ special P (zero P mem hP)) F hF

variable {k : Type*} {κ : Type} [Field k] [Fintype κ] {σ : GrowthScale} {s : ℕ} {S : Set k}

/-! ### Generic points of components -/

/-- Let `F` be polynomials of size (degree and logarithmic height) `σ s` over `S` in at most
`σ.dim s` variables. The coordinates of a generic point `w` of an irreducible component of their
zero set have equations of size `σ (s + 10)` over `S` and few algebraically independent parameters
(`IsSmallFamily`). -/
theorem isSmallFamily_of_mem_minimalPrimes {K : Type*} [Field K] [Algebra k K] {w : κ → K}
    {F : Set (MvPolynomial κ k)} (card : Fintype.card κ ≤ σ.dim s)
    (small : F ⊆ smallPolysOver (σ s) S κ)
    (minimal : RingHom.ker (aeval w : MvPolynomial κ k →ₐ[k] K) ∈ (Ideal.span F).minimalPrimes) :
    IsSmallFamily σ (s + 10) S (range w) := by
  refine .of_hasSmallRelation (finite_range w) (by small) fun _ _ x mem dependent ↦ ?_
  obtain ⟨e, rfl⟩ := range_subset_range_iff_exists_comp.1 mem
  exact (hasSmallRelation_of_mem_minimalPrimes card small minimal dependent).mono (by small) le_rfl

/-- **Each point has the small equations of the generic point of a variety of bounded degree and
height.** Let the point `y` have at most `σ.dim s` coordinates in an extension of `k`. Then some
point `w` over an algebraically closed extension has the same equations of size (degree and
logarithmic height) `σ s` over `S`. Its coordinates have equations of size `σ (s + 10)` over `S` and
few algebraically independent parameters (`IsSmallFamily`). -/
theorem exists_isSmallFamily_aeval_eq_zero_iff {k L : Type} [Field k] [Field L] [Algebra k L]
    (card : Fintype.card κ ≤ σ.dim s) (S : Set k) (y : κ → L) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (w : κ → Ω),
      IsSmallFamily σ (s + 10) S (range w) ∧
        ∀ P ∈ smallPolysOver (σ s) S κ, aeval y P = 0 ↔ aeval w P = 0 := by
  -- Take the generic point of a component through `y` of the zeros of its small equations `E`.
  let E := {P ∈ smallPolysOver (σ s) S κ | aeval y P = 0}
  obtain ⟨w, minimal, below : SpecializesOver k w y⟩ :=
    exists_ker_mem_minimalPrimes (I := .span E) (Ideal.span_le.2 fun _ ↦ And.right)
  exact ⟨_, _, inferInstance, _, w, isSmallFamily_of_mem_minimalPrimes card (sep_subset ..) minimal,
    fun P hP ↦ ⟨fun zero ↦ minimal.le (Ideal.subset_span ⟨hP, zero⟩), below P⟩⟩

end Size
