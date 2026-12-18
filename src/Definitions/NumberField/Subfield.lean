import Mathlib

/-!
# Number fields inside an algebraic closure of `ℚ`

Number fields are counted as subfields of the fixed algebraic closure `AlgebraicClosure ℚ`
(`NumberSubfield`), so an isomorphism class of fields of degree `d` occurs between one and `d`
times. The absolute Galois group permutes the embeddings of such a field, and
`NumberSubfield.index` is the index of these permutations, the invariant in Malle's conjecture.
-/

/-- The number fields inside the algebraic closure of `ℚ`: its subfields of finite degree. Mathlib's
form of Hermite's theorem, `NumberField.finite_of_discr_bdd`, counts the same type. -/
abbrev NumberSubfield : Type :=
  {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K}

namespace NumberSubfield

/-- A subfield of finite degree is a number field. -/
instance (K : NumberSubfield) : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2

open Classical in
/-- The index of `σ ∈ Gal(ℚ̄/ℚ)` on a number field `K` of degree `d`. Composition with `σ` permutes
the `d` embeddings of `K` in `ℚ̄`, and the index is the sum of the lengths of the cycles, each less
one. This is `d` less the number of orbits. It is `0` exactly if `σ` fixes all embeddings, and `1`
exactly if it acts as a transposition. (`cycleType` lists only the cycles of length at least two;
fixed points add nothing.) -/
noncomputable def index (K : NumberSubfield) (σ : Gal(AlgebraicClosure ℚ/ℚ)) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K.1 →ₐ[ℚ] AlgebraicClosure ℚ)
    (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

end NumberSubfield
