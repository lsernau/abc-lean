import New.Corollaries.IntegerValues.Rigid

/-!
# Hilbert's irreducibility theorem along an ultrafilter

This file proves a form of Hilbert's irreducibility theorem, a known result;
`RationalValues.NoBijection` uses it. Let `Lᵢ → ∞`, let `Hyperrat L` be the field of the families of
rationals of height `O(Lᵢ)` modulo an ultrafilter, and `k` its subfield of the low numbers, those of
height `o(Lᵢ)`. Let `s = (sᵢ)` be typical (`IsTypical`): its denominators have height `o(Lᵢ)`, and
for each set with `O(N / √(log N))` elements up to `N` almost all `sᵢ` lie outside it. If `s ∉ k`,
then `k(s)` is algebraically closed in `Hyperrat L` (`IsTypical.hilbert_irreducibility`). So if
`P(T, X)` is irreducible over `ℚ` and of degree at least two in `X`, almost no `P(sᵢ, X)` has a
rational root. Classically, the integers `t` for which `P(t, X)` has one are `O(√N)` in number up to
`N`.

Idea: every derivation over `k(s)` vanishes at a number that is algebraic over `k(s)`. If the number
has a denominator of height `o(L)`, it is therefore rigid over `k(s)` (`IsRigidOver`). Then it is a
polynomial in `s` by `IsRigidOver.subset_adjoin`, as `k` is algebraically closed in `Hyperrat L`.

Reference: thin sets: Serre, Cohen, as in Bonolis, Pierce, Woo, Counting points in thin sets, 2026,
Thm 1.3; in ultrapowers: Gilmore, Robinson 1955; Roquette, Nonstandard aspects of Hilbert's
irreducibility theorem, 1975.
-/

open Filter Set IntermediateField Hyperrat

namespace BinaryValues

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale} {s a : Hyperrat L}

/-- **Hilbert's irreducibility theorem**, along an ultrafilter. Let `k` be the field of the numbers
of height `o(L)`, and let `s ∉ k` be in general position (`IsTypical`). Then every number of
`Hyperrat L` that is algebraic over `k(s)` lies in `k(s)`. So an irreducible `P(T, X)` over `k` of
degree at least two in `X` has no root in `Hyperrat L` at `T = s`. -/
theorem IsTypical.hilbert_irreducibility (typical : IsTypical s) (high : s ∉ smallHeightField L)
    (algebraic : IsAlgebraic (smallHeightField L)⟮s⟯ a) : a ∈ (smallHeightField L)⟮s⟯ := by
  -- Some multiple `c a`, with `c ≠ 0` in `k[s]`, is integral over `k[s]`. So it has a small
  -- denominator.
  let k := smallHeightField L
  let A := Algebra.adjoin k {s}
  obtain ⟨c, ne, integral⟩ : ∃ c : A, c ≠ 0 ∧ IsIntegral A (c • a) :=
    (isAlgebraic_adjoin_iff.1 algebraic).exists_integral_multiple
  have near : c • a ∈ smallDenominatorRing L :=
    mem_of_forall_valuationSubring integers_le_smallDenominatorRing fun O le ↦ by
      have A_le : A ≤ ValuationSubring.IsOver.toSubalgebra (O := O) fun c ↦ le c.2.1 :=
        Algebra.adjoin_singleton_le (le typical.mem)
      exact isIntegral_iff_forall_mem_valuationSubring.1 integral O fun b ↦ A_le b.2
  -- All derivations over `k(s)` vanish at it. So it is rigid, hence a polynomial in `s`.
  have multiple : IsAlgebraic k⟮s⟯ (c • a) := isAlgebraic_adjoin_iff.2 integral.isAlgebraic
  have rigid : IsRigidOver k s {c • a} :=
    { finite := finite_singleton _
      mem := singleton_subset_iff.2 near
      eq_zero := .of_forall fun θ δ fixes _ ↦
        forall_eq.2 (δ.apply_eq_zero_of_isAlgebraic (by simpa) multiple) }
  have mem : c • a ∈ A := rigid.subset_adjoin typical high
    (fun b hb ↦ ⟨⟨b, mem_smallHeightField_of_isAlgebraic hb⟩, rfl⟩) rfl
  exact mem_adjoin_iff_div.2 ⟨c • a, mem, c, c.2, by simp [Algebra.smul_def, ne]⟩

end BinaryValues
