import Lib.Curve.CanonicalNorm.Basic
import Lib.Curve.Residue.Branch
import Lib.Curve.Determined.Place

/-!
# Branch values and regular forms of two curves with the same equations

This file shows that branch values and regular pluricanonical forms pass from a curve to a second
curve as they would under an isomorphism of the fields of constants. In place of an isomorphism
there is only a finite set `A` of pairs `(a, a')` in algebraically closed fields `k` and `k'`, such
that the `a` and the `a'` satisfy the same integer polynomial equations of size `𝒮 t`. Size `N`
means degree at most `N` and `ℓ¹`-norm at most `2 ^ N`, and `𝒮` is a fast growing sequence.
Substituting the `a` or the `a'` in one polynomial of size `𝒮 s` gives two plane curves, with
coordinates `ξ = (x, y)` and `ξ' = (x', y')` (`IsPlaneModelPair`); both characteristics are assumed
to be zero or to exceed the degree of `x`. Substituting them in one rational expression of size
`𝒮 u` gives two numbers, or two functions, that are said to correspond (`SameFraction`,
`SameFunction`).

Let `t` be large enough. If distinct numbers include the finite branch values of `x`, their
partners in `A` include those of `x'` (`IsPlaneModelPair.isBranchSet`). If forms `φ (dx)ⁿ` of
bounded weight are a basis of the regular ones on the first curve, the corresponding forms are one
on the second (`IsPlaneModelPair.isPluricanonicalBasis`). The proof matches the places of the two
curves so that orders agree. Bases consist of few small fractions (`IsPlaneModelPair.rank_le`,
`IsPlaneModelPair.exists_forall_basis_mem_smallFractions`). This is used to transfer residues and
covers of the line.

Reference: Grothendieck, EGA IV, 1966, §9; cf. van den Dries, Schmidt, Bounds in the theory of
polynomial rings over fields. A nonstandard approach, 1984 (without explicit bounds).
-/

open IntermediateField Module MvPolynomial Set Size

namespace Curve

variable {k K k' K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']
  {s t u n : ℕ} {A : Set (k × k')} {ξ : K × K} {ξ' : K' × K'} {ι : Type*}
  [IsAlgClosed k] [IsFunctionField k K] [IsTame k ξ.1]

namespace IsPlaneModelPair

variable (h : IsPlaneModelPair A s t ξ ξ')
include h

/-- On a plane model of size `𝒮 s`, the divisor of zeros of `dx` has degree at most `𝒮 (s + 3)`. -/
theorem deg_posPart_divForm_le : (divForm (diff k ξ.1))⁺.deg ≤ 𝒮 (s + 3) := by
  -- It is at most twice the sum of the genus and the degree of `x`, which are small.
  grw [deg_posPart_divForm_diff_le h.transcendental.1, h.genus_le, h.finrank_le le_rfl]
  norm_cast
  small

/-- On a plane model of size `𝒮 s`, let `n ≤ 𝒮 u` and `s ≤ u`. The poles of the coefficients `φ` of
the regular forms `φ (dx)ⁿ` are bounded by one effective divisor of degree below `𝒮 (u + 5)`. The
proof takes the divisor of zeros of `(dx)ⁿ`. -/
theorem exists_pluricanonical_le_sections (hn : n ≤ 𝒮 u) (le : s ≤ u := by omega) :
    ∃ D ≥ (0 : Divisor k K), D.deg < 𝒮 (u + 5) ∧ pluricanonical k ξ.1 n ≤ D.sections := by
  refine ⟨n • (divForm (diff k ξ.1))⁺, nsmul_nonneg (posPart_nonneg _) n, Int.lt_of_add_one_le ?_,
    Divisor.sections_mono (nsmul_le_nsmul_right (le_posPart _) n)⟩
  grw [map_nsmul, nsmul_eq_mul, h.deg_posPart_divForm_le, hn]
  norm_cast
  small

/-- On a plane model of size `𝒮 s`, let `φ (dx)ⁿ` be a regular form with `n ≤ 𝒮 u` and `s ≤ u`. Then
`φ` has degree at most `𝒮 (u + 5)`. -/
theorem finrank_le_of_mem_pluricanonical (hn : n ≤ 𝒮 u) {φ : K}
    (form : φ ∈ pluricanonical k ξ.1 n)
    (le : s ≤ u := by omega) : finrank k⟮φ⟯ K ≤ 𝒮 (u + 5) := by
  obtain ⟨D, effective, deg_lt, subset⟩ := h.exists_pluricanonical_le_sections hn
  have le_deg : finrank k⟮φ⟯ K ≤ D.deg := Divisor.finrank_le_deg effective (subset form)
  omega

/-- On a plane model of size `𝒮 s`, let `n ≤ 𝒮 u` and `s ≤ u`. Then a basis of the regular forms of
weight `n` has at most `𝒮 (u + 5)` members, as `ℓ(D) ≤ deg D + 1` for an effective divisor `D`. -/
theorem rank_le {r : ℕ} {φ : Fin r → K} (hn : n ≤ 𝒮 u) (basis : IsPluricanonicalBasis k ξ.1 n φ)
    (le : s ≤ u := by omega) : r ≤ 𝒮 (u + 5) := by
  obtain ⟨D, effective, deg_lt, subset⟩ := h.exists_pluricanonical_le_sections hn
  have le_ell : r ≤ D.ell := basis.finrank_eq.ge.trans (Submodule.finrank_mono subset)
  have ell_le : D.ell ≤ D.deg + 1 := D.ell_le_deg_add_one effective
  omega

/-- **Bases of the regular forms are small.** On a plane model of size `𝒮 s`, let `n ≤ 𝒮 u` and
`s ≤ u`, and let the `φ a (dx)ⁿ` be a basis of the regular forms of weight `n`. Then the `φ a` are
quotients of integer polynomials of size `𝒮 (u + 15)` in the coordinates and a set `Z` of at most
`𝒮 (u + 20)` constants, as they are few functions of small degree. -/
theorem exists_forall_basis_mem_smallFractions {r : ℕ} {φ : Fin r → K} (hn : n ≤ 𝒮 u)
    (basis : IsPluricanonicalBasis k ξ.1 n φ) (le : s ≤ u := by omega) :
    ∃ Z : Finset k, Z.card ≤ 𝒮 (u + 20) ∧
      ∀ a, φ a ∈ smallFractions (𝒮 (u + 15)) (planeGenerators (Z : Set k) ξ.1 ξ.2) :=
  h.exists_forall_mem_smallFractions (by simpa using h.rank_le hn basis) fun a ↦
    h.finrank_le_of_mem_pluricanonical hn (basis.mem a)

variable [IsAlgClosed k'] [IsFunctionField k' K'] [IsTame k' ξ'.1]

/-- **Branch values pass to the second curve.** The two curves have one equation, in constants `a`
and `a'` with `(a, a') ∈ A`; these satisfy the same equations of size (degree and logarithmic
height) `𝒮 t`. The fields of constants are algebraically closed, and their characteristics are zero
or exceed the degree of `x`. Let distinct numbers `b i` include the finite branch values of the
coordinate `x` of the first curve, and let `(b i, b' i) ∈ A`. If `s + 700 ≤ t`, the `b' i` are
distinct and include the finite branch values of the coordinate `x'` of the second curve. -/
theorem isBranchSet {b : ι → k} {b' : ι → k'} (hb : ∀ i, (b i, b' i) ∈ A)
    (branch : IsBranchSet ξ.1 b) (le : s + 700 ≤ t := by omega) : IsBranchSet ξ'.1 b' where
  transcendental := h.transcendental.2
  injective i j eq := branch.injective ((h.sameSmallRelations.eq_iff_eq (hb i) (hb j)).2 eq)
  ordForm_diff_eq_zero {P'} finite' off' := by
    -- The counterpart `P` of `P'` is finite and off the `b i`.
    obtain ⟨P, order, same⟩ := h.exists_place_valuation_eq (s + 2) P'
    have finite : P.1 ξ.1 ≤ 1 := same sameFunction_fst ▸ finite'
    have off (i) : P ∉ fibre k ξ.1 (b i) := by
      rw [mem_fibre, same (sameFunction_fst.sub (.algebraMap (.of_mem (hb i))))]
      exact off' i
    exact order.symm.trans (branch.ordForm_diff_eq_zero finite off)

/-- Let `φ` and `φ'` be the values on the two curves of one quotient of integer polynomials of size
`𝒮 u` in the constants and coordinates, where `s ≤ u` and `u + 600 ≤ t`. If `φ (dx)ⁿ` is regular on
the first curve, then `φ' (dx)ⁿ` is regular on the second. -/
theorem mem_pluricanonical {φ : K} {φ' : K'} (hφ : SameFunction A ξ ξ' u φ φ')
    (regular : φ ∈ pluricanonical k ξ.1 n) (le : s ≤ u ∧ u + 600 ≤ t := by omega) :
    φ' ∈ pluricanonical k' ξ'.1 n := by
  refine Divisor.mem_sections.2 fun P' ↦ ?_
  obtain ⟨P, order, same⟩ := h.exists_place_valuation_eq u P'
  simpa [same hφ, order] using Divisor.mem_sections.1 regular P

/-- **The copy of a basis is a basis.** Let the two curves have one equation of size `𝒮 s`, in
constants that satisfy the same equations of size `𝒮 t`. Let the fields of constants be
algebraically closed, of characteristics zero or above the degree of `x`. Let the forms `φ a (dx)ⁿ`
be a basis of the regular forms of weight `n ≤ 𝒮 u` on the first curve. Let `φ a` be a rational
expression of size `𝒮 u` in the constants and coordinates, and `φ' a` the same expression on the
second curve. If `s ≤ u ≤ t - 1010`, the `φ' a (dx)ⁿ` are a basis of the regular forms of weight `n`
on the second curve. The numeral is not sharp. -/
theorem isPluricanonicalBasis {r : ℕ} {φ : Fin r → K} {φ' : Fin r → K'} (hn : n ≤ 𝒮 u)
    (same : ∀ a, SameFunction A ξ ξ' u (φ a) (φ' a)) (basis : IsPluricanonicalBasis k ξ.1 n φ)
    (le : s ≤ u ∧ u + 1010 ≤ t := by omega) : IsPluricanonicalBasis k' ξ'.1 n φ' := by
  -- The `φ' a` are few independent regular forms. It remains to show that they span.
  have few : r ≤ 𝒮 (u + 5) := h.rank_le hn basis
  replace same (a) := (same a).of_le (u := u + 5) le_self_add
  have regular (a) : φ' a ∈ pluricanonical k' ξ'.1 n := h.mem_pluricanonical (same a) (basis.mem a)
  have independent : LinearIndependent k' φ' :=
    h.linearIndependent (by small) same basis.linearIndependent
  refine ⟨independent,
    (Submodule.span_le.2 (range_subset_iff.2 regular)).antisymm fun ψ' form ↦ ?_⟩
  -- A regular form `ψ'` on the second curve has small degree.
  have deg : finrank k'⟮ψ'⟯ K' ≤ 𝒮 (u + 5) := h.swap.finrank_le_of_mem_pluricanonical hn form
  -- It corresponds, `20` steps of `𝒮` higher, to a function `ψ` on the first curve. This is a
  -- regular form, so it is a combination of the `φ a`.
  obtain ⟨B, subset, back, ψ, hψ⟩ := h.swap.exists_superset_sameFunction deg
  have mem : ψ ∈ Submodule.span k (range φ) :=
    basis.span_eq.ge (back.mem_pluricanonical hψ form)
  -- If `ψ'` were independent of the `φ' a`, then `ψ` would be independent of the `φ a`.
  by_contra notMem
  have more : LinearIndependent k (Fin.cons ψ φ : Fin (r + 1) → K) :=
    back.linearIndependent (by small) (Fin.cases hψ fun a ↦ (same a).symm.enlarge subset)
      (independent.finCons notMem)
  exact (linearIndependent_finCons.1 more).2 mem

/-- **A basis of small fractions has a copy.** If the members of a basis are fractions of size `𝒮 w`
in the coordinates and in constants that have partners in `A`, the same fractions in the partners
are a basis on the second curve. Here the weight `n` is at most `𝒮 u`, for a
level `u` with `w ≤ u` and `s ≤ u ≤ t - 1010`. -/
theorem exists_isPluricanonicalBasis {r w : ℕ} {φ : Fin r → K} (hn : n ≤ 𝒮 u) {S : Set k}
    (subset : S ⊆ Prod.fst '' A)
    (mem : ∀ a, φ a ∈ smallFractions (𝒮 w) (planeGenerators S ξ.1 ξ.2))
    (basis : IsPluricanonicalBasis k ξ.1 n φ) (le : w ≤ u ∧ s ≤ u ∧ u + 1010 ≤ t := by omega) :
    ∃ φ', IsPluricanonicalBasis k' ξ'.1 n φ' ∧ ∀ a, SameFunction A ξ ξ' u (φ a) (φ' a) := by
  choose φ' same using fun a ↦ h.exists_sameFunction (u := u) subset (mem a)
  exact ⟨φ', h.isPluricanonicalBasis hn same basis, same⟩

end IsPlaneModelPair

end Curve
