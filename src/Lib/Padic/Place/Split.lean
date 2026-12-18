import Lib.Arithmetic.FewPrimes
import Lib.Elimination.Root.Basic
import Lib.Padic.Place.Decomposition

/-!
# Places at which number fields split

This file makes precise the phrase "at all places that split in a large enough number field". A
place `v` of `ℂ` over a prime `l` is an isomorphism `ℂ ≃ ℂ_l`, and so gives a copy of `ℚ_l` in `ℂ`.
The condition `v.SplitsSmallPolynomials g` says that the copy of `ℤ_l` contains all roots of the
nonzero integer polynomials of size `g`: of degree at most `g`, with coefficients whose absolute
values add up to at most `2 ^ g`. For an increasing sequence of bounds `σ` (`GrowthScale`), the
condition with `g = σ (s + 3)` forces `σ s < l` (`SplitsSmallPolynomials.lt_prime`), because
`1 / l ∉ ℤ_l`. It is used in `New.Period` to choose the primes at which integral models and Galois
images are studied.
-/

open Size

namespace PadicPlace

section Roots

variable {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {σ : GrowthScale} {s t : ℕ}

/-- If the numbers in `S` lie in `ℤ_p`, the field that they generate lies in `ℚ_p`. -/
theorem mem_range_of_mem_adjoin {S : Set ℂ} (padic : ∀ a ∈ S, a ∈ v.padicInt) {a}
    (ha : a ∈ IntermediateField.adjoin ℚ S) : a ∈ v.ofPadic.range :=
  IntermediateField.adjoin_le_subfield ℚ S (K := v.ofPadic.fieldRange)
    (Set.range_subset_iff.2 (SubfieldClass.ratCast_mem _))
    (fun a mem ↦ padicInt_le_range (padic a mem)) ha

/-- The inverse of a natural number at most `2 ^ σ s` is a root of size `σ (s + 3)`. -/
theorem _root_.Size.inv_natCast_mem_smallPolyRoots {N : ℕ} (le : N ≤ 2 ^ σ s) :
    (N : ℂ)⁻¹ ∈ smallPolyRoots (σ (s + 3)) ∅ :=
  inv_mem_smallPolyRoots
    (mem_smallPolyRoots_of_mem_smallPolyValues (natCast_mem_smallPolyValues_of_le_two_pow le))

variable (v) in
/-- The copy of `ℤ_p` in `ℂ` given by the place contains all roots of the nonzero integer
polynomials of degree at most `g` whose coefficients have absolute values adding up to at most
`2 ^ g`. So `p` is large and splits completely in the number field that these roots generate. -/
def SplitsSmallPolynomials (g : ℕ) : Prop := smallPolyRoots g ∅ ⊆ (v.padicInt : Set ℂ)

theorem SplitsSmallPolynomials.mono (split : v.SplitsSmallPolynomials (σ t)) (le : s ≤ t) :
    v.SplitsSmallPolynomials (σ s) :=
  (smallPolyRoots_mono (σ.mono le) subset_rfl).trans split

/-- Let `σ` be a scale, an increasing sequence of bounds (`GrowthScale`), and let `s + 3 ≤ t`. If
the copy of `ℤ_p` contains the roots of all nonzero integer polynomials of degree at most `σ t` and
`ℓ¹`-norm at most `2 ^ σ t`, then `σ s < p`: else `1 / p` is such a root. -/
theorem SplitsSmallPolynomials.lt_prime (split : v.SplitsSmallPolynomials (σ t)) (le : s + 3 ≤ t) :
    σ s < p := by
  by_contra! small
  have ⟨integral, _⟩ := split.mono le (inv_natCast_mem_smallPolyRoots (σ.le_two_pow_of_le small))
  exact (v.inv_natCast_mem_iff (NeZero.ne p)).1 integral dvd_rfl

end Roots

/-- A finite place of `ℂ`: a prime `l` together with a place of `ℂ` over it. This gathers the places
over all primes in one type. -/
structure WithPrime where
  /-- The prime. -/
  l : ℕ
  [prime : Fact l.Prime]
  /-- The place of `ℂ` over `l`. -/
  v : PadicPlace l

attribute [instance] WithPrime.prime

/-- There is a place over a prime other than `p`. -/
theorem WithPrime.exists_ne (p : ℕ) : ∃ w : WithPrime, w.l ≠ p := by
  obtain ⟨l, prime, lt⟩ := Nat.infinite_setOfPred_prime.exists_gt p
  have : Fact l.Prime := ⟨prime⟩
  exact ⟨⟨l, chosen l⟩, lt.ne'⟩

end PadicPlace
