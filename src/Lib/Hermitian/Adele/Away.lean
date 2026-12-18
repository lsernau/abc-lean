import Lib.Combinatorics.CardBound
import Lib.Hermitian.Adele.Denominator
import Lib.Hermitian.Datum.Faithful
import Lib.Lie.Automorphism.Centralizer

/-!
# Adelic matrices away from `p`

This file defines the prime-to-`p` part of an invertible matrix over the finite adeles of `ℚ`. The
homomorphism `FiniteAdele.away p` replaces the component at the prime `p` by `1`, so that no
separate ring of adeles away from `p` is needed. A matrix has *level* `M` if it lies in `GL n ℤ̂`
and is `1` modulo `M`. For `away p a` this concerns only the components of `a` at the primes other
than `p`. The file is used in `New.Period`, for reduction modulo `p`.
-/

open Matrix

noncomputable section

namespace FiniteAdele

variable {n p l M : ℕ} [Fact p.Prime] [Fact l.Prime] {a b : GL (Fin n) FiniteAdele}

variable (p) in
/-- The prime-to-`p` part of an invertible adelic matrix: the matrix divided by its component at
`p`. So that component becomes `1`, and the others are unchanged. -/
def away : GL (Fin n) FiniteAdele →* GL (Fin n) FiniteAdele :=
  .mk' (fun a ↦ a * (placeAt p (localPart p a))⁻¹) fun _ _ ↦ ext_localPart fun l _ ↦ by
    obtain rfl | ne := eq_or_ne l p <;> simp [localPart_placeAt_of_ne, *]

theorem localPart_away_of_ne (ne : l ≠ p) : localPart l (away p a) = localPart l a := by
  simp [away, localPart_placeAt_of_ne l ne]

/-- A matrix whose component at `p` is `1` is its own prime-to-`p` part. -/
theorem away_eq_self (one : localPart p a = 1) : away p a = a := by simp [away, one]

/-- Two adelic matrices have the same prime-to-`p` part if and only if they have the same component
at every prime other than `p`. -/
theorem away_eq_away_iff : away p a = away p b ↔
    ∀ (l : ℕ) [Fact l.Prime], l ≠ p → localPart l a = localPart l b := by
  refine ⟨fun eq l _ ne ↦ ?_, fun eq ↦ ext_localPart fun l _ ↦ ?_⟩
  · rw [← localPart_away_of_ne ne, eq, localPart_away_of_ne ne]
  · obtain rfl | ne := eq_or_ne l p <;> simp [away, localPart_placeAt_of_ne, *]

/-- The prime-to-`p` part of `a` has level `M` if and only if, at each prime `l ≠ p`, the component
of `a` lies in `GL n ℤ_l` and is `1` modulo `M`. -/
theorem away_mem_congruenceSubgroup_iff : away p a ∈ congruenceSubgroup _ M ↔
    ∀ (l : ℕ) [Fact l.Prime], l ≠ p → localPart l a ∈ padicCongruenceSubgroup l M :=
  mem_congruenceSubgroup_iff_localPart.trans <| forall₂_congr fun l _ ↦ by
    obtain rfl | ne := eq_or_ne l p <;> simp [away, localPart_placeAt_of_ne, *]

theorem away_mem_congruenceSubgroup (ha : a ∈ congruenceSubgroup _ M) :
    away p a ∈ congruenceSubgroup _ M :=
  away_mem_congruenceSubgroup_iff.2 fun l _ _ ↦ mem_congruenceSubgroup_iff_localPart.1 ha l

end FiniteAdele
