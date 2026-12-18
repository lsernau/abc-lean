import Lib.Elimination.Variety.Component
import Lib.Elimination.Size
import Lib.Projective.Variety
import Lib.Field.PointSpecialization

/-!
# Finiteness of sets of points of a variety

This file has two criteria for a set of points over a field `R` to be finite. A set of points of
projective space in one chart is finite if the tuples of their affine coordinates lie in a finite
set (`Set.Finite.setOf_rep_div_mem`). Let `I` be an ideal of polynomials over a subfield `k`. If
each irreducible closed subset of the variety of `I` has finitely many points off some smaller one,
the variety has finitely many points (`Ideal.finite_zeroLocus_of_forall_isPrime`), by Noetherian
induction. This is used for varieties of general type in `New.GeneralType`.
-/

open MvPolynomial

variable {k R ι : Type} [Field k] [Field R] [Algebra k R]

/-- Only finitely many points of projective space lie in the chart `o` and have their tuple of
affine coordinates in a given finite set. -/
theorem Set.Finite.setOf_rep_div_mem {A : Set (ι → R)} (hA : A.Finite) (o : ι) :
    {y : Projectivization R (ι → R) | y.rep o ≠ 0 ∧ (y.rep · / y.rep o) ∈ A}.Finite := by
  refine .of_injOn (fun _ ↦ And.right) (fun y ⟨ne, _⟩ y' _ eq ↦ ?_) hA
  rw [← y.mk_rep, ← y'.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨y.rep o / y'.rep o, funext fun i ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← congrFun eq i, div_mul_cancel₀ _ ne]

/-- **Finiteness by Noetherian induction.** Suppose that for each prime ideal `𝔭 ⊇ I` there is a
polynomial `P ∉ 𝔭` such that finitely many zeros of `𝔭` over `R` lie off `P = 0`. Then `I` has
finitely many zeros over `R`. -/
theorem Ideal.finite_zeroLocus_of_forall_isPrime [Finite ι] {I : Ideal (MvPolynomial ι k)}
    (finite : ∀ 𝔭, 𝔭.IsPrime → I ≤ 𝔭 → ∃ P ∉ 𝔭, {y ∈ zeroLocus R 𝔭 | aeval y P ≠ 0}.Finite) :
    (zeroLocus R I).Finite := by
  -- By induction finitely many zeros of `I` lie on `P = 0`, for each `P ∉ I`.
  induction I using IsNoetherian.induction with | _ I ih
  have on {P} (notMem : P ∉ I) : {y ∈ zeroLocus R I | aeval y P = 0}.Finite :=
    (ih (I ⊔ Ideal.span {P}) (by simpa) fun 𝔭 prime ↦ finite 𝔭 prime ∘ le_sup_left.trans).subset
      fun y ⟨hy, root⟩ ↦ sup_le (c := RingHom.ker (aeval y)) hy (by simpa)
  by_cases prime : Ideal.IsPrime I
  · obtain ⟨P, notMem, off⟩ := finite I prime le_rfl
    exact ((on notMem).union off).subset (by grind)
  -- If `I` is not prime, its zeros lie on `P = 0` or `Q = 0` for some `P, Q ∉ I` with `P Q ∈ I`.
  obtain rfl | ⟨P, hP, Q, hQ, mem⟩ := Ideal.not_isPrime_iff.1 prime
  · simp
  · exact ((on hP).union (on hQ)).subset fun y hy ↦ by grind [hy _ mem]
