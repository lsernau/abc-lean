import Lib.LinearAlgebra.Integral.IntegerMatrix

/-!
# Minkowski's lemma

This file proves Minkowski's lemma on matrices congruent to the identity, in a form for finite
orbits. Let `M ≥ 3` and let `A`, `B` be square matrices over a torsion-free ring that reduce to
the identity under a ring homomorphism to `ℤ / M`. A sequence of integer matrices with
`A Xₙ = Xₙ₊₁ B` and finitely many values is constant
(`Matrix.eq_of_finite_orbit`). The idea is that the increments `(Xₙ₊₁ - Xₙ) / M` form another such
orbit, with smaller entries. By induction it is constant. So the first orbit is a bounded
arithmetic progression, and is constant too.

It is used for matrices over `ℤ̂`, in `Lib.Abelian.Galois.Conjugation` and
`Lib.Hermitian.Adele.Marking`.

Reference: Minkowski, Zur Theorie der positiven quadratischen Formen, J. Reine Angew. Math. 101,
1887; Serre, Rigidité du foncteur de Jacobi d'échelon n ≥ 3, Sém. Cartan 13, 1960/61.
-/

/-- A bounded arithmetic progression of integers is constant. -/
theorem Int.eq_of_bounded_of_increments_eq {y : ℕ → ℤ} {d : ℤ} (step : ∀ n, y (n + 1) - y n = d)
    {b : ℕ} (le : ∀ n, (y n).natAbs ≤ b) (n : ℕ) : y n = y 0 := by
  -- It moves by a multiple of `N` in `N` steps, so by zero if `N` is large.
  have progression (n : ℕ) : y n - y 0 = n * d := by
    simp [← Finset.sum_range_sub y n, step]
  have zero : y (2 * b + 1) - y 0 = 0 := by
    refine eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, progression _⟩ ?_
    grw [natAbs_sub_le, le, le]
    omega
  rw [progression, mul_eq_zero_iff_left (by omega)] at zero
  simpa [zero, sub_eq_zero] using progression n

namespace Matrix

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommRing R] {M : ℕ}

/-- **Minkowski's lemma** over a torsion-free ring `R` with a reduction map to `ℤ / M`, `M ≥ 3`. Let
`A` and `B` be matrices over `R` that reduce to the identity. A sequence of integer matrices with
`A Xₙ = Xₙ₊₁ B`, an orbit of `X ↦ A X B⁻¹`, is constant if it has finitely many values. -/
theorem eq_of_finite_orbit [Fintype ι] [Fintype κ] [Module.IsTorsionFree ℤ R] (hM : 3 ≤ M)
    (reduce : R →+* ZMod M) {A : Matrix ι ι R} {B : Matrix κ κ R} (hA : A.map reduce = 1)
    (hB : B.map reduce = 1) {X : ℕ → Matrix ι κ ℤ} (finite : (Set.range X).Finite)
    (orbit : ∀ n, A * (X n).map ((↑) : ℤ → R) = (X (n + 1)).map ((↑) : ℤ → R) * B) (n : ℕ) :
    X n = X 0 := by
  -- Fix an entry, and induct on a bound `b` for it.
  ext i j
  obtain ⟨b, bound⟩ := (finite.image fun Y ↦ (Y i j).natAbs).bddAbove
  replace bound (n) : (X n i j).natAbs ≤ b := bound ⟨_, ⟨n, rfl⟩, rfl⟩
  clear finite
  induction b generalizing X n with
  | zero => grind
  | succ b ih =>
  -- The orbit is constant modulo `M`, and its increments divided by `M` form an orbit `D` again.
  have congruent (n) : ∃ D, X (n + 1) - X n = (M : ℤ) • D := map_zmod_eq_iff.1 <| by
    simpa [Matrix.map_mul, hA, hB, Function.comp_def] using congr(($(orbit n)).map reduce)
  choose D step using congruent
  let e : Matrix ι κ ℤ →+ Matrix ι κ R := (Int.castAddHom R).mapMatrix
  replace orbit (n) : A * e (X n) = e (X (n + 1)) * B := orbit n
  have multiple (n) : (M : ℤ) • (A * e (D n)) = (M : ℤ) • (e (D (n + 1)) * B) := by
    simp only [← Matrix.mul_smul A, ← Matrix.smul_mul _ _ B, ← map_zsmul, ← step, map_sub,
      Matrix.mul_sub, Matrix.sub_mul, orbit]
  -- Its entry has a smaller bound, so it is constant. So that of `X` is an arithmetic progression.
  replace step (n) : X (n + 1) i j - X n i j = M * D n i j := congr($(step n) i j)
  have smaller (n) : (D n i j).natAbs ≤ b := by
    have third : 3 * (D n i j).natAbs ≤ (X (n + 1) i j - X n i j).natAbs := by
      grw [step, Int.natAbs_mul, Int.natAbs_natCast, hM]
    grind [bound n, bound (n + 1)]
  have constant (n) : D n i j = D 0 i j :=
    ih (fun n ↦ smul_right_injective _ (by omega) (multiple n)) n smaller
  exact Int.eq_of_bounded_of_increments_eq (fun n ↦ by rw [step, constant]) bound n

end Matrix
