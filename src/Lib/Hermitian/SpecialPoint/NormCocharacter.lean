import Lib.ClassField.Generator
import Lib.Lie.Padic.Group
import Lib.Padic.Place.Decomposition
import Lib.Hermitian.SpecialPoint.FrameAtPoint

/-!
# Local behaviour of the norm of a cocharacter

This file constructs rational automorphisms that fix a special point and have, at each prime, the
behaviour of the reflex norm of a generator of a split prime, or of the norm of any cocharacter of a
maximal torus through the point. The torus is diagonalised by a frame `F` at the point, an
isomorphism of a split Lie algebra with `𝔤_ℂ` whose matrix is `F.P`. Let `ν` be a coweight, `h` the
corresponding element of the torus, `E` a number field that holds all entries of `F.P`, and
`N(π) = ∏ φ(π^h)`, over the complex embeddings `φ` of `E`. Let `E` embed in `ℚ_p`, and let `π`
generate the corresponding prime and be congruent to one modulo a given integer.

All conjugates of `h` are coweights of the frame, so `N(π)` is diagonal in it, and its eigenvalues
are monomials in the conjugates of `π`. Hence at `p` its eigenvalues have the absolute values of
those of `ν(p)`, and at the primes `q ≠ p` they are congruent to one modulo that integer. The
theorems state only that some rational automorphism has such properties
(`exists_eq_conjDiagonal_prod`, `SizeLE.exists_eq_conjDiagonal_abs_eq`); `N(π)` is the witness.
This serves split primes in `GoodPrimes.Main`.

Reference: for the reflex norm, Deligne, Travaux de Shimura, 1971; Binyamini, Schmidt, Yafaev, Lower
bounds for Galois orbits of special points on Shimura varieties: a point-counting approach, 2023,
§2.
-/

open Matrix NumberField

namespace HermitianDatum.FrameAtPoint

variable {n : ℕ} {D : HermitianDatum n} {F : D.FrameAtPoint} {E : IntermediateField ℚ ℂ}

/-- If the frame has size at most `g` and `2 ^ g ≤ B`, then at every `q`-adic place of `ℂ` the
entries of its matrix and of the inverse have absolute value at most `|B!|⁻¹`: the factorial clears
their denominators. -/
theorem SizeLE.isBoundedWithInverse {g B q : ℕ} [Fact q.Prime] (size : F.SizeLE g)
    (large : 2 ^ g ≤ B)
    (w : PadicPlace q) : w.abs.IsBoundedWithInverse (w.abs B.factorial)⁻¹ F.P := by
  have bound {a : ℂ} (small : a ∈ Size.smallPolyRoots g ∅) : w.abs a ≤ (w.abs B.factorial)⁻¹ := by
    obtain ⟨N, pos, le, integral⟩ := Size.exists_le_two_pow_isIntegral_natCast_mul small
    exact (w.abs_le_inv_of_isIntegral pos integral).trans
      (w.inv_abs_le_of_dvd (Nat.dvd_factorial pos (le.trans large)) B.factorial_pos)
  exact (w.abs.isBoundedWithInverse_iff (by positivity)).2 fun i j ↦
    ⟨bound (size.frame i j), bound (size.frame_inv i j)⟩

variable [NumberField E]

/-- **A rational automorphism with monomial eigenvalues.** Let the columns of `F.P` be a Chevalley
basis of the Lie algebra of `D` with entries in the number field `E`, let `ν` be a coweight and `u`
a nonzero element of `E`. Some rational automorphism `γ` fixes the base point and is diagonal in
that basis.
Its entries are monomials in the conjugates of `u`, in which the exponent of `u` itself is the
degree for `ν`. The proof takes for `γ` the norm, the product of the conjugates of `ν(u)`. -/
theorem exists_eq_conjDiagonal_prod (mem : ∀ i j, F.P.1 i j ∈ E) (ν) (u : Eˣ) :
    ∃ (γ : D.rationalGroup) (k : Fin n → (E →+* ℂ) → ℤ), γ.1 • D.base = D.base ∧
      (∀ i, k i (algebraMap E ℂ) = F.H.degree ν i) ∧
      γ.1.1.map (↑) = conjDiagonal F.P fun i ↦ ∏ φ, φ u.1 ^ k i φ := by
  -- The coweight `ν` is a cocharacter `h` of the torus over `E`.
  let h (i) : E := ⟨_, F.coweight_apply_mem mem ν i⟩
  have hh : h ∈ D.cocharacters (F.𝔱.piBaseChange E) :=
    (comp_mem_cocharacters_iff (algebraMap E ℂ)).1 (F.coweight_mem_cocharacters ν)
  obtain ⟨fixes, rational⟩ := F.isTorusAt.torusNorm_fixes hh u
  -- The conjugates `φ(h)` are coweights `μ φ` too, so the basis vectors are common eigenvectors.
  have conj (φ) := (comp_mem_cocharacters_iff φ).2 hh
  choose μ eq using fun φ ↦ F.exists_eq_coweight (F.cartan_eq.ge (conj φ).1) (conj φ).2
  obtain rfl : μ (algebraMap E ℂ) = ν := F.coweight_injective (eq _).symm
  have degree (i) (φ : E →+* ℂ) : F.φ.col i ∈ D.degreePart (φ ∘ h) (F.H.degree (μ φ) i) := by
    rw [eq]
    exact F.col_mem_degreePart
  exact ⟨⟨D.torusNorm h u, rational⟩, fun i φ ↦ F.H.degree (μ φ) i, fixes, fun _ ↦ rfl,
    eq_conjDiagonal fun i ↦ F.isTorusAt.torusNorm_mulVec hh u (degree i)⟩

/-- **A rational automorphism with the local behaviour of the norm.** Let the entries of the matrix
`F.P` of the Chevalley basis and of its inverse be roots of nonzero integer polynomials of degree
at most `g` and `ℓ¹`-norm at most `2 ^ g ≤ B`, so that `B!` clears their denominators. Let `E` hold
the entries of `F.P` and lie in the copy of `ℚ_p` given by the place `v` over `p`, and let `π ≡ 1`
modulo `m (B!)²` generate the prime of `E` below `v`.
For each coweight `ν` some rational automorphism `γ` fixes the base point and is diagonal
in the basis. At `v` its eigenvalues have the absolute values of those of `ν(p)`, and at every prime
`q ≠ p` it is congruent to one modulo `m`. -/
theorem SizeLE.exists_eq_conjDiagonal_abs_eq {g B p m : ℕ} [Fact p.Prime] {v : PadicPlace p}
    {π : Eˣ} (size : F.SizeLE g) (large : 2 ^ g ≤ B) (mem : ∀ i j, F.P.1 i j ∈ E)
    (hπ : IsPrimeGeneratorOneMod v (m * B.factorial ^ 2) π) (ν) :
    ∃ (γ : D.rationalGroup) (d : Fin n → ℂ), γ.1 • D.base = D.base ∧
      γ.1.1.map (↑) = conjDiagonal F.P d ∧ (∀ i, v.abs (d i) = v.abs p ^ F.H.degree ν i) ∧
      ∀ (q) [Fact q.Prime], q ≠ p →
        (padicAbs q).matrixNorm (γ.1.1.map (↑) - 1) ≤ ‖(m : ℚ_[q])‖ := by
  -- Take the product of the conjugates of `ν(π)`, with the eigenvalues `d i`.
  obtain ⟨γ, k, fixes, degree, eq⟩ := exists_eq_conjDiagonal_prod mem ν π
  set d := fun i ↦ ∏ φ : E →+* ℂ, φ π.1 ^ k i φ
  refine ⟨γ, d, fixes, eq, fun i ↦ degree i ▸ hπ.abs_prod_zpow (k i), fun q _ ne ↦ ?_⟩
  -- At a place `w` over `q` the eigenvalues are close to one, and the frame is bounded.
  obtain ⟨w⟩ : Nonempty (PadicPlace q) := inferInstance
  have close : w.abs.matrixNorm (diagonal (d - 1)) ≤ w.abs (m * B.factorial ^ 2 : ℕ) :=
    (w.abs.matrixNorm_le_iff (w.abs.nonneg _)).2 fun i j ↦ by
      grw [← hπ.abs_prod_zpow_sub_one_le w ne (k i), diagonal_apply]
      split_ifs <;> simp [d]
  have bounded := size.isBoundedWithInverse large w
  calc _ = w.abs.matrixNorm (conjDiagonal F.P (d - 1)) := by
        simp [← w.matrixNorm_map_ofPadic, ← eq, Matrix.map_sub, Function.comp_def]
    _ ≤ (w.abs B.factorial)⁻¹ * w.abs (m * B.factorial ^ 2 : ℕ) * (w.abs B.factorial)⁻¹ :=
        bounded.matrixNorm_conj_le close
    _ = ‖(m : ℚ_[q])‖ := by simp [← w.abs_ofPadic, sq, mul_left_comm, B.factorial_ne_zero]

end HermitianDatum.FrameAtPoint
