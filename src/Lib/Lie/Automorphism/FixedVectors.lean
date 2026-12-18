import Lib.Lie.Root.SplitElement
import Lib.Lie.Padic.Exponential
import Lib.Lie.Subalgebra.Reductive
import Lib.LinearAlgebra.Aeval

/-!
# The fixed vectors of an automorphism

This file gives a criterion for the projection onto the fixed vectors of an automorphism `g` of a
semisimple Lie algebra `𝔤` to be a polynomial in `g`. Here `𝔤 = L ⊗ k`, for a Lie lattice `L` with
nondegenerate Killing form and a field `k` of characteristic zero. If the centraliser of `g` fixes
no nonzero nilpotent element, then `(g - 1) ^ 2` and `g - 1` have the same kernel
(`IsKilling.isSemisimpleAtOne`). So `(g - 1) f(g) = 0` for a polynomial `f` with `f(1) = 1`, and
`f(g)` is that projection. The results are used in `New.Period.ToralLift`.

Reference: Borel, *Linear algebraic groups*, 2nd ed., 1991, §4 (Jordan decomposition).
-/

open Matrix Module.End Submodule Polynomial

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]

/-- The eigenvalue `1` of the matrix `g` is semisimple: `g - 1` kills what its square kills. This
holds for diagonalisable matrices and fails for unipotent ones other than `1`. -/
def Matrix.IsSemisimpleAtOne (g : Matrix ι ι k) : Prop :=
  ∀ y, (g - 1) *ᵥ (g - 1) *ᵥ y = 0 → (g - 1) *ᵥ y = 0

/-- Let the eigenvalue `1` of `g` be semisimple. Then `g f(g) = f(g)` for some polynomial `f`
with `f(1) = 1`. So `f(g)` is the projection onto the fixed vectors of `g` along the image of
`g - 1`. -/
theorem Matrix.IsSemisimpleAtOne.exists_mul_aeval_eq {g : Matrix ι ι k}
    (simple : g.IsSemisimpleAtOne) : ∃ f : k[X], f.eval 1 = 1 ∧ g * f.aeval g = f.aeval g := by
  -- Write the characteristic polynomial as `(X - 1) ^ m f` with `f(1) ≠ 0`. By Cayley–Hamilton
  -- `(g - 1) ^ m` kills the image of `f(g)`, hence so does `g - 1`.
  have kills (m : ℕ) (y) (zero : (g - 1) ^ m *ᵥ y = 0) : (g - 1) *ᵥ y = 0 := by
    induction m generalizing y with
    | zero => simp_all
    | succ m ih => exact simple y (ih _ (by rwa [mulVec_mulVec, ← pow_succ]))
  obtain ⟨f, eq, not_dvd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ g.charpoly_monic.ne_zero 1
  have ne : f.eval 1 ≠ 0 := mt dvd_iff_isRoot.2 not_dvd
  have zero (y) : (g - 1) *ᵥ f.aeval g *ᵥ y = 0 :=
    kills _ _ (by simpa [g.aeval_self_charpoly] using congr(aeval g $eq *ᵥ y).symm)
  have fixes : g * f.aeval g = f.aeval g :=
    ext_iff_mulVec.2 (by simpa [sub_mulVec, sub_mul, sub_eq_zero] using zero)
  exact ⟨C (f.eval 1)⁻¹ * f, by simp [ne], by simp [← Algebra.smul_def, fixes]⟩

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} [CharZero k] {g : GL (Fin n) k}

/-- **The eigenvalue `1` is semisimple.** Let `g` be an automorphism of `𝔤 = L ⊗ k`, for a Lie
lattice `L` with nondegenerate Killing form and `k` of characteristic zero. If the automorphisms
that commute with `g` fix no common nilpotent element but zero, then `g - 1` kills what its square
kills. -/
theorem IsKilling.isSemisimpleAtOne (hL : L.IsKilling) (no_nilpotent : ∀ e, IsNilpotent (L.ad k e) →
    (∀ z ∈ L.autGroup k, Commute z g → z.1 *ᵥ e = e) → e = 0) (hg : g ∈ L.autGroup k) :
    g.1.IsSemisimpleAtOne := by
  intro y zero
  -- The vector `x = g y - y` is fixed, so `g ^ m y = y + m x`.
  set x := (g.1 - 1) *ᵥ y with x_eq
  have fixed : g.1 *ᵥ x = x := by simpa [sub_mulVec, sub_eq_zero] using zero
  have moves : g.1 *ᵥ y = y + x := by simp [x_eq, sub_mulVec]
  have powers (m : ℕ) : g.1 ^ m *ᵥ y = y + (m : k) • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, fixed, moves, Nat.cast_succ]
      module
  have passes (m : ℕ) :
      g.1 ^ m * L.ad k y = L.ad k y * g.1 ^ m + (m : k) • (L.ad k x * g.1 ^ m) := by
    simpa [powers, add_mul] using pow_mem hg m y
  -- Write `1 = ∑ aᵢ g ^ (i + 1)`. Then `P = ∑ aᵢ / (i + 1) g ^ (i + 1)` plays the part of `log g`.
  obtain ⟨f, eq⟩ := Algebra.adjoin_mem_exists_aeval k _ g.inv_mem_adjoin
  let P := ∑ i ∈ .range (f.natDegree + 1), (f.coeff i / (i + 1 : ℕ)) • g.1 ^ (i + 1)
  have logarithm : ⁅P, L.ad k y⁆ = L.ad k x :=
    calc _ = L.ad k x * (g.1 * f.aeval g.1) := by
          simp [Ring.lie_def, P, passes, aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum,
            ← pow_succ', Finset.sum_add_distrib, smul_smul, -Nat.cast_add]
      _ = _ := by simp [eq]
  -- Project matrices to `ad 𝔤 ≅ 𝔤`, orthogonally for the trace form. The projection `c` of `P` has
  -- `[c, y] = x`, and the centraliser of `g` commutes with `ad c`, as it commutes with `P`.
  have perfect := hL.isUnit_killing k
  let c := L.killingProj k P
  have first : ⁅c, y⁆ = x := killingProj_lie_eq perfect logarithm.symm
  have central (z) (hz : z ∈ L.autGroup k) (with_g : Commute z g) : Commute z.1 (L.ad k c) :=
    have with_P : Commute z.1 P :=
      .sum_right _ _ _ fun _ _ ↦ (with_g.units_val.pow_right _).smul_right _
    (hz c).trans (by rw [← hz.killingProj_eq_mulVec perfect with_P.symm])
  -- In particular `g [c, y] = [c, g y]`, which says that `x = x + [c, x]`.
  have second : ⁅c, x⁆ = 0 := by
    simpa [← mulVec_mulVec, first, fixed, moves] using congr($(central g hg rfl) *ᵥ y)
  -- The centraliser also fixes the nilpotent part `e` of `c`. Hence `ad c` is semisimple.
  obtain ⟨s, e, parts, semisimple, nilpotent, polynomial, -⟩ :=
    hL.exists_eq_isSemisimple_add_isNilpotent c
  obtain rfl : e = 0 := no_nilpotent e nilpotent fun z hz with_g ↦
    hL.mulVec_eq_of_ad_mem_adjoin hz (central z hz with_g) polynomial
  obtain rfl : c = s := by simpa using parts
  simpa [first] using semisimple.apply_eq_zero_of_apply_apply (v := y) (by simp [first, second])

end LieLattice
