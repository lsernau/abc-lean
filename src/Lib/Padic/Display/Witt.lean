import Lib.Chevalley.Witt.Lattice
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.Padic.Display.Ordinary

/-!
# Displays over the Witt vectors of a `p`-adic place

This file translates between two descriptions of matrices over `K = W[1 / p]`: as a valued field,
and as `W ⊗ ℚ`. Here `v` is a `p`-adic place of `ℂ` (an isomorphism of `ℂ` with `ℂ_p`), `W` is the
ring of Witt vectors of its residue field, with Frobenius `σ`, and `H` is a split semisimple Lie
algebra over `ℤ` with a minuscule cocharacter `μ`.

An automorphism of `H` over `K` is one over `W` if and only if it and its inverse have entries in
`W` (`MinusculeChevalleyLattice.mem_integralAutGroup_iff`). Let the matrix `b` over `K` define the
isocrystal `b σ`, and let `g` be a *Hodge frame* for it: an automorphism of `H` over `K` such that
`g⁻¹ b σ(g)` lies in `G(W) μ(p)` for the identity component `G` of the automorphism group. Then
`g⁻¹ b σ(g)` is a *display* over `W`, an invertible matrix over `W` times `μ(p)`
(`MinusculeChevalleyLattice.IsHodgeFrame.isDisplay`). The lattices of the Hodge frames in `G(K)`
form the affine Deligne–Lusztig set `X_μ(b)`. `New.Period.Display` and `New.Period.ToralLift` use
these lemmas to pass between lattices in an isocrystal and displays.

Reference: Chen, Kisin, Viehmann, *Connected components of affine Deligne–Lusztig varieties in mixed
characteristic*, 2013, introduction.
-/

open Matrix

variable {n dim p N : ℕ} [Fact p.Prime] {v : PadicPlace p} {g b : GL (Fin n) v.WittField}

namespace PadicPlace

@[simp] theorem rationalize_subtype :
    v.ring.subtype.rationalize = .id ℂ := RingHom.rationalize_eq_of_map_algebraMap fun _ ↦ rfl

/-- Embed `K` in `ℂ` by the place `v`. The entries of a matrix `g` over `K` and of its inverse have
absolute value at most `p ^ N` if and only if `p ^ N g` and `p ^ N g⁻¹` have entries in `W`. -/
theorem isBoundedWithInverse_toComplexGL_iff :
    v.abs.IsBoundedWithInverse (p ^ N) (v.toComplexGL g) ↔ g.IsIntegralUpToPow p N v.Witt := by
  have entry (a : v.WittField) :
      v.abs (v.ofWittField a) ≤ p ^ N ↔ p ^ N • a ∈ (algebraMap v.Witt v.WittField).range := by
    simp [abs_le_pow_iff, ← wittIntegers_eq_range, wittIntegers]
  simp only [v.abs.isBoundedWithInverse_iff (by positivity : 0 ≤ (p : ℝ) ^ N), forall_and]
  exact and_congr (forall₂_congr fun _ _ ↦ entry _) (forall₂_congr fun _ _ ↦ entry _)

/-- A matrix `g` over `K` and its inverse have entries in `W` if and only if `g` comes from an
invertible matrix over `W`. -/
theorem mem_generalLinear_wittIntegers_iff :
    g ∈ v.wittIntegers.generalLinear (Fin n) ↔ ∃ u : GL (Fin n) v.Witt, u.rationalize = g := by
  -- The ring of integers of `K` is the image of `W`.
  rw [wittIntegers_eq_range, Subring.mem_generalLinear_range_iff (IsFractionRing.injective ..)]

end PadicPlace

namespace MinusculeChevalleyLattice

variable {H : MinusculeChevalleyLattice n dim}

/-- A matrix `g` over `K` comes from an automorphism of the Lie algebra over `W` if and only if it
is an automorphism over `K` and both `g` and `g⁻¹` have entries in `W`. -/
theorem mem_integralAutGroup_iff :
    g ∈ H.integralAutGroup v.Witt ↔ g ∈ H.autGroup v.WittField ∧ g ∈ v.wittIntegers.generalLinear
    (Fin n) := by
  rw [v.mem_generalLinear_wittIntegers_iff, ← MonoidHom.mem_range]
  simpa only [MonoidHom.range_eq_map, inf_top_eq] using! mem_mapRat_inf_iff (A := v.Witt) (S := ⊤)

/-- **In a Hodge frame the isocrystal is a display.** If `g` is a Hodge frame for `b` and `μ`, then
`g⁻¹ b σ(g)` is an invertible matrix over `W` times `μ(p)`. -/
theorem IsHodgeFrame.isDisplay (frame : H.IsHodgeFrame v b g) :
    H.IsDisplay p v.Witt (g⁻¹ * b * v.frobeniusGL g) :=
  (v.mem_generalLinear_wittIntegers_iff.1 frame.mul_mem.2).imp
    fun _ eq ↦ eq_mul_of_mul_inv_eq eq.symm

end MinusculeChevalleyLattice
