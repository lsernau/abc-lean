import Lib.Curve.Extension.BranchSet
import Lib.Curve.Determined.Forms
import Lib.Curve.PlaneModel.Small
import Lib.Curve.Residue.Repartition
import Lib.Curve.CanonicalNorm.Basic
import Lib.Curve.Extension.Constant
import Lib.Curve.Divisor.LinearSystem
import New.Curves.CanonicalClass.Cover.Defs

/-!
# First properties of branched covers

This file collects the elementary facts on the covers by which the folder `CanonicalClass` presents
a curve. Let `C` be a cover (`BranchedCover`): a function field `K / k` of genus at least two with a
map `x` to the line and constants `b i` that include its finite branch values. Sizes are bounded by
terms `𝒮 s` of the scale `𝒮`, and one step of the level `s` pays for a sum or a product of two
bounds (glossary in `Cover.Defs`).

Over an algebraically closed field of characteristic zero each nonconstant `x` gives a cover
(`exists_branchedCover_x_eq`). For the main result, a *log tangent vector* `u` gives
each `b i` a velocity `u i`, like `db/dt`. Its Kodaira–Spencer class sends `η (dx)²` to
`⟨u, η⟩ = ∑ u i · Res η dx`, with residues above `b i` (`branchPairing`). If `k` is an algebraic
closure of a field `F` of characteristic zero, the cover and `η` are defined over `F`, and `u` is
Galois equivariant, the Galois group fixes `⟨u, η⟩` (`IsDefinedOver.map_branchPairing`); so at a
prime a value below one is divisible by a uniformiser of `F` (`NumberField.LocalBound`).
-/

open IntermediateField Module MvPolynomial Set Curve Size

namespace CanonicalClass

section Existence

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsFunctionField k K]
  {x : K} (hg : 2 ≤ genus k K)
include hg

/-- Over an algebraically closed field of characteristic zero, each nonconstant function `x` on a
curve of genus at least two is the map to the line of a cover. -/
theorem exists_branchedCover_x_eq [CharZero k] (hx : Transcendental k x) :
    ∃ (N : ℕ) (C : BranchedCover k K N (genus k K)), C.x = x := by
  have := finiteDimensional_adjoin hx
  obtain ⟨y, primitive : k⟮x⟯⟮y⟯ = ⊤⟩ := Field.exists_primitive_element k⟮x⟯ K
  obtain ⟨N, b, isBranchSet, -⟩ := exists_isBranchSet hx
  exact ⟨N, { x, y, b, isBranchSet, two_le := hg, genus_eq := rfl
              adjoin_eq_top := adjoin_pair_eq_top_iff.2 primitive }, rfl⟩

end Existence

/-- In genus `g ≥ 2` the degree `2 g - 2` of the canonical class is nonnegative, as a real
number. -/
theorem two_mul_sub_two_nonneg {g : ℕ} (hg : 2 ≤ g) : (0 : ℝ) ≤ 2 * g - 2 := by
  linarith [show (2 : ℝ) ≤ g from mod_cast hg]

namespace BranchedCover

variable {k K : Type} [Field k] [Field K] [Algebra k K] {N g : ℕ}
  (C : BranchedCover k K N g)

/-- The function `x` is not constant. -/
theorem transcendental : Transcendental k C.x := C.isBranchSet.transcendental

/-- Let `K` arise from `K₀` by extending the constants from `F` to `k`. If `x` lies in `K₀`, it is
the image of an element that is transcendental over `F`. -/
theorem exists_transcendental {F K₀ : Type} [Field F] [Field K₀] [Algebra F K₀] [Algebra F k]
    [Algebra K₀ K] (h : IsConstantExtension F K₀ k K) (x_mem : C.x ∈ range (algebraMap K₀ K)) :
    ∃ x : K₀, Transcendental F x ∧ algebraMap K₀ K x = C.x :=
  have ⟨x, hx⟩ := x_mem
  ⟨x, .of_ringHom_of_comp_eq _ _ (hx ▸ C.transcendental) (RingHom.injective _) h.comp_eq.symm, hx⟩

include C in
/-- The curve has genus at least two. -/
theorem two_le_genus : 2 ≤ genus k K := C.two_le.trans C.genus_eq.ge

variable [IsFunctionField k K] [IsAlgClosed k]

/-! ### The Galois action -/

namespace IsDefinedOver

variable {C} {F K₀ : Type} [Field F] [Field K₀] [Algebra F K₀] [Algebra F k] [Algebra K₀ K]
  (h : C.IsDefinedOver F K₀)
include h

/-- **The Kodaira–Spencer pairing is rational.** Let `k` be an algebraic closure of `F`, of
characteristic zero, and let the cover come from a function field `K₀` over `F` (`IsDefinedOver`).
Let the automorphism `γ` of `k` over `F` map the velocity `u i` to `u j` whenever it maps the
constant `b i` to `b j`. Then `γ` fixes the pairing of `u` with `η (dx)²` for each `η` in `K₀`. -/
theorem map_branchPairing [CharZero k] [Algebra.IsAlgebraic F k] {u : Fin (N + 2) → k}
    (γ : k ≃ₐ[F] k) (equivariant : ∀ i j, γ (C.b i) = C.b j → γ (u i) = u j)
    (η : K₀) :
    γ (branchPairing C.x C.b u (algebraMap K₀ K η)) =
      branchPairing C.x C.b u (algebraMap K₀ K η) := by
  -- The automorphism permutes the branch values by some `τ`. It extends to `K`, so it permutes the
  -- residues in the same way, and the terms of the sum match along `τ`.
  choose τ branch_eq using h.galois_stable γ
  have injective : τ.Injective := fun i j eq ↦
    C.isBranchSet.injective (γ.injective (by rw [← branch_eq, ← branch_eq, eq]))
  obtain ⟨J, const, fixes⟩ := h.isConstantExtension.exists_ringEquiv_extends γ
  obtain ⟨x, x_eq⟩ := h.x_mem
  let residue (i) := fibreResidue C.x (C.b i) (algebraMap K₀ K η)
  have residue_perm (i) : γ (residue i) = residue (τ i) := by
    simpa [fixes, ← branch_eq] using
      (fibreResidue_map_ringEquiv C.transcendental (η := algebraMap K₀ K η) (c := C.b i) (γ := γ)
        const (x_eq ▸ fixes x)).symm
  rw [branchPairing_eq_sum, map_sum]
  refine Fintype.sum_bijective τ injective.bijective_of_finite _ _ fun i ↦ ?_
  show γ (u i * residue i) = u (τ i) * residue (τ i)
  rw [map_mul, equivariant i (τ i) (branch_eq i).symm, residue_perm]

end IsDefinedOver

end BranchedCover

end CanonicalClass
