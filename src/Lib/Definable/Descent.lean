import Lib.Definable.SmallSet
import Lib.Field.Automorphism.Complex

/-!
# Galois descent of equations, with bounds on heights

This file shows that the equations of bounded degree of a Galois-stable set of algebraic points of
bounded height follow from equations of bounded size, however large the degrees of the points are.
The size of a polynomial bounds its degree and logarithmic height, and is measured in a fast-growing
sequence `σ`. Fix an index `s`; *small* means at most `σ (s + c)` for an explicit `c`. Let `ζ ∈ ℂ`
be an algebraic number of small degree and height, and take a set of vectors with at most `σ.dim s`
coordinates, algebraic of small height, that is stable under conjugation over `ℚ(ζ)`. A polynomial
of small degree through these points is a linear combination of small polynomials over `ℤ[ζ]`
through them (`mem_span_of_stable`). Indeed the linear relations among the monomials at the points
are spanned by relations with coefficients in `ℚ(ζ)`, and by Cramer's rule these have small height.
The result is used in `New.Mixed.ThetaModel.Effective`.

Reference: cf. Weil, The field of definition of a variety, Amer. J. Math. 1956.
-/

open MvPolynomial NumberField Set IntermediateField

namespace Size

variable {σ : GrowthScale} {s : ℕ} {κ : Type} [Fintype κ] {ζ : ℂ} {W : Set (κ → ℂ)}
  (hζ : ζ ∈ smallPolyRoots (σ s) ∅) (card : Fintype.card κ ≤ σ.dim s)
  (low : ∀ v ∈ W, ∀ i, IsAlgebraic ℚ (v i) ∧ absLogHeight₁ (v i) ≤ σ s)
  (stable : ∀ τ : ℂ ≃+* ℂ, τ ζ = ζ → ∀ v ∈ W, τ ∘ v ∈ W)
include hζ card low stable

/-- **Galois descent of equations, with bounds.** *Size* `g` means degree at most `g` and `ℓ¹`-norm
at most `2 ^ g`; `σ.dim ≤ σ` are fast-growing sequences. Let `ζ` be a root of a nonzero integer
polynomial of size `σ s`. Let `W` be a set of vectors with at most `σ.dim s` coordinates, algebraic
of height at most `σ s`, that is stable under conjugation over `ℚ(ζ)`. A polynomial `F` of degree at
most `σ s` that vanishes on `W` is a linear combination of integer polynomials of size `σ (s + 80)`
in the variables and `ζ` that vanish on `W` and involve only monomials of `F` (80 is not sharp). -/
theorem mem_span_of_stable {F : MvPolynomial κ ℂ} (deg : F.totalDegree ≤ σ s)
    (hF : F ∈ vanishingIdeal ℂ W) : F ∈ Submodule.span ℂ
      {G ∈ smallPolysOver (σ (s + 80)) {ζ} κ | G.support ⊆ F.support ∧ G ∈ vanishingIdeal ℂ W} := by
  -- View the small polynomials in the coordinates as functions on `W`. It suffices that their
  -- linear relations are spanned by those with small coefficients in `ℤ[ζ]`.
  set V := smallPolyValues (σ s) (range fun i (y : W) => y.1 i)
  suffices relations : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ (s + 78)) {ζ}) V from
    relations.mem_span_vanishingIdeal le_self_add card deg hF
  -- Let one function be a combination of independent ones `v j`, with coefficients `c j`.
  refine .of_definingConstants_subset (by small) ?_
  rintro _ ⟨m, hm, v, c, hv, free, mem, i, rfl⟩
  show c i ∈ smallFractions (σ (s + 75)) {ζ}
  -- The functions commute with conjugation. So the conjugates of the `c j` are coefficients too,
  -- and `c i` is a number `a` of `ℚ(ζ)`.
  have fixed (ρ : Gal(ℂ/ℚ⟮ζ⟯)) : ρ (c i) = c i := by
    refine Fintype.linearIndependent_iffₛ.1 free (ρ <| c ·) c (funext fun y => ?_) i
    let y' : W := ⟨ρ.symm ∘ y, stable ρ.symm (ρ.symm.commutes (AdjoinSimple.gen ℚ ζ)) y y.2⟩
    -- The functions `f` with `ρ (f y') = f y` form a ring `B`, which holds the coordinates.
    let B := ((ρ : ℂ →+* ℂ).comp (Pi.evalRingHom _ y')).eqLocus (Pi.evalRingHom (fun _ => ℂ) y)
    have commutes {f} (hf : f ∈ V) : ρ (f y') = f y :=
      (smallPolyValues_subset_subring (range_subset_iff.2 fun _ => ρ.apply_symm_apply _) hf : f ∈ B)
    simpa [commutes (hv _)] using commutes mem
  obtain ⟨a, a_eq : (a : ℂ) = c i⟩ := IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fixed
  -- Let `b` be the coordinates of points `J` at which the minor of the `v j` is not zero. By
  -- Cramer's rule `c i` is small over `b`.
  obtain ⟨J, ne⟩ := linearIndependent_iff_exists_det_ne_zero.1 free
  let b (p : Fin m × κ) := (J p.1).1 p.2
  have entry {f} (hf : f ∈ V) (l) : f (J l) ∈ smallPolyValues (σ (s + 2)) (range b) :=
    mem_smallPolyValues_of_le (map_mem_smallPolyValues (Pi.evalRingHom _ (J l))
      (forall_mem_range.2 fun j => mem_range_self (f := b) (l, j)) hf) le_self_add
  have cramer : c i ∈ smallPolyRoots (σ (s + 7)) (range b) :=
    mem_smallPolyRoots_of_linearIndependent
      (by simpa) (Matrix.linearIndependent_rows_of_det_ne_zero ne)
      (fun j => entry (hv j)) (by simpa using entry mem) i
  -- So its height is small.
  have b_le : affineAbsLogHeight b ≤ σ (s + 7) * σ s :=
    affineAbsLogHeight_le_mul (by small [hm]) fun p => (low _ (J p.1).2 p.2).2
  have height_le : absLogHeight₁ a ≤ σ (s + 11) := by
    grw [← absLogHeight₁_coe, a_eq, absLogHeight₁_le_of_mem_smallPolyRoots cramer
      fun p => (low _ (J p.1).2 p.2).1, b_le]
    small
  -- A number of small height and degree is small.
  obtain ⟨integral, degree⟩ :=
    finrank_adjoin_simple_le_of_mem_smallPolyRoots (k := ℚ) (empty_subset _) hζ
  have := adjoin.finiteDimensional integral
  have root : a ∈ smallPolyRoots (σ (s + 13)) ∅ :=
    mem_smallPolyRoots_empty_of_absLogHeight₁_le (degree.trans (by small)) height_le
  rw [← a_eq]
  exact mem_smallFractions_of_mem_adjoin_simple
    (smallPolyRoots_mono (by small) subset_rfl hζ) (algebraMap_mem_smallPolyRoots (c := a) root) a.2

end Size
