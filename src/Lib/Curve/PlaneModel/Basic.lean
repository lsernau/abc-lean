import Definitions.Curve.PlaneModel
import Lib.CommAlg.Affine.GenericPoint
import Lib.Field.Transcendence.RelationDegree
import Lib.Polynomial.Derivative.Bivariate
import Lib.Curve.Extension.Fibre
import Lib.Curve.Extension.Centre
import Lib.Curve.Extension.Constant

/-!
# Plane models

This file relates the function field of a curve to the equation of an affine plane curve. Let `K/k`
be a field extension. If it is a function field of one variable, `x ∈ K` is nonconstant and `y ∈ K`,
then `G(x, y) = 0` for an irreducible polynomial `G` in `k[X, Y]` (`exists_isIrreducibleEquation`).
This irreducible equation is called a plane model of `K` if `K = k(x, y)` (`IsPlaneModel`).

By Gauss's lemma `G` divides every polynomial that vanishes at `(x, y)`
(`IsIrreducibleEquation.aeval_eq_zero_iff_dvd`), and its degree in `Y` is the degree of `y` over
`k(x)`. Conversely, every irreducible polynomial that involves `Y` is a plane model of some
field (`exists_isPlaneModel_of_irreducible`). Monic equations are treated in
`PlaneModel.Monic`, and bounds for the degree of `G` in `PlaneModel.Degree`.
-/

open IntermediateField Module MvPolynomial Polynomial.Bivariate

universe u

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Existence -/

/-- The elements `x` and `y` generate `K` over `k` if and only if `y` generates `K` over `k(x)`. -/
theorem adjoin_pair_eq_top_iff {x y : K} : k⟮x, y⟯ = ⊤ ↔ k⟮x⟯⟮y⟯ = ⊤ := by
  rw [← adjoin_simple_adjoin_simple, restrictScalars_eq_top_iff]

/-- An irreducible polynomial that involves `Y` is a plane model of some field. -/
theorem exists_isPlaneModel_of_irreducible {k : Type u} [Field k] {G : MvPolynomial (Fin 2) k}
    (irreducible : Irreducible G) (ne : G.degreeOf 1 ≠ 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (x y : K), IsPlaneModel G x y := by
  -- Take a generic point `(x, y)` of the prime ideal of the multiples of `G`.
  have := (Ideal.span_singleton_prime irreducible.ne_zero).2 irreducible.prime
  obtain ⟨K, _, _, w, top, ker⟩ := (Ideal.span {G}).exists_ker_aeval_eq
  obtain ⟨⟨x, y⟩, rfl : ![x, y] = w⟩ := (finTwoArrowEquiv K).symm.surjective w
  have relations (H) : aeval ![x, y] H = 0 ↔ G ∣ H := by
    rw [← Ideal.mem_span_singleton, ← ker, RingHom.mem_ker]
  have free : Transcendental k x := (AlgebraicIndependent.of_degreeOf_ne_zero
    (fun H ↦ (relations H).1) finSuccEquivLast.symm ne).transcendental 0
  exact ⟨K, _, _, x, y, ⟨irreducible, free, (relations G).2 dvd_rfl⟩,
    by rwa [Matrix.range_cons_cons_empty] at top⟩

/-- Two functions on a curve, the first of them nonconstant, satisfy an irreducible equation. -/
theorem exists_isIrreducibleEquation [IsFunctionField k K] {x : K} (hx : Transcendental k x)
    (y : K) : ∃ G, IsIrreducibleEquation (k := k) G x y := by
  -- The transcendence degree is one, so the relations form a nonzero prime ideal. It contains an
  -- irreducible polynomial.
  have dependent : ¬ AlgebraicIndependent k ![x, y] := fun free ↦ by
    simpa [IsFunctionField.trdeg_eq] using free.lift_cardinalMk_le_trdeg
  obtain ⟨G, G_mem, G_prime⟩ :=
    (RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot
      (mt algebraicIndependent_iff_ker_eq_bot.2 dependent)
  exact ⟨G, G_prime.irreducible, hx, G_mem⟩

/-! ### Properties of an equation -/

variable {G : MvPolynomial (Fin 2) k} {x y : K}

namespace IsIrreducibleEquation

variable (h : IsIrreducibleEquation G x y)
include h

/-- A polynomial vanishes at `(x, y)` if and only if it is a multiple of `G`. -/
theorem aeval_eq_zero_iff_dvd (H : MvPolynomial (Fin 2) k) : aeval ![x, y] H = 0 ↔ G ∣ H :=
  AlgebraicIndependent.aeval_eq_zero_iff_dvd (e := finSuccEquivLast.symm)
    (algebraicIndependent_unique_type_iff.2 h.transcendental) h.irreducible h.aeval_eq_zero H

/-- The pair `(x, y)` specializes to every zero `p` of `G` in a `k`-algebra: each polynomial over
`k` that vanishes at `(x, y)` vanishes at `p`. -/
theorem specializesOver_of_aeval_eq_zero {A : Type*} [CommRing A] [Algebra k A] {p : Fin 2 → A}
    (root : aeval p G = 0) :
    SpecializesOver k ![x, y] p :=
  fun H hH ↦ zero_dvd_iff.1 (root ▸ map_dvd _ ((h.aeval_eq_zero_iff_dvd H).1 hH))

/-- If `K / k` is a function field of one variable, each `k`-rational point `p` of the plane curve
`G = 0` is the pair of the values of `x` and `y` at a place, by Chevalley's theorem. -/
theorem exists_mem_fibre [IsFunctionField k K] {p : Fin 2 → k} (root : eval p G = 0) :
    ∃ P, ∀ i, P ∈ fibre k (![x, y] i) (p i) :=
  (Place.chevalley_exists_mem_fibre _ _ (h.specializesOver_of_aeval_eq_zero root)).imp
    fun P hP i ↦ by simpa using hP (X i)

/-- An irreducible equation involves the variable `Y`. -/
theorem degreeOf_ne_zero : G.degreeOf 1 ≠ 0 := by
  obtain ⟨irreducible, hx, root⟩ := h
  obtain ⟨H, rfl⟩ := (equivMvPolynomial k).surjective G
  rw [aeval_equivMvPolynomial, aevalAeval_eq_eval₂] at root
  rw [degreeOf_one_equivMvPolynomial]
  exact (H.natDegree_pos_of_eval₂_root (ne_zero_of_map irreducible.ne_zero) _ root
    (transcendental_iff.1 hx)).ne'

/-- An irreducible equation has positive total degree. -/
theorem totalDegree_pos : 0 < G.totalDegree :=
  h.degreeOf_ne_zero.pos.trans_le (degreeOf_le_totalDegree ..)

/-- The degree of `G` in `Y` is the degree of `y` over `k(x)`. -/
theorem natDegree_minpoly : (minpoly k⟮x⟯ y).natDegree = G.degreeOf 1 := by
  have others : Set.range (![x, y] ∘ finSuccEquivLast.symm ∘ some) = {x} := Set.range_unique
  rw [← others]
  exact AlgebraicIndependent.natDegree_minpoly_eq_degreeOf (e := finSuccEquivLast.symm)
    (algebraicIndependent_unique_type_iff.2 h.transcendental) h.irreducible h.aeval_eq_zero

/-- The second coordinate is algebraic over `k(x)`. -/
theorem isIntegral : IsIntegral k⟮x⟯ y :=
  minpoly.ne_zero_iff.1 fun zero ↦ h.degreeOf_ne_zero (by simp [← h.natDegree_minpoly, zero])

/-- The degree of `G` in `Y`, multiplied by `[K : k(x, y)]`, is `[K : k(x)]`. -/
theorem degreeOf_mul_finrank : G.degreeOf 1 * finrank k⟮x, y⟯ K = finrank k⟮x⟯ K := by
  rw [← h.natDegree_minpoly, ← adjoin.finrank h.isIntegral, ← adjoin_simple_adjoin_simple]
  have : Free k⟮x⟯ k⟮x⟯⟮y⟯ := .of_divisionRing ..
  exact finrank_mul_finrank k⟮x⟯ k⟮x⟯⟮y⟯ K

/-- An irreducible equation may be multiplied by a nonzero constant. -/
theorem C_mul {c : k} (hc : c ≠ 0) : IsIrreducibleEquation (C c * G) x y :=
  { h with
    irreducible := (irreducible_isUnit_mul (hc.isUnit.map C)).2 h.irreducible
    aeval_eq_zero := by simp [h.aeval_eq_zero] }

/-- If `y` is transcendental too, then `G(Y, X)` is an irreducible equation between `y` and `x`. -/
theorem swap (hy : Transcendental k y) : IsIrreducibleEquation (rename (Equiv.swap 0 1) G) y x where
  irreducible := h.irreducible.map (renameEquiv k (Equiv.swap 0 1))
  transcendental := hy
  aeval_eq_zero := by rw [aeval_rename, Matrix.cons_cons_comp_swap_zero_one, h.aeval_eq_zero]

end IsIrreducibleEquation

/-! ### Properties of a plane model -/

namespace IsPlaneModel

variable (h : IsPlaneModel G x y)
include h

/-- If `(r, s)` is a generic point of the plane curve `G = 0` in a field `L`, then an embedding of
`K = k(x, y)` in `L` takes `x` to `r` and `y` to `s`. -/
theorem exists_algHom {L : Type*} [Field L] [Algebra k L] {r s : L}
    (generic : IsIrreducibleEquation G r s) : ∃ ι : K →ₐ[k] L, ι x = r ∧ ι y = s := by
  -- Each of the two generic points specializes to the other.
  obtain ⟨ι, hι⟩ :=
    (h.specializesOver_of_aeval_eq_zero generic.aeval_eq_zero).exists_algHom_comp_eq
      (generic.specializesOver_of_aeval_eq_zero h.aeval_eq_zero)
      (by rw [Matrix.range_cons_cons_empty, h.adjoin_eq_top])
  exact ⟨ι, congrFun hι 0, congrFun hι 1⟩

/-- An isomorphism of fields over `k` carries a plane model to one with the same equation. -/
theorem map {L : Type*} [Field L] [Algebra k L] (e : K ≃ₐ[k] L) : IsPlaneModel G (e x) (e y) where
  irreducible := h.irreducible
  transcendental := (isAlgebraic_algHom_iff e.toAlgHom e.injective).not.2 h.transcendental
  aeval_eq_zero := by
    have value := congrArg e.toAlgHom h.aeval_eq_zero
    rwa [comp_aeval_apply, map_zero, ← FinVec.etaExpand_eq fun _ ↦ _] at value
  adjoin_eq_top := by
    simpa [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] using
      congrArg (IntermediateField.map e.toAlgHom) h.adjoin_eq_top

/-- In characteristic zero, if the equation of a plane model is irreducible over the algebraic
closure of `k` in `K`, then `k` is algebraically closed in `K`. -/
theorem isIntegrallyClosedIn_of_irreducible_map [CharZero k]
    (irreducible : Irreducible (G.map (algebraMap k (algebraicClosure k K)))) :
      IsIntegrallyClosedIn k K := by
  -- `G` is an irreducible equation over the algebraic closure `E` of `k` in `K`, and the conjugates
  -- of `(x, y)` over `k` are zeros of it.
  let E := algebraicClosure k K
  have equation : IsIrreducibleEquation (G.map (algebraMap k E)) x y :=
    ⟨irreducible, h.transcendental.extendScalars E, (aeval_map_algebraMap ..).trans h.aeval_eq_zero⟩
  have conjugate (g : K →ₐ[k] AlgebraicClosure K) : SpecializesOver E ![x, y] (g ∘ ![x, y]) :=
    equation.specializesOver_of_aeval_eq_zero
      ((aeval_map_algebraMap ..).trans (SpecializesOver.algHom_comp _ g G h.aeval_eq_zero))
  have top : adjoin k (Set.range ![x, y]) = ⊤ := by
    rw [Matrix.range_cons_cons_empty, h.adjoin_eq_top]
  exact .of_forall_specializesOver_conjugate E (.id ..) top conjugate

/-- The degree of `K` over `k(x)` is the degree of `G` in `Y`. -/
theorem finrank_eq_degreeOf : finrank k⟮x⟯ K = G.degreeOf 1 := by
  rw [← h.degreeOf_mul_finrank, h.adjoin_eq_top, IntermediateField.finrank_top, mul_one]

/-- The degree `[K : k(x)]` is at most the total degree of the equation. -/
theorem finrank_le_totalDegree : finrank k⟮x⟯ K ≤ G.totalDegree :=
  h.finrank_eq_degreeOf.trans_le (degreeOf_le_totalDegree G 1)

/-- A field with a plane model is finite over `k(x)`. -/
theorem finiteDimensional : FiniteDimensional k⟮x⟯ K :=
  .of_finrank_pos (by grind [h.finrank_eq_degreeOf, h.degreeOf_ne_zero])

/-- The powers `y ^ j` with `j < [K : k(x)]` are linearly independent over `k(x)`. -/
theorem linearIndependent_pow :
    LinearIndependent k⟮x⟯ fun j : Fin (finrank k⟮x⟯ K) ↦ y ^ (j : ℕ) := by
  rw [h.finrank_eq_degreeOf, ← h.natDegree_minpoly]
  exact _root_.linearIndependent_pow y

/-- Over a perfect field, a field with a plane model is a function field of one variable. -/
theorem isFunctionField [PerfectField k] : IsFunctionField k K :=
  have := h.finiteDimensional
  .of_finiteDimensional h.transcendental

end IsPlaneModel

end Curve
