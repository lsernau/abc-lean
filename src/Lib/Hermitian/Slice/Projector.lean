import Lib.LinearAlgebra.PositiveForm.Determinant
import Lib.Hermitian.Datum.Image

/-!
# The orthogonal projection onto a normalised subalgebra

This file studies the denominator of a rational subalgebra, the measure of its arithmetic
complexity. Let `U` be a rational subalgebra of the Lie algebra of the datum `D`, normalised by a
point `y` of the domain. Its denominator `D.den U` is the common denominator of the matrix
`D.proj U` of the projection onto `U` that is orthogonal for the Killing form. Integral
isomorphisms of data preserve denominators (`IsMorphism.den_smul`).
A point normalises only finitely many subalgebras of a given denominator
(`finite_setOf_isNormalisedSubalgebra_den_eq`): the projection is also orthogonal for the positive
definite Hodge form at `y`, so its numerator has bounded entries. `Lib.Hermitian.Slice.Denominator`
makes such bounds quantitative. The file also defines the commutant in `𝔤` of a matrix; that of
the projection onto `U` is the normaliser of `U` (`LieLattice.commutant_proj`).
-/

open Matrix

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {U : Submodule ℚ (Fin n → ℚ)}

/-- The matrix of the Killing form over any ring is the image of its matrix over `ℤ`. -/
theorem map_intCast_killing (R : Type) [CommRing R] : (L.killing ℤ).map (↑) = L.killing R :=
  L.map_killing (Int.castRingHom R)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type} [Field K] {g m m' : Matrix (Fin n) (Fin n) K} {a : Fin n → K}

/-- For an algebra `A` of matrices, the vectors `a` with `ad a ∈ A` form a Lie subalgebra. -/
theorem isSubalgebra_comap_ad (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    (A.toSubmodule.comap (L.ad K)).IsSubalgebra := fun a ha b hb ↦ by
  change L.ad K _ ∈ A
  rw [L.ad_lie]
  exact sub_mem (mul_mem ha hb) (mul_mem hb ha)

variable (L m) in
/-- The commutant of the matrix `m` in the Lie algebra: the subalgebra of the vectors `a` such that
`ad a` commutes with `m`. -/
def commutant : Submodule K (Fin n → K) :=
  (Subalgebra.centralizer K {m}).toSubmodule.comap (L.ad K)

theorem mem_commutant : a ∈ L.commutant m ↔ Commute (L.ad K a) m := by
  simp [commutant, Subalgebra.mem_centralizer_iff, commute_iff_eq, eq_comm]

/-- The commutant of `m` is the kernel of the matrix of the commutators of `m` with the basis. -/
theorem commutant_eq_ker : L.commutant m =
    (of fun (p : Fin n × Fin n) k ↦ ⁅(L.c k).map ((↑) : ℤ → K), m⁆ p.1 p.2).mulVecLin.ker := by
  ext a
  simp [mem_commutant, commute_iff_lie_eq, ad_eq_sum, sum_lie, funext_iff, ← Matrix.ext_iff, mulVec,
    dotProduct, mul_comm, Matrix.sum_apply]

/-- Over a field extension `E`, the span of the commutant of `m` consists of the vectors `a` such
that `ad a` commutes with `m`. -/
theorem mem_piBaseChange_commutant {E : Type} [Field E] [Algebra K E] {a : Fin n → E} :
    a ∈ (L.commutant m).piBaseChange E ↔ Commute (L.ad E a) (m.map (algebraMap K E)) := by
  -- Both sides are kernels, and the matrix over `E` is the image of the matrix over `K`.
  rw [commutant_eq_ker, Submodule.piBaseChange_ker, ← mem_commutant, commutant_eq_ker]
  congr! 3
  ext
  simp [Ring.lie_def, Matrix.mul_apply]

/-- If the Killing form is nondegenerate on `V`, the commutant of the orthogonal projection onto `V`
is the normaliser of `V`. -/
theorem commutant_proj {V : Submodule K (Fin n → K)} (hV : (L.killing K).NondegenerateOn V) :
    L.commutant (L.proj V) = V.normalizer :=
  le_antisymm (fun _ ha _ ↦ hV.mulVec_mem_of_commute (mem_commutant.1 ha))
    fun _ ha ↦ mem_commutant.2 (commute_ad_proj ha)

/-- An isomorphism `g` of Lie algebras with `g m = m' g` identifies the commutant of `m` with that
of `m'`. -/
theorem IsHom.mulVec_mem_commutant_iff {L' : LieLattice n} (hom : L.IsHom L' g) (unit : IsUnit g)
    (eq : SemiconjBy g m m') : g *ᵥ a ∈ L'.commutant m' ↔ a ∈ L.commutant m := by
  rw [mem_commutant, mem_commutant, commute_iff_eq, ← unit.mul_left_inj,
    ← (eq.mul_right (hom a)).eq, ← (SemiconjBy.mul_right (hom a) eq).eq, unit.mul_right_inj,
    commute_iff_eq]

end LieLattice

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}
  {γ : GL (Fin n) ℤ}

/-- The projection onto the whole Lie algebra is the identity. -/
theorem proj_top : D.proj (K := ℚ) ⊤ = 1 := ext_iff_mulVec.2 fun x => by
  have nondegenerate := (isNormalisedSubalgebra_top D.base_mem_domain).nondegenerateOn_killing
  simp [nondegenerate.orthogonalProj_eq_self_iff]

/-- The whole Lie algebra has denominator one. -/
theorem den_top : D.den ⊤ = 1 := by rw [LieLattice.den, proj_top, den_one]

variable (U) in
/-- Over any field `K` of characteristic zero, the numerator of the projection onto `U` is the
denominator of `U` times the projection onto `U_K`. -/
theorem map_num_proj (K : Type) [Field K] [CharZero K] :
    (D.proj U).num.map (↑) = (D.den U : K) • D.proj (U.piBaseChange K) := by
  rw [map_num_eq_smul, ← D.map_proj]
  rfl

namespace IsNormalisedSubalgebra

variable (hU : D.IsNormalisedSubalgebra U y)
include hU

/-- The projection onto `U` commutes with `ad U`. -/
theorem le_commutant_proj : U ≤ D.commutant (D.proj U) :=
  hU.le_normalizer.trans (D.commutant_proj hU.nondegenerateOn_killing).ge

end IsNormalisedSubalgebra

/-- If the invertible integral matrix `γ` is a morphism from `D` to `D'`, then `γ U` has the same
denominator as `U`. -/
theorem IsMorphism.den_smul {D' : HermitianDatum n} (hγ : D.IsMorphism D' (γ.1.map (↑))) :
    D'.den (γ • U) = D.den U :=
  den_orthogonalProj_eq (hγ.isHom_rat.transpose_mul_killing_mul (isUnit_map_intCast γ ℚ)) rfl

/-- A point of the domain normalises only finitely many rational subalgebras whose
Killing-orthogonal projection has a given denominator. -/
theorem finite_setOf_isNormalisedSubalgebra_den_eq (hy : y ∈ D.domain) (N : ℕ) :
    {V | D.IsNormalisedSubalgebra V y ∧ D.den V = N}.Finite := by
  -- They are the ranges of the numerators of their projections, whose norm is at most `N`.
  have finite := (posDef_hodgeForm hy).finite_setOf_int_form_mulVec_le (D.hodgeForm y) (N ^ 2)
  refine (finite.image fun e ↦ (e.map (↑)).mulVecLin.range).subset ?_
  rintro V ⟨hV, rfl⟩
  exact ⟨_, hV.sharesOrthogonalComplement.form_num_le,
    hV.nondegenerateOn_killing.range_num_orthogonalProj⟩

end HermitianDatum

