import Lib.Lie.Grading.Filtration
import Lib.LinearAlgebra.Spectrum.Integer
import Lib.Definable.Basic
import Lib.Lie.Subalgebra.Simple

/-!
# The Jordan decomposition

This file treats semisimple and nilpotent elements. Let `L` be a Lie lattice (a Lie algebra
structure on `ℤⁿ`) with nondegenerate Killing form, `𝔤` its Lie algebra over a field `K` of
characteristic zero, and `a ∈ 𝔤`. If `ad a` is diagonalisable and a function `φ` is additive on its
eigenvalues, then `φ (ad a)` is a derivation, hence inner, by `IsKilling.exists_ad_eq_applyFun` of
`Lib.Lie.Semisimple.Derivation`. This file deduces that, for algebraically closed `K`, an injective
`φ` with bounded integer values gives an element with the same centraliser (`kerAd`) and with
bounded integer eigenvalues (`IsKilling.exists_isBoundedGrading`).

The Jordan decomposition of the matrix `ad a` gives that of `a` into a semisimple and a nilpotent
element (`IsKilling.exists_eq_isSemisimple_add_isNilpotent`). Both results are used in the study of
centralisers and conjugacy, the first in `Lib.Chevalley.Group.Conjugacy` and the second in
`Lib.Lie.Automorphism`, for example.

Reference: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972 (abstract Jordan
decomposition); Bourbaki, Lie Groups and Lie Algebras, Chapters 7–9 (replicas).
-/

open Matrix Module.End

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {a b x : Fin n → K}

variable (L) in
/-- The centraliser of `a`: the kernel of `ad a`, that is, the elements that commute with `a`. -/
abbrev kerAd (a : Fin n → K) : Submodule K (Fin n → K) := LinearMap.ker (L.ad K a).mulVecLin

theorem mem_kerAd : x ∈ L.kerAd a ↔ ⁅a, x⁆ = 0 := Iff.rfl

theorem mem_kerAd_comm : x ∈ L.kerAd a ↔ a ∈ L.kerAd x := lie_eq_zero_comm

/-- If `ad x` is a polynomial in `ad a`, then the centraliser of `a` lies in that of `x`. -/
theorem kerAd_le_of_mem_adjoin (mem : L.ad K x ∈ Algebra.adjoin K {L.ad K a}) :
    L.kerAd a ≤ L.kerAd x := fun z hz ↦ by
  -- Let `[a, z] = 0`. The line through `z` is stable under `ad a`, so `[x, z] = c z`.
  obtain ⟨c, eq : c • z = ⁅x, z⁆⟩ := Submodule.mem_span_singleton.1 <|
    mulVec_mem_of_mem_adjoin_singleton mem (by simp [Submodule.mem_span_singleton, mem_kerAd.1 hz])
      z (Submodule.mem_span_singleton_self z)
  -- As `ad x` commutes with `ad z`, it kills `[x, z]`. So `c² z = 0`, and `c z = 0`.
  have commute : Commute (L.ad K z) (L.ad K x) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute mem (commute_ad_of_lie_eq_zero hz).symm
  have twice : 0 = ⁅x, -⁅x, z⁆⁆ := by
    simpa only [← mulVec_mulVec, ad_mulVec, lie_skew, lie_self, lie_zero] using congr($commute *ᵥ x)
  simpa [mem_kerAd, ← eq] using twice

variable [CharZero K] (hL : L.IsKilling)
include hL

/-- In a semisimple Lie algebra, `ad a` and `ad b` commute if and only if `[a, b] = 0`. -/
theorem IsKilling.commute_ad_iff : Commute (L.ad K a) (L.ad K b) ↔ ⁅a, b⁆ = 0 := by
  rw [← (hL.ad_injective K).eq_iff, ad_lie, map_zero, sub_eq_zero, commute_iff_eq]

/-! ### The grading attached to an element -/

/-- Let `K` be algebraically closed and `ad a` semisimple. Then there is `h` such that `ad h` is
diagonalisable with integer eigenvalues of absolute value at most `8 ^ n`, generates the same
algebra as `ad a`, and has the same kernel. The bound comes from `Finset.freiman_rectification`,
applied to at most `n` eigenvalues. -/
theorem IsKilling.exists_isBoundedGrading [IsAlgClosed K]
    (semisimple : IsSemisimple (L.ad K a).mulVecLin) : ∃ h, L.IsBoundedGrading (8 ^ n) h ∧
      Algebra.adjoin K {L.ad K h} = Algebra.adjoin K {L.ad K a} ∧ L.kerAd h = L.kerAd a := by
  -- Let `d` be the eigenvalues of `ad a`, and `k` an injective additive function on them with
  -- bounded integer values. Take `h` with the eigenvalues `k (d i)` in the same basis `P`.
  classical
  have split := semisimple.isDiagonalizable
  obtain ⟨P, d, a_eq : L.ad K a = conjDiagonal P d⟩ := split.exists_eq_conjDiagonal
  obtain ⟨k, le, injOn, additive⟩ := (Finset.univ.image d).freiman_rectification
  obtain ⟨h, h_eq⟩ : ∃ h, L.ad K h = conjDiagonal P (k <| d ·) := by
    simpa only [a_eq, applyFun_conjDiagonal] using! hL.exists_ad_eq_applyFun split (φ := (k ·))
      (by simpa [a_eq, ← Int.cast_add] using additive)
  have bounded (i) : |k (d i)| ≤ 8 ^ n := by
    grw [le _ (by simp), Finset.card_image_le, Finset.card_fin]
    simp
  -- The eigenvalues of each determine those of the other, so each is a polynomial in the other.
  have h_mem : L.ad K h ∈ Algebra.adjoin K {L.ad K a} := by
    rw [a_eq, h_eq]
    exact conjDiagonal_mem_adjoin P fun _ _ eq ↦ congr(k $eq)
  have a_mem : L.ad K a ∈ Algebra.adjoin K {L.ad K h} := by
    rw [a_eq, h_eq]
    exact conjDiagonal_mem_adjoin P fun _ _ eq ↦ injOn (by simp) (by simp) (Int.cast_injective eq)
  exact ⟨h, isGradingElement_of_ad_eq h_eq (by simpa [abs_le] using bounded),
    (Algebra.adjoin_singleton_le h_mem).antisymm (Algebra.adjoin_singleton_le a_mem),
    (kerAd_le_of_mem_adjoin a_mem).antisymm (kerAd_le_of_mem_adjoin h_mem)⟩

/-! ### The semisimple and nilpotent parts -/

attribute [local instance 100] LieRing.ofAssociativeRing in
open Polynomial in
/-- The **Jordan decomposition**: an element `a` of a semisimple Lie algebra is the sum of a
semisimple element and a nilpotent element `x`, where `ad x` is a polynomial in `ad a` and `x`
commutes with `a`. -/
theorem IsKilling.exists_eq_isSemisimple_add_isNilpotent (a : Fin n → K) : ∃ s x, a = s + x ∧
    IsSemisimple (L.ad K s).mulVecLin ∧ IsNilpotent (L.ad K x) ∧
    L.ad K x ∈ Algebra.adjoin K {L.ad K a} ∧ ⁅x, a⁆ = 0 := by
  -- Let `ρ a = N + S` be the Jordan decomposition in the adjoint representation `ρ`.
  let ρ := LieAlgebra.ad K (Fin n → K)
  have injective : Function.Injective ρ := toLinAlgEquiv'.injective.comp (hL.ad_injective K)
  obtain ⟨N, N_mem, S, S_mem, nilpotent, semisimple, sum⟩ := (ρ a).exists_isNilpotent_isSemisimple
  have commute : Commute N S := setLike_mul_comm N_mem S_mem
  -- Let `D` take commutators. Polynomials in `D (ρ a)` restrict to polynomials in `ad a`, and `D N`
  -- is such a polynomial `p`.
  let D := LieAlgebra.ad K (Module.End K (Fin n → K))
  have restricts (q : K[X]) (v) : ρ (aeval (L.ad K a) q *ᵥ v) = aeval (D (ρ a)) q (ρ v) := by
    simpa only [aeval_mulVecLin] using! apply_aeval (T := ρ.toLinearMap)
      (f := (L.ad K a).mulVecLin) (g := D (ρ a)) (ρ.map_lie a) q v
  obtain ⟨p, hp : aeval (D (ρ a)) p = D N⟩ := Algebra.adjoin_mem_exists_aeval K _
    (sum ▸ LieAlgebra.ad_mem_adjoin_of_isNilpotent commute nilpotent semisimple)
  have acts_N (v) : ρ (aeval (L.ad K a) p *ᵥ v) = ⁅N, ρ v⁆ := (restricts p v).trans congr($hp _)
  -- By the Jacobi identity for `N`, `ρ v` and `ρ w`, the map `p (ad a)` is a derivation. So it is
  -- `ad x` for some `x`.
  obtain ⟨x, ad_eq⟩ := exists_ad_eq (δ := aeval (L.ad K a) p) (hL.isUnit_killing K)
    Submodule.span_univ fun v _ w _ ↦ injective (by simp [acts_N])
  have polynomial : L.ad K x ∈ Algebra.adjoin K {L.ad K a} := ad_eq ▸ aeval_mem_adjoin_singleton K _
  -- Both parts inherit their properties from the commutators with `N` and `S`.
  obtain ⟨k, zero : D N ^ k = 0⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := K) nilpotent
  have nilpotent_x : L.ad K x ^ k = 0 := ext_iff_mulVec.2 fun v ↦ injective <| by
    simpa [ad_eq, hp, zero] using restricts (p ^ k) v
  have acts_S (v) : ρ ⁅a - x, v⁆ = ⁅S, ρ v⁆ := by
    rw [sub_lie, map_sub, ρ.map_lie, ← ad_mulVec, ad_eq, acts_N, sum, add_lie, add_sub_cancel_left]
  have semisimple_rest : IsSemisimple (ρ (a - x)) :=
    .of_injective (T := ρ.toLinearMap) (g := D S) injective acts_S
      (LieAlgebra.ad_isSemisimple_of_isSemisimple semisimple)
  exact ⟨a - x, x, (sub_add_cancel ..).symm, semisimple_rest, ⟨k, nilpotent_x⟩, polynomial,
    kerAd_le_of_mem_adjoin polynomial (lie_self a)⟩

end LieLattice
