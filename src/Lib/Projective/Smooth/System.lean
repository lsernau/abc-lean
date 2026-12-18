import Lib.LinearAlgebra.Determinant.MaximalMinors
import Lib.Polynomial.Derivative.DualNumber
import Lib.Polynomial.Derivative.Jacobian
import Lib.Polynomial.Homogeneous.Basic
import Lib.Valuation.Extension.Finite
import Lib.Valuation.Place.Chevalley

/-!
# Smooth systems of polynomials and the Jacobian criterion

This file expresses the smoothness of a projective scheme over a ring by its equations. A set `S` of
polynomials in finitely many variables `ι` over a ring `A` is a smooth system with bound `t`
(`IsSmoothSystem`) if, at each nonzero common zero over each field over `A`, its Zariski tangent
space has dimension at most `t`. For forms that cut out, as a scheme, a variety of dimension `t - 1`
this is smoothness.

Equivalently, no such zero is a zero of all Jacobian minors of order `#ι - t`
(`isSmoothSystem_range_iff`). Tangent vectors are zeros over the dual numbers, so smoothness passes
to any system whose zeros, with values in rings, are zeros of a smooth system after an invertible
linear substitution (`IsSmoothSystem.of_smul_mapsTo_zeros`). Discriminants
(`Lib.Projective.Smooth.Discriminant`) and smooth models (`Lib.Projective.Variety`) build on this.
-/

namespace FunctionField

open MvPolynomial Matrix Matrix.Module Module Set TrivSqZeroExt DualNumber

variable {A B ι κ : Type} [CommRing A] [CommRing B] {c d t : ℕ} {f : MvPolynomial ι A}

/-- The minor of the Jacobian matrix of `G` with rows `I` and columns `J`. -/
noncomputable def jacobianMinor (G : κ → MvPolynomial ι A) {c : ℕ} (I : Fin c → κ)
    (J : Fin c → ι) : MvPolynomial ι A :=
  ((Derivation.jacobian pderiv G).submatrix I J).det

variable {G : κ → MvPolynomial ι A} {S S' : Set (MvPolynomial ι A)}

/-- Jacobian minors commute with a change of the ring of coefficients. -/
theorem map_jacobianMinor (φ : A →+* B) (I : Fin c → κ) (J : Fin c → ι) :
    map φ (jacobianMinor G I J) = jacobianMinor (fun i => map φ (G i)) I J := by
  rw [jacobianMinor, jacobianMinor, RingHom.map_det]
  congr 1
  ext1 i j
  simp [pderiv_map]

variable [Fintype ι]

variable (t S) in
/-- At each nonzero common zero of `S` over each field over `A`, the Zariski tangent space of `S`
has dimension at most `t`. For the equations of a projective variety of dimension `t - 1` this is
the Jacobian criterion for smoothness. No lower bound on the dimension is part of the definition. -/
def IsSmoothSystem : Prop :=
  ∀ (F : Type) [Field F] [Algebra A F] (p : ι → F), p ≠ 0 → (∀ f ∈ S, aeval p f = 0) →
    finrank F (zariskiTangentSpace S p) ≤ t

/-- The tangent space at a common zero of `G` has dimension greater than `t` if and only if all
Jacobian minors of order `#ι - t` vanish there. -/
theorem lt_finrank_zariskiTangentSpace_iff {F : Type} [Field F] [Algebra A F] {p : ι → F}
    (zero : ∀ i, aeval p (G i) = 0) :
    t < finrank F (zariskiTangentSpace (range G) p) ↔
      ∀ I J, aeval p (jacobianMinor G (c := Fintype.card ι - t) I J) = 0 := by
  let M := (Derivation.jacobian pderiv G).map (aeval p)
  have rank_nullity : M.rank + finrank F (zariskiTangentSpace (range G) p) = Fintype.card ι := by
    rw [zariskiTangentSpace_range zero]
    simpa using! M.mulVecLin.finrank_range_add_finrank_ker
  have rank_lt_iff {c} : M.rank < c ↔ ∀ I J, aeval p (jacobianMinor G (c := c) I J) = 0 := by
    simpa [jacobianMinor, AlgHom.map_det] using! Matrix.le_rank_iff_exists_submatrix_det_ne_zero.not
  rw [← rank_lt_iff]
  omega

/-- **Jacobian criterion.** The polynomials `G` are a smooth system with bound `t` if and only if,
over each field, `G` and the Jacobian minors of order `#ι - t` have no nonzero common zero. -/
theorem isSmoothSystem_range_iff : IsSmoothSystem t (range G) ↔
    ∀ (F : Type) [Field F] (φ : A →+* F) (p : ι → F),
      (∀ i, eval₂ φ p (G i) = 0) →
      (∀ I J, eval₂ φ p (jacobianMinor G (c := Fintype.card ι - t) I J) = 0) → p = 0 := by
  constructor
  · intro smooth F _ φ p zero minors
    algebraize [φ]
    by_contra ne
    exact ((lt_finrank_zariskiTangentSpace_iff zero).2 minors).not_ge
      (smooth F p ne (forall_mem_range.2 zero))
  · intro smooth F _ _ p ne zero
    rw [forall_mem_range] at zero
    by_contra! singular
    exact ne (smooth F _ p zero ((lt_finrank_zariskiTangentSpace_iff zero).1 singular))

/-- The value of `f` at `g • p` is the value of the polynomial `f ∘ g` at `p`. -/
theorem aeval_smul [Algebra A B] [DecidableEq ι] (g : GL ι A) (p : ι → B) (f : MvPolynomial ι A) :
    aeval (g • p) f = aeval p (aeval g.val.toMvPolynomial f) := by
  rw [comp_aeval_apply]
  congr 2 with i
  simp [toMvPolynomial, aeval_monomial, Units.smul_def, Algebra.smul_def]

/-- A linear substitution takes forms of degree `d` to forms of degree `d`. -/
theorem isHomogeneous_aeval_toMvPolynomial (M : Matrix ι ι A) (hf : f.IsHomogeneous d) :
    (aeval M.toMvPolynomial f).IsHomogeneous d := by
  simpa using hf.aeval _ M.toMvPolynomial_isHomogeneous

omit [Fintype ι] in
/-- Let `P` be a zero of the ideal `J` whose coordinate `l` is a unit. If a power of `X l`
multiplies `f` into `J`, then `P` is a zero of `f`. -/
theorem aeval_eq_zero_of_X_pow_mul_mem [Algebra A B] {J : Ideal (MvPolynomial ι A)} {P : ι → B}
    (zero : J ≤ RingHom.ker (aeval P)) {l : ι} (unit : IsUnit (P l))
    (mem : ∃ e : ℕ, X l ^ e * f ∈ J) : aeval P f = 0 := by
  obtain ⟨e, mem⟩ := mem
  simpa [(unit.pow e).mul_right_eq_zero] using zero mem

namespace IsSmoothSystem

variable (hS : IsSmoothSystem t S)
include hS

/-- A smooth system stays smooth under base change along a ring homomorphism. -/
theorem map (φ : A →+* B) : IsSmoothSystem t (map φ '' S) := by
  rw [← Subtype.range_coe (s := S), isSmoothSystem_range_iff] at hS
  rw [image_eq_range, isSmoothSystem_range_iff]
  intro F _ ψ
  simpa only [← map_jacobianMinor, eval₂_map] using hS F (ψ.comp φ)

/-- A system `S'` is smooth if an invertible matrix takes its zeros to zeros of a smooth system `S`.
The zeros considered have values in any `A`-algebra and a coordinate that is a unit. -/
theorem of_smul_mapsTo_zeros [DecidableEq ι] (g : GL ι A)
    (maps : ∀ (B : Type) [CommRing B] [Algebra A B] (P : ι → B) (l : ι), IsUnit (P l) →
      (∀ f ∈ S', aeval P f = 0) → ∀ f ∈ S, aeval (g • P) f = 0) : IsSmoothSystem t S' := by
  -- A vector `w` that is tangent at `p` is a zero `p + ε w`. So `g w` is tangent at `g p`.
  intro F _ _ p hp zero
  obtain ⟨l, hl : p l ≠ 0⟩ := Function.ne_iff.1 hp
  let e := DistribMulAction.toLinearEquiv F (ι → F) (g.map (algebraMap A F))
  have parts (P : ι → F[ε]) : fst ∘ (g • P) = e (fst ∘ P) ∧ snd ∘ (g • P) = e (snd ∘ P) := by
    constructor <;> ext <;> simp [e, Units.smul_def, fst_sum, snd_sum, ← Algebra.smul_def]
  have moved (w) (hw : w ∈ zariskiTangentSpace S' p) (f) (hf : f ∈ S) :
      aeval (e p) f = 0 ∧ derivAlong (e p) (e w) f = 0 := by
    let P (l : ι) : F[ε] := (p l, w l)
    have root : aeval (g • P) f = 0 := maps _ P l (isUnit_iff_isUnit_fst.2 hl.isUnit)
      (fun h mem ↦ aeval_dualNumber_eq_zero.2 ⟨zero h mem, hw h mem (zero h mem)⟩) f hf
    rwa [aeval_dualNumber_eq_zero, (parts P).1, (parts P).2] at root
  have le : (zariskiTangentSpace S' p).map e.toLinearMap ≤ zariskiTangentSpace S (e p) :=
    Submodule.map_le_iff_le_comap.2 fun w hw f hf _ ↦ (moved w hw f hf).2
  grw [← e.finrank_map_eq, Submodule.finrank_mono le]
  exact hS F _ (by simpa) fun f hf ↦ (moved 0 (zero_mem _) f hf).1

/-- A system `S'` is smooth if the ideal that it generates contains a smooth system `S` up to powers
of each variable. -/
theorem of_X_pow_mul_mem_span (mem : ∀ f ∈ S, ∀ l, ∃ e : ℕ, X l ^ e * f ∈ Ideal.span S') :
    IsSmoothSystem t S' := by
  classical
  exact hS.of_smul_mapsTo_zeros 1 fun _ _ _ P l unit zero f hf ↦ by
    simpa using aeval_eq_zero_of_X_pow_mul_mem (Ideal.span_le.2 zero) unit (mem f hf l)

/-- A set that contains a smooth system is a smooth system with the same bound. -/
theorem mono (subset : S ⊆ S') : IsSmoothSystem t S' :=
  hS.of_X_pow_mul_mem_span fun _ mem _ ↦ ⟨0, by simpa using Ideal.subset_span (subset mem)⟩

/-- An invertible linear substitution takes a smooth system to a smooth system. -/
theorem aeval_toMvPolynomial [DecidableEq ι] (g : GL ι A) :
    IsSmoothSystem t (aeval g.val.toMvPolynomial '' S) :=
  hS.of_smul_mapsTo_zeros g fun _ _ _ _ _ _ zero f hf ↦ (aeval_smul ..).trans (zero _ ⟨f, hf, rfl⟩)

end IsSmoothSystem

end FunctionField
