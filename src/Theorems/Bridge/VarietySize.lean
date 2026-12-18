import Definitions.Size.Variety
import Lib.Pluricanonical.Transport
import New.GeneralType.Heights.General

/-!
# Sizes of polynomials and varieties in the height bounds

This file passes from the sizes of `Definitions.Size.Variety` to those of the library, and restates
the two height bounds of `New.GeneralType.Heights.General` for points of projective space. It also
shows that over a number field every polynomial and every variety has some size.
-/

open MvPolynomial NumberField Module Set Filter FunctionField

namespace FunctionField

variable {R F ι : Type*} [CommRing R] [Field F] [Algebra R F] {y : ι → F}

/-- The form `1` cuts out the empty boundary. -/
theorem commonZeroValuations_one :
    commonZeroValuations y (fun _ : Unit ↦ (1 : MvPolynomial ι R)) (fun _ ↦ 0) = ∅ := by
  simp [commonZeroValuations]

/-- A point meets the empty boundary at no prime. -/
theorem boundaryPrimeSum_one [NumberField F] :
    boundaryPrimeSum y (fun _ : Unit ↦ (1 : MvPolynomial ι R)) (fun _ ↦ 0) = 0 := by
  simp [boundaryPrimeSum, commonZeroValuations]

end FunctionField

namespace Size

variable {k K ι : Type} [Field k] [Field K] [Algebra k K] {g M n : ℕ} {P : MvPolynomial ι k}
  {x : Fin (M + 1) → K} {T : Fin n → Fin (M + 1)}

section CharZero

variable [CharZero k]

/-- A number has a relation of size `g` if and only if it is a root of size `g`. -/
theorem hasRelationOfSize_single_iff {θ : k} :
    HasRelationOfSize g ![θ] ↔ θ ∈ smallPolyRoots g ∅ := by
  rw [← hasSmallRelation_empty_iff, mem_smallPolyRoots_iff_hasSmallRelation]
  refine ⟨fun h ↦ (h.comp_surjective (Function.surjective_to_subsingleton fun _ : Unit ↦ 0) :),
    fun h ↦ ?_⟩
  convert h.comp_surjective (Function.surjective_to_subsingleton fun _ : Fin 1 ↦ ())
  ext i
  simp

omit [CharZero k] in
/-- The polynomials of size `g` over the numbers `θᵢ` arise from integer polynomials of size `g` by
substituting these numbers. -/
theorem mem_smallPolysOver_range_iff {r : ℕ} {θ : Fin r → k} : P ∈ smallPolysOver g (range θ) ι ↔
    ∃ Q, PolySizeLE g Q ∧ aeval (Sum.elim (fun i ↦ C (θ i)) X) Q = P := by
  simpa only [Sum.elim_range, smallPolysOver, ← range_comp] using!
    mem_smallPolyValues_range (x := Sum.elim (C ∘ θ) X)

theorem AlgebraicPolySizeLE.mem_smallPolys (hP : AlgebraicPolySizeLE g P) : P ∈ smallPolys g ι :=
  have ⟨_, _, Q, small, size⟩ := hP
  smallPolysOver_mono le_rfl (range_subset_iff.2 fun i ↦ hasRelationOfSize_single_iff.1 (small i))
    (mem_smallPolysOver_range_iff.2 ⟨Q, size⟩)

variable {F ρ : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F}
  {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ} (M_le : M ≤ g)
  (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ AlgebraicPolySizeLE g (B j)) (chart : y 0 ≠ 0)
include M_le forms chart

/-- The height bound off a hypersurface, for a point of the chart `y₀ ≠ 0`. -/
theorem IsGenericPointOfSize.hasRelationOfSize_or_relativeHeightLE
    (size : IsGenericPointOfSize k g x T) (proper : ∃ j, aeval x (B j) ≠ 0)
    (big : IsOfLogGeneralType k K (commonZeroValuations x B e))
    (point : IsProjectiveSpecialization k x y) :
    HasRelationOfSize (ack 8 (g + 1)) (fun l ↦ y (T l) / y 0) ∨
      RelativeHeightLE (fun g ↦ ack 8 (g + 1)) g B e y := by
  have : CharZero K := Algebra.charZero_of_charZero k K
  let Y : AffineModel k K _ := ⟨n, x, T, size.adjoin_eq_top, size.isTranscendenceBasis⟩
  have card : Nat.card (Fin (M + 1)) ≤ g + 1 := by simpa
  have specializes : SpecializesOver k x (y · / y 0) := by
    simpa [size.x_zero] using SpecializesOver.div_of_forall_isHomogeneous point.2 chart
  exact (Y.exceptional_or_relativeHeightLE (fun _ ↦ le_rfl) card
    (fun i ↦ (exceptional_optionElim_iff Y.basis.1).1 (size.isAlgebraicOfSize i)) specializes
    (fun j ↦ (forms j).imp_right (·.mem_smallPolys)) proper
    (big.exists_hasBigPluricanonicalSystem (trdeg_le_of_adjoin_eq_top Y.adjoin_x card))).imp
      hasSmallRelation_empty_iff.1 (·.of_div (fun j ↦ (forms j).1) chart)

/-- A point of the chart `y₀ ≠ 0` off the boundary satisfies the height bound, or lies on a small
variety of positive dimension that is not of logarithmic general type. -/
theorem relativeHeightLE_or_exists_isGenericPointOfSize (off : ∃ j, aeval y (B j) ≠ 0) :
    RelativeHeightLE (fun g ↦ ack 8 (g + 1)) g B e y ∨
      ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (n : ℕ) (x : Fin (M + 1) → K)
        (T : Fin n → Fin (M + 1)), 0 < n ∧ IsGenericPointOfSize k (ack 8 (g + 1)) x T ∧
        IsProjectiveSpecialization k x y ∧
        (∀ P : MvPolynomial (Fin (M + 1)) k, AlgebraicPolySizeLE g P →
          aeval (fun i ↦ y i / y 0) P = 0 → aeval x P = 0) ∧
        ¬ IsOfLogGeneralType k K (commonZeroValuations x B e) := by
  -- The point lies on a small variety `X`. If `X` is of logarithmic general type, the bound holds.
  have scale {a} {P : MvPolynomial (Fin (M + 1)) k} (hP : P.IsHomogeneous a) :
      aeval (y · / y 0) P = 0 ↔ aeval y P = 0 := by
    simp [hP.aeval_div, chart]
  obtain ⟨K, _, _, X, x_zero : X.x 0 = 1, size, specializes, keeps, bound⟩ :=
    exists_subvariety_relativeHeightLE_of_isOfLogGeneralType (y := (y · / y 0)) (fun _ ↦ le_rfl)
      (by simpa) (fun j ↦ (forms j).imp_right (·.mem_smallPolys)) (div_self chart)
      (off.imp fun j ↦ mt (scale (forms j).1).1)
  refine or_iff_not_imp_left.2 fun high ↦ ?_
  have not_big : ¬ IsOfLogGeneralType k K (commonZeroValuations X.x B e) :=
    fun big ↦ high ((bound big).of_div (fun j ↦ (forms j).1) chart)
  -- Otherwise `X` has positive dimension, as a point is of general type.
  have pos : 0 < X.n := Nat.pos_of_ne_zero fun zero ↦
    not_big ⟨0, X.basis.hasBigPluricanonicalSystem_of_dim_eq_zero X.fg zero⟩
  have : CharZero K := Algebra.charZero_of_charZero k K
  exact ⟨K, _, _, X.n, X.x, X.basisIndex, pos,
    ⟨x_zero, X.adjoin_x, X.basis, fun i ↦ (exceptional_optionElim_iff X.basis.1).2 (size i)⟩,
    ⟨Function.ne_iff.2 ⟨0, chart⟩, fun P _ hP zero ↦ (scale hP).1 (specializes P zero)⟩,
    fun P hP ↦ keeps P hP.mem_smallPolys, not_big⟩

end CharZero

theorem algebraicPolySizeLE_one : AlgebraicPolySizeLE g (1 : MvPolynomial ι k) :=
  ⟨0, ![], 1, (·.elim0), polySizeLE_one, map_one _⟩

variable [NumberField k]

/-- Over a number field, a polynomial has size `g` for all large `g`. -/
theorem eventually_algebraicPolySizeLE (P : MvPolynomial ι k) :
    ∀ᶠ g in atTop, AlgebraicPolySizeLE g P := by
  -- Take the coefficients of `P` for the numbers `θᵢ`.
  obtain ⟨r, θ, -, range_eq⟩ := P.coeffs.finite_toSet.fin_param
  have roots : ∀ᶠ g in atTop, ∀ i, θ i ∈ smallPolyRoots g ∅ := eventually_all.2 fun i ↦
    eventually_mem_smallPolyRoots ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (θ i)).tower_top _)
  have mem : P ∈ Subring.closure (C '' range θ ∪ range X) := by
    rw [P.as_sum]
    refine sum_mem fun a ha ↦ ?_
    rw [monomial_eq]
    exact mul_mem (Subring.subset_closure (.inl ⟨_, range_eq.ge (coeff_mem_coeffs a
      (mem_support_iff.1 ha)), rfl⟩))
      (prod_mem fun i _ ↦ pow_mem (Subring.subset_closure (Or.inr ⟨i, rfl⟩)) _)
  filter_upwards [roots, eventually_mem_smallPolyValues mem] with g roots small
  obtain ⟨Q, size⟩ := mem_smallPolysOver_range_iff.1 small
  exact ⟨r, θ, Q, fun i ↦ hasRelationOfSize_single_iff.2 (roots i), size⟩

/-- Over a number field, a variety has parameters, and size `g` for all large `g`. -/
theorem exists_eventually_isGenericPointOfSize (x_zero : x 0 = 1)
    (top : IntermediateField.adjoin k (range x) = ⊤) :
    ∃ (n : ℕ) (T : Fin n → Fin (M + 1)), ∀ᶠ g in atTop, IsGenericPointOfSize k g x T := by
  obtain ⟨X, rfl⟩ := AffineModel.exists_x_eq top
  have : CharZero K := Algebra.charZero_of_charZero k K
  have basis : IsTranscendenceBasis ℚ (X.x ∘ X.basisIndex) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 X.basis
  have roots : ∀ᶠ g in atTop, ∀ i, X.x i ∈ smallPolyRoots g (range (X.x ∘ X.basisIndex)) :=
    eventually_all.2 fun i ↦ eventually_mem_smallPolyRoots (basis.isAlgebraic_field.isAlgebraic _)
  exact ⟨X.n, X.basisIndex, roots.mono fun g root ↦
    ⟨x_zero, top, X.basis, fun i ↦ (exceptional_optionElim_iff basis.1).2 (root i)⟩⟩

end Size
