import Definitions.Variety.Hypersurface
import Lib.CommAlg.Affine.JacobianCriterion
import Lib.Elimination.Polynomial.Support
import Lib.Elimination.Root.Bound
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.Projective.Smooth.Discriminant
import Lib.Projective.Variety

/-!
# Smooth forms under linear substitutions

This file defines smoothness of a projective hypersurface in terms of its equation, and shows that
it is invariant under changes of coordinates. A *form* `F : Form A n d` is a homogeneous polynomial
of degree `d` in `n` variables over a ring `A`, given by its coefficients. A matrix `g` sends it to
its *translate* `F ∘ g` (`Form.pullback`). The form is *smooth* if, over every field over `A`, it
has no nonzero common zero with its partial derivatives (`Form.isSmooth_iff`). It is smooth over a
valuation ring `O` of its field of coefficients if it is integral and smooth as a form over `O`
(`Hypersurface.IsSmoothOver`).

Invertible matrices preserve smoothness (`DefinesSmoothSystem.pullback`), and
matrices in `GL_n(O)` preserve smoothness over `O` (`DefinesSmoothSystemOver.pullback`). The other
files of this folder and `Lib.Hodge.LandauGinzburg` build on these notions.
-/

open MvPolynomial FunctionField

variable {A B : Type} [CommRing A] [CommRing B] {n d : ℕ}

/-! ### Translates -/

namespace MvPolynomial.Form

variable {F : Form A n d} (g h : Matrix (Fin n) (Fin n) A)

theorem poly_injective : Function.Injective (poly : Form A n d → _) :=
  Function.LeftInverse.injective ofPoly_poly

/-- The translate `F ∘ g` of a form by a matrix: the form `x ↦ F (g x)`. For invertible `g` it is
the equation of the same hypersurface in other coordinates. -/
noncomputable def pullback : Form A n d →ₗ[A] Form A n d :=
  ofPoly d ∘ₗ (aeval g.toMvPolynomial).toLinearMap ∘ₗ poly

theorem poly_pullback : (F.pullback g).poly = aeval g.toMvPolynomial F.poly :=
  poly_ofPoly (isHomogeneous_aeval_toMvPolynomial g F.isHomogeneous_poly)

/-- Linear substitution commutes with applying a ring homomorphism to the coefficients. -/
theorem comp_pullback (φ : A →+* B) (g : Matrix (Fin n) (Fin n) A) :
    φ ∘ F.pullback g = pullback (g.map φ) (φ ∘ F) :=
  poly_injective (by simp [← map_poly, poly_pullback, map_bind₁, ← Matrix.toMvPolynomial_map])

theorem pullback_mul : F.pullback (g * h) = (F.pullback g).pullback h :=
  poly_injective
    (by simp only [poly_pullback, aeval_eq_bind₁, bind₁_bind₁, ← Matrix.toMvPolynomial_mul])

theorem pullback_one : F.pullback 1 = F :=
  poly_injective (by simp [poly_pullback])

theorem pullback_pullback_inv (g : GL (Fin n) A) : (F.pullback g).pullback g⁻¹.val = F := by
  rw [← pullback_mul, g.mul_inv, pullback_one]

/-- **Chain rule.** The gradient of `F ∘ g` is the gradient of `F`, taken at `g x`, times `g`. -/
theorem pderiv_pullback (j : Fin n) :
    pderiv j (F.pullback g).poly = ∑ i, g i j • aeval g.toMvPolynomial (pderiv i F.poly) := by
  rw [poly_pullback, (pderiv j).map_aeval_eq_sum_pderiv]
  simp [Matrix.toMvPolynomial, ← C_mul_X_eq_monomial, Pi.single_apply, mul_comm, smul_eq_C_mul]

variable {g}

/-- If the coefficients of `F` and the entries of `g` lie in a subring, so do the coefficients of
`F ∘ g`. -/
theorem pullback_mem {R : Subring A} (hF : ∀ α, F α ∈ R) (hg : ∀ i j, g i j ∈ R)
    (α : Exponent n d) :
    F.pullback g α ∈ R := by
  lift F to Form R n d using hF
  let g₀ : Matrix (Fin n) (Fin n) R := .of fun i j ↦ ⟨g i j, hg i j⟩
  exact Set.mem_of_eq_of_mem (congrFun (comp_pullback R.subtype g₀) α).symm (SetLike.coe_mem _)

open Size in
/-- If the coefficients of `F` and the entries of `g` lie in `W`, then each coefficient of `F ∘ g`
is the value at elements of `W` of an integer polynomial whose degree and logarithmic height are
bounded by `σ (s + 4)`. Here `σ` is a scale of bounds with `n + d ≤ σ s`. -/
theorem pullback_mem_smallPolyValues {σ : GrowthScale} {s : ℕ} (size : n + d ≤ σ s) {W : Set A}
    (hF : ∀ α, F α ∈ W)
    (hg : ∀ i j, g i j ∈ W) (α : Exponent n d) :
    F.pullback g α ∈ smallPolyValues (σ (s + 4)) W := by
  have rows : g.toMvPolynomial = fun i ↦ ∑ j, C (g i j) * X j := by
    simp only [C_mul_X_eq_monomial]
    rfl
  rw [← (F.pullback g).coeff_poly, poly_pullback, rows]
  exact smallPolyValues_mono (by small) le_rfl
    (coeff_mem_smallPolyValues
      (bind₁_mem_smallPolysOver (poly_mem_smallPolysOver size hF) (σ.one_le (s + 2)) (by small)) _)

/-- Let `F` be a form over the field `K` and `W` a subset of `K`. Over each algebraically closed
extension `E`, some translate `F ∘ g` has all its coefficients in `smallPolyRoots e W`: each is a
root of a nonzero polynomial that arises from an integer polynomial of degree at most `e` and
`ℓ¹`-norm at most `2 ^ e` by substituting elements of `W`. So the hypersurface has a model that is
algebraic of bounded complexity over `W`. -/
def _root_.Shafarevich.Hypersurface.HasSmallTranslate {K : Type} [Field K] (F : Form K n d) (e : ℕ)
    (W : Set K) : Prop :=
  ∀ (E : Type) [Field E] [IsAlgClosed E] [Algebra K E], ∃ g : GL (Fin n) E,
    ∀ α, pullback g.val (algebraMap K E ∘ F) α ∈ Size.smallPolyRoots e (algebraMap K E '' W)

/-! ### Smoothness -/

variable (F) in
/-- The hypersurface `F = 0` is smooth over the ring of coefficients: at every nonzero zero of `F`
over a field, the tangent space of the affine cone has dimension at most `n - 1`. -/
abbrev IsSmooth : Prop := DefinesSmoothSystem (n - 1) fun _ : Unit ↦ F

/-- A form is smooth if and only if, over every field that its coefficients map to, the form and its
partial derivatives have no nonzero common zero. -/
theorem isSmooth_iff : F.IsSmooth ↔ IsSmoothForm F.poly := by
  -- This is the Jacobian criterion. If there are variables, its minors have order one, so they are
  -- the partial derivatives.
  rw [IsSmooth, DefinesSmoothSystem, isSmoothSystem_range_iff, IsSmoothForm]
  obtain rfl | pos := n.eq_zero_or_pos
  · -- Without variables zero is the only point, so both sides hold.
    simp [eq_iff_true_of_subsingleton]
  have minor (I : Fin 1 → Unit) (J : Fin 1 → Fin n) :
      jacobianMinor (fun _ ↦ F.poly) I J = pderiv (J 0) F.poly := by
    simp [jacobianMinor]
  -- So the two sides list the same equations; a choice `J` of one column is an index `i`.
  rw [Fintype.card_fin, Nat.sub_sub_self pos]
  simp [minor, Fin.forall_fin_succ_pi]

end MvPolynomial.Form

open Form

variable {K : Type} [Field K] {O : ValuationSubring K}

/-- The form has coefficients in the valuation ring `O` and is smooth as a form over `O`. So the
hypersurface has good reduction in these coordinates. -/
abbrev Hypersurface.IsSmoothOver (O : ValuationSubring K) (F : Form K n d) : Prop :=
  DefinesSmoothSystemOver (n - 1) O fun _ : Unit ↦ F

namespace FunctionField

open Hypersurface

/-- The translate of a smooth form by an invertible matrix is smooth. -/
theorem DefinesSmoothSystem.pullback {F : Form A n d} (hF : F.IsSmooth) (g : GL (Fin n) A) :
    (F.pullback g).IsSmooth := by
  simpa only [← Set.range_comp', ← poly_pullback] using! hF.aeval_toMvPolynomial g

/-- The product of a smooth form with a unit is smooth. -/
theorem DefinesSmoothSystem.smul {F : Form A n d} (hF : F.IsSmooth) {a : A} (unit : IsUnit a) :
    (a • F).IsSmooth :=
  isSmooth_iff.2 fun k _ φ
    x ↦ by simpa [smul_eq_C_mul, (unit.map φ).ne_zero] using isSmooth_iff.1 hF k φ x

variable {F : Form K n d} (hF : IsSmoothOver O F)
include hF

/-- If a form is smooth over a valuation ring `O`, so is its translate by a matrix in `GL_n(O)`. -/
theorem DefinesSmoothSystemOver.pullback (g : GL (Fin n) O) :
    IsSmoothOver O (F.pullback (g.map O.subtype)) := by
  have smooth : Form.IsSmooth fun α ↦ (⟨F α, hF.apply_mem () α⟩ : O) := hF.smooth
  simpa only [comp_pullback] using! (smooth.pullback g).isSmoothOver (φ := O.subtype) (·.2)

/-- If a form is smooth over a valuation ring `O`, so is its product with a unit of `O`. -/
theorem DefinesSmoothSystemOver.smul (a : Oˣ) : IsSmoothOver O ((a.val : K) • F) :=
  have smooth : Form.IsSmooth fun α ↦ (⟨F α, hF.apply_mem () α⟩ : O) := hF.smooth
  (smooth.smul a.isUnit).isSmoothOver (φ := O.subtype) (·.2)

/-- If a form is smooth over a valuation ring `O`, some integer polynomial `Δ` in the coefficients
is a unit of `O` at it and vanishes at all singular forms over a field `L`. -/
theorem DefinesSmoothSystemOver.exists_isUnitIn_aeval (L : Type) [Field L] :
    ∃ Δ : MvPolynomial (Exponent n d) ℤ,
      IsUnitIn O (aeval F Δ) ∧ ∀ x : Form L n d, aeval x Δ ≠ 0 → x.IsSmooth := by
  -- Take a discriminant of the system of one form, and drop the index of the form.
  obtain ⟨Δ, hΔ, unit, -⟩ := hF.exists_isDiscriminant
  refine ⟨Δ.rename Prod.snd, ?_, fun x hx ↦ hΔ (Ne.isUnit ?_)⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename] at hx

end FunctionField
