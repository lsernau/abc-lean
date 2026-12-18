import Lib.Berkovich.Curve
import New.Corollaries.FourTerm.FermatSeptic.Reordering
import New.Corollaries.FourTerm.FermatSeptic.Derivatives
import New.Corollaries.FourTerm.FermatSeptic.SepticForms

/-!
# The jets of a curve on the Fermat surface of degree seven

This file serves the proof that on a curve of genus at most one on `∑ xᵢ⁷ = 0` some ratio `xᵢ / xⱼ`
is constant. It passes from the algebra at one point to the curve, and prepares the maximum
principle of `ReduceToConstants`, which treats the expressions `Eₖ` and `Hₖ` in the jet.

Let `X` be such a curve, in characteristic zero, on which for contradiction no ratio is constant,
with a vector field `D` and an arithmetic derivative `δ` (`CurveWithTwoDerivatives`). A point `v` is
a `K`-embedding of the algebraic closure of its function field into an ultrametric field.
There are three objects of the type
`Tangent`: `tangent` is `(x, D x, D x)` over the function field, `tangentAt v` is `(x, D x, δ x)` at
`v`, scaled to `max |xᵢ| = 1`, and the *jet* `jet v σ` is the latter with the coordinates in the
order `σ`. Let `Wᵢⱼ` be the Plücker coordinates of `D x`, and `f = max |Wᵢⱼ|`. An order is used
where `|x₃| ≤ |x₂| ≤ |x₁| = |x₀|`, with a further rule in the tubes; it is then a *chart*
(`chartDomain`). The tube of the pairing `ij|kl` (`01|23`, `02|13`, `03|12` are numbered `1`, `2`,
`3`) is where the sums `xᵢ⁷ + xⱼ⁷`, `xₖ⁷ + xₗ⁷` are smaller than their terms and `|Wᵢⱼ|, |Wₖₗ| < f`.
Three facts are proved. The domains are finite unions of affinoids, sets cut out by inequalities
`|v g| ≤ |v h|` (`isUnionOfAffinoids_chartDomain`), as each condition compares two sections of one
`O(d)` (`forms`). They cover the curve (`exists_mem_chartDomain`). And `f` is bounded, as `D` has no
poles (`exists_norm_plucker_le`).
-/

open Berkovich Equiv Filter
open scoped algebraMap

noncomputable section

namespace FermatSeptic

variable {K Ω F : Type*} [NontriviallyNormedField K] [NormedField Ω] [NormedAlgebra K Ω]
  [Field F] [Algebra K F]

/-- The algebraic closure of the function field. -/
local notation "L" => AlgebraicClosure F

/-! ### The tangent vector of a curve -/

namespace CurveWithTwoDerivatives

variable [IsUltrametricDist Ω] (X : CurveWithTwoDerivatives K Ω F)

theorem x_ne_zero (i : Fin 4) : X.x i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact fun zero ↦ X.deriv_div_ne_zero i j hj.symm (by simp [zero])

/-- The quotient rule `xᵢ D xⱼ - xⱼ D xᵢ = xᵢ² D (xⱼ / xᵢ)`. -/
theorem mul_deriv_sub_mul_deriv (i j : Fin 4) :
    X.x i * X.D (X.x j) - X.x j * X.D (X.x i) = X.x i ^ 2 * X.D (X.x j / X.x i) := by
  simp [Derivation.leibniz_div, X.x_ne_zero]

/-- The Plücker coordinates of the tangent line of the curve: `Wₖₗ = xᵢ D xⱼ - xⱼ D xᵢ`, where
`i j k l` is an even permutation of `0 1 2 3`, and `Wₖₖ = 0`. The index is the *opposite* pair,
because `Wₖₗ` is also the minor `k l` of two planes through the line (`Tangent.plucker`). -/
def pluckerCoord : Fin 4 → Fin 4 → F :=
  letI b (i j) := X.x i * X.D (X.x j) - X.x j * X.D (X.x i)
  ![![0, b 2 3, b 3 1, b 1 2],
    ![b 3 2, 0, b 0 3, b 2 0],
    ![b 1 3, b 3 0, 0, b 0 1],
    ![b 2 1, b 0 2, b 1 0, 0]]

variable [CharZero K]

/-- Two different coordinates satisfy no equation `xᵢⁿ = a xⱼⁿ` with `n ≠ 0` and a constant `a`,
since `D` does not vanish on the `n`-th power of their ratio. -/
theorem pow_ne_smul_pow {i j : Fin 4} (hij : i ≠ j) {n : ℕ} (hn : n ≠ 0) (a : K) :
    X.x i ^ n ≠ a • X.x j ^ n := fun eq ↦ by
  have : CharZero F := Algebra.charZero_of_charZero K F
  have constant : (X.x i / X.x j) ^ n = algebraMap K F a := by
    simp [div_pow, eq, Algebra.smul_def, X.x_ne_zero]
  simpa [hn, X.x_ne_zero, X.deriv_div_ne_zero i j hij] using congrArg X.D constant

/-- The `Wₖₗ` are the minors of the plane `∑ W₀ᵢ yᵢ / x₀⁶ = 0`, that is,
`x₀⁶ Wₖₗ = xₖ⁶ W₀ₗ - xₗ⁶ W₀ₖ`. This follows from the tangent line lying in the tangent plane: the
covector `(x₀⁶, …, x₃⁶)` vanishes on `x` and `D x`. -/
theorem minor_pluckerCoord (k l : Fin 4) :
    minor (X.pluckerCoord 0 · / X.x 0 ^ 6) X.x k l = X.pluckerCoord k l := by
  have : CharZero F := Algebra.charZero_of_charZero K F
  have fermat := X.sum_pow
  have plane : ∑ i, X.x i ^ 6 * X.D (X.x i) = 0 := by
    simpa [← Finset.mul_sum] using congrArg X.D fermat
  -- Clear `x₀⁶`; for each pair `k l` the relation is then a combination of these two equations.
  simp only [minor, ← mul_div_assoc, ← sub_div, div_eq_iff (pow_ne_zero 6 (X.x_ne_zero 0))]
  simp only [Fin.sum_univ_four, pluckerCoord] at fermat plane ⊢
  fin_cases k <;> fin_cases l <;> simp <;> grind

/-- The tangent vector `D x` of the curve at its generic point, recorded by the plane
`∑ W₀ᵢ yᵢ / x₀⁶ = 0` through its line, scaled so that its minors are the Plücker coordinates `Wₖₗ`
(`minor_pluckerCoord`). For the map `δ` of a `Tangent` take `D` again; this serves to show that
multiples of `D` add nothing to the value of the canonical 2-form (`area_tangent_eq_zero`). -/
@[simps]
def tangent : Tangent F where
  x := X.x
  plane i := X.pluckerCoord 0 i / X.x 0 ^ 6
  δ := X.D
  ne_zero := X.x_ne_zero
  pow_add_pow_ne_zero i j hij := by
    simpa [add_eq_zero_iff_eq_neg] using X.pow_ne_smul_pow hij (n := 7) (by simp) (-1)
  minor_ne_zero := by
    -- Each minor is `xᵢ² D (xⱼ / xᵢ)` for the opposite pair `i j`, whose ratio is not constant.
    simp_rw [minor_pluckerCoord]
    simp [pluckerCoord, Fin.forall_fin_succ, mul_deriv_sub_mul_deriv, X.x_ne_zero,
      X.deriv_div_ne_zero]
  sum_pow := X.sum_pow
  sum_mul := by
    simp [Fin.sum_univ_four, pluckerCoord]
    ring

theorem plucker_tangent (k l : Fin 4) : X.tangent.plucker k l = X.pluckerCoord k l :=
  X.minor_pluckerCoord k l

/-- The area (`Tangent.area`) is the canonical 2-form of the surface on the tangent vector of the
curve and a second vector. At the generic point both vectors are `D x`, so it is zero in every order
of the coordinates. This is the relation that makes the area at a point analytic
(`pow_mul_area_mem_analyticOn`). -/
theorem area_tangent_eq_zero (σ : Perm (Fin 4)) : (X.tangent.perm σ).area = 0 := by
  -- The sum rule has no error, so the area equals the symmetric area.
  have term (i) : X.tangent.planeTerm 0 i * (X.D (X.x i ^ 7) / X.x i ^ 7) =
      7 / X.x 0 ^ 6 * (X.pluckerCoord 0 i * X.D (X.x i)) := by
    simp [Tangent.planeTerm, plucker_tangent]
    field [X.x_ne_zero]
  calc _ = (X.tangent.perm σ).symmetricArea (σ.symm 0) := by
        rw [← sub_eq_zero, Tangent.area_sub_symmetricArea _ _ (by simp)]
        simp [TwoAdic.sumRuleError, -Derivation.leibniz_pow]
    _ = 7 / X.x 0 ^ 6 * ∑ i, X.pluckerCoord 0 i * X.D (X.x i) := by
        rw [Tangent.symmetricArea_perm, apply_symm_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ term i
    _ = 0 := by
        -- The sum is the determinant with the rows `x`, `D x`, `D x`.
        simp [Fin.sum_univ_four, pluckerCoord, -mul_eq_zero]
        ring

/-! ### The tangent vector at a point -/

section Point

variable (v : Point K Ω (AlgebraicClosure F))

/-- The scaling factor: the inverse of the value at `v` of a coordinate of largest norm. -/
def invMaxCoord : Ω := (v (X.x (IsGreatest.pi_norm fun i ↦ v (X.x i)).1.choose))⁻¹

omit [CharZero K] in
@[simp]
theorem invMaxCoord_ne_zero : X.invMaxCoord v ≠ 0 := by simp [invMaxCoord, X.x_ne_zero]

/-- The tangent vector `D x` at the point `v`, with the arithmetic derivative `δ x` as its second
direction. The point is multiplied by `c = invMaxCoord`, so that it has norm one. The coefficients
`pᵢ` of the plane that records the vector (`Tangent.plane`) are divided by `c ^ 4`, so that the
Plücker coordinates `xᵢ⁶ pⱼ - xⱼ⁶ pᵢ` are multiplied by `c ^ 2`. The new derivative sends `c ^ 7 a`
to `c ^ 7 δ a`; so on the scaled `xᵢ⁷` and `xᵢ⁷ + xⱼ⁷` it applies `δ` to the unscaled ones, which
are values at `v` of functions on the curve. -/
@[simps plane δ]
def tangentAt : Tangent Ω where
  x i := X.invMaxCoord v * v (X.x i)
  plane i := v (X.tangent.plane i) / X.invMaxCoord v ^ 4
  δ a := X.invMaxCoord v ^ 7 * X.δ v (a / X.invMaxCoord v ^ 7)
  ne_zero i := by simp [X.x_ne_zero]
  pow_add_pow_ne_zero i j hij := by
    simpa [mul_pow, ← mul_add, ← map_pow, ← map_add] using X.tangent.pow_add_pow_ne_zero hij
  minor_ne_zero i j ne zero := X.tangent.minor_ne_zero i j ne <| (algebraMap F L).injective <|
    (v : L →+* Ω).injective (by simpa [-tangent_plane, minor, sub_eq_zero, field] using zero)
  sum_pow := by simp [mul_pow, ← Finset.mul_sum, ← map_pow, ← map_sum, X.sum_pow]
  sum_mul := by
    simpa [-tangent_plane, div_mul_eq_mul_div, mul_left_comm _ (X.invMaxCoord v),
      ← Finset.sum_div, ← Finset.mul_sum] using congr(v (algebraMap F L $(X.tangent.sum_mul)))

theorem norm_x_tangentAt : ‖(X.tangentAt v).x‖ = 1 := by
  change ‖X.invMaxCoord v • fun i ↦ v (X.x i)‖ = 1
  rw [norm_smul, ← (IsGreatest.pi_norm fun i ↦ v (X.x i)).1.choose_spec]
  simp [invMaxCoord, X.x_ne_zero]

theorem norm_x_tangentAt_le (i : Fin 4) : ‖(X.tangentAt v).x i‖ ≤ 1 :=
  (norm_le_pi_norm _ i).trans (X.norm_x_tangentAt v).le

/-! An expression of degree `d` is multiplied by the `d`-th power of `invMaxCoord`. -/

theorem x_tangentAt (i : Fin 4) : (X.tangentAt v).x i = X.invMaxCoord v * v (X.x i) := rfl

theorem x_tangentAt_div (i j : Fin 4) :
    (X.tangentAt v).x i / (X.tangentAt v).x j = v (X.x i / X.x j : F) := by
  simp [x_tangentAt, mul_div_mul_left]

theorem plucker_tangentAt (i j : Fin 4) :
    (X.tangentAt v).plucker i j = X.invMaxCoord v ^ 2 * v (X.tangent.plucker i j) := by
  simp [-tangent_plane, Tangent.plucker, minor, x_tangentAt, field]

@[simp]
theorem ratioLogDeriv_tangentAt (i j : Fin 4) :
    (X.tangentAt v).ratioLogDeriv i j = v (X.tangent.ratioLogDeriv i j) := by
  simp [Tangent.ratioLogDeriv, plucker_tangentAt, x_tangentAt, Finset.prod_mul_distrib, field]

end Point

/-- **The tangent vector is bounded.** The largest norm `f` of a Plücker coordinate of the scaled
tangent vector is bounded over all points `v`, because `D` preserves boundedness. -/
theorem exists_norm_plucker_le : ∃ C, ∀ v, ‖(X.tangentAt v).plucker‖ ≤ C := by
  -- Where `|xⱼ| ≤ |xᵢ|` the function `D (xⱼ / xᵢ)` is bounded by some `C i j`.
  have bounded (p : Fin 4 × Fin 4) : ∃ C, ∀ v : Point K Ω L, ‖v (X.x p.2 / X.x p.1 : F)‖ ≤ 1 →
      ‖v (X.D (X.x p.2 / X.x p.1))‖ ≤ C :=
    mem_boundedRing.1 (X.deriv_mem_boundedRing {v | _} _ (mem_boundedRing.2 ⟨1, fun _ ↦ id⟩))
  choose C bound using bounded
  refine ⟨⨆ p, C p, fun v ↦ ?_⟩
  -- A Plücker coordinate `xᵢ D xⱼ - xⱼ D xᵢ = xᵢ² D (xⱼ / xᵢ)` is symmetric up to sign.
  have W_le (i j) : ‖X.invMaxCoord v ^ 2 * v (X.x i * X.D (X.x j) - X.x j * X.D (X.x i) : F)‖ ≤
      ⨆ p, C p := by
    wlog le : ‖v (X.x j)‖ ≤ ‖v (X.x i)‖ generalizing i j
    · simpa [norm_sub_rev] using this j i (le_of_not_ge le)
    calc _ = ‖(X.tangentAt v).x i ^ 2 * v (X.D (X.x j / X.x i))‖ := by
          simp [mul_deriv_sub_mul_deriv, x_tangentAt, mul_pow, mul_assoc]
      _ ≤ C (i, j) := norm_mul_le_of_norm_le_one (by simp [norm_x_tangentAt_le])
          (bound (i, j) v (by simpa [div_le_one, X.x_ne_zero]))
      _ ≤ _ := Finite.le_ciSup C _
  -- Each entry of the table is such an expression, or zero.
  simpa [Tangent.norm_plucker_le_iff, plucker_tangentAt, plucker_tangent, pluckerCoord,
    Fin.forall_fin_succ, W_le, -map_sub, -norm_mul] using (norm_nonneg _).trans (W_le 0 0)

/-! ### Homogeneous expressions in the coordinates -/

/-- The *forms of degree `d`*: the rational sections of `O(d)`, as maps from points to `Ω`,
evaluated in the coordinates of norm one. If the homogeneous expression is `g ∈ L` and the scaling
factor at `v` is `c`, the map is `v ↦ v g * c ^ d`. A coordinate has degree one, a Plücker
coordinate degree two, and the forms of degree zero are the elements of `L`. The degree is
that in `x`; the degree in `D x` is called weight. -/
@[irreducible]
def forms (d : ℤ) : Submodule L (Point K Ω L → Ω) := L ∙ fun v ↦ X.invMaxCoord v ^ d

section Forms

omit [CharZero K]

variable {X} {d e : ℤ} {φ ψ : Point K Ω (AlgebraicClosure F) → Ω}

theorem mem_forms : φ ∈ X.forms d ↔ ∃ g : L, ∀ v, v g * X.invMaxCoord v ^ d = φ v := by
  simp [forms, Submodule.mem_span_singleton, funext_iff]

/-- Degrees add under products. -/
instance : SetLike.GradedMonoid X.forms where
  one_mem := mem_forms.2 ⟨1, by simp⟩
  mul_mem d e φ ψ hφ hψ := by
    obtain ⟨⟨g, hg⟩, h, hh⟩ := And.intro (mem_forms.1 hφ) (mem_forms.1 hψ)
    exact mem_forms.2 ⟨g * h, fun v ↦ by simp [← hg, ← hh, zpow_add₀, mul_mul_mul_comm]⟩

theorem div_mem_forms (hφ : φ ∈ X.forms d) (hψ : ψ ∈ X.forms e) : φ / ψ ∈ X.forms (d - e) := by
  obtain ⟨⟨g, hg⟩, h, hh⟩ := And.intro (mem_forms.1 hφ) (mem_forms.1 hψ)
  exact mem_forms.2 ⟨g / h, fun v ↦ by simp [← hg, ← hh, zpow_sub₀, mul_div_mul_comm]⟩

theorem const_mem_forms (a : K) : (fun _ ↦ algebraMap K Ω a) ∈ X.forms 0 :=
  mem_forms.2 ⟨algebraMap K L a, by simp [AlgHomClass.commutes]⟩

/-- A weak inequality between the norms of two forms of the same degree defines a finite union of
affinoids, since the scaling factor cancels. -/
theorem isUnionOfAffinoids_norm_le (hφ : φ ∈ X.forms d) (hψ : ψ ∈ X.forms d) :
    IsUnionOfAffinoids {v | ‖φ v‖ ≤ ‖ψ v‖} := by
  obtain ⟨⟨g, hg⟩, h, hh⟩ := And.intro (mem_forms.1 hφ) (mem_forms.1 hψ)
  simpa [← hg, ← hh, zpow_pos] using IsUnionOfAffinoids.norm_le (K := K) (Ω := Ω) g h

/-- A form of degree zero is analytic on every set on which it is bounded. -/
theorem mem_analyticOn_of_mem_forms (form : φ ∈ X.forms 0) {A : Set (Point K Ω L)} {C : ℝ}
    (le : ∀ v ∈ A, ‖φ v‖ ≤ C) : φ ∈ analyticOn A := by
  obtain ⟨g, hg⟩ := mem_forms.1 form
  obtain rfl : (fun v ↦ v g) = φ := by simpa [funext_iff] using hg
  exact apply_mem_analyticOn (mem_boundedRing.2 ⟨C, le⟩)

end Forms

theorem x_mem_forms (i : Fin 4) : (fun v ↦ (X.tangentAt v).x i) ∈ X.forms 1 :=
  mem_forms.2 ⟨X.x i, by simp [x_tangentAt, mul_comm]⟩

theorem plucker_mem_forms (i j : Fin 4) : (fun v ↦ (X.tangentAt v).plucker i j) ∈ X.forms 2 :=
  mem_forms.2 ⟨X.tangent.plucker i j, by simp [plucker_tangentAt, mul_comm, zpow_ofNat]⟩

/-! ### The jet and the charts -/

/-- The substitute for the 2-jet of the curve at `v`, with the coordinates in the order `σ`: the
point with `max |xᵢ| = 1`, the tangent vector `D x`, and `δ x` in place of `D² x`. -/
abbrev jet (v : Point K Ω L) (σ : Perm (Fin 4)) : Tangent Ω := (X.tangentAt v).perm σ

/-- The domain of the chart `σ`: the points at which the forms `Eₖ` and `H` are computed in the
order `σ` of the coordinates. This order must be by decreasing norm. In the tube of a pairing
(`InTube`), where `D x` points nearly along a line `xᵢ⁷ + xⱼ⁷ = xₖ⁷ + xₗ⁷ = 0` with `i < j` and
`k < l`, it must also be `i j k l` or `k l i j`; for the pairing `02|13`, whose number is `a = 2`,
these are `0 2 1 3` and `1 3 0 2`. The reason is that in a tube only these two orders are shown to
give the same forms up to smaller terms. -/
def chartDomain (σ : Perm (Fin 4)) : Set (Point K Ω L) :=
  {v | (X.jet v σ).IsSorted ∧
    ∀ a, (X.tangentAt v).InTube a → a = pairing (σ 2) (σ 3) ∧ σ 0 < σ 1 ∧ σ 2 < σ 3}

open IsUnionOfAffinoids Tangent in
/-- **The domain of a chart is a finite union of affinoid sets**, that is, of sets cut out by weak
inequalities `‖v g‖ ≤ ‖v h‖` between functions, in the sense of `IsUnionOfAffinoids`. -/
theorem isUnionOfAffinoids_chartDomain (σ : Perm (Fin 4)) :
    IsUnionOfAffinoids (X.chartDomain σ) := by
  -- Each inequality compares two forms of the same degree.
  have x_le (i j) : IsUnionOfAffinoids {v | ‖(X.tangentAt v).x i‖ ≤ ‖(X.tangentAt v).x j‖} :=
    isUnionOfAffinoids_norm_le (X.x_mem_forms i) (X.x_mem_forms j)
  have sorted : IsUnionOfAffinoids {v | (X.jet v σ).IsSorted} := by
    simp only [isSorted_iff, norm_x_perm, norm_x_tangentAt, true_and, Antitone, imp_iff_not_or]
    exact .ofPred_forall fun i ↦ .ofPred_forall fun j ↦ .union (const _) (x_le (σ j) (σ i))
  have no_cancel (i j) : IsUnionOfAffinoids
      {v | max ‖(X.tangentAt v).x i ^ 7‖ ‖(X.tangentAt v).x j ^ 7‖ ≤
        ‖(X.tangentAt v).x i ^ 7 + (X.tangentAt v).x j ^ 7‖} := by
    have power (i) := SetLike.pow_mem_graded 7 (X.x_mem_forms i)
    have sum := add_mem (power i) (power j)
    simp only [max_le_iff]
    exact .inter (isUnionOfAffinoids_norm_le (power i) sum)
      (isUnionOfAffinoids_norm_le (power j) sum)
  have largest (i j) :
      IsUnionOfAffinoids {v | ‖(X.tangentAt v).plucker‖ ≤ ‖(X.tangentAt v).plucker i j‖} := by
    simp only [norm_plucker_le_iff]
    exact .ofPred_forall fun k ↦ .ofPred_forall fun l ↦
      isUnionOfAffinoids_norm_le (X.plucker_mem_forms k l) (X.plucker_mem_forms i j)
  -- Off the tube of `a` either `a = 0`, or for some pair `i j` of `a` the leading terms of
  -- `xᵢ⁷ + xⱼ⁷` do not cancel or `Wᵢⱼ` is largest.
  have off (a) : IsUnionOfAffinoids {v | ¬(X.tangentAt v).InTube a} := by
    simp only [inTube_iff, not_and_or, not_forall, exists_prop, not_lt]
    exact .union (const _) <| .ofPred_exists fun i ↦ .ofPred_exists fun j ↦
      .inter (const _) (.union (no_cancel i j) (largest i j))
  -- For each pairing, either the point is off its tube or the order satisfies a fixed condition.
  simp only [chartDomain, imp_iff_not_or]
  exact .inter sorted (.ofPred_forall fun a ↦ .union (off a) (const _))

/-- **The domains of the charts cover the curve.** -/
theorem exists_mem_chartDomain (v : Point K Ω L) : ∃ σ, v ∈ X.chartDomain σ := by
  by_cases! tube : ∃ a, (X.tangentAt v).InTube a
  · obtain ⟨a, tube⟩ := tube
    obtain ⟨σ, sorted, rfl, lt⟩ := tube.exists_isSorted (X.norm_x_tangentAt v)
    exact ⟨σ, sorted, fun b tube' ↦ ⟨tube'.unique (X.norm_x_tangentAt v) tube, lt⟩⟩
  · obtain ⟨σ, sorted⟩ := Tangent.exists_isSorted (X.norm_x_tangentAt v)
    exact ⟨σ, sorted, fun a mem ↦ (tube a mem).elim⟩

end CurveWithTwoDerivatives

end FermatSeptic
