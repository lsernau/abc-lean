import Lib.Polynomial.ProjectiveLine.StandardNodes
import New.Zeta.LocalGain

/-!
# Discs in four quadrants, and the height of a fibre for four harmonic points

This file bounds the height that one Harder–Narasimhan step costs in the upper bound of the
Castelnuovo–Severi inequality. Let `h` be the fibre at `s` of the Harder–Narasimhan filtration of
points `z v` placed at marked points of `ℙ¹` over a number field `K`. Let each of these points and
`s` be a simple pole of a rational function `ψ v`, which has at most simple poles at the others
and no further poles, and the centre of a disc `|X| ≤ r v`, given by
integral power series, with `|ψ v| ≤ 1 / r v` on all rims (`PoleDiscs`). Then
`height h ≤ ∑ (height (z v) - log (r v) ‖z v‖² / 2) - log (r s) ‖h‖² / 2` (`FibreHeight.Main`,
`Height.Lipschitz`). Main result (`height_fibre_hnFiltration_fourMarkedPoints_le`): at `0, 1, -1, ∞`
(harmonic: of cross-ratio `-1`) with `s = i = √-1`, the `r v` may be taken near `1 / 2`, at the cost
of a small `r s`. `Tree.StepHeight` needs just this `log 2 / 2`: it matches the digits that a step
creates (head of `Main`), while `‖h‖` is small there. Larger radii cannot exist, as a smaller
constant would contradict `HeightLowerBound`; that `1 / 2` is reached is a computation.

The map `x ↦ i (1 + x) / (1 - x)` takes `-1, -i, i, 1` to `0, 1, -1, ∞` and `0` to `i`. So take the
fourth roots of unity `ε` and `s = 0`, with `ψ = 2 (1 + x²) / (1 - x²)` for `± 1`, `4 / ψ` for `± i`
and `1 / x` for `0`. The diagonals `arg x = ± π / 4 mod π`, where `|ψ| = 2`, cut the plane into four
quadrants, one about each `ε`. For `x = ε / σ` the function with a pole at `ε` is
`2 (σ² + 1) / (σ² - 1)`. Take its inverse as the parameter `X`; then `σ = (1 + t) / (1 - t)`, where
`1 / t + t = 1 / X`, and `t` is an integral series in `X` (Catalan numbers) that converges for
`|X| ≤ 1 / 2`. To make room for a disc about `0`, shrink the radii to `1 / (2 (1 + b))`; the
radius about `0` is then `1 / (1 + a)` with `a * b = 2` (`nonempty_fourthRoots`).
A series `χ` is *bounded* by `B` at the radius `r` (`SizeLE r χ B`) if `∑ house (χₙ) rⁿ ≤ B`.
-/

open Finset NumberField ParabolicBundle PowerSeries
open scoped NNReal House
open MvPolynomial (isHomogeneous_X isHomogeneous_X_pow)

noncomputable section

variable {K : Type} [Field K] [NumberField K]

namespace PoleDiscs

/-- A fourth root of unity, as a constant series, is bounded by one. -/
theorem sizeLE_C_one {r} {ε : 𝓞 K} (root : ε ^ 4 = 1) : SizeLE r (C ε) 1 :=
  have power : house (ε : K) ^ 4 = 1 := by
    rw [← house_pow, show (ε : K) ^ 4 = 1 from mod_cast root]
    simp [house]
  (sizeLE_C ε).mono ((pow_le_one_iff_of_nonneg (house_nonneg _) four_ne_zero).1 power.le)

/-- Let `a * b = 2`, so that `u ↦ (1 + u) / (1 - u)` takes `1 / (1 + a)` to `1 + b`. Let the series
`u` have no constant term and be bounded by `1 / (1 + a)` at the radius `r` (`SizeLE` for the
house). Then `(1 + u) / (1 - u)` is an integral series bounded by `1 + b` at that radius. -/
theorem exists_sizeLE_one_add_div_one_sub {r a b : ℝ≥0} (ab : (a * b : ℝ) = 2) {u : (𝓞 K)⟦X⟧}
    (le : SizeLE r u (1 + a)⁻¹) (zero : constantCoeff u = 0) :
    ∃ χ, SizeLE r χ (1 + b) ∧ (1 - u) * χ = 1 + u := by
  have pos : (0 : ℝ) < a := pos_of_mul_pos_left (by linarith) b.coe_nonneg
  have bound : (1 + (1 + a : ℝ)⁻¹) / (1 - (1 + a : ℝ)⁻¹) = 1 + b := by grind
  exact bound ▸ (sizeLE_one.add le).exists_div_one_sub le zero (inv_lt_one_of_one_lt₀ (by linarith))

/-- The equation `t = X (1 + t ^ 2)`, that is `1 / t + t = 1 / X`, has an integral power series as a
solution. At the radius `a / 2` it is bounded by `a`, if `a ≤ 1`. -/
theorem exists_eq_X_mul_one_add_sq {a : ℝ≥0} (le_one : a ≤ 1) :
    ∃ t : (𝓞 K)⟦X⟧, t = X * (1 + t * t) ∧ SizeLE (a / 2) t a := by
  -- Put `X ^ 2` into the series of the Catalan numbers. Bound the partial sums one by one.
  let f : ℕ⟦X⟧ →+* (𝓞 K)⟦X⟧ := (expand 2 two_ne_zero).toRingHom.comp (map (Nat.castRingHom _))
  have catalan : f catalanSeries ^ 2 * X ^ 2 + 1 = f catalanSeries := by
    simpa [f] using congrArg f catalanSeries_sq_mul_X_add_one
  obtain ⟨t, eq⟩ : ∃ t : (𝓞 K)⟦X⟧, t = X * (1 + t * t) :=
    ⟨X * f catalanSeries, by linear_combination (norm := (simp; ring)) -X * catalan⟩
  refine ⟨t, eq, fun n => ?_⟩
  induction n with
  | zero => exact a.coe_nonneg
  | succ n ih =>
    calc majorant (a / 2) (n + 1) t = (a / 2 : ℝ≥0) * majorant (a / 2) n (1 + t * t) := by
          rw [← majorant_succ_X_mul, ← eq]
      _ ≤ (a / 2 : ℝ≥0) * (1 + 1 * 1) := by
        have t_le : majorant (a / 2) n t ≤ 1 := ih.trans le_one
        grw [map_add_le_add, map_mul_le_mul, t_le, t_le, sizeLE_one n]
      _ = a := by norm_num

variable {I : 𝓞 K} (sq_eq : I ^ 2 = -1) {a b : ℝ≥0} (ab : (a * b : ℝ) = 2)

include ab in
/-- Let `a * b = 2`. The equation `σ ^ 2 - 1 = 2 X (σ ^ 2 + 1)`, that is
`2 (σ ^ 2 + 1) / (σ ^ 2 - 1) = 1 / X`, has an integral power series with constant term `1` as a
solution. At the radius `1 / (2 (1 + b))` it is bounded by `1 + a`. -/
theorem exists_sq_sub_one_eq : ∃ σ : (𝓞 K)⟦X⟧, σ ^ 2 - 1 = 2 * X * (σ ^ 2 + 1) ∧
    constantCoeff σ = 1 ∧ SizeLE (2 * (1 + b))⁻¹ σ (1 + a) := by
  -- Take `σ = (1 + t) / (1 - t)` for the solution `t` of `1 / t + t = 1 / X`.
  obtain ⟨t, t_eq, t_le⟩ :
      ∃ t : (𝓞 K)⟦X⟧, t = X * (1 + t * t) ∧ SizeLE (2 * (1 + b))⁻¹ t (1 + b)⁻¹ := by
    simpa [div_eq_mul_inv] using exists_eq_X_mul_one_add_sq (K := K) (a := (1 + b)⁻¹) (by simp)
  have zero : constantCoeff t = 0 := by simpa using congrArg constantCoeff t_eq
  obtain ⟨σ, σ_le, eq⟩ : ∃ σ, SizeLE (2 * (1 + b))⁻¹ σ (1 + a) ∧ (1 - t) * σ = 1 + t :=
    exists_sizeLE_one_add_div_one_sub ((mul_comm ..).trans ab) t_le zero
  have ne : (1 - t) ^ 2 ≠ 0 := ne_of_apply_ne constantCoeff (by simp [zero])
  refine ⟨σ, mul_left_cancel₀ ne ?_, by simpa [zero] using congrArg constantCoeff eq, σ_le⟩
  -- Times `(1 - t) ^ 2` the equation of `σ` is `4 t = 4 X (1 + t ^ 2)`.
  linear_combination (1 - 2 * X) * ((1 - t) * σ + 1 + t) * eq + 4 * t_eq

-- The points `π` are `0` (index `none`) and the roots `ε v`, which are `-1, -i, i, 1`, with the
-- radii `r`. In the coordinates `x`, `y` the function of a point is `α / β`, with one denominator
-- `β` for all. As `y⁴ - x⁴ = (y² + ε² x²) (y² - ε² x²)`, in lowest terms it is `y / x` for `0` and
-- `2 (y² + ε² x²) / (y² - ε² x²)` for a root `ε`.
local notation "ε" => fourthRoots sq_eq
local notation "π" => fun v => Option.elim v (OnePoint.some 0) fun w => OnePoint.some (ε w)
local notation "r" v:max => Option.elim v (1 + a)⁻¹ fun _ : Option (Fin 3) => (2 * (1 + b))⁻¹
local notation "x" => (MvPolynomial.X 0 : (𝓞 K)[X,Y])
local notation "y" => (MvPolynomial.X 1 : (𝓞 K)[X,Y])
local notation "α" v:max => Option.elim v (y * (x ^ 4 - y ^ 4)) fun u =>
  MvPolynomial.C (-2) * x * (y ^ 2 + MvPolynomial.C (ε u ^ 2) * x ^ 2) ^ 2
local notation "β" => x * (x ^ 4 - y ^ 4)

/-- The restriction of binary forms to the discs `(x : y) = (X : 1)` about `0` (index `none`) and
`(x : y) = (ε : σ)` about the fourth roots of unity `ε`, for a series `σ`. For the `σ` of
`exists_sq_sub_one_eq` the latter discs lie in the four quadrants between the diagonals. -/
def quadrantDisc (σ : (𝓞 K)⟦X⟧) (w : Option (Option (Fin 3))) : (𝓞 K)[X,Y] →ₐ[𝓞 K] (𝓞 K)⟦X⟧ :=
  MvPolynomial.aeval (w.elim ![X, 1] fun w => ![C (ε w), σ])

include sq_eq ab

/-- **The bounds on the five discs.** Let `a * b = 2`, which balances the disc about `0` against the
others, and `2 (σ ^ 2 + 1) / (σ ^ 2 - 1) = 1 / X` with `σ` bounded by `1 + a` at the radius
`1 / (2 (1 + b))`. For `v = 0` put `ψ v = 1 / x` and `r v = 1 / (1 + a)`; for a root `v = ε` put
`ψ v = 2 (1 + ε ^ 2 x ^ 2) / (1 - ε ^ 2 x ^ 2)` and `r v = 1 / (2 (1 + b))`. In the homogeneous
coordinates `(x : y)` this is `ψ v = α v / β`, with `β = x (x ^ 4 - y ^ 4)`. On the disc `|X| ≤ r w`
about any of these points `w`, parametrised by `quadrantDisc`, the product `X ψ v` is an integral
series bounded by `r w / r v`. -/
theorem exists_sizeLE_quadrantDisc {σ : (𝓞 K)⟦X⟧} (σ_eq : σ ^ 2 - 1 = 2 * X * (σ ^ 2 + 1))
    (σ_le : SizeLE (2 * (1 + b))⁻¹ σ (1 + a)) : ∀ v w, ∃ χ, SizeLE (r w) χ ((r w :) / (r v :)) ∧
      quadrantDisc sq_eq σ w (α v) * X = quadrantDisc sq_eq σ w β * χ := by
  have root := fourthRoots_pow_four sq_eq
  have power (v) : C (ε v) ^ 4 = (1 : (𝓞 K)⟦X⟧) := by simpa using congrArg C (root v)
  have double (ρ) : SizeLE ρ (X + X : (𝓞 K)⟦X⟧) (ρ + ρ) := (sizeLE_X ρ).add (sizeLE_X ρ)
  -- At `(x : y) = (ξ : η)` it is enough to prove `X ψ = χ` for `ψ` in lowest terms: multiply by the
  -- factor common to `α` and `β`, which is `x⁴ - y⁴` for `0` and `-x (y² + ε² x²)` for a root `ε`.
  have of_zero (ξ η χ : (𝓞 K)⟦X⟧) (eq : η * X = ξ * χ) :
      MvPolynomial.aeval ![ξ, η] (α none) * X = MvPolynomial.aeval ![ξ, η] β * χ := by
    simp
    linear_combination (ξ ^ 4 - η ^ 4) * eq
  have of_root (v) (ξ η χ : (𝓞 K)⟦X⟧)
      (eq : 2 * (η ^ 2 + (C (ε v) * ξ) ^ 2) * X = (η ^ 2 - (C (ε v) * ξ) ^ 2) * χ) :
      MvPolynomial.aeval ![ξ, η] (α (some v)) * X = MvPolynomial.aeval ![ξ, η] β * χ := by
    simp [map_ofNat]
    linear_combination -ξ * (η ^ 2 + (C (ε v) * ξ) ^ 2) * eq + ξ ^ 5 * χ * power v
  -- In each case name the series `X ψ`.
  rintro (_ | v) (_ | w)
  · -- On the disc about `0` the function `1 / x` is `1 / X`.
    exact ⟨1, sizeLE_one.mono (by simp [field]), of_zero X 1 1 (mul_comm 1 X)⟩
  · -- About `ε` the function `1 / x` is `σ / ε = ε ^ 3 σ`.
    set ρ := (2 * (1 + b))⁻¹
    have bound : SizeLE ρ (C (ε w) ^ 3 * σ * X) (1 ^ 3 * (1 + a) * ρ) :=
      (((sizeLE_C_one (root w)).pow 3).mul σ_le).mul (sizeLE_X ρ)
    have eq : σ * X = C (ε w) * (C (ε w) ^ 3 * σ * X) := by linear_combination -σ * X * power w
    exact ⟨_, bound.mono (by simp [field]), of_zero (C (ε w)) σ _ eq⟩
  · -- About `0` the function of `ε` is `2 χ` for `χ = (1 + u) / (1 - u)` and `u = ε ^ 2 X ^ 2`.
    set ρ := (1 + a)⁻¹
    let u : (𝓞 K)⟦X⟧ := (C (ε v) * X) ^ 2
    have u_le : SizeLE ρ u ((1 * ρ) ^ 2) := ((sizeLE_C_one (root v)).mul (sizeLE_X ρ)).pow 2
    obtain ⟨χ, χ_le, eq⟩ : ∃ χ, SizeLE ρ χ (1 + b) ∧ (1 - u) * χ = 1 + u :=
      exists_sizeLE_one_add_div_one_sub ab (u_le.mono (by simp [ρ, field])) (by simp [u])
    refine ⟨χ * (X + X), (χ_le.mul (double ρ)).mono (by simp [← two_mul, field]),
      of_root v X 1 _ ?_⟩
    change 2 * (1 ^ 2 + u) * X = (1 ^ 2 - u) * (χ * (X + X))
    linear_combination -2 * X * eq
  · -- About `ε w` the function of `ε v` is `2 (σ ^ 2 + δ) / (σ ^ 2 - δ)`, with a sign `δ`.
    let δ : (𝓞 K)⟦X⟧ := (C (ε v) * C (ε w)) ^ 2
    suffices ∃ χ, SizeLE (2 * (1 + b))⁻¹ χ 1 ∧ 2 * (σ ^ 2 + δ) * X = (σ ^ 2 - δ) * χ by
      obtain ⟨χ, χ_le, eq⟩ := this
      exact ⟨χ, χ_le.mono (by simp [field]), of_root v (C (ε w)) σ χ eq⟩
    have sign : δ ^ 2 = 1 := by linear_combination C (ε w) ^ 4 * power v + power w
    obtain plus | minus := sq_eq_one_iff.1 sign
    · -- If `δ = 1` the function is `1 / X`, by the equation of `σ`.
      refine ⟨1, sizeLE_one, ?_⟩
      rw [plus]
      linear_combination -σ_eq
    · -- If `δ = -1` it is `4 X`, and the radius is at most `1 / 2`.
      refine ⟨(X + X) ^ 2, ((double _).pow 2).mono (by simp [← two_mul, field, le_abs]), ?_⟩
      rw [minus]
      linear_combination 2 * X * σ_eq

/-- **Discs about the fourth roots of unity.** Let `i ∈ 𝓞 K` have `i² = -1`, and let `a * b = 2`.
The five points `π` have discs parametrised by power series over `𝓞 K` (`PoleDiscs`), for these
functions and radii `r`:
* `0`: the function `1 / x`, the radius `1 / (1 + a)`;
* `± 1`: the function `2 (1 + x²) / (1 - x²)`, the radius `1 / (2 (1 + b))`;
* `± i`: the function `2 (1 - x²) / (1 + x²)`, the radius `1 / (2 (1 + b))`. -/
theorem nonempty_fourthRoots : Nonempty (PoleDiscs π (r ·)) := by
  -- The discs about the roots are given by the solution `σ` of `2 (σ² + 1) / (σ² - 1) = 1 / X`.
  obtain ⟨σ, σ_eq, one, σ_le⟩ := exists_sq_sub_one_eq (K := K) ab
  -- The bounded series form an algebra, so a form at two bounded series is bounded.
  have bounded {ρ} {ξ η : (𝓞 K)⟦X⟧} {A B} (ξ_le : SizeLE ρ ξ A) (η_le : SizeLE ρ η B) (F) :
      MvPolynomial.aeval ![ξ, η] F ∈ convergentAt ρ :=
    MvPolynomial.eval₂_mem (fun _ _ => algebraMap_mem ..)
      (Fin.forall_fin_two.2 ⟨⟨A, ξ_le⟩, B, η_le⟩)
  -- The common denominator is the product of the linear forms of the five points.
  have denominator : ∏ w, localParameter (π w) = β := by
    have sq : .C I ^ 2 = (-1 : (𝓞 K)[X,Y]) := by simpa using congrArg MvPolynomial.C sq_eq
    calc _ = x * ((x - y) * (x + y) * ((x + .C I * y) * (x - .C I * y))) := by
          simp [Fin.prod_univ_three, fourthRoots_apply, localParameter, mul_assoc]
      _ = β := by grind only [sq]
  have homogeneous : ∀ v, (α v).IsHomogeneous 5
    | none => (isHomogeneous_X _ 1).mul ((isHomogeneous_X_pow ..).sub (isHomogeneous_X_pow ..))
    | some v => ((isHomogeneous_X _ 0).C_mul _).mul
      (((isHomogeneous_X_pow ..).add ((isHomogeneous_X_pow ..).C_mul _)).pow 2)
  exact ⟨{
    numerator v := α v
    disc := quadrantDisc sq_eq σ
    -- The roots are distinct, and not zero as `ε⁴ = 1`.
    injective := Option.injective_iff.2 ⟨OnePoint.coe_injective.comp (ε).injective, fun ⟨v, eq⟩ =>
      by simpa [OnePoint.coe_injective eq] using fourthRoots_pow_four sq_eq v⟩
    pos := by simp [Option.forall]
    isHomogeneous_numerator := homogeneous
    -- The numerators have the values `-1` at `0` and `-2 ε (1 + ε⁴)² = -8 ε` at a root `ε`.
    valueAt_numerator_ne_zero
      | none => by simp
      | some v => by
        simp
        grind [fourthRoots_pow_four sq_eq v]
    -- At `X = 0` we have `σ = 1`, so the centres are `(0 : 1)` and `(ε : 1)`.
    constantCoeff_disc_X := by simp [quadrantDisc, Option.forall, one]
    exists_sizeLE_disc
      | none => bounded (sizeLE_X _) sizeLE_one
      | some _ => bounded (sizeLE_C _) σ_le
    exists_sizeLE := denominator ▸ exists_sizeLE_quadrantDisc sq_eq ab σ_eq σ_le }⟩

end PoleDiscs

/-- **The height of a fibre, for four harmonic points.** Place points `z v` of the cone `A`, of
heights at most `D v`, at `0, 1, -1, ∞` (`fourMarkedPoints`), and let `h ∈ A` be the fibre at `I`,
an integer of `K` with `I² = -1`, of their Harder–Narasimhan filtration. For every real `N ≥ 2`
the height of `h` is at most `∑ D v + (log 2 / 2 + 1 / N) ∑ ‖z v‖² + log N ‖h‖²`. A large `N` brings
the first constant near `log 2 / 2` at the cost of the second. -/
theorem FiltrationCone.height_fibre_hnFiltration_fourMarkedPoints_le {A : FiltrationCone K}
    {I : 𝓞 K} (sq_eq : I ^ 2 = -1) {z : Option (Fin 3) → A} {D : Option (Fin 3) → ℝ}
    (hz : ∀ v, HeightLE (z v) (D v)) {N : ℝ} (two_le : 2 ≤ N) :
    letI h := (hnFiltration (fourMarkedPoints K) z).fibre (I : K)
    HeightLE h (∑ v, D v + (Real.log 2 / 2 + 1 / N) * ∑ v, ‖z v‖ ^ 2 + Real.log N * ‖h‖ ^ 2) := by
  -- Move the four points to the fourth roots of unity `ν`, and `I` to `0`.
  classical
  have sq_eq' : (I : K) ^ 2 = -1 := mod_cast sq_eq
  let ν : Option (Fin 3) ↪ OnePoint K := (fourthRoots sq_eq').trans .some
  obtain ⟨γ, nodes : ∀ v, γ • ν v = fourMarkedPoints K v, centre⟩ := exists_smul_fourthRoots sq_eq'
  rw [← centre, ← fibre_hnFiltration_mobius _ _ _ γ nodes]
  lift N to ℝ≥0 using by linarith
  set h := (hnFiltration ν z).fibre (0 : K)
  -- The discs have the radii `1 / (2 (1 + 2 / N))` about the roots and `1 / (1 + N)` about `0`.
  obtain ⟨discs⟩ := PoleDiscs.nonempty_fourthRoots sq_eq (a := N) (b := 2 / N) (by simp [field])
  -- The roots are integers of `K`, so the law of discs applies: a point adds minus half the
  -- logarithm of its radius times the square of the norm.
  have integral (v) : ν v = (OnePoint.some (fourthRoots sq_eq v)).map (algebraMap _ K) := by
    fin_cases v <;> rfl
  have of_discs : HeightLE h (∑ v, (D v + Real.log (2 * (1 + 2 / N)) / 2 * ‖z v‖ ^ 2) +
      Real.log (1 + N) / 2 * ‖h‖ ^ 2) := fun M => by
    simpa only [Option.elim, NNReal.coe_inv, Real.log_inv, neg_div, neg_mul, sub_neg_eq_add,
      mul_zero, add_zero] using!
      lipschitzHeight_fibre_hnFiltration_le_of_forall_le (Λ := M) (s := 0) integral
        discs fun v M => by simpa using hz v M
  -- Minus half the logarithms of the two radii are at most the two constants.
  have node := calc Real.log (2 * (1 + 2 / N)) / 2
    _ ≤ (Real.log 2 + (1 + 2 / N - 1)) / 2 := by
        grw [Real.log_mul two_ne_zero (by positivity),
          Real.log_le_sub_one_of_pos (x := 1 + 2 / N) (by positivity)]
    _ = Real.log 2 / 2 + 1 / N := by ring
  have point := calc Real.log (1 + N) / 2
    _ ≤ Real.log (N ^ 2) / 2 := by grw [show (1 + N : ℝ) ≤ N ^ 2 by nlinarith]
    _ = Real.log N := by simp
  refine of_discs.mono le_rfl ?_
  grw [node, point, sum_add_distrib, mul_sum]
