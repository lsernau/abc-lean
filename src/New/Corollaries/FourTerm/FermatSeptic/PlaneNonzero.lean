import New.Corollaries.FourTerm.FermatSeptic.ReduceToConstants

/-!
# The plane coefficients `Eₖ` do not all reduce to zero

This file shows that the constant plane found in `ReduceToConstants` is not zero. It is the last
step before the contradiction (`FermatSeptic.Main`) in the proof that on a curve of genus at most
one on `∑ xᵢ⁷ = 0` some ratio `xᵢ / xⱼ` is constant.

Let the field `K` of constants and its extension `Ω` be algebraically closed of characteristic zero,
with `|2| < 1` and a Gauss point in `Ω` (`HasGaussPoint`). At each point of the curve `X`
(`CurveWithTwoDerivatives`, with function field `F`), each order of the coordinates whose domain
holds the point (`chartDomain`) gives the coefficients `Eₖ` of a plane through the tangent line and
three forms `H₀, H₁, H₂` with sum zero. Take the least `t` with `|E| ≤ t²` and `|H| ≤ t⁷`
everywhere. Main result (`exists_norm_planeCoeff_eq`): some `|Eₖ|` attains `t²`, so at this scale
the `Eₖ` do not all reduce to zero. Suppose not. Then the `Hₖ` reduce to constants, two of them `a₀,
a₁` of norm `t⁷`; number the coordinates so that these belong to `H₀`, `H₁`. As the genus is at most
one, `ξ = x₃ / x₂` *avoids the Fermat curve* at some point (`AvoidsFermatCurve`). There the order is
sorted, and the point is off the tubes round the lines. So `Hₖ ≡ g² Λₖ₃`, where `≡` is up to less
than `t⁷`, `Λₖ₃ = ± D log (xᵢ / xⱼ)` for `{i, j, k} = {0, 1, 2}` and `g` is their product;
`Λ₀₂ = ± D log (x₁ / x₃)` may replace `Λ₁₃` here. Multiply `x₀⁷ Λ₂₃ = x₂⁷ Λ₀₃ - x₃⁷ Λ₀₂` by
`g⁶ Λ₀₃ Λ₀₂ / x₂⁷`: the left side is `(g x₀ / x₂)⁷`, the right side `a₀ a₁ (a₀ + a₁ ξ⁷)` up to less
than `t²¹`. This is a point of the Fermat curve.
-/

open Berkovich Equiv Filter IsUltrametricDist TwoAdic

open scoped algebraMap

namespace FermatSeptic

variable {K Ω F : Type*} [NontriviallyNormedField K] [NormedField Ω] [NormedAlgebra K Ω]
  [Field F] [Algebra K F] [CharZero K] [IsUltrametricDist Ω]

/-- The algebraic closure of the function field. -/
local notation "L" => AlgebraicClosure F

/-! ### Points where `x₃ / x₂` avoids the Fermat curve

This means that `ξ = x₃ / x₂` is a unit at `v` and `|a + ξ⁷ + υ⁷| ≥ 1` for all constants
`|a| = 1` and all functions `υ` on the curve. It holds where the residue of `ξ` is transcendental
and the residue field has characteristic two and genus at most one, since the Fermat curve of
degree seven has genus `15`.
The point scaled to norm one is `X.tangentAt v`, and `X.jet v σ` is the same in the order `σ`. -/

namespace AvoidsFermatCurve

omit [CharZero K] [IsUltrametricDist Ω] in
/-- `a + b ξ⁷` is not a seventh power modulo terms smaller than `a`. Let `ξ` satisfy
`|c + ξ⁷ + υ⁷| ≥ 1` at `v` for all constants `|c| = 1` and all functions `υ` on the curve
(`AvoidsFermatCurve`). Then for constants `a`, `b` of norm `r` no `υ⁷` is congruent to `a + b ξ⁷`
at `v` at the scale `r`: divide by `b` and take a seventh root of `-1 / b` in `K`. -/
theorem not_congruentAtScale [IsAlgClosed K] {v : Point K Ω L} {ξ : F} {a b : K} {r : ℝ}
    (avoids : AvoidsFermatCurve ξ v) (ha : ‖a‖ = r) (hb : ‖b‖ = r) (υ : F) :
    ¬CongruentAtScale r (v υ ^ 7) (algebraMap K Ω a + algebraMap K Ω b * v ξ ^ 7) := fun near ↦ by
  have ne : b ≠ 0 := norm_pos_iff.1 (near.pos.trans_eq hb.symm)
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (-b⁻¹) (by norm_num : 0 < 7)
  have unit : ‖a / b‖ = 1 := by simp [ha, hb, near.pos.ne']
  have factor : algebraMap K Ω a + algebraMap K Ω b * v ξ ^ 7 - v υ ^ 7 =
      algebraMap K Ω b * v (algebraMap K F (a / b) + ξ ^ 7 + (γ • υ) ^ 7 : F) := by
    have : algebraMap K Ω b ≠ 0 := (map_ne_zero _).2 ne
    simp [smul_pow, algebraMap.smul, Algebra.smul_def (A := Ω),
      Algebra.algebraMap_eq_smul_one (A := F), hγ, field, sub_eq_add_neg]
  refine near.norm_sub_lt.not_ge ?_
  -- The difference is `b` times a number of norm at least one.
  grw [norm_sub_rev, factor, norm_mul, norm_algebraMap', ← avoids.one_le _ unit, mul_one, hb]

variable {X : CurveWithTwoDerivatives K Ω F} {v : Point K Ω (AlgebraicClosure F)} {σ : Perm (Fin 4)}
  (generic : AvoidsFermatCurve (X.x (σ 3) / X.x (σ 2)) v)
include generic

/-- If `x₃ / x₂` avoids the Fermat curve at `v`, the coordinates taken in the order `σ`, then `x₂`
and `x₃` have the same norm at `v`. -/
theorem norm_x_eq : ‖(X.tangentAt v).x (σ 3)‖ = ‖(X.tangentAt v).x (σ 2)‖ := by
  simpa [X.x_tangentAt, div_eq_one_iff_eq, X.x_ne_zero] using generic.norm_eq

/-- If `x₃ / x₂` avoids the Fermat curve at `v`, the coordinates taken in the order `σ`, then
`|x₂|⁷ ≤ |x₂⁷ + x₃⁷ + y⁷|` at `v` for each function `y` on the curve, scaled like the coordinates.
-/
theorem norm_pow_le (y : F) : letI T := X.jet v σ
    ‖T.x 2‖ ^ 7 ≤ ‖T.x 2 ^ 7 + T.x 3 ^ 7 + (X.invMaxCoord v * v y) ^ 7‖ := by
  -- Take `a = 1` and `υ = y / x₂`. Multiplying by `|x₂|⁷` clears the denominators of the sum.
  have one_le : 1 ≤ ‖v (_ + (X.x (σ 3) / X.x (σ 2)) ^ 7 + (y / X.x (σ 2)) ^ 7 : F)‖ :=
    generic.one_le 1 norm_one _
  grw [← norm_pow, le_mul_of_one_le_right (norm_nonneg (_ ^ 7)) one_le, ← norm_mul]
  simp [X.x_tangentAt, mul_add, ← mul_pow, mul_assoc, mul_div_cancel₀, X.x_ne_zero]

/-- Order the coordinates by `σ`, and let `x₃ / x₂` avoid the Fermat curve at the point `v`. Then
the order `σ` is sorted at `v` (`IsSorted`): `|x₃| ≤ |x₂| ≤ |x₁| ≤ |x₀|`. The first inequality is an
equality by `norm_x_eq`. -/
theorem isSorted : (X.jet v σ).IsSorted := by
  -- With `y = x₁` the sum `x₂⁷ + x₃⁷ + y⁷` is `-x₀⁷`, and with `y = x₀` it is `-x₁⁷`.
  set T := X.jet v σ
  have le (j) : ‖T.x 2‖ ^ 7 ≤ ‖-(T.x 0 ^ 7 + T.x 1 ^ 7) + T.x j ^ 7‖ := by
    simpa only [T.pow_add_pow_eq_neg, neg_neg] using! generic.norm_pow_le (X.x (σ j))
  exact Tangent.isSorted_of_le (by simp [T, X.norm_x_tangentAt]) generic.norm_x_eq.le
    (zero := by simpa [pow_le_pow_iff_left₀] using le 1)
    (one := by simpa [pow_le_pow_iff_left₀] using le 0)

/-- Order the coordinates by `σ`, and let `x₃ / x₂` avoid the Fermat curve at `v`
(`AvoidsFermatCurve`). Let the tangent vector of the curve at `v` point nearly along a line of the
surface `∑ xᵢ⁷ = 0` with the pairing `a` (`InTube`). Then the line is `xᵢ⁷ + x₃⁷ = xₖ⁷ + xₗ⁷ = 0`
with `i = 0` or `i = 1`, and all four coordinates are units at `v`. -/
theorem exists_pairing_eq_and_norm_x_eq_one {a} (tube : (X.tangentAt v).InTube a) :
    ∃ i < 2, pairing (σ i) (σ 3) = a ∧ ∀ k, ‖(X.tangentAt v).x k‖ = 1 := by
  set x := (X.tangentAt v).x
  obtain ⟨i, rfl⟩ : ∃ i, pairing (σ i) (σ 3) = a := ⟨σ.symm (partner a (σ 3)), by simp⟩
  have ne : i ≠ 3 := by simpa using tube.ne_zero
  obtain rfl | hi : i = 2 ∨ i < 2 := by omega
  · -- In the tube of `01|23` we would have `(x₃ / x₂)⁷ ≡ -1`, a point of the Fermat curve.
    have le : ‖x (σ 2)‖ ^ 7 ≤ ‖x (σ 2) ^ 7 + x (σ 3) ^ 7‖ := by
      simpa using generic.norm_pow_le 0
    have lt : ‖x (σ 2) ^ 7 + x (σ 3) ^ 7‖ < ‖x (σ 2)‖ ^ 7 := by
      simpa [generic.norm_x_eq] using (tube.lt _ _ rfl).1
    exact (le.not_gt lt).elim
  -- In the tube of `i 3` the smallest coordinate `x₃` is a unit, as `xᵢ` is. So all four are.
  have three : 1 = ‖x (σ 3)‖ :=
    (generic.isSorted.norm_x_eq_one_of_lt_two hi).symm.trans (tube.norm_x_eq rfl)
  exact ⟨i, hi, rfl, fun k ↦ by simpa using generic.isSorted.norm_x_eq_one three.le (σ.symm k)⟩

end AvoidsFermatCurve

namespace CurveWithTwoDerivatives

variable (X : CurveWithTwoDerivatives K Ω F)

/-! ### Nearly constant forms `H`

Let `|E| ≤ t²` and `|H| ≤ t⁷` in all charts (`bound`). Let `c a` be a constant for each splitting
`a` of the four indices into two pairs (`pairing`), such that in each chart `τ` the form `Hᵢ`
differs by less than `t⁷` from the constant of the splitting that pairs `τ i` with `τ 3` (`congr`).
-/

section Constants

variable {X} {t : ℝ} {c : Fin 4 → K}
  (bound : ∀ τ, ∀ v ∈ X.chartDomain τ, (X.jet v τ).IsBoundedBy t)
  (congr : ∀ τ, ∀ v ∈ X.chartDomain τ, ∀ i, CongruentAtScale (t ^ 7)
    (algebraMap K Ω (c (pairing (τ i) (τ 3)))) ((X.jet v τ).weightSevenForm i))
include bound congr

/-- Let `|E| ≤ t²` and `|H| ≤ t⁷` in all charts, and let the forms `H` differ by less than `t⁷` from
constants that depend only on the pairing. If the tube of the pairing `a` (`InTube`) holds a point
at which all coordinates are units, then the constant of `a` has norm less than `t⁷`. -/
theorem norm_const_lt_of_inTube {v a} (tube : (X.tangentAt v).InTube a)
    (unit : ∀ k, ‖(X.tangentAt v).x k‖ = 1) : ‖c a‖ < t ^ 7 := by
  -- In a chart `τ` at `v` the pairing is `01|23`, and its form is `H₂`.
  obtain ⟨τ, hτ⟩ := X.exists_mem_chartDomain v
  obtain ⟨rfl, -⟩ := hτ.2 a tube
  have small : ‖(X.jet v τ).weightSevenForm 2‖ < t ^ 7 :=
    (bound τ v hτ).norm_weightSevenForm_two_lt hτ.1 ((Tangent.inTube_perm τ).2 tube) (unit <| τ ·)
  simpa using (congr τ v hτ 2).norm_lt small

/-- **At most one of the forms `Hₖ` reduces to a nonzero constant.** Let `K` be algebraically
closed. In all charts let the plane coefficients (`planeCoeff`) have `|Eₖ| < t²` and the three forms
of degree seven in `D x` (`weightSevenForm`) have `|Hₖ| ≤ t⁷`, and let `Hₖ` differ by less than `t⁷`
from a constant that depends only on the splitting `k 3 | i j` of the coordinates into two pairs.
Then in each order `σ` the constants of `H₀` and `H₁` do not both have the norm `t⁷`. -/
theorem exists_norm_const_ne_pow_seven [IsAlgClosed K] [Fact (‖(2 : Ω)‖ < 1)]
    (small : ∀ τ, ∀ v ∈ X.chartDomain τ, ‖(X.jet v τ).planeCoeff‖ < t ^ 2) (σ : Perm (Fin 4)) :
    ∃ i < 2, ‖c (pairing (σ i) (σ 3))‖ ≠ t ^ 7 := by
  -- Otherwise these constants `a₀`, `a₁` give a point of the Fermat curve.
  by_contra! large
  let a (i) := c (pairing (σ i) (σ 3))
  -- Take a point `v` at which `ξ = x₃ / x₂` avoids the Fermat curve. It lies off the tubes.
  let ξ := X.x (σ 3) / X.x (σ 2)
  obtain ⟨v, generic : AvoidsFermatCurve ξ v⟩ :=
    X.exists_avoidsFermatCurve (X.deriv_div_ne_zero (σ 3) (σ 2) (by simp))
  have off : (X.tangentAt v).OffTubes := fun _ tube ↦ by
    obtain ⟨i, hi, rfl, unit⟩ := generic.exists_pairing_eq_and_norm_x_eq_one tube
    exact (norm_const_lt_of_inTube bound congr tube unit).ne (large i hi)
  -- The order `σ` is sorted at `v`, so it is a chart there, and `|x₂| max |Wᵢⱼ| ≤ t`.
  have hv : v ∈ X.chartDomain σ := ⟨generic.isSorted, fun b ↦ (off b).elim⟩
  have le : (X.jet v σ).scaledPluckerNorm ≤ t :=
    (bound σ v hv).scaledPluckerNorm_le hv.1 (off.perm σ)
  -- One has `υ⁷ ≡ a₀ a₁ (a₀ + a₁ ξ⁷)` at `v` for the function `υ = Λ₀₃ Λ₀₂ Λ₂₃ x₀ / x₂`.
  let Λ := (X.tangent.perm σ).ratioLogDeriv
  let υ := X.x (σ 0) / X.x (σ 2) * (Λ 0 3 * Λ 0 2 * Λ 2 3)
  have fermat : CongruentAtScale ((t ^ 7) ^ 3) (v υ ^ 7)
      (algebraMap K Ω (a 0 * a 1 * a 0) + algebraMap K Ω (a 0 * a 1 * a 1) * v ξ ^ 7) := by
    simpa [Λ, υ, ξ, X.x_tangentAt_div, Tangent.ratioLogDeriv_perm] using
      Tangent.congruentAtScale_fermat hv.1 le (small σ v hv) generic.norm_x_eq
        (congr σ v hv 0).symm (congr σ v hv 1).symm
  -- This is impossible, as `ξ` avoids the Fermat curve and both constants have the norm `t²¹`.
  refine generic.not_congruentAtScale ?_ ?_ υ fermat <;> simp [a, large, pow_three']

end Constants

variable [IsAlgClosed K] [IsUltrametricDist K] [IsAlgClosed Ω] [HasGaussPoint K Ω]
  [Curve.IsFunctionField K F] [Fact (‖(2 : Ω)‖ < 1)]

/-- Let `K` and `Ω` be algebraically closed, with a Gauss point in `Ω`. In all charts let the plane
coefficients (`planeCoeff`) have `|Eₖ| < t²` and the three forms of degree seven in `D x`
(`weightSevenForm`) have `|Hₖ| ≤ t⁷`. Then no `Hₖ` has the norm `t⁷` at a point of a chart. -/
theorem norm_weightSevenForm_ne {t : ℝ}
    (bound : ∀ σ, ∀ v ∈ X.chartDomain σ, (X.jet v σ).IsBoundedBy t)
    (small : ∀ σ, ∀ v ∈ X.chartDomain σ, ‖(X.jet v σ).planeCoeff‖ < t ^ 2) {τ v₀}
    (mem : v₀ ∈ X.chartDomain τ) (i) : ‖(X.jet v₀ τ).weightSevenForm i‖ ≠ t ^ 7 := by
  -- Let `|Hᵢ| = t⁷`. The forms have the sum zero, so another `Hⱼ` has this norm, and `H₃ = 0`.
  intro attained
  set H := (X.jet v₀ τ).weightSevenForm
  have pos : 0 < t := (bound τ v₀ mem).pos
  obtain ⟨j, ne, le : ‖H i‖ ≤ ‖H j‖⟩ := exists_ne_norm_le (X.jet v₀ τ).sum_weightSevenForm i
  have other : ‖H j‖ = t ^ 7 :=
    ((norm_le_pi_norm H j).trans (bound τ v₀ mem).weightSevenForm_le).antisymm
      (attained.ge.trans le)
  have last : ‖H 3‖ ≠ t ^ 7 := by
    simpa [H, Tangent.weightSevenForm, Tangent.ratioLogDeriv] using (pow_pos pos 7).ne
  -- Put `i` and `j` first, by a change of order `w`.
  obtain ⟨w, rfl, rfl, fixed⟩ := exists_perm_of_nodup (k := i) (l := j) (m := 3) (by grind)
  have large : ∀ k < 2, ‖H (w k)‖ = t ^ 7 := by simp [Fin.forall_fin_succ, attained, other]
  -- The two forms reduce to constants of norm `t⁷`, which is impossible.
  obtain ⟨c, congr⟩ := X.exists_congruentAtScale_weightSevenForm bound small
  obtain ⟨k, hk, norm_ne⟩ := exists_norm_const_ne_pow_seven bound congr small (τ * w)
  exact norm_ne (by simpa [fixed] using (congr τ v₀ mem (w k)).norm_eq (large k hk))

/-- **The plane coefficients `Eₖ` do not all reduce to zero.** Let `K` and `Ω` be algebraically
closed, with a Gauss point in `Ω`. There is a `t` with `|E| ≤ t²` and `|H| ≤ t⁷` in all charts, for
the plane coefficients `Eₖ` and the forms `H` of weight seven, and `|Eₖ| = t²` for some `k` at some
point of some chart. In other words, if `t ≥ 0` and `t²` is the maximum of `|E|`, then `t > 0`
(`IsBoundedBy.pos`) and `|H| ≤ t⁷` everywhere. -/
theorem exists_norm_planeCoeff_eq :
    ∃ t, (∀ σ, ∀ v ∈ X.chartDomain σ, (X.jet v σ).IsBoundedBy t) ∧
      ∃ σ, ∃ v ∈ X.chartDomain σ, ∃ k, ‖(X.jet v σ).planeCoeff k‖ = t ^ 2 := by
  -- Let `t²` be the maximum of `|E|` and `s⁷` that of `|H|`. Then `s ≤ t`.
  obtain ⟨t, ht, plane_le, σ, v, mem, k, plane_eq⟩ :=
    X.exists_max_norm_eq_pow X.planeCoeff_mem_analyticOn two_pos
  obtain ⟨s, hs, form_le, τ, w, mem', i, form_eq⟩ :=
    X.exists_max_norm_eq_pow X.weightSevenForm_mem_analyticOn (n := 7) (by simp)
  have le : s ≤ t := not_lt.1 fun lt ↦ by
    have small (σ v) (hv : v ∈ X.chartDomain σ) : ‖(X.jet v σ).planeCoeff‖ < s ^ 2 := by
      grw [plane_le σ v hv, lt]
    exact X.norm_weightSevenForm_ne (fun σ v hv ↦ ⟨(small σ v hv).le, form_le σ v hv⟩) small mem' i
      form_eq
  exact ⟨t, fun σ v hv ↦ ⟨plane_le σ v hv, by grw [form_le σ v hv, le]⟩, σ, v, mem, k, plane_eq⟩

end CurveWithTwoDerivatives

end FermatSeptic
