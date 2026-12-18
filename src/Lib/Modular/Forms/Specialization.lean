import Lib.Modular.Forms.Family
import Lib.PowerSeries.PolarProduct
import Lib.Valuation.Congruence
import Lib.Valuation.Place.Chevalley

/-!
# Specialising formal solutions from a cusp to a point

This file constructs regular functions on `Y(N)` with poles of order at most `A g` at the cusps
`g ∈ SL(2, ℤ / N)` that vanish to given orders `μ` at the points `(a P + b) / d`, for a given
`P ∈ ℍ` and integers `a, d > 0` and `b`. Put `q_N τ = exp (2 π i τ / N)`. The values `x = q_N P` and
`y = q_N ((a P + b) / d)` lie on the curve `y ^ d = ζ_N ^ b x ^ a`. Let `P` vary near `∞` and expand
in `x`. The problem then has a formal version: find power series `T g` in `x` and `y`, not all zero,
that are divisible by the `(y ^ d - ζ_N ^ b x ^ a) ^ μ` and whose coefficients in `x`, times
`y ^ (-A g)`, are the expansions of regular functions. If the formal problem has a solution, then
the original one has a nonzero solution at every point `P` (`exists_le_orderAt_of_formal_solution`).

The vanishing is a system of linear equations in a space of finite dimension, whose coefficients are
convergent series in a root of `x`. Evaluation at `P` extends to a place of the field of all
series, which takes the formal solution, divided by its largest coordinate, to a solution at `P`.
The result is used in `New.Corollaries.Serre.Abel.Zeros`.
-/

open UpperHalfPlane Finset PowerSeries LaurentSeries Function.Periodic
open ZMod (stdAddChar)
open scoped MatrixGroups Manifold

namespace Modular

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] (P : ℍ)

open QSeriesFunction in
omit [NeZero M] in
/-- Formal Laurent series `cᵢ`, not all zero, have a substitute for their values at a point `P ∈ ℍ`:
complex numbers `vᵢ`, not all zero, such that every relation `∑ cᵢ hᵢ = 0` gives `∑ vᵢ hᵢ(P) = 0`.
Here the `hᵢ` are functions on `ℍ`, read in the first sum as series in `exp (2 π i τ / M)`. -/
theorem exists_specialization_linear_relations {c : ι → ℂ⸨X⸩} (hc : c ≠ 0) : ∃ v : ι → ℂ, v ≠ 0 ∧
    ∀ h : ι → QSeriesFunction M, ∑ i, c i * (h i).series = 0 → ∑ i, v i * h i P = 0 := by
  -- By Chevalley's theorem evaluation at `P` extends to a homomorphism `π` on a valuation ring `V`
  -- of the field of series. The quotients `w i` by the largest `c l` lie in `V`; take their values.
  obtain ⟨V, ψ, π, -, series_eq : V.subtype.comp ψ = series, value_eq : π.comp ψ = value P⟩ :=
    (series (N := M)).exists_valuationSubring_comp_eq (value P)
      (by simp +contextual [map_eq_zero_iff _ series_injective])
  obtain ⟨l, ne, largest⟩ := exists_ne_zero_forall_map_le V.valuation hc
  let w (i) : V := ⟨c i / c l, V.div_mem_of_valuation_le (largest i)⟩
  have one : w l = 1 := Subtype.ext (div_self ne)
  refine ⟨π ∘ w, Function.ne_iff.2 ⟨l, by simp [one]⟩, fun h relation => ?_⟩
  have integral : ∑ i, w i * ψ (h i) = 0 := Subtype.ext <| by
    simpa [w, ← series_eq, sum_div, div_mul_eq_mul_div] using congr($relation / c l)
  have values (i) : π (ψ (h i)) = h i P := congr($value_eq (h i))
  simpa [values] using congr(π $integral)

/-- **From formal to actual zeros.** A formal combination of functions that vanishes on a curve
gives an actual combination that vanishes at a point. Let `cᵢ(x)` be formal power series, not all
zero, and `P ∈ ℍ`. There are numbers `vᵢ`, not all zero and depending only on `c`, `P` and `M`, that
play the role of the values `cᵢ(q_N P)`, which need not converge.
Let the functions `hᵢ` have the expansions `γᵢ(y)`, and let `∑ cᵢ(x) γᵢ(y)` be divisible by
`(y ^ d - ζ_N ^ b x ^ a) ^ μ`, where `a > 0` and `d` divides a fixed `M`. Then `∑ vᵢ hᵢ` vanishes to
order at least `μ` at `(a P + b) / d`.
In `ℂ⟦X⟧⟦X⟧` the variables are `x = X` and `y = C X`, and `C (C u)` is the constant `u`; the root of
unity `ζ_N ^ b` is `stdAddChar b`, and `(a P + b) / d` is `moebiusAct !![a, b; 0, d] P`. -/
theorem exists_le_orderAt_sum_of_binomial_dvd {c : ι → ℂ⟦X⟧} (hc : c ≠ 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧
      ∀ (a d μ : ℕ) (b : ℤ), 0 < a → d ∣ M →
      ∀ (γ : ι → ℂ⟦X⟧) (h : ι → QSeriesFunction N), (∀ i, (h i).series = γ i) →
        (C X ^ d - C (C (stdAddChar (b : ZMod N))) * X ^ a) ^ μ ∣ ∑ i, map C (c i) * C (γ i) →
        μ ≤ orderAt (∑ i, v i • h i :) (moebiusAct !![a, b; 0, d] P) := by
  -- Put `x = t ^ M`, and solve at `P` the equations of level `N M`.
  let c' (i) : ℂ⸨X⸩ := substXPow M (c i)
  obtain ⟨v, v_ne, solves⟩ := exists_specialization_linear_relations (N * M) P (c := c')
    (by simpa [c', funext_iff, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] using hc)
  refine ⟨v, v_ne, fun a d μ b ha d_dvd γ h hγ dvd => ?_⟩
  obtain ⟨r, rfl⟩ := exists_eq_mul_left_of_dvd d_dvd
  -- The curve is `x = t ^ (r d)`, `y = z t ^ (r a)`.
  let z : ℂ := stdAddChar (r * b : ZMod (N * (r * d)))
  have root : stdAddChar (b : ZMod N) = z ^ d := by
    rw [← stdAddChar_natCast_mul (r * d), ← AddChar.map_nsmul_eq_pow]
    exact congrArg _ (by push_cast; ring)
  have ne : r * a ≠ 0 := mul_ne_zero (left_ne_zero_of_mul (NeZero.ne (r * d))) ha.ne'
  rw [root] at dvd
  -- The sum vanishes at the point, and its derivative vanishes to one order less.
  induction μ generalizing h γ with
  | zero => simp
  | succ μ ih =>
    set f := ∑ i, v i • h i
    set τ := moebiusAct !![a, b; 0, d] P
    have value : f τ = 0 := by
      -- On the curve the sum is a linear equation for the `cᵢ`, with the translates as
      -- coefficients.
      let δ (i) : ℂ⟦X⟧ := expand _ ne (rescale z (γ i))
      have expansion (i) :
          HasQExpansion (N * (r * d)) (fun τ => h i (moebiusAct !![a, b; 0, d] τ)) (δ i) :=
        .comp_moebiusAct_upperTriangular (hγ i ▸ (h i).hasQExpansion) ne rfl b
      have formal : ∑ i, expand _ (NeZero.ne (r * d)) (c i) * δ i = 0 :=
        sum_expand_mul_eq_zero_of_binomial_dvd ne _ (dvd_of_mul_left_dvd dvd)
      have relation : ∑ i, c' i * δ i = 0 := by
        simp only [c', substXPow_coe, ← map_mul, ← map_sum, formal, map_zero]
      simpa [f] using solves (fun i => (expansion i).toQSeriesFunction) relation
    have derivative : μ ≤ orderAt f.deriv τ := by
      -- The derivative is the same combination of the derivatives, whose series are the `θ γᵢ`.
      let θ : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧ := (C (N⁻¹ : ℂ) * X) • d⁄dX
      have series_eq (i) : (h i).deriv.series = θ (γ i) := by
        simp [θ, hγ, QSeriesFunction.deriv, LaurentSeries.derivative_coe, -derivative_apply,
          -map_inv₀]
      simpa only [f, map_sum QSeriesFunction.deriv, map_smul QSeriesFunction.deriv] using
        ih _ _ series_eq (pow_dvd_sum_derivation θ dvd)
    grw [Nat.cast_succ, derivative]
    simp [orderAt_normalizedDeriv_add_one f.mdifferentiable, value]

/-- **Specialisation.** A formal solution of the problem "poles at most `A g` at the cusps `g`,
zeros at the points `(a P + b) / d`" gives a solution for every `P ∈ ℍ`. Let `T g`, for
`g ∈ SL(2, ℤ / N)`, be power series in `x` and `y`, not all zero. For each `k` let their
coefficients of `x ^ k`, times `y ^ (-A g)`, be the expansions of a regular function on `Y(N)`. Then
some regular `f ≠ 0` has poles of order at most `A g`, and `f g` vanishes to order at least `μ` at
`(a P + b) / d` whenever `(y ^ d - ζ_N ^ b x ^ a) ^ μ` divides `T g`, `a > 0`, and `d` divides a
fixed `M`. As above `x = X`, `y = C X` and `ζ_N ^ b = stdAddChar b`; `.single (-A g) 1` is
`y ^ (-A g)`, and `riemannRochSpace N A` holds the regular functions with these bounds on poles. -/
theorem exists_le_orderAt_of_formal_solution {A : SL(2, ZMod N) → ℤ} {T : SL(2, ZMod N) → ℂ⟦X⟧⟦X⟧}
    (T_ne : T ≠ 0)
    (coeff_regular : ∀ k, ∃ t : regularFunctions N,
      ∀ g, (t g).series = .single (-A g) 1 * ↑(coeff k (T g))) :
    ∃ f ∈ riemannRochSpace N A, f ≠ 0 ∧
      ∀ g (a d μ : ℕ) (b : ℤ), 0 < a → d ∣ M →
        (C X ^ d - C (C (stdAddChar (b : ZMod N))) * X ^ a) ^ μ ∣ T g →
        μ ≤ orderAt (f g) (moebiusAct !![a, b; 0, d] P) := by
  -- Write `T g = ∑ cᵢ(x) γᵢ(y)`, where the `y ^ (-A g) γᵢ` are the members of a basis `e`.
  let e := Module.finBasis ℂ (riemannRochSpace N A)
  choose γ hγ using fun i g => show ∃ γ : ℂ⟦X⟧, ((e i).1 g).series = .single (-A g) 1 * ↑γ from
    exists_eq_single_mul_coe ((e i).2 g)
  -- The function `t k` given by the coefficients of `x ^ k` has coordinates the `coeff k (cᵢ)`.
  choose t t_eq using coeff_regular
  have pole_le (k g) : (-A g : ℤ) ≤ (t k g).series.orderTop :=
    t_eq k g ▸ ((startsWith_single (-A g) 1).mul (startsWith_ofPowerSeries _)).le_orderTop
  let row (k : ℕ) : riemannRochSpace N A := ⟨t k, pole_le k⟩
  let c (i) : ℂ⟦X⟧ := mk fun k => e.repr (row k) i
  have T_eq (g) : T g = ∑ i, map C (c i) * C (γ i g) := by
    -- Compare the coefficients of `x ^ k y ^ l` in the expansion of the row `k` in the basis.
    ext k l
    have row_eq : t k g = ∑ i, coeff k (c i) • (e i).1 g := by
      simpa [c, -Module.Basis.sum_repr] using congr(Subtype.val $(e.sum_repr (row k)) g).symm
    suffices coeff l (coeff k (T g)) = ∑ i, coeff k (c i) * coeff l (γ i g) by simpa
    simpa [hγ, t_eq, HahnSeries.coeff_sum, HahnSeries.coeff_single_mul]
      using congr(($row_eq).series.coeff (l - A g))
  -- The function `f` has the values of the `cᵢ` as coordinates.
  have c_ne : c ≠ 0 := fun zero => T_ne (funext fun g => by simp [T_eq, zero])
  obtain ⟨v, v_ne, le_order⟩ := exists_le_orderAt_sum_of_binomial_dvd (N := N) M P c_ne
  let f := e.equivFun.symm v
  have f_ne : f ≠ 0 := e.equivFun.symm.map_ne_zero_iff.2 v_ne
  refine ⟨f, f.2, Subtype.coe_ne_coe.2 f_ne, fun g a d μ b ha d_dvd dvd => ?_⟩
  -- Multiply by `w = q ^ A g` to remove the poles.
  obtain ⟨w, w_ne, hw⟩ : ∃ w : QSeriesFunction N, (∀ τ, w τ ≠ 0) ∧ w.series = .single (A g) 1 :=
    ⟨(hasQExpansion_single _ _).toQSeriesFunction, by simp [zpow_ne_zero, qParam_ne_zero], rfl⟩
  have total : w * f.1 g = ∑ i, v i • (w * (e i).1 g) := by simp [f, mul_sum]
  have series_eq (i) : (w * (e i).1 g).series = γ i g := by simp [hw, hγ, ← mul_assoc]
  have le : μ ≤ orderAt (w * f.1 g :) (moebiusAct !![a, b; 0, d] P) := by
    rw [total]
    exact le_order a d μ b ha d_dvd _ _ series_eq (T_eq g ▸ dvd)
  rwa [map_mul, orderAt_mul_of_ne_zero w.mdifferentiable (f.1 g).mdifferentiable (w_ne _)] at le

end Modular

