import Lib.Automorphic.Meromorphic.Modular

/-!
# Wronskians of modular forms in affine coordinates

This file expresses Wronskians of modular forms by derivatives along affine coordinates. Let `X` be
a hermitian symmetric domain of dimension `N`. The *Wronskian* of `N + 1` functions on `X` is the
determinant of their values and first partial derivatives. Let `Γ` have level three, and let
nonzero forms that span the cusp forms of a large weight `k` embed `Γ \ X` in projective space (a
model `P`). A *Wronskian chart* `J` (`Model.WronskianChart`) is a choice of `N + 1` of these forms,
the first a boundary form `θ₀`, whose Wronskian `W` satisfies `ω W ^ k = ∏ u_l` for a constant `ω`
and `(N + 1) k + 1` coordinates `u_l` of `P` that divide `θ₀ ^ 2`. We assume that such charts cover
`P`, which makes it an *automorphic model* (`Model.IsAutomorphic`).

Dividing by `θ₀` turns `W` into the Jacobian determinant of the ratios `t` of the other `N` forms to
`θ₀`; so this determinant is not zero (`Model.IsAutomorphic.det_jacobian_ne_zero`). The main result
(`Model.IsAutomorphic.toMeromorphic_smul_wronskian_pow`) concerns the Wronskian `W'` of any `N + 1`
holomorphic functions: `ω W' ^ k / θ₀ ^ ((N + 1) k + 1) = w ^ k ∏ (u_l / θ₀)`, where `w` is the
Wronskian, along `t`, of their ratios to `θ₀`. `Lib.Automorphic.Tower.Hecke` applies it to Hecke
translates of forms.
-/

open Derivation

namespace HermitianDatum

variable {n k : ℕ} {κ : Type} {D : HermitianDatum n} {θ : (Fin n → ℝ) → κ → ℂ} {ω : ℂ}

/-- The powers `ω W ^ k`, in the ring of holomorphic functions. -/
local notation "G" => holomorphicComponent D (wronskianPowers k D θ ω)

/-- For holomorphic `θ_i` the equation `G_J = ω W_J ^ k` is valid in the ring of holomorphic
functions. -/
theorem holomorphicComponent_wronskianPowers (hθ : ∀ i, D.IsHolomorphic (θ · i)) (J) :
    G J = ω • wronskian D.fixedChart.derivation (D.holomorphicComponent θ ∘ J) ^ k :=
  toHolomorphic_eq_of_forall_apply_eq fun _ ↦ congrArg (ω * · ^ k) <|
    D.fixedChart.wronskian_apply fun l ↦ toHolomorphic_apply (hθ (J l))

/-! ### Ratios of forms as coordinates -/

namespace Model.IsAutomorphic

variable {P : D.Model} (hP : P.IsAutomorphic k)
include hP

/-- Each coordinate of an automorphic model is nonzero as a meromorphic function. -/
theorem meromorphicOfFun_ne_zero (i) : D.meromorphicOfFun (P.θ · i) ≠ 0 :=
  have ⟨y, ne⟩ := Function.ne_iff.1 (hP.restrict_ne_zero i)
  (isUnitIn_toMeromorphic ((toHolomorphic_apply (P.isHolomorphic i) y).trans_ne ne)).ne_zero

variable (J : P.WronskianChart k ω)

/-- The first member of the chart. -/
local notation "θ₀" => meromorphicOfFun D (Model.θ P · (J 0))
/-- The affine coordinates of the chart: the ratios of its other members to `θ₀`. -/
local notation "𝓉" => affineCoord D (Model.θ P · ∘ J)
/-- The ratios `θ_i / θ₀`. -/
local notation "𝓍" => fun i ↦ meromorphicOfFun D (θ · i) / θ₀

omit hP in
/-- The Wronskian `W` of the members of the chart, taken in the field of meromorphic functions, has
`ω W ^ k = ∏ u_l` for the coordinates `u_l` of the model that are listed by `J.factor`. -/
theorem _root_.HermitianDatum.Model.WronskianChart.smul_wronskian_pow :
    ω • wronskian D.fixedChart.del (fun l ↦ D.meromorphicOfFun (P.θ · (J l))) ^ k =
      ∏ l, D.meromorphicOfFun (P.θ · (J.factor l)) := by
  -- The identity `ω W ^ k = ∏ u_l` holds in the ring of holomorphic functions.
  let u := D.holomorphicComponent P.θ
  have chart : ω • wronskian D.fixedChart.derivation (u ∘ J) ^ k = J.monomial u := by
    rw [← holomorphicComponent_wronskianPowers P.isHolomorphic]
    exact toHolomorphic_eq_of_forall_apply_eq fun y ↦ by
      simpa [u, holomorphicComponent, toHolomorphic_apply (P.isHolomorphic _)] using!
        (J.wronskian_pow y y.2).symm
  simpa only [algebraMap.smul, map_pow, map_prod, Chart.toMeromorphic_wronskian] using!
    congrArg toMeromorphic chart

omit hP in
/-- Each factor `u_l` of the power of the Wronskian of the chart (`J.factor`) divides `θ₀ ^ 2`, and
the quotient is a coordinate of the model. -/
theorem _root_.HermitianDatum.Model.WronskianChart.exists_meromorphicOfFun_mul_eq (l) :
    ∃ i, D.meromorphicOfFun (P.θ · (J.factor l)) * D.meromorphicOfFun (P.θ · i) = θ₀ ^ 2 := by
  obtain ⟨i, eq⟩ := J.exists_mul_eq l
  -- The relation `X_u X_i = X_0 ^ 2` holds at all points, so in the field.
  have relation := aeval_meromorphicOfFun_eq_zero P.isHolomorphic
    (P := .X (J.factor l) * .X i - .X (J 0) ^ 2) (by simpa [sub_eq_zero] using eq)
  exact ⟨i, by simpa [sub_eq_zero] using relation⟩

/-- Let `θ₀` be the first member of the Wronskian chart `J` and `𝓉` the ratios of the others to it.
The Wronskian `W` of the members has `ω W ^ k = ∏ u_l` for coordinates `u_l` of the model
(`J.factor`). Then `ω` times the `k`-th power of the Jacobian determinant of `𝓉` is
`θ₀ ∏ (u_l / θ₀)`; the last product is written with `J.monomial`. -/
theorem smul_det_jacobian_pow : ω • (jacobian D.fixedChart.del 𝓉).det ^ k =
    θ₀ * J.monomial fun i ↦ D.meromorphicOfFun (P.θ · i) / θ₀ := by
  -- Multiply by `θ₀ ^ ((N + 1) k)`. Both sides become `ω W ^ k = ∏ u_l`.
  have ne := hP.meromorphicOfFun_ne_zero (J 0)
  apply mul_left_cancel₀ (pow_ne_zero ((D.dim + 1) * k) ne)
  calc _ = ω • wronskian D.fixedChart.del (fun l ↦ D.meromorphicOfFun (P.θ · (J l))) ^ k := by
        rw [wronskian_eq_pow_mul_det _ ne, mul_pow, pow_mul, mul_smul_comm]
        rfl
    _ = ∏ l, D.meromorphicOfFun (P.θ · (J.factor l)) := J.smul_wronskian_pow
    _ = _ := by
        -- There are `(N + 1) k + 1` factors `u_l`.
        simp [field, pow_succ]

/-- For the affine coordinates of a Wronskian chart, `ω` times the `k`-th power of their Jacobian
determinant is a nonzero meromorphic function. -/
theorem smul_det_jacobian_pow_ne_zero : ω • (jacobian D.fixedChart.del 𝓉).det ^ k ≠ 0 := by
  simp [hP.smul_det_jacobian_pow, hP.meromorphicOfFun_ne_zero, Finset.prod_ne_zero_iff]

include J in
/-- The constant `ω` of a Wronskian chart is not zero. -/
theorem factor_ne_zero : ω ≠ 0 := left_ne_zero_of_smul (hP.smul_det_jacobian_pow_ne_zero J)

/-- The ratios of a Wronskian chart are coordinates at a general point: their Jacobian determinant
is not identically zero. -/
theorem det_jacobian_ne_zero : (jacobian D.fixedChart.del 𝓉).det ≠ 0 :=
  ne_zero_pow hP.pos.ne' (right_ne_zero_of_smul (hP.smul_det_jacobian_pow_ne_zero J))

/-- The affine coordinates of a Wronskian chart are algebraically independent over `ℂ`. -/
theorem algebraicIndependent_affineCoord : AlgebraicIndependent ℂ 𝓉 :=
  Derivation.algebraicIndependent_of_det_ne_zero _ (hP.det_jacobian_ne_zero J)

/-- The `k`-th power of a Wronskian can be computed in the affine coordinates `𝓉` of a chart `J`.
Let `U_l = θ₀ x_l` be `N + 1` holomorphic functions with Wronskian `W`, where `N` is the dimension.
Let `w` be the Wronskian of the `x_l` along the `∂/∂𝓉`; the hypothesis `chain` describes `w` by the
chain rule. Then `ω W ^ k = θ₀ ^ ((N + 1) k + 1) w ^ k ∏ (u_l / θ₀)`, where the `u_l` are the
coordinates `J.factor` of the model. -/
theorem toMeromorphic_smul_wronskian_pow {U : _ → D.holomorphic} {x w}
    (rows : ∀ l, θ₀ * x l = toMeromorphic (U l))
    (chain : wronskian D.fixedChart.del x = w * (jacobian D.fixedChart.del 𝓉).det) :
    toMeromorphic (ω • wronskian D.fixedChart.derivation U ^ k) = θ₀ ^ D.wronskianDegree k *
      (J.monomial (fun i ↦ D.meromorphicOfFun (P.θ · i) / θ₀) * w ^ k) :=
  -- Take `θ₀` out of each row.
  calc _ = ω • wronskian D.fixedChart.del (θ₀ * x ·) ^ k := by
        rw [algebraMap.smul, map_pow, Chart.toMeromorphic_wronskian, funext rows]
        rfl
    _ = (θ₀ ^ (D.dim + 1) * w) ^ k * ω • (jacobian D.fixedChart.del 𝓉).det ^ k := by
        rw [wronskian_mul, chain, ← mul_assoc, mul_pow, mul_smul_comm]
    _ = _ := by
        rw [hP.smul_det_jacobian_pow J]
        ring

/-- The same formula for `G I = ω W ^ k`, where `W` is the Wronskian of the members with the indices
`I` of a family `θ` of holomorphic functions. -/
theorem wronskianPowers_div_eq (hθ : ∀ i, D.IsHolomorphic (θ · i)) {I w}
    (chain : wronskian D.fixedChart.del (𝓍 ∘ I) = w * (jacobian D.fixedChart.del 𝓉).det) :
    toMeromorphic (G I) / θ₀ ^ D.wronskianDegree k =
      J.monomial (fun i ↦ D.meromorphicOfFun (P.θ · i) / θ₀) * w ^ k := by
  have ne := hP.meromorphicOfFun_ne_zero (J 0)
  rw [holomorphicComponent_wronskianPowers hθ, div_eq_iff (pow_ne_zero _ ne), mul_comm]
  exact hP.toMeromorphic_smul_wronskian_pow J (fun _ ↦ mul_div_cancel₀ _ ne) chain

end Model.IsAutomorphic

end HermitianDatum
