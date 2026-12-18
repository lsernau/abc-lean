import Lib.Field.Transcendence.Derivation
import Lib.Curve.Divisor.RiemannRoch
import Lib.Curve.Extension.Fibre
import Lib.GeometricField.PlaceSum

/-!
# Logarithmic derivations and the residue theorem over `ℂ(t)^alg`

This file states the residue theorem for the forms `τ dt`, `τ ∈ Ω = ℂ(t)^alg`, without reference to
a curve on which `τ` is defined. At a place `v` of `Ω` let `u = t - a` have a zero or a pole. At a
simple pole the residue of `τ dt = u τ · du / u` is the value of `u τ` times the order of `u`. To be
free of the curve, the order is replaced by the size of `u`: put `ℓ = -log |u| · u`
(`Place.logFactor`). Then `ℓ τ` reduces at `v` to a real number `ρ` if and only if, on a curve,
`τ dt` has at most a simple pole at the point below `v`, with residue `ρ / s`, where `s` is `-log`
of the size of a uniformiser there (`Place.logFactor_mul_sub_mem_nonunits_iff`); here `a` reduces
to `ρ` if `a - ρ` lies in the maximal ideal at `v`. For example `ℓ (dγ/dt) / γ` reduces to
`-log |γ|` (`Place.div_sub_mem_nonunits`). If `ℓ τ` reduces to a real number at every place, these
numbers form a function of degree zero (`hasDegree_zero_of_sub_mem_nonunits`).
The curves are those of the levels (`Level`), the finite extensions of `ℂ(t)` in `Ω`.

The theorem gives the formulas of Mumford and Noether (`Lib.CurveFamily.Mumford.Formula`); `d/dt` is
also used in `New.Curves.CanonicalClass`.
-/

open Real IntermediateField

noncomputable section

namespace GeometricField

/-- The differential `dt` is not zero in any field `K` above `ℂ(t)`, such as `Ω` or a level. So
`d/dt` (`Curve.derivation ℂ gen`) is a derivation that takes the value `1` at `t`. -/
theorem diff_gen_ne_zero {K : Type} [Field K] [Algebra ℂ K] [Algebra (RatFunc ℂ) K]
    [IsScalarTower ℂ (RatFunc ℂ) K] : Curve.diff ℂ (gen ℂ K) ≠ 0 := fun zero ↦
  -- If `dt = 0`, then every derivation vanishes on `t`, so `t` is algebraic.
  transcendental_gen <| Derivation.isAlgebraic_of_forall_apply_eq_zero fun D ↦ by
    simpa using congrArg D.liftKaehlerDifferential zero

/-- On every level the derivation `d/dt` of the curve is the restriction of that of `Ω`. -/
theorem Level.coe_derivation {N : Level} (γ : N.1) :
    (Curve.derivation ℂ (gen ℂ N.1) γ : Ω) = Curve.derivation ℂ (gen : Ω) γ :=
  -- Both take the value `1` at `t`.
  (Derivation.extends_of_apply_eq (isTranscendenceBasis_gen N.1)
    (by simp [Curve.derivation_self diff_gen_ne_zero]) γ).symm

/-- An element of `Ω` that is transcendental over `ℂ` has a nonzero derivative. -/
theorem derivation_gen_ne_zero {a : Ω} (ha : Transcendental ℂ a) :
    Curve.derivation ℂ gen a ≠ 0 := by
  obtain ⟨N, a, rfl⟩ := exists_level_coe_eq a
  simpa [← N.coe_derivation] using Curve.derivation_ne_zero (diff_gen_ne_zero (K := N.1))
    (Transcendental.diff_ne_zero (mt (·.algebraMap) ha))

/-! ### Residues at one place -/

namespace Place

variable (v : Place)

/-- The factor `ℓ = -log |u| · u` at `v`, where `u = t - a` and `a` is the value of `t` at the point
of the line below `v`, or some constant if `t` has a pole there; so `u` has a zero or a pole at `v`.
It turns `d/dt` into the logarithmic derivation `-log |u| · u d/du`. Its purpose is that the
reduction of `ℓ τ` at `v` gives the residue of `τ dt` (`logFactor_mul_sub_mem_nonunits_iff`). -/
def logFactor : Ω :=
  let u := gen - algebraMap ℂ Ω ((v.under ⊥).value (gen ℂ _))
  algebraMap ℂ Ω (-log (v.abs u) : ℝ) * u

/-- The residue of `dγ / γ` at the point below `v` is the order of `γ`. Times the generator of the
value group it is `-log |γ|`. -/
theorem res_inv_smul_diff_mul {N : Level} (γ : N.1) :
    (v.under N).res (γ⁻¹ • Curve.diff ℂ γ) * v.valueGroupGenerator N = (-log (v.abs γ) : ℝ) := by
  simp [Curve.Place.res_inv_smul_diff, log_abs_eq_neg_ord_mul_valueGroupGenerator]

/-- **The residue of `τ dt` as a value at a place.** Let `τ` lie in a finite extension `N` of
`ℂ(t)`, let `P` be the point of its curve below `v`, and `s = -log |π|` for a uniformiser `π` at
`P`. Then `v.logFactor * τ` is congruent to a real number `ρ` modulo the maximal ideal at `v` if and
only if `τ dt` has at most a simple pole at `P`, with the residue `ρ / s`. -/
theorem logFactor_mul_sub_mem_nonunits_iff {N : Level} {τ : N.1} {ρ : ℝ} :
    v.logFactor * τ - algebraMap ℂ Ω ρ ∈ v.ring.nonunits ↔
      -1 ≤ (v.under N).ordForm (τ • Curve.diff ℂ (gen ℂ N.1)) ∧
      (v.under N).res (τ • Curve.diff ℂ (gen ℂ N.1)) * v.valueGroupGenerator N = ρ := by
  -- We have `ℓ = c u` with the constant `c = -log |u| = s · ord u`. So `η = dt / ℓ = du / (c u)`
  -- has a simple pole with the residue `1 / s`, and `τ dt = g η` for the function `g = ℓ τ`.
  set P := v.under N
  let u := gen ℂ N.1 - algebraMap ℂ _ ((v.under ⊥).value (gen ℂ _))
  let c := -log (v.abs u)
  let η := (c : ℂ)⁻¹ • u⁻¹ • Curve.diff ℂ u
  let g := algebraMap ℂ _ c * u * τ
  have c_ne : (c : ℂ) ≠ 0 := by
    -- On the line, `u` has a zero or a pole.
    have order := (v.under ⊥).ord_sub_value_ne_zero transcendental_gen
    exact mod_cast (neg_eq_iff_eq_neg.2 (v.log_abs_eq_neg_ord_mul_valueGroupGenerator ⊥ _)).trans_ne
      (mul_ne_zero (mod_cast order) (v.valueGroupGenerator_pos ⊥).ne')
  have form : g • η = τ • Curve.diff ℂ (gen ℂ N.1) := by
    have u_ne : u ≠ 0 := fun zero ↦ c_ne (by simp [c, zero])
    simp only [g, η, ← algebraMap_smul N.1 (c : ℂ)⁻¹, smul_smul, map_inv₀, ← mul_inv, mul_comm _ τ]
    simp [u, c_ne, u_ne, -mul_inv_rev]
  have residue : P.res η * v.valueGroupGenerator N = 1 := by
    rw [map_smul, smul_mul_assoc, v.res_inv_smul_diff_mul u]
    exact inv_mul_cancel₀ c_ne
  have pole : P.ordForm η = -1 := by
    have neg : ¬0 ≤ P.ordForm η := fun le ↦ by simp [P.res_eq_zero_of_ordForm_nonneg le] at residue
    rw [P.ordForm_const_smul (inv_ne_zero c_ne)] at neg ⊢
    linarith [P.neg_one_le_ordForm_inv_smul_diff u]
  -- The maximal ideal at `v` meets the level in the maximal ideal at `P`.
  calc v.logFactor * τ - algebraMap ℂ Ω ρ ∈ v.ring.nonunits
    _ ↔ v.abs (g - algebraMap ℂ N.1 ρ : N.1) < 1 := by
        rw [v.ring.mem_nonunits_iff, AbsoluteValue.valuation_lt_one_iff]
        rfl
    _ ↔ P.1 g ≤ 1 ∧ P.value g = ρ := by rw [v.abs_lt_one_iff, ← Curve.mem_fibre, P.mem_fibre_iff]
    _ ↔ _ := by
        rw [← form, P.neg_le_ordForm_smul_iff (fun zero ↦ by simp [zero] at pole) zero_le_one, pole]
        exact and_congr_right fun regular ↦ by
          rw [P.res_smul_of_simple_pole P.deg_eq_one regular pole.ge, mul_assoc, residue, mul_one]

/-- Let `ℓ = -log |u| · u` (`logFactor`), where `u = t - a` has a zero or a pole at `v`. The
logarithmic derivative `ℓ (dγ/dt) / γ` is congruent to the real number `-log |γ|` modulo the maximal
ideal at `v`. This is the fact that the residue of `dγ / γ` is the order of `γ`. -/
theorem div_sub_mem_nonunits (γ : Ω) :
    v.logFactor * Curve.derivation ℂ gen γ / γ - algebraMap ℂ Ω (-log (v.abs γ) : ℝ) ∈
      v.ring.nonunits := by
  -- On a curve that carries `γ`, the form `(γ' / γ) dt = dγ / γ` has the residue `ord γ`.
  obtain ⟨N, γ, rfl⟩ := exists_level_coe_eq γ
  let τ : N.1 := γ⁻¹ * Curve.derivation ℂ (gen ℂ N.1) γ
  have level : Curve.derivation ℂ (gen : Ω) γ / γ = τ := by
    simp [τ, N.coe_derivation, inv_mul_eq_div]
  have form : τ • Curve.diff ℂ (gen ℂ N.1) = γ⁻¹ • Curve.diff ℂ γ := by
    rw [mul_smul, Curve.derivation_smul_diff diff_gen_ne_zero]
  rw [mul_div_assoc, level, v.logFactor_mul_sub_mem_nonunits_iff, form]
  exact ⟨(v.under N).neg_one_le_ordForm_inv_smul_diff γ, v.res_inv_smul_diff_mul γ⟩

end Place

/-! ### The residue theorem -/

/-- **The residue theorem** over `Ω`. Suppose that `v.logFactor * τ` reduces to a real number `ρ v`
at every place `v`, so that `τ dt` has at most simple poles, with real residues. Then `ρ` has
degree zero. -/
theorem hasDegree_zero_of_sub_mem_nonunits {τ : Ω} {ρ : Place → ℝ}
    (h : ∀ v : Place, v.logFactor * τ - algebraMap ℂ Ω (ρ v) ∈ v.ring.nonunits) :
    (places ℂ).HasDegree ρ 0 := by
  -- On a level that contains `τ` the residues of `τ dt` form a real divisor `D` of degree zero,
  -- which gives the function `ρ`.
  obtain ⟨N, τ, rfl⟩ := exists_level_coe_eq τ
  let ω := τ • Curve.diff ℂ (gen ℂ N.1)
  have finite := Curve.Place.finite_support_res ω
  let D := (Finsupp.ofSupportFinite _ finite).mapRange Complex.re rfl
  obtain rfl : ρ = (·.localHeight N D) := funext fun v ↦ by
    obtain ⟨-, residue⟩ := v.logFactor_mul_sub_mem_nonunits_iff.1 (h v)
    simpa [D, Place.localHeight] using! congr(($residue).re).symm
  have residue_theorem : ∑ P ∈ finite.toFinset, P.res ω = 0 :=
    (finsum_eq_sum _ finite).symm.trans (Curve.finsum_res_eq_zero ω)
  have degree : D.degree = 0 :=
    (Finsupp.degree_mapRange Complex.reAddGroupHom _).trans congr(($residue_theorem).re)
  simpa [degree] using N.hasDegree D

end GeometricField
