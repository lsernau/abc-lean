import Lib.Automorphic.BailyBorel.EtaleLocus
import Lib.Automorphic.Degree.Embedding
import Lib.Automorphic.Meromorphic.Basic
import Lib.Derivation.Determinant
import Lib.Elimination.Ideal.Relation
import Lib.Elimination.Derivation.Tangent
import Lib.Elimination.Integral.Denominator
import Lib.Elimination.Root.Derivative
import Lib.Elimination.Tactic
import Lib.Polynomial.Derivative.Directional
import Lib.Elimination.Size

/-!
# Modular functions

This file reads automorphic forms as meromorphic functions, and their ratios as coordinates. On a
hermitian symmetric domain of dimension `N`, a *form* of weight `m` for an arithmetic group `Λ` is a
function of *moderate growth* (holomorphic, of polynomial growth) that transforms by the `m`-th
power of the automorphy factor. Let `t_0, …, t_N` be coordinates of positive weight of a projective
model that form a `WronskianChart`, so that their Wronskian `det (t_i, ∂_1 t_i, …, ∂_N t_i)`
vanishes only where `t_0` does. Then the `t_i / t_0` are local coordinates where `t_0 ≠ 0`
(`Model.WronskianChart.isCoordAt`). For forms `B ≠ 0` of weight `k` and `F` of weight `k j`, the
quotient `F / B ^ j` is invariant (`mem_formSpace_iff_compAut_eq`). It is a polynomial in ratios of
cusp forms if `k` is large and `B` is a boundary form (`IsBoundaryForm`), a notion whose definition
contains the required polynomial identity (`GeneratesForms.exists_aeval_div_eq`).
`Lib.Automorphic.Jet`, `New.Shimura.SmallForms` and `New.Period.Translates.AuxiliaryForms` use this.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric
domains, 1966.
-/

open Matrix RiemannDomain.Meromorphic Set Size
open Derivation (jacobian)

noncomputable section

namespace HermitianDatum

open _root_.HermitianDatum.Meromorphic

variable {n : ℕ} {D : HermitianDatum n} {Λ : Subgroup D.aut} {σ : GrowthScale} {s k m : ℕ}
  {y : D.domain} {x : D.Meromorphic} {c : D.Chart} {f f' : (Fin n → ℝ) → ℂ}
  {b : Matrix (Fin n) (Fin n) ℝ} {τ : Fin D.dim → D.Meromorphic}

/-! ### Holomorphic functions and their quotients -/

variable (D) in
/-- The map from the algebra of functions of moderate growth (holomorphic on the domain, of
polynomial growth) to the field of meromorphic functions. Its range is the ring of functions of
moderate growth in this field. -/
def moderateGrowthToMeromorphic : D.moderateGrowth →ₐ[ℂ] D.Meromorphic :=
  (IsScalarTower.toAlgHom ℂ D.holomorphic _).comp D.moderateGrowthToHolomorphic

/-- The partial derivatives of a function of moderate growth have moderate growth. -/
theorem Chart.del_mem_range_moderateGrowthToMeromorphic
    (hx : x ∈ D.moderateGrowthToMeromorphic.range)
    (p : Fin D.dim) : c.del p x ∈ D.moderateGrowthToMeromorphic.range := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, eq⟩ := c.derivation_mem_range_moderateGrowthToHolomorphic p ⟨f, rfl⟩
  exact ⟨g, (congrArg toMeromorphic eq).trans (c.del_toMeromorphic ..).symm⟩

section Polynomial

variable {ι : Type} {u : ι → (Fin n → ℝ) → ℂ} (hu : ∀ i, D.IsHolomorphic (u i))
  {P : MvPolynomial ι ℂ}
include hu

/-- If the holomorphic function `F` is a polynomial in holomorphic functions at all points of the
domain, then it is this polynomial in the field of meromorphic functions. -/
theorem aeval_meromorphicOfFun {F : D.holomorphic}
    (values : ∀ y : D.domain, P.eval (u · y) = F.1 y) :
    P.aeval (fun i => D.meromorphicOfFun (u i)) = toMeromorphic F := by
  -- It is this polynomial in the ring of holomorphic functions.
  obtain rfl : P.aeval (fun i ↦ D.toHolomorphic (u i)) = F :=
    Subtype.ext (funext fun y ↦ (aeval_holomorphicComponent_apply hu P y).trans (values y))
  exact P.aeval_algebraMap_apply _ _

/-- A polynomial relation between the values of holomorphic functions at all points of the domain
holds in the field of meromorphic functions. -/
theorem aeval_meromorphicOfFun_eq_zero (vanishes : ∀ y ∈ D.domain, P.eval (u · y) = 0) :
    P.aeval (fun i => D.meromorphicOfFun (u i)) = 0 :=
  (aeval_meromorphicOfFun hu (F := 0) fun y ↦ vanishes y y.2).trans (map_zero _)

end Polynomial

/-- A holomorphic function with a nonzero value at `y` is a unit of the ring of functions regular
at `y`: its inverse is the quotient `1 / F`, whose denominator is nonzero at `y`. -/
theorem isUnitIn_toMeromorphic {F : D.holomorphic} (ne : F.1 y ≠ 0) :
    IsUnitIn (D.riemannDomain.regularAt y) (toMeromorphic F) :=
  ⟨by simpa using ne_of_apply_ne (·.1 y) ne, toMeromorphic_mem_regularAt _ y,
    by simpa using! div_mem_regularAt (P := 1) ne⟩

/-- A quotient of holomorphic functions whose denominator is nonzero at `y` is regular at `y`, and
its value is the quotient of the values. -/
theorem value_div_meromorphicOfFun (hf : D.IsHolomorphic f) (hf' : D.IsHolomorphic f')
    (ne : f' y ≠ 0) :
    D.meromorphicOfFun f / D.meromorphicOfFun f' ∈ D.riemannDomain.regularAt y ∧
    (D.meromorphicOfFun f / D.meromorphicOfFun f').value y = f y / f' y := by
  rw [← toHolomorphic_apply hf, ← toHolomorphic_apply hf'] at *
  exact ⟨div_mem_regularAt ne, value_div ne⟩

/-! ### Translates and weights -/

variable (k) in
/-- Composing a ratio `f / f'` of holomorphic functions with an automorphism `b` gives the ratio of
the translates `f ∣ b` and `f' ∣ b`, taken in any one weight `k`. -/
theorem compAut_div (hb : D.IsRealAut b) (hf : D.IsHolomorphic f) (hf' : D.IsHolomorphic f') :
    compAut D b (D.meromorphicOfFun f / D.meromorphicOfFun f') =
      D.meromorphicOfFun (D.slash k b f) / D.meromorphicOfFun (D.slash k b f') := by
  -- A translate is the composite with `b` times a power of the Jacobian determinant, which cancels.
  have unit := ((D.fixedChart.isUnit_det_autJacobian hb).pow k).map D.riemannDomain.toMeromorphic
  simp only [meromorphicOfFun, hb.toHolomorphic_slash hf, hb.toHolomorphic_slash hf', map_div₀,
    D.fixedChart.slashHom_eq, map_mul, mul_div_mul_left _ _ unit.ne_zero, compAut_toMeromorphic hb]

section Denominator

variable {j : ℕ} {B F : D.holomorphic} (hB : B ∈ D.formSpace Λ k)
  (eq : toMeromorphic B ^ j * x = toMeromorphic F)
include hB eq

/-- If `B` is a form of weight `k` for `Λ`, then `γ ∈ Λ` takes `F / B ^ j` to `(F ∣ γ) / B ^ j`,
where the translate is taken in the weight `k j`. -/
theorem pow_mul_compAut {γ} (hγ : γ ∈ Λ) : toMeromorphic B ^ j * compAut D (D.realMatrix γ) x =
    toMeromorphic ((isRealAut_coe γ).slashHom (k * j) F) := by
  -- Write `B = B ∣ γ`. A translate is the composite with `γ` times a power of the Jacobian.
  rw [← (mem_formSpace_iff.1 hB).2 γ hγ]
  simp only [D.fixedChart.slashHom_eq, map_mul, map_pow, ← eq,
    ← compAut_toMeromorphic (isRealAut_coe γ)]
  ring

/-- Let `B ≠ 0` be a form of weight `k`. A holomorphic function `F` is a form of weight `k j` if and
only if it has moderate growth and `F / B ^ j` is invariant. -/
theorem mem_formSpace_iff_compAut_eq (ne : toMeromorphic B ≠ 0) : F ∈ D.formSpace Λ (k * j) ↔
    F ∈ D.moderateGrowthToHolomorphic.range ∧ ∀ γ ∈ Λ, compAut D (D.realMatrix γ) x = x := by
  refine mem_formSpace_iff.trans (and_congr_right' (forall₂_congr fun γ hγ ↦ ?_))
  rw [← (IsFractionRing.injective _ D.Meromorphic).eq_iff, ← pow_mul_compAut hB eq hγ, ← eq,
    mul_right_inj' (pow_ne_zero j ne)]

end Denominator

/-- **Functions with poles along a boundary form are polynomials.** Let the `θ_i` span the cusp
forms of a large weight `k` (`GeneratesForms`), and let `f ≠ 0` be a boundary form of this weight
(`IsBoundaryForm`): a cusp form, like a power of `Δ`, that decays fast and whose powers multiply
forms into polynomials in cusp forms. If `F` is a form of weight `k j`, then `F / f ^ j` is a
homogeneous polynomial of degree `2 j + 1` in the `θ_i / f`. -/
theorem GeneratesForms.exists_aeval_div_eq {κ : Type} [Fintype κ] {θ : (Fin n → ℝ) → κ → ℂ}
    (hθ : D.GeneratesForms Λ k θ) (boundary : D.IsBoundaryForm k f) (ne : D.meromorphicOfFun f ≠ 0)
    {j F} (hF : F ∈ D.formSpace Λ (k * j)) (eq : D.meromorphicOfFun f ^ j * x = toMeromorphic F) :
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous (2 * j + 1) ∧
      P.aeval (fun i ↦ D.meromorphicOfFun (θ · i) / D.meromorphicOfFun f) = x := by
  -- By the definition of a boundary form, `f ^ (j + 1) F` is such a polynomial in the `θ_i`.
  obtain ⟨g, hg, values⟩ := hF
  obtain ⟨P, hP, P_eq⟩ := hθ.exists_pow_mul_eq_eval boundary j g hg
  have product : P.aeval (fun i ↦ D.meromorphicOfFun (θ · i)) =
      toMeromorphic (D.toHolomorphic f ^ (j + 1) * F) :=
    aeval_meromorphicOfFun (hθ.mem_boundedForms · |>.1) fun y ↦ by
      simp [← P_eq y y.2, toHolomorphic_apply boundary.mem.1, ← values, restrict]
  refine ⟨P, hP, ?_⟩
  rw [hP.aeval_div, product, map_mul, map_pow, ← eq, ← meromorphicOfFun]
  field

/-! ### The affine coordinates `t_i / t_0` -/

variable (D) in
/-- The affine coordinate `t_{i+1} / t_0` of `N + 1` holomorphic functions, as a meromorphic
function on the domain. -/
def affineCoord (t : (Fin n → ℝ) → Fin (D.dim + 1) → ℂ) (i : Fin D.dim) : D.Meromorphic :=
  D.meromorphicOfFun (t · i.succ) / D.meromorphicOfFun (t · 0)

/-! ### Wronskians and local coordinates -/

variable (c) in
/-- The inclusion of the holomorphic functions commutes with derivatives, so with Wronskians. -/
theorem Chart.toMeromorphic_wronskian (U : Fin (D.dim + 1) → D.holomorphic) :
    toMeromorphic (Derivation.wronskian c.derivation U) =
      Derivation.wronskian c.del (toMeromorphic ∘ U) :=
  Derivation.map_wronskian fun p _ ↦ c.del_toMeromorphic p _

/-- **The chain rule for Wronskians.** The Wronskian in the chart is the Wronskian along the
`∂/∂τ_i` times the Jacobian determinant of the coordinates `τ`. -/
theorem Chart.wronskian_del_eq (hτ : (jacobian c.del τ).det ≠ 0)
    (u : Fin (D.dim + 1) → D.Meromorphic) :
    Derivation.wronskian c.del u =
      Derivation.wronskian (c.partialDerivWrt τ) u * (jacobian c.del τ).det :=
  Derivation.wronskian_comp (.id _) _ fun p i => congrFun₂ (jacobian_del_eq_mul u hτ) i p

/-- If `x` is a root of a nonzero polynomial over `ℤ[τ]` of degree and logarithmic height at most
`σ s`, then so is `∂x/∂τ_i`, with the later bound `σ (s + 22)`. -/
theorem Chart.partialDerivWrt_mem_smallPolyRoots (hτ : (jacobian c.del τ).det ≠ 0)
    (hx : x ∈ smallPolyRoots (σ s) (range τ)) (i) :
    c.partialDerivWrt τ i x ∈ smallPolyRoots (σ (s + 22)) (range τ) := by
  -- Differentiate implicitly; the derivatives of the `τ_j` are `0` and `1`.
  refine mem_smallPolyRoots_of_le (derivation_mem_smallPolyRoots _ hx ?_) (by omega)
  rintro _ ⟨j, rfl⟩
  rw [partialDerivWrt_coord_eq_ite hτ]
  split_ifs <;> small

/-- **Local coordinates.** Let `t_i = θ_(J i)` be coordinates of a projective model that form a
`WronskianChart` of positive weight `k`, so that their Wronskian vanishes only where `t_0` does.
At each point `y` with `t_0 y ≠ 0` the ratios `t_i / t_0` are local coordinates. -/
theorem Model.WronskianChart.isCoordAt {P : D.Model} {ω} (J : P.WronskianChart k ω) (pos : 0 < k)
    (first_ne : P.θ y (J 0) ≠ 0) : D.fixedChart.IsCoordAt (D.affineCoord (P.θ · ∘ J)) y := by
  set c := D.fixedChart
  have ht (i) : D.IsHolomorphic (P.θ · (J i)) := P.isHolomorphic _
  refine ⟨fun i => (value_div_meromorphicOfFun (ht i.succ) (ht 0) first_ne).1, ?_⟩
  -- Both `t_0` and the Wronskian `W` are holomorphic and nonzero at `y`, so they are units there.
  let t (l) := D.toHolomorphic (P.θ · (J l))
  let W := Derivation.wronskian c.derivation t
  have values (l) : ∀ x, (t l).1 x = P.θ x (J l) := toHolomorphic_apply (ht l)
  have ht₀ : IsUnitIn _ (toMeromorphic (t 0)) :=
    isUnitIn_toMeromorphic ((values 0 y).trans_ne first_ne)
  have hW : IsUnitIn _ (toMeromorphic W) := isUnitIn_toMeromorphic <|
    (c.wronskian_apply values).trans_ne (J.wronskian_ne_zero pos y.2 first_ne)
  -- The Jacobian determinant of the ratios is `W / t_0 ^ (N + 1)`.
  have product : toMeromorphic W =
      toMeromorphic (t 0) ^ (D.dim + 1) * (jacobian c.del (D.affineCoord (P.θ · ∘ J))).det :=
    (c.toMeromorphic_wronskian t).trans (Derivation.wronskian_eq_pow_mul_det _ ht₀.ne_zero)
  simpa [product, ht₀.ne_zero] using hW.div (ht₀.pow (D.dim + 1))

end HermitianDatum
