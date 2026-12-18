import Lib.Pluricanonical.Logarithmic
import Lib.Resolution.SmallFrames
import Lib.Elimination.Coordinates.Sizing

/-!
# Pluricanonical forms with small coefficients

This file bounds the degree and height of generators of the space of regular `m`-canonical forms.
Let `K / k` be a function field in characteristic zero with an affine model `X`, whose coordinates
include a transcendence basis `z`. Bounds are values of a sequence `σ` (`GrowthScale`) that
increases so fast that it absorbs Ackermann's function `ack 4` (`GrowthScale.Absorbs`). A function
is small, of level `s`, if it is a root of a nonzero polynomial over `z` and finitely many fixed
constants with degree and logarithmic height at most `σ s` (`AffineModel.smallFunctions`).

If the coordinates are few and small (`IsSmallModel`) and `m` is bounded, the regular forms
`f (dz)^m` are spanned by those with small `f`
(`IsSmallModel.span_pluriforms_inter_smallFunctions`). At each valuation ring, effective resolution
gives small members `v` such that `(dv)^m` divides every regular form, and these conditions with
small data cut out a space with small generators. The result is used for pluricanonical images
(`Lib.Pluricanonical.FibrePower.Invariants`), in `Lib.Pluricanonical.FibrePower.Copies` and in
`New.Faltings.Shafarevich.GeneralType.GaloisDescent`.

Reference: for the bounds on resolution, cf. Bierstone, Grigoriev, Milman, Włodarczyk, Effective
Hironaka resolution and its complexity, 2011, arXiv version, Thm 6.4.2.
-/

namespace FunctionField.AffineModel.IsSmallModel

open Set Size

variable {k K ν : Type} [Field k] [CharZero k] {𝔠 : Finset k} [Field K] [Algebra k K] [Finite ν]
  {σ : GrowthScale} {s m : ℕ} {X : AffineModel k K ν 𝔠} (hX : X.IsSmallModel σ s)
      (hσ : σ.Absorbs (ack 4))
include hX hσ

/-- At each valuation ring `O` over `k`, one form of bounded degree and height divides all regular
`m`-canonical forms. Let `X` have equations bounded by `σ s` (`IsSmallModel`). There are members
`v₁, …, vₙ` of `O`, with equations of degree and logarithmic height at most `σ (s + 1100)` (by
effective resolution), such that `ω = dv₁ ∧ ⋯ ∧ dvₙ ≠ 0` and the quotients of regular
`m`-canonical forms by `ω^m` lie in `O`. -/
theorem exists_forall_div_jacobian_pow_mem {O : ValuationSubring K} (hO : O.IsOver k) :
    ∃ v : Fin X.n → K, (∀ l, v l ∈ X.smallFunctions σ (s + 1100) ∩ O) ∧ jacobian X.D v ≠ 0 ∧
      ∀ m : ℕ, ∀ f ∈ pluriforms k X.parameters m, f / jacobian X.D v ^ m ∈ O := by
  -- Take a test frame `v` at `O`. It consists of units.
  obtain ⟨v, frame, tests⟩ := hX.exists_isSmallLogFrame_mem_of_isDivisorial hσ hO (Δ := ∅)
    fun V _ ↦ notMem_empty V
  have units (l) : O.valuation (v l) = 1 := frame.valuation_eq_one (fun V _ ↦ notMem_empty V) l
  refine ⟨v, fun l ↦ ⟨frame.mem_smallFunctions l, O.mem_of_valuation_le_one _ (units l).le⟩,
    (X.basis.jacobian_ne_zero_iff v).2 frame.basis, fun m f hf ↦ ?_⟩
  -- The quotient by `(dlog v)^m` is the value of the form on the fields `v ∂/∂v`.
  have quotient : f / logJacobian X.D v ^ m ∈ O := tests _ fun V hV tangent ↦
    X.basis.div_logJacobian_pow frame.basis f m ▸ hf V hV _ tangent
  -- The forms `dlog v` and `dv` differ by the unit `∏ vᵢ`, so both quotients have the same
  -- valuation.
  simpa [← O.valuation_le_one_iff, logJacobian_eq_jacobian_div_prod, units] using quotient

/-- **The regular `m`-canonical forms are spanned by forms of bounded degree and height.** Let `z`
be the transcendence basis among the coordinates of an affine model `X`. Suppose that the
coordinates are boundedly many and satisfy equations of degree and logarithmic height at most `σ s`
over `z` and the fixed constants (`IsSmallModel`), for a scale `σ` that absorbs `ack 4`, and let
`m ≤ σ s`. Then the regular forms `f (dz)^m` are spanned over `k` by those for which `f` satisfies
such an equation with the bound `σ (s + 1450)`. Most of the shift from `s` to `s + 1450` comes from
effective resolution of singularities. -/
theorem span_pluriforms_inter_smallFunctions (hm : m ≤ σ s) :
    Submodule.span k (pluriforms k X.parameters m ∩ X.smallFunctions σ (s + 1450)) =
      pluriforms k X.parameters m := by
  -- At each ring `O` the product `f * c O` is regular, for a small `c O` made from members `v O`.
  refine (Submodule.span_le.2 inter_subset_left).antisymm fun f hf ↦ ?_
  choose! v small J_ne divides using
    fun O hO ↦ hX.exists_forall_div_jacobian_pow_mem hσ (O := O) hO
  let c (O) := (jacobian X.D (v O) ^ m)⁻¹
  let S := X.smallFunctions σ (s + 1210)
  have c_small (O) (hO : O.IsOver k) : c O ∈ S := by
    -- The `v O` have level `s + 1100`; the determinant costs 43 levels, power and inverse the rest.
    have J_small : jacobian X.D (v O) ∈ X.smallFunctions σ (s + 1100 + 43) :=
      (hX.mono (by omega)).jacobian_mem_smallFunctions hσ.id_of_ack fun l ↦ (small O hO l).1
    small
  have regular (O) (hO : O.IsOver k) : f * c O ∈ O := by
    simpa only [div_eq_mul_inv] using divides O hO m f hf
  -- So `f` is a combination of small functions `g` that inherit its regularity: each `O` has a twin
  -- `V`, with the same members in `S`, such that `f * a ∈ V` implies `g * a ∈ O`.
  have spanned : f ∈ Submodule.span k {g ∈ X.smallFunctions σ (s + 1450) |
      ∀ O : ValuationSubring K, O.IsOver k → ∃ V : ValuationSubring K, V.IsOver k ∧
        S ∩ V = S ∩ O ∧ ∀ a ∈ S, f * a ∈ V → g * a ∈ O} :=
    (hX.mono (by omega)).mem_span_of_exists_mul_mem hσ
      fun O hO ↦ ⟨c O, c_small O hO, by simp [c, J_ne O hO], regular O hO⟩
  refine Submodule.span_mono ?_ spanned
  rintro g ⟨g_small, passes⟩
  refine ⟨fun O hO ↦ ?_, g_small⟩
  obtain ⟨V, hV, twin, inherits⟩ := passes O hO.isOver
  -- Then `g (dz)^m` is a regular multiple of `(d (v V))^m` at `O`, and the `v V` lie in `O`.
  have mem (l) : v V l ∈ O :=
    (twin.le ⟨smallFunctions_mono (by omega) (small V hV l).1, (small V hV l).2⟩).2
  have coefficient : g * c V ∈ O := inherits _ (c_small V hV) (regular V hV)
  have factor : g = g * c V * jacobian X.D (v V) ^ m := by simp [c, J_ne V hV]
  rw [factor]
  exact mul_jacobian_pow_mem_formsAt X.basis coefficient mem

end FunctionField.AffineModel.IsSmallModel
