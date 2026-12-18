import Lib.Hermitian.Datum.Faithful
import New.Period.Translates.AuxiliaryForms.ExponentialHeight

/-!
# Height bounds for the projective coordinates of an arithmetic quotient

In the period bound all heights of forms are measured against the projective coordinates `Θ_i` of
one fixed quotient of the domain `𝒳`. This file collects the bounds on the `Θ_i` that
`Interpolation` and `Jets` start from (`HasDominatedCoordinates`), and shows that they hold for a
bounded quasi-split congruence tower (`hasDominatedCoordinates`). The `Θ_i` are forms of weight `k`
for the group of the model at the bottom of a congruence tower `T`; it contains the group of level
`T.M`. A *Hecke map* of denominator `N` is a rational automorphism `β` with `N β` and `N β⁻¹`
integral (`autDenLE B`: those with `N ≤ B`), and `slashHom` is `F ↦ F ∣ β`.

There are two bounds, with a constant `C` that depends only on `T`. First, on each affine chart
(`Model.Atlas`) one integer clears the denominators of derivatives at a level `M ≤ 2 ^ X`, and its
products with the partial derivatives of the quotients `x_i = Θ_i / Θ_b` are at most
`2 ^ (C (X + 2)) ‖x‖ ^ C` at all places; here `Θ_b` is the first member of the chart. Second, the
values `(Θ_i ∣ β)(x₀)` at the CM base point have logarithmic height at most `C (C + ⌈log₂ N⌉)`.
The constant is a term `τ t` of a growth scale (`GrowthScale`), an increasing sequence with
`τ t ^ τ.dim t ≤ τ (t + 1)`, where `τ.dim t` bounds the rank. For example `a, b ≤ τ t` gives
`a b ≤ τ (t + 1)`, so offsets such as `t + 15` count arithmetic steps.
-/

open Matrix Pointwise Size Derivation

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s t : ℕ}

local notation "Θ" => holomorphicComponent D (Model.θ (CongruenceTower.baseModel T))

/-- The weight of the coordinates `Θ_i`. -/
local notation "k" => CongruenceTower.weight T

variable (T τ t) in
/-- The projective coordinates `Θ_i` of the lowest quotient in the tower `T`, forms of weight `k` on
the domain `𝒳` for the group of that quotient, have bounded heights: their derivatives are bounded
at all places by powers of `|Θ|`, and their values on the Hecke orbit of the CM base point `x₀` are
small. All constants are the term `τ t` of the growth scale `τ`. It also bounds the Lie algebra and
`x₀` (`HasSmallSpecialBasePoint`), and the size of the embedding `Θ` (`IsEmbeddingOfSizeLE`). The
`Θ_i` span the cusp forms, and charts cover the quotient (`Model.IsAutomorphic`). -/
structure CongruenceTower.HasDominatedCoordinates : Prop extends D.HasSmallSpecialBasePoint τ t,
    D.IsEmbeddingOfSizeLE T.baseModel.Γ k (τ t) T.baseModel.θ, T.baseModel.IsAutomorphic k where
  /-- Each bound `τ.dim` for exponents is at least exponential in the one before. -/
  dimAbsorbs : τ.DimAbsorbs (2 ^ ·)
  /-- The constant bounds the level. -/
  level_le : T.M ≤ τ t
  /-- The group of the model contains that of level `T.M`. -/
  le_group : D.congruenceSubgroup T.M ≤ T.baseModel.Γ
  /-- On each chart the inequalities of Bernstein and Schwarz (`SchwarzAllPlaces`) apply to the
  functions of a level `M ≤ 2 ^ X`, in each degree `m ≥ τ t` and at each cost `g ≥ m (X + 2)`. -/
  exists_isSmallAffineRing {J : T.baseModel.Atlas k} {m} (large : τ t ≤ m) {M X g}
    (hM : M ∈ Set.Ioc 0 (2 ^ X)) (le : m * (X + 2) ≤ g)
    (A : IsChartOfLevel J (D.congruenceSubgroup M)) :
    ∃ w, IsSmallAffineRing g m w A.coord A.partialDeriv
  /-- For every `Y`, the values `(Θ_i ∣ β)(x₀)` for Hecke maps `β` of one denominator at most
  `2 ^ Y` have logarithmic height at most `τ t (τ t + Y)`. -/
  hasSmallHeckeValues : D.HasSmallHeckeValues k Θ (τ t) (τ t)

/-- **Coordinates with height bounds exist.** Let `σ s` bound the data of the tower `T`, and let the
scale `τ` have the same bounds `dim` for exponents as `σ` (`IsBoundedQuasiSplit`, which gives
`σ u ≤ τ (u + 1)`). If `t ≥ s + 10 ^ 8`, the `Θ_i` have the bounds of `HasDominatedCoordinates` with
the constant `τ t`. The offset `10 ^ 8` is a crude bound for the steps of the scale that the
bounds use. -/
theorem CongruenceTower.IsBoundedQuasiSplit.hasDominatedCoordinates
    (hT : T.IsBoundedQuasiSplit σ τ s) (ht : s + 10 ^ 8 ≤ t) : T.HasDominatedCoordinates τ t := by
  -- The bounds of `ExponentialHeight` are exponential in a term of `σ`. As `σ` grows fast, they
  -- are below a later term of `σ`, so below `τ t`.
  have model : T.baseModel.IsSmall k σ s := hT.isSmall_baseModel
  have size_le {u} (le : u < t) : σ u ≤ τ t := (hT.size_le u).trans (τ.mono le)
  have cost {u} (lt : u + 2 < t) : 2 ^ σ u ≤ τ t :=
    (hT.absorbs.id_of_ack.le_of_le_two_pow le_rfl).trans (size_le lt)
  have values := model.hasSmallHeckeValues ⟨T.M.pos, hT.level_le⟩ hT.group_eq
  exact
    { model with
      toHasSmallSpecialBasePoint := hT.hasSmallSpecialBasePoint.mono (by omega)
      toIsEmbeddingOfSizeLE := model.toIsEmbeddingOfSizeLE.mono (size_le (by omega))
      dimAbsorbs := hT.dimAbsorbs_two_pow
      level_le := hT.level_le.trans (size_le (by omega))
      le_group := hT.group_eq.ge
      exists_isSmallAffineRing large :=
        model.exists_isSmallAffineRing (large.trans' (cost (by omega)))
      hasSmallHeckeValues :=
        values.of_le (size_le (by omega)) ⟨cost (by omega), Nat.lt_two_pow_self.le⟩ }

namespace CongruenceTower.HasDominatedCoordinates

variable (h : T.HasDominatedCoordinates τ t)
include h

/-- The property passes to a scale `ρ` and a step `u` with larger bounds, if the exponents `ρ.dim`
also grow as the field `dimAbsorbs` asks. -/
theorem of_le {ρ : GrowthScale} {u : ℕ} (hρ : ρ.DimAbsorbs (2 ^ ·)) (dim_le : τ.dim t ≤ ρ.dim u)
    (le : τ t ≤ ρ u) : T.HasDominatedCoordinates ρ u :=
  { h with
    toHasSmallSpecialBasePoint := h.toHasSmallSpecialBasePoint.of_le dim_le le
    toIsEmbeddingOfSizeLE := h.toIsEmbeddingOfSizeLE.mono le
    dimAbsorbs := hρ
    level_le := h.level_le.trans le
    exists_isSmallAffineRing large := h.exists_isSmallAffineRing (le.trans large)
    hasSmallHeckeValues := h.hasSmallHeckeValues.of_le le ⟨le, Nat.lt_two_pow_self.le⟩ }

theorem mono {u : ℕ} (le : t ≤ u) : T.HasDominatedCoordinates τ u :=
  h.of_le h.dimAbsorbs (τ.dim_mono le) (τ.mono le)

/-- The number `ℓ = (dim 𝒳 + 1) k` is at most `τ (t + 2)`. -/
theorem dim_add_one_mul_weight_le : (D.dim + 1) * k ≤ τ (t + 2) := by
  small [h.dim_domain_le, h.weight_le]

variable (J : T.baseModel.Atlas T.weight)

/-- The Wronskian of the coordinates `J.frame` of a chart is not zero at any point `y` where the
first member `Θ (J 0)` of the chart is not zero. -/
theorem wronskian_apply_ne_zero {y} (ne : (Θ (J 0)).1 y ≠ 0) :
    (wronskian D.fixedChart.derivation J.frame).1 y ≠ 0 := by
  -- The chart is étale. By definition its frame is a constant `u` times its members, and `u` is a
  -- root of `wronskianFactor`, which is not zero. So the Wronskian gains the factor
  -- `u ^ (dim + 1)`.
  have values (i) : ∀ x, (Θ i).1 x = _ := toHolomorphic_apply (T.baseModel.isHolomorphic i)
  have etale : (wronskian D.fixedChart.derivation (Θ ∘ J)).1 y ≠ 0 :=
    (D.fixedChart.wronskian_apply fun l ↦ values (J l)).trans_ne
      (J.wronskian_ne_zero h.pos y.2 (by rwa [← values]))
  obtain ⟨u, u_ne, scaled⟩ : ∃ u ≠ (0 : ℂ), J.frame = fun l ↦ u • (Θ ∘ J) l :=
    ⟨_, by simp [h.factor_ne_zero J], rfl⟩
  simp only [scaled, Algebra.smul_def, wronskian_mul]
  exact mul_ne_zero (pow_ne_zero _ u_ne) etale

/-- The charts may be taken with each deeper level. -/
theorem isChartOfLevel_mul (M) : IsChartOfLevel J (D.congruenceSubgroup (T.M * M)) where
  automorphic := h.toIsAutomorphic
  le := (congruenceSubgroup_anti (dvd_mul_right ..)).trans h.le_group

/-- For a Hecke map `β` of denominator at most `2 ^ τ t` the `(Θ_i ∣ β)(x₀)` have a common
denominator and numerators with conjugates at most `2 ^ τ (t + 15)`. -/
theorem hasSmallDenominator {β} (hβ : β ∈ D.autDenLE (2 ^ τ t)) :
    HasSmallDenominator (τ (t + 15)) fun i => evalAtPoint D.basePoint (hβ.1.slashHom k (Θ i)) :=
  (h.hasSmallHeckeValues.hasSmallDenominator_slashHom hβ).mono (by small)

end CongruenceTower.HasDominatedCoordinates

end HermitianDatum
