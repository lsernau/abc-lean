import Lib.Derivation.NormalCrossings
import Lib.Scheme.SmoothProper.Variety
import Lib.Valuation.Derivation.Coordinates

/-!
# Local coordinates and top forms on a smooth variety

This file bounds a rational form of top degree by a Jacobian determinant of local coordinates. Let
`V` be a smooth proper variety of dimension `n` over a field `k`, with function field `V.K`, and let
`x` be a point. *Coordinates* at `x` (`FunctionField.IsLocalCoordinates`) are étale coordinates: a
transcendence basis `z₁, …, zₙ` in the local ring whose differentials generate those of that ring.
Any finite family of generators of the ring of an affine chart about `x` contains coordinates at `x`
(`IsCoordinates.exists_isLocalCoordinates_localRing`).

Let `k` have characteristic zero, let `τ` be a transcendence basis of `V.K`, and write `dτ` for
`dτ₁ ∧ ⋯ ∧ dτₙ`. If `κ` is a local equation at `x` of the divisor of the form `φ dτ`, then
`|φ| ≤ |κ · dz / dτ|` for each valuation ring that contains the local ring of `x`
(`valuation_le_mul_jacobian`). The reason is that `dz` generates the canonical sheaf at `x`
(`isRegularFormAt_smul_wedge_iff`). These results, and the passage of normal crossings from the
stalk to the local ring, are used for Vojta's inequality, in
`New.Vojta.Inequality.Scheme.SmallFrames`; the first also gives the transcendence basis of an atlas
in `Lib.Scheme.SmoothProper.Presentation`.
-/

open AlgebraicGeometry CategoryTheory Module Set FunctionField

namespace SmoothProperVariety

variable {k : Type} [Field k] {V : SmoothProperVariety k} {τ z : Fin V.dim → V.K}
  {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} {x : V.X} {K : V.Divisor} {φ κ : V.K}
  {O : ValuationSubring V.K}

/-- An equation `h`, about a closed point `x`, of a normal crossings divisor is an element of the
local ring of `x` with normal crossings. -/
theorem Divisor.IsNormalCrossings.exists_hasNormalCrossings {D : V.Divisor} {h : V.K}
    (hD : D.IsNormalCrossings) (closed : IsClosed {x}) (hh : D.IsEquationOn U h) (hx : x ∈ U.1) :
    ∃ mem : h ∈ localRing x, HasNormalCrossings (⟨h, mem⟩ : localRing x) := by
  -- In the stalk at `x`, the divisor has an equation `a` with normal crossings, and `h = e a` for a
  -- unit `e`.
  obtain ⟨a, a_eq, crossings : HasNormalCrossings a⟩ := hD x closed
  obtain ⟨e, e_eq⟩ := (hh.isUnitIn_div hx).mem
  have unit : IsUnit e := isUnitIn_algebraMap_iff.1 (e_eq ▸ hh.isUnitIn_div hx)
  obtain rfl : algebraMap _ V.K (e * a) = h := by
    rw [map_mul, e_eq, a_eq, div_mul_cancel₀ _ (D.eqn_ne_zero x)]
  let ι : _ ≃+* localRing x := stalkEquivLocalRing x
  exact ⟨⟨e * a, rfl⟩, crossings.map ι (associated_unit_mul_left a e unit)⟩

/-! ### Local coordinates -/

/-- Let `t` generate the ring of regular functions on the affine chart `U` (`IsCoordinates`). At
each point `x` of `U` some `dim V` of the `t j` are étale coordinates
(`FunctionField.IsLocalCoordinates`): a transcendence basis whose differentials generate those of
the local ring. -/
theorem IsCoordinates.exists_isLocalCoordinates_localRing (ht : IsCoordinates U t) (hx : x ∈ U.1) :
    ∃ I : Fin V.dim → Fin s, FunctionField.IsLocalCoordinates (localRing x) (t ∘ I) := by
  -- The local ring is a localisation of `k[t]`, so the `dt j` span its differentials. It is smooth.
  lift t to Fin s → localRing x using ht.apply_mem_localRing hx
  obtain ⟨_, centre⟩ := V.isModel.exists_isCentre x
  have localization := localRing_eq.trans ((ht.isAffineChart hx).stalk_eq_localAt centre hx)
  exact exists_isLocalCoordinates_comp (k := k) (span_range_eq_top_of_eq_localAt localization)
    (by simp [V.isModel.trdeg_eq_of_smoothOfRelativeDimension V.dim])

/-! ### Top forms -/

variable [CharZero k]
variable (hz : FunctionField.IsLocalCoordinates (localRing x) z)
include hz

/-- If `z` are étale coordinates at `x`, then `f dz` is regular at `x` iff `f` is. -/
theorem isRegularFormAt_smul_wedge_iff {f : V.K} :
    IsRegularFormAt x (f • topWedge k z) ↔ f ∈ localRing x := by
  refine ⟨?_, fun hf ↦ ⟨1, fun _ ↦ f, fun _ ↦ z, fun _ ↦ ⟨hf, hz.mem⟩, by simp⟩⟩
  rintro ⟨T, c, y, mem, form_eq : f • topWedge k z = ∑ a, c a • topWedge k (y a)⟩
  -- The coefficient `f` is the value of the form on the fields `∂/∂zᵢ`, which preserve regularity.
  obtain rfl : f = ∑ a, c a * jacobian (partials k z) (y a) := by
    simpa [formPairing_topWedge, hz.basis.jacobian_self] using
      congr(formPairing (partials k z) $form_eq)
  exact sum_mem fun a _ ↦
    mul_mem (mem a).1 (jacobian_mem fun j l ↦ hz.partials_mem l ((mem a).2 j))

/-- Let `τ` be a transcendence basis, let `K` be the divisor of the top form `φ dτ`, and let `κ` be
an equation of `K` on an affine open set about `x`. If `z` are étale coordinates at `x`, with
Jacobian `dz / dτ`, then `|φ| ≤ |κ · dz / dτ|` for the valuation `|·|` of each valuation ring `O`
that contains the local ring of `x`. -/
theorem valuation_le_mul_jacobian (hO : (localRing x : Set V.K) ⊆ O) (hτ : IsTranscendenceBasis k τ)
    (hK : K.IsDivisorOf (φ • topWedge k τ)) (hκ : K.IsEquationOn U κ) (hx : x ∈ U.1) :
    O.valuation φ ≤ O.valuation (κ * jacobian (partials k τ) z) := by
  -- The form `φ dτ / κ` is regular at `x`, hence so is its coefficient with respect to `dz`.
  set J := jacobian (partials k τ) z
  have ne : J ≠ 0 := (hτ.jacobian_ne_zero_iff _).2 hz.basis
  have regular : IsRegularFormAt x (κ⁻¹ • φ • topWedge k τ) :=
    (hK.2 x _).2 (by simpa [inv_mul_eq_div] using! (hκ.isUnitIn_div hx).inv_mem)
  have wedge_eq : topWedge k z = J • topWedge k τ := hτ.topWedge_eq_smul z
  have form_eq : κ⁻¹ • φ • topWedge k τ = (φ / (κ * J)) • topWedge k z := by
    simp [wedge_eq, smul_smul, ← div_div, ne, inv_mul_eq_div]
  rw [form_eq, isRegularFormAt_smul_wedge_iff hz] at regular
  exact (O.valuation_le_iff_div_mem (mul_ne_zero (hκ.ne_zero hx) ne)).2 (hO regular)

end SmoothProperVariety
