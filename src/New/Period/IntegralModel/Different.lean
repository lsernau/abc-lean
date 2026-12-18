import Lib.Derivation.Unramified
import Lib.Polynomial.Homogeneous.Basic
import Lib.Hermitian.IntegralModel.AffineChart
import Lib.Hermitian.IntegralModel.GoodReduction

/-!
# The different bounds the Jacobian of a Hecke map

A branch of a correspondence on a smooth `p`-adic model, of degree `m` over the generic point modulo
`p`, has a Jacobian determinant `Δ` with `|m Δ| ≤ 1`, because the logarithmic different divides the
degree. This file proves that bound for Hecke maps. `T` is the tower of congruence covers of a
Shimura variety, with good reduction at a place `v` over `p`; `θ_i` are the projective
coordinates, modular forms of weight `k`, of its lowest level; `ψ` is a symmetry (a Hecke map times
a deck map). A point `ξ` maps forms to a valued field, `|ξ| = max |ξ θ_i|`, and the translate `ξψ`
has `|ξψ| = |Δ| ^ k |ξ|`. A Gauss point reduces to the generic point modulo `p`; its inertia
consists of the deck maps that fix all residues there (glossary:
`Lib.Hermitian.IntegralModel.Defs`).

If `p ^ (a + 1)` does not divide the number of conjugates of `ψ θ` under inertia at a Gauss point,
then `|p| ^ (a k) |ξψ| ≤ |ξ|`, and at equality `ξψ` is a Gauss point
(`pow_mul_norm_le_one_of_not_dvd_index`). A form that is integral at all Gauss points is integral
over the ring of each chart. So if this holds at all of them, `p ^ (a k j) ψ F` is integral for each
integral form `F` of degree `j` (`pow_mul_smul_mem_of_not_dvd_index`), and the bound holds at every
point with good reduction.
`Norm` and the files `ExtremalNeighbour` and `GenericPoint` of `Frobenius` use these results.
-/

open MulAction

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {Ω : Type} [Field Ω] {O : ValuationSubring Ω}
  {ξ : T.Point Ω} {ψ κ : T.Symmetry} {a : ℕ}

/-- Let `F` be a family of forms of degree one. If all `p ^ a F i` are integral forms, then
`|p| ^ a max |F i| ≤ |ξ|` at every integral point `ξ` over `v`. -/
theorem Point.IsIntegralOver.pow_mul_norm_le (above : ξ.IsIntegralOver v O)
    {F : T.κ → T.formRing} (hF : ∀ i, IsHomogeneous 1 (F i))
    (mem : ∀ i, p ^ a * F i ∈ T.allIntegralForms v) :
    O.valuation p ^ a * ξ.norm O F ≤ ξ.norm O := by
  rw [← norm_pow_mul, norm_le_iff, ← pow_one (ξ.norm O)]
  exact fun i ↦ above.valuation_le_norm_pow ((hF i).natCast_pow_mul p a) (mem i)

open Point MvPolynomial

variable [r : T.GoodReduction v] {O : ValuationSubring _} {J : T.WronskianChart}
  (chart : T.IsGaussPlace v O)
include chart

/-- **The different divides the degree.** Let `O` be a Gauss place (one over the generic point
modulo `p`) and `ξ` the generic point of a chart. If `p ^ (a + 1)` does not divide the number of
conjugates of `ψ θ` under inertia (the index of its stabiliser, which is zero if there are
infinitely many), then `|p| ^ (a k) |ξψ| ≤ 1`, for `k` the weight of the forms `θ_i`. Here
`|ξψ| = |Δ| ^ k` for the Jacobian `Δ` of `ψ`, which plays the part of the inverse different. If
equality holds, `ψ⁻¹ O` is a Gauss place; this serves to find Frobenius among the Hecke
correspondences at `p`. -/
theorem pow_mul_norm_le_one_of_not_dvd_index
    (few : ¬ p ^ (a + 1) ∣ (MulAction.stabilizer (T.placeInertia O) (ψ • T.coord)).index) :
    O.valuation p ^ (a * T.weight) * (J.ξ.translate ψ).norm O ≤ 1 ∧
      (O.valuation p ^ (a * T.weight) * (J.ξ.translate ψ).norm O = 1 →
        T.IsGaussPlace v (O.comap (MulSemiringAction.toRingHom _ _ ψ))) := by
  -- The translate reduces into a chart `c`. The value of `F` there is `ψ F`, so `ψ` gives a map
  -- `f` from the ring of the chart to `O`.
  obtain ⟨c, y, values⟩ := exists_isAbove (H := T.deckGroup) le_rfl
    (chart.isIntegralOver.translate ψ)
  have maps (F) (hF : F ∈ c.J.chartRing v) : ψ • F ∈ O :=
    c.value_mem values chart.lt (J.smul_mem_evaluationGraph ..) (c.chartRing_le hF).1
  let f : c.J.chartRing v →+* O := smulHom (S := O.toSubring) ψ maps
  -- If `κ` fixes `ψ θ`, then `ψ⁻¹ κ ψ` is a deck map, so `κ` fixes these values.
  let S := MulAction.stabilizer (T.placeInertia O) (ψ • T.coord)
  have fixed (F) : (f F).1 ∈ FixedPoints.subfield S _ := fun ⟨⟨κ, _⟩, hκ⟩ ↦ by
    have deck : ψ⁻¹ * κ * ψ ∈ T.deckGroup := conj_mem_deckGroup_iff.2 hκ
    simpa [Subgroup.smul_def, mul_smul, inv_smul_eq_iff] using!
      c.J.smul_chartRing deck F
  -- Let `Δ` be the Jacobian of the images `t` of the coordinates `x`. The number `m` of conjugates
  -- is not divisible by `p ^ (a + 1)`, so `|p| ^ a |Δ| ≤ |m Δ| ≤ 1`.
  let x := c.J.coordinate v ∘ c.J ∘ .succ
  let t := f ∘ x
  let Δ := (Derivation.jacobian (gradient J) (t ·)).det
  have norm : (J.ξ.translate ψ).norm O = O.valuation Δ ^ T.weight :=
    chart.norm_translate_eq (c.valuation_coord values)
  rw [norm, pow_mul, ← mul_pow, pow_le_one_iff T.weight_pos.ne',
    pow_eq_one_iff_left T.weight_pos.ne']
  show O.valuation p ^ a * O.valuation Δ ≤ 1 ∧ (O.valuation p ^ a * O.valuation Δ = 1 → _)
  let m := S.index
  have large : O.valuation p ^ a * O.valuation Δ ≤ O.valuation (m * Δ) := by
    grw [map_mul, O.valuation.pow_le_map_natCast Fact.out chart.lt few]
  have different : O.valuation (m * Δ) ≤ 1 :=
    calc O.valuation (m * Δ) ≤ ∏ b, O.valuation (t b) :=
        (chart.isLogBase J).valuation_index_mul_det_le fun _ ↦ fixed _
      _ ≤ 1 := Finset.prod_le_one fun b _ ↦ O.valuation_le_one (t b)
  refine ⟨large.trans different, fun extremal ↦ ?_⟩
  -- At equality `|m Δ| = 1`. Let `ev` evaluate polynomials at `t`. Then `|∂P / ∂tᵢ| ≤ |P|`.
  have attained : O.valuation (m * Δ) = 1 := different.antisymm (extremal.ge.trans large)
  let Λ := T.baseRing v
  let ev : MvPolynomial _ Λ →+* O := f.comp (aeval x).toRingHom
  have := PadicPlace.integers.formallyEtale r.unramified
  have chain (P l) : gradient J l (ev P) = ∑ i, (ev (P.pderiv i)).1 • gradient J l (t i) :=
    (gradient J l).map_map_aeval (O.subtype.comp f) x P
  have bound (i P) : O.valuation (ev (P.pderiv i)) ≤ O.valuation (ev P) :=
    (chart.isLogBase J).valuation_partial_le (fun _ ↦ fixed _) (t · |>.2) attained (fixed _)
      (chain P) i
  -- So the prime `𝔭` of the small polynomials is stable under the `∂ / ∂xᵢ`. It contains `p`, so it
  -- is `(p)`: the centre of `ψ⁻¹ O` on the chart is the generic point modulo `p`.
  let 𝔭 := (IsLocalRing.maximalIdeal O).comap ev
  have mem_iff {P} : P ∈ 𝔭 ↔ O.valuation (ev P) < 1 := O.valuation_lt_one_iff _
  have stable (i P) (hP : P ∈ 𝔭) : P.pderiv i ∈ 𝔭 := mem_iff.2 ((bound i P).trans_lt (mem_iff.1 hP))
  have generic (P) : O.valuation (ev P) < 1 ↔ C ↑p ∣ P :=
    mem_iff.symm.trans <| PadicPlace.integers.mem_iff_of_pderiv_mem r.unramified 𝔭
      (by simp [mem_iff, chart.lt]) stable P
  exact r.isGaussPlace maps fun P ↦ (O.valuation_comap_lt_one_iff _).trans (generic P)

omit chart in
/-- **Denominators of Hecke translates.** At each Gauss place `V` (a place of the function field
over the generic point modulo `p`), let `p ^ (a + 1)` not divide the number of conjugates of the
translated coordinates `ψ θ` under inertia. Let `F` be a form of degree `j` that is integral over
the ring of each chart. Then so is `p ^ (a k j) ψ F`, for `k` the weight. -/
theorem pow_mul_smul_mem_of_not_dvd_index (few : ∀ {V}, T.IsGaussPlace v V →
      ¬ p ^ (a + 1) ∣ (MulAction.stabilizer (T.placeInertia V) (ψ • T.coord)).index)
    {j : ℕ} {F} (mem : F ∈ T.allIntegralForms v) (hF : CongruenceTower.IsHomogeneous j F) :
    p ^ (a * T.weight * j) * ψ • F ∈ T.allIntegralForms v := by
  -- Integrality is tested at the Gauss places `V` and the generic point of a chart `J`.
  obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
  refine J.mem_allIntegralForms ((hF.smul ψ).natCast_pow_mul p _) fun V chart ↦ ?_
  calc V.valuation (J.ξ (p ^ (a * T.weight * j) * ψ • F))
    _ = V.valuation p ^ (a * T.weight * j) * V.valuation (J.ξ.translate ψ F) := by simp
    _ ≤ V.valuation p ^ (a * T.weight * j) * (J.ξ.translate ψ).norm V ^ j := by
      grw [(chart.isIntegralOver.translate ψ).valuation_le_norm_pow hF mem]
    _ = (V.valuation p ^ (a * T.weight) * (J.ξ.translate ψ).norm V) ^ j := by
      rw [mul_pow, ← pow_mul]
    _ ≤ 1 := pow_le_one₀ zero_le
      (pow_mul_norm_le_one_of_not_dvd_index chart (few chart)).1

end HermitianDatum.CongruenceTower
