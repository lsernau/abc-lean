import Lib.Automorphic.Degree.ParameterEquation
import Lib.Hermitian.IntegralModel.GaussPoint
import New.Period.IntegralModel.GoodPrimes.Small
import Lib.Hermitian.IntegralModel.GoodReduction
import New.Shimura.CanonicalTower.LevelCover

/-!
# Hecke maps of small denominator move points away from the boundary modulo `p`

This file shows how Hecke maps of bounded denominator act near the boundary of a Shimura variety at
a large prime `p`; `GoodPrimes.Main` deduces that translates of integral points are integral.
Modular forms `θ_i` embed the variety in projective space, and `θ_b` is the first coordinate of a
chart (`WronskianChart`), a cusp form that decays faster than the others. A point `ξ` evaluates the
forms of all levels in a valued field with `|p| < 1`; put `|ξ| = max |ξ θ_i|`. The ratio
`|ξ θ_b| / |ξ| ≤ 1` is the `p`-adic distance to the divisor `θ_b = 0`, and `ξ` is *integral*
(reduces off the boundary, like an elliptic curve with integral `j`-invariant) if it is `1` for some
such `θ_b`. A symmetry `ψ` is a Hecke map, the action on forms of a rational matrix, times a change
of level structure. The tower of all levels is canonical, its lowest level is deep, and the Lie
algebra `𝔤` is quasi-split at every prime (`IsSmall`). The prime `p` is large in terms of the level,
the height of the equations and the denominators of the symmetries.

If `ξ` is not integral and `ξ θ_b ≠ 0`, some such `ψ` raises the ratio, and `ξ ∘ ψ` is not integral
(`exists_hasDenominator_div_lt`). Two integral dependences give the gain, both over `ℤ` up to a
factorial prime to `p`: the `θ_b (ψ θ_i)²` are integral over the translates `ψ θ_b` (over `ℚ̄` this
is `isIntegral_coord_mul`), and the `θ_b · ψ θ_i` over the `θ_i`. Translates without a common zero
have none modulo `p` at integral points, so `ψ⁻¹` keeps these integral (`HasIntegralTranslates`).
-/

open FiniteAdele Matrix Set Size

variable {Ω : Type} [Field Ω] {O : ValuationSubring Ω}

namespace HermitianDatum

variable {n s : ℕ} {D : HermitianDatum n} {σ : GrowthScale}

namespace CongruenceTower

variable {T : D.CongruenceTower} [T.IsCanonical] {ξ : T.Point Ω}

namespace IsSmall

variable (hT : T.IsSmall σ s) {p t : ℕ} [prime : Fact p.Prime] {J : T.WronskianChart}
include hT

variable (size : D.SizeLE (σ t)) (weight : T.weight ≤ σ t)
include size weight

local notation "b" => Model.WronskianChart.toFun J 0

omit prime in
/-- **Multiples of the first coordinate `θ_b` of a chart are integral over its translates.** Let the
term `σ t` of a fast increasing sequence bound the structure constants of `𝔤` and the weight of the
`θ_i`, and put `q = (σ (t + 450))!`; the offset counts the steps of the estimates. For each form `F`
of degree two and any level, `θ_b F` is integral over `ℚ̄[ψ θ_b]`, where `ψ` runs over the
symmetries of denominator `q`. -/
theorem isIntegral_coord_mul {F : T.formRing} (hF : IsHomogeneous 2 F) :
    IsIntegral (Algebra.adjoin (algebraicClosure ℚ ℂ) (range fun ψ : {ψ : T.Symmetry //
      HasDenominator (σ (t + 450)).factorial ψ.adelicMatrix} ↦ ψ.1 • T.coord b))
      (T.coord b * F) := by
  -- The form `θ_b` has level three, and the quotient of level three is small.
  have hσ := hT.absorbs.id_of_ack
  let Γ := D.congruenceSubgroup 3
  have quotient : D.IsSmallQuotient Γ (σ (t + 30)) := {
    sizeLE := size.mono (by small)
    index_le := index_congruenceSubgroup_le (s := t + 28) (by small [size.dim_le])
      ⟨three_pos, by small⟩ }
  have cusp : (T.θ · b) ∈ D.boundedForms Γ T.weight := J.isBoundaryForm.mem
  -- So `θ_b F` is integral over the `β⁻¹ θ_b` with `β` of denominator at most `σ (t + 30 + 420)`.
  refine hF.isIntegral_mul_of_inv_smul_coord_mem quotient hT.absorbs_ack_four (by small) (by small)
    cusp (hasValues_coord b) (by rwa [mul_one]) (fun _ ↦ one_pos) fun β small ↦ ?_
  -- These symmetries have the denominator `q`.
  have den : HasDenominator (σ (t + 450)).factorial (Symmetry.hecke T β⁻¹).adelicMatrix :=
    (isHecke_factorial (inv_mem_autDenLE small)).hasDenominator
  exact Algebra.subset_adjoin ⟨⟨_, den⟩, Symmetry.hecke_smul ..⟩

/-- **Symmetries of small denominator move points away from the boundary.** Let the tower be
canonical and quasi-split, as in `IsSmall σ s`: `σ s` bounds its level and its equations. Let `σ t`
bound the weight of the `θ_i` and the datum, with `q = (σ (t + 450))! ≤ σ s` and
`p > σ (s + 10 ^ 6)`. Let `ξ` be a point in a valued field with `|p| < 1` that is not integral, with
`ξ θ_b ≠ 0` for the first coordinate `θ_b` of a chart. Some symmetry `ψ` of denominator `q` raises
the ratio `|ξ θ_b| / |ξ|`, and `ξ ∘ ψ` is not integral. -/
theorem exists_hasDenominator_div_lt (q_le : (σ (t + 450)).factorial ≤ σ s)
    (large : σ (s + 10 ^ 6) < p) (lt : O.valuation p < 1) (ne : ξ (T.coord b) ≠ 0)
    (far : ¬ ξ.IsIntegral O) :
    ∃ ψ : T.Symmetry, HasDenominator (σ (t + 450)).factorial ψ.adelicMatrix ∧
      ¬ (ξ.translate ψ).IsIntegral O ∧ O.valuation (ξ (T.coord b)) / ξ.norm O <
        O.valuation (ξ (ψ • T.coord b)) / (ξ.translate ψ).norm O := by
  -- The symmetries of denominator `q` have good reduction away from a factorial prime to `p`.
  have hσ := hT.absorbs.id_of_ack
  set q := (σ (t + 450)).factorial
  have pos : 0 < q := by positivity
  have good := hT.hasIntegralTranslates pos q_le
  have unit : O.valuation (σ (s + 3200)).factorial = 1 :=
    (O.valuation.map_natCast_eq_one_iff prime.out lt).2
      (prime.out.dvd_factorial.not.2 ((σ.mono (by omega)).trans_lt large).not_ge)
  -- Among the finitely many translates of `θ_b` take the largest, `ψ θ_b`. It is not zero.
  obtain ⟨_, ⟨⟨ψ, den⟩, rfl⟩, max⟩ := exists_max_image _ (O.valuation <| ξ ·)
    (finite_range_smul pos T.M.pos fun _ deck ↦ smul_coord_of_mem_deckGroup deck b)
    ⟨_, ⟨1, hasDenominator_one pos⟩, rfl⟩
  rw [forall_mem_range] at max
  have ψ_ne : O.valuation (ξ (ψ • T.coord b)) ≠ 0 := fun zero ↦ by
    simpa [zero, ne] using max ⟨1, hasDenominator_one pos⟩
  -- The inverse map leads back from the translate to the point.
  have back (integral : (ξ.translate ψ).IsIntegral O) : ξ.IsIntegral O := by
    simpa [← Point.translate_mul] using
      (good.isIntegral_translate (ψ := ψ⁻¹) unit integral den.inv).1
  refine ⟨ψ, den, mt back far, ?_⟩
  -- Let `F = ψ θ_i` be largest at `ξ ∘ ψ`. The translates of `θ_b` dominate `θ_b F²`.
  obtain ⟨i, largest⟩ := (ξ.translate ψ).exists_valuation_coord_eq_norm O
  let F := ψ • T.coord i
  have mem : F ∈ T.translates q := smul_coord_mem_translates den i
  have quadratic : IsHomogeneous 2 (F ^ 2) := (isHomogeneous_of_mem_translates mem).pow 2
  have dominates : IntegrallyDominates _ 3 _ (_ * (T.coord b * F ^ 2)) :=
    hT.integrallyDominates_factorial_mul pos q_le (smul_coord_mem_translates ·.2 b)
      ((isHomogeneous_coord b).mul quadratic) (by small [coord_mem_translates (T := T) pos b])
      (hT.isIntegral_coord_mul size weight quadratic)
  have cube : O.valuation (ξ (T.coord b)) * (ξ.translate ψ).norm O ^ 2 ≤
      O.valuation (ξ (ψ • T.coord b)) ^ 3 := by
    simpa [F, unit, ← largest] using
      dominates.valuation_le_pow (O.valuation.comap ξ.toRingHom) ψ_ne max
  -- The coordinates dominate the products `θ_b · ψ θ_i`.
  have square : O.valuation (ξ (T.coord b)) * (ξ.translate ψ).norm O ≤ ξ.norm O ^ 2 :=
    good.valuation_coord_mul_norm_translate_le unit J den
  -- Multiply the two bounds and `|ξ θ_b| < |ξ|`, and take the cube root.
  have less : O.valuation (ξ (T.coord b)) < ξ.norm O :=
    (Point.valuation_coord_le_norm b).lt_of_ne fun eq ↦ far ⟨J, eq⟩
  set B := O.valuation (ξ (T.coord b))
  set C := O.valuation (ξ (ψ • T.coord b))
  set N := (ξ.translate ψ).norm O
  refine (div_lt_div_iff₀ Point.norm_pos Point.norm_pos).2 (lt_of_pow_lt_pow_left' 3 ?_)
  calc (B * N) ^ 3 = B * N ^ 2 * (B * N) * B := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ C ^ 3 * ξ.norm O ^ 2 * B := by grw [cube, square]
    _ < C ^ 3 * ξ.norm O ^ 2 * ξ.norm O :=
      mul_lt_mul_of_pos_left less (by simp [C, zero_lt_iff, ψ_ne, ξ.norm_pos.ne'])
    _ = (C * ξ.norm O) ^ 3 := by rw [mul_pow, mul_assoc, ← pow_succ]

end IsSmall

end CongruenceTower

end HermitianDatum
