import Lib.Automorphic.Degree.HeckeContraction
import New.Shimura.CanonicalTower.LevelCover

/-!
# Effective properness of the Baily–Borel embedding

In an effective tower, points of bounded degree and height have translates of small norm under the
integral automorphisms, as point counting needs. Without the bound this is properness off the
boundary, as for the Baily–Borel embedding; here the coordinates are cusp forms only.
Let `X ⊂ ℝⁿ` be the domain and `θ = (θ_i)` the embedding of `Γ\X` by cusp
forms in a small tower; its boundary is cut out by some of the `θ_i`, the *boundary coordinates*.
Besides `‖y‖` in `ℝⁿ` and `‖θ(y)‖ = max |θ_i(y)|` there is the pointwise *Petersson norm*
(`peterssonNorm`), like `|f(τ)| (Im τ) ^ k` in classical weight `2 k`.

**Main result** (`CongruenceTower.IsSmall.isEffectivelyProper`). There is an explicit `B` such that,
if `‖θ(y)‖ ≤ exp Y · |θ_i(y)|` for a boundary coordinate `θ_i`, then `‖γ y‖ ≤ B (1 + Y) ^ B` for
some integral automorphism `γ`.

**Idea.** On a modular curve a cusp form decays exponentially in the *depth* `Im τ`, which the Hecke
map `β : τ ↦ τ / q` divides by `q`. In general too it decays much more slowly at some `β y`
(`Degree.HeckeContraction`). But `θ_i · (θ_i ∣ β)` is integral over the `θ_j`, so the Petersson norm
of `θ_i` at `β y` exceeds that at `y` by at most `exp O(Y)`. So the depth is `O(Y)`, and it bounds
the least norm in `Γ y` linearly.

Reference: properness of the Baily-Borel embedding: Baily, Borel, Compactification of arithmetic
quotients of bounded symmetric domains, 1966, §10 (the embedding).
-/

open Matrix Real Set Size

namespace HermitianDatum

variable {n s : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {y : Fin n → ℝ} {Y : ℝ}

/-- **A boundary coordinate is not much larger at Hecke translates.** Let `σ s` bound the tower and
the denominator of the rational automorphism `β`, and let `0 < ‖θ(y)‖ ≤ exp Y · |θ_b(y)|` for the
first coordinate `θ_b` of a chart. Then the Petersson norm of `θ_b` at `β y` exceeds that at `y` by
at most the factor `exp (σ (s + 4010) + 2 Y)`. -/
theorem CongruenceTower.IsSmall.peterssonNorm_mulVec_le {T : D.CongruenceTower} (hT : T.IsSmall σ s)
    (hy : y ∈ D.domain) {J : T.WronskianChart}
    (large : InChart (T.θ y) (J 0) (Metric.closedBall 0 (exp Y))) {β} (hβ : β ∈ D.autDenLE (σ s)) :
    D.peterssonNorm T.weight (T.θ · (J 0)) (β • y) ≤
      exp (σ (s + 4010) + 2 * Y) * D.peterssonNorm T.weight (T.θ · (J 0)) y := by
  -- The coordinates dominate `F = N θ_b f`, where `f = θ_b ∣ β` and `N ≥ 1`.
  have := hT.toIsCanonical
  set b := J 0
  have hσ := hT.absorbs.id_of_ack
  lift β to D.rationalGroup using hβ.1 with g
  obtain ⟨-, q, q_le, hecke⟩ := hβ
  have good := hT.hasIntegralTranslates hecke.pos q_le
  set N := (σ (s + 3200)).factorial
  have translate : g⁻¹ • T.coord b ∈ T.translates q := .inr ⟨g, hecke.hasDenominator, b, rfl⟩
  let f := D.slash T.weight (g.1.1.map (↑)) (T.θ · b)
  let F : T.formRing := N * (T.coord b * g⁻¹ • T.coord b)
  have dominates : IntegrallyDominates (σ (s + 4010)) 2 T.coord F :=
    (good.integrallyDominates J translate).mono (by unfold N; small)
  -- Evaluate at `y` in the chart `θ_b ≠ 0`, where the affine coordinates are at most `exp Y`.
  have ratio_le (l) : ‖T.θ y l / T.θ y b‖ ≤ exp Y := by simpa using large.2 l
  have bound := calc ‖f y‖ / ‖T.θ y b‖
    _ ≤ N * (‖f y‖ / ‖T.θ y b‖) := le_mul_of_one_le_left (by positivity) (mod_cast good.pos)
    _ = ‖evalForm (⟨y, hy⟩, 1) F / T.θ y b ^ 2‖ := by
        simp [F, f, hasValues_inv_smul_coord g b _, evalForm_coord, field]
    _ ≤ 2 ^ σ (s + 4010) * exp Y ^ 2 :=
        (integrallyDominates_div dominates ⟨y, hy⟩ b).norm_map_le_two_pow_mul_pow (.id ℂ)
          (exp_pos Y) ratio_le
    _ ≤ exp (σ (s + 4010) + 2 * Y) := by
        grw [exp_one_gt_two.le, exp_one_pow, exp_add, two_mul, exp_add, sq]
  -- The Petersson norm of `θ_b` at `β y` is that of `f` at `y`.
  rw [div_le_iff₀ (norm_pos_iff.2 large.1)] at bound
  grw [rat_smul_def, ← peterssonNorm_slash g.2 hy, peterssonNorm, bound, mul_assoc, peterssonNorm]

/-- **Effective properness.** A point of `X ⊂ ℝⁿ` whose image in `Γ\X` is not too close to the
Baily–Borel boundary has a translate of bounded norm under an integral automorphism. Let the tower
`T` be a projective embedding `θ = (θ_i)` of `Γ\X` with a Galois action on its congruence covers,
and let the term `σ s` of a fast growing sequence bound its data (`IsSmall`). Put
`B = σ (s + 51000)`; the offset is a crude sum of the steps used. If `Y ≥ 0` and
`‖θ(y)‖ ≤ exp Y · |θ_i(y)|` for one of the cusp forms `θ_i` that cut out the boundary, then
`‖γ y‖ ≤ B (1 + Y) ^ B` for some integral automorphism `γ`. The proof finds `γ` in `Γ`, which the
statement does not record. -/
theorem CongruenceTower.IsSmall.isEffectivelyProper {T : D.CongruenceTower} (hT : T.IsSmall σ s) :
    T.IsEffectivelyProper (σ (s + 51000)) := by
  -- Some boundary coordinate `θ_i` is at least `exp (-Y) ‖θ‖` at `y`. It is a cusp form.
  intro y hy Y hY off
  let P := T.baseModel
  let k := T.weight
  have hP : P.IsSmall k σ s := hT.isSmall_baseModel
  obtain ⟨J, far⟩ := hT.toIsCanonical.exists_inChart off
  let i := J 0
  -- It decays slowly at a translate `β y` of small denominator, and is not much larger there than
  -- at `y`. So it decays slowly at `y`, which bounds the depth.
  have fast := hT.absorbs.id_of_ack
  have quotient : D.IsSmallQuotient P.Γ (σ s) := { hP with }
  obtain ⟨c, -⟩ := exists_cuspPosition (quotient.discrLE fast) hy
  set X := (σ (s + 40) : ℝ) with hX
  set t := ‖c.depth‖
  set Z := σ (s + 4430) + 2 * Y with hZ
  obtain ⟨β, hβ, slow : D.IsLargeAt k (P.θ · i) (β • y) (exp (X ^ 2 + t / X))⟩ :=
    quotient.exists_isLargeAt_heckeTranslate ⟨hP.pos, hP.weight_le⟩ (hP.mem_boundedForms i)
      (hP.restrict_ne_zero i) hT.absorbs_ack_four c
  have large : D.IsLargeAt k (P.θ · i) y (exp (X ^ 2 + t / X + Z)) :=
    slow.of_le <| by
      grw [(hT.mono (s.le_add_right 420)).peterssonNorm_mulVec_le hy far hβ, ← mul_assoc,
        ← exp_add]
  set L := P.Γ.index
  have L_le : L ≤ σ s := quotient.index_le
  have depth_le : t ≤ L * (n * k + (X ^ 2 + t / X + Z)) :=
    large.norm_depth_le c hP.pos (hP.mem_boundedForms i)
  -- As `2 L ≤ X`, the depth on the right is absorbed on the left.
  have absorb : L * (t / X) ≤ t / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (σ.cast_pos _) two_pos, mul_right_comm, mul_comm]
    gcongr
    small
  have half_le : t / 2 ≤ L * (n * k + X ^ 2 + Z) := by linarith
  -- The depth bounds the least norm in the orbit.
  obtain ⟨γ, -, norm_le : _ ≤ σ (s + 200) * (1 + t / 2)⟩ :=
    quotient.exists_norm_act_le fast c.isThick c.hodgeNormsComparable
  use γ
  calc ‖γ • y‖ ≤ σ (s + 200) * (1 + L * (n * k + X ^ 2 + σ (s + 4430))) +
          2 * σ (s + 200) * L * Y := by
        grw [norm_le, half_le, hZ]
        exact le_of_eq (by ring)
    _ ≤ σ (s + 51000) + σ (s + 51000) * Y := by
        gcongr ?_ + ?_ * _ <;> small [quotient.sizeLE.dim_le, hP.weight_le]
    _ ≤ _ := by
        grw [← mul_one_add, ← le_self_pow₀ (le_add_of_nonneg_right hY) (Nat.ne_of_gt (σ.one_le _))]

end HermitianDatum


