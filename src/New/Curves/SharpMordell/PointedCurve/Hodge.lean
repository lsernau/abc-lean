import Lib.BDivisor.Duality
import Lib.Curve.Weierstrass.Denominator
import Lib.GeometricField.Duality
import New.Curves.CanonicalClass.FunctionField.KappaBound
import New.Curves.SharpMordell.PointedCurve.PsiDivisor

/-!
# The Hodge bound

This file proves a known positivity theorem for the cotangent line of pointed curves. In `Positive`,
on the way to the sharp Mordell inequality, it lets a multiple of `ψ` pay for a
divisor of poles. Let `L` be a function field over a countable field `k` of characteristic zero, and
take a curve over `L` of genus `g` with a base point, a uniformiser `t` there and `n` marked points,
`2 g + n ≥ 2`. Let `x` list the coordinates of its normal form (see the glossary in
`PointedCurve.Defs`); `powers x` raises them to the common weight `W = weightMultiple g`, like
`(a₄³, a₆²)` for an elliptic curve. Read two functions of the valuations of `L` as divisors: the
poles `H = log⁺ max |powers x|`, and `ψ = log |a|` for the least *radius* `a`, a number such that
`a t` has an integral Weierstrass form; `ψ` stands for the cotangent line.

**Result** (`IsPsiDivisor.isNonnegOnMovableCurves_smul_sub_poleDivisor`): `W² ψ⁺ - H`, for
`ψ⁺ = max (ψ, 0)`, has degree `≥ 0` on the curves through the generic point, so that it is
pseudo-effective (`Lib.BDivisor.Duality`). It is enough to bound the degree over
`Ω`, the algebraic closure of a rational function field over `ℂ`. A radius `a` gives a residue disc
with a coordinate `u = a t + ⋯`. Expand a basis of the integral differentials in `u`, and let `β` be
the determinant of the coefficients of `u ^ (s - 1) du` at the gaps `s`. By Serre duality `β`
clears the denominators of monic functions, so `scale (β / a) x` is integral. And `β` is a section
of `w ψ - λ`, where `w` is the sum of the gaps and the Hodge bundle has the degree `λ ≥ 0`. Hence
`deg H ≤ W (w + 1) deg ψ⁺`, and `w + 1 ≤ W`.

Reference: Arakelov, Families of algebraic curves with fixed degeneracies, 1971; cf. Cornalba,
Harris 1988.
-/

open Curve FunctionField CartierBDivisor GeometricField Module NormedLattice PointedCurve Real

variable {g n : ℕ}

/-- **The Hodge bundle bounds denominators.** Take a curve of genus `g` over `Ω = ℂ(T)^alg`, with a
uniformiser `t` at a base point and further marked points. There is a function `χ` of the places of
`Ω`, of degree (sum over the places) at most zero, as follows. At a place `v` let the base point
specialise to a smooth point `c` of a special fibre, with a residue disc that has no marked point
and a coordinate `u = a t + ⋯` (`IsTangentDisc`). Then there is an integral `β ≠ 0` with
`1 / |β| ≤ max (1, |a|) ^ (2 g²) exp (χ v)` such that for each pole order `j` some function
`e = u ^ (-j) + ⋯` without other poles has `β e` integral on the component of `c` (`IsDenominator`).
For `g ≥ 2` the function `exp χ` is the volume of a basis of the regular differentials. These form
the Hodge bundle, of degree `λ ≥ 0`, and `χ` has the degree `-λ`. The exponent `2 g²` bounds the sum
of the Weierstrass gaps. -/
theorem Curve.Pointed.exists_isDenominator {F : Type} [Field F] [Algebra Ω F]
    [IsFunctionField Ω F] (D : Pointed Ω F n) {t : F} (uniformiser : D.centre.ord t = 1) :
    ∃ χ, (places ℂ).DegreeLE χ 0 ∧ ∀ (v : GeometricField.Place) {a : Ω} {c : Branch v.ring F} {u},
      D.IsTangentDisc (a • t) u c → ∃ β, D.IsDenominator (a • t) c β ∧
        -log (v.abs β) ≤ 2 * genus Ω F ^ 2 * log⁺ (v.abs a) + χ v := by
  obtain small | large := le_or_gt (genus Ω F) 1
  · -- In genus at most one take `χ = 0` and `β = 1`.
    have degree : (places ℂ).DegreeLE 0 0 := by simpa using! (places ℂ).degreeLE_log_add 1 0
    refine ⟨0, degree, fun v a c u disc ↦ ⟨1, disc.isDenominator_one small, ?_⟩⟩
    simp [mul_nonneg, posLog_nonneg]
  -- Let `w` be the sum of the gaps, and let `b` be the forms that start at the gaps.
  let w := ∑ s : ↥D.centre.poleOrdersᶜ, s.1
  obtain ⟨b, det_eq⟩ := Place.exists_basis_gapDet_eq uniformiser
  have ht := D.centre.transcendental_of_ord_ne_zero (uniformiser.trans_ne one_ne_zero)
  -- The volume of `b` has the degree `-λ ≤ 0`.
  have adelic := isAdelic_canonicalNorms (n := 1) ht
  let volume (v : GeometricField.Place) := wedgeNorm Ω (canonicalNorm v.abs t 1) (b ·)
  have degree : (places ℂ).DegreeLE (log <| volume ·) 0 :=
    (adelic.hasDegree_log_wedgeNorm b).upper.trans_le
      (by simpa using! lambdaDegree_nonneg ht large)
  refine ⟨_, degree, fun v a c u disc ↦ ?_⟩
  -- At `v` the members of some basis `z` have norm one, and so has their wedge product. Let `d` be
  -- its determinant in the basis `b`.
  obtain ⟨z, norm_eq : ∀ i, canonicalNorm v.abs t 1 (z i) = 1, unimodular⟩ :=
    adelic.exists_orthonormal b v
  let d := b.det z
  have volume_eq : volume v = (v.abs d)⁻¹ :=
    eq_inv_of_mul_eq_one_right ((adelic.wedgeNorm_eq_mul z b v).symm.trans unimodular)
  have d_ne : d ≠ 0 := (b.isUnit_det z).ne_zero
  -- Forms of canonical norm one are integral at all Gauss points.
  have integral (i) : c.1.norm (z i) * c.1.formNorm (diff Ω t) ≤ 1 := by
    simpa using ((mem_canonicalBall_iff ht).2 ⟨(z i).2, (norm_eq i).le⟩).2 c.1
  -- The determinant of their coefficients at the gaps is `d / a ^ w`.
  have det : D.centre.gapDet t disc.expansion z = d * a⁻¹ ^ w := by
    rw [det_eq disc.isExpansionAlong, _root_.smul_apply, smul_eq_mul, mul_comm]
  have a_ne : a ≠ 0 := left_ne_zero_of_smul disc.isTangent.ne_zero
  have ne : d * a⁻¹ ^ w ≠ 0 := by simp [d_ne, a_ne]
  have dt := D.centre.diff_ne_zero_of_ord_eq_one uniformiser
  refine ⟨_, det ▸ disc.isDenominator_det dt z integral (det.trans_ne ne), ?_⟩
  -- Its size is `1 / (|a| ^ w * volume)`, and the gaps add up to at most `2 g²`.
  have w_le : (w : ℝ) ≤ 2 * genus Ω F ^ 2 := mod_cast D.centre.sum_gaps_le
  calc -log (v.abs (d * a⁻¹ ^ w))
    _ = w * log (v.abs a) + log (volume v) := by simp [volume_eq, log_mul, d_ne, a_ne]
    _ ≤ w * max 0 (log (v.abs a)) + log (volume v) := by grw [← le_max_right]
    _ ≤ 2 * genus Ω F ^ 2 * max 0 (log (v.abs a)) + log (volume v) := by grw [w_le]

namespace PointedCurve

/-- **The Hodge bound over a base curve.** Let `x` be the normal form of a pointed curve over `Ω`
with a uniformiser `t` at the base point, and raise its coordinates to the common weight
`W = weightMultiple g`, like `(a₄³, a₆²)` (`powers x`). At each place `v` let the uniformiser
`a v * t` have an integral Weierstrass form (`IsRadius`). Then
`log⁺ max |powers x| - W² log⁺ |a v|`, as a function of `v`, has degree at most zero. So the
rescalings `a v` pay for the poles of the coordinates. The bound is named after its source, the
nonnegative degree of the Hodge bundle of regular differentials (`exists_isDenominator`). -/
theorem IsModuliPoint.degreeLE_log_powers_sub {x : WeierstrassCoord g n → Ω} (hx : IsModuliPoint x)
    {a : GeometricField.Place → Ω} (radius : ∀ v, IsRadius x v.ring (a v)) :
    (places ℂ).DegreeLE (fun v ↦ log⁺ (maxValue v.valuation (powers x) : NNReal) -
      weightMultiple g ^ 2 * log⁺ (v.abs (a v))) 0 := by
  obtain ⟨C, -⟩ := hx Ω (.id Ω)
  have normal : C.D.IsNormalForm C.t x := C.isNormalForm
  obtain ⟨χ, degree : (places ℂ).DegreeLE χ 0, exists_denominator⟩ :=
    C.D.exists_isDenominator normal.ord_eq
  rw [normal.genus_eq] at exists_denominator
  -- It is enough to bound the function by `W χ` at each place `v`. Let `p = log⁺ |a|`.
  set W := weightMultiple g
  refine (degree.const_mul W).mono (fun v ↦ sub_le_iff_le_add'.2 ?_) (by simp)
  set p := log⁺ (v.abs (a v))
  -- A denominator `β` on the disc of the radius `a` makes `x` integral after scaling by `β / a`.
  have a_ne := (radius v).ne_zero
  obtain ⟨u, c, disc⟩ := (isRadius_iff_exists_isTangentDisc normal).1 (radius v)
  obtain ⟨β, denominator, size : -log (v.abs β) ≤ 2 * g ^ 2 * p + χ v⟩ :=
    exists_denominator v disc
  have β_ne := denominator.ne_zero
  have scaled : C.D.IsNormalForm (β⁻¹ • a v • C.t) (PointedCurve.scale (β / a v) x) := by
    simpa [smul_smul, div_eq_inv_mul, mul_comm (a v)] using normal.scale (div_ne_zero β_ne a_ne)
  have rat_mem (r : ℚ) : (r : Ω) ∈ v.ring := by simpa using! v.abs_algebraMap_le_one r
  have mem (q) : (β / a v) ^ W * powers x q ∈ v.ring := by
    rw [← powers_scale]
    exact powers_mem (disc.coord_mem_of_isNormalForm denominator rat_mem scaled q)
  have le_one : v.abs ((β / a v) ^ W) * maxValue v.valuation (powers x) ≤ 1 :=
    (maxValue_smul v.valuation ((β / a v) ^ W) _).symm.trans_le (maxValue_le_iff.2 mem)
  -- So the powers are at most `(|a| / |β|) ^ W`.
  have poles : (maxValue v.valuation (powers x) : NNReal) ≤ (v.abs (a v) * (v.abs β)⁻¹) ^ W := by
    simpa [← inv_pow, div_eq_mul_inv] using (le_div_iff₀' (by simp [β_ne, a_ne])).2 le_one
  -- The denominator is integral, and `2 g² + 1 ≤ baseOrder g ^ 2 ≤ W`.
  have integral : 1 ≤ (v.abs β)⁻¹ := (one_le_inv₀ (v.abs.pos β_ne)).2 denominator.mem
  have le_sq : 2 * g ^ 2 + 1 ≤ baseOrder g ^ 2 := by nlinarith only [lt_baseOrder g]
  have le : (2 * g ^ 2 + 1 : ℝ) ≤ W := mod_cast le_sq.trans (Nat.self_le_factorial _)
  -- Take `log⁺` and put in the size of `β`.
  have p_nonneg : 0 ≤ p := posLog_nonneg
  calc log⁺ (maxValue v.valuation (powers x) : NNReal)
    _ ≤ log⁺ ((v.abs (a v) * (v.abs β)⁻¹) ^ W) := posLog_le_posLog (by bound) poles
    _ ≤ W * (p + log⁺ (v.abs β)⁻¹) := by grw [posLog_pow, posLog_mul]
    _ = W * (p - log (v.abs β)) := by
      rw [posLog_eq_log (integral.trans (le_abs_self _)), log_inv, sub_eq_add_neg]
    _ ≤ W * ((2 * g ^ 2 + 1) * p + χ v) := by linear_combination (W : ℝ) * size
    _ ≤ W * (W * p + χ v) := by gcongr
    _ = _ := by ring

variable {k L : Type} [Field k] [Field L] [Algebra k L] {x : WeierstrassCoord g n → L}
    {ψ : CartierBDivisor k L}

/-- **The Hodge bound**: the cotangent line is positive. Let `L` be finitely generated over a
countable field `k` of characteristic zero. Let `x` be the normal form of a pointed curve of genus
`g` over `L`, for a uniformiser `t` at the base point. At each valuation let `ψ = log |a|` for the
least `a` such that `a t` has an integral Weierstrass form (`IsPsiDivisor`); this b-divisor stands
for the cotangent line at the base point. Then `W² ψ⁺ - H` has nonnegative degree on the curves
through the generic point (`IsNonnegOnMovableCurves`), where `ψ⁺ = max (ψ, 0)`, `H` is the divisor
of poles of `powers x` and `W = weightMultiple g` is their common weight. -/
theorem IsPsiDivisor.isNonnegOnMovableCurves_smul_sub_poleDivisor [CharZero k] [Countable k]
    [Algebra.EssFiniteType k L] (R : IsPsiDivisor x ψ) :
    (weightMultiple g ^ 2 • ψ⁺ - poleDivisor k (powers x)).IsNonnegOnMovableCurves := by
  -- It is enough to bound the degree from below at the points `ρ` with values in `Ω`.
  refine isNonnegOnMovableCurves_of_degreeGE fun ρ w same ↦ ?_
  have above (v) : v.valuation.comap ρ = (w v).1 := by
    ext a
    exact same v a
  -- At each place take the least radius, of size `exp ψ`.
  choose a least (size : ∀ v, v.abs (a v) = exp (ψ (w v))) using fun v ↦ R.exists_eq_exp (above v)
  -- There `H = log⁺ max |powers x|` and `ψ⁺ = log⁺ |a|`.
  have poles (v) : poleDivisor k (powers x) (w v) =
      log⁺ ↑(maxValue v.valuation (powers (ρ ∘ x))) := by
    simp [poleDivisor_apply, posLog, maxValue, ← above, map_powers]
  have radius (v) : ψ⁺ (w v) = log⁺ (v.abs (a v)) := by
    simp [posLog, posPart_def, max_comm, size]
  -- So the claim is the Hodge bound over a base curve.
  simpa [PlaceSystem.DegreeGE, poles, radius] using
    (R.isModuliPoint.map ρ).degreeLE_log_powers_sub (least · |>.isRadius)

end PointedCurve
