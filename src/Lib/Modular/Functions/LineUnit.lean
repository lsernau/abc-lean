import Lib.Modular.Forms.Family
import Lib.Modular.Forms.Hecke

/-!
# The modular unit of a line

This file attaches to each line in `𝔽_p²`, for a prime `p`, a modular unit of level `p`, and finds
its size at a place where `j` is not integral. For a Hecke matrix `X` (`heckeReps`) the *Δ-quotient*
`(Δ ∣ X) / Δ` (`deltaQuotient`) has no zeros on `ℍ`. The unit `u` of a line (`lineUnit`) is the
Δ-quotient of the Hecke matrix of determinant `p` whose kernel modulo `p` is that line. It is
*arithmetic*, that is, defined over `ℤ` on the canonical model of `Y(p)`, since `u Δ` is a Hecke
transform of `Δ` times an indicator function.

At each cusp `u` has a zero like `j ^ (1 - p)` or a pole like `j ^ (1 - 1 / p)`. Hence at a finite
place with `|j τ| > 1` either `|u τ| ≤ |j τ| ^ (1 - p)` or `|u τ| ^ p = |j τ| ^ (p - 1)`
(`lineUnit_dichotomy_of_jInvariant_notMem`). For the proof, a polynomial in `u` and `j` is found
whose poles have the same bound at both kinds of cusps; this bound passes to its values.
`Lib.Modular.Galois.FewPoles` uses the result to count the poles of `j`.

Reference: Lang, Elliptic Functions, 1973, ch. 12 (the quotients `(Δ ∣ X) / Δ`); for background cf.
Kubert, Lang, Modular Units, 1981.
-/

open UpperHalfPlane ModularForm Matrix Finset LaurentSeries SetLike
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace Modular

/-- The Δ-quotient of an integer matrix `X`: the modular unit `(Δ ∣ X) / Δ`, where
`(Δ ∣ X) τ = (det X / (c τ + d)) ^ 12 Δ(X τ)`. -/
noncomputable def deltaQuotient (X : MatInt) (τ : ℍ) : ℂ :=
  slash 12 X discriminant τ / discriminant τ

/-- The homogeneous coordinates `(u : u j (X τ))` of the point `j (X τ)` of the projective line,
where `u` is the value of the Δ-quotient of `X` at `τ`. For a Hecke matrix `X` both are values of
modular functions over `ℤ` (`exists_coe_eq_sum_deltaQuotient`). -/
noncomputable def heckeCoordinate (X : MatInt) (τ : ℍ) (i : Fin 2) : ℂ :=
  deltaQuotient X τ * jInvariant (moebiusAct X τ) ^ i.1

theorem deltaQuotient_ne_zero {m : ℕ} {Z : MatInt} (hZ : Z ∈ heckeReps m) (τ : ℍ) :
    deltaQuotient Z τ ≠ 0 := by
  have pos := det_pos_of_mem_heckeReps hZ
  simp [deltaQuotient, slash, pos.ne', discriminant_ne_zero, denom_ne_zero_of_det_pos pos τ]

/-- For a Hecke matrix `Z = !![a, b; 0, d]` of degree `m`, the expansion in `q = exp (2 π i τ / m)`
of its Δ-quotient `a ^ 12 Δ((a τ + b) / d) / Δ(τ)` has the leading term
`a ^ 12 exp (2 π i a b / m) q ^ (a ^ 2 - m)`. -/
theorem startsWith_deltaQuotient {m : ℕ} [NeZero m] {Z : MatInt} (hZ : Z ∈ heckeReps m)
    {u : QSeriesFunction m} (hu : u = deltaQuotient Z) :
    StartsWith u.series (Z 0 0 ^ 2 - m) (Z 0 0 ^ 12 * stdAddChar (Z 0 0 * Z 0 1 : ZMod m)) := by
  obtain ⟨a, b, d, ha, b_lt, hm, rfl⟩ := mem_heckeReps.1 hZ
  have := NeZero.of_pos ha
  set ζ := stdAddChar (a * b : ZMod m)
  -- The function `δ τ = Δ ((a τ + b) / d)` has the expansion `ζ q ^ (a ^ 2) + ⋯`.
  let δ : QSeriesFunction m := (hasQExpansion_discriminant.comp_moebiusAct_upperTriangular (d := d)
    (NeZero.ne (a * a)) (by rw [one_mul, hm]) b).toQSeriesFunction
  have start : StartsWith δ.series (a * a) ζ := by
    simpa [δ, substXPow_coe] using (startsWith_discriminant.rescale (n := 1) ζ).substXPow (a * a)
  -- The quotient is `a ^ 12 δ / Δ`, and `1 / Δ` starts with `q ^ (-m)`.
  obtain rfl : u = (a ^ 12 : ℂ) • (δ * levelOneMonomial m 0 0 (-1)) := by
    ext τ
    simp [hu, δ, deltaQuotient, slash, Nat.ne_zero_of_lt b_lt, field]
  simpa [sq, ← sub_eq_add_neg] using
    (start.mul (startsWith_levelOneMonomial m 0 0 (-1))).smul (a ^ 12)

/-- **The Δ-quotients are defined over `ℤ`.** For a matrix `Y` modulo `m` let `u Y` be the sum of
`((Δ ∣ Z) / Δ) j (Z τ) ^ i` over the matrices `Z = !![a, b; 0, d]` with `a d = m`, `0 ≤ b < d` and
`Z Y ≡ 0`. For `i = 0, 1` the family `u` is a modular form over `ℤ` (`arithmeticForms`) of level `m`
and weight zero, with poles of order at most that of `j`. The bound on `i` makes `Δ j ^ i`
holomorphic at the cusp. For `Y = adj Z` the sum has the single term of `Z`
(`sum_heckeReps_adjugate`), so each term is a value of a modular function over `ℤ`. -/
theorem exists_coe_eq_sum_deltaQuotient (m : ℕ) [NeZero m] (i : Fin 2) :
    ∃ u ∈ arithmeticForms m 0, (∀ Y τ, u Y τ = ∑ Z ∈ heckeReps m with reduce m Z * Y = 0,
      heckeCoordinate Z τ i) ∧
      ∀ Y, (-(1 * m) : ℤ) ≤ (u Y).series.orderTop := by
  -- It is the Hecke transform of the indicator function times
  -- `μ = Δ j ^ i = E₄ ^ (3 i) Δ ^ (1 - i)`, divided by `Δ`.
  let μ := levelOneMonomial m (3 * i) 0 (1 - i)
  have holomorphic : 0 ≤ μ.series.orderTop :=
    (startsWith_levelOneMonomial ..).le_orderTop (by nlinarith [i.2])
  let F (Y : MatMod m) := if Y = 0 then μ else 0
  have form : F ∈ arithmeticForms m 12 := by
    simpa [mul_sub, ← mul_assoc] using! (levelOneMonomial_mem_arithmeticForms (3 * i) 0
      (1 - i)).ite_zero (· = 0) fun _ _ => IsUnit.mul_right_eq_zero
  have F_holomorphic (Y) : 0 ≤ (F Y).series.orderTop := by
    by_cases h : Y = 0 <;> simp [F, h, holomorphic]
  -- The only pole comes from `δ = 1 / Δ`.
  let δ := levelOneMonomial m 0 0 (-1)
  have δ_pole : (-m : ℤ) ≤ δ.series.orderTop :=
    (startsWith_levelOneMonomial m 0 0 (-1)).le_orderTop
  have term (Z W τ) : slash 12 Z (F W) τ * (discriminant τ)⁻¹ =
      if W = 0 then heckeCoordinate Z τ i else 0 := by
    by_cases h : W = 0 <;> simp [F, h, μ, heckeCoordinate, deltaQuotient, slash, jInvariant,
      zpow_sub₀, discriminant_ne_zero, pow_mul, div_pow, field]
  refine ⟨heckeOperator form.mem_forms m * fun _ => δ,
    mul_mem_graded (form.heckeOperator m) (levelOneMonomial_mem_arithmeticForms 0 0 (-1)),
    fun Y τ => ?_,
    fun Y => le_orderTop_mul
      (zero_le_orderTop_heckeOperator form.mem_forms m Y F_holomorphic) δ_pole⟩
  calc _ = (∑ Z ∈ heckeReps m, slash 12 Z (F (reduce m Z * Y)) τ) * (discriminant τ)⁻¹ := by
        simp [δ, heckeOperator_apply]
    _ = _ := by simp only [sum_mul, term, sum_filter]

/-! ### The unit of a line -/

variable {p : ℕ} [Fact p.Prime] {v : Fin 2 → ZMod p}

variable (v) in
/-- The modular unit of the line through `v`: the Δ-quotient of the Hecke matrix of determinant `p`
whose kernel modulo `p` contains `v`, with its `q`-expansion. It is the sum over the matrices that
kill the matrix with both columns `v`, which has one term if `v ≠ 0`. For `v = (1, 0)` it is
`p ^ 12 Δ(p τ) / Δ(τ)`. -/
noncomputable def lineUnit : QSeriesFunction p :=
  (exists_coe_eq_sum_deltaQuotient p 0).choose (replicateCol _ v)

/-- The value of `lineUnit v` is the sum of the Δ-quotients of the Hecke matrices that kill `v`. -/
theorem lineUnit_apply (τ : ℍ) :
    lineUnit v τ = ∑ Z ∈ heckeReps p with reduce p Z *ᵥ v = 0, deltaQuotient Z τ := by
  obtain ⟨-, value, -⟩ := (exists_coe_eq_sum_deltaQuotient p 0).choose_spec
  rw [lineUnit, value]
  simp [heckeCoordinate, ← replicateCol_mulVec, -mulVec_fin_two]

variable (v) in
/-- The units of the lines through the `Y v` make an arithmetic form of level `p` and weight
zero. -/
theorem lineUnit_mem_arithmeticForms : (fun Y => lineUnit (Y *ᵥ v)) ∈ arithmeticForms p 0 := by
  -- If both columns of `V` are `v`, then both columns of `Y V` are `Y v`.
  obtain ⟨mem, -⟩ := (exists_coe_eq_sum_deltaQuotient p 0).choose_spec
  simpa only [lineUnit, replicateCol_mulVec] using! mem.comp_mul_right (replicateCol _ v)

variable (hv : v ≠ 0)
include hv

theorem mulVec_ne_zero (g : SL(2, ZMod p)) : g.1 *ᵥ v ≠ 0 := (smul_ne_zero_iff_ne g).2 hv

/-- For `v ≠ 0`, `lineUnit v` is the Δ-quotient of a single Hecke matrix. Its first entry is `p` if
`v` is a multiple of `(1, 0)`, and `1` otherwise. -/
theorem exists_lineUnit_eq :
    ∃ Z ∈ heckeReps p, lineUnit v = deltaQuotient Z ∧ Z 0 0 = if v 1 = 0 then p else 1 := by
  -- The line is the image of some `adj Z`, and only the Hecke matrix `Z` kills that.
  obtain ⟨Z, hZ, entry, u, ne, columns⟩ := exists_mem_heckeReps_adjugate_eq_vecMulVec hv
  have kills (A : MatMod p) : A *ᵥ v = 0 ↔ A * reduce p Z.adjugate = 0 := by
    rw [columns, mul_vecMulVec, vecMulVec_eq_zero, or_iff_left ne]
  refine ⟨Z, hZ, funext fun τ => ?_, entry⟩
  simp only [lineUnit_apply, kills, sum_heckeReps_adjugate hZ]

theorem lineUnit_ne_zero (τ : ℍ) : lineUnit v τ ≠ 0 := by
  obtain ⟨Z, hZ, unit_eq, -⟩ := exists_lineUnit_eq hv
  exact unit_eq ▸ deltaQuotient_ne_zero hZ τ

/-- The first term of the expansion in `q = exp (2 π i τ / p)` of the unit of the line through `v`.
It is `p ^ 12 q ^ (p ^ 2 - p)` for the line through `(1, 0)`, and a `p`-th root of unity times
`q ^ (1 - p)` for the others. -/
theorem startsWith_lineUnit :
    if v 1 = 0 then StartsWith (lineUnit v).series (p ^ 2 - p) (p ^ 12)
    else ∃ b : ZMod p, StartsWith (lineUnit v).series (1 - p) (stdAddChar b) := by
  obtain ⟨Z, hZ, unit_eq, entry⟩ := exists_lineUnit_eq hv
  have start := startsWith_deltaQuotient hZ unit_eq
  split_ifs at entry ⊢
  · simpa [entry] using start
  · exact ⟨Z 0 1, by simpa [entry] using start⟩

/-- Let `u` be the conjugate of `p ^ 12 Δ(p τ) / Δ(τ)` that belongs to the line through `v ≠ 0`
(`lineUnit`). Put `J = j ^ (p - 1)` and `M = p ^ 2`. Then `u J (u ^ p - J) ^ M` has at `∞` a pole of
order at most that of `J ^ M`, counted in `exp (2 π i τ / p)`. The bound is the same for all lines,
so it bounds the values of this function at finite places
(`lineUnit_dichotomy_of_jInvariant_notMem`). -/
theorem le_orderTop_lineUnit_mul_pow :
    (-(((p - 1) * p ^ 2 : ℕ) * p) : ℤ) ≤ (lineUnit v * jFunction p ^ (p - 1) *
      (lineUnit v ^ p - jFunction p ^ (p - 1)) ^ p ^ 2).series.orderTop := by
  have start := startsWith_lineUnit hv
  set u := lineUnit v
  have one_le : 1 ≤ p := NeZero.one_le
  push_cast [one_le, map_mul, map_pow, map_sub]
  set J := (jFunction p).series ^ (p - 1)
  have hJ : StartsWith J (-((p - 1) * p)) 1 := by
    simpa [one_le] using (startsWith_jFunction p).pow (p - 1)
  split_ifs at start
  · -- The zero of `u`, of order `p ^ 2 - p`, cancels the pole of `J`.
    have regular : 0 ≤ (u.series * J).orderTop := (start.mul hJ).le_orderTop (by linarith)
    have difference : (-((p - 1) * p) : ℤ) ≤ (u.series ^ p - J).orderTop :=
      le_orderTop_sub ((start.pow p).le_orderTop (by nlinarith [mul_le_mul_left one_le p])) hJ.le
    exact le_orderTop_mul regular (le_orderTop_pow difference _ le_rfl) (by grind)
  · -- The leading coefficient of `u` is a `p`-th root of unity, so the leading terms of `u ^ p` and
    -- `J` cancel. Each difference gains one order, and together they pay for the pole of `u J`.
    obtain ⟨b, start⟩ := start
    have pole_le : (-p ^ 2 : ℤ) ≤ (u.series * J).orderTop :=
      (start.mul hJ).le_orderTop (by linarith)
    have monic : StartsWith (u.series ^ p) (-((p - 1) * p)) 1 := by
      simpa [stdAddChar_pow_eq_one, mul_sub, sub_mul] using start.pow p
    have difference : (-((p - 1) * p) + 1 : ℤ) ≤ (u.series ^ p - J).orderTop :=
      monic.le_orderTop_sub hJ
    exact le_orderTop_mul pole_le (le_orderTop_pow difference _ le_rfl) (by grind)

/-- **The conjugates of `p ^ 12 Δ(p τ) / Δ(τ)` at a pole of `j`.** Let `u = lineUnit v τ` be the
conjugate that belongs to the line through `v ≠ 0` in `𝔽_p²`, and let `O` be a valuation ring with
`j τ ∉ O`. Then either `u` is small, `u j ^ (p - 1) ∈ O`, or `u ^ p` and `j ^ (p - 1)` have the
same valuation. -/
theorem lineUnit_dichotomy_of_jInvariant_notMem {O : ValuationSubring ℂ} {τ : ℍ}
    (pole : jInvariant τ ∉ O) :
    lineUnit v τ * jInvariant τ ^ (p - 1) ∈ O ∨
      O.valuation (lineUnit v τ ^ p) = O.valuation (jInvariant τ ^ (p - 1)) := by
  -- For `J = j ^ (p - 1)` the function `u J (u ^ p - J) ^ M` is arithmetic. So the bound for its
  -- poles is a bound for its value.
  let u : GradeZero.subring (arithmeticForms p) := ⟨_, lineUnit_mem_arithmeticForms v⟩
  let J : GradeZero.subring (arithmeticForms p) := ⟨_, jFunction_mem_arithmeticForms⟩ ^ (p - 1)
  let M := p ^ 2
  have form : IsArithmeticForm 0 _ := (u * J * (u ^ p - J) ^ M).2
  set y := lineUnit v τ
  set z := jInvariant τ ^ (p - 1)
  have one_lt : 1 < O.valuation (jInvariant τ) := by rwa [← O.valuation_le_one_iff, not_le] at pole
  have bound : O.valuation (y * z) * O.valuation (y ^ p - z) ^ M ≤ O.valuation z ^ M := by
    have value_le := valuation_apply_le_max_jInvariant_pow form.coe_mem_forms
      (form.mem_coeffSubring_valuationSubring O ·)
      (fun g => le_orderTop_lineUnit_mul_pow (mulVec_ne_zero hv g)) 1 τ
    simpa [u, J, y, z, max_eq_right one_lt.le, pow_mul, -mulVec_fin_two] using value_le
  -- If `y ^ p` and `z` have different sizes, then `|y ^ p - z| ≥ |z|`; cancel the `M`-th powers.
  refine or_iff_not_imp_right.2 fun ne => O.mem_of_valuation_le_one _ ?_
  have large : O.valuation z ≤ O.valuation (y ^ p - z) :=
    not_lt.1 (mt O.valuation.map_eq_of_sub_lt ne)
  grw [← large] at bound
  exact (mul_le_iff_le_one_left (by simp [z, pow_pos, zero_lt_one.trans one_lt])).1 bound

end Modular
