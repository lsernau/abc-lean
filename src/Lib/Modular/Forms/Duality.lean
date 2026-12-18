import Lib.Modular.Forms.Arithmetic

/-!
# Serre duality for modular forms of weight two

This file says when formal series are the `q`-expansions of a weakly holomorphic modular form of
weight two and level `N`. A form is a family `f Y` of functions on `ℍ`, indexed by the matrices
`Y ∈ M₂(ℤ / N)` and permuted by `SL(2, ℤ)` (`forms`); it is *arithmetic* if it is defined over `ℤ`
(`IsArithmeticForm`). Let `γ Y` be Laurent series in `q_N = exp (2 π i τ / N)` with `γ (-Y) = γ Y`.
Their *pairing* with `f` is the series `∑ f Y * γ Y`. If the pairing with every arithmetic form of
weight zero is a series in `q = q_N ^ N` without constant term (`IsExactSeries`), then `γ` is the
expansion of a form of weight two (`exists_weight_two_series_eq_of_even`). The constant term is a
sum, with multiplicities, of the residues of `f γ dq / q` at the cusps, so this is the converse of
the residue theorem.
`New.Corollaries.Serre.Abel.HeckeRelation` uses it for linear functionals (`exists_hasSum_dual`).

In level one the condition makes `γ dq / q` equal to `dj` times a polynomial in `j`. Hence the
pairing of `γ` with an arithmetic form of even weight is a form of level one. If `Z ≠ ± Y`, some
arithmetic form has `f Y τ ≠ f Z τ` for all `τ`, so each `γ Y` is recovered from these pairings by
Lagrange interpolation.

Reference: Borcherds, The Gross–Kohnen–Zagier theorem in higher dimensions, 1999 (arXiv
alg-geom/9710002), Thm 3.1 (k = 2).
-/

open UpperHalfPlane ModularForm Derivative Matrix Finset LaurentSeries SetLike
open scoped MatrixGroups

namespace Modular

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Level one -/

variable (N) in
/-- The Laurent series `φ` in `q_N` is a series in `q = q_N ^ N` without constant term. These are
the `φ` such that `φ dq / q` is exact, the differential of a Laurent series in `q`. -/
def IsExactSeries (φ : ℂ⸨X⸩) : Prop := ∀ n, n = 0 ∨ ¬(N : ℤ) ∣ n → φ.coeff n = 0

variable (N) in
/-- The form `ω = E₄ ^ 2 E₆ / Δ = -q dj/dq` of weight two and its multiples `j ^ m ω` are series in
`q` without constant term, as `j ^ m dj` is the differential of a series in `q`. -/
theorem isExactSeries_j_pow_mul (m : ℕ) :
    IsExactSeries N ((jFunction N).series ^ m * (levelOneMonomial N 2 1 (-1)).series) := by
  intro n hn
  set j := jFunction N
  have exact : (j ^ (m + 1)).deriv = -(m + 1 : ℂ) • (j ^ m * levelOneMonomial N 2 1 (-1)) := by
    ext
    simp [j, normalizedDerivOfComplex_pow _ _ mdifferentiable_jInvariant,
      normalizedDeriv_jInvariant]
    ring
  -- The derivative multiplies the `n`-th coefficient by `n / N`.
  have zero : n / N * (j.series ^ (m + 1)).coeff n = 0 := by
    obtain rfl | not_dvd := hn
    · simp
    · exact mul_eq_zero_of_right _ <| (j ^ (m + 1)).hasQExpansion
        |>.coeff_eq_zero_of_not_dvd (by simp [j, jInvariant_smul, -ModularGroup.sl_moeb]) not_dvd
  simpa [zero, Nat.cast_add_one_ne_zero, -neg_add_rev] using congr(($exact).series.coeff n)

open Polynomial in
/-- **Serre duality in level one.** Let `j ^ m χ` be a series in `q = q_N ^ N` without constant term
for every `m ≥ 0`, so that `j ^ m χ dq / q` has residue zero. Then `χ` is the expansion of the
weight two form `P(j) E₄ ^ 2 E₆ / Δ = -P(j) q dj/dq` for some polynomial `P`. -/
theorem exists_eq_aeval_j_mul_of_coeff_eq_zero {χ : ℂ⸨X⸩}
    (vanishes : ∀ m : ℕ, IsExactSeries N ((jFunction N).series ^ m * χ)) :
    ∃ P : ℂ[X], χ = (P.aeval (jFunction N) * levelOneMonomial N 2 1 (-1)).series := by
  -- Use induction on the order of the pole. Let `χ ≠ 0`, with a leading term `c q ^ n`.
  obtain ⟨A, pole_le⟩ := exists_neg_le_orderTop χ
  induction A using Nat.strong_induction_on generalizing χ with | _ A ih
  obtain rfl | ne := eq_or_ne χ 0
  · exact ⟨0, by simp⟩
  have start := startsWith_order χ
  set c := χ.coeff χ.order
  have c_ne : c ≠ 0 := by simpa [c]
  obtain ⟨m | a, order_eq⟩ : (N : ℤ) ∣ χ.order := by
    by_contra not_dvd
    exact ne (by simpa using vanishes 0 _ (.inr not_dvd))
  · -- If `n = m ≥ 0`, then `j ^ m χ` has the constant term `c`.
    have constant : StartsWith ((jFunction N).series ^ m * χ) 0 c := by
      simpa [order_eq, mul_comm] using ((startsWith_jFunction N).pow m).mul start
    exact absurd (constant.coeff_eq.symm.trans (vanishes m 0 (.inl rfl))) c_ne
  -- So `n = -(a + 1)`. Subtract `c j ^ a ω`, which has the same leading term.
  let ψ := c • ((jFunction N).series ^ a * (levelOneMonomial N 2 1 (-1)).series)
  have leading : StartsWith ψ χ.order c := by
    simpa [ψ, order_eq, Int.negSucc_eq, mul_add, mul_comm, add_comm] using
      (((startsWith_jFunction N).pow a).mul (startsWith_levelOneMonomial N 2 1 (-1))).smul c
  have rest (m : ℕ) : IsExactSeries N ((jFunction N).series ^ m * (χ - ψ)) := fun n hn => by
    simp [ψ, mul_sub, mul_smul_comm, ← mul_assoc, ← pow_add, vanishes m n hn,
      isExactSeries_j_pow_mul N _ n hn]
  have le : -A ≤ χ.order := le_of_le_orderTop pole_le c_ne
  have neg : χ.order < 0 := order_eq ▸ mul_neg_of_pos_of_neg (mod_cast NeZero.pos N) (by simp)
  obtain ⟨P, eq⟩ := ih (A - 1) (by omega) rest (start.le_orderTop_sub leading)
  exact ⟨P + c • X ^ a, by simp [add_mul, ← eq, ψ]⟩

variable (N) in
/-- For every even `k`, the form `E₄ ^ 2 E₆ / Δ` of weight two is a product `μ ν` of forms of level
one and weights `-k` and `k + 2` with integer coefficients. Multiplication by `μ` takes
forms of weight `k` to weight zero. In the statement a form of level one is a family with equal
members. -/
theorem exists_levelOneMonomial_eq_mul (hk : Even k) :
    ∃ μ ν, (fun _ => μ) ∈ arithmeticForms N (-k) ∧ (fun _ => ν) ∈ arithmeticForms N (k + 2) ∧
      levelOneMonomial N 2 1 (-1) = μ * ν := by
  -- The weight modulo `3` and `4` determines the exponents `a ≤ 2` of `E₄` and `b ≤ 1` of `E₆`.
  obtain ⟨a, b, ha, hb, n, dvd⟩ : ∃ a b : ℕ, a ≤ 2 ∧ b ≤ 1 ∧ 12 ∣ k + 2 - 4 * a - 6 * b :=
    ⟨((k + 2) % 3).toNat, ((k + 2) % 4 / 2).toNat, by grind⟩
  have weight : 4 * a + 6 * b + 12 * n = k + 2 := by omega
  have weight' : 4 * (2 - a : ℕ) + 6 * (1 - b : ℕ) + 12 * (-1 - n) = -k := by omega
  refine ⟨_, _, weight' ▸ levelOneMonomial_mem_arithmeticForms ..,
    weight ▸ levelOneMonomial_mem_arithmeticForms .., ?_⟩
  ext τ
  simp only [map_mul, Pi.mul_apply, levelOneMonomial_apply]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (E₄ τ ^ (2 - a)), pow_sub_mul_pow _ ha,
    pow_sub_mul_pow _ hb, ← zpow_add₀ (discriminant_ne_zero τ), sub_add_cancel]

/-! ### Interpolation at level `N` -/

/-- **Interpolation by arithmetic forms.** Let `M` be a module over the functions with a
`q`-expansion, `I` a submodule, and `x` a family in `M` with `x (-W) = x W`. If `∑ f W • x W ∈ I`
for every arithmetic form `f` of even weight, then each `x Y` lies in `I`. As in Lagrange
interpolation, the indices other than `± Y` are removed one at a time. -/
theorem mem_of_forall_sum_smul_mem {M : Type*} [AddCommGroup M] [Module (QSeriesFunction N) M]
    {I : Submodule (QSeriesFunction N) M} {x : MatMod N → M} (even : ∀ W, x (-W) = x W)
    (pairing_mem : ∀ k, Even k → ∀ f ∈ arithmeticForms N k, ∑ W, f W • x W ∈ I)
    (Y : MatMod N) : x Y ∈ I := by
  -- Let `x` vanish off `± Y` and a set `s`, and use induction on `s`.
  obtain ⟨s, vanishes⟩ : ∃ s : Finset (MatMod N), ∀ W ∉ s, W ≠ Y → W ≠ -Y → x W = 0 :=
    ⟨univ, by simp⟩
  induction s using Finset.induction generalizing x with
  | empty =>
    -- The pairing with `1` is `x Y` or `2 x Y`.
    have sum_eq : ∑ W, x W = (#{Y, -Y} : QSeriesFunction N) • x Y := by
      rw [← sum_subset (subset_univ {Y, -Y}) (by grind), Nat.cast_smul_eq_nsmul]
      exact sum_eq_card_nsmul (by simp [even])
    have unit : IsUnit (#{Y, -Y} : QSeriesFunction N) := QSeriesFunction.isUnit_of_ne_zero (by simp)
    simpa [sum_eq, I.smul_mem_iff_of_isUnit unit] using pairing_mem 0 .zero 1 (one_mem_graded _)
  | insert Z s _ ih =>
    by_cases ne : Z = Y ∨ Z = -Y
    · exact ih even pairing_mem (by grind)
    -- Let `θ` separate `Z` from `Y`. The family `(θ W - θ Z) x W` vanishes at `Z` as well.
    obtain ⟨k, θ, hθ, separates⟩ := exists_mem_arithmeticForms_ne ne
    have hk := even_two_mul (k : ℤ)
    have unit : IsUnit (θ Y - θ Z) := QSeriesFunction.isUnit_of_ne_zero (by simpa [sub_eq_zero])
    refine (I.smul_mem_iff_of_isUnit unit).1 <| ih (x := fun W => (θ W - θ Z) • x W)
      (by simp [even, apply_neg_of_mem_forms hθ.mem_forms hk]) (fun l hl f hf => ?_)
      fun W => by by_cases h : W = Z <;> simp +contextual [h, vanishes]
    simpa [sub_smul, smul_sub, smul_sum, mul_smul, smul_comm (θ Z)] using
      sub_mem (pairing_mem _ (hl.add hk) _ (mul_mem_graded hf hθ))
        (I.smul_mem (θ Z) (pairing_mem l hl f hf))

/-! ### Duality at level `N` -/

section Duality

variable {γ : MatMod N → ℂ⸨X⸩}
  (vanishes : ∀ f ∈ arithmeticForms N 0, IsExactSeries N (∑ Y, (f Y).series * γ Y))
include vanishes

/-- Let `γ Y`, for `Y ∈ M₂(ℤ / N)`, be formal Laurent series in `q_N`. Suppose (`vanishes`) that
`∑ f Y * γ Y` is a series in `q = q_N ^ N` without constant term whenever `f` is a form over `ℤ` of
weight zero. Then for a form `f` over `ℤ` of even weight `k`, this formal sum is the expansion of a
function `T` on `ℍ` that is a form of level one and weight `k + 2`: the constant family `T` lies in
`forms`. -/
theorem exists_levelOne_series_eq_sum_mul (hk : Even k) {f} (hf : f ∈ arithmeticForms N k) :
    ∃ T, (fun _ => T) ∈ forms N (MatMod N) (k + 2) ∧ T.series = ∑ Y, (f Y).series * γ Y := by
  -- Write `-dj = μ ν` with `μ` of weight `-k`, and pair `γ` with the functions `j ^ m μ f`.
  set χ := ∑ Y, (f Y).series * γ Y
  obtain ⟨μ, ν, hμ, hν, split⟩ := exists_levelOneMonomial_eq_mul N hk
  have orthogonal (m : ℕ) : IsExactSeries N ((jFunction N).series ^ m * (μ.series * χ)) := by
    have function : (fun Y => jFunction N ^ m * (μ * f Y)) ∈ arithmeticForms N 0 := by
      simpa using! mul_mem_graded (pow_mem_graded m jFunction_mem_arithmeticForms)
        (mul_mem_graded hμ hf)
    simpa only [χ, mul_sum, map_mul, map_pow, mul_assoc] using vanishes _ function
  obtain ⟨P, eq⟩ : ∃ P : Polynomial ℂ, μ.series * χ = (μ * (P.aeval (jFunction N) * ν)).series := by
    simpa only [split, mul_left_comm μ] using exists_eq_aeval_j_mul_of_coeff_eq_zero orthogonal
  have ne : μ.series ≠ 0 := fun zero => by
    simpa [split, zero] using (startsWith_levelOneMonomial N 2 1 (-1)).coeff_eq
  refine ⟨P.aeval (jFunction N) * ν, fun g Y τ => ?_, mul_left_cancel₀ ne eq.symm⟩
  simp [hν.mem_forms g Y τ, jInvariant_smul, mul_left_comm, -ModularGroup.sl_moeb]

/-- **Serre duality.** Let `γ` be a family of Laurent series with `γ (-Y) = γ Y`. Suppose that for
every modular form `f` over `ℤ` of weight zero (`arithmeticForms`) the sum `∑ f Y * γ Y` is a series
in `q = q_N ^ N` without constant term. Then `γ` is the expansion of a weakly holomorphic form of
weight two. -/
theorem exists_weight_two_series_eq_of_even (even : ∀ Y, γ (-Y) = γ Y) :
    ∃ u ∈ forms N (MatMod N) 2, ∀ Y, (u Y).series = γ Y := by
  -- Interpolate in the module of series: the `γ Y` are expansions of functions `u Y`.
  have converges (Y) : ∃ u : QSeriesFunction N, u.series = γ Y := by
    let := (QSeriesFunction.series (N := N)).toAlgebra
    refine Submodule.mem_one.1 (mem_of_forall_sum_smul_mem even (fun k hk f hf => ?_) Y)
    obtain ⟨T, -, T_eq⟩ := exists_levelOne_series_eq_sum_mul vanishes hk hf
    exact Submodule.mem_one.2 ⟨T, T_eq⟩
  choose u hu using converges
  have u_neg (Y) : u (-Y) = u Y := QSeriesFunction.series_injective (by rw [hu, hu, even])
  refine ⟨u, fun g Y τ => ?_, hu⟩
  -- The two sides of the transformation law have the same pairings with the arithmetic forms.
  set c := denom g τ
  have c_ne : c ≠ 0 := denom_ne_zero g τ
  have pairing (k) (hk : Even k) (f) (hf : f ∈ arithmeticForms N k) :
      ∑ W, f W τ * u (reduce N g * W) (g • τ) = ∑ W, f W τ * (c ^ 2 * u W τ) := by
    obtain ⟨T, hT, T_eq⟩ := exists_levelOne_series_eq_sum_mul vanishes hk hf
    replace T_eq : T = ∑ W, f W * u W :=
      QSeriesFunction.series_injective (by simpa [hu] using T_eq)
    apply mul_left_cancel₀ (zpow_ne_zero k c_ne)
    calc _ = ∑ W, f W (g • τ) * u W (g • τ) := (sum_apply_smul_mul hf.mem_forms ..).symm
      _ = T (g • τ) := by simp [T_eq]
      _ = c ^ (k + 2) * T τ := hT g Y τ
      _ = _ := by simp [T_eq, zpow_add₀ c_ne, mul_left_comm _ (c ^ 2), ← mul_sum, mul_assoc]
  -- Interpolate in the module of values at `τ`.
  let := (QSeriesFunction.value (N := N) τ).toModule
  have difference :
      u (reduce N g * Y) (g • τ) - c ^ 2 * u Y τ ∈ (⊥ : Submodule (QSeriesFunction N) ℂ) :=
    mem_of_forall_sum_smul_mem (x := fun W => u (reduce N g * W) (g • τ) - c ^ 2 * u W τ)
      (by simp [u_neg])
      (by simpa only [smul_sub, sum_sub_distrib, Submodule.mem_bot, sub_eq_zero] using! pairing) Y
  simpa [sub_eq_zero] using! difference

end Duality

open Function.Periodic in
/-- **Serre duality for linear functionals.** A linear functional that kills the principal parts of
all modular functions is the pairing with a form of weight two. The functional is `∑ₘ l m`, where
`l m` reads the vector of the coefficients of `q_N ^ (-m)`, for `m ≥ 0`, in a family of series
indexed by `Y ∈ M₂(ℤ / N)`. Let it vanish on `f` and on the `q_N ^ (-n) f` with `N ∤ n`, for all
forms `f` over `ℤ` of weight zero. Then some form `u` of weight two has
`∑ c Y * u Y = ∑ₘ (l m c) q_N ^ m` for every vector `c` with `c (-Y) = c Y`. -/
theorem exists_hasSum_dual {l : ℕ → Module.Dual ℂ (MatMod N → ℂ)}
    (kills : ∀ f ∈ arithmeticForms N 0, ∀ n : ℤ, n = 0 ∨ ¬(N : ℤ) ∣ n →
      HasSum (fun m : ℕ => l m fun Y => (f Y).series.coeff (n - m)) 0) :
    ∃ u ∈ forms N (MatMod N) 2, ∀ c : MatMod N → ℂ, (∀ Y, c (-Y) = c Y) → ∀ τ : ℍ,
      HasSum (fun m : ℕ => qParam N τ ^ m * l m c) (∑ Y, c Y * u Y τ) := by
  -- The coefficients of the form are the values of the `l m` at the even basis vectors `e Y`.
  let e (Y : MatMod N) : MatMod N → ℂ := (2⁻¹ : ℂ) • (Pi.single Y 1 + Pi.single (-Y) 1)
  let γ (Y : MatMod N) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ (.mk (l · (e Y)))
  have expand {c : MatMod N → ℂ} (even : ∀ Y, c (-Y) = c Y) (m : ℕ) :
      ∑ Y, c Y * l m (e Y) = l m c := by
    have sum_e : ∑ Y, c Y • e Y = c := funext fun W => by
      simp [e, Pi.single_apply, sum_add_distrib, ← neg_eq_iff_eq_neg, even, ← mul_add]
      ring
    simpa using congr(l m $sum_e)
  -- The coefficients of the pairing of `f` with `γ` are values of `∑ₘ l m` on principal parts, so
  -- by Serre duality `γ` is the expansion of a form `u`.
  obtain ⟨u, hu, series_eq⟩ : ∃ u ∈ forms N (MatMod N) 2, ∀ Y, (u Y).series = γ Y := by
    refine exists_weight_two_series_eq_of_even (fun f hf n hn => ?_)
      fun Y => by simp only [γ, e, neg_neg, add_comm]
    have pairing : HasSum (fun m : ℕ => l m fun Y => (f Y).series.coeff (n - m))
        ((∑ Y, (f Y).series * γ Y).coeff n) := by
      simpa [expand, apply_neg_of_mem_forms hf.mem_forms, HahnSeries.coeff_sum] using hasSum_sum
        fun Y (_ : Y ∈ univ) => hasSum_coeff_mul_ofPowerSeries (f Y).series (l · (e Y)) n
    exact pairing.unique (kills f hf n hn)
  -- Pair it with `c`.
  refine ⟨u, hu, fun c even τ => ?_⟩
  have sum_eq : (∑ Y, c Y • u Y).series = HahnSeries.ofPowerSeries ℤ ℂ (.mk (l · c)) := by
    ext n
    simp [series_eq, γ, HahnSeries.coeff_sum, PowerSeries.coeff_coe, expand even]
  simpa [mul_comm] using
    hasQExpansion_ofPowerSeries_iff.1 (sum_eq ▸ (∑ Y, c Y • u Y).hasQExpansion :) τ

end Modular
