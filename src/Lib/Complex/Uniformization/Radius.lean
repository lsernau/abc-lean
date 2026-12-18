import Lib.Complex.Germ.Ultrapower
import Lib.Complex.Uniformization.Parametrization
import Lib.Complex.Uniformization.SeriesLimit
import Lib.Curve.Divisor.PolarPart

/-!
# Bounded monic functions from embedded discs

This file finds bounded functions on a family of complex curves, uniformly in the family, when each
is written in the coordinate of an embedded unit disc. Let `L i` be function fields over `ℂ` with
places `x i` and uniformisers `t i`. Let `F i` embed the punctured unit disc about `x i`, with the
coordinate `t i + ⋯` (`IsEmbeddedDisc`); `κ i` is the Laurent expansion in this coordinate. Call a
function *monic* of order `k` if it is `t ^ (-k) + ⋯` and has no other pole. If `k` is at least
three times each genus, there are monic functions of order `k` that are uniformly bounded outside
the discs and whose expansions converge along a given ultrafilter (`exists_isMonic_tendstoOnDisc`).
This is used in `SharpMordell.PointedCurve.Monodromy.FuchsianGroup`.

A function is bounded by the polar part of its expansion, which here includes the constant term
(`IsEmbeddedDisc.norm_le_of_coeff_le`). By Serre duality it suffices to bound the coefficient of
`X ^ (k - 1)` of a regular differential by the earlier ones. Such a differential, if not zero, is
`dT / b` for functions with poles of order at most `k`. Scaled so that their polar parts have the
norm one, these have nonzero limits by Montel's theorem. So the scaled differentials have a limit,
which vanishes to order less than `k - 1`.

Reference: cf. Bers, Spaces of degenerating Riemann surfaces, 1974; Hejhal, Universal covering maps
for variable regions, 1974.
-/

open Filter LaurentSeries Metric Modular Set Topology UpperHalfPlane Weierstrass WithZero
open scoped LaurentSeries NNReal

/-- Let the `q`-expansion `φ` of `f` have a pole of order at most `d` and coefficients of modulus at
most `C` in the degrees up to zero. Let `ρ` be the modulus of `exp (2 π i z)`, and let `‖f‖` be at
most `M` at the radius `4 ρ`. Then `‖f z‖` is at most `(d + 1) C / ρ ^ d`, for the terms of degree
up to zero, plus `M / 2` for the others. -/
theorem Modular.HasQExpansion.norm_le_add_half {f : ℍ → ℂ} {φ : ℂ⸨X⸩} {C M : ℝ} {u z : ℍ} {d : ℕ}
    (hf : HasQExpansion 1 f φ) (pole : (-d : ℤ) ≤ φ.orderTop) (polar : ∀ m ≤ 0, ‖φ.coeff m‖ ≤ C)
    (le : ∀ w : ℍ, w.im = u.im → ‖f w‖ ≤ M) (radius : ‖z.nome‖ = ‖u.nome‖ / 4) :
    ‖f z‖ ≤ (d + 1) * (C / ‖z.nome‖ ^ d) + M / 2 := by
  -- The term `a n` has the degree `n - d`. The first `d + 1` terms are at most `C / ρ ^ d` each.
  let a (n : ℕ) := φ.coeff (-d + n) * z.nome ^ (-d + n : ℤ)
  have sum : HasSum a (f z) := (hasSum_coeff_mul_zpow_iff_nat pole).1 (hf z)
  have small (n : ℕ) : ‖z.nome‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_qParam_lt_one 1 z).le
  have head (n) (hn : n ∈ Finset.range (d + 1)) : ‖a n‖ ≤ C / ‖z.nome‖ ^ d :=
    calc _ = ‖φ.coeff (-d + n)‖ * ‖z.nome‖ ^ n / ‖z.nome‖ ^ d := by simp [a, zpow_add₀, field]
      _ ≤ _ := by grw [small n, mul_one, polar _ (by grind)]
  have first : ‖∑ n ∈ .range (d + 1), a n‖ ≤ (d + 1) * (C / ‖z.nome‖ ^ d) := by
    simpa using norm_sum_le_of_le _ head
  -- By Cauchy's inequality at the radius `4 ρ`, the others are bounded by a geometric series.
  have cauchy (n : ℤ) : ‖φ.coeff n * u.nome ^ n‖ ≤ M := hf.norm_coeff_mul_le le n
  have tail (n : ℕ) : ‖a (n + (d + 1))‖ ≤ M / 2 / 2 / 2 ^ n :=
    calc _ = ‖φ.coeff (n + 1) * u.nome ^ (n + 1 : ℤ)‖ / 2 / 2 / 4 ^ n := by
          norm_num [a, add_left_comm (n : ℤ), radius, div_pow, pow_add, zpow_add₀, field]
      _ ≤ _ := by grw [← show (2 : ℝ) ≤ 4 by norm_num, cauchy]
  have rest : ‖f z - ∑ n ∈ .range (d + 1), a n‖ ≤ M / 2 :=
    ((hasSum_nat_add_iff' _).2 sum).norm_le_of_bounded (hasSum_geometric_two' _) tail
  exact (norm_le_norm_add_norm_sub' ..).trans (add_le_add first rest)

/-- **Quotients of convergent series.** Let the series `τ i` and `β i` tend to `τ₀` and `β₀ ≠ 0`,
locally uniformly on the punctured unit disc. If the quotients `χ i = τ i / β i` converge on this
disc too, then their coefficients tend to those of `τ₀ / β₀`. -/
theorem LaurentSeries.TendstoOnDisc.tendsto_coeff_div {ι : Type} {l : Filter ι}
    {β τ χ : ι → ℂ⸨X⸩} {β₀ τ₀ : ℂ⸨X⸩} (hτ : TendstoOnDisc l τ τ₀) (hβ : TendstoOnDisc l β β₀)
    (ne : β₀ ≠ 0) (mem : ∀ i, χ i ∈ convergent 1) (eq : ∀ i, χ i * β i = τ i) :
    ∀ n, Tendsto (fun i ↦ (χ i).coeff n) l (𝓝 ((τ₀ / β₀).coeff n)) := by
  -- The sums converge near each point where `β₀` is not zero, so near each small `s ≠ 0`.
  have lim (s) (hs : s ∈ 𝔻*) (ne : β₀.eval s ≠ 0) :
      Tendsto ↿(fun i ↦ (χ i).eval) (l ×ˢ 𝓝 s) (𝓝 (τ₀.eval s / β₀.eval s)) := by
    refine ((hτ.tendsto_prod s hs).div (hβ.tendsto_prod s hs) ne).congr' ?_
    filter_upwards [(hβ.tendsto_prod s hs).eventually_ne ne,
      tendsto_snd (Complex.isOpen_puncturedDisc.mem_nhds hs)] with ⟨i, w⟩ unit hw
    have value : (τ i).eval w = (χ i).eval w * (β i).eval w := by
      rw [← eq, eval_mul (mem i) (hβ.mem i) hw]
    exact div_eq_of_eq_mul unit value
  have sum : β₀.HasSumNearZero β₀.eval := hasSumNearZero_eval hβ.limit_mem
  exact ((hasSumNearZero_eval hτ.limit_mem).mul sum.inv).tendsto_coeff mem
    ((sum.eventually_ne_zero ne).mp (eventually_of_mem Complex.puncturedDisc_mem_nhdsNE lim))

namespace Curve.Place

section Curve

variable {L : Type} [Field L] [Algebra ℂ L] [IsFunctionField ℂ L] {x : Place ℂ L} {t : L}
  {κ : L →ₐ[ℂ] ℂ⸨X⸩} {F : ℍ → x.AffinePoint}

variable {d : ℕ}

/-- **A function is bounded by its polar part.** Let `a` have a pole of order at most `d` at `x`,
and no other, and coefficients of modulus at most `C` in the degrees up to zero. Off the image of
the disc of radius `R = ‖u.nome‖` it is at most twice the bound `(d + 1) C (4 / R) ^ d` for these
terms at the radius `R / 4`. -/
theorem IsEmbeddedDisc.norm_le_of_coeff_le (hF : IsEmbeddedDisc t κ F) {a : x.affineRing}
    (pole : (-d : ℤ) ≤ (κ a).orderTop) {C : ℝ} (polar : ∀ m ≤ 0, ‖(κ a).coeff m‖ ≤ C) {u : ℍ} {P}
    (hP : P ∉ F '' {z | u.im < z.im}) :
    ‖P a‖ ≤ 2 * (d + 1) * 4 ^ d * C / ‖u.nome‖ ^ d := by
  -- Let `‖a‖` be largest at `Q`. This value bounds `a` at the radius `R`.
  obtain ⟨Q, hQ, largest⟩ := (hF.isCompact_compl u).exists_isMaxOn ⟨P, hP⟩
    (ComplexPoint.continuous_apply a).norm.continuousOn
  -- So at the radius `R / 4` the terms of positive degree contribute at most half of it.
  obtain ⟨v, hv⟩ : 4⁻¹ ∈ range nome := by norm_num [range_nome]
  have quarter : (u.shift v).nome = u.nome / 4 := by rw [nome_shift, hv, div_eq_mul_inv]
  have above : u.im < (u.shift v).im := by simp [v.im_pos]
  have inner : ‖Q a‖ ≤ (d + 1) * (C / (‖u.nome‖ / 4) ^ d) + ‖Q a‖ / 2 :=
    hF.norm_le_of_circle above (hP := hQ) fun z same ↦ by
      have radius : ‖z.nome‖ = ‖u.nome‖ / 4 := by
        simpa [nome, Function.Periodic.norm_qParam, same] using congr(‖$quarter‖)
      simpa only [radius] using (hF.hasQExpansion a).norm_le_add_half pole polar
        (fun w hw ↦ largest (hF.notMem_image hw.le)) radius
  calc ‖P a‖ ≤ 2 * ((d + 1) * (C / (‖u.nome‖ / 4) ^ d)) := by linarith [isMaxOn_iff.1 largest P hP]
    _ = _ := by
      rw [div_pow, div_div_eq_mul_div]
      ring

/-- **A differential is a quotient `dT / b`.** Let `η ≠ 0` be regular, and let `d` be at least three
times the genus. Then `b η = dT` for some nonzero `b` and `T` in `L(d x)`, where `T` has no
constant term. -/
theorem IsExpansionAlong.exists_mul_eq_derivative (hκ : x.IsExpansionAlong t κ)
    (hd : 3 * genus ℂ L ≤ d) {η} (regular : η ∈ regularForms ℂ L) (ne : η ≠ 0) :
    ∃ b T : Divisor.sections (.single x d), b ≠ 0 ∧ T ≠ 0 ∧ (κ T).coeff 0 = 0 ∧
      κ b * expandForm κ η = derivative ℂ (κ T) := by
  -- Write `η = φ dt`. For `b` and `T` in `V = L(d x)` the forms `b η` and `dT` lie in the space
  -- `W dt` of the forms with a pole of order at most `d + 1`.
  have dt_ne := x.diff_ne_zero_of_ord_eq_one hκ.ord_eq
  obtain ⟨φ, hφ, rfl : φ • diff ℂ t = η⟩ := (map_sections_divForm dt_ne).ge regular
  let V := Divisor.sections (.single x d)
  let D : Divisor ℂ L := .single x d + (divForm (diff ℂ t) + .single x 1)
  let W := D.sections
  have slope (T : V) : derivation ℂ t T.1 ∈ W := fun P ↦ by
    obtain ⟨regular, pole⟩ := x.mem_sections_single_iff.1 T.2
    obtain off | rfl := ne_or_eq P x
    · simpa [D, off] using P.valuation_derivation_le_exp_ordForm dt_ne (regular P off)
    · simpa [D, P.ordForm_diff_of_ord_eq_one hκ.ord_eq] using
        P.valuation_derivation_le_exp_add_one hκ.ord_eq pole
  have product (b : V) : b * φ ∈ W :=
    Divisor.sections_mono (by simp [D]) (Divisor.mul_mem_sections b.2 hφ)
  let f : V × V →ₗ[ℂ] W × ℂ :=
    { toFun y := (⟨_, product y.1⟩ - ⟨_, slope y.2⟩, (κ y.2).coeff 0)
      map_add' _ _ := by ext <;> simp [add_mul, add_sub_add_comm]
      map_smul' _ _ := by
        ext <;> simp [Algebra.smul_def, ← smul_eq_algebraMap_mul, mul_sub, mul_assoc] }
  -- By the Riemann–Roch theorem `2 dim V > dim W + 1`.
  have degree : D.deg = 2 * genus ℂ L - 1 + d := by
    simp [D, deg_divForm dt_ne, x.deg_eq_one]
    omega
  have small : Module.finrank ℂ W = D.deg + 1 - genus ℂ L :=
    Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (by omega)
  have large : d + 1 - genus ℂ L ≤ (Module.finrank ℂ V : ℤ) := by
    simpa [x.deg_eq_one] using! Divisor.deg_add_one_sub_genus_le_ell (.single x d)
  obtain ⟨⟨b, T⟩, mem, nonzero⟩ := f.ker.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega))
  obtain ⟨quotient, zero⟩ : b * φ = derivation ℂ t T.1 ∧ (κ T).coeff 0 = 0 := by
    simpa [f, sub_eq_zero] using mem
  have eq : κ b * expandForm κ (φ • diff ℂ t) = derivative ℂ (κ T) := by
    simp [← map_derivation_mul_derivative κ T.1 dt_ne, ← quotient, mul_assoc, -derivative_apply]
  -- Neither function is zero, as `T` is not a constant.
  have T_ne : T ≠ 0 := by
    rintro rfl
    exact nonzero (by simpa [left_ne_zero_of_smul ne] using quotient)
  refine ⟨b, T, ?_, T_ne, zero, eq⟩
  rintro rfl
  -- If `b = 0`, then `T` has no polar terms at `x` and no other pole.
  have vanishes : 1 ≤ (κ T).orderTop := one_le_orderTop_of_derivative (by simp [← eq]) zero
  exact T_ne (Subtype.ext (hκ.eq_zero_of_coeff_poleOrders (x.mem_sections_single_iff.1 T.2).1
    fun j _ ↦ le_orderTop_iff.1 vanishes _ (by omega)))

end Curve

variable {ι : Type} {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra ℂ (L i)]
  [∀ i, IsFunctionField ℂ (L i)] {x : ∀ i, Place ℂ (L i)} {t : ∀ i, L i}
  {κ : ∀ i, L i →ₐ[ℂ] ℂ⸨X⸩} {F : ∀ i, ℍ → (x i).AffinePoint}
  (hF : ∀ i, IsEmbeddedDisc (t i) (κ i) (F i)) {k : ℕ}
include hF

/-- Let each `a i` have a pole of order at most `k` at `x i` and no other, and let their
coefficients in the degrees up to zero be uniformly bounded. Then their expansions have a limit
along each ultrafilter. -/
theorem exists_tendstoOnDisc_of_coeff_le (𝒰 : Ultrafilter ι) {a : ∀ i, (x i).affineRing}
    (pole : ∀ i, (-k : ℤ) ≤ (κ i (a i)).orderTop) {C : ℝ}
    (polar : ∀ i, ∀ m ≤ 0, ‖(κ i (a i)).coeff m‖ ≤ C) :
    ∃ φ, TendstoOnDisc 𝒰 (fun i ↦ κ i (a i)) φ := by
  -- Each point `z` lies off the disc inside the circle through it.
  obtain ⟨M, le⟩ : ∃ M, ∀ i (z : ℍ), ‖F i z (a i)‖ ≤ M / ‖z.nome‖ ^ k :=
    ⟨_, fun i _ ↦ (hF i).norm_le_of_coeff_le (pole i) (polar i) ((hF i).notMem_image le_rfl)⟩
  exact exists_tendstoOnDisc (fun i ↦ ((hF i).hasQExpansion _).mem_convergent)
    fun _ _ ↦ ⟨M, .of_forall fun i z _ ↦ by simpa [(hF i).eval_nome] using le i z⟩

/-- **Scaled functions have a nonzero limit.** Let the functions `a i ≠ 0` have poles of order at
most `k` at `x i` alone. For some constants `μ i ≠ 0` the Laurent series of the `μ i • a i` converge
along the ultrafilter, locally uniformly on the punctured unit disc, to a series `a₀` with a pole of
order at most `k` and a nonzero term of degree at most zero. -/
theorem exists_tendstoOnDisc_smul (𝒰 : Ultrafilter ι) {a : ∀ i, Divisor.sections (.single (x i) k)}
    (ne : ∀ i, a i ≠ 0) : ∃ (μ : ι → ℂ) (a₀ : ℂ⸨X⸩), (∀ i, μ i ≠ 0) ∧
      TendstoOnDisc 𝒰 (fun i ↦ μ i • κ i (a i)) a₀ ∧ (-k : ℤ) ≤ a₀.orderTop ∧
        a₀.orderTop < 1 := by
  -- The polar part of `a i` is a vector of norm `r i`. It is not zero, as there is no other pole.
  choose regular pole using fun i ↦ (x i).mem_sections_single_iff.1 (a i).2
  replace pole (i) : (-k : ℤ) ≤ (κ i (a i)).orderTop :=
    (hF i).valuation_le_exp_iff_le_orderTop.1 (pole i)
  let polar (φ : ℂ⸨X⸩) (n : Finset.Icc (-k : ℤ) 0) := φ.coeff n
  let r (i) := ‖polar (κ i (a i))‖
  have le (i m) (hm : m ≤ 0) : ‖(κ i (a i)).coeff m‖ ≤ r i := by
    obtain low | high := lt_or_ge m (-k)
    · simp [le_orderTop_iff.1 (pole i) m low, r]
    · exact norm_le_pi_norm (polar _) ⟨m, Finset.mem_Icc.2 ⟨high, hm⟩⟩
  have pos (i) : 0 < r i := not_le.1 fun zero ↦ ne i <| Subtype.ext <|
    (hF i).eq_zero_of_coeff_poleOrders (regular i)
      fun j _ ↦ norm_le_zero_iff.1 ((le i (-j) (by simp)).trans zero)
  -- Divided by `r i` the functions have a limit, whose polar part has the norm one.
  let μ (i) : ℂ := (r i)⁻¹
  have scaled (i) : (-k : ℤ) ≤ (μ i • κ i (a i)).orderTop := le_orderTop_smul (pole i) _
  have bounded : ∀ i, ∀ m ≤ 0, ‖(μ i • κ i (a i)).coeff m‖ ≤ 1 := by
    simpa [μ, abs_of_pos, inv_mul_le_one₀, pos] using le
  obtain ⟨a₀, lim⟩ : ∃ a₀, TendstoOnDisc 𝒰 (fun i ↦ μ i • κ i (a i)) a₀ := by
    have montel :=
      exists_tendstoOnDisc_of_coeff_le hF 𝒰 (k := k) (a := fun i ↦ μ i • ⟨a i, regular i⟩)
    simp only [SetLike.val_smul, algHom_smul] at montel
    exact montel scaled bounded
  have polar_lim : Tendsto (fun i ↦ μ i • polar (κ i (a i))) 𝒰 (𝓝 (polar a₀)) :=
    tendsto_pi_nhds.2 (lim.tendsto_coeff ·)
  have one : 1 = ‖polar a₀‖ := by simpa [norm_smul, μ, r, (pos _).ne'] using polar_lim.norm
  refine ⟨μ, a₀, by simp [μ, (pos _).ne'], lim, lim.le_orderTop scaled, not_le.1 fun vanishes ↦ ?_⟩
  have zero : polar a₀ = 0 := funext fun n ↦ le_orderTop_iff.1 vanishes n (by grind)
  simp [zero] at one

variable (hk : ∀ i, 3 * genus ℂ (L i) ≤ k)
include hk

/-- **A late coefficient of a differential is bounded by an earlier one.** Let `k` be at least three
times the genus of each of the curves. There is one constant `C` for all of them with this property.
Let the differential `η` be regular, and let `χ dX` be its expansion in the coordinate `X` of
the disc about `x i`. Then the coefficient of `X ^ (k - 1)` in `χ` is, in modulus, at most `C`
times some coefficient of `X ^ n` with `n < k - 1`. -/
theorem exists_norm_coeff_differential_le :
    ∃ C ≥ (1 : ℝ≥0), ∀ i, ∀ η ∈ regularForms ℂ (L i), ∃ n < (k - 1 : ℤ),
      ‖(expandForm (κ i) η).coeff (k - 1)‖ ≤ C * ‖(expandForm (κ i) η).coeff n‖ := by
  -- Take counterexamples `η N` for `C = N + 1`. Their expansions `ψ N` are quotients `T' / b`.
  by_contra! counter
  choose i η regular large using fun N : ℕ ↦ counter (N + 1) le_add_self
  have ne (N) : η N ≠ 0 := fun zero ↦ by simpa [zero] using large N _ (sub_one_lt _)
  let ψ (N) := expandForm (κ (i N)) (η N)
  have converges (N) : ψ N ∈ convergent 1 :=
    (hF (i N)).expandForm_mem_convergent fun P _ _ ↦ mem_regularForms_iff.1 (regular N) P
  choose b T hb hT zero
    (equation : ∀ N, κ (i N) (b N) * ψ N = derivative ℂ (κ (i N) (T N))) using
    fun N ↦ (hF (i N)).exists_mul_eq_derivative (hk _) (regular N) (ne N)
  -- Multiples of `b` and `T` have limits `b₀` and `T₀`, so multiples `χ` of `ψ` tend to `T₀' / b₀`.
  obtain ⟨μ, b₀, μ_ne, b_lim, b_pole : (-k : ℤ) ≤ b₀.orderTop, b_lt⟩ :=
    exists_tendstoOnDisc_smul (hF <| i ·) (hyperfilter ℕ) hb
  obtain ⟨ν, T₀, -, T_lim, -, T_lt : T₀.orderTop < 1⟩ :=
    exists_tendstoOnDisc_smul (hF <| i ·) (hyperfilter ℕ) hT
  have b₀_ne : b₀ ≠ 0 := fun zero ↦ b_lt.ne_top (by simp [zero])
  let χ₀ := derivative ℂ T₀ / b₀
  let χ (N) := (ν N / μ N) • ψ N
  have lim : ∀ n, Tendsto (fun N ↦ (χ N).coeff n) (hyperfilter ℕ) (𝓝 (χ₀.coeff n)) := by
    refine T_lim.derivative.tendsto_coeff_div b_lim b₀_ne (fun N ↦ ?_) fun N ↦ ?_
    · simpa only [χ, smul_eq_algebraMap_mul] using mul_mem (algebraMap_mem ..) (converges N)
    · rw [map_smul, ← equation]
      simp [χ, smul_eq_algebraMap_mul, mul_comm (ψ N), mul_mul_mul_comm _ (ψ N), μ_ne]
  -- The early coefficients are at most that of `X ^ (k - 1)` over `N + 1`, so they vanish in the
  -- limit.
  have early : (k - 1 : ℤ) ≤ χ₀.orderTop := le_orderTop_iff.2 fun n hn ↦ by
    have small (N) : ‖(χ N).coeff n‖ ≤ ‖(χ N).coeff (k - 1)‖ * (1 / (N + 1)) := by
      simp only [χ, HahnSeries.coeff_smul, norm_smul]
      grw [← large N n hn]
      simp [ψ, field]
    simpa using le_of_tendsto_of_tendsto' (lim n).norm ((lim _).norm.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)) small
  -- So `T₀' = χ₀ b₀` has at most a simple pole. As `T₀` has no constant term, it vanishes at `0`.
  have simple : (-1 : ℤ) ≤ (derivative ℂ T₀).orderTop := by
    simpa only [χ₀, div_mul_cancel₀ _ b₀_ne] using le_orderTop_mul early b_pole
  have constant : T₀.coeff 0 = 0 := by simpa [zero, eq_comm] using T_lim.tendsto_coeff 0
  exact T_lt.not_ge (one_le_orderTop_of_derivative simple constant)

/-- **Bounded monic functions.** Let `k` be at least three times the genus of each of the curves.
Then they have functions `a i = t ^ (-k) + ⋯` without other poles that are uniformly bounded outside
the discs, and whose expansions converge on the punctured unit disc along a given ultrafilter. -/
theorem exists_isMonic_tendstoOnDisc (𝒰 : Ultrafilter ι) :
    ∃ a : ∀ i, (x i).affineRing, (∀ i, (x i).IsMonic (t i) k (a i)) ∧
      (∃ M, ∀ i, ∀ P ∉ range (F i), ‖P (a i)‖ ≤ M) ∧
        ∃ φ, TendstoOnDisc 𝒰 (fun i ↦ κ i (a i)) φ := by
  -- By duality the bound for the differentials gives one for the coefficients.
  obtain ⟨C, one_le, earlier⟩ := exists_norm_coeff_differential_le hF hk
  have duality (i) : ∃ a : (x i).affineRing, StartsWith (κ i a) (-k) 1 ∧
      ∀ m ≤ 0, ‖(κ i a).coeff m‖ ≤ C :=
    have ⟨a, regular, ha⟩ :=
      (hF i).exists_startsWith_and_coeff_le (nnNormHom (α := ℂ)) one_le (earlier i)
    ⟨⟨a, regular⟩, ha⟩
  choose a monic bounded using duality
  -- A function is bounded by its polar part off a smaller disc.
  exact ⟨a, fun i ↦ (hF i).isMonic_iff.2 ⟨(a i).2, monic i⟩,
    ⟨_, fun i P hP ↦ (hF i).norm_le_of_coeff_le (u := .I) (monic i).1 (bounded i)
      (notMem_subset (image_subset_range ..) hP)⟩,
    exists_tendstoOnDisc_of_coeff_le hF 𝒰 (monic · |>.1) bounded⟩

end Curve.Place
