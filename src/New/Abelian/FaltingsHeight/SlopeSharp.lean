import Lib.Abelian.Variety.Elliptic
import Lib.Analysis.Integral.Poles
import Lib.Analysis.Integral.Tonelli
import Lib.NumberField.Place.ValuationRing
import Lib.Height.Absolute
import New.Abelian.FaltingsHeight.Main

/-!
# The slope `g / 2` is sharp

This file proves a known result: the slope `g / 2` in the bound
`h(A) ≤ (g / 2 + ε) R + C` of `Main` cannot be lowered. Here `A` has dimension `g` over a number
field `K` and good reduction outside a finite set `S` of primes, `h` is the stable Faltings height,
and `R = (∑_{w ∈ S} log N w + log |D_K|) / [K : ℚ]`. Given `K`, `g > 0`, `s < g / 2` and `C`, there
are `A` and `S` with `h(A) > s R + C` (`AbelianVariety.exists_lt_stableFaltingsHeight`).

Take for `A` the `g`-th power of the Frey curve `y² = x (x - r) (x + d) = ∏ (x - e_k)`, where
`e = (0, r, -d)`, `r` is a large power of `2` and `d` a power of `3`, with `r ≤ d ≤ 3 r`.
`Lib.Abelian.Variety.Elliptic` builds `A` (`exists_abelianVariety`), with good reduction outside the
primes of the discriminant, those of `6 (r + d)`; so `R ≤ log r + O(1)`. Compute the height with
`ω = ∏ dxᵢ / yᵢ`, called `m` in Lean. As `r` and `d` are coprime, `ω` has no pole (`RegularOn`) at
the smooth places, so the primes contribute at least zero. As the roots are at least `r` apart,
`∫ |dx / y|² = O(1 / r)`, so the infinite places contribute at least `(g / 2) log r - O(1)`. Now let
`r` grow. The words are in the glossary of `Main`; `topWedge K x` is the form `dx₁ ∧ ⋯ ∧ dx_g`.

Reference: Masser, Note on a conjecture of Szpiro, Astérisque 183, 1990, Theorem and Lemma 1 (g = 1,
discriminant, stronger); powers of the curve folklore.
-/

open FunctionField NumberField IsDedekindDomain Module MeasureTheory Real
open IntermediateField Set WeierstrassCurve Projective
open scoped NNReal ENNReal

namespace Frey

/-! ### The form `∏ dxᵢ / yᵢ` for solutions of `y² = ∏ (x - e_k)` -/

section Form

variable {K F : Type} [Field K] [Field F] [Algebra K F] {e : Fin 3 → ℤ}

/-- Let `y² = ∏ (x - e_k)` with three integers `e_k` that are not all congruent modulo any prime.
The hypothesis `coprime` says this through two differences; for `e = (0, r, -d)` they are `r` and
`d`. At each valuation one of the factors `x - e_k` has value at most that of `y`. -/
theorem exists_valuation_sub_root_le (coprime : IsCoprime (e 1 - e 0) (e 0 - e 2))
    (v : Valuation F ℝ≥0)
    {x y : F} (h : y ^ 2 = ∏ k, (x - e k)) : ∃ k, v (x - e k) ≤ v y := by
  -- The factors generate the unit ideal, so one of them has value at least `1`.
  obtain ⟨j, large⟩ : ∃ j, 1 ≤ v (x - e j) := by
    by_contra! small
    have lt (j k) : v (e j - e k : ℤ) < 1 := by simpa using v.map_sub_lt (small k) (small j)
    exact (lt 0 2).ne (v.map_intCast_eq_one_of_isCoprime coprime (lt 1 0))
  -- So the product of the other two is at most `y²`, and they cannot both exceed `y`.
  by_contra! lt
  refine lt_irrefl (v y * v y) ?_
  calc v y * v y < v (x - e (j.succAbove 0)) * v (x - e (j.succAbove 1)) :=
        mul_lt_mul'' (lt _) (lt _) zero_le zero_le
    _ ≤ v (∏ k, (x - e k)) := by
      simpa [Fin.prod_univ_succAbove _ j] using le_mul_of_one_le_left' large
    _ = v y * v y := by rw [← h, sq, map_mul]

variable {g : ℕ} {x y : Fin g → F} (sq_eq : ∀ i, y i ^ 2 = ∏ k, (x i - e k))
include sq_eq

variable [Algebra K ℂ] (top : adjoin K (range x ∪ range y) = ⊤)
include top

/-- Let the `g` solutions `(xᵢ, yᵢ)` of `y² = ∏ (x - e_k)` generate the function field `F`. Then at
most `2 ^ g` embeddings `F → ℂ` over `K` take the `xᵢ` to given values `zᵢ`. -/
theorem card_embeddings_le_two_pow (z : Fin g → ℂ) :
    ENat.card {p : F →ₐ[K] ℂ // ∀ i, p (x i) = z i} ≤ 2 ^ g := by
  -- Choose square roots `cᵢ` of the `∏ (zᵢ - e_k)`. A point over `z` has `yᵢ = ± cᵢ`, so it is
  -- given by `g` signs.
  choose c hc using fun i ↦ IsAlgClosed.exists_pow_nat_eq (∏ k, (z i - e k)) two_pos
  let Point := {p : F →ₐ[K] ℂ // ∀ i, p (x i) = z i}
  have plus_or_minus (p : Point) (i) : p.1 (y i) = c i ∨ p.1 (y i) = -c i :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by simp [← map_pow, sq_eq, p.2, hc])
  let signs (p : Point) (i) : Prop := p.1 (y i) = c i
  have injective : signs.Injective := fun p q same ↦ Subtype.ext <|
    algHom_ext_of_adjoin_eq_top top (by grind [congrFun same])
  simpa using ENat.card_le_card_of_injective injective

/-- Let the `g` solutions `(xᵢ, yᵢ)` of `y² = ∏ (x - e_k)` generate the function field, and let the
roots `e_k` be at least `r > 0` apart. Then the squared `L²` norm of the form `m = ∏ dxᵢ / yᵢ` is
at most `(48 π / r) ^ g`. It is the integral over `z ∈ ℂ^g` of the sum of `|∏ 1 / yᵢ|²` over
the points with `x = z`. For `g = 1` there are at most two such points, and
`∫ |∏ (z - e_k)|⁻¹ ≤ 24 π / r` (`Complex.lintegral_inv_norm_prod_sub_le`). -/
theorem archSqNorm_le [Countable K] {m : TopFormModel K F g} (coeff_eq : m.coeff = ∏ i, (y i)⁻¹)
    (coord_eq : ∀ i, m.coord i = x i) {r : ℝ} (hr : 0 < r)
    (apart : Pairwise fun j k ↦ r ≤ ‖(e j - e k : ℂ)‖) :
    m.archSqNorm (algebraMap K ℂ) ≤ .ofReal ((48 * π / r) ^ g) := by
  -- At each of the points over `z` we have `|∏ 1 / yᵢ|² = ∏ᵢ f (zᵢ)`.
  let f (z : ℂ) := ENNReal.ofReal ‖∏ k, (z - e k)‖⁻¹
  have value {z : Fin g → ℂ} (p : {p : F →ₐ[K] ℂ // ∀ i, p (m.coord i) = z i}) :
      ‖p.1 m.coeff‖ₑ ^ 2 = ∏ i, f (z i) := by
    have map_sq (i) : ∏ k, (z i - e k) = p.1 (y i) ^ 2 := by
      simp [← map_pow, sq_eq, ← coord_eq, p.2]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp [map_sq, coeff_eq, Finset.prod_pow]
  have le : ∫⁻ z, f z ≤ .ofReal (24 * π / r) := Complex.lintegral_inv_norm_prod_sub_le hr apart
  rw [archSqNorm_eq_lintegral]
  calc _ ≤ ∫⁻ z : Fin g → ℂ, 2 ^ g * ∏ i, f (z i) := lintegral_mono fun z ↦ by
        rw [tsum_congr value, ENNReal.tsum_const]
        simp only [coord_eq]
        grw [card_embeddings_le_two_pow sq_eq top]
        simp
    _ = (2 * ∫⁻ z, f z) ^ g := by
        rw [lintegral_const_mul' _ _ (by simp), volume_pi,
          lintegral_fin_prod _ (f := fun _ ↦ f) (by fun_prop), Fin.prod_const, mul_pow]
    _ ≤ _ := by
        grw [le, ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul two_pos.le]
        ring_nf
        rfl

end Form

/-! ### The height of a power of the curve -/

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]

/-- The stable Faltings height of `A` is at least its archimedean part `archHeight m`, for a regular
top form `m = ∏ dxᵢ / yᵢ` with `yᵢ² = ∏ (xᵢ - e_k)` and roots `e_k` that are not all congruent
modulo any prime. The form has no pole at the smooth places, the valuation rings that are
essentially smooth over the integers; so the primes contribute at least zero. -/
theorem archHeight_le_stableFaltingsHeight {A : AbelianVariety K}
    {m : TopFormModel K A.functionField A.dim} {e : Fin 3 → ℤ}
    (coprime : IsCoprime (e 1 - e 0) (e 0 - e 2))
    {x y : Fin A.dim → A.functionField} (sq_eq : ∀ i, y i ^ 2 = ∏ k, (x i - e k))
    (coeff_eq : m.coeff = ∏ i, (y i)⁻¹) (coord_eq : ∀ i, m.coord i = x i)
    (regular : m.Regular) : archHeight m ≤ A.stableFaltingsHeight := by
  -- It is enough that `1` is a smooth multiplier over each number field `M ⊇ K`.
  refine A.isGLB_stableFaltingsHeight.2 ?_
  rintro _ ⟨M, _, _, a, rfl⟩
  suffices 1 ∈ A.multiplierModule m a by
    simpa using A.archHeight_sub_log_le regular one_ne_zero (mod_cast this)
  obtain ⟨F, _, _, _, hF⟩ := A.exists_isFunctionFieldOver a
  let j := algebraMap A.functionField F
  have equation (i) : j (y i) ^ 2 = ∏ k, (j (x i) - e k) := by simpa using congrArg j (sq_eq i)
  -- At a smooth place `v` choose for each `i` a factor `uᵢ = xᵢ - e_k` of `yᵢ²` with `v uᵢ ≤ v yᵢ`.
  -- As `dxᵢ = duᵢ`, the form is `∏ duᵢ / yᵢ`. It has no pole, because by smoothness `uᵢ` is a
  -- constant times a unit. No division by `2` occurs, so the primes above `2` are included.
  refine A.mem_multiplierModule_of_above_primes regular hF fun w v above smooth ↦ ?_
  choose k le using fun i ↦ exists_valuation_sub_root_le coprime v (equation i)
  have form : m.formIn M F = (∏ i, (j (y i))⁻¹) • topWedge M fun i ↦ j (x i) - e (k i) := by
    simp [formIn_eq_smul_topWedge, coeff_eq, coord_eq, j, topWedge]
  rw [map_one, one_smul, form]
  exact regularOn_inv_smul_topWedge above smooth le

variable (K) in
/-- **An abelian variety of large height with few bad primes.** Let `r` and `d` be coprime, with
`0 < r ≤ d`. Some abelian variety over `K` of dimension `g` has good reduction at the primes that do
not divide `16 (r d (r + d))²`, and stable Faltings height at least
`(g / 2) (log r - log (48 π))`. The proof takes the `g`-th power of the Frey curve
`y² = x (x - r) (x + d)`. -/
theorem exists_abelianVariety_log_le_stableFaltingsHeight (g : ℕ) {r d : ℕ}
    (coprime : r.Coprime d) (hr : 0 < r) (le : r ≤ d) :
    ∃ A : AbelianVariety K, A.dim = g ∧
      (∀ w, ((2 ^ 4 * (r * d * (r + d)) ^ 2 : ℤ) : 𝓞 K) ∉ w.asIdeal → A.HasGoodReductionAt w) ∧
      g / 2 * (log r - log (48 * π)) ≤ A.stableFaltingsHeight := by
  -- Let `A` be the `g`-th power of the curve `W` with the roots `e`.
  let W : Projective ℤ := ⟨0, d - r, 0, -(r * d), 0⟩
  have : W.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have Δ_eq : W.Δ = 2 ^ 4 * (r * d * (r + d)) ^ 2 := by
    rw [Δ_of_isCharNeTwoNF]
    simp [W]
    ring
  have Δ_ne : W.Δ ≠ 0 := Δ_eq.trans_ne (by simp; omega)
  obtain ⟨A, x, y, basis, equation, top, good⟩ := exists_abelianVariety K Δ_ne g
  obtain rfl : A.dim = g := A.dim_eq_of_isTranscendenceBasis basis
  let e : Fin 3 → ℤ := ![0, r, -d]
  have apart : Pairwise fun j k ↦ r ≤ |e j - e k| := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [e, le_abs] <;> omega
  have sq_eq (i) : y i ^ 2 = ∏ k, (x i - e k) := by
    have := equation i
    simp [Affine.equation_iff, W, e, Fin.prod_univ_three] at this ⊢
    linear_combination this
  -- Take the form `m = ∏ dxᵢ / yᵢ`.
  have hy (i) : y i ≠ 0 := ne_zero_of_transcendental (equation i) (basis.1.transcendental i)
  obtain ⟨m, coeff_eq, coord_eq⟩ := basis.exists_topFormModel_coeff_eq_coord_eq (φ := ∏ i, (y i)⁻¹)
    (by simp [Finset.prod_eq_zero_iff, hy])
  -- The distance of the roots bounds its squared norm by `B`.
  let B := (48 * π / r) ^ A.dim
  have sqNorm_le (σ : K →+* ℂ) : m.archSqNorm σ ≤ .ofReal B := by
    let := σ.toAlgebra
    exact archSqNorm_le sq_eq top coeff_eq coord_eq (by positivity) fun j k ne ↦ mod_cast apart ne
  have regular : m.Regular := A.regular_iff_formPairing_const.2 <|
    A.formPairing_const_of_archSqNorm_lt_top
      ((sqNorm_le (Classical.arbitrary _)).trans_lt ENNReal.ofReal_lt_top)
  -- Take logarithms.
  refine ⟨A, rfl, Δ_eq ▸ good, ?_⟩
  calc A.dim / 2 * (log r - log (48 * π)) = -(log B / 2) := by
        rw [log_pow, log_div (by positivity) (by positivity)]
        ring
    _ ≤ archHeight m := neg_log_le_archHeight regular sqNorm_le
    _ ≤ A.stableFaltingsHeight := archHeight_le_stableFaltingsHeight
        (by simpa [e] using coprime.isCoprime) sq_eq coeff_eq coord_eq regular

end Frey

/-! ### The slope -/

/-- **The factor `g / 2` in the height conjecture is sharp.** Let `K` be a number field, `g > 0`,
`s < g / 2` and `C` real. Some abelian variety over `K` of dimension `g`, with good reduction
outside a finite set `S` of primes, has a stable Faltings height above
`s (∑_{w ∈ S} log N w + log |D_K|) / [K : ℚ] + C`. -/
theorem AbelianVariety.exists_lt_stableFaltingsHeight
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] {g : ℕ} {s : ℝ} (C : ℝ)
    (hg : 0 < g) (hs : s < g / 2) :
    ∃ (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))), A.dim = g ∧
      (∀ w ∉ S, A.HasGoodReductionAt w) ∧
      s * ((∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K) + C <
        A.stableFaltingsHeight := by
  -- Take `r = 2 ^ (k + 1)` and `r < d = 3 ^ (n + 1) ≤ 3 r` in the last theorem. The bad primes
  -- divide `6 (r + d) ≤ 24 r`. So the height grows like `(g / 2) log r`, and the bound with slope
  -- `s` at most like `s' log r`, where `s' = max s 0`.
  -- Choose `k` so large that the gap between the slopes outweighs the constants.
  set δ := log |(discr K : ℝ)| / finrank ℚ K
  let s' := max s 0
  have gap_pos : 0 < (g / 2 - s') * log 2 :=
    mul_pos (sub_pos.2 (max_lt hs (by positivity))) (by positivity)
  obtain ⟨k, large⟩ := exists_lt_nsmul gap_pos (s' * (log 24 + δ) + C + g / 2 * log (48 * π))
  rw [nsmul_eq_mul] at large
  let r := 2 ^ (k + 1)
  obtain ⟨n, pow_le, lt_pow⟩ := exists_nat_pow_near (x := r) (y := 3) Nat.one_le_two_pow (by simp)
  let d := 3 ^ (n + 1)
  have coprime : r.Coprime d := .pow _ _ (by decide)
  obtain ⟨A, rfl, good, le_height⟩ :=
    Frey.exists_abelianVariety_log_le_stableFaltingsHeight K g coprime (by positivity) lt_pow.le
  -- Let `S` be the primes above `N`. They contain the primes of bad reduction.
  let N := 2 * (r + d) * 3
  have ne : N ≠ 0 := by positivity
  obtain ⟨S, mem_iff : ∀ w, w ∈ S ↔ w.p ∣ N⟩ :=
    (finite_setOf_p_dvd (K := K) ne).exists_finset
  replace good (w) (hw : w ∉ S) : A.HasGoodReductionAt w := good w <| by
    rw [mem_iff, ← w.natCast_mem_iff] at hw
    simp_all [-Int.reducePow, N, r, d, w.isPrime.mul_mem_iff_mem_or_mem, w.isPrime.pow_mem_iff_mem]
  refine ⟨A, S, rfl, good, ?_⟩
  -- The conductor and the discriminant contribute at most `log r` and a constant.
  set size := (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K
  have size_nonneg : 0 ≤ size := by positivity [log_abs_discr_nonneg K]
  have size_le : size ≤ log 24 + log r + δ :=
    calc size = truncatedCount (K := K) S + δ := by
          rw [truncatedCount_coe]
          exact add_div ..
      _ ≤ log N + δ := by grw [truncatedCount_le_log_of_p_dvd ne fun w ↦ (mem_iff w).1]
      _ ≤ log (24 * r) + δ := by
        gcongr
        exact mod_cast (by omega : N ≤ 24 * r)
      _ = _ := by rw [log_mul (by simp) (by positivity)]
  have log_eq : log r = (k + 1) * log 2 := by simp [r]
  calc s * size + C ≤ s' * (log 24 + log r + δ) + C := by
        gcongr ?_ * ?_ + C
        exact le_max_left s 0
    _ < A.dim / 2 * (log r - log (48 * π)) := by
        rw [log_eq]
        linarith only [large, gap_pos]
    _ ≤ A.stableFaltingsHeight := le_height
