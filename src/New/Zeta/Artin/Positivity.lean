import Lib.Representation.NaturalMultiplicity
import New.Zeta.RiemannHypothesis.Main

/-!
# No poles on the critical line for positive definite functions

This folder ends the step *Castelnuovo–Severi for primes*. It shows that Artin L-functions have no
pole except at `1` (`New.Zeta.Artin.Holomorphy`, the main theorem), and that two quotients of
Dedekind zeta functions are entire (`New.Zeta.Artin.Dedekind`). All are L-functions of class
functions with natural multiplicities. The Riemann hypothesis for Dedekind zeta functions excludes
poles of their completions off the critical line. This file, to be read first, excludes those on it.

Let `L ∋ √-1` be a Galois number field with group `G`, and `W` a class function in
`meromorphicSubgroup` with the mean `r`, whose means against all characters are natural numbers
(`HasNatMultiplicities`). Then `(s - 1) ^ r L(s, W)` is entire
(`exists_differentiable_eq_of_hasNatMultiplicities`). Such a `W` is positive definite. Suppose that
`ρ` is a pole on the line, and write `e σ u` for the prime error of `σ` at `u`. Then the mean over
`σ` of `re (W σ e^((1 / 2 - ρ) u)) * e σ u` has a positive mean value in `u`. Add a large multiple
of the plain mean of the `e σ u`, which belongs to Riemann's `ζ` and has the mean value zero as
`ζ(1 / 2) ≠ 0`. As `W` is positive definite, the Castelnuovo–Severi inequality gives
`∑_{j < i < N} y i y j v((i - j) x) ≤ C ∑ (y i)² ((i + 1) x + log N)` for the sum `v`, all large `x`
and all `y i > 0`. Average this over the steps from `x / 2` to `x` for a large `x`, which replaces
`v` by about its mean value, and take `y i = 1 / (i + 1)`: the left side grows like `(log N)²`, the
right side only like `log N`.

## Glossary

* *positive definite* (`IsPosDefFun W`): the matrix `W (σ τ⁻¹)` is positive semidefinite. Characters
  are examples.
* `frobeniusVonMangoldt L σ k`, for a prime power `k`: the sum of `log N𝔭` over the primes `𝔭` of
  `L` that divide `k` and modulo which `σ` acts as `y ↦ y ^ k`.
* `L(s, W)` (`artinLSeries L W`): the function for which the `k`-th coefficient of `-L'/L` is the
  mean over `σ` of `W σ * frobeniusVonMangoldt L σ k`. It turns sums of functions `W` into products,
  and for a character it is Artin's L-function.
* `meromorphicSubgroup`: the additive group of the functions `W` whose completed L-function
  (`completedArtinLSeries`) is meromorphic, with zeros and poles among the zeros of completed
  Dedekind zeta functions.
* *prime error* of `σ` at `u` (`primeError L Q q σ u`): the normalised error term
  `(∑ Λ k * g (k / e^u) - κ (e^u + 1)) / e^(u/2)`. Here `Λ` is `frobeniusVonMangoldt L σ` without
  the powers of the primes up to `Q` (`roughPart Q`), `g = autocorrelation q` is a bump that
  vanishes beyond `2 q`, and `κ` is its integral.
* *Castelnuovo–Severi inequality* (`exists_castelnuovoSeveri`): it bounds a
  quadratic form in the prime errors from above. The form used here is the *ladder bound*
  (`HasLadderBound`), written out below at the start of the section on twisting.
* *mean value* in `u`, or *smooth mean* (`HasSmoothMean w c`): the means of `x ↦ w (T x)` for smooth
  densities with compact support in `(0, ∞)` tend to `c` as `T → ∞`.
-/

open Complex Filter Finset LSeries Mellin NumberField ExplicitFormula
open scoped BigOperators ComplexConjugate ComplexOrder

section Sheets

variable {G : Type} [Group G] [Fintype G]

/-! ### Twisting the inequality by a positive definite function

Write `e σ u` for the prime error of `σ` at `u`. The Castelnuovo–Severi inequality gives the
ladder bound (`exists_hasLadderBound`)

`∑_{j < i < N} y i y j e (τ j (τ i)⁻¹) ((i - j) x) ≤ C ∑ (y i)² ((i + 1) x + log N)`

for all `x ≥ log (2 q)`, all `τ i ∈ G` (the *sheets*) and all `y i > 0` (the *amplitudes*). To
detect a pole `ρ` of `L(s, W)`, one wants to weight `e σ u` by `re (W σ e^((1 / 2 - ρ) u))`. As `W`
is positive definite, this weight is a sum of products of bounded real factors, which can be put
into the amplitudes. But amplitudes must be positive. Shifting the factors to positive functions
`m ν` adds a constant `D` to the weight (`HasLadderBound.exists_add_re_mul`):

`∑_ν m ν τ s * m ν σ t = D + re (W (σ τ⁻¹) e^((1 / 2 - ρ) (s - t)))`.

Add the inequalities for the amplitudes `y i * m ν (τ i) (i x)` over `ν`. This gives the ladder
bound for the weighted `e σ u`, as the squares of the `m ν τ s` add up to the value of the weight at
`σ = 1`, `u = 0`. In its mean over `σ` the constant `D` multiplies the plain mean of
the `e σ u`, which is the prime error for Riemann's `ζ`.
-/

omit [Fintype G] in
/-- **The twisted ladder bound.** Let `e` have the ladder bound, the inequality written out above.
Let the weight `w` on `G × ℝ` be a sum of products of positive functions,
`w (σ τ⁻¹) (s - t) = ∑_ν m ν τ s * m ν σ t`, where `ν` runs over a finite type `ω`; the next theorem
supplies such a `w`. Then the product `w σ u * e σ u` has the ladder bound too. -/
theorem ExplicitFormula.HasLadderBound.mul {x₀ : ℝ} {e w : G → ℝ → ℝ} (h : HasLadderBound x₀ e)
    {ω : Type} [Fintype ω] {m : ω → G → ℝ → ℝ} (hm : ∀ ν τ u, 0 < m ν τ u)
    (sum_eq : ∀ σ τ s t, ∑ ν, m ν τ s * m ν σ t = w (σ * τ⁻¹) (s - t)) :
    HasLadderBound x₀ fun σ u => w σ u * e σ u := by
  -- Add over `ν` the bounds for the amplitudes `y i * m ν (τ i) (i x)`. On the right the squares of
  -- the factors add up to `w 1 0`.
  obtain ⟨C, hC, form_le⟩ := h
  have diagonal (τ s) : ∑ ν, m ν τ s ^ 2 = w 1 0 := by simpa [sq] using sum_eq τ τ s s
  have nonneg : 0 ≤ w 1 0 := diagonal 1 0 ▸ sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨C * w 1 0, by positivity, fun x le_x N τ y pos => ?_⟩
  let rate (i : Fin N) := (i + 1) * x + Real.log N
  calc _ = ∑ ν, ∑ j, ∑ i > j, y i * m ν (τ i) (i * x) * (y j * m ν (τ j) (j * x)) *
        e (τ j * (τ i)⁻¹) ((i - j) * x) := by
        simp only [sum_comm (s := (univ : Finset ω)), mul_mul_mul_comm _ (m _ _ _), ← mul_sum,
          ← sum_mul, sum_eq, ← sub_mul, mul_assoc _ (w _ _)]
    _ ≤ ∑ ν, C * ∑ i, (y i * m ν (τ i) (i * x)) ^ 2 * rate i :=
        sum_le_sum fun ν _ => form_le x le_x τ fun i => mul_pos (pos i) (hm ..)
    _ = C * ∑ i, y i ^ 2 * w 1 0 * rate i := by
        rw [← mul_sum, sum_comm]
        simp only [mul_pow, ← sum_mul, ← mul_sum, diagonal]
    _ = C * w 1 0 * ∑ i, y i ^ 2 * rate i := by
        simp only [mul_right_comm _ (w 1 0), ← sum_mul]
        ring

/-- **The ladder bound twisted by a positive definite function.** Let `e` have the ladder bound, let
`W` be positive definite and `a` purely imaginary. For some constant `D` the product of
`D + re (W σ exp (a u))` and `e σ u` has the ladder bound too. -/
theorem ExplicitFormula.HasLadderBound.exists_add_re_mul {x₀ : ℝ} {e : G → ℝ → ℝ}
    (h : HasLadderBound x₀ e) {W : G → ℂ} (hW : IsPosDefFun W) {a : ℂ} (ha : a.re = 0) :
    ∃ D : ℝ, HasLadderBound x₀ fun σ u => (D + (W σ * exp (a * u)).re) * e σ u := by
  -- Write `W (σ τ⁻¹) = 2 ∑ ψ k σ * conj (ψ k τ)`. Multiply each `conj (ψ k)` by a phase of modulus
  -- one and by the four powers of `i`, take real parts and add a constant `B`. This gives positive
  -- factors `m`, whose products add up to the weight.
  obtain ⟨n, ψ, sum_eq⟩ :=
    Matrix.posSemidef_iff_eq_sum_vecMulVec.1 (hW.smul (by positivity : (0 : ℂ) ≤ 2⁻¹))
  have eq (σ τ) : W (σ * τ⁻¹) = (2 : ℝ) * ∑ k, ψ k σ * conj (ψ k τ) := by
    simpa [Matrix.sum_apply, inv_mul_eq_iff_eq_mul₀] using! congrFun₂ sum_eq σ τ
  have unit (u : ℝ) : ‖exp (a * u)‖ = 1 := by simp [norm_exp, ha]
  let B := ‖ψ‖ + 1
  let z (k τ) (u : ℝ) := conj (ψ k τ) * exp (a * u)
  let m (ν : Fin n × Fin 4) (τ u) := B + (I ^ ν.2.val * z ν.1 τ u).re
  have pos (ν τ u) : 0 < m ν τ u := by
    have small : |(I ^ ν.2.val * z ν.1 τ u).re| ≤ ‖ψ‖ := by
      grw [abs_re_le_norm, norm_mul, norm_mul, norm_conj, norm_le_pi_norm (ψ _), norm_le_pi_norm ψ]
      simp [unit]
    linarith [(abs_le.1 small).1]
  refine ⟨n * (4 * B ^ 2), h.mul pos fun σ τ s t => ?_⟩
  -- In the sum over the powers of `i` the linear terms cancel. The product of the two phases
  -- depends on `s - t` only.
  have rotations (z w : ℂ) : ∑ ν : Fin 4, (B + (I ^ ν.val * z).re) * (B + (I ^ ν.val * w).re) =
      4 * B ^ 2 + 2 * (z * conj w).re := by
    simp [Fin.sum_univ_four, -map_pow]
    ring
  let phase := exp (a * (s - t : ℝ))
  have product (k) : z k τ s * conj (z k σ t) = ψ k σ * conj (ψ k τ) * phase := by
    simp [z, phase, ← inv_eq_conj (unit _), mul_sub, exp_sub, field]
  calc _ = ∑ k, (4 * B ^ 2 + 2 * (ψ k σ * conj (ψ k τ) * phase).re) := by
        simp only [m, Fintype.sum_prod_type, rotations, product]
    _ = n * (4 * B ^ 2) + (W (σ * τ⁻¹) * phase).re := by
        rw [eq, mul_assoc, re_ofReal_mul, sum_mul, re_sum, mul_sum, sum_add_distrib]
        simp

/-- **The ladder bound averaged over the sheets.** If `e` has the ladder bound, then so has the mean
of `e σ u` over `σ`, a function of `u` alone. -/
theorem ExplicitFormula.HasLadderBound.expect {x₀ : ℝ} {e : G → ℝ → ℝ} (h : HasLadderBound x₀ e) :
    HasLadderBound x₀ fun (_ : Unit) u => 𝔼 σ, e σ u := by
  -- Average the bound over independent uniform `τ i`. For `i ≠ j` the quotient `τ j (τ i)⁻¹` is
  -- uniform, as a translation of `τ j` translates it.
  refine h.imp fun C => .imp_right fun sum_le x le_x N _ y pos => ?_
  have uniform {i j : Fin N} (ne : i ≠ j) (f : G → ℝ) :
      𝔼 τ : Fin N → G, f (τ j * (τ i)⁻¹) = 𝔼 σ, f σ :=
    Fintype.expect_comp_of_exists_perm (fun τ : Fin N → G => τ j * (τ i)⁻¹)
      (fun σ => ⟨.mulLeft (Pi.mulSingle j σ), by simp [ne, mul_assoc]⟩) f
  calc _ = 𝔼 τ : Fin N → G, ∑ j, ∑ i > j, y i * y j * e (τ j * (τ i)⁻¹) ((i - j) * x) := by
        simp only [expect_sum_comm, ← mul_expect]
        congr! 3 with j _ i lt
        exact (uniform (mem_Ioi.1 lt).ne' (e · _)).symm
    _ ≤ _ := expect_le univ_nonempty fun τ _ => sum_le x le_x τ pos

end Sheets

/-! ### Mean values under the ladder bound -/

open Real in
/-- Let `m : ℝ → ℝ` have the ladder bound: for some `C` and all `x ≥ x₀`, `N` and `y i > 0` the sum
of `y i * y j * m ((i - j) x)` over `j < i < N` is at most `C ∑ (y i)² ((i + 1) x + log N)`. Then
`m` has no positive limit at infinity. -/
theorem ExplicitFormula.HasLadderBound.nonpos_of_tendsto {m : ℝ → ℝ} {c x₀ : ℝ}
    (h : HasLadderBound x₀ fun _ : Unit => m) (limit : Tendsto m atTop (nhds c)) : c ≤ 0 := by
  -- Otherwise `m ≥ b > 0` from a large step `x` on. Take `y i = 1 / (i + 1)` with a large sum `H`.
  refine le_of_forall_lt_imp_le_of_dense fun b lt => le_of_not_gt fun b_pos => ?_
  obtain ⟨x, x_nonneg, le_x, large⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop x₀).and
    (eventually_forall_ge_atTop.2 (limit.eventually_const_le lt)))).exists
  obtain ⟨C, hC, sum_le⟩ := h
  let B := C * (x + 2) / b
  obtain ⟨N, large_N⟩ :=
    (tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop (2 * B + 2)).exists
  let y (i : Fin N) : ℝ := (i + 1)⁻¹
  let H := ∑ i, y i
  have le_H : 2 * B + 2 ≤ H := by simpa [sum_range] using large_N
  have log_le : Real.log N ≤ H := by
    simpa [harmonic, sum_range] using log_le_harmonic_floor N N.cast_nonneg
  have squares : ∑ i, y i ^ 2 ≤ 2 := by
    simpa [y, ← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range, sum_range, add_comm] using
      sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have term (i) : y i ^ 2 * ((i + 1) * x + Real.log N) = y i * x + y i ^ 2 * Real.log N := by
    field [y]
  -- By the ladder bound the products `y i * y j` with `j < i` add up to `O(H)`.
  have pairs : ∑ j, ∑ i > j, y i * y j ≤ B * H := by
    refine le_of_mul_le_mul_right ?_ b_pos
    calc _ ≤ ∑ j, ∑ i > j, y i * y j * m ((i - j) * x) := by
          simp only [sum_mul]
          gcongr with j _ i lt
          exact large _
            (le_mul_of_one_le_left x_nonneg (le_sub_iff_add_le'.2 (mod_cast mem_Ioi.1 lt)))
      _ ≤ C * (H * x + (∑ i, y i ^ 2) * Real.log N) := by
          simpa only [term, sum_add_distrib, ← sum_mul] using
            sum_le x le_x 1 (y := y) fun i => by positivity
      _ ≤ C * (H * x + 2 * H) := by grw [squares, log_le]
      _ = B * H * b := by field [B]
  -- But twice their sum is `H²` without the diagonal. So `H² ≤ 2 B H + 2`, and `H` is too large.
  have square : H ^ 2 = 2 * ∑ j, ∑ i > j, y i * y j + ∑ i, y i ^ 2 :=
    calc _ = ∑ j, ∑ i ∈ {j}ᶜ, y i * y j + ∑ i, y i ^ 2 := by
          simp [H, compl_eq_univ_sdiff, sq, sum_mul_sum, sum_comm (f := (y · * y ·))]
      _ = _ := by
          simp [← sum_sum_Ioi_add_eq_sum_sum_off_diag, mul_comm (y _) (y _), sum_add_distrib,
            two_mul]
  nlinarith [square, pairs, squares, le_H, show 0 ≤ B by positivity]

open MeasureTheory in
/-- **A function with the ladder bound has no positive mean value.** Let `w : ℝ → ℝ` have the ladder
bound: for some `C` and all `x ≥ x₀`, `N` and `y i > 0` the sum of `y i * y j * w ((i - j) x)` over
`j < i < N` is at most `C ∑ (y i)² ((i + 1) x + log N)`. If `w` has the smooth mean `c`, that is,
its dilates `u ↦ w (T u)` tend to `c` as distributions on `(0, ∞)`, then `c ≤ 0`. -/
theorem ExplicitFormula.HasLadderBound.nonpos_of_hasSmoothMean {w : ℝ → ℝ} {c x₀ : ℝ}
    (h : HasLadderBound x₀ fun _ : Unit => w) (mean : HasSmoothMean w c) : c ≤ 0 := by
  -- Take a smooth density `p` on `(1 / 2, 1)`. The integral of `p z * w (u z)` tends to `c` as
  -- `u → ∞`, so it is enough to see that it has the ladder bound.
  let bump : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let p := bump.normed volume
  have support {z} (ne : p z ≠ 0) : z ∈ Set.Ioo (1 / 2) 1 := by
    convert bump.support_normed_eq.subset ne
    norm_num [Real.ball_eq_Ioo]
  have inside : tsupport p ⊆ Set.Ioi 0 := by
    norm_num [p, bump.tsupport_normed_eq, bump, Real.closedBall_eq_Icc, Set.Icc_subset_Ioi_iff]
  obtain ⟨integrable, limit⟩ :=
    mean ⟨p, bump.contDiff_normed, bump.hasCompactSupport_normed, inside⟩
  rw [TestFunction.coe_mk, bump.integral_normed, one_smul] at limit
  obtain ⟨C, hC, sum_le⟩ := h
  refine nonpos_of_tendsto (x₀ := 2 * max x₀ 1) ⟨C, hC, fun x hx N _ y pos => ?_⟩ limit
  -- The steps `x z` lie between `x / 2 ≥ x₀` and `x`, so their ladder bounds are at most `B`.
  have x_pos : 0 < x := by linarith [le_max_right x₀ 1]
  set B := C * ∑ i, y i ^ 2 * ((i + 1) * x + Real.log N)
  let f (i j : Fin N) (z : ℝ) := y i * y j * p z • w ((i - j) * x * z)
  have bound (z) : ∑ j, ∑ i > j, f i j z ≤ p z * B := by
    obtain zero | ne := eq_or_ne (p z) 0
    · simp [f, zero]
    obtain ⟨half_lt, lt_one⟩ := support ne
    have large : x₀ ≤ x * z := by nlinarith [le_max_left x₀ 1]
    have le : ∑ j, ∑ i > j, y i * y j * w ((i - j) * (x * z)) ≤ B := by
      grw [sum_le _ large 1 pos, lt_one, mul_one]
    simpa [f, mul_sum, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left le (bump.nonneg_normed z)
  -- Integrate over `z`.
  have term (j i) (lt : i ∈ Ioi j) : Integrable (f i j) :=
    (integrable _ (mul_pos (sub_pos.2 (mod_cast mem_Ioi.1 lt)) x_pos)).const_mul _
  have row (j) : Integrable (∑ i > j, f i j ·) := integrable_finsetSum _ (term j)
  calc _ = ∫ z, ∑ j, ∑ i > j, f i j z := by
        simp only [integral_finsetSum _ fun j _ => row j, integral_finsetSum _ (term _)]
        simp only [f, integral_const_mul]
    _ ≤ ∫ z, p z * B := integral_mono (integrable_finsetSum _ fun j _ => row j)
        (bump.integrable_normed.mul_const B) bound
    _ = B := by rw [integral_mul_const, bump.integral_normed, one_mul]

/-! ### The Gamma factor -/

open Representation in
/-- Let a finite group act on `L`, and let `W` have natural multiplicities and the mean `r`. Then
`(s - 1) ^ r L(s, W)` is the completed L-function times an entire function without zeros in
`re s > 0`. -/
theorem HasNatMultiplicities.exists_completedArtinLSeries_mul_eq (L : Type) [Field L]
    [NumberField L] {G : Type} [Group G] [Fintype G] [MulSemiringAction G L] {W : G → ℂ}
    (hW : HasNatMultiplicities W) {r : ℕ} (mean : 𝔼 σ, W σ = r) :
    ∃ γ, Differentiable ℂ γ ∧ (∀ s : ℂ, 0 < s.re → γ s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → completedArtinLSeries L W s * γ s = (s - 1) ^ r * artinLSeries L W s := by
  -- Embeddings map onto infinite places, and these onto a point. So the multiplicities satisfy
  -- `a = r + c` and `d = a + b` with `b`, `c` natural.
  classical
  obtain ⟨w⟩ : Nonempty (InfinitePlace L) := inferInstance
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (ofMulAction ℂ G (InfinitePlace L)).multiplicity W = r + c := by
    simpa [Representation.multiplicity, character_ofMulAction (X := Unit), mean] using
      hW.exists_multiplicity_eq_add (f := fun _ : InfinitePlace L => ()) (fun _ => ⟨w, rfl⟩)
        fun _ _ => rfl
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (ofMulAction ℂ G (L →+* ℂ)).multiplicity W =
      (ofMulAction ℂ G (InfinitePlace L)).multiplicity W + b :=
    hW.exists_multiplicity_eq_add (fun w => ⟨_, w.mk_embedding⟩) fun _ _ => rfl
  -- Hence the inverse `γ` of `s ^ r` times the Gamma factor is entire.
  obtain ⟨γ, entire, inverse⟩ := exists_differentiable_Gammaℝ_pow_mul_eq_one r c b
  refine ⟨γ, entire, fun s pos => right_ne_zero_of_mul_eq_one (inverse s pos), fun s hs => ?_⟩
  simp only [completedArtinLSeries, mean, hb, add_sub_cancel_left]
  simp only [hc, ← Nat.cast_add, cpow_natCast, mul_pow]
  linear_combination (s - 1) ^ r * artinLSeries L W s * inverse s (one_pos.trans hs)

/-! ### The criterion

The field `L` contains `√-1`, as `exists_castelnuovoSeveri` requires.
-/

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fact (IsSquare (-1 : L))]
  {W : Gal(L/ℚ) → ℂ}

/-- **No poles on the critical line.** Let `W` be positive definite with the mean `r ∈ ℕ`. A
meromorphic continuation `f` of `(s - 1) ^ r L(s, W)` (`ContinuesArtinLSeries`) has no pole at a
point `ρ` with `re ρ = 1 / 2`. -/
theorem NumberField.order_nonneg_of_isPosDefFun_of_re_eq_half (hW : IsPosDefFun W) {f : ℂ → ℂ}
    (hf : ContinuesArtinLSeries L W f) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    0 ≤ meromorphicOrderAt f ρ := by
  -- Let `n` be the order, and in this proof let `κ` be the Mellin transform of the bump. A weighted
  -- mean of the prime errors has the smooth mean `-re (κ ρ) * n`, with `re (κ ρ) > 0`. By the
  -- Castelnuovo–Severi inequality this smooth mean is at most zero.
  refine WithTop.coe_le_iff.2 fun n order => ?_
  obtain ⟨q, hq, Q, hQ, h⟩ := exists_hasLadderBound L
  -- Weight the prime errors by a constant `D` plus `W` times the phase. This keeps the ladder
  -- bound.
  obtain ⟨D, twisted⟩ := h.exists_add_re_mul hW (a := 1 / 2 - ρ) (by simp [hρ])
  -- The prime errors are at most `C u`, so the order `n` gives the smooth mean of the part of the
  -- weight with `W` (`HasOneSidedPrimeBound.hasSmoothMean`). The constant `D` multiplies the plain
  -- mean of the prime errors, which belongs to Riemann's `ζ` at `1 / 2`, where the order is zero.
  have bound : HasOneSidedPrimeBound L Q q := h.hasOneSidedPrimeBound hq hQ
  let κ := mellin (ofReal ∘ autocorrelation q)
  have no_zero : meromorphicOrderAt (entireZeta ℚ) (1 / 2) = (0 : ℤ) :=
    (differentiable_entireZeta ℚ).meromorphicOrderAt_eq_zero_iff.2
      (entireZeta_rat_ne_zero_of_mem_closedBall (by simp))
  have zeta : HasSmoothMean (fun u => 𝔼 σ, primeError L Q q σ u) 0 := by
    simpa using
      bound.hasSmoothMean (.entireZeta ℚ (by simp) (artinLSeries_one ℚ L)) no_zero (by simp)
  have scaled : HasSmoothMean (fun u => D * 𝔼 σ, primeError L Q q σ u) 0 := by
    simpa using zeta.map (ContinuousLinearMap.mul ℝ ℝ D)
  let w (σ) (u : ℝ) := D + (W σ * exp ((1 / 2 - ρ) * u)).re
  have total : HasSmoothMean (fun u => 𝔼 σ, w σ u * primeError L Q q σ u) (-(κ ρ).re * n) := by
    simpa only [w, add_mul, expect_add_distrib, mul_expect, zero_add] using
      scaled.add (bound.hasSmoothMean hf order hρ)
  have nonpos : -(κ ρ).re * n ≤ 0 := twisted.expect.nonpos_of_hasSmoothMean total
  -- On the line `κ` is positive: it is the squared modulus of a function without zeros there.
  exact_mod_cast nonneg_of_mul_nonpos_right nonpos
    (neg_neg_of_pos (re_mellin_autocorrelation_pos hq hρ))

/-- **Criterion for holomorphy.** Let `W` be a class function with the mean `r` whose means against
all characters are natural numbers (`HasNatMultiplicities`). Let it lie in `meromorphicSubgroup`:
its completed L-function is meromorphic, with zeros and poles among the zeros of completed Dedekind
zeta functions. Then `(s - 1) ^ r L(s, W)` extends from `re s > 1` to an entire function, whose
zeros with `re s > 0` have `re s = 1 / 2`. -/
theorem NumberField.exists_differentiable_eq_of_hasNatMultiplicities {r : ℕ} (mean : 𝔼 σ, W σ = r)
    (mem : W ∈ meromorphicSubgroup L Gal(L/ℚ)) (hW : HasNatMultiplicities W) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ s : ℂ, 0 < s.re → h s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → h s = (s - 1) ^ r * artinLSeries L W s := by
  -- By the Riemann hypothesis the completed L-function `f` has no zero or pole off the line.
  obtain ⟨f, hf, unit, eq⟩ := mem
  replace unit (ρ : ℂ) (off : ρ.re ≠ 1 / 2) : AnalyticAt ℂ f ρ ∧ f ρ ≠ 0 :=
    unit ρ fun ⟨F, _, _, zero⟩ => off (riemannHypothesis F ρ zero)
  -- Remove the Gamma factor.
  obtain ⟨γ, entire, ne_zero, product⟩ := hW.exists_completedArtinLSeries_mul_eq L mean
  have continues (s : ℂ) (hs : 1 < s.re) : (f * γ) s = (s - 1) ^ r * artinLSeries L W s := by
    rw [Pi.mul_apply, eq s hs, product s hs]
  -- The continuation `f γ` is analytic off the line. It has no pole on it, as `W` is positive
  -- definite.
  have meromorphic : Meromorphic (f * γ) := hf.mul entire.meromorphic
  have regular (ρ : ℂ) (off : ρ.re ≠ 1 / 2) : AnalyticAt ℂ (f * γ) ρ :=
    (unit ρ off).1.mul (entire.analyticAt ρ)
  have no_pole (ρ : ℂ) : 0 ≤ meromorphicOrderAt (f * γ) ρ := by
    by_cases critical : ρ.re = 1 / 2
    · exact order_nonneg_of_isPosDefFun_of_re_eq_half hW.isPosDefFun
        ⟨meromorphic, r, mean, continues⟩ critical
    · exact (regular ρ critical).meromorphicOrderAt_nonneg
  obtain ⟨h, differentiable, same⟩ := meromorphic.exists_differentiable no_pole
  refine ⟨h, differentiable, fun s pos => not_imp_not.1 fun off => ?_,
    fun s hs => (same s (regular s (by linarith))).trans (continues s hs)⟩
  rw [same s (regular s off)]
  exact mul_ne_zero (unit s off).2 (ne_zero s pos)
