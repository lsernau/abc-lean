import New.WittVanishing.Main
import New.Vojta.TangentVectors.Extrapolation
import New.Vojta.TangentVectors.ChartAtPlace

/-!
# Successive minima: short tangent vectors or a relation

This file is the core of the short tangent theorem (`Main`). It checks the hypothesis of the Witt
vanishing theorem for the tangent atlas (`HasLargeMultipliers`); the theorem itself is called in
`Hypersurface`, for this atlas with one more family of charts. Let `x ∈ F ^ ι` be a point over a
number field with `f(x) = 0` and height well below a large number `W` (`IsZeroOfBoundedHeight`). In
`Main`, the `f i` are relations of `x` that cut out its tangent space. A vector `δ` is tangent if
`df(δ) = 0`. Let `q` be the modulus of `Congruence`. Take the successive minima `t` (log lengths) of
the box of tangent vectors at `z = (0, x)` (`Box`), let `T` be the sum of the `j` least, `j ≤ #ι`,
and `ℓ` a small share of `W`. The two main results:

* `exists_basis_or_hasShortFamily` (last): if `T < ℓ`, these minima give `j` independent
  short tangent vectors; else the basis has large minima (`LargeMinimaBasis`).
* `LargeMinimaBasis.hasBoundedHeightRelation`: with large minima any `j` coordinates of `x` lie on a
  hypersurface of low height (items 2 and 3 of the outline in `Main`).

The mechanism of the second (the head of `Main` runs it for `N = 2`). Expand the auxiliary
polynomial, of degree `M` in each variable, along the basis. Its multipliers `λ` have mean `log |λ|`
at least about `M ∑ t`, by Minkowski's theorem. To eliminate the other `n = N - j` of the `N = 2 #ι`
variables the order `n M + 1` is enough, and the coefficients that matter up to this order have log
size at most `M ∑ t - M T + c` at infinity, `c` the `j`-th minimum (`coeffBound`). So the *surplus*
of `HasLargeMultipliers` is about `M T`. On each vanishing chain `Extrapolation` gives a polynomial
without poles, and `Hypersurface` draws the conclusion from both.

Example: `x = (a, 1 - a)`, `f = (x₁ + x₂ - 1, 0)`, `j = 1`, and `rad` the mean of `poleSize`, about
the log radical. The four minima add up to about the log covolume `4 log q - rad`
(`localLogCovolume`). The least, `T`, is that of a tangent vector `(0, 0, c, -c)`, about
`h(a) - rad` by the product formula. So either `h(a) ≲ rad + ℓ`, or `a` has a relation of
degree one, which bounds `h(a)` by a small share of `W`.
-/

open MvPolynomial NumberField WittVanishing Real Fintype Matrix Module Size

noncomputable section

namespace LogTangent

variable {F ι σ : Type} [Field F] [NumberField F] [Fintype ι]
  {P : ShortTangentParameters (ι ⊕ ι)}
  {f : ι → MvPolynomial ι (𝓞 F)} {x : ι → F}
  {Λ W ℓ : ℝ} {q : ℕ+} {j : ℕ}

local notation "z" => Sum.elim (0 : ι → F) x
local notation "N" => card (ι ⊕ ι)
local notation "r" => ShortTangentParameters.exponentBound P

/-! ### Bases whose shortest vectors are long -/

/-- **The key inequality.** Let `t` be the log lengths of a basis of `N` vectors. Let the `j` least
lengths, indexed by `S`, add up to `T ≥ ℓ > 0`, and each be at most `T + D`. Then there are bounds
`s.length a ≥ t a` whose `coeffBound`, the log size at infinity of the Taylor coefficients that the
proof needs, falls short of `M ∑ t a` by at least `M ℓ - (ℓ + D)`; here `M` is the degree of the
auxiliary polynomial. Raise the lengths in `S` to their maximum `c`. Then
`coeffBound = M ∑ (t a - c)⁺ + ((N - j) M + 1) c = M ∑_{a ∉ S} t a + c`, and the gap is
`M T - c`. -/
theorem exists_frameLengths {P : ShortTangentParameters ι} (ℓ_pos : 0 < ℓ) {t : ι → ℝ} {D : ℝ}
    {S : Finset ι} (card_S : S.card = j) (shortest : ∀ a ∈ S, ∀ a' ∉ S, t a ≤ t a')
    (long : ℓ ≤ ∑ a ∈ S, t a) (le_sum : ∀ a ∈ S, t a ≤ ∑ a ∈ S, t a + D) :
    ∃ s : FrameLengths P j, (∀ a, t a ≤ s.length a) ∧
      s.coeffBound + P.M * ℓ ≤ P.M * ∑ a, t a + (ℓ + D) := by
  -- The sum `T` is positive, so one of its terms is, and so is the cutoff `c`.
  classical
  set T := ∑ a ∈ S, t a
  have T_pos : 0 < T := ℓ_pos.trans_le long
  obtain ⟨b, b_mem, pos⟩ : ∃ b ∈ S, 0 < t b := Finset.exists_lt_of_sum_lt (by simpa using T_pos)
  obtain ⟨last, mem, le_c⟩ : ∃ last ∈ S, ∀ a ∈ S, t a ≤ t last := S.exists_max_image t ⟨b, b_mem⟩
  set c := t last
  have c_le : ∀ a ∉ S, c ≤ t a := shortest last mem
  have c_nonneg : 0 ≤ c := pos.le.trans (le_c b b_mem)
  refine ⟨{ cutoff := .mk c c_nonneg, excess a := (t a - c).toNNReal },
    fun a ↦ sub_le_iff_le_add'.1 (le_coe_toNNReal _), ?_⟩
  -- The lengths in `S` do not occur in `coeffBound`, and `c ≤ T + D`.
  have excess_eq : ∑ a, max (t a - c) 0 = ∑ a ∈ Sᶜ, (t a - c) := by
    rw [← Fintype.sum_ite_mem Sᶜ]
    exact Finset.sum_congr rfl fun a _ ↦ by grind [Finset.mem_compl]
  have gap := calc P.M * ℓ - (ℓ + D)
    _ = (P.M - 1) * ℓ - D := by ring
    _ ≤ (P.M - 1) * T - D := by
        gcongr
        exact sub_nonneg.2 (mod_cast P.M_pos)
    _ ≤ P.M * T - c := by linarith [le_sum last mem]
  rw [FrameLengths.coeffBound, ShortTangentParameters.targetOrder, ← card_S, ← S.card_compl]
  push_cast [coe_toNNReal', excess_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linear_combination gap + P.M * S.sum_add_sum_compl t

variable [DecidableEq ι]

variable (P f x Λ W ℓ j) in
/-- The case without short tangent vectors, at a zero `x` of `f` of bounded height. An integer `q`
defines the box of tangent vectors at `z = (0, x)` (`tangentBox`), and the `j` shortest vectors of
a basis from the box are so long that the key inequality `exists_frameLengths` holds. The bounds for
the lengths of the columns and the cutoff are those of `FrameLengths`. -/
structure LargeMinimaBasis extends IsZeroOfBoundedHeight P f x Λ W ℓ, FrameLengths P j where
  /-- The modulus of the box. -/
  q : ℕ+
  /-- Above `q` the coordinates are units or zero. -/
  coprime : ∀ l, IsPrimeTo (x l) q
  /-- The modulus is an `r`-th power, as the choice of charts asks (`exists_forall_isChartAt`). -/
  eq_pow : ∃ b, q = b ^ r
  /-- The logarithm of the modulus is of the order of `W`. -/
  log_mem : log q ∈ Set.Icc (2 * W) (4 * W)
  /-- The matrix whose columns are pairs `(a, δ)` of the box; the `δ` (`toRows₂`) are the basis. -/
  frame : Matrix (Unit ⊕ ι ⊕ ι) (ι ⊕ ι) F
  det_ne_zero : frame.toRows₂.det ≠ 0
  /-- Each column lies in the box at the primes, and obeys its bound for the length at infinity. -/
  isShort (k) : (tangentBox r q f x).IsShort (toFrameLengths.length k) (frame.col k)
  /-- The key inequality, with the log covolume of the box in place of the sum of the lengths. One
  `W` bounds the losses in `exists_frameLengths`, the other the error in Minkowski's theorem. -/
  coeffBound_le : toFrameLengths.coeffBound + P.M * ℓ ≤
    P.M * placeAverage (localLogCovolume r q z) + 2 * W

/-! ### The point of the atlas

The basis and a number `u ∈ Fˣ` give values in `F` to all variables of `tangentAtlas` (`point`). We
check the hypotheses of the Witt vanishing theorem at this point, for the `u` and the charts of
`exists_forall_isChartAt`: the heights are bounded, the functions of a chart that suits a place are
integral there (`abs_coord_le`), and the multipliers have the surplus `ℓ`
(`coeffBound_add_le_placeAverage`). -/

namespace LargeMinimaBasis

variable (Z : LargeMinimaBasis P f x Λ W ℓ j) {u : Fˣ} {w : Place F}
  {χ : MonomialChart (ι ⊕ ι) P.exponentBound}

/-- The mean over the places of the local size `localSize` of `z` and `q` is at most `2 log q + W`,
so at most `9 W`. -/
theorem placeAverage_le : placeAverage (localSize Z.q z) ≤ 9 * W := by
  have mean_le : placeAverage (localSize Z.q z) ≤ 2 * (log Z.q + ∑ l, absLogHeight₁ (x l)) :=
    (isEffectiveOfDegreeLE_torusLocalHeight _).placeAverage_le.trans_eq
      (by simp [absLogHeight₁_natCast])
  linarith [Z.log_mem.2, Z.height_le, Z.heightBound_pos]

/-- The log bound `coeffBound` for the Taylor coefficients at infinity is at most `9 M N W + 2 W`,
for the degree `M` of the auxiliary polynomial in `N` variables. For it exceeds `M` times the log
covolume of the box by at most `2 W` (`coeffBound_le`). -/
theorem coeffBound_le_mul_add : Z.coeffBound ≤ P.M * (N * (9 * W)) + 2 * W := by
  -- The local size bounds each of the `N` orders.
  have local_le (w) : localLogCovolume r Z.q z w ≤ N * localSize Z.q z w := by
    calc _ ≤ ∑ l, coordinateOrder Z.q z w l := sub_le_self _ poleSize_mem_Icc.1
      _ ≤ N • localSize Z.q z w :=
          Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ le_of_abs_le (abs_coordinateOrder_le l)
      _ = _ := nsmul_eq_mul ..
  calc _ ≤ P.M * placeAverage (localLogCovolume r Z.q z) + 2 * W :=
        Z.coeffBound_le.trans' (le_add_of_nonneg_right (by positivity [Z.length_pos]))
    _ ≤ _ := by grw [placeAverage_mono local_le, placeAverage_const_mul, Z.placeAverage_le]

/-- The values given to the variables of `tangentAtlas`: the point `z = (0, x)`, a number `u`
whose powers define the charts, the entries of the basis vectors `δ`, and as logarithmic derivatives
of `u` the numbers `a` that come with them. The last two values are the inverses of `u` and of the
determinant of the basis. -/
def point (u : Fˣ) : AtlasVariable (ι ⊕ ι) ⊕ InverseVariable → F
  | .inl (.point l) => z l
  | .inl .scale => u
  | .inl (.frame l k) => Z.frame (.inr l) k
  | .inl (.scaleLogDeriv k) => Z.frame (.inl ()) k
  | .inr .scale => u⁻¹.val
  | .inr .frame => Z.frame.toRows₂.det⁻¹

theorem coeffBound_nonneg : 0 ≤ Z.coeffBound := by
  unfold FrameLengths.coeffBound
  positivity

/-- The weight of a variable, zero or the length of a column, is at most the bound `coeffBound` for
the Taylor coefficients. So a bound for the latter serves for all. -/
theorem abs_coordWeight_le (i) : |(Z.tangentChartFamily f).coordWeight i| ≤ Z.coeffBound := by
  -- A length is `c` plus its excess over `c`, and `coeffBound` is at least `c` plus all excesses.
  match i with
  | .point _ | .scale => exact abs_zero.trans_le Z.coeffBound_nonneg
  | .frame _ k | .scaleLogDeriv k =>
    have one_le_M : 1 ≤ P.M := P.M_pos
    have one_le_order : 1 ≤ P.targetOrder j := Nat.succ_pos _
    calc |Z.length k| = Z.excess k + Z.cutoff := by rw [abs_of_nonneg (by positivity), add_comm]
      _ ≤ ∑ k, Z.excess k + Z.cutoff := by
          grw [← Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ k)]
      _ ≤ P.M * ∑ k, Z.excess k + P.targetOrder j * Z.cutoff := by
          grw [← one_le_M, ← one_le_order]
          simp

/-- Each value in `point` other than the two inverses has height at most its weight plus `60 W`. The
weight of an entry of the basis is the length of its column, and that of `z l` and `u` is zero. For
`u` the bound is the hypothesis. -/
theorem absLogHeight₁_point_le (height_u : absLogHeight₁ u.val ≤ 60 * W) (i) :
    absLogHeight₁ (Z.point u (.inl i)) ≤ (Z.tangentChartFamily f).coordWeight i + 60 * W := by
  have W_pos := Z.heightBound_pos
  have height_le : 4 * ∑ l, absLogHeight₁ (x l) ≤ W := Z.height_le
  match i with
  | .point l =>
    have le_sum : absLogHeight₁ (z l) ≤ ∑ l, absLogHeight₁ (x l) := by
      simpa using Finset.single_le_sum (fun l _ ↦ absLogHeight₁_nonneg (z l)) (Finset.mem_univ l)
    exact le_sum.trans (by linarith)
  | .scale => exact height_u.trans_eq (zero_add _).symm
  | .frame _ k | .scaleLogDeriv k =>
    exact (absLogHeight₁_le_of_isShort (Z.isShort k) Z.coprime (by positivity) _).trans
      (by linarith)

theorem aeval_ofBase (g : MvPolynomial ι (𝓞 F)) : aeval (Z.point u) (ofBase g) = aeval x g :=
  aeval_rename ..

/-- At the point, `scalePow n` is the `n`-th power of the scale `U`, which is `u` or `1`. -/
theorem aeval_scalePow (n : ℤ) : aeval (Z.point u) (χ.scalePow (𝓞 F) n) = (χ.scale u).val ^ n :=
  (eval₂_unitVarPow _ n _ u rfl rfl).trans (Units.val_zpow_eq_zpow_val ..)

/-- At the point the chart coordinate `w l` is `U ^ (-e l) z l`, since both centres, `0` and
`(f(x), 0)`, vanish. -/
theorem aeval_coord (l : ι ⊕ ι) :
    aeval (Z.point u) (χ.coord f l) = (χ.scale u).val ^ (-χ.e l : ℤ) * z l := by
  have centre_eq (s) : aeval x (centre f s l) = 0 := by
    cases s <;> cases l <;> simp [centre, Z.root]
  simp [MonomialChart.coord, aeval_scalePow, aeval_ofBase, point, centre_eq]

/-- In a chart that suits `w`, the logarithmic derivative of the scale along the column `(a, δ)` is
`a` if `w` is polar, and zero otherwise. -/
theorem aeval_scaleLogDeriv (chart : IsChartAt Z.q z w u χ) (k : ι ⊕ ι) :
    aeval (Z.point u) (χ.scaleLogDeriv (𝓞 F) k) =
      (polarPlaces r Z.q z).indicator (fun _ ↦ Z.frame (.inl ()) k) w := by
  cases eq : χ.moving <;> simp [MonomialChart.scaleLogDeriv, ← chart.moving_iff, eq, point]

/-- In a chart that suits the place, the derivative of the chart coordinate `w l` along the `k`-th
column is `U ^ (-e l)` times the
value at this column of the `l`-th linear form that defines the box (`tangentBox`). So the bounds of
the box make these derivatives integral. -/
theorem aeval_coord_frame (chart : IsChartAt Z.q z w u χ) (l k : ι ⊕ ι) :
    aeval (Z.point u) ((Z.tangentChartFamily f).coord χ (.frame l k)) =
      (χ.scale u).val ^ (-χ.e l : ℤ) * (tangentBox r Z.q f x).forms w (Z.frame.col k) (.inr l) := by
  -- Differentiate `w l = U ^ (-e l) (X l - c l (x))` along the column `δ`, with `a = δU / U`.
  let δ := Z.frame.col k
  let a := (polarPlaces r Z.q z).indicator (fun _ ↦ δ (.inl ())) w
  let dc := derivAlong x (δ ∘ .inr ∘ .inr) (centre f χ.sheared l)
  set U := (χ.scale u).val ^ (-χ.e l : ℤ)
  -- The number `a` is zero unless the place is polar, and there `e l = ord (z l)`.
  have exponent_eq : a * χ.e l = a * w.ord (z l) := by
    by_cases polar : w ∈ polarPlaces r Z.q z <;> simp [a, polar, chart.exponent_eq]
  calc _ = U * (δ (.inr l) - dc) - χ.e l * (U * z l * a) := by
        -- Evaluate the polynomial of `tangentChartFamily`; here `w l = U ^ (-e l) z l`.
        simp [aeval_scalePow, aeval_coord, aeval_ofBase, Z.aeval_scaleLogDeriv chart, point,
          derivAlong_apply, mul_comm (Z.frame _ _), U, a, dc, δ]
    _ = U * (δ (.inr l) - dc - z l * (a * χ.e l)) := by ring
    _ = _ := by rw [exponent_eq, tangentBox_forms_inr, ← chart.sheared_eq]

/-- The coordinates of a chart that suits a place (the scale `U`, the quotients `z l / U ^ e l`, and
their derivatives along the vectors of the basis) are integral if the place is a prime. If it is
infinite, the former are at most `1`, and the derivatives are bounded by the lengths of the vectors.
-/
theorem abs_coord_le (chart : IsChartAt Z.q z w u χ) :
    ∀ i, w.abs (aeval (Z.point u) ((Z.tangentChartFamily f).coord χ i)) ≤
      exp (w.arch * (Z.tangentChartFamily f).coordWeight i)
  | .point l => by
    rw [aeval_coord]
    exact chart.abs_zpow_mul_le (by simpa using abs_le_exp_neg_coordinateOrder l)
  | .scale => by
    grw [aeval_scalePow, zpow_one, chart.abs_scale_le, ← poleSize_mem_Icc.1]
    simp
  | .frame l k => by
    rw [Z.aeval_coord_frame chart]
    exact chart.abs_zpow_mul_le (abs_forms_le (Z.isShort k) w l)
  | .scaleLogDeriv k => by
    -- The zero of `U` cancels the pole of `δU / U`.
    grw [map_mul, aeval_scalePow, Z.aeval_scaleLogDeriv chart, zpow_one, map_mul,
      chart.abs_scale_le, Real.exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact abs_indicator_le (Z.isShort k) w

/-- **The multipliers are large.** Take at each place a chart that suits it, and let
`λ = U ^ (C + a)` be the power of the scale that clears the poles of the Taylor coefficients of the
auxiliary polynomial in this chart. The average of `log |λ|` over the places exceeds the log bound
`coeffBound` of these coefficients at infinity by at least `ℓ`. -/
theorem coeffBound_add_le_placeAverage {χ : Place F → MonomialChart (ι ⊕ ι) r}
    (chart : ∀ w, IsChartAt Z.q z w u (χ w)) :
    Z.coeffBound + ℓ ≤ placeAverage fun w ↦ log <| w.abs <|
      aeval (Z.point u) ((Z.tangentChartFamily f).multiplier (χ w)) := by
  -- Up to a multiple `E` of the size, `log |λ|` is at least `M` times the local log covolume.
  let E : ℝ := (N + 1) * ((2 * P.degreeGap + 2) * P.degreeUnit)
  let multiplier c := aeval (Z.point u) ((Z.tangentChartFamily f).multiplier c)
  let μ w := log (Place.abs w (multiplier (χ w)))
  have finite : μ.HasFiniteSupport := hasFiniteSupport_log_abs_apply multiplier _
  have local_le w : P.M * localLogCovolume r Z.q z w ≤ μ w + E * localSize Z.q z w := by
    simpa only [μ, multiplier, Z.aeval_scalePow] using (chart w).mul_localLogCovolume_le
      (Sum.rec (by simp [IsPrimeTo]) Z.coprime)
  have average_le :
      P.M * placeAverage (localLogCovolume r Z.q z) ≤ placeAverage μ + E * (9 * W) := by
    grw [← placeAverage_const_mul, placeAverage_mono local_le, placeAverage_add,
      placeAverage_const_mul, Z.placeAverage_le]
  -- The gain `M ℓ` of the key inequality pays for all losses and for the surplus, as `W ≤ k ℓ`.
  have budget : (9 * E + 2) * W + ℓ ≤ P.M * ℓ := by
    have ℓ_pos := Z.length_pos
    grw [Z.le_mul_length, ← P.mul_degreeGap_lt_M.nat_succ_le]
    exact le_of_eq (by push_cast [E]; ring)
  linear_combination Z.coeffBound_le + average_le + budget

/-- The bound `coeffBound + 60 W` for the heights of the values in `point`
(`absLogHeight₁_point_le`) is at most `ℓ` times `atlasSize`, the crude bound for all parameters. -/
theorem coeffBound_add_le_atlasSize_mul : Z.coeffBound + 60 * W ≤ P.atlasSize * ℓ := by
  -- The left side is a multiple of `W ≤ k ℓ`, with a factor polynomial in the parameters.
  have ℓ_pos := Z.length_pos
  have factor_le : (9 * P.M * N + 62) * P.precision ≤ P.atlasSize := by
    have le_scale : 62 ≤ P.growthScale 0 := by
      grind [P.jetOrder_le_growthScale_zero, P.mul_add_one_le_jetOrder]
    small [P.card_le_growthScale_zero, P.degree_le_growthScale_zero false,
      P.precision_le_growthScale_zero]
  calc _ ≤ (9 * P.M * N + 62) * W := by linarith [Z.coeffBound_le_mul_add]
    _ ≤ ((9 * P.M * N + 62) * P.precision : ℕ) * ℓ := by
        grw [Z.le_mul_length]
        simp [mul_assoc]
    _ ≤ _ := by grw [factor_le]

/-- For some `u ∈ Fˣ` the point `Z.point u` of the tangent atlas meets the hypotheses of the Witt
vanishing theorem over the full ring of integers (`.top F`). Heights, weights and `coeffBound` are
at most `atlasSize * ℓ`. Each place has a chart `X = c + U ^ e X'` (`MonomialChart`) whose scale
`U`, new coordinates `X'` and their derivatives along the basis are integral at a prime and at most
the exponential of their weights at infinity. The multipliers `λ` of these charts, powers of `U`,
have mean `log |λ|` at least `coeffBound + ℓ`; so `ℓ` is the surplus. -/
theorem hasLargeMultipliers : ∃ u, (tangentAtlas f Z.toFrameLengths).HasLargeMultipliers (.top F)
    (P.atlasSize * ℓ) ℓ (Z.point u) := by
  -- The modulus is large enough for one number `u` to give charts at all places.
  have W_pos := Z.heightBound_pos
  have r_le : (r : ℝ) ≤ W := Z.natCast_le (by small [P.exponentBound_le_growthScale_zero])
  obtain ⟨u, height_u, charts⟩ :=
    exists_forall_isChartAt z P.exponentBound_pos Z.eq_pow (by linarith [Z.log_mem.1])
  choose χ chart using charts
  -- The height of `u` is at most `6 * 9 W + W`.
  have field_le : 10 * logDegreeRootDiscr F ≤ W :=
    mod_cast Z.mul_logDegreeRootDiscr_le (c := 10) (by small)
  replace height_u : absLogHeight₁ u.val ≤ 60 * W := by linarith [Z.placeAverage_le]
  have add_le : Z.coeffBound + 60 * W ≤ P.atlasSize * ℓ := Z.coeffBound_add_le_atlasSize_mul
  have bound_le : Z.coeffBound ≤ P.atlasSize * ℓ := by linarith
  refine ⟨u, {
    isPoint
      | .scale => by simp [tangentAtlas, point]
      | .frame => ?determinant
    height_le i := by
      grw [Z.absLogHeight₁_point_le height_u, le_of_abs_le (Z.abs_coordWeight_le i), add_le]
    abs_coordWeight_le _ i := (Z.abs_coordWeight_le i).trans bound_le
    abs_γ_le _ := (abs_of_nonneg Z.coeffBound_nonneg).trans_le bound_le
    exists_chart _ := ⟨χ, fun w i ↦ ?integral, fun w ↦ ?multiplier_ne_zero, ?surplus⟩ }⟩
  case determinant =>
    -- The inverted polynomial takes the value `det δ`, and the last variable `(det δ)⁻¹`.
    simp only [tangentAtlas, eval₂_det_X]
    exact mul_inv_cancel₀ Z.det_ne_zero
  case integral => exact OrderWithModulus.isNear_top (Z.abs_coord_le (chart w) i)
  case multiplier_ne_zero => simp [tangentAtlas, aeval_scalePow, zpow_ne_zero]
  case surplus => exact Z.coeffBound_add_le_placeAverage chart

/-- **Large minima force a relation.** Let the `card σ` shortest vectors of a basis be long
(`LargeMinimaBasis`; `σ` is an index type here). Then any `card σ` coordinates `x ∘ e` lie on a
hypersurface of degree at most `relationDegree` with coefficients of height at most `ℓ / R`. The
numbers `R ≥ 2` and `κ ≥ width ^ 18` enter the threshold `hW`, above which the Witt vanishing
theorem applies. Its input `HasSmallInterpolants F` holds for every number field. -/
theorem hasBoundedHeightRelation [Fintype σ] [Nonempty σ] [HasSmallInterpolants F]
    (Z : LargeMinimaBasis P f x Λ W ℓ (card σ)) (e : σ ↪ ι) {R κ : ℕ} (hR : 2 ≤ R)
    (hκ : P.width (card σ) ^ 18 ≤ κ) (hW : R ^ κ * (Λ + degreeDiscrError F κ) ≤ W) :
    HasBoundedHeightRelation (P.relationDegree (card σ)) (ℓ / R) (x ∘ e) := by
  -- Apply `Atlas.hasBoundedHeightRelation` to the tangent atlas. From the surplus `a γ` it gives a
  -- relation of height `2 a γ`, so choose `γ` with `2 a γ = ℓ / R`. The width is `b`. The bound `Y`
  -- for the size of polynomials is the one that `inVanishingRange_of_pow_mul_le` allows.
  set D := P.relationDegree (card σ)
  let a := ((D + 1) ^ (card σ + 2)) ^ 3
  let b := P.atlasSize + a
  set Y := R ^ b
  let γ := ℓ / (2 * a * R)
  have a_pos : 0 < a := by positivity
  have ℓ_pos := Z.length_pos
  have share_eq : 2 * (a * γ) = ℓ / R := by simp [γ, field]
  -- At the point of the basis the surplus is `ℓ ≥ a γ`, and the heights are at most `Y γ`.
  have surplus_le : a * γ ≤ ℓ := by
    linarith [share_eq, div_le_self ℓ_pos.le (show (1 : ℝ) ≤ R from mod_cast one_le_two.trans hR)]
  have height_le : P.atlasSize * ℓ ≤ Y * γ :=
    calc _ = (2 * P.atlasSize * (R * a) : ℕ) * γ := by simp [γ, field]
      _ ≤ (2 ^ P.atlasSize * R ^ a : ℕ) * γ := by
          grw [Nat.mul_le_pow (by omega) P.atlasSize, Nat.mul_le_pow (by omega) a]
      _ ≤ Y * γ := by grw [hR, ← pow_add]
  let 𝒜 := tangentAtlas f Z.toFrameLengths
  obtain ⟨u, large⟩ : ∃ u, 𝒜.HasLargeMultipliers (.top F) (Y * γ) (a * γ) (Z.point u) :=
    Z.hasLargeMultipliers.imp fun _ large ↦ large.mono height_le surplus_le
  -- The Witt vanishing theorem applies: the jet order `m` and the number `s` of steps are below
  -- `atlasSize ≤ b`, and the threshold `hW` for `W` holds for `Y ^ 2 γ ≥ W`.
  let s := P.targetOrder (card σ)
  have add_le : P.jetOrder + s + 9 ≤ P.atlasSize := by
    small [P.jetOrder_le_growthScale_zero, P.targetOrder_le_growthScale_two (card σ)]
  have W_le : W ≤ Y ^ 2 * γ :=
    calc W ≤ P.precision * ℓ := Z.le_mul_length
      _ ≤ P.atlasSize * ℓ := by
          grw [show P.precision ≤ P.atlasSize by small [P.precision_le_growthScale_zero]]
      _ ≤ Y * γ := height_le
      _ ≤ Y ^ 2 * γ := by grw [← Nat.cast_pow, ← Nat.le_self_pow two_ne_zero Y]
  have range : InVanishingRange (.top F) b (s + 1) (P.jetOrder + 1) Y Λ (Y ^ 2 * γ) :=
    inVanishingRange_of_pow_mul_le P.jetOrder.succ_pos Z.nonneg (by omega) (by omega) hR hκ
      (hW.trans W_le)
  -- The atlas has width and size at most `atlasSize ≤ b ≤ Y`.
  have room : 𝒜.width + a ≤ b := Nat.add_le_add_right width_tangentAtlas_le a
  have size : 𝒜.SizeLE Y (Subring.logHouseBall ⊤ Λ) :=
    (sizeLE_tangentAtlas Z.size).mono (le_self_add.trans range.width_mem.2)
  -- In vanishing chains of degree `2 ^ m ^ 3 ≤ Y ^ 2` there is a relation modulo `p`.
  have degree_le : P.jetDegreeBound ≤ Y ^ 2 :=
    calc _ ≤ 2 ^ b :=
          Nat.pow_le_pow_right two_pos (le_add_right (by small [P.jetOrder_le_growthScale_zero]))
      _ ≤ Y ^ 2 := by grw [hR, ← Nat.le_self_pow two_ne_zero Y]
  -- It is an integral polynomial of degree at most `D` in the coordinates `x ∘ e`.
  have relation (𝒯 : 𝒜.VanishingChain (P.jetOrder + 1) (s + 1) P.jetDegreeBound) :
      P.jetDegreeBound < 𝒯.p → 𝒯.HasIntegralPolynomial (.point ∘ .inr ∘ e) D :=
    hasIntegralPolynomial_tangentAtlas e (totalDegree_le_of_mem_smallPolysOver <| Z.size ·) 𝒯
  have D_pos : 0 < D := pow_pos (Nat.two_pow_pos _) _
  have low : HasBoundedHeightRelation D (2 * (a * γ)) (Z.point u ∘ .inl ∘ .point ∘ .inr ∘ e) :=
    Atlas.hasBoundedHeightRelation relation large size room degree_le range D_pos le_rfl
  rwa [share_eq] at low

end LargeMinimaBasis

/-! ### The alternative -/

/-- The `j` smallest values of a function are taken on some set of `j` elements. This selects the
shortest members of a basis as a short family. -/
theorem exists_card_eq_forall_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ι → ℝ)
    (hj : j ≤ card ι) : ∃ A : Finset ι, A.card = j ∧ ∀ a ∈ A, ∀ b ∉ A, ℓ a ≤ ℓ b := by
  induction j with
  | zero => exact ⟨∅, by simp⟩
  | succ j ih =>
    -- Add a smallest element of the complement.
    obtain ⟨A, rfl, lower⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨c, hc, c_min⟩ := Aᶜ.exists_min_image ℓ (Finset.sdiff_nonempty_of_card_lt_card hj)
    exact ⟨insert c A, Finset.card_insert_of_notMem (Finset.mem_compl.1 hc),
      by grind [Finset.mem_compl]⟩

variable [Fintype σ]

/-- **Box-short tangent vectors are short.** Let `q` be prime to `x`, and let `y s` be
box-short pairs `(a, δ)` of log lengths `t s < log q`, with independent `δ` whose `x`-parts are
tangent. Then these parts form a short family, of total log length at most `∑ t s`. -/
theorem hasShortFamily_of_isShort_tangentBox (coprime : ∀ l, IsPrimeTo (x l) q)
    {y : σ → Unit ⊕ ι ⊕ ι → F} (independent : LinearIndependent F (y · ∘ .inr)) {t : σ → ℝ}
    (short : ∀ s, (tangentBox r q f x).IsShort (t s) (y s)) (lt : ∀ s, t s < log q)
    (tangent : ∀ s, y s ∘ .inr ∘ .inr ∈ zariskiTangentSpace (.range f) x) :
    HasShortFamily σ x (zariskiTangentSpace (.range f) x) (∑ s, t s) := by
  -- The family consists of the `x`-parts `v s`; the `v s / x` have to be independent.
  let v (s) : ι → F := y s ∘ .inr ∘ .inr
  refine ⟨v, t, ?_, fun s ↦ ⟨tangent s, isShort_comp_inr (short s)⟩, le_rfl⟩
  -- The `δ` vanish where `z = (0, x)` does. So the linear map `L ξ = z * (ξ, ξ) = (0, x ξ)` takes
  -- the `v s / x` to the independent vectors `δ`.
  have zero (s l) : z l = 0 → y s (.inr l) = 0 := eq_zero (short s) coprime (lt s)
  let L : (ι → F) →ₗ[F] ι ⊕ ι → F := .mulLeft F z ∘ₗ .funLeft F F (Sum.elim id id)
  have image_eq : L ∘ (v · / x) = (y · ∘ .inr) := by
    ext s (l | l)
    · simp [L, zero s (.inl l) rfl]
    · exact mul_div_cancel_of_imp' (zero s (.inr l))
  exact .of_comp L (image_eq ▸ independent)

/-- **Large minima or short tangent vectors.** Let `j = card σ` be at most the number `N` of
variables. Either, for some integer `q`, the box of tangent vectors (`tangentBox`) has a basis whose
`j` shortest vectors are long enough for the key inequality (`LargeMinimaBasis`); in the proof their
total log length is at least `ℓ`. Or `x` has `j` independent short tangent vectors of total log
length at most `ℓ`. -/
theorem IsZeroOfBoundedHeight.exists_basis_or_hasShortFamily
    (Z : IsZeroOfBoundedHeight P f x Λ W ℓ) (hj : card σ ≤ N) :
    Nonempty (LargeMinimaBasis P f x Λ W ℓ (card σ)) ∨
      HasShortFamily σ x (zariskiTangentSpace (.range f) x) ℓ := by
  -- Take the basis `Y` of successive minima `t` of the box for the modulus `q`, and the set
  -- `S` of the `card σ` least minima. The two cases compare `∑ a ∈ S, t a` with `ℓ`.
  have ℓ_pos := Z.length_pos
  set h := 4 * ∑ l, absLogHeight₁ (x l)
  have h_nonneg : 0 ≤ h := by positivity [sum_absLogHeight₁_nonneg x]
  obtain ⟨q, eq_pow, log_mem, coprime, tangent⟩ := Z.exists_modulus
  obtain ⟨Y, t, det_ne_zero, short, sum_le⟩ := exists_frame_sum_le r f coprime
  have independent : LinearIndependent F Y.toRows₂.col :=
    linearIndependent_cols_of_det_ne_zero det_ne_zero
  obtain ⟨S, card_S, shortest⟩ : ∃ S : Finset _, S.card = card σ ∧ ∀ a ∈ S, ∀ a' ∉ S, t a ≤ t a' :=
    exists_card_eq_forall_le t hj
  -- No length is very negative, so none of these vectors is much longer than all together.
  have le_sum (a) (mem : a ∈ S) : t a ≤ ∑ a ∈ S, t a + N * h := by
    have lower (b) : -h ≤ t b := neg_le_of_isShort (short b) coprime (independent.ne_zero b)
    grw [← S.card_le_univ]
    linarith [Finset.add_le_sum_add_card_mul (fun b _ ↦ lower b) mem]
  let L := ℓ + N * h
  have L_le : L ≤ W := by linarith [Z.length_le, Z.div_le]
  obtain long | total_le := le_total ℓ (∑ a ∈ S, t a)
  · -- If these minima are large, the key inequality holds, with the loss `L ≤ W`.
    obtain ⟨s, t_le, key : s.coeffBound + P.M * ℓ ≤ P.M * ∑ a, t a + L⟩ :=
      exists_frameLengths ℓ_pos card_S shortest long le_sum
    -- The error in Minkowski's theorem costs another `W`.
    have minkowski : P.M * ∑ a, t a ≤ P.M * placeAverage (localLogCovolume r q z) + W := by
      have error_le : P.M * (r ^ 2 + (N + 2) ^ 2) * logDegreeRootDiscr F ≤ W :=
        mod_cast Z.mul_logDegreeRootDiscr_le <| by
          small [P.card_le_growthScale_zero, P.degree_le_growthScale_zero false,
            P.exponentBound_le_growthScale_zero]
      grw [sum_le, mul_add, ← mul_assoc, error_le]
    exact .inl ⟨{ Z, s with
      q, coprime, eq_pow, log_mem, frame := Y, det_ne_zero
      isShort k := (short k).mono (t_le k)
      coeffBound_le := by grw [key, minkowski, L_le, add_assoc, two_mul] }⟩
  -- If they are small, each is short enough for the modulus, and so they are tangent.
  obtain ⟨ε, rfl⟩ : ∃ ε : σ ↪ ι ⊕ ι, Finset.univ.map ε = S :=
    Function.Embedding.exists_of_card_eq_finset card_S.symm
  have each_le (s) : t (ε s) ≤ L := by linarith [le_sum (ε s) (by simp)]
  have lt (s) : t (ε s) < log q := by linarith [each_le s, log_mem.1, Z.heightBound_pos]
  have height_le (s o) : absLogHeight₁ (Y.col (ε s) o) ≤ W / (card ι + 1) ^ 3 := by
    grw [absLogHeight₁_le_of_isShort ((short (ε s)).mono (each_le s)) coprime (by positivity)]
    linarith [Z.length_le]
  have congruent (s) : Y.col (ε s) ∘ .inr ∘ .inr ∈ zariskiTangentSpace (.range f) x :=
    tangent _ (fun _ ↦ height_le s _) (isTangentModulo_of_isShort (short (ε s)) coprime (lt s))
  have family : HasShortFamily σ x (zariskiTangentSpace (.range f) x) (∑ s, t (ε s)) :=
    hasShortFamily_of_isShort_tangentBox coprime (y := (Y.col <| ε ·))
      (independent.comp ε ε.injective) (fun s ↦ short (ε s)) lt congruent
  exact .inr (family.mono (by rwa [Finset.sum_map] at total_le))

end LogTangent
