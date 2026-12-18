import New.Vojta.AuxiliaryPolynomial.Poles

/-!
# Auxiliary jet polynomials

This is the main file of the folder, which opens the part `New.Vojta`. A number field has no nonzero
derivation, so steps 8 (abc) and 9 (short tangent theorem) of the overview replace a power of the
volume form `∏ dx j` by a polynomial in Witt coordinates with about the same poles: by Leibniz's
rule `x₁` transforms under `x = u ^ k w` like `dx` (`Poles`). It exists by a count of unknowns
against linear conditions. For two coordinates, the `6 p + 3` monomials of `Abc.SlopeTwo` stand
against `6 p` conditions; more coordinates bring the ratio of the degree `M` to the power `D` of
`dx` closer to one. The reason: in a suitable unit, a random monomial in the coordinates `1, …, m`
has degree `log₂ m + O(1)`, so the count succeeds with `D = log₂ m + O(1)` and `M = D + O(1)` (last
paragraph). Read `Gibbs` (the random monomial, and the glossary), `Level`, `SiegelLemma` (the
count), `Poles` (the conditions), then this file. The part goes on with `Abc`, `TangentVectors`
(step 9), `TangentLifting`, `RootVelocity`, `RelativeAbc`, `Foliation`, `ShortBasis` (step 10),
`Derivations` (step 11) and `Inequality` (step 12).

A jet polynomial is a polynomial over a field `K` of characteristic `p` in the
coordinates `0, …, m` of `N` Witt vectors `x j`. The coordinate `a` has the *weight* `p ^ a`, the
*degree* `p ^ a / p ^ m` and the *level* `a p ^ a`. Along `x j = u ^ e j * w j`, `e j ∈ ℤ`, the
volume form is `u ^ (∑ e j - 1)` times a polynomial form. An *auxiliary polynomial* is a nonzero
jet polynomial that at each of several points, the *centres*, has bounded degree and, for
`|e j| < p`, about the poles in `u` of a power of this form (`IsAuxiliary`, `poleOrder`).

Main result (`exists_isAuxiliary`): it exists if the conditions are fewer than the unknowns, when a
monomial counts as `exp (-β * level)`. This count is allowed as substitutions do not raise the level
(`SiegelLemma`). It amounts to drawing independent geometric exponents for the coordinates `1, …, m`
(`Gibbs`). Choose a unit of weight `B ≥ p ^ m`, `β = log 2 / B`, `m = 2 ^ l`; then their weight `U`
is `l B + O(B)`, with exponential tails. A pole condition of order `D` excludes the terms whose
weight in `u₁, …, u_m` exceeds about `D p ^ m`, so it is cheap once `D p ^ m` passes the typical
weight. Take `N = 1`, `B = 512 p ^ m` and `dx ^ D` with `D p ^ m = (l + 3) B`. The monomials of
weight below `t = l B + O(B)` count `E(t)`, the mean of `(t - U)₊`, which is `O(B)` and grows at a
rate near one for `t ≥ D p ^ m`. Each of two centres costs `E(D p ^ m + B / 2 + 1) + B / 2`
conditions, and these are fewer than `E(t)` for `t = D p ^ m + 5.16 B`. So the degree `M` has
`(M - D) p ^ m = O(B)`, and `M / D → 1` as `l` grows. Without higher coordinates `E(t) = t`, and two
centres force `M ≥ 2 D`; with them only the weight `t - U` left for `x₀` is paid twice.
`Abc.AuxiliaryPolynomial` (`N = 1`) and `TangentVectors.AuxiliaryPolynomial` choose the parameters.
-/

open MvPolynomial WittJet JetCount Fintype Real
open ENNReal (ofReal)
open scoped ENNReal

noncomputable section

variable {p m l n B i D θ M : ℕ} {K ι σ : Type} [Field K] [Fintype ι]

namespace WittJet

variable [Fact p.Prime]

variable (p M) in
/-- A jet polynomial `F` is auxiliary at the origin if it has degree at most `M` in each vector and
poles of order at most `a(e)` along `x = u ^ e w` for `|e j| < p`. Here `a` is a function of the
exponents, in use `poleOrder D θ M`. In the applications `F` is the pull-back of one polynomial
along a map that takes the origin to a given point, the centre, as `x ↦ 1 + x` does for abc. It
replaces a power of the volume form, as a number field has no nonzero derivation. -/
structure IsAuxiliary (a : (ι → ℤ) → ℤ) (F : JetRing K ι (m + 1)) : Prop where
  /-- Each monomial has weight at most `M p ^ m` in each Witt vector. -/
  degree_le : ∀ α ∈ F.support, ∀ j, multidegree p α j ≤ M * p ^ m
  /-- For `|e j| < p` the product `(u₀ ^ p ^ m) ^ a e * F(u ^ e w)`, with `u₀` the
  coordinate `0` of the vector `u`, is a jet polynomial in `u` and `w` (`IsClearedPullback`). -/
  pole : ∀ e, (∀ j, (e j).natAbs < p) → HasPoleOrderLE p (a e) e F

end WittJet

/-! ### The tails in dyadic units

Weights are measured in units of an integer `B > 0`. The Gibbs law has the parameter
`β = log 2 / B`, so `exp (-β B) = 1 / 2`. For `m = 2 ^ l` and `B ≥ p ^ m` the weight `U` of the
coordinates `1, …, m` of one vector is about `(log m) / β = l B`. We write `E c` for the mean of
`(c - U)₊` (`meanDeficit`), the expected size of the set of monomials of weight below `c` in one
vector.

A pole along `x = u ^ e w` is bounded by forbidding monomials of high weight in `u₁, …, u_m`
(`costLE_hasPoleOrderLE`). For the terms of weight `d` their expected size is an upper tail times
`exp (-β x)`, where `x` is the excess of `d e` over its least value. Let the weights `d` keep the
distance `i ≥ B / 2`, the *margin*, from the ends of their range. Then the sum over `d` is a
geometric series, bounded by `poleFactor`, and the sum of these bounds over `e ≠ 0` is a logarithmic
series, equal to `4 B`. -/

variable (hm : m = 2 ^ l) (hB : 0 < B) (margin : B ≤ 2 * i)
include hB

local notation "β" => log 2 / B
local notation "N" => card ι
local notation "E" => meanDeficit p m β

namespace JetCount

/-- For `β = log 2 / B` we have `exp (β n B) = 2 ^ n`. -/
theorem exp_mul_eq (n : ℕ) : exp (β * (n * B : ℕ)) = 2 ^ n := by
  rw [← exp_log (x := 2 ^ n) (by positivity), log_pow, Nat.cast_mul]
  field_simp

/-- **The lower tail in dyadic units.** Let `U` be the weight of the coordinates `1, …, m` under the
Gibbs law with `β = log 2 / B`. If `c + 2 p ^ m ≤ t B` and `k 2 ^ t ≤ ρ m` with `k > 0`, then the
mean `E c` of `(c - U)₊` (`meanDeficit`) is at most `17 ρ ^ k B / 32`. This is `meanDeficit_le`,
with its shift `2 p ^ m` and its free exponent `k`: `2 ^ t` bounds `exp (β (c + 2 p ^ m))`, `ρ`
bounds the base of the `k`-th power, and `17 / 32` is `1 / (e log 2)`, rounded up. -/
theorem meanDeficit_le_pow_mul [Fact p.Prime] {c t k : ℕ} {ρ : ℝ} (hc : c + 2 * p ^ m ≤ t * B)
    (hk : 0 < k) (hρ : k * 2 ^ t ≤ ρ * m) : E c ≤ ofReal (17 / 32 * (ρ ^ k * B)) := by
  have ρ_pos : 0 < ρ := pos_of_mul_pos_left (hρ.trans_lt' (by positivity)) m.cast_nonneg
  have exp_le : exp (β * (c + 2 * p ^ m)) ≤ 2 ^ t := by grw [← exp_mul_eq hB, ← hc]; norm_cast
  have ratio_le : k / (m + k) * 2 ^ t ≤ ρ := by
    grw [div_mul_eq_mul_div, hρ, div_le_iff₀ (by positivity), ← k.cast_nonneg, add_zero]
  have le_mul : 32 / 17 ≤ exp 1 * k * log 2 := by
    grw [← exp_one_gt_d9, ← log_two_gt_d9, ← Nat.one_le_cast.2 hk]
    norm_num
  grw [meanDeficit_le (by positivity) (Fact.out : p.Prime).two_le hk, exp_le, ratio_le,
    ← mul_div_assoc, ← le_mul]
  exact le_of_eq (congrArg _ (by field))

include hm in
/-- For `m = 2 ^ l` the bound `m exp (-β c)` for the upper tail is at most `2 ^ (-n)` from
`c = (l + n) B` on. -/
theorem tailBound_le_one_div_two_pow {c : ℕ} (hc : (l + n) * B ≤ c) :
    tailBound m β c ≤ 1 / 2 ^ n := by
  have real_eq : m * (exp (β * ((l + n) * B : ℕ)))⁻¹ = 1 / 2 ^ n := by
    rw [exp_mul_eq hB, hm]
    push_cast
    field
  grw [tailBound, neg_mul, exp_neg, ← hc, real_eq]
  simp [ENNReal.ofReal_inv_of_pos]

include hm in
/-- **The growth rate of the number of unknowns.** Under the Gibbs law with `β = log 2 / B` and
`m = 2 ^ l`, let `U` be the weight of the coordinates `1, …, m`. From `c = (l + n) B` on, the mean
of `(c - U)₊` grows with `c` at a rate of at least `1 - 2 ^ (-n)`. `Abc.AuxiliaryPolynomial` and
`TangentVectors.AuxiliaryPolynomial` use this to check the hypothesis `few` of
`exists_isAuxiliary`. -/
theorem meanDeficit_add_le [Fact p.Prime] {c c' y : ℕ} (hc : (l + n) * B ≤ c)
    (le : c + 2 ^ n * y ≤ c') : E c + ((2 ^ n - 1) * y : ℕ) ≤ E c' := by
  -- The rate is one unless `U ≥ c`, which has probability at most `2 ^ (-n)`.
  have hβ : 0 < β := by positivity
  let large (g : ℕ) : ℝ≥0∞ := if c ≤ g then 1 else 0
  have tail : gibbsMean p m β large ≤ 1 / 2 ^ n := by
    grw [← tailBound_le_one_div_two_pow hm hB hc]
    simpa using gibbsMean_tail_le_tailBound (p := p) (m := m) hβ (by simp [hm]) c
  set x := (2 ^ n - 1) * y
  have add_eq : x + y = y * 2 ^ n := by grind [Nat.sub_add_cancel n.one_le_two_pow]
  have pointwise (g : ℕ) : (c - g : ℕ) + (x + y) ≤ (c' - g : ℕ) + y * 2 ^ n * large g := by
    unfold large
    exact mod_cast by grind
  -- Take means, and cancel `y`.
  refine ENNReal.le_of_add_le_add_right (a := y) (by simp) ?_
  calc E c + x + y = gibbsMean p m β fun g ↦ (c - g : ℕ) + (x + y) := by
        rw [gibbsMean_add, gibbsMean_const hβ, meanDeficit, add_assoc]
    _ ≤ E c' + y * 2 ^ n * gibbsMean p m β large := by
        grw [pointwise, gibbsMean_add, gibbsMean_const_mul, meanDeficit]
    _ ≤ E c' + y := by grw [tail, mul_assoc, ENNReal.mul_div_le, mul_one]

omit hB in
/-- A geometric series: for `t > 0` and distinct integers `δ a > i`, the sum of `exp (-t δ a)` is at
most `exp (-t i) / t`. -/
theorem tsum_exp_neg_mul_le {A : Type} {δ : A → ℤ} (injective : δ.Injective) (lt : ∀ a, i < δ a)
    {t : ℝ} (ht : 0 < t) : ∑' a, ofReal (exp (-t * δ a)) ≤ ofReal (exp (-t * i) / t) := by
  -- Write `δ a = i + (s a + 1)`, with distinct natural numbers `s a`. With `z = exp (-t)` the sum
  -- over all `s` is `z ^ i * z / (1 - z)`.
  choose s δ_eq using fun a ↦ Int.lt.dest (lt a)
  have s_injective : s.Injective := fun _ _ _ ↦ injective (by grind)
  let z := exp (-t)
  have z_le : z * (t + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have z_lt : z < 1 := by simpa [z]
  calc _ ≤ ∑' s : ℕ, ofReal (exp (-t * i) * z * z ^ s) := by
        grw [← tsum_comp_le_tsum_of_injective s_injective]
        simp [z, ← δ_eq, ← exp_nat_mul, ← exp_add, mul_add, mul_comm t, add_assoc, add_comm (-t)]
    _ = ofReal (exp (-t * i) * z * (1 - z)⁻¹) :=
        ((hasSum_geometric_of_lt_one (exp_nonneg _) z_lt).mul_left _).tsum_ofReal_eq
          fun _ ↦ by positivity
    _ ≤ _ := by
        gcongr
        field_simp [sub_pos.2 z_lt]
        linarith

variable (B) in
/-- The number `(3 / 4) ^ |e| / (β |e|)` for `e ≠ 0`, and `a` for `e = 0`, where `β = log 2 / B`.
The linear conditions that bound a pole along `x = u ^ e w` have an expected size (`CostLE`) of at
most a constant times a product of these factors, one for each Witt vector. For `e ≠ 0` it bounds
the geometric series `∑ exp (-β |e| δ)` over the integers `δ > B / 2`, as `2 ^ (-1 / 2) ≤ 3 / 4`.
For `e = 0` all terms are `1`, and `a` bounds their number (`tsum_exp_neg_excess_le`). -/
def poleFactor (a : ℝ≥0∞) (e : ℤ) : ℝ≥0∞ :=
  if e = 0 then a else ofReal ((3 / 4) ^ e.natAbs / e.natAbs / β)

include margin in
/-- **The sum over the weights.** The substitution `x = u ^ e w` gives a term of weight `d` in `x`
the weight `d e` in `u`. Its *excess* is `d e` less `min (c e) (c' e)`, the least value for `d`
between `c` and `c'`. If `i ≥ B / 2`, the sum of `exp (-β * excess)` over all `d` with
`c + i < d < c' - i` is at most the pole factor. -/
theorem tsum_exp_neg_excess_le (c c' : ℕ) (e : ℤ) :
    ∑' d : Set.Ioo (c + i) (c' - i), ofReal (exp (-β * (d * e - min (c * e) (c' * e) : ℤ))) ≤
      poleFactor B c' e := by
  obtain rfl | ne := eq_or_ne e 0
  · -- The sum counts the weights.
    simpa [poleFactor, -ENNReal.natCast_sub] using by omega
  -- The excess is at least `|e|` times the distance `δ d > i` of `d` from `c'` or from `c`.
  obtain ⟨δ, injective, lt, le_excess⟩ : ∃ δ : Set.Ioo (c + i) (c' - i) → ℤ, δ.Injective ∧
      (∀ d, i < δ d) ∧ ∀ d, |e| * δ d ≤ d * e - min (c * e) (c' * e) := by
    obtain negative | positive := ne.lt_or_gt
    · exact ⟨(c' - ·), fun _ _ ↦ by grind, by grind, fun d ↦ by
        grw [abs_of_neg negative, min_le_right]
        lia⟩
    · exact ⟨(· - c), fun _ _ ↦ by grind, by grind, fun d ↦ by
        grw [abs_of_pos positive, min_le_left]
        lia⟩
  -- So the sum is geometric, and its first factor is a power of `exp (-β i) ≤ 3 / 4`.
  have le_three_quarters : exp (-β * i) ≤ 3 / 4 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    calc exp (-β * i) ^ 2 = exp (-(β * (2 * i : ℕ))) := by
          rw [← exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ exp (-(β * B)) := by gcongr
      _ ≤ _ := by norm_num [hB.ne', exp_neg, exp_log]
  let t := β * e.natAbs
  calc _ ≤ ∑' d, ofReal (exp (-t * δ d)) := by
        simp only [neg_mul]
        grw [← le_excess]
        simp [t, mul_assoc]
    _ ≤ ofReal (exp (-t * i) / t) := tsum_exp_neg_mul_le injective lt (by positivity)
    _ ≤ _ := by
        grw [poleFactor, ite_eq_right ne, ← le_three_quarters]
        simp [t, ← exp_nat_mul, div_div, mul_comm, mul_left_comm]

/-- **The sum over the exponents.** The factors of the nonzero exponents sum to `4 B`, and that of
the exponent zero is `a`. -/
theorem tsum_poleFactor (a : ℝ≥0∞) : ∑' e, poleFactor B a e = 4 * B + a := by
  -- Each sign of `e` gives the logarithmic series at `3 / 4`, divided by `β`.
  let term (k : ℕ) := ofReal ((3 / 4) ^ (k + 1) / (k + 1) / β)
  have half : ∑' k, term k = 2 * B :=
    calc _ = ofReal (-log (1 - 3 / 4) / β) :=
          ((hasSum_pow_div_log_of_abs_lt_one (by norm_num [abs_lt])).div_const _).tsum_ofReal_eq
            fun _ ↦ by positivity
      _ = ofReal (2 * B) := by
          rw [show (1 - 3 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, log_inv, log_pow]
          exact congrArg _ (by field)
      _ = _ := by simp
  calc _ = ∑' k, term k + a + ∑' k, term k := by
        simp only [term, ← Nat.cast_succ]
        exact tsum_of_add_one_of_neg_add_one CompleteLattice.summable CompleteLattice.summable
    _ = _ := by
        rw [half]
        ring

variable [DecidableEq ι]

omit hB in
/-- The product with the factor `a` at `j` and `c` elsewhere. -/
theorem prod_ite_eq_mul_pow (j : ι) (a c : ℝ≥0∞) :
    ∏ k, (if k = j then a else c) = a * c ^ (N - 1) := by
  simp [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne']

/-- The products of the factors, summed over any set of `N`-tuples `e` with `e j ≠ 0`, are at most
`4 B (4 B + a) ^ (N - 1)`. -/
theorem tsum_prod_poleFactor_le {S : Set (ι → ℤ)} {j : ι} (ne : ∀ e ∈ S, e j ≠ 0) (a : ℝ≥0∞) :
    ∑' e : S, ∏ k, poleFactor B a (e.1 k) ≤ 4 * B * (4 * B + a) ^ (N - 1) := by
  -- At `j` the exponent zero does not occur, so give it the factor zero. Then extend the sum to all
  -- `e`. It becomes a product of sums, one for each `k`.
  let factor (k) := poleFactor B (if k = j then 0 else a)
  calc _ = ∑' e : S, ∏ k, factor k (e.1 k) := by
        congr! 3 with e k
        grind [poleFactor]
    _ ≤ ∑' e : ι → ℤ, ∏ k, factor k (e k) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective fun e : ι → ℤ ↦ ∏ k, factor k (e k)
    _ = _ := by
        simp [ENNReal.tsum_pi_prod, factor, tsum_poleFactor hB, add_ite, prod_ite_eq_mul_pow]

end JetCount

/-! ### The count of the conditions

`CostLE ω β Q y` says that linear conditions of expected size at most `y` imply `Q`, and
`multidegree p α j` is the weight of the monomial `α` in the vector `j`. -/

namespace WittJet

variable [Fact p.Prime] [CharP K p] [DecidableEq ι]

omit [CharP K p] in
/-- **Terms of low weight in one vector.** To forbid the monomials of weight below `c` in the vector
`j`, among those of weight below `c'` in all `N` vectors, costs at most `E c * c' ^ (N - 1)`. -/
theorem costLE_le_multidegree (c c' : ℕ) (j : ι) :
    CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      ∀ α ∈ F.support, (∀ k, multidegree p α k < c') → c ≤ multidegree p α j)
      (E c * c' ^ (N - 1)) := by
  refine (costLE_notMem {α | ∀ k, multidegree p α k < if k = j then c else c'}).mono
    (fun F allowed α hα upper ↦ not_lt.1 fun lt ↦ allowed α hα fun k ↦ by grind) ?_
  -- The expected size is a product of mean deficits, and `E c' ≤ c'`.
  rw [expectedCard_multidegree_lt, ← prod_ite_eq_mul_pow j]
  gcongr with k
  split_ifs
  exacts [le_rfl, meanDeficit_le_self (by positivity) _]

variable (m_ne : m ≠ 0)
include m_ne

section Centre

/- This section treats one centre, the origin. In each vector `M` is the degree bound and `θ` the
least degree. -/
include margin

/-- **The pole along one `e ≠ 0`.** Let a jet polynomial have weights strictly between `θ p ^ m + i`
and `M p ^ m - i` in each vector, where `i ≥ B / 2`, and let `|e k| < p`. Few linear
conditions give it a pole of order at most `D - θ ∑ e⁺ + M ∑ e⁻` (`poleOrder`) along `x = u ^ e w`.
Their number, counted with the weights of Siegel's lemma (`CostLE`), is at most the upper tail
`m exp (-β D p ^ m)` (`tailBound`) times one `poleFactor` for each vector. -/
theorem costLE_hasPoleOrderLE_poleOrder {e : ι → ℤ} (he : ∀ k, (e k).natAbs < p) (ne : e ≠ 0) :
    CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      (∀ α ∈ F.support, ∀ k, multidegree p α k ∈ Set.Ioo (θ * p ^ m + i) (M * p ^ m - i)) →
        HasPoleOrderLE p (poleOrder D θ M e) e F)
      (tailBound m β (D * p ^ m : ℕ) * ∏ k, poleFactor B (M * p ^ m : ℕ) (e k)) := by
  -- Bound the cost for each multidegree `d`, and add up the costs.
  set W := Set.Ioo (θ * p ^ m + i) (M * p ^ m - i)
  set τ := tailBound m β (D * p ^ m : ℕ)
  let degree (d : ι → W) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (d ·)
  let excess (k) (d : W) := d * e k - min ((θ * p ^ m : ℕ) * e k) ((M * p ^ m : ℕ) * e k)
  let factor (k) (d : W) := ofReal (exp (-β * excess k d))
  -- The weight in `u` exceeds `D p ^ m` by one term for each vector.
  have weight_eq (d : ι → W) : poleOrder D θ M e * p ^ m + (degree d).weight e =
      (D * p ^ m : ℕ) + ∑ k, excess k (d k) := by
    simp [degree, excess, poleOrder, Finsupp.weight_eq_sum, sub_mul, Finset.sum_mul,
      min_mul_of_nonneg, mul_right_comm]
    ring
  have each (d : ι → W) : CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      F.IsWeightedHomogeneous (coordWeight p _ (Finsupp.single · 1)) (degree d) →
        HasPoleOrderLE p (poleOrder D θ M e) e F)
      (τ * ∏ k, factor k (d k)) := by
    refine (costLE_hasPoleOrderLE m_ne he ne (by positivity)).mono (fun _ ↦ id) (le_of_eq ?_)
    -- The cost `m exp (-β * weight)` is a product, with the first factor `τ`.
    calc tailBound m β (poleOrder D θ M e * p ^ m + (degree d).weight e : ℤ)
      _ = ofReal (m * exp (-β * (D * p ^ m : ℕ)) * ∏ k, exp (-β * excess k (d k))) := by
          simp only [tailBound, weight_eq, Int.cast_add, Int.cast_sum, Int.cast_natCast, mul_add,
            Finset.mul_sum, exp_add, exp_sum, mul_assoc]
      _ = τ * ∏ k, factor k (d k) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ exp_nonneg _]
          rfl
  -- The sum over `d` of the products is the product of the sums.
  have total : ∑' d : ι → W, τ * ∏ k, factor k (d k) ≤
      τ * ∏ k, poleFactor B (M * p ^ m : ℕ) (e k) :=
    calc _ = τ * ∏ k, ∑' d : W, factor k d := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_pi_prod]
      _ ≤ _ := by
          gcongr with k
          exact tsum_exp_neg_excess_le hB margin _ _ (e k)
  refine (CostLE.of_isWeightedHomogeneous degree .sum each).mono
    (fun F pole mem ↦ pole fun α hα ↦ ?_) total
  -- The multidegrees that occur in `F` lie in `W`.
  exact ⟨fun k ↦ ⟨multidegree p α k, mem α hα k⟩, by simp [degree, multidegree]⟩

/-- **All poles cost few conditions.** Let a jet polynomial have weights below `M p ^ m - i` in each
of its `N` vectors; the margin `i ≥ B / 2` makes the sum over exponents converge. We ask for a pole
of order at most `D - θ ∑ e⁺ + M ∑ e⁻` (`poleOrder`, read for `θ ≤ M`) along `x = u ^ e w`, for all
`e` with `|e j| < p` (`IsAuxiliary`). This follows from linear conditions of expected size
(`CostLE`) at most `N (E + 4 B τ) (4 B + M p ^ m) ^ (N - 1)`. The lower tail
`E = E (θ p ^ m + i + 1)` counts the monomials of weight at most `θ p ^ m + i` in one vector, which
are forbidden, and the summand with the upper tail `τ = m exp (-β D p ^ m)` (`tailBound`) counts the
conditions on the poles. -/
theorem costLE_isAuxiliary :
    CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      (∀ α ∈ F.support, ∀ j, multidegree p α j + i < M * p ^ m) →
        IsAuxiliary p M (poleOrder D θ M) F)
      (N * ((E (θ * p ^ m + i + 1) + 4 * B * tailBound m β (D * p ^ m : ℕ)) *
        (4 * B + M * p ^ m) ^ (N - 1))) := by
  -- For each vector `j` forbid the terms of low weight in it, and bound the poles with `e j ≠ 0`.
  -- Then all weights lie in the window `W`. In both costs the other vectors give the factor `C`,
  -- as `4 B + M p ^ m` bounds all weights.
  set τ := tailBound m β (D * p ^ m : ℕ)
  set low := E (θ * p ^ m + i + 1)
  set C : ℝ≥0∞ := (4 * B + M * p ^ m) ^ (N - 1)
  let S (j) := {e : ι → ℤ | (∀ k, (e k).natAbs < p) ∧ e j ≠ 0}
  let W := Set.Ioo (θ * p ^ m + i) (M * p ^ m - i)
  let High (j) (F : JetRing K ι (m + 1)) := ∀ α ∈ F.support,
    (∀ k, multidegree p α k < 4 * B + M * p ^ m) → θ * p ^ m + i < multidegree p α j
  let Poles (j) (F : JetRing K ι (m + 1)) := ∀ e : S j,
    (∀ α ∈ F.support, ∀ k, multidegree p α k ∈ W) → HasPoleOrderLE p (poleOrder D θ M e.1) e.1 F
  have high_cost (j) : CostLE (levelWeight p _) β (High j) (low * C) :=
    (costLE_le_multidegree hB _ _ j).mono (fun _ ↦ id) (by simp [low, C])
  have pole_cost (j) : CostLE (levelWeight p _) β (Poles j) (τ * (4 * B * C)) := by
    -- Bound each pole by itself, and add up the costs over `e`.
    refine (CostLE.forall fun e : S j ↦ costLE_hasPoleOrderLE_poleOrder hB margin m_ne e.2.1
      (Function.ne_iff.2 ⟨j, e.2.2⟩)).mono (fun _ ↦ id) ?_
    calc ∑' e : S j, τ * ∏ k, poleFactor B (M * p ^ m : ℕ) (e.1 k)
      _ = τ * ∑' e : S j, ∏ k, poleFactor B (M * p ^ m) (e.1 k) := by simp [ENNReal.tsum_mul_left]
      _ ≤ _ := by grw [tsum_prod_poleFactor_le hB (j := j) fun _ ↦ And.right]
  -- Impose both for all `j`. The cost is `N` times the sum of the two.
  have cost : CostLE (levelWeight p _) β (fun F ↦ ∀ j, High j F ∧ Poles j F)
      (N * (low * C + τ * (4 * B * C))) := by
    simpa [mul_add] using CostLE.forall fun j ↦ (high_cost j).and (pole_cost j)
  refine cost.mono (fun F conditions upper ↦ ?_) (le_of_eq (by ring))
  -- A polynomial `F` that meets all the conditions has its weights in `W`, so it is auxiliary.
  obtain ⟨high, poles⟩ := forall_and.1 conditions
  have mem (α) (hα : α ∈ F.support) (k) : multidegree p α k ∈ W :=
    ⟨high k α hα fun l ↦ by grind [upper α hα l], Nat.lt_sub_of_add_lt (upper α hα k)⟩
  refine { degree_le α hα j := (le_self_add.trans_lt (upper α hα j)).le, pole e he := ?_ }
  obtain rfl | ne := eq_or_ne e 0
  · exact hasPoleOrderLE_zero.mono (by simp [poleOrder])
  · obtain ⟨j, ne⟩ : ∃ j, e j ≠ 0 := Function.ne_iff.1 ne
    exact poles j ⟨e, he, ne⟩ mem

end Centre

/-- **Existence of auxiliary polynomials.** Let each `ψ s` be a polynomial map that takes the origin
to a centre `s`. Then for some jet polynomial `Q ≠ 0` in `N` vectors each pull-back `Q ∘ ψ s` has
degree at most `M s` in each vector and poles of order at most `D s - θ ∑ e⁺ + M s ∑ e⁻`
(`poleOrder`, read for `θ ≤ M s`) along `x = u ^ e w` for `|e j| < p` (`IsAuxiliary`). Here `m ≠ 0`
and `B > 0`. The parameters are degrees:

* the margin `i` is here a degree, and the weight `i p ^ m` is at least half the unit `B`;
* the unknowns are the monomials of degree below `c` in each vector, and the degrees of `ψ s`
  are so small that it takes them to degrees below `M s - i` (`degree_lt`).

The hypothesis `few` is that of Siegel's lemma, in expected sizes. On the right are the unknowns. On
the left, at the centre `s`, the term with `E` forbids the monomials of degree at most `θ + i` in
some vector, and the term with the upper tail `m exp (-β D s p ^ m)` bounds the poles
(`costLE_isAuxiliary`). This tail is at most `2 ^ (-n)` if `m = 2 ^ l` and `D s p ^ m ≥ (l + n) B`
(`tailBound_le_one_div_two_pow`). For abc, `N = 1`, `θ = D s`, `n = 3` and there are two centres, so
it is enough that `2 (E ((D + i) p ^ m + 1) + 4 B / 2 ^ 3) < E (c p ^ m)`
(`Abc.mul_meanDeficit_add_lt`). -/
theorem exists_isAuxiliary (margin : B ≤ 2 * (i * p ^ m))
    {ψ : σ → ι → MvPolynomial ι (WittVector p K)} {D M : σ → ℕ} {c : ℕ}
    (degree_lt : ∀ s j, c * ∑ k, (ψ s k).degreeOf j + i < M s)
    (few : ∑' s, N * ((E ((θ + i) * p ^ m + 1) + 4 * B * tailBound m β (D s * p ^ m : ℕ)) *
      (4 * B + M s * p ^ m) ^ (N - 1)) < E (c * p ^ m) ^ N) :
    ∃ Q : JetRing K ι (m + 1), Q ≠ 0 ∧
      ∀ s, IsAuxiliary p (M s) (poleOrder (D s) θ (M s)) (pullback (m + 1) (ψ s) Q) := by
  -- The costs of the centres add up. Substituting `ψ s` raises neither the level nor a cost.
  have cost := CostLE.forall fun s ↦
    (costLE_isAuxiliary (D := D s) (θ := θ) (M := M s) hB margin m_ne).comp
      (Φ := (pullback _ (ψ s)).toLinearMap) fun _ _ ↦ pullback_mem_weightLE_levelWeight _
  have unknowns : expectedCard (levelWeight p (m + 1)) β
      {α | ∀ j : ι, multidegree p α j < c * p ^ m} = E (c * p ^ m) ^ N := by
    rw [expectedCard_multidegree_lt, Finset.prod_const, Finset.card_univ]
  -- Siegel's lemma gives `Q`. Its degree is below `c` in each vector.
  obtain ⟨Q, mem, ne_zero, poles⟩ :=
    cost.exists_ne_zero_of_lt_expectedCard (by positivity) (by rwa [unknowns, ← add_mul])
  have low (α) (hα : α ∈ Q.support) (j) : multidegree p α j ≤ c * p ^ m := (mem hα j).le
  refine ⟨Q, ne_zero, fun s ↦ poles s fun α hα j ↦ ?_⟩
  -- It remains to bound the weight of `Q ∘ ψ s` in the vector `j`.
  calc multidegree p α j + i * p ^ m
    _ ≤ (c * ∑ k, (ψ s k).degreeOf j + i) * p ^ m := by
        grw [multidegree_pullback_le low hα, add_mul, mul_right_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_right (degree_lt s j) (NeZero.pos _)

end WittJet
