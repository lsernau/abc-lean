import Lib.Elimination.Tactic
import New.Vojta.AuxiliaryPolynomial.Main
import New.Vojta.TangentVectors.Jet.Elimination

/-!
# The parameters of the short tangent theorem

This file fixes the integers in the proof of the short tangent theorem
(`hasBoundedHeightRelation_or_hasShortFamily`) and checks the inequalities between them; the table
below is used in all later files. Siegel's lemma gives an auxiliary polynomial `Q` in the
coordinates `0, …, m` of Witt vectors, `m = 2 ^ l`. It imitates the `M`-th power of the volume form,
but its degree in each variable only lies between a number `θ` and `M`, and the errors of the proof
are proportional to `M - θ`. Why `m` is large: count monomials with the weight `exp (-β ∑ j p ^ j α
j)` on exponents `α`. Then the degree `p ^ j α j` in the coordinate `j` has mean about `1 / (β j)`,
and the total is `(log m + O(1)) / β`. In the unit `log 2 / β` most monomials have degree `l +
O(1)`, so `Q` can avoid the degrees outside `l ± g` for a gap `g` that is small against `l` (see
`New.Vojta.AuxiliaryPolynomial.Main`).

Three inequalities govern the choice, and they are the fields of `ShortTangentParameters`.
`l ≥ 100 k (N + 1) g` makes the errors a share `O(1 / k)` of the main term. The other two make the
avoided monomials so rare that the unknowns outnumber the conditions: high degrees have probability
`2 ^ (-g)`, which must outweigh a power of `l`, and low degrees have probability about
`2 ^ (-2 ^ g)`, which must outweigh a power of `H m`. So `g` and `l` can be taken linear in
`log₂ log₂ H` (`exists_logJetOrder_le`).

## The letters

Given are `N = card κ` (number of variables), `H` (size of the equations `f` of the point) and `k`
(`precision`). In order of size `g ≪ l ≪ m ≤ r ≪ C`. Here `g` is a gap, `y` an exponent and `κ` an
index type; the size `g` of `Main` is `H`. The proof adds one variable for each equation and expands
`Q` about the origin (`s = false`) and, after the shear that adds `f(x)` to the new variables, about
the graph of `f` (`s = true`).

* `g = degreeGap = y + 5`, `y = tailExponent`.
* `l = logJetOrder`, `m = jetOrder = 2 ^ l`: the index of the last Witt coordinate.
* `r = exponentBound = H m`: the bound for the exponents `e` of charts `X = c + U ^ e w`.
* `C = degreeUnit = r ^ 2`: the unit of degrees and pole orders.
* `θ = leastDegree = (l - g) C` and `M = (l + g) C`: the least and the largest degree of `Q`.
* `M' = degree s = T C`, `T = degreeInUnits s`: `M` before the shear, `r C` after it.
* `poleOrder s e = M' - θ ∑ e⁺ + M' ∑ e⁻`: the power of `U` that clears the pole of `Q`.
* `targetOrder j = (N - j) M + 1`: the order to be reached for `j` chosen coordinates.
* `growthScale n`, `atlasSize`: crude bounds; each term is polynomial in `r`.
  `jetDegreeBound = 2 ^ m ^ 3`.

## The inequalities that matter

* `exists_mul_pow_le_two_pow`: few conditions on `Q` (`AuxiliaryPolynomial`).
* `mul_lt_degreeUnit`: the factor `U ^ C` pays for differentiation (`Extrapolation`).
* `mul_degreeGap_lt_M`: the errors are at most the share `1 / (9 k)` of `M` (`Minima`).
* `add_eliminationDegree_lt`: the relation modulo `p` has degree at most `2 ^ m ^ 3`, free of `H`.

The other lemmas are bookkeeping.
-/

open WittJet Fintype

namespace LogTangent

/-- The four integers that determine all parameters of the proof that short tangent vectors exist,
with the inequalities that the proof asks of them. The type `κ` indexes the `N` variables: the
coordinates of the point and one more for each of its equations. The chief parameter is the jet
order `m = 2 ^ l`: the auxiliary polynomial is a polynomial in the coordinates `0, …, m` of Witt
vectors, which play the part of jets of order `m`. -/
structure ShortTangentParameters (κ : Type) [Fintype κ] where
  /-- `H` bounds the degree and the binary logarithm of the `ℓ¹`-norm of the equations. -/
  H : ℕ
  /-- The precision, written `k` in the comments: the vectors found have total log length at most a
  multiple of `J / k`, where `J` bounds the height of the point. -/
  precision : ℕ
  /-- The exponent `y` of the tails: a random monomial (see the head) has degree above `l + y` units
  with probability about `2 ^ (-y)`, and below `l - y - 3` units with probability at most about
  `2 ^ (-2 ^ y)` (`JetCount.meanDeficit_le_div`). The gap `g` is `y + 5` (`degreeGap`). -/
  tailExponent : ℕ
  /-- The binary logarithm `l` of the jet order `m`. -/
  logJetOrder : ℕ
  H_pos : 0 < H
  precision_pos : 0 < precision
  /-- The gap causes errors proportional to `(N + 1) g`. They are a share `O(1 / k)` of the main
  term, which is proportional to `l`. -/
  mul_le_logJetOrder : 100 * precision * ((card κ + 1) * (tailExponent + 5)) ≤ logJetOrder
  /-- The rarity `2 ^ (-y)` of high degrees outweighs the number of the conditions at the origin,
  which in units of degree is a power of `l`. -/
  mul_pow_le : (2 * logJetOrder) ^ (card κ + 1) ≤ 2 ^ tailExponent
  /-- The rarity `2 ^ (-2 ^ y)` of low degrees outweighs the number of the conditions after
  the shear, which in units of degree is a power of `r = H m`. -/
  pow_le : ((H * 2 ^ logJetOrder) ^ 3) ^ (card κ + 1) ≤ 2 ^ 2 ^ tailExponent

namespace ShortTangentParameters

variable {κ : Type} [Fintype κ] (P : ShortTangentParameters κ) (s : Bool)

local notation "N" => card κ

/-- **Parameters exist.** Let `0 < H ≤ 2 ^ (2 ^ L k)` and `k ≥ 3 (N + 1)`. Then there are parameters
of size `H` and precision `k` with `l ≤ 1000 k ^ 2 (N + 1) ^ 2 (L + 1)`: the size enters `l` only
through its double logarithm. -/
theorem exists_logJetOrder_le {H k L : ℕ} (H_pos : 0 < H) (H_le : H ≤ 2 ^ (2 ^ L * k))
    (le_k : 3 * (N + 1) ≤ k) : ∃ P : ShortTangentParameters κ,
      P.H = H ∧ P.precision = k ∧ P.logJetOrder ≤ 1000 * k ^ 2 * (N + 1) ^ 2 * (L + 1) := by
  -- Take `y = (N + 1) b` and the least `l` allowed, where `b` is so large that
  -- `2 ^ b ≥ 3 (N + 1) log₂ (H m)`. Both bounds by tails follow from this inequality.
  let b := 5 * k + L + 10
  let l := 100 * k * ((N + 1) * ((N + 1) * b + 5))
  have l_le : l ≤ 1000 * k ^ 2 * (N + 1) ^ 2 * (L + 1) := by
    have b_le : b + 5 ≤ 10 * k * (L + 1) := by
      unfold b
      nlinarith  -- since `k ≥ 3`
    calc l ≤ 100 * k * (N + 1) ^ 2 * (b + 5) := by lia
      _ ≤ 100 * k * (N + 1) ^ 2 * (10 * k * (L + 1)) := by grw [b_le]
      _ = _ := by ring
  -- The number `2 ^ L k + l` bounds `log₂ (H m)`. Use `N + 1 ≤ k ≤ 2 ^ k` and `L + 1 ≤ 2 ^ L`.
  have l_le_pow : l ≤ 1000 * k ^ 2 * k ^ 2 * 2 ^ L := by
    grw [l_le, show N + 1 ≤ k by omega, Nat.add_one_le_of_lt L.lt_two_pow_self]
  have log_le : (2 ^ L * k + l) * (3 * (N + 1)) ≤ 2 ^ b :=
    calc _ ≤ (2 ^ L * k ^ 4 + 1000 * k ^ 2 * k ^ 2 * 2 ^ L) * k := by
          grw [l_le_pow, le_k, ← Nat.le_self_pow four_ne_zero k]
      _ ≤ k ^ 5 * 2 ^ L * 2 ^ 10 := by lia
      _ ≤ (2 ^ k) ^ 5 * 2 ^ L * 2 ^ 10 := by grw [← k.lt_two_pow_self]
      _ = 2 ^ b := by rw [pow_add, pow_add, pow_mul']
  -- Each of the `N + 1` factors is at most `2 ^ b`, by `log_le`.
  have mul_pow_le : (2 * l) ^ (N + 1) ≤ 2 ^ ((N + 1) * b) := by
    grw [pow_mul', show 2 * l ≤ 2 ^ b by lia]
  have pow_le : ((H * 2 ^ l) ^ 3) ^ (N + 1) ≤ 2 ^ 2 ^ ((N + 1) * b) :=
    calc _ ≤ 2 ^ ((2 ^ L * k + l) * (3 * (N + 1))) := by grw [H_le, ← pow_add, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ 2 ^ b := by grw [log_le]
      _ ≤ _ := by grw [← Nat.le_mul_of_pos_left b (card κ).succ_pos]
  exact ⟨{ H, precision := k, tailExponent := (N + 1) * b, logJetOrder := l, H_pos
           precision_pos := by omega, mul_le_logJetOrder := le_rfl, mul_pow_le, pow_le },
    rfl, rfl, l_le⟩

/-- The degree gap `g = y + 5`. In each variable the monomials of the auxiliary polynomial have
degree between `l - g` and `l + g` units (`degreeUnit`). The construction forbids degrees up to
`l - g + 1 = l - y - 4` units, which are rare. -/
abbrev degreeGap : ℕ := P.tailExponent + 5

/-- The jet order `m = 2 ^ l`, the index of the last Witt coordinate. As the coordinate `j` has
weight `p ^ j`, degrees and orders of vanishing are counted in multiples of `p ^ m`. -/
abbrev jetOrder : ℕ := 2 ^ P.logJetOrder

/-- The bound `r = H m` for the exponents `|e j|` in the substitutions `x j = c j + u ^ e j * w j`
(`MonomialChart`), which write the point `x` at a place `v` near a centre `c` in terms of
`v`-integers `u`, `w j`. The order of `u` is chosen just above `σ / r`, where `σ` (`localSize`) is
the sum of `|ord (x j - c j)|` over the nonzero differences and of `|ord q|` for a modulus `q`,
which stands in for the order of zero. The exponent `e j` is `ord (x j - c j) / ord u` rounded to an
integer. So rounding costs at most `2 σ / r` (`IsChartAt`), and all degrees are at most `r` units.
-/
def exponentBound : ℕ := P.H * P.jetOrder

/-- The *degree unit* `C = r ^ 2`, `r = exponentBound`, for degrees and pole orders of the auxiliary
polynomial. Monomials are drawn at random with the Gibbs weight `exp (-β ∑ j p ^ j α j)`
on exponents `α`, `β = log 2 / (C p ^ m)`; then the degree in the coordinates `j ≥ 1` of a vector
reaches `(l + n) C` with probability at most `2 ^ (-n)`, for the jet order `m = 2 ^ l`. As
`C > 2 (2 H + 3) (r + 1 + m)` (`mul_lt_degreeUnit`), passing from a pole order along `x = u ^ e w`
to a bound for Taylor coefficients costs at most a factor `u ^ C`. -/
def degreeUnit : ℕ := P.exponentBound ^ 2

/-- The bound for the degree in each variable, divided by the unit `C = degreeUnit`, of the
auxiliary polynomial `Q` (`s = false`) or of `Q` after the *shear* (`s = true`). The variables are
the coordinates `x` of the point and one more for each of its equations `f`; the shear adds `f(x)`
to the latter. The bound is `l + g` for `Q`, where `m = 2 ^ l` is the jet order and `g` the gap. The
shear multiplies the total degree by at most `H ≥ deg f`, and `N (l + g) < m` for `N` variables, so
`r = H m` serves in the second case. -/
def degreeInUnits : ℕ := bif s then P.exponentBound else P.logJetOrder + P.degreeGap

/-- The upper bound `T C`, `T = degreeInUnits`, for the degree of the auxiliary polynomial in each
variable, before (`s = false`) or after (`s = true`) the shear along the equations. -/
def degree : ℕ := P.degreeInUnits s * P.degreeUnit

/-- The degree bound `M = (l + g) C` without shear. The poles of the auxiliary polynomial are nearly
those of the `M`-th power of the volume form `dx₁ ∧ ⋯ ∧ dxₙ`. -/
abbrev M : ℕ := P.degree false

/-- The least degree `θ = (l - g) C` in each variable of a monomial of the auxiliary polynomial.
When a variable is replaced by `u ^ e w` with `e > 0`, a monomial of degree at least `θ` in it gains
a factor `u ^ (θ e)`, which lowers the pole order in `u` (`poleOrder`). -/
def leastDegree : ℕ := (P.logJetOrder - P.degreeGap) * P.degreeUnit

/-- The pole order `a(e) = M' - θ ∑ e⁺ + M' ∑ e⁻`, where
`M' = degree s`, `e⁺ = max e 0` and `e⁻ = max (-e) 0`. It is the power of `ū = u₀ ^ p ^ m` that
clears the pole of the auxiliary polynomial along `x = u ^ e w` (`HasPoleOrderLE`). For comparison,
`(∏ dx j) ^ M` is cleared by the power `M - M ∑ e` of `u`. In one variable and without shear,
`a(1) = M - θ = 2 g C` stands against `0`, and `a(-1) = 2 M` agrees. -/
abbrev poleOrder : (κ → ℤ) → ℤ := WittJet.poleOrder (P.degree s) P.leastDegree (P.degree s)

/-- The order `n M + 1`, in units of `p ^ m`, to which the auxiliary polynomial, of degree at most
`M` in each variable, is shown to vanish at the point. Here `n = N - j` counts the variables other
than the `j` chosen coordinates, and so the successive minima other than the `j` least.
Fixing `n` variables at constants costs the order `n M`, and the last unit suffices to eliminate the
Witt coordinates `1, …, m` (`exists_aeval_mem_ball_of_eval_ne_zero`). -/
def targetOrder (j : ℕ) : ℕ := (N - j) * P.M + 1

/-- The sequence of crude bounds whose term `j` is `(X + 2) ^ ((2 ^ (j + 1)) ^ j)`, where
`X = r ^ (3 (N + 1))` and `r = H m`: `polySameDim X` with the exponents `2 ^ (j + 1)` of `slowest`.
Each term is polynomial in `r`, and the term `j` raised to the power `2 ^ (j + 1)` is at most the
term `j + 1` (`GrowthScale`), so a crude bound is given by the index of a term. The term `0` bounds
`N`, `H`, `k`, `m`, `r`, the degree bounds and the number of charts. The indices used later, up to
`17`, are merely large enough. -/
@[irreducible] def growthScale : GrowthScale :=
  GrowthScale.slowest.polySameDim ((P.exponentBound ^ 3) ^ (N + 1))

/-- The term `10` of `growthScale`, at most a fixed power of `r ^ (N + 1)`.
It bounds the number of the
local changes of variables that the proof uses (`tangentAtlas`), the number of their variables, and
the degrees and log norms of their polynomials (`sizeLE_tangentAtlas`). -/
abbrev atlasSize : ℕ := P.growthScale 10

/-- A crude bound, free of `H`, for the degrees of all polynomials in Witt coordinates (jet
polynomials) that the proof estimates (`le_jetDegreeBound`), and of the relation modulo `p` among
chosen coordinates of the point (`add_eliminationDegree_lt`). -/
def jetDegreeBound : ℕ := 2 ^ P.jetOrder ^ 3

/-- The bound `jetDegreeBound ^ (j - 1)` for the degree of the polynomial relation among `j` chosen
coordinates of the point (`hasIntegralPolynomial_tangentAtlas`). The power joins two cases in one
formula: `jetDegreeBound` suffices if `j > 1`, and for one coordinate the degree is `1`. -/
abbrev relationDegree (j : ℕ) : ℕ := P.jetDegreeBound ^ (j - 1)

/-- The number `atlasSize + (D + 1) ^ (3 (j + 2))`, `D = relationDegree j`. It bounds the width
(`Atlas.width`, a count of variables, charts and their coordinates) of the tangent atlas extended by
the charts that turn a relation modulo `p` among `j` coordinates into a true one
(`Atlas.hasBoundedHeightRelation`). These have a width cubic in the number, at most `(D + 1) ^ j`,
of monomials of degree at most `D`; the factor `(D + 1) ^ 2` under the cube absorbs lower terms. -/
abbrev width (j : ℕ) : ℕ := P.atlasSize + ((P.relationDegree j + 1) ^ (j + 2)) ^ 3

/-! ### Inequalities between the parameters -/

/-- `l` is large against `N` and `g`: `400 (N + 1) + g ≤ l`. -/
theorem mul_add_degreeGap_le_logJetOrder : 400 * (N + 1) + P.degreeGap ≤ P.logJetOrder := by
  grw [← P.mul_le_logJetOrder, ← P.precision_pos.nat_succ_le]
  lia

theorem jetOrder_le_exponentBound : P.jetOrder ≤ P.exponentBound := Nat.le_mul_of_pos_left _ P.H_pos

/-- `l` is small against `2 ^ y`, by `mul_pow_le`. -/
theorem logJetOrder_mul_le : 2 * P.logJetOrder * (N + 1) ≤ 2 ^ P.tailExponent :=
  (Nat.mul_le_pow (by grind [P.mul_add_degreeGap_le_logJetOrder]) _).trans P.mul_pow_le

/-- The jet order is much larger than `2 ^ y`. -/
theorem two_pow_mul_two_pow_le {j : ℕ} (hj : j ≤ 400) : 2 ^ j * 2 ^ P.tailExponent ≤ P.jetOrder :=
  (pow_add ..).ge.trans <| Nat.pow_le_pow_right two_pos <| by
    grind [P.mul_add_degreeGap_le_logJetOrder]

/-- The jet order is much larger than `N`. -/
theorem mul_add_one_le_jetOrder : 400 * (N + 1) ≤ P.jetOrder := by
  linarith [P.mul_add_degreeGap_le_logJetOrder, P.logJetOrder.lt_two_pow_self]

theorem exponentBound_pos : 0 < P.exponentBound :=
  P.logJetOrder.two_pow_pos.trans_le P.jetOrder_le_exponentBound

theorem two_le_exponentBound : 2 ≤ P.exponentBound := by
  grind [P.mul_add_one_le_jetOrder, P.jetOrder_le_exponentBound]

theorem degreeUnit_pos : 0 < P.degreeUnit := pow_pos P.exponentBound_pos 2

theorem M_eq : P.M = (P.logJetOrder + P.degreeGap) * P.degreeUnit := rfl

/-- `θ + 2 g C = M`: the subtraction in the definition of `θ` is not truncated. -/
theorem leastDegree_add_eq : P.leastDegree + 2 * P.degreeGap * P.degreeUnit = P.M := by
  rw [leastDegree, ← add_mul, M_eq]
  grind [P.mul_add_degreeGap_le_logJetOrder]

/-- The total degree of the auxiliary polynomial, and one variable more, stay below `m` units. -/
theorem mul_add_degreeGap_le_jetOrder : (N + 1) * (P.logJetOrder + P.degreeGap) ≤ P.jetOrder := by
  grw [← P.two_pow_mul_two_pow_le (j := 0) (by norm_num), ← P.logJetOrder_mul_le]
  nlinarith [P.mul_add_degreeGap_le_logJetOrder]

theorem degreeInUnits_mem :
    P.degreeInUnits s ∈ Set.Icc (P.logJetOrder + P.degreeGap) P.exponentBound := by
  have le : P.logJetOrder + P.degreeGap ≤ P.exponentBound := by
    nlinarith [P.mul_add_degreeGap_le_jetOrder, P.jetOrder_le_exponentBound]
  cases s <;> simpa [degreeInUnits]

theorem M_pos : 0 < P.M := Nat.mul_pos (Nat.succ_pos _) P.degreeUnit_pos

theorem M_le_degree : P.M ≤ P.degree s := Nat.mul_le_mul_right _ (P.degreeInUnits_mem s).1

theorem degree_le_mul : P.degree s ≤ P.exponentBound * P.degreeUnit :=
  Nat.mul_le_mul_right _ (P.degreeInUnits_mem s).2

theorem leastDegree_le_degree : P.leastDegree ≤ P.degree s :=
  le_of_add_le_left (P.leastDegree_add_eq.trans_le (P.M_le_degree s))

/-- `2 (2 H + 3) (r + 1 + m) < C` for `r = exponentBound` and `C = degreeUnit`. So on discs of
radius `|u| ^ (C / 2)` a substitution `x = c + u ^ e w` is close to its differential
(`VanishesToOrder.clearsPoles`). -/
theorem mul_lt_degreeUnit : 2 * (2 * P.H + 3) * (P.exponentBound + 1 + P.jetOrder) < P.degreeUnit :=
  calc _ ≤ 2 * (5 * P.H) * (3 * P.exponentBound) := by
        gcongr <;> grind [P.H_pos, P.jetOrder_le_exponentBound, P.exponentBound_pos]
    _ = P.H * 30 * P.exponentBound := by ring
    _ < P.H * P.jetOrder * P.exponentBound := by
        gcongr <;> grind [P.H_pos, P.mul_add_one_le_jetOrder, P.exponentBound_pos]
    _ = P.degreeUnit := (sq _).symm

/-- **The degree exceeds the errors.** The auxiliary polynomial imitates `(∏ dx j) ^ M`, but its
degree in a variable may be as low as `θ`. This and the rounding of exponents cost
`M - θ + 2 C = (2 g + 2) C` for each of `N` coordinates; the scale `U`, with the factor `U ^ C` of
the multiplier, costs no more (`IsChartAt.mul_localLogCovolume_le`). We have
`k (9 E + 2) < M` for the total `E = (N + 1) (2 g + 2) C`; the numerals are those of
`LargeMinimaBasis.placeAverage_le` and `LargeMinimaBasis.coeffBound_le`. -/
theorem mul_degreeGap_lt_M :
    P.precision * (9 * ((N + 1) * ((2 * P.degreeGap + 2) * P.degreeUnit)) + 2) < P.M := by
  -- In units of `C ≥ 1` this is `mul_le_logJetOrder`, as `9 (2 g + 2) + 2 ≤ 100 g`.
  grw [M_eq, ← P.mul_le_logJetOrder]
  lia [Nat.le_mul_of_pos_right P.precision P.degreeUnit_pos, P.degreeUnit_pos]

/-- **The conditions on the auxiliary polynomial are few.** Let `T` be its degree in units. The
number `4 N (4 + T) ^ N`, which counts them in `mul_meanDeficit_add_le`, is at most
`2 ^ ϖ` for some `ϖ` that is at most `2 ^ y`, the exponent of the lower tail, and at most
`T - l`, that of the upper tail. -/
theorem exists_mul_pow_le_two_pow : ∃ ϖ ≤ 2 ^ P.tailExponent,
    P.logJetOrder + ϖ ≤ P.degreeInUnits s ∧ 4 * (N * (4 + P.degreeInUnits s) ^ N) ≤ 2 ^ ϖ := by
  -- The left side is a product of `N + 1` factors, `4 N` and `4 + T`. Each is at most `2 l` without
  -- shear and `r ^ 3` with shear, and the fields `mul_pow_le` and `pow_le` bound these powers.
  have le_pow {T c : ℕ} (le : 4 * N + (4 + T) ≤ c) : 4 * (N * (4 + T) ^ N) ≤ c ^ (N + 1) := by
    grw [← mul_assoc, pow_succ', le_of_add_le_right le, le_of_add_le_left le]
  have le_l : 400 * (N + 1) + P.degreeGap ≤ P.logJetOrder := P.mul_add_degreeGap_le_logJetOrder
  cases s with
  | false =>
    -- Here `T = l + g = l + y + 5`. Take `ϖ = y`.
    refine ⟨P.tailExponent, Nat.lt_two_pow_self.le, by simp [degreeInUnits], ?_⟩
    calc 4 * (N * (4 + (P.logJetOrder + P.degreeGap)) ^ N)
      _ ≤ (2 * P.logJetOrder) ^ (N + 1) := le_pow (by omega)
      _ ≤ 2 ^ P.tailExponent := P.mul_pow_le
  | true =>
    -- Here `T = r`. Take `ϖ = 2 ^ y`.
    have l_lt : P.logJetOrder < 2 ^ P.tailExponent := P.logJetOrder_mul_le.trans_lt' (by lia)
    have le_r : P.logJetOrder + 2 ^ P.tailExponent ≤ P.exponentBound :=
      calc _ ≤ 2 ^ 1 * 2 ^ P.tailExponent := by omega
        _ ≤ P.jetOrder := P.two_pow_mul_two_pow_le (by norm_num)
        _ ≤ P.exponentBound := P.jetOrder_le_exponentBound
    have sum_le : 4 * N + (4 + P.exponentBound) ≤ P.exponentBound ^ 3 :=
      calc _ ≤ P.exponentBound * 3 := by omega
        _ ≤ _ := Nat.mul_le_pow (by omega) 3
    exact ⟨2 ^ P.tailExponent, le_rfl, le_r, (le_pow sum_le).trans P.pow_le⟩

/-! ### Crude bounds by the terms of `growthScale` -/

theorem pow_le_growthScale_zero : (P.exponentBound ^ 3) ^ (N + 1) ≤ P.growthScale 0 := by
  simp [growthScale, GrowthScale.le_polySameDim]

theorem degree_le_growthScale_zero : P.degree s ≤ P.growthScale 0 := by
  grw [← P.pow_le_growthScale_zero, ← Nat.le_self_pow (card κ).succ_ne_zero, P.degree_le_mul,
    degreeUnit, ← pow_succ']

theorem degreeUnit_le_growthScale_zero : P.degreeUnit ≤ P.growthScale 0 :=
  (Nat.le_mul_of_pos_left _ P.exponentBound_pos).trans (P.degree_le_growthScale_zero true)

theorem exponentBound_le_growthScale_zero : P.exponentBound ≤ P.growthScale 0 :=
  (Nat.le_self_pow two_ne_zero _).trans P.degreeUnit_le_growthScale_zero

theorem H_le_growthScale_zero : P.H ≤ P.growthScale 0 :=
  (Nat.le_mul_of_pos_right _ P.logJetOrder.two_pow_pos).trans P.exponentBound_le_growthScale_zero

theorem jetOrder_le_growthScale_zero : P.jetOrder ≤ P.growthScale 0 :=
  P.jetOrder_le_exponentBound.trans P.exponentBound_le_growthScale_zero

theorem card_le_growthScale_zero : N ≤ P.growthScale 0 := by
  grind [P.mul_add_one_le_jetOrder, P.jetOrder_le_growthScale_zero]

/-- The point has at most `growthScale 0` coordinates, as they are among the `N` variables. -/
theorem card_right_le_growthScale_zero {ν ι : Type} [Fintype ν] [Fintype ι]
    (P : ShortTangentParameters (ν ⊕ ι)) : card ι ≤ P.growthScale 0 :=
  (card_le_of_embedding .inr).trans P.card_le_growthScale_zero

theorem precision_le_growthScale_zero : P.precision ≤ P.growthScale 0 :=
  (P.degree_le_growthScale_zero false).trans' (P.mul_degreeGap_lt_M.le.trans' (by lia))

theorem targetOrder_le_growthScale_two (j : ℕ) : P.targetOrder j ≤ P.growthScale 2 := by
  grw [targetOrder, Nat.sub_le]
  small [P.card_le_growthScale_zero, P.degree_le_growthScale_zero false]

/-- With exponents of absolute value at most `r`, the pole order has absolute value at most
`growthScale 3`. -/
theorem natAbs_poleOrder_le {e : κ → ℤ} (he : ∀ j, (e j).natAbs ≤ P.exponentBound) :
    (P.poleOrder s e).natAbs ≤ P.growthScale 3 := by
  -- The numbers `M = degree s`, `r` and `N` have level `0`, and each operation costs one level.
  calc _ ≤ P.degree s + P.exponentBound * (N * P.degree s) :=
        WittJet.natAbs_poleOrder_le (P.leastDegree_le_degree s) he
    _ ≤ _ := by
      small [P.card_le_growthScale_zero, P.degree_le_growthScale_zero s,
        P.exponentBound_le_growthScale_zero]

/-- Each term of `growthScale` is at most a power of `r ^ (3 (N + 1))` whose exponent depends only
on the index. -/
theorem growthScale_le_pow (s : ℕ) :
    P.growthScale s ≤ ((P.exponentBound ^ 3) ^ (N + 1)) ^ 2 ^ (1 + (s + 1) * s) := by
  have two_le : 2 ≤ (P.exponentBound ^ 3) ^ (N + 1) :=
    Nat.one_lt_pow (card κ).succ_ne_zero (Nat.one_lt_pow three_ne_zero P.two_le_exponentBound)
  rw [pow_add 2, pow_one, pow_mul _ 2, pow_mul 2, growthScale, GrowthScale.slowest]
  exact Nat.pow_le_pow_left (show _ + 2 ≤ _ by nlinarith only [two_le]) _

/-! ### The bound `jetDegreeBound` -/

/-- The term `17` of `growthScale`, the largest in use, is at most `2 ^ m`. This is where `H` leaves
the bounds: the term is a fixed power of a number below `2 ^ 2 ^ g`, and `2 ^ g` is much smaller
than `m`. -/
theorem growthScale_le_two_pow_jetOrder : P.growthScale 17 ≤ 2 ^ P.jetOrder := by
  grw [P.growthScale_le_pow, exponentBound, P.pow_le, ← pow_mul',
    P.two_pow_mul_two_pow_le (by norm_num)]

/-- Numbers up to `growthScale 17` are at most `jetDegreeBound`. -/
theorem le_jetDegreeBound {c : ℕ} (hc : c ≤ P.growthScale 17 := by small) : c ≤ P.jetDegreeBound :=
  hc.trans <| P.growthScale_le_two_pow_jetOrder.trans <|
    Nat.pow_le_pow_right two_pos (Nat.le_self_pow three_ne_zero _)

/-- Eliminating the coordinates `1, …, m` of `j` Witt vectors from a polynomial of total degree at
most `N M`, `j ≤ N`, gives a relation of degree at most
`d = eliminationDegree (j (m + 1)) (N M + 1)`. Even `atlasSize + d` is less than
`jetDegreeBound = 2 ^ m ^ 3`, as `d` is a product of less than `m ^ 2` factors, each at most
`2 ^ m`. -/
theorem add_eliminationDegree_lt {j : ℕ} (hj : j ≤ N) :
    P.atlasSize + eliminationDegree (j * (P.jetOrder + 1)) (N * P.M + 1) < P.jetDegreeBound := by
  -- The degree `d` is a power `β ^ E`, and `atlasSize + β ≤ 2 ^ m`.
  let β := j * (P.jetOrder + 1) * (N * P.M + 1) + 2
  let E := j * (P.jetOrder + 1) + 2
  have N_le := P.card_le_growthScale_zero
  have base_le : P.atlasSize + β ≤ P.growthScale 17 := by
    small [hj.trans N_le, P.jetOrder_le_growthScale_zero, P.degree_le_growthScale_zero false]
  calc _ ≤ P.atlasSize ^ E + β ^ E := Nat.add_le_add_right (Nat.le_self_pow (by omega) _) _
    _ ≤ (P.atlasSize + β) ^ E := pow_add_pow_le bot_le bot_le (by omega)
    _ ≤ 2 ^ (P.jetOrder * (j * (P.jetOrder + 1) + 2)) := by
        grw [base_le, P.growthScale_le_two_pow_jetOrder, pow_mul]
    _ < P.jetDegreeBound := Nat.pow_lt_pow_right one_lt_two <| by
        have le_m : j + 400 ≤ P.jetOrder := by grind [P.mul_add_one_le_jetOrder]
        nlinarith [Nat.mul_le_mul_left (P.jetOrder ^ 2) le_m]

/-- For `j ≤ N` chosen coordinates the exponent `width j ^ 18` that the Witt vanishing theorem asks
for is at most `2 ^ m ^ 5`, `m = jetOrder`. Here `width j` bounds the number of variables and
charts. -/
theorem width_pow_le {j : ℕ} (hj : j ≤ N) : P.width j ^ 18 ≤ 2 ^ P.jetOrder ^ 5 := by
  -- Both terms of the width are at most `d ^ E`, for `d = jetDegreeBound = 2 ^ m ^ 3`.
  set d := P.jetDegreeBound
  let E := (N + 1) * ((N + 2) * 3)
  have two_le : 2 ≤ d := P.le_jetDegreeBound
  have size_le : P.atlasSize ≤ d ^ E :=
    P.le_jetDegreeBound.trans (Nat.le_self_pow (by positivity) d)
  have degree_le : P.relationDegree j + 1 ≤ d ^ (N + 1) := Nat.pow_lt_pow_right two_le (by omega)
  have exponent_le : (E + 1) * 18 ≤ P.jetOrder ^ 2 := by
    grw [← P.mul_add_one_le_jetOrder]
    lia
  calc _ ≤ (d ^ E * 2) ^ 18 := by
        grw [width, size_le, degree_le, hj, ← pow_mul, ← pow_mul, mul_two]
    _ ≤ d ^ P.jetOrder ^ 2 := by grw [two_le, ← pow_succ, ← pow_mul, exponent_le]
    _ = 2 ^ P.jetOrder ^ 5 := by rw [show 5 = 3 + 2 from rfl, pow_add, pow_mul, ← jetDegreeBound]

end ShortTangentParameters

end LogTangent
