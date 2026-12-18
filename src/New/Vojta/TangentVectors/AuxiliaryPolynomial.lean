import New.Vojta.TangentVectors.Parameters
import New.Vojta.TangentVectors.Jet.Schwarz

/-!
# The auxiliary polynomial of the short tangent theorem

This file constructs, by Siegel's lemma, the auxiliary polynomial whose vanishing drives the proof
of the short tangent theorem. Let `K` be a field of characteristic `p`. A *jet polynomial* is a
polynomial over `K` in the coordinates `X i j`, `0 ≤ j ≤ m`, of Witt vectors `X i`. The coordinate
`X i j` has weight `p ^ j`, and *degree* means weight divided by `p ^ m`. It has a *pole of order at
most `a`* along `X i = u ^ e i * w i`, `e i ∈ ℤ`, if `u₀ ^ (a p ^ m) * Q(u ^ e w)` is a jet
polynomial in `u` and `w`. The form `(∏ dX i) ^ M` has the pole `M - M ∑ e` for `e ≠ 0`, as
`∏ dX i` is then
`u ^ ∑ e` times a form with a simple pole in `u`; in one variable `d(u w)` has no pole and
`d(w / u)` a double one.

The result `ShortTangentParameters.exists_isAuxiliary` gives `Q ≠ 0` of degree at most `M` in each
vector with the poles `M - θ ∑ e⁺ + M ∑ e⁻` for all `e` with `|e i| < p` (`poleOrder`; `e⁺`,
`e⁻ ≥ 0` are the positive and negative parts). Here `m = 2 ^ l`, `M = (l + g) C` and `θ = (l - g) C`
with `g ≪ l`, so this is nearly `M - M ∑ e`; in Lean `l`, `g`, `C`, `θ` are `logJetOrder`,
`degreeGap`, `degreeUnit`, `leastDegree`. After the shear `X ↦ X + c(x)` to the second centre of the
charts, `M` is replaced by the much larger `M' = r C` (`P.degree true`). This costs little, as such
charts are used only where the point has no pole and `-log |u|` is a share `O(1 / r)` of the local
height of the point and the modulus (`localSize`, `ChartAtPlace`). Draw monomials at random by the
Gibbs law (`gibbsMean`). Their weight in
the coordinates `j ≥ 1` concentrates near `l C p ^ m`, and the conditions
(`WittJet.exists_isAuxiliary`) involve only monomials where it is far from this value. So they are
fewer than the unknowns. `Extrapolation` shows that `Q` vanishes to high order.
-/

open MvPolynomial WittJet JetCount Fintype Real
open ENNReal (ofReal)

/-! ### The count of monomials

Give the exponents `α j` of the coordinates `j = 1, …, m` of one Witt vector the probability
proportional to `exp (-β ∑ j p ^ j α j)`; the sum is the *level* of the monomial. In this file
`U = ∑ p ^ j α j` is their weight (`higherWeight`), not the scale of a chart. The term `p ^ j α j`
has mean about `1 / (β j)`. So if `β = log 2 / B` and `m = 2 ^ l`, then `U` is about
`(log m) / β = l B`. A monomial of weight below `c` in the vector has `(c - U)₊` choices for the
exponent of the coordinate `0`; `meanDeficit` is the mean of this number. In this section `B` and
`y` are any natural numbers; later `B = C p ^ m`. -/

namespace JetCount

variable {p m l y B : ℕ} [Fact p.Prime] (hm : m = 2 ^ l) (hB : 0 < B)
include hm hB

/-- **Lower tail.** Take the Gibbs law with `β = log 2 / B` and `m = 2 ^ l`. If `c + 2 p ^ m` lies
`y + 1` units below the typical weight `l B`, then the mean of `(c - U)₊` is at most
`B / 2 ^ 2 ^ y`. -/
theorem meanDeficit_le_div {c : ℕ} (hc : c + 2 * p ^ m + (y + 1) * B ≤ l * B) :
    meanDeficit p m (log 2 / B) c ≤ B / 2 ^ 2 ^ y := by
  -- Write `l = y + 1 + t`, and take the exponent `k = 2 ^ y` in the bound for the lower tail.
  have le : y + 1 ≤ l := le_of_mul_le_mul_right (le_of_add_le_right hc) hB
  obtain ⟨t, rfl⟩ := exists_add_of_le le
  have below : c + 2 * p ^ m ≤ t * B := by lia
  have m_eq : m = 2 * (2 ^ y * 2 ^ t) := hm.trans (by ring)
  calc _ ≤ ofReal (17 / 32 * ((1 / 2) ^ 2 ^ y * B)) :=
        meanDeficit_le_pow_mul hB below (by positivity) (by simp [m_eq])
    _ ≤ ofReal (B / 2 ^ 2 ^ y) := by
        grw [one_div_pow, one_div_mul_eq_div, show (17 / 32 : ℝ) ≤ 1 by norm_num, one_mul]
    _ = _ := by simp [ENNReal.ofReal_div_of_pos]

/-- **The number of unknowns in Siegel's lemma.** Under the same law the mean of `((l + 3) B - U)₊`,
the expected number of monomials of weight below `(l + 3) B` in one vector, is at least `B`. -/
theorem le_meanDeficit : B ≤ meanDeficit p m (log 2 / B) ((l + 3) * B) := by
  -- From `(l + 1) B` on the mean grows at a rate of at least one half.
  grw [← meanDeficit_add_le (n := 1) (y := B) hm hB le_rfl (by lia)]
  simp

end JetCount

/-! ### The conditions -/

namespace LogTangent.ShortTangentParameters

variable {ι ν : Type} [Fintype ι] [Fintype ν] (P : ShortTangentParameters (ν ⊕ ι)) {p : ℕ}
  [Fact p.Prime]

local notation "N" => card (ν ⊕ ι)
local notation "B" => degreeUnit P * p ^ jetOrder P

/-- **Few conditions at each centre.** Let `N = card (ν ⊕ ι)` be the number of Witt vectors and
`B = C p ^ m` the unit of weight (both local notation), `C = degreeUnit`, `m = jetOrder`,
`θ = leastDegree`, and `T C = P.degree s` the degree bound before (`s = false`) or after the shear.
Let `E c = meanDeficit` be the mean of `(c - U)₊` under the Gibbs law with `β = log 2 / B`, for the
weight `U` of the coordinates `1, …, m` of one vector; here `tailBound` is `m / 2 ^ T`. Then
`N (E ((θ + C) p ^ m + 1) + 4 B m / 2 ^ T) (4 B + T B) ^ (N - 1) ≤ B ^ N / 4`.
The left side bounds the expected number of linear conditions at one centre of the charts, a term of
the hypothesis `few` of `WittJet.exists_isAuxiliary`. The factor `N` chooses a vector. The first
summand counts the monomials of degree at most `θ + C` in it, whose coefficients are set to zero;
the second counts the conditions on poles, which involve only `U ≥ T B`. The last factor bounds the
choices in the other `N - 1` vectors. The two centres together give at most `B ^ N / 2`, against at
least `B ^ N` unknowns (`le_meanDeficit`). -/
theorem mul_meanDeficit_add_le (s : Bool) :
    N * ((meanDeficit p P.jetOrder (log 2 / (B : ℕ))
      ((P.leastDegree + P.degreeUnit) * p ^ P.jetOrder + 1) + 4 * (B : ℕ) *
      tailBound P.jetOrder (log 2 / (B : ℕ)) (P.degree s * p ^ P.jetOrder : ℕ)) *
        (4 * (B : ℕ) + P.degree s * p ^ P.jetOrder) ^ (N - 1)) ≤ (B : ℕ) ^ N / 4 := by
  -- Both tails together give at most `(4 + T) B / 2 ^ ϖ`. So the left side is at most
  -- `N ((4 + T) B) ^ N / 2 ^ ϖ`, and `ϖ` is large enough to make this small.
  set T := P.degreeInUnits s
  set β := log 2 / (B : ℕ)
  set c := (P.leastDegree + P.degreeUnit) * p ^ P.jetOrder + 1
  obtain ⟨ϖ, le_pow : ϖ ≤ 2 ^ P.tailExponent, le_T : P.logJetOrder + ϖ ≤ T, count_le⟩ :=
    P.exists_mul_pow_le_two_pow s
  -- The least degree is `g = y + 5` units below `l`, which leaves room for the lower tail.
  have le_B : p ^ P.jetOrder ≤ B := Nat.le_mul_of_pos_left _ P.degreeUnit_pos
  have hB : 0 < B := (NeZero.pos _).trans_le le_B
  have least : P.leastDegree * p ^ P.jetOrder + P.degreeGap * B = P.logJetOrder * B := by
    grind [P.leastDegree_add_eq, M_eq]
  have room : c + 2 * p ^ P.jetOrder + (P.tailExponent + 1) * B ≤ P.logJetOrder * B := by lia
  have one_le : 1 ≤ T := (P.degreeInUnits_mem s).1.trans' (by lia)
  set b : ENNReal := Nat.cast B
  have lower_tail : meanDeficit p P.jetOrder β c ≤ T * b / 2 ^ ϖ :=
    calc _ ≤ b / 2 ^ 2 ^ P.tailExponent := meanDeficit_le_div rfl hB room
      _ ≤ T * b / 2 ^ ϖ := by
          gcongr
          exacts [le_mul_of_one_le_left' (mod_cast one_le), one_le_two]
  -- The degree bound `T` is `ϖ` units above `l`.
  have upper_tail : tailBound P.jetOrder β (P.degree s * p ^ P.jetOrder : ℕ) ≤ 1 / 2 ^ ϖ :=
    tailBound_le_one_div_two_pow rfl hB (by grw [le_T, ← mul_assoc, degree])
  have degree_eq : (P.degree s * p ^ P.jetOrder : ENNReal) = T * (B : ℕ) := mod_cast mul_assoc ..
  replace count_le : (4 * (N * (4 + T) ^ N) : ENNReal) ≤ 2 ^ ϖ := mod_cast count_le
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  calc _ ≤ N * ((T * b / 2 ^ ϖ + 4 * b / 2 ^ ϖ) * (4 * b + T * b) ^ (N - 1)) * 4 := by
        grw [lower_tail, upper_tail, mul_one_div, degree_eq]
    _ = b ^ N * (4 * (N * (4 + T) ^ N) / 2 ^ ϖ) := by
        -- The first factor is one more `(4 + T) b`. For `N = 0` both sides are zero.
        rw [← add_mul 4, mul_pow]
        cases N <;> simp [div_eq_mul_inv]
        ring
    _ ≤ b ^ N := by grw [count_le, ENNReal.div_self_le_one, mul_one]

/-- **Existence of the auxiliary polynomial.** Let there be `N` Witt vectors `X i`, and two
polynomial maps `c s`, the centres of the charts: zero, and one of degree at most `H`. Then some jet
polynomial `Q ≠ 0` has this property (`IsAuxiliary`): for each `s`, the polynomial `Q` after the
shear `X ↦ X + c s (x)` has degree at most `M' = P.degree s` in each vector, and for all `|e i| < p`
it has along `X = u ^ e w` a pole in `u` of order at most `P.poleOrder s e`. This is
`M' - θ ∑ e⁺ + M' ∑ e⁻`, with the least degree `θ`. -/
theorem exists_isAuxiliary {K : Type} [Field K] [CharP K p]
    {c : Bool → ν ⊕ ι → MvPolynomial ι (WittVector p K)} (origin : c false = 0)
    (hc : ∀ l, (c true l).totalDegree ≤ P.H) : ∃ Q : JetRing K _ (P.jetOrder + 1), Q ≠ 0 ∧
      ∀ s, IsAuxiliary p (P.degree s) (P.poleOrder s) (pullback _ (graphShear (c s)) Q) := by
  -- Take the unit of degree `C` as the margin, and unknowns of degree below `d = (l + 3) C`.
  classical
  set C := P.degreeUnit
  let d := (P.logJetOrder + 3) * C
  have hC : 0 < C := P.degreeUnit_pos
  have lt_M : d + C < P.M := by
    rw [M_eq]
    lia
  -- At both centres such a polynomial stays below the degree bound by the margin.
  have degree_lt (s j) : d * ∑ l, (graphShear (c s) l).degreeOf j + C < P.degree s := by
    cases s with
    | false =>
      -- At the origin the shear is the identity.
      simpa [origin, graphShear, degreeOf_X] using lt_M
    | true =>
      -- The shear has degree at most `H`, so it multiplies the bound `M` by at most `(N + 1) H`.
      have shear_le (l) : (graphShear (c true) l).totalDegree ≤ P.H :=
        totalDegree_graphShear_le P.H_pos hc l
      have pos : 0 < (N + 1) * P.H := by positivity [P.H_pos]
      calc _ ≤ (d + C) * ((N + 1) * P.H) := by
            grw [degreeOf_le_totalDegree, shear_le, add_mul d, ← Nat.le_mul_of_pos_right C pos]
            gcongr
            simp [add_one_mul]
        _ < P.M * ((N + 1) * P.H) := by gcongr
        _ = P.H * ((N + 1) * (P.logJetOrder + P.degreeGap)) * C := by
            rw [M_eq]
            ring
        _ ≤ P.degree true := by
            grw [P.mul_add_degreeGap_le_jetOrder]
            rfl
  -- Siegel's lemma applies if there are fewer conditions than unknowns.
  have hB : 0 < B := mul_pos hC (NeZero.pos _)
  refine WittJet.exists_isAuxiliary hB (NeZero.ne _) (margin := by lia) degree_lt (few := ?_)
  -- So the counts of `mul_meanDeficit_add_le` at the two centres, at most `B ^ N / 4` each, must
  -- sum to less than the expected number of monomials of degree below `d`, at least `B ^ N`.
  calc _ ≤ ∑' _ : Bool, ((B : ℕ) : ENNReal) ^ N / 4 := tsum_le_tsum P.mul_meanDeficit_add_le
    _ < ((B : ℕ) : ENNReal) ^ N := by
        rw [tsum_bool, ← ENNReal.add_div, ENNReal.div_lt_iff (by simp) (by simp)]
        exact mod_cast by linarith [pow_pos hB N]
    _ ≤ meanDeficit p P.jetOrder (log 2 / (B : ℕ)) (d * p ^ P.jetOrder) ^ N := by
        grw [mul_assoc, ← le_meanDeficit rfl hB]

end LogTangent.ShortTangentParameters
