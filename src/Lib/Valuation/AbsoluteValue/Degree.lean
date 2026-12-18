import Lib.Valuation.AbsoluteValue.Basic

/-!
# The degree of a function of the places

This file defines the degree of an Arakelov divisor in a way that covers fields of numbers and
fields of functions at once, without summing over places. A *system of places* of a field `Ω`
(`PlaceSystem`) is a family of absolute values `|·|_w` with a function `∞ ≥ 0` of the place `w`, the
divisor at infinity. A real function `F` of the place is regarded as a divisor, and a *section* of
it is an `x ≠ 0` with `log |x|_w ≤ F w` at all places. We say that `F` has *degree at most `a`*
(`DegreeLE`) if `b ∞ - F` has a section for every `b > a`.

Such bounds add, by multiplying sections, and for algebraically closed `Ω` they can be multiplied by
rational `r ≥ 0`, by taking roots. If no negative multiple of `∞` has a section
(`HasProductFormula`), then lower bounds (`DegreeGE`) lie below upper ones, and a number that is
both is the degree of `F` (`HasDegree.degree_eq`). This is applied to numbers in
`Lib.NumberField.Place.Degree` and to functions in `Lib.GeometricField.PlaceSum`.

Reference: Lang, Fundamentals of Diophantine Geometry, 1983, ch. 10; Ben Yaacov, Hrushovski,
Globally valued function fields: existential closure, 2022.
-/

open Real

/-- A system of places of a field `Ω`: absolute values indexed by some members of a type `P`, with a
nonnegative function of the place, the divisor at infinity, which serves as the unit of degree. For
the algebraic numbers this function is `1` at the complex places and `0` at the `p`-adic ones; for
the algebraic closure of `k(t)` it is `log⁺ |t|`. -/
structure PlaceSystem (Ω P : Type) [Field Ω] where
  /-- The members of `P` that count as places. -/
  IsPlace : P → Prop
  /-- The absolute value of a place. -/
  abs : P → AbsoluteValue Ω ℝ
  /-- The size at a place of the divisor at infinity. -/
  infinity : P → ℝ
  infinity_nonneg (w : P) : 0 ≤ infinity w

namespace PlaceSystem

variable {Ω P : Type} [Field Ω] (𝒱 : PlaceSystem Ω P) {F G : P → ℝ} {a b : ℝ}

/-- The function `F` of the places has degree at most `a`: for each `b > a` there is `c ≠ 0` with
`F ≤ log |c| + b ∞` at all places, where `∞` is the divisor at infinity. In other words, `1 / c` is
a section of `b ∞ - F`. This imitates the fact that a divisor of positive degree on a curve has a
multiple with a section. -/
def DegreeLE (F : P → ℝ) (a : ℝ) : Prop :=
  ∀ b > a, ∃ c ≠ (0 : Ω), ∀ w, 𝒱.IsPlace w → F w ≤ log (𝒱.abs w c) + b * 𝒱.infinity w

/-- The function `F` has degree at least `a`, that is, `-F` has degree at most `-a`: for each
`b < a` the divisor `F - b ∞` has a section. -/
abbrev DegreeGE (F : P → ℝ) (a : ℝ) : Prop := 𝒱.DegreeLE (-F ·) (-a)

/-- The function `log |c| + a ∞` has degree at most `a`. This includes `c = 0`, as
`log 0 = 0`. -/
theorem degreeLE_log_add (c : Ω) (a : ℝ) :
    𝒱.DegreeLE (fun w ↦ log (𝒱.abs w c) + a * 𝒱.infinity w) a := by
  wlog ne : c ≠ 0
  · simpa [not_not.1 ne] using this 𝒱 1 a one_ne_zero
  exact fun _ lt ↦ ⟨c, ne, fun w _ ↦
    add_le_add_right (mul_le_mul_of_nonneg_right lt.le (𝒱.infinity_nonneg w)) _⟩

variable {𝒱}

namespace DegreeLE

/-- A bound for the degree of `F` also holds for every function that is at most `F` at all places.
-/
theorem of_le (hF : 𝒱.DegreeLE F a) (le : ∀ w, 𝒱.IsPlace w → G w ≤ F w) : 𝒱.DegreeLE G a :=
  fun _ lt ↦ (hF _ lt).imp fun _ ↦ .imp_right fun bound w hw ↦ (le w hw).trans (bound w hw)

theorem trans_le (hF : 𝒱.DegreeLE F a) (le : a ≤ b) : 𝒱.DegreeLE F b :=
  fun _ lt ↦ hF _ (le.trans_lt lt)

theorem mono (hF : 𝒱.DegreeLE F a) (le : ∀ w, G w ≤ F w) (le' : a ≤ b) : 𝒱.DegreeLE G b :=
  (hF.of_le fun w _ ↦ le w).trans_le le'

/-- If the degree is at most `b` for every `b > a`, then it is at most `a`. -/
theorem of_forall_gt (hF : ∀ b > a, 𝒱.DegreeLE F b) : 𝒱.DegreeLE F a := fun _ lt ↦
  (exists_between lt).elim fun _ h ↦ hF _ h.1 _ h.2

/-- A limit of bounds for the degree is a bound for the degree. -/
theorem of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hF : ∀ᶠ n in l, 𝒱.DegreeLE F (u n)) (limit : l.Tendsto u (nhds a)) : 𝒱.DegreeLE F a :=
  fun b lt ↦ (hF.and (limit.eventually_lt_const lt)).exists.elim fun _ h ↦ h.1 b h.2

/-- If `F` and `G` have degrees at most `a` and `b`, then `F + G` has degree at most `a + b`. -/
theorem add (hF : 𝒱.DegreeLE F a) (hG : 𝒱.DegreeLE G b) :
    𝒱.DegreeLE (fun w ↦ F w + G w) (a + b) := by
  -- Multiply the two sections.
  intro s lt
  obtain ⟨c, c_ne, left⟩ := hF (a + (s - (a + b)) / 2) (by linarith)
  obtain ⟨d, d_ne, right⟩ := hG (b + (s - (a + b)) / 2) (by linarith)
  refine ⟨c * d, mul_ne_zero c_ne d_ne, fun w hw ↦ ?_⟩
  rw [map_mul, log_mul (by simpa) (by simpa)]
  linarith [left w hw, right w hw]

/-- An upper bound for `F` and a lower bound for `G` give an upper bound for `F - G`. -/
theorem sub (hF : 𝒱.DegreeLE F a) (hG : 𝒱.DegreeGE G b) :
    𝒱.DegreeLE (fun w ↦ F w - G w) (a - b) := by
  simpa only [sub_eq_add_neg] using hF.add hG

/-- Bounds for the degree add over a finite sum of functions. -/
theorem sum {α : Type*} {F : α → P → ℝ} {a : α → ℝ} (h : ∀ i, 𝒱.DegreeLE (F i) (a i))
    (s : Finset α) : 𝒱.DegreeLE (fun w ↦ ∑ i ∈ s, F i w) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using 𝒱.degreeLE_log_add 1 0
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

/-- Subtracting `log |c|` preserves a bound for the degree. -/
theorem sub_log (hF : 𝒱.DegreeLE F a) (c : Ω) :
    𝒱.DegreeLE (fun w ↦ F w - log (𝒱.abs w c)) a := by
  simpa [sub_eq_add_neg] using hF.add (𝒱.degreeLE_log_add c⁻¹ 0)

variable [IsAlgClosed Ω]

/-- Let `Ω` be algebraically closed. If `F` has degree at most `a` and `r ≥ 0` is rational, then
`r * F` has degree at most `r * a`. Rationality is stated as membership in the least subfield of
`ℝ`. -/
theorem const_mul (hF : 𝒱.DegreeLE F a) (r : ℝ) (hr : 0 ≤ r := by positivity)
    (rational : r ∈ (⊥ : Subfield ℝ) := by
      simp +zetaDelta (maxDischargeDepth := 9) [add_mem, sub_mem, mul_mem, div_mem, pow_mem]) :
    𝒱.DegreeLE (fun w ↦ r * F w) (r * a) := by
  -- Raising sections to the power `r` gives the bound `r * b` for each `b > a`; let `b` tend to
  -- `a`.
  obtain ⟨r, rfl : (r : ℝ) = _⟩ := bot_le (a := (Rat.castHom ℝ).fieldRange) rational
  refine of_tendsto (l := nhdsWithin a (.Ioi a)) (eventually_nhdsWithin_of_forall fun b lt ↦ ?_)
    (continuous_const_mul _).continuousWithinAt
  obtain ⟨c, ne, le⟩ := hF b lt
  obtain ⟨d, root⟩ := IsAlgClosed.exists_apply_eq_rpow c r
  refine (𝒱.degreeLE_log_add d (r * b)).of_le fun w hw ↦ ?_
  calc r * F w ≤ r * (log (𝒱.abs w c) + b * 𝒱.infinity w) := by grw [le w hw]
    _ = log (𝒱.abs w d) + r * b * 𝒱.infinity w := by
      rw [root, log_rpow (by simpa), mul_add, mul_assoc]

/-- Let `Ω` be algebraically closed. If `F` has degree at most `a` and `r ≥ 0` is rational, then
`F / r` has degree at most `a / r`. -/
theorem div_const (hF : 𝒱.DegreeLE F a) (r : ℝ) (hr : 0 ≤ r := by positivity)
    (rational : r ∈ (⊥ : Subfield ℝ) := by simp [mul_mem, pow_mem]) :
    𝒱.DegreeLE (F · / r) (a / r) := by
  simpa only [inv_mul_eq_div] using hF.const_mul r⁻¹ (inv_nonneg.2 hr) (inv_mem rational)

/-- Let `Ω` be algebraically closed. Suppose that for each `b > a` there are an integer `n > 0` and
`x ∈ Ω` with `log |x| ≤ n (b ∞ - F)` at all places. Then `F` has degree at most `a`. The case
`x = 0` is allowed: as `log 0 = 0`, it says `F ≤ b ∞`. In the applications `x` comes from
Minkowski's theorem or from Riemann's inequality. -/
theorem of_forall_exists_log_le_mul (sections : ∀ b > a, ∃ n > (0 : ℕ), ∃ x : Ω,
    ∀ w, 𝒱.IsPlace w → log (𝒱.abs w x) ≤ n * (b * 𝒱.infinity w - F w)) : 𝒱.DegreeLE F a := by
  refine of_forall_gt fun b lt ↦ ?_
  obtain ⟨n, pos, x, le⟩ := sections b lt
  have multiple : 𝒱.DegreeLE (n * F ·) (n * b) :=
    (𝒱.degreeLE_log_add x⁻¹ _).of_le fun w hw ↦ by
      rw [map_inv₀, log_inv]
      linarith [le w hw]
  simpa [pos.ne'] using multiple.const_mul (n : ℝ)⁻¹

end DegreeLE

/-- A lower bound for `F` and an upper bound for `G` give a lower bound for `F - G`. -/
theorem DegreeGE.sub (hF : 𝒱.DegreeGE F a) (hG : 𝒱.DegreeLE G b) :
    𝒱.DegreeGE (fun w ↦ F w - G w) (a - b) := by
  simpa only [DegreeGE, neg_sub] using hG.sub hF

/-! ### Bounds from both sides -/

variable (𝒱 F a) in
/-- The function `F` of the places has degree `a`: its degree is at most `a` and at least `a`. For
example, for an algebraic point `x` the function `log max |x i|` has the height of `x` as its
degree. -/
structure HasDegree : Prop where
  upper : 𝒱.DegreeLE F a
  lower : 𝒱.DegreeGE F a

namespace HasDegree

variable (hF : 𝒱.HasDegree F a)
include hF

theorem congr (eq : ∀ w, G w = F w) (eq' : b = a) : 𝒱.HasDegree G b := by rwa [funext eq, eq']

theorem add (hG : 𝒱.HasDegree G b) : 𝒱.HasDegree (fun w ↦ F w + G w) (a + b) where
  upper := hF.upper.add hG.upper
  lower := by simpa only [DegreeGE, neg_add] using hF.lower.add hG.lower

theorem neg : 𝒱.HasDegree (-F ·) (-a) where
  upper := hF.lower
  lower := by simpa [DegreeGE] using hF.upper

/-- Let `Ω` be algebraically closed. Multiplying the function by a rational number `r ≥ 0`
multiplies the degree by `r`. -/
theorem const_mul [IsAlgClosed Ω] (r : ℝ) (hr : 0 ≤ r := by positivity)
    (rational : r ∈ (⊥ : Subfield ℝ) := by simp [mul_mem, pow_mem]) :
    𝒱.HasDegree (r * F ·) (r * a) where
  upper := hF.upper.const_mul r hr rational
  lower := by simpa [DegreeGE] using hF.lower.const_mul r hr rational

end HasDegree

variable (𝒱) in
/-- The function `log |c|` has degree zero. -/
theorem hasDegree_log (c : Ω) : 𝒱.HasDegree (fun w ↦ log (𝒱.abs w c)) 0 where
  upper := by simpa using 𝒱.degreeLE_log_add c 0
  lower := by simpa [DegreeGE] using 𝒱.degreeLE_log_add c⁻¹ 0

/-! ### The product formula -/

variable (𝒱) in
/-- The product formula, as an inequality: no negative multiple of the divisor at infinity has a
section. For numbers this says that a nonzero algebraic integer has a conjugate of absolute value at
least one; for functions, that a nonzero function vanishing at all poles of `t` has a pole. -/
class HasProductFormula : Prop where
  /-- If the zero function has degree at most `a`, then `a ≥ 0`. -/
  nonneg {a : ℝ} : 𝒱.DegreeLE 0 a → 0 ≤ a

variable [𝒱.HasProductFormula]

/-- Under the product formula, if `F` is nonnegative at all places and has degree at most `a`, then
`a ≥ 0`. -/
theorem DegreeLE.nonneg (hF : 𝒱.DegreeLE F a) (nonneg : ∀ w, 𝒱.IsPlace w → 0 ≤ F w) : 0 ≤ a :=
  HasProductFormula.nonneg (hF.of_le nonneg)

/-- Under the product formula, lower bounds for the degree lie below upper ones. -/
theorem DegreeGE.le (lower : 𝒱.DegreeGE F a) (upper : 𝒱.DegreeLE F b) : a ≤ b := by
  simpa using (upper.sub lower).nonneg (by simp)

variable (𝒱 F) in
/-- The degree of a function `F` of the places: the infimum of the `a` such that `F` has degree at
most `a`. It is meant for functions whose upper and lower bounds agree
(`HasDegree.degree_eq`). -/
noncomputable def degree : ℝ := sInf {a | 𝒱.DegreeLE F a}

/-- Under the product formula, if `F` has degree `a`, then `degree F = a`. -/
theorem HasDegree.degree_eq (hF : 𝒱.HasDegree F a) : 𝒱.degree F = a :=
  IsLeast.csInf_eq ⟨hF.upper, fun _ ↦ hF.lower.le⟩

/-- Under the product formula, a function with arbitrarily close lower and upper bounds for the
degree has a degree. -/
theorem hasDegree_degree (close : ∀ ε > 0, ∃ a, 𝒱.DegreeGE F a ∧ 𝒱.DegreeLE F (a + ε)) :
    𝒱.HasDegree F (𝒱.degree F) := by
  -- The set of upper bounds is not empty and is bounded below, so it has an infimum.
  obtain ⟨a, lower, upper⟩ := close 1 one_pos
  have infimum : IsGLB {b | 𝒱.DegreeLE F b} (𝒱.degree F) :=
    isGLB_csInf ⟨_, upper⟩ ⟨a, fun _ ↦ lower.le⟩
  refine ⟨.of_forall_gt fun b lt ↦ ?_, .of_forall_gt fun b lt ↦ ?_⟩
  · -- Some upper bound `c` lies below `b`.
    obtain ⟨c, upper, -, c_lt⟩ := infimum.exists_between lt
    exact upper.trans_le c_lt.le
  · -- A lower bound `c` that is close to an upper bound lies above `-b`.
    obtain ⟨c, lower, upper⟩ := close _ (sub_pos.2 lt)
    exact lower.trans_le (by linarith [infimum.1 upper])

end PlaceSystem
