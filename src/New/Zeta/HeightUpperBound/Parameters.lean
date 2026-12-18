import New.Zeta.HeightUpperBound.Charts

/-!
# The parameters of the upper bound for heights

This file fixes the constants of the upper bound for heights in the Castelnuovo–Severi inequality
(CS) and compares their sizes. `X` is a `FiltrationCone` over a number field `L ∋ √-1`. A random
vector `V` over `𝓞 L`, with coordinates `κ`, has the point `𝓘(V)`, whose squared norm is the
entropy, and the digit points `ζ_a(V)`, where the digit `j` has the weight `a j μ` at `μ > 0`
(Glossary in `Main`). The constants (`HeightBoundParameters`) are an auxiliary unramified prime `Q`,
which grows and is not the fixed `Q` of CS, integers `w`, `n`, a scale `ϖ` and a root `I` of `-1`.
* `V` has size about `Q ^ R`, `R = w n`, and `a j μ = 0` for `j ≥ n` or `μ > ϖ`. In CS the size is
  `e ^ z`, so `z ≈ R log Q`, and `ϖ` is of the order of the upper ends of the windows.
* Heights: the main term `R log Q ∑ ∫ a dμ` has the order `w ℓ` if the integral has the order `ϖ n`
  for each coordinate; here `ℓ = ϖ · #κ · n² log Q` is the error term. So `w` is taken large.
* Masses, that is, inner products with `𝓘`, have the order `#κ · n`. The product formula at `Q`
  turns a mass `#κ · n / Q` into the height `ℓ` at most (`log_mul_le_heightErrorTerm`).
* Errors have one scale `e_j = √(#κ · n / Q ^ j)` (`errorUnit`). Distances are bounded by multiples
  of `e = e_w`. As `w ≥ 3`, the errors `e²` and `‖𝓘‖ e` that this causes in masses are at most
  `e_1² = #κ · n / Q`. A distance `σ = e_(3 w)` is negligible, as `‖𝓘‖ σ` is small against `e²`. As
  `n ≥ Q ^ (6 w + 2)`, a carry is small against `σ`, and `√n` digits are small against `σ²`.
* Sides `Q ^ (R + b n)` of cubes: a tree goes from `b = 9` to `b = 8` in `n` steps, and each of
  `Tents`, `Jets` and `Integers` spends a factor `Q ^ (2 n)`, down to `b = 2`.

Main results: the mass of the *roof* `μ / ϖ` lies near `ϖ` (`profileInner_le`), and uniform
points of a cube have full norm for it (`hasIsometricDigits_cubePoint`).
-/

open Function Set Discrete NumberField ModP FiltrationCone ModP.DigitProfile LatticeBox
  MeasureTheory
open Fintype (card)
open SplittingHoms (intCoordinates)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

/-- The constants in the upper bound for the height of a digit point `ζ_a(V)` (see the head of the
file): a prime `Q` unramified in `L`; integers `w`, `n` such that `V` has entries of size about
`Q ^ (w n)` and the weights `a j μ` vanish for `j ≥ n`; and a scale `ϖ` such that they vanish for
`μ > ϖ`. The inequalities make the errors in distances small, and their numerals are crude. For a
large `y` think of `y < Q ≤ y²`, `w ≈ y / (16 log Q)` and `n ≥ exp y`. -/
structure HeightBoundParameters (L : Type) [Field L] [NumberField L] where
  /-- The prime at which the product formula is applied; all sizes are powers of it. It is not the
  number `Q` in the statement of the Castelnuovo–Severi inequality and in `HeightLowerBound`. -/
  Q : ℕ+
  /-- The integers have size about `Q ^ (w n)`, and the relative error in masses is `Q ^ (-w)`. -/
  w : ℕ
  /-- A bound for the number of digits of the profiles; also the number of steps of a tree. -/
  n : ℕ
  /-- The upper limit for the real parameter `μ`: the weights `a j μ` vanish for `μ > ϖ`. As the
  height bound is an integral for `dμ`, its error term is proportional to `ϖ`. -/
  ϖ : ℝ≥0
  /-- The square root of `-1` at which the fibres of the Harder–Narasimhan filtrations are taken. -/
  I : 𝓞 L
  I_sq : I ^ 2 = -1
  prime : Nat.Prime Q
  /-- The prime `Q` is unramified in `L`. -/
  not_dvd : ¬(Q : ℤ) ∣ discr L
  ϖ_pos : 0 < ϖ
  le_Q : (1000 : ℝ) ≤ Q
  three_le_w : 3 ≤ w
  /-- The entropy of a coordinate is at most `n Q` (`mul_log_le_mul`). -/
  mul_log_le : (w + 9) * Real.log Q ≤ Q
  /-- The number of digits is so large that `√n` of them are negligible
  (`mul_sqrt_le_errorUnit_sq`). -/
  pow_le_n : Q ^ (2 * (3 * w + 1)) ≤ n

namespace HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] (S : HeightBoundParameters L)

/-! ### Bounds for the parameters -/

/-- The prime `Q` exceeds `e`. -/
theorem one_le_log_Q : 1 ≤ Real.log S.Q :=
  (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_three, S.le_Q])

/-- There is at least one digit. -/
theorem n_pos : 0 < S.n := S.pow_le_n.trans_lt' (by positivity)

theorem one_le_sqrt : 1 ≤ √S.n := Real.one_le_sqrt.2 (mod_cast S.n_pos)

/-! ### The sizes -/

/-- The exponent `R = w n`. The upper bound concerns the digit points `ζ_a(V)` of random vectors `V`
over `𝓞 L` whose entries have all conjugates of size at most `Q ^ (R + O(n))`. So `R log Q` is the
logarithm of that size to first order; it is the coefficient in the bound `R log Q ∑ ∫ a dμ` for the
height of `ζ_a(V)`. -/
abbrev R : ℕ := S.w * S.n

/-- The modulus `Q ^ (R + b n)`, the side of a cube of integer vectors. Its uniform points have full
norm for the roof (`hasIsometricDigits_cubePoint`). A tree ends at `b = 8`, and the final bound
holds up to the size `Q ^ (R + 2 n)`: each cut and each interpolation loses a factor `Q ^ n`. -/
abbrev cubeSide (b : ℕ) : ℕ := S.Q ^ (S.R + b * S.n)

/-- The step from one cube to the next has room for a factor `K ≤ Q ^ n`. -/
theorem mul_cubeSide_le {K : ℝ} (le : K ≤ S.Q ^ S.n) (b : ℕ) :
    K * S.cubeSide b ≤ S.cubeSide (b + 1) := by
  grw [le]
  exact le_of_eq (by push_cast; ring)

/-- A uniform class modulo `Q ^ m` has entropy at most `n Q` if `m ≤ R + 9 n`. No larger modulus
occurs: the longest cube, where a tree begins, has the side `Q ^ (R + 9 n)`. -/
theorem mul_log_le_mul {m : ℕ} (le : m ≤ S.R + 9 * S.n) : m * Real.log S.Q ≤ S.n * S.Q := by
  grw [le]
  push_cast
  linear_combination (S.n : ℝ) * S.mul_log_le

/-! ### Windows and the roof -/

/-- The number `ϖ / Q ^ j`, the lower end of a window for `μ` that consists of `j` intervals of
ratio `Q`. The product formula is applied at the prime `Q`, and Frobenius at `Q` relates the
parameters `μ` and `Q μ`. -/
abbrev lowerEnd (j : ℕ) : ℝ := S.ϖ / S.Q ^ j

/-- The indicator of the *box* of the first `n` digits and `μ` in `(ϖ / Q ^ j, ϖ]`, the top `j`
periods. All profiles live in the box for `j = w` (the default). The product formula at `Q` is read
on the top period, `j = 1`. Little is lost by that: the part with `μ ≤ ϖ / Q` of a profile below
the roof has the mass `n / Q` at most (`profileInner_window_le`). -/
abbrev roofBox (j : ℕ := S.w) : DigitProfile := window S.n (S.lowerEnd j) S.ϖ

/-- The weight `μ / ϖ` for `μ` in `(ϖ / Q ^ w, ϖ]`, and zero elsewhere: one digit of the
`roof`. It is a function of `μ`, not a Harder–Narasimhan slope. -/
def slope : Profile := (S.ϖ⁻¹ • Profile.ramp S.ϖ).indicator (.Ioc (S.lowerEnd S.w) S.ϖ)

/-- The *roof*: the weight `μ / ϖ` (`slope`) on each of the first `n` digits. It is a ceiling for
weights. The height bound concerns profiles below a multiple of it (`HeightLEMainTerm`), and the
points of known height (`Tree.Defs`) give a digit at `μ` the weight `μ / ϖ` or less. -/
abbrev roof : DigitProfile := onLowDigits S.n S.slope

/-- The lower end lies in `(0, ϖ]`. -/
theorem lowerEnd_mem (j) : S.lowerEnd j ∈ Ioc 0 (S.ϖ : ℝ) :=
  ⟨by positivity [S.ϖ_pos], div_le_self (by positivity) (one_le_pow₀ (mod_cast S.Q.pos))⟩

/-- The ends of the window have the ratio `Q ^ j`. -/
theorem pow_mul_lowerEnd (j) : S.Q ^ j * S.lowerEnd j = S.ϖ :=
  mul_div_cancel₀ _ (by positivity)

/-- The box of `n` digits and `(ϖ / Q ^ j, ϖ]` is a sum of `j n` intervals of ratio `Q`. -/
theorem isPeriodSum_roofBox (j) : IsPeriodSum S.Q (j * S.n) (S.roofBox j) := by
  simpa only [mul_comm S.n, pow_mul_lowerEnd] using
    isPeriodSum_window S.prime (S.lowerEnd_mem j).1 S.n j

/-- The value of `slope` as a real number. -/
theorem slope_apply (μ) :
    (S.slope μ : ℝ) = if μ ∈ Ioc (S.lowerEnd S.w) S.ϖ then μ / S.ϖ else 0 := by
  split_ifs with mem
  · simp [slope, Profile.ramp, mem, mem.2, ((S.lowerEnd_mem _).1.trans mem.1).le, inv_mul_eq_div]
  · simp [slope, mem]

/-- The roof is at most one on its digits and its interval. -/
theorem roof_le_roofBox : S.roof ≤ S.roofBox := le_def.2 fun j μ => by
  by_cases j < S.n <;> by_cases μ ∈ Ioc (S.lowerEnd S.w) S.ϖ <;>
    simp [window_apply, slope, Profile.ramp, inv_mul_le_one₀ S.ϖ_pos, *, -mem_Ioc]

/-- The roof is at most one. -/
theorem roof_le_one : S.roof ≤ 1 := S.roof_le_roofBox.trans (window_le_one _ _ _)

/-- The roof vanishes off its digits and its interval. -/
theorem isSupportedIn_roof : S.roof.IsSupportedIn S.roofBox :=
  (isSupportedIn_window ..).of_le S.roof_le_roofBox

/-- Profiles below a multiple of the roof vanish off its digits and its interval. -/
theorem isSupportedIn_of_le_roof {a : DigitProfile} {C : ℝ≥0} (le : a ≤ C • S.roof) :
    a.IsSupportedIn S.roofBox :=
  (S.isSupportedIn_roof.smul C).of_le le

/-- On its digits and its interval the roof is `μ / ϖ`. -/
theorem mul_roof_eq {j μ} (mem : j < S.n ∧ μ ∈ Ioc (S.lowerEnd S.w) S.ϖ) :
    (S.ϖ * S.roof j μ : ℝ) = μ := by
  simp [slope_apply, mem, mul_div_cancel₀, S.ϖ_pos.ne', -mem_Ioc]

/-- The roof is at most `μ / ϖ`. -/
theorem mul_roof_le (j) {μ} (pos : 0 < μ) : (S.ϖ * S.roof j μ : ℝ) ≤ μ := by
  obtain zero | ne := eq_or_ne (S.roof j μ) 0
  · simpa [zero, -onLowDigits_apply] using pos.le
  · exact (S.mul_roof_eq (S.isSupportedIn_roof.mem_box ne)).le

/-- For a profile that lives where the roof `μ / ϖ` does, the inner product with the roof for
`dμ / μ` is the integral for `dμ / ϖ`. -/
theorem logInner_roof {a : DigitProfile}
    (inside : a.IsSupportedIn S.roofBox) :
    logInner a S.roof = lebesgueWeight a / S.ϖ := by
  rw [eq_div_iff (mod_cast S.ϖ_pos.ne'), mul_comm, ← logInner_smul_right]
  exact logInner_eq_lebesgueWeight fun j μ ne => S.mul_roof_eq (inside.mem_box ne)

/-- The window on `m` digits and `(u, v]`, inside the box of the roof, has the inner product
`m (v - u) / ϖ` with the roof if `u ≤ v`. -/
theorem logInner_window_roof {m} {u v : ℝ} (le : m ≤ S.n) (hu : S.lowerEnd S.w ≤ u)
    (hv : v ≤ S.ϖ) : logInner (window m u v) S.roof = m * (max (v - u) 0 / S.ϖ) := by
  rw [S.logInner_roof ((isSupportedIn_window ..).mono le hu hv), ← mul_div_assoc]
  congr
  calc _ = ∫ μ in Ioi 0, (Ioc u v).indicator (fun _ => (m : ℝ)) μ := by
        simp [lebesgueWeight, window_eq_ofCount, tsum_ofCount, indicator_apply]
    _ = _ := by simp [Ioc_inter_Ioi, mul_comm, (S.lowerEnd_mem _).1.le.trans hu]

/-! ### The errors in masses, heights and distances -/

variable (κ : Type) [Fintype κ]

/-- The unit of error `e_j = √(#κ · n / Q ^ j)` at the depth `j`: its square is the share `Q ^ (-j)`
of the mass of `n` digits on the coordinates `κ`. Approximate identities in `X` hold up to a
multiple of `e = e_w` (the default) in distances, and of `e²` in masses, as the mass of a tree below
the window of its cube is of the order `e²` at most. A mass of the order `e_1²` may be lost
when the product formula at `Q` is applied. A distance `e_(3 w)` is *negligible*: it changes masses
by much less than `e²` (`mul_le_errorUnit_sq`). -/
def errorUnit (j : ℕ := S.w) : ℝ := √(card κ * S.n / S.Q ^ j)

/-- The unit of error is a square root. -/
theorem errorUnit_nonneg (j : ℕ := S.w) : 0 ≤ S.errorUnit κ j := Real.sqrt_nonneg _

/-- The unit of error for masses. -/
theorem errorUnit_sq {j} : S.errorUnit κ j ^ 2 = card κ * S.n / S.Q ^ j :=
  Real.sq_sqrt (by positivity)

/-- The unit of error falls as the depth grows. -/
theorem errorUnit_anti {i j} (le : i ≤ j) : S.errorUnit κ j ≤ S.errorUnit κ i := by
  grw [errorUnit, errorUnit, ← le]
  exact mod_cast S.Q.pos

variable {κ} in
/-- Let `a` lie below `C` times the roof. Its mass on `μ ≤ ϖ / Q ^ j` is at most `C e_j²`, since
`∫ (μ / ϖ) dμ / μ` over `(0, ϖ / Q ^ j]` is `Q ^ (-j)` for each of the `#κ · n` digits. -/
theorem profileInner_window_le {a : κ → DigitProfile} {C : ℝ≥0} (le : ∀ k, a k ≤ C • S.roof) (j) :
    profileInner a (fun _ => window S.n (S.lowerEnd S.w) (S.lowerEnd j)) ≤
      C * S.errorUnit κ j ^ 2 := by
  obtain ⟨pos, le_ϖ⟩ := S.lowerEnd_mem j
  have roof : IsCompactlySupported fun _ : κ => S.roof :=
    ⟨(S.lowerEnd_mem _).1, fun _ => S.isSupportedIn_roof⟩
  set χ := window S.n (S.lowerEnd S.w) (S.lowerEnd j)
  calc _ ≤ profileInner (C • fun _ : κ => S.roof) fun _ => χ :=
        profileInner_mono (roof.smul C) le le_rfl
    _ = C * ∑ _ : κ, logInner χ S.roof := by
        rw [profileInner_comm, profileInner_smul_right, profileInner]
    _ ≤ C * ∑ _ : κ, S.n * (S.lowerEnd j / S.ϖ) := by
        grw [S.logInner_window_roof le_rfl le_rfl le_ϖ,
          max_le (sub_le_self _ (S.lowerEnd_mem _).1.le) pos.le]
    _ = _ := by
        rw [errorUnit_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field [S.ϖ_pos.ne']

variable {κ} in
/-- Let `a` lie below `C` times the roof, and let `v ≤ 1` be at most `v'` on `n` digits for `μ` in
the top period `(ϖ / Q, ϖ]`. Then `⟨a, v⟩ ≤ ⟨a, v'⟩ + C #κ · n / Q`, since below `ϖ / Q` a digit of
the roof has the mass `1 / Q` at most. -/
theorem profileInner_le {a : κ → DigitProfile} {C : ℝ≥0}
    (le : ∀ k, a k ≤ C • S.roof) {v v' : DigitProfile} (le_one : v ≤ 1)
    (above : ∀ i < S.n, ∀ μ ∈ Ioc (S.lowerEnd 1) S.ϖ, v i μ ≤ v' i μ) :
    profileInner a (fun _ => v) ≤ profileInner a (fun _ => v') + C * S.errorUnit κ 1 ^ 2 := by
  -- Let `χ` be the indicator of the part of the roof's support below `ϖ / Q`. Then `v ≤ χ + v'`
  -- where `a` lives, and `⟨a, χ⟩ ≤ C e_1²`.
  set l := S.lowerEnd S.w
  let χ (_ : κ) := window S.n l (S.lowerEnd 1)
  have inside (k) := S.isSupportedIn_of_le_roof (le k)
  have split (k i μ) (ne : a k i μ ≠ 0) : v i μ ≤ (χ k + v') i μ := by
    obtain ⟨digit, lower, upper⟩ := (inside k).mem_box ne
    obtain below | beyond := le_or_gt μ (S.lowerEnd 1)
    · exact (le_one i μ).trans (by simp [χ, l, window_apply, *])
    · exact (above i digit μ ⟨beyond, upper⟩).trans le_add_self
  have compact : IsCompactlySupported a := ⟨(S.lowerEnd_mem _).1, inside⟩
  calc _ ≤ profileInner a (χ + fun _ => v') :=
        profileInner_le_profileInner_of_le_on_support compact split
    _ ≤ _ := by grw [profileInner_add_right compact, S.profileInner_window_le le, add_comm]

/-- The error term `ℓ = ϖ · #κ · n² log Q`. Heights are bounded up to a constant times `ℓ`. -/
abbrev heightErrorTerm : ℝ := S.ϖ * (card κ * (S.n ^ 2 * Real.log S.Q))

/-- The product formula at `Q` turns a mass into a height at the rate `R ϖ log Q` or less. At this
rate the mass `e_j² = #κ · n / Q ^ j`, `j > 0`, costs at most the error term:
`R ϖ log Q · e_j² ≤ ℓ`. -/
theorem log_mul_le_heightErrorTerm {j : ℕ} (pos : 0 < j) :
    Real.log S.Q * (S.R * S.ϖ * S.errorUnit κ j ^ 2) ≤ S.heightErrorTerm κ :=
  calc _ = S.R * Real.log S.Q * (S.ϖ * S.errorUnit κ j ^ 2) := by ring
    _ ≤ S.n * S.Q ^ j * (S.ϖ * S.errorUnit κ j ^ 2) := by
        grw [S.mul_log_le_mul le_self_add, ← le_self_pow₀ (mod_cast S.Q.pos) pos.ne']
    _ = S.ϖ * (card κ * (S.n ^ 2 * 1)) := by
        rw [errorUnit_sq]
        field
    _ ≤ _ := by grw [heightErrorTerm, ← S.one_le_log_Q]

/-- The mass of `√n` digits of the roof on each coordinate is small against the square of a
negligible distance. The numerals here and below only leave room for the sum of a few errors. -/
theorem mul_sqrt_le_errorUnit_sq : 1000 * (card κ * √S.n) ≤ S.errorUnit κ (3 * S.w) ^ 2 := by
  have large : S.Q ^ (3 * S.w + 1) ≤ √S.n :=
    Real.le_sqrt_of_sq_le (by rw [← pow_mul']; exact mod_cast S.pow_le_n)
  calc 1000 * (card κ * √S.n)
    _ ≤ S.Q * (card κ * √S.n) := by grw [← S.le_Q]
    _ = card κ * (√S.n * S.Q ^ (3 * S.w + 1)) / S.Q ^ (3 * S.w) := by field
    _ ≤ _ := by grw [large, Real.mul_self_sqrt S.n.cast_nonneg, errorUnit_sq]

/-- Carries are negligible. Here `2 √#κ` (`carryBound`) bounds the root of the entropy of the
multiple of the side that is lost when least residues are added. -/
theorem carryBound_le : 2 * carryBound κ ≤ S.errorUnit κ (3 * S.w) := by
  refine le_of_sq_le_sq ?_ (S.errorUnit_nonneg κ _)
  grw [← mul_sqrt_le_errorUnit_sq, ← S.one_le_sqrt]
  linarith [Real.sq_sqrt (card κ).cast_nonneg, (card κ).cast_nonneg (α := ℝ)]

/-! ### Families on cubes -/

variable {b : ℕ}

variable (b) in
/-- The group `(ℤ / Q ^ (R + b n)) ^ κ`, thought of as the integer points of
`[0, Q ^ (R + b n)) ^ κ`. -/
abbrev Cube : Type := κ → ZMod (S.cubeSide b)

variable (b) in
/-- The least residue of an element of the cube, as a vector of integers of `L`. -/
abbrev cubePoint : S.Cube κ b → κ → 𝓞 L := intCoordinates L κ ∘ leastResidue

variable (X : FiltrationCone L)

section Norm

variable {m : ℕ} (le : m ≤ S.R + 9 * S.n)
include le

/-- Let `Z` be uniform on a cube of side `Q ^ m ≤ Q ^ (R + 9 n)`. Then `‖𝓘(Z)‖ e_i ≤ e_j²` for
depths `2 j + 1 ≤ i` (`errorUnit`). So a distance `e_i` changes the inner product with `𝓘(Z)` by at
most `#κ · n / Q ^ j`. -/
theorem norm_info_mul_errorUnit_le {i j} (room : 2 * j + 1 ≤ i)
    {Z : SampleSpace → κ → ZMod (S.Q ^ m)} (hZ : Uniform Z) :
    ‖info X Z‖ * S.errorUnit κ i ≤ S.errorUnit κ j ^ 2 := by
  -- The entropy is the logarithm of the number of values, at most `n Q` for each coordinate.
  have entropy_le : ‖info X Z‖ ^ 2 ≤ card κ * (S.n * S.Q) := by
    grw [hZ.norm_info_sq, ← S.mul_log_le_mul le]
    simp [Nat.card_fun]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (‖info X Z‖ * S.errorUnit κ i) ^ 2
    _ ≤ card κ * (S.n * S.Q) * (card κ * S.n / S.Q ^ (2 * j + 1)) := by
        grw [mul_pow, entropy_le, S.errorUnit_anti κ room, errorUnit_sq]
        exact S.errorUnit_nonneg κ _
    _ = _ := by
        rw [errorUnit_sq]
        field

-- The family `𝓘`, written `1`, on a cube of side `Q ^ m ≤ Q ^ (R + 9 n)`.
local notation "𝓘" => (1 : CenteredFamily X (κ → ZMod (Q S ^ m)))

/-- For a negligible distance `0 ≤ δ ≤ e_(3 w)` one has `100 δ (‖𝓘‖ + 3 δ) ≤ e²`. So a move by `δ`
changes the inner product with a point within `3 δ` of `𝓘` by at most `e² / 100`. -/
theorem mul_le_errorUnit_sq {δ : ℝ} (nonneg : 0 ≤ δ) (small : δ ≤ S.errorUnit κ (3 * S.w)) :
    100 * (δ * (‖𝓘‖ + 3 * δ)) ≤ S.errorUnit κ ^ 2 := by
  -- As `w ≥ 3`, both `δ ‖𝓘‖` and `δ²` are at most `e_(w + 1)² = e² / Q`.
  have room : 2 * (S.w + 1) + 1 ≤ 3 * S.w := by linarith [S.three_le_w]
  let ε := S.errorUnit κ (S.w + 1)
  have product : ‖𝓘‖ * δ ≤ ε ^ 2 := by
    have hZ := uniform_uniformVariable (κ → ZMod (S.Q ^ m))
    grw [small, ← S.norm_info_mul_errorUnit_le κ X le room hZ, ← CenteredFamily.one_apply hZ,
      CenteredFamily.norm_apply]
    exact CatZeroCone.norm_nonneg _
  have square : δ ^ 2 ≤ ε ^ 2 := by grw [small.trans (S.errorUnit_anti κ (by omega : S.w + 1 ≤ _))]
  have ratio := calc 1000 * ε ^ 2
    _ ≤ S.Q * ε ^ 2 := by grw [← S.le_Q]
    _ = S.errorUnit κ ^ 2 := by
        rw [errorUnit_sq, errorUnit_sq]
        field
  linarith [sq_nonneg ε]

end Norm

variable (b) in
/-- **Cubes are charts.** At a uniform point of a cube of side `Q ^ (R + b n)` the digit points of
profiles that live where the roof does have the norm of these profiles: the roof spans `w` periods
of ratio `Q` on `n` digits, and `R = w n`. -/
theorem hasIsometricDigits_cubePoint :
    HasIsometricDigits X S.roofBox (S.cubePoint κ b) :=
  ⟨fun _ hE => (S.isPeriodSum_roofBox S.w).hasFullNorm_hom
    (uniformMod_leastResidue (pow_dvd_pow _ le_self_add) hE)⟩

end HeightBoundParameters

end HeightUpperBound

