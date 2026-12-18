import New.Zeta.HeightUpperBound.MainTerm
import New.Zeta.HeightUpperBound.Tree.StepHeight
import New.Zeta.HeightUpperBound.Tree.FillsLevel

/-!
# A tree is near a digit point

This file finds the explicit weights from which the upper bound for heights in the
Castelnuovo–Severi inequality for primes starts. `X` is a CAT(0) cone of limits of filtrations over
a number field `L`, with a height. The constants of `Parameters` are an auxiliary prime `Q`, the
size `Q ^ R` of the vectors, a number `n` of digits and an upper end `ϖ` for a parameter `μ > 0`.
The *digit point* `ζ_p(V) ∈ X` of a random vector `V` gives its digit `j` (for residues modulo
powers of a large prime) the weight `p j μ`. A *tree* `y` (`IsTree`) is a point of known height,
made from a uniform vector of residues by taking `n` times a fibre of a Harder–Narasimhan filtration
on `ℙ¹`. Let `p` be `μ / ϖ` on the digits `j < f μ`, with `f` near an explicit piecewise linear
function of `1 / μ` (`level`). Main results, for nondecreasing step weights at most `1 / 2`: `y` is
near `ζ_p` (`dist_tree_le`), so `ζ_p(V)` has height at most `R log Q ∑ ∫ p dμ` up to errors, on
short integer vectors of full norm (`HasFullNorm`) whose number of coordinates is divisible by
`2 ^ n` (`heightLEMainTerm_slope_smul_ofCount`, used in `Tents`). Idea: think of `y` as a function
of `(j, μ)`. Then nearly `p ≤ y` (`Tree.FillsLevel`), `y ≤ 1` (`tree_le_one`) and `∫ y ≤ ∫ p`
(`Tree.Mass`), so `y` is
near `p` in `L²`. In `X` the order is `LeAlong`, the function `1` is the point `𝓘` whose squared
norm is the entropy, `∫ y` is the *mass* `⟪y, 𝓘⟫`, and the last step is `LeAlong.dist_sq_le`.
-/

open Function Set Discrete CatZeroCone NumberField ModP FiltrationCone
  ModP.DigitProfile
open Fintype (card)
open scoped NNReal RealInnerProductSpace

namespace HeightUpperBound.HeightBoundParameters

variable {L κ : Type} [Field L] [NumberField L] {X : FiltrationCone L} [Fintype κ]
  {S : HeightBoundParameters L} {r : ℕ → ℝ≥0} (mono : Monotone r) (hr : ∀ s, (r s : ℝ) ≤ 2⁻¹)
  {f : ℝ → ℕ} (hf : Measurable f)
  (near : ∀ μ, |level r S.n (S.ϖ / μ) - f μ| ≤ 2)
include near

-- The weight `μ / ϖ` on the digits `j < f μ`, for `μ` in `(ϖ / Q ^ w, ϖ]` (`slope`); else zero.
local notation "p" => slope S • ofCount f hf

/-- The weight `μ / ϖ` on the digits `j < f μ` is at most the `roof`, the same weight on the digits
`j < n`, as `f μ ≤ n`. -/
theorem slope_smul_ofCount_le_roof : p ≤ S.roof := le_def.2 fun j μ => by
  by_cases lt : j < f μ <;> simp [ofCount_apply, lt, (le_n_of_near_level near μ).trans_lt']

include mono hr

/-- **A tree is near a digit point.** Let `y` be a family made by `n` Harder–Narasimhan steps of
nondecreasing weights `r s ≤ 1 / 2` (`IsTree`), on vectors modulo `Q ^ (R + 8 n)` with the
coordinates `κ`. Let the integer `f μ` be within `2` of `∑_{s < n} T (r s ϖ / μ) / 2` (`level`),
where `T x = max (1 - 2 dist(x, odd integers)) 0` (`tent`). Let `p` be the weight `μ / ϖ` on the
digits `j < f μ`, for `μ` in `(ϖ / Q ^ w, ϖ]`. Then `y` is within `3 √(#κ · n / Q ^ w)` (three times
`errorUnit`) of the family that sends a uniform vector to the digit point, for `p`, of its least
residues. -/
theorem dist_tree_le [DecidableEq κ] {y} (tree : S.IsTree r S.n y) :
    dist y (digitFamily X (fun _ => p) (S.cubePoint κ 8)) ≤ 3 * S.errorUnit κ := by
  -- Show `x ≤ y ≤ 𝓘` for the digit point `x` and the tree `y`, up to a negligible distance `3 σ`,
  -- and compare the masses.
  set φ := S.cubePoint κ 8
  set x := digitFamily X _ φ
  let σ := S.errorUnit κ (3 * S.w)
  have carry : 2 * carryBound κ ≤ σ := S.carryBound_le κ
  have nonneg : 0 ≤ σ := carry.trans' (by positivity)
  have cap : LeAlong id y ((1 : ℝ≥0) • 1) (3 * σ) := by
    simpa using (tree_le_one tree id).mono (by linarith)
  -- As `p` vanishes from the level plus `2` on, the tree misses at most `σ²` of it
  -- (`missedMass`; for functions, `∫ p (p - y)₊`).
  have p_le := slope_smul_ofCount_le_roof hf near
  have inside := S.isSupportedIn_roof.of_le p_le
  have low (j μ) (ne : p j μ ≠ 0) : j < level r S.n (S.ϖ / μ) + 2 := by
    have lt : (j : ℝ) < f μ := by simp_all [ofCount_apply]
    linarith [neg_le_of_abs_le (near μ)]
  have chart := S.hasIsometricDigits_cubePoint κ 8 X
  have fills : 2 * missedMass p (fun _ => p) φ φ y ≤ (2 * σ) ^ 2 := by
    have missed : missedMass S.roof (fun _ => p) φ φ y ≤ σ ^ 2 := missed_tree_le tree hr p_le low
    -- The weight `p` is below the roof, so less of it is missed.
    grw [chart.missedMass_mono (fun _ => inside) S.isSupportedIn_roof le_rfl p_le, missed]
    linarith [sq_nonneg σ]
  have adds : HasSmallCarry (carryBound κ) φ id φ := (hasSmallCarry_leastResidue id).comp _
  have budget : 2 * carryBound κ + √(2 * missedMass p (fun _ => p) φ φ y) ≤ 3 * σ := by
    linarith [Real.sqrt_le_iff.2 ⟨by positivity, fills⟩]
  have below : LeAlong id x y (3 * σ) :=
    (chart.leAlong_digitFamily inside (p_le.trans S.roof_le_one) adds y).mono budget
  -- Let `A = (∑ r s / 2) log 2` and `e² = #κ · n / Q ^ w`. The mass of `y` is at most `#κ A + e²`,
  -- and that of `x` at least `#κ A - 2 e²`.
  set e := S.errorUnit κ
  let A : ℝ := (∑ s ∈ .range S.n, r s) / 2 * Real.log 2
  have y_mass : ⟪y, 1⟫ ≤ card κ * A + e ^ 2 := inner_tree_one_le tree mono hr (by omega)
  have x_mass : card κ * A ≤ ⟪x, 1⟫ + 2 * e ^ 2 := by
    -- One coordinate: the case `k = 0`, `b = 1` of the moment bound.
    have leaf : A ≤ logMass p + 2 * (S.n / S.Q ^ S.w) := by
      simpa only [zero_add, pow_one] using!
        le_logInner_slope_smul_ofCount hf near (b := 1) (by simp) hr zero_le_one
    have mass : ⟪x, 1⟫ = card κ * logMass p := by
      simpa [profileMass] using chart.inner_digitFamily_one fun _ => inside
    calc card κ * A ≤ card κ * (logMass p + 2 * (S.n / S.Q ^ S.w)) := by grw [leaf]
      _ = ⟪x, 1⟫ + 2 * e ^ 2 := by
          rw [mass, errorUnit_sq]
          ring
  -- The mass is strictly monotone, and the error `σ` is small against `e²`.
  let N := ‖(1 : CenteredFamily X (S.Cube κ 8))‖
  have small : 100 * (σ * (N + 3 * σ)) ≤ e ^ 2 :=
    S.mul_le_errorUnit_sq κ X (m := S.R + 8 * S.n) (by omega) nonneg le_rfl
  refine le_of_sq_le_sq ?_ (by positivity [S.errorUnit_nonneg κ])
  calc dist y x ^ 2
    _ ≤ 2 * (⟪y, 1⟫ - ⟪x, 1⟫) + 11 * (3 * σ * (N + 3 * σ)) := by
        simpa [dist_comm] using cap.dist_sq_le below
    _ ≤ 2 * (3 * e ^ 2) + e ^ 2 := by linarith [y_mass, x_mass, small, sq_nonneg e]
    _ ≤ (3 * e) ^ 2 := by linarith [sq_nonneg e]

variable (X) in
/-- **The height bound for the weights that a tree imitates.** Take nondecreasing weights
`r s ≤ 1 / 2`, and let the integer `f μ` be within `2` of `∑_{s < n} T (r s ϖ / μ) / 2` (`level`),
where `T x = max (1 - 2 dist(x, odd integers)) 0` (`tent`). Let `p` be the weight `μ / ϖ` (`slope`)
on the digits `j < f μ`, on each of `#κ` coordinates, where `2 ^ n ∣ #κ` as each step doubles the
coordinates. Then digit points of `p` of the largest possible norm (`HasFullNorm`) have height at
most `R log Q ∑ ∫ p dμ` up to errors (`HeightLEMainTerm`, with the crude constant `10 ^ 4`), on
vectors of rational integers of size at most `Q ^ (R + 8 n)`. -/
theorem heightLEMainTerm_slope_smul_ofCount (dvd : 2 ^ S.n ∣ card κ) :
    S.HeightLEMainTerm X (10 ^ 4) (fun _ : κ => p) (houseBall (S.cubeSide 8) ⊥) := by
  -- Number the coordinates by the leaves `Λ` of a tree `y`.
  obtain ⟨K, card_eq⟩ := dvd
  obtain ⟨Λ, _, _, y, leaves, tree⟩ := S.exists_isTree X S.n r (S.R + 8 * S.n) K
  refine .of_comp ?_ (Fintype.equivOfCardEq (leaves.trans card_eq.symm)).toEmbedding
    (fun _ => rfl) (by simp)
  -- The height of the tree is at most `R ϖ A log Q` for each leaf, plus `2000 ℓ`. Here
  -- `A = (∑ (r s)² / 2) log 2` is at most `⟨p, roof⟩ + 2 n / Q ^ w`; the last term costs `2 ℓ`.
  let A : ℝ := (∑ s ∈ .range S.n, r s ^ 2) / 2 * Real.log 2
  let ℓ := S.heightErrorTerm Λ
  let D := S.heightMainTerm fun _ : Λ => p
  have leaf : A ≤ logInner p S.roof + 2 * (S.n / S.Q ^ S.w) :=
    le_logInner_slope_smul_ofCount hf near (by simp +contextual) hr le_rfl
  have height ⦃E⦄ (hE : Uniform E) : S.HeightLEUpToError Λ 2002 (y E) D := by
    refine (heightLE_tree tree mono hr le_rfl (by omega) hE).mono
      (by positivity [S.errorUnit_nonneg Λ]) ?_
    calc _ = Real.log S.Q * (S.R * S.ϖ * (card Λ * A)) + 2000 * ℓ := by ring
      _ ≤ D + 2 * (Real.log S.Q * (S.R * S.ϖ * S.errorUnit Λ ^ 2)) + 2000 * ℓ := by
          grw [leaf]
          simp [D, errorUnit_sq, heightMainTerm_apply, profileInner, mul_add, mul_div_assoc,
            mul_left_comm]
      _ ≤ D + (2002 : ℝ≥0) * ℓ := by
          grw [S.log_mul_le_heightErrorTerm Λ (by linarith [S.three_le_w])]
          push_cast
          linarith
  -- The digit point `x` of `p` is within `3` error units of the tree, so it obeys the bound too.
  let x := digitFamily X (fun _ : Λ => p) (S.cubePoint Λ 8)
  have close : dist y x ≤ 3 * S.errorUnit Λ := dist_tree_le mono hr hf near tree
  have moved ⦃E⦄ (hE : Uniform E) : S.HeightLEUpToError Λ (2002 + 3) (x E) D :=
    (height hE).of_dist_le ((y.dist_apply ..).trans_le close)
  -- As `p` lies below the roof, the bound passes from the cube to all shorter vectors.
  have p_le : p ≤ (1 : ℝ≥0) • S.roof := by simpa using slope_smul_ofCount_le_roof hf near
  exact (heightLEMainTerm_of_cube (T := .refl ..) (fun _ => p_le) moved).mono
    (by norm_num) (image_id _).ge

end HeightUpperBound.HeightBoundParameters
