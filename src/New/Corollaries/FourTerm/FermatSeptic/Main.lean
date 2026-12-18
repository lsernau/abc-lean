import New.Corollaries.FourTerm.FermatSeptic.PlaneNonzero

/-!
# Curves of genus at most one on the Fermat surface of degree seven

This is the main file of `FermatSeptic`, the last of five steps; the plan and the glossary are in
`Tangent`, to be read first. The four-term inequality (`FourTerm.Main`) descends on subvarieties of
`∑ xᵢ ^ N = 0` and needs that the lines are its only curves of genus at most one; a Wronskian shows
this for `N ≥ 9`, and this folder gives the key step for `N = 7`. Main result
(`exists_algebraMap_eq_div_of_genus_le_one`): if `x₀⁷ + ⋯ + x₃⁷ = 0` in a function field of genus at
most one over `ℚ̄`, then some `xᵢ / xⱼ`, `i ≠ j`, is constant.

Suppose not. The genus gives a regular vector field and a 2-adic derivative
(`nonempty_curveWithTwoDerivatives`). With them, planes through the tangent lines reduce to one
plane `∑ dₖ xₖ = 0` in characteristic two that contains the reduced curve (`ConstantPlane`; the `dₖ`
are residues of constants `cₖ`). A *form of degree `n`* is here a rational section of `O(n)`
(`forms`). As in the Ahlfors–Schwarz lemma, a nonzero one of negative degree has a pole, that is, it
is unbounded.
1. The quotients `W / B` of the Plücker coordinates of the tangent line by the minors
   `B = xᵢ⁶ cⱼ - xⱼ⁶ cᵢ` have degree `-4` and nearly agree where `B` is large; glued, they have
   poles only at *points of contact*, where the plane is tangent to the surface. For `dₖ ≠ 0` these
   do not all lie on one `s = xₖ² - α xₗ² = 0` (`ContactsSeparate`): if `α³ dₗ = dₖ` or `α = 0`,
   then `s W / B` would have no pole. So there is such a point, and for the other `α` none lies on
   `s = 0`.
2. At a point of contact `∑ dᵢ² xᵢ² = ∑ dᵢ⁹ xᵢ² = 0`. With 1, and as one `dₖ` is `1`, this forces
   `dₖ⁸ = dₖ`. The condition on small minors in `ConstantPlane` excludes `dₖ = 0`. So the plane is
   `∑ yₖ = 0` for `yₖ = ωₖ xₖ` with `ωₖ⁷ = 1`.
3. That plane cuts the surface in three lines and a quartic `Q`, and `(∑ yₖ) / Q(y)` is a nonzero
   form of degree `-3` without poles on the curve (by that condition again): absurd.
-/

open Berkovich Equiv Filter IsLocalRing IsUltrametricDist TwoAdic
open NormedField (unitBall residue_ne_zero_iff exists_pow_eq_and_residue_eq)
open SetLike (mul_mem_graded pow_mem_graded)

noncomputable section

namespace FermatSeptic

/-! ### Points of contact of a plane with the surface, in characteristic two

In this section `c` lists the coefficients of a plane over a field of characteristic two; later
these are the residues `dₖ` of the constants `cₖ ∈ K`. The letter `α` is an arbitrary element. -/

section Contact

variable {F : Type*} [Field F] {c x : Fin 4 → F} {α : F}

/-- `x` is a *point of contact* of the plane with the coefficients `c`: the plane passes through `x`
and is the tangent plane `∑ xᵢ⁶ yᵢ = 0` of the surface there. -/
structure IsContact (c x : Fin 4 → F) : Prop where
  /-- The point lies in the plane. -/
  plane : ∑ i, c i * x i = 0
  /-- The coefficients are proportional to those of the tangent plane. -/
  tangent : ∃ a, ∀ i, c i = a * x i ^ 6

/-- The points of contact of the plane with the coefficients `c` *separate* its coordinates: for
`k ≠ l` with `cₖ ≠ 0` they do not all satisfy one equation `xₖ² = α xₗ²`. -/
def ContactsSeparate (c : Fin 4 → F) : Prop :=
  ∀ ⦃k l⦄, k ≠ l → c k ≠ 0 → ∀ α, ∃ x, IsContact c x ∧ x k ^ 2 ≠ α * x l ^ 2

/-- Three distinct indices `k l m` out of four leave a fourth one, `n`, and a sum over all indices
has these four terms. -/
theorem exists_sum_eq_add {k l m : Fin 4} (distinct : [k, l, m].Nodup) :
    ∃ n, m ≠ n ∧ ∀ f : Fin 4 → F, ∑ i, f i = f k + f l + f n + f m := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := exists_perm_of_nodup distinct
  exact ⟨σ 2, by simp, fun f ↦ by rw [← sum_comp σ, Fin.sum_univ_four]⟩

variable [CharP F 2]

/-- In characteristic two the eighth power of `∑ cᵢ xᵢ = 0` is `∑ cᵢ⁸ xᵢ⁸ = 0`. -/
theorem sum_pow_eight_eq_zero (plane : ∑ i, c i * x i = 0) : ∑ i, c i ^ 8 * x i ^ 8 = 0 := by
  simpa [plane, mul_pow] using (sum_pow_char_pow 2 3 .univ fun i ↦ c i * x i).symm

/-- A point of contact has `∑ (cᵢ⁸ - α cᵢ) cᵢ xᵢ² = 0` for every `α`: this is a combination of the
eighth power and the square of `∑ cᵢ xᵢ`. -/
theorem IsContact.sum_eq_zero (hx : IsContact c x) (α : F) :
    ∑ i, (c i ^ 8 - α * c i) * c i * x i ^ 2 = 0 := by
  obtain ⟨plane, a, tangent⟩ := hx
  have term (i) : (c i ^ 8 - α * c i) * c i * x i ^ 2 =
      a * (c i ^ 8 * x i ^ 8) - α * (c i * x i) ^ 2 := by
    rw [tangent i]
    ring
  simp [term, ← Finset.mul_sum, sum_pow_eight_eq_zero, ← sum_pow_char, plane]

namespace ContactsSeparate

variable (separate : ContactsSeparate c)
include separate

/-- Let the points of contact of the plane with the coefficients `c` separate its coordinates
(`ContactsSeparate`). Then `cₘ⁸ = cₙ⁷ cₘ` for two indices `m ≠ n`, that is, `cₘ = 0` or
`cₘ⁷ = cₙ⁷`. -/
theorem exists_ne_pow_eight_eq : ∃ m n, m ≠ n ∧ c m ^ 8 = c n ^ 7 * c m := by
  -- This is clear if some `cₘ` is zero.
  by_cases! hc : ∃ m, c m = 0
  · obtain ⟨m, zero⟩ := hc
    obtain ⟨n, ne⟩ := exists_ne m
    exact ⟨m, n, ne.symm, by simp [zero]⟩
  -- Otherwise take two points of contact `x`, `y` that are not proportional.
  obtain ⟨x, hx, -⟩ := separate zero_ne_one (hc 0) 0
  obtain ⟨y, hy, ne⟩ := separate zero_ne_one (hc 0) ((x 0 / x 1) ^ 2)
  -- As `b yᵢ⁶ = cᵢ = a xᵢ⁶`, the four ratios `zᵢ = yᵢ² / xᵢ²` have the same cube. So two of them
  -- are equal.
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hx.tangent hy.tangent
  have x_ne (i) : x i ≠ 0 := fun zero ↦ hc i (by simp [ha i, zero])
  obtain ⟨z, hz⟩ : ∃ z : Fin 4 → F, ∀ i, y i ^ 2 = z i * x i ^ 2 :=
    ⟨fun i ↦ (y i / x i) ^ 2, by simp [x_ne, div_pow]⟩
  have cube (i) : b * z i ^ 3 = a := mul_right_cancel₀ (pow_ne_zero 6 (x_ne i)) <|
    calc b * z i ^ 3 * x i ^ 6 = b * (z i * x i ^ 2) ^ 3 := by ring
      _ = a * x i ^ 6 := by rw [← hz, ← pow_mul, ← hb, ha]
  obtain ⟨k, l, hkl, equal⟩ : ∃ k l, k ≠ l ∧ z k = z l := by
    -- The cubic `b T³ = a`, where `a ≠ 0`, has no four distinct roots.
    by_contra! distinct
    grind [cube 0, cube 1, cube 2, cube 3]
  -- A third ratio `zₘ` is different, since `z₀ ≠ z₁`. Let `n` be the fourth index.
  have ratio_ne : z 0 ≠ z 1 := fun eq ↦ ne <| by
    rw [hz, hz, eq]
    field [x_ne]
  obtain ⟨m, apart⟩ : ∃ m, z m ≠ z k := by
    by_contra! same
    exact ratio_ne ((same 0).trans (same 1).symm)
  obtain ⟨n, hmn, sum_eq⟩ := exists_sum_eq_add (F := F) (k := k) (l := l) (m := m) (by grind)
  -- Subtract `zₖ` times the equation of `x` for `α = cₙ⁷` from the same equation of `y`. Only the
  -- term `m` is left, as `zₗ = zₖ` and `cₙ⁸ = α cₙ`.
  have last : (c m ^ 8 - c n ^ 7 * c m) * c m * x m ^ 2 * (z m - z k) = 0 := by
    have ⟨at_x, at_y⟩ := And.intro (hx.sum_eq_zero (c n ^ 7)) (hy.sum_eq_zero (c n ^ 7))
    simp only [sum_eq, hz, ← equal] at at_x at_y
    linear_combination at_y - z k * at_x
  exact ⟨m, n, hmn, by simpa [hc, x_ne, apart, sub_eq_zero] using last⟩

/-- Let the points of contact of the plane with the coefficients `c` separate its coordinates
(`ContactsSeparate`). For any `α`, if two of the four coefficients satisfy `cᵢ⁸ = α cᵢ`, that is,
`cᵢ = 0` or `cᵢ⁷ = α`, then all do. -/
theorem pow_eight_eq_of_two_indices {m n : Fin 4} (hmn : m ≠ n) (hm : c m ^ 8 = α * c m)
    (hn : c n ^ 8 = α * c n) (p : Fin 4) : c p ^ 8 = α * c p := by
  -- Otherwise the equation `∑ aᵢ xᵢ² = 0` of the points of contact makes `xₚ²` a multiple of
  -- `x_q²`, where `q` is the fourth index.
  by_contra ne
  have hp : c p ≠ 0 := fun zero ↦ ne (by simp [zero])
  let a (i) := (c i ^ 8 - α * c i) * c i
  have a_ne : a p ≠ 0 := by simp [a, hp, sub_eq_zero, ne]
  obtain ⟨q, hpq, sum_eq⟩ := exists_sum_eq_add (F := F) (k := m) (l := n) (m := p) (by grind)
  obtain ⟨x, hx, apart⟩ := separate hpq hp (-a q / a p)
  have two_terms : a q * x q ^ 2 + a p * x p ^ 2 = 0 := by
    simpa [a, sum_eq, hm, hn] using hx.sum_eq_zero α
  exact apart (by grind)

/-- If the points of contact of a plane separate its coordinates, its non-zero coefficients have
the same seventh power `α`: all coefficients satisfy `cᵢ⁸ = α cᵢ`. -/
theorem exists_pow_eight_eq : ∃ α, ∀ i, c i ^ 8 = α * c i := by
  obtain ⟨m, n, ne, equal⟩ := separate.exists_ne_pow_eight_eq
  exact ⟨_, separate.pow_eight_eq_of_two_indices ne equal (pow_succ ..)⟩

end ContactsSeparate

end Contact

/-! ### The section by the plane `∑ yᵢ = 0`: three lines and a quartic -/

section ThreeLines

variable {R : Type*} [CommRing R]

/-- The *residual quartic*: what is left of the section of the surface by the plane `∑ yᵢ = 0` when
its three lines, such as `y₀ + y₁ = y₂ + y₃ = 0`, are removed
(`pow_add_pow_eq_mul_residualQuartic`). -/
def residualQuartic (y : Fin 4 → R) : R :=
  ((y 0 + y 1 + y 2) ^ 2 - (y 0 * y 1 + y 1 * y 2 + y 0 * y 2)) ^ 2 +
    y 0 * y 1 * y 2 * (y 0 + y 1 + y 2)

/-- On the surface, a multiple of the equation `∑ yᵢ` of the plane is seven times the product of the
equations of the three lines and the quartic. -/
theorem pow_add_pow_eq_mul_residualQuartic {y : Fin 4 → R} (sum_pow : ∑ i, y i ^ 7 = 0) :
    (y 0 + y 1 + y 2) ^ 7 + y 3 ^ 7 =
      7 * (y 0 + y 1) * (y 1 + y 2) * (y 0 + y 2) * residualQuartic y := by
  simp only [Fin.sum_univ_four, residualQuartic] at sum_pow ⊢
  linear_combination sum_pow

/-- In characteristic zero, a point of the surface off the lines `yᵢ⁷ + yⱼ⁷ = 0` and off the quartic
is not in the plane `∑ yᵢ = 0`. -/
theorem sum_ne_zero_of_residualQuartic_ne_zero [IsDomain R] [CharZero R] {y : Fin 4 → R}
    (sum_pow : ∑ i, y i ^ 7 = 0) (pow_ne : ∀ i j, i ≠ j → y i ^ 7 + y j ^ 7 ≠ 0)
    (quartic : residualQuartic y ≠ 0) : ∑ i, y i ≠ 0 := by
  have add_ne {a b : R} (ne : a ^ 7 + b ^ 7 ≠ 0) : a + b ≠ 0 :=
    ne_zero_of_dvd_ne_zero ne (Odd.add_dvd_pow_add_pow _ _ (by decide))
  have lines {i j : Fin 4} (hij : i ≠ j) : y i + y j ≠ 0 := add_ne (pow_ne i j hij)
  rw [Fin.sum_univ_four]
  exact add_ne (by simp [pow_add_pow_eq_mul_residualQuartic sum_pow, lines, quartic])

/-- The quartic does not vanish at a point `y ≠ 0` of the plane `∑ yᵢ = 0` with `y₃ = 0` and a
second coordinate zero: the two others are `± a`, and the quartic is `a⁴`. -/
theorem residualQuartic_ne_zero {F : Type*} [Field F] {y : Fin 4 → F} (plane : ∑ i, y i = 0)
    {i j : Fin 4} (hi : y i ≠ 0) (three : y 3 = 0) (hj : j ≠ 3) (zero : y j = 0) :
    residualQuartic y ≠ 0 := by
  rw [Fin.sum_univ_four] at plane
  have eq : residualQuartic y = y i ^ 4 := by
    fin_cases i <;> fin_cases j <;> grind [residualQuartic]
  exact eq ▸ pow_ne_zero 4 hi

/-- Let `y` be an integral point of the surface `∑ yᵢ⁷ = 0` over a field of residue characteristic
two that reduces into the plane `∑ yᵢ = 0`, with `y₃` a unit. Then `|∑ yᵢ| ≤ |Q(y)|` for the
residual quartic `Q` (`residualQuartic`). -/
theorem norm_sum_le_norm_residualQuartic {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
    [Fact (‖(2 : Ω)‖ < 1)] {y : Fin 4 → unitBall Ω} (sum_pow : ∑ i, y i ^ 7 = 0)
    (plane : ‖(∑ i, y i).1‖ < 1) (unit : ‖(y 3).1‖ = 1) :
    ‖(∑ i, y i).1‖ ≤ ‖(residualQuartic y).1‖ := by
  -- Let `a = y₀ + y₁ + y₂` and `b = -y₃`. As `|a - b| < |b| = 1` and seven is odd, `a⁷ - b⁷` has
  -- the norm of `a - b`; and it is an integral multiple of the quartic.
  let a : Ω := y 0 + y 1 + y 2
  let b : Ω := -y 3
  have sum_eq : (∑ i, y i).1 = a - b := by simp [a, b, Fin.sum_univ_four]
  have norm_b : ‖b‖ = 1 := by rwa [norm_neg]
  have odd : Odd 7 := by decide
  calc ‖(∑ i, y i).1‖ = ‖a - b‖ * ‖b‖ ^ (7 - 1) := by simp [sum_eq, norm_b]
    _ = ‖a ^ 7 - b ^ 7‖ := (norm_pow_sub_pow_of_odd odd (by rwa [← sum_eq, norm_b])).symm
    _ = ‖((y 0 + y 1 + y 2) ^ 7 + y 3 ^ 7).1‖ := by simp [a, b, odd.neg_pow]
    _ ≤ ‖(residualQuartic y).1‖ := by
        rw [pow_add_pow_eq_mul_residualQuartic sum_pow]
        exact norm_mul_le_of_norm_le_one (Subtype.prop (_ : unitBall Ω)) le_rfl

end ThreeLines

/-! ### Two close planes at one point

Let `T` be a point of the surface with a tangent vector. A plane `∑ cₖ yₖ = 0` meets the tangent
plane of the surface in a line, with the Plücker coordinates `Bᵢⱼ = xᵢ⁶ cⱼ - xⱼ⁶ cᵢ` (`minor`). Let
it be close to a plane `∑ eₖ yₖ = 0` through the tangent line, which has the minors `Wᵢⱼ p`. The key
lemma `congruentAtScale_minor` says that `Bᵢⱼ` is nearly `Wᵢⱼ p`. So all `Wᵢⱼ / Bᵢⱼ` with large
`Bᵢⱼ` are nearly `1 / p`. -/

section TwoPlanes

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {T : Tangent Ω} {c e x : Fin 4 → Ω}
  {i j k l : Fin 4} {r : ℝ}

/-- The minors of two close planes are close: both are at most `r` and differ by less whenever
`|xᵢ|⁶, |xⱼ|⁶ ≤ r`. -/
theorem congruentAtScale_minor (close : ∀ k, CongruentAtScale 1 (e k) (c k))
    (hi : ‖T.x i ^ 6‖ ≤ r) (hj : ‖T.x j ^ 6‖ ≤ r) :
    CongruentAtScale r (minor e T.x i j) (minor c T.x i j) := by
  -- Compare the minors term by term.
  have term (k) {z} (le : ‖z‖ ≤ r) : CongruentAtScale r (z * e k) (z * c k) :=
    (close k).const_mul (hi.trans_lt' (by simp [T.ne_zero])) (by simpa)
  simp only [minor, sub_eq_add_neg, ← neg_mul]
  exact (term j hi).add (term i (by rwa [norm_neg]))

/-- Let the `cₖ` be integral and `cₗ` a unit. A bound for `xₗ⁶` and the minor
`Bᵢₗ = xᵢ⁶ cₗ - xₗ⁶ cᵢ` also bounds `xᵢ⁶`. -/
theorem norm_pow_le_of_norm_minor_le (c_le : ∀ k, ‖c k‖ ≤ 1) (unit : ‖c l‖ = 1)
    (hl : ‖x l ^ 6‖ ≤ r) (minor_le : ‖minor c x i l‖ ≤ r) : ‖x i ^ 6‖ ≤ r := by
  have term_le : ‖x l ^ 6 * c i‖ ≤ r := by grw [norm_mul, c_le, mul_one, hl]
  simpa only [minor, sub_add_cancel, norm_mul, unit, mul_one] using
    norm_add_le_of_both_le minor_le term_le

/-- Let `T` be a tangent line at the point `x`, with Plücker coordinates `Wᵢⱼ`, and `e` a plane
through it: its minors are the `Wᵢⱼ p`. Let `c` be a plane with `|cₖ| ≤ 1` and `|eₖ - cₖ| < 1` for
all `k` (`CongruentAtScale`), and `|cₗ| = 1`. Put `Bᵢₗ = xᵢ⁶ cₗ - xₗ⁶ cᵢ` and `qᵢ = Wᵢₗ / Bᵢₗ`. If
`|xₗ|⁶ ≤ |Bᵢₗ|` and `|xₗ|⁶ ≤ |Bⱼₗ|`, then `|qᵢ - qⱼ| < |qⱼ|`. This is what lets the `qᵢ` glue
along a curve to one form of degree `-4` off the points of contact. -/
theorem norm_plucker_div_minor_sub_lt (close : ∀ k, CongruentAtScale 1 (e k) (c k))
    (through : ∃ p, ∀ i j, minor e T.x i j = T.plucker i j * p) (unit : ‖c l‖ = 1)
    (hi : ‖T.x l ^ 6‖ ≤ ‖minor c T.x i l‖) (hj : ‖T.x l ^ 6‖ ≤ ‖minor c T.x j l‖) :
    letI q i := T.plucker i l / minor c T.x i l
    ‖q i - q j‖ < ‖q j‖ := by
  -- The minors of `e` are `Wᵢₗ p`, so each quotient times `p` is congruent to one.
  obtain ⟨p, minor_eq⟩ := through
  have one {i} (large : ‖T.x l ^ 6‖ ≤ ‖minor c T.x i l‖) :
      CongruentAtScale 1 (T.plucker i l / minor c T.x i l * p) 1 := by
    have le : ‖T.x i ^ 6‖ ≤ ‖minor c T.x i l‖ :=
      norm_pow_le_of_norm_minor_le (fun k ↦ (close k).norm_le) unit large le_rfl
    simpa only [minor_eq, div_mul_eq_mul_div] using (congruentAtScale_minor close le large).div
  refine lt_of_mul_lt_mul_right ?_ (norm_nonneg p)
  rw [← norm_mul, ← norm_mul, sub_mul, (one hj).norm_eq norm_one]
  exact ((one hi).trans (one hj).symm).norm_sub_lt

/-- In residue characteristic two, let `cₖ` be a unit, and let `a` be zero or a cube root of
`cₖ / cₗ`, with `|a| ≤ 1`. Put `s = xₖ² - a xₗ²`. If `|s| < |xₖ²|`, then `|s xₖ⁴| ≤ |Bₗₖ|` for the
minor `Bₗₖ = xₗ⁶ cₖ - xₖ⁶ cₗ`: near `s = 0` the number `s` cancels the pole of `1 / Bₗₖ`. -/
theorem norm_mul_le_norm_minor [Fact (‖(2 : Ω)‖ < 1)] (unit : ‖c k‖ = 1) {a : Ω} (ha : ‖a‖ ≤ 1)
    (root : a ≠ 0 → a ^ 3 * c l = c k)
    (near : ‖x k ^ 2 - a * x l ^ 2‖ < ‖x k ^ 2‖) :
    ‖(x k ^ 2 - a * x l ^ 2) * x k ^ 4‖ ≤ ‖minor c x l k‖ := by
  -- Here `a ≠ 0`, and `a³ Bₗₖ` is `cₖ` times the difference of the cubes of the terms of `s`.
  have a_ne : a ≠ 0 := fun zero ↦ by simp [zero] at near
  rw [norm_sub_rev] at near
  calc _ = ‖a * x l ^ 2 - x k ^ 2‖ * ‖x k ^ 2‖ ^ (3 - 1) := by simp [norm_sub_rev, ← pow_mul]
    _ = ‖((a * x l ^ 2) ^ 3 - (x k ^ 2) ^ 3) * c k‖ := by
        rw [norm_mul (_ ^ 3 - _), unit, mul_one, norm_pow_sub_pow_of_odd (by decide) near]
    _ = ‖a ^ 3 * minor c x l k‖ := by
        rw [minor, ← root a_ne]
        ring_nf
    _ ≤ ‖minor c x l k‖ := by grw [norm_mul, norm_pow, ha, one_pow, one_mul]

/-- At a point of norm one let the `cᵢ` be integral, `cₖ` a unit, and `0 < |s| ≤ 1`. If
`|s xₖ⁴| ≤ |Bᵢₖ|` for the minor `Bᵢₖ` of `c`, then `|s Wᵢₖ / Bᵢₖ|` is at most the largest norm `f`
of a Plücker coordinate `W` of the tangent line: `s` cancels the pole. -/
theorem norm_mul_plucker_div_minor_le (hx : ‖T.x‖ = 1) (c_le : ∀ i, ‖c i‖ ≤ 1) (unit : ‖c k‖ = 1)
    {s : Ω} (pos : 0 < ‖s‖) (s_le : ‖s‖ ≤ 1)
    (large : ‖s * T.x k ^ 4‖ ≤ ‖minor c T.x i k‖) :
    ‖s * (T.plucker i k / minor c T.x i k)‖ ≤ ‖T.plucker‖ := by
  -- Both `|xₖ⁶|` and `|xᵢ⁶|` are at most `r = |Bᵢₖ| / |s|`, so `|Wᵢₖ| ≤ r f`.
  set B := minor c T.x i k
  have B_pos : 0 < ‖B‖ := large.trans_lt' (by simp [norm_pos_iff.1 pos, T.ne_zero])
  have hk : ‖T.x k ^ 6‖ ≤ ‖B‖ / ‖s‖ := (le_div_iff₀' pos).2 <|
    calc ‖s‖ * ‖T.x k ^ 6‖ = ‖s * T.x k ^ 4‖ * ‖T.x k ^ 2‖ := by simp [mul_assoc, ← pow_add]
      _ ≤ ‖B‖ := by grw [large, Tangent.norm_x_pow_le_one hx, mul_one]
  have hi : ‖T.x i ^ 6‖ ≤ ‖B‖ / ‖s‖ :=
    norm_pow_le_of_norm_minor_le c_le unit hk (le_div_self B_pos.le pos s_le)
  calc _ = ‖s‖ * (‖T.plucker i k‖ / ‖B‖) := by rw [norm_mul, norm_div]
    _ ≤ ‖s‖ * (‖B‖ / ‖s‖ * ‖T.plucker‖ / ‖B‖) := by grw [Tangent.norm_plucker_le_mul hx hi hk]
    _ = ‖T.plucker‖ := by field

end TwoPlanes

/-! ### The reduction of a point -/

section Solution

variable {K Ω F : Type*} [NontriviallyNormedField K] [NormedField Ω] [NormedAlgebra K Ω]
  [Field F] [Algebra K F] [IsUltrametricDist Ω]

/-- The algebraic closure of the function field. -/
local notation "L" => AlgebraicClosure F

variable [CharZero K]

/-- The coordinates of the point at `v`, scaled so that the largest has norm one, in the residue
field of `Ω`. -/
def CurveWithTwoDerivatives.reduction (X : CurveWithTwoDerivatives K Ω F) (v : Point K Ω L)
    (i : Fin 4) : ResidueField (unitBall Ω) :=
  residue _ ⟨(X.tangentAt v).x i, X.norm_x_tangentAt_le v i⟩

/-- Some coordinate of the reduced point is not zero. -/
theorem CurveWithTwoDerivatives.exists_reduction_ne_zero (X : CurveWithTwoDerivatives K Ω F)
    (v : Point K Ω L) : ∃ i, X.reduction v i ≠ 0 :=
  (Tangent.exists_unit (X.norm_x_tangentAt v)).imp fun _ ↦ (residue_ne_zero_iff _).2

/-- Each coordinate has nonzero reduction at some point of the curve. -/
theorem CurveWithTwoDerivatives.exists_point_reduction_ne_zero (X : CurveWithTwoDerivatives K Ω F)
    (i : Fin 4) : ∃ v, X.reduction v i ≠ 0 := by
  -- Order the coordinates with `xᵢ` first. Where the ratio of the last two, which is not constant,
  -- avoids the Fermat curve, the order is sorted, so the first coordinate is a unit.
  obtain ⟨σ, rfl⟩ : ∃ σ : Perm (Fin 4), σ 0 = i := ⟨swap 0 i, by simp⟩
  obtain ⟨v, generic : AvoidsFermatCurve (X.x (σ 3) / X.x (σ 2)) v⟩ :=
    X.exists_avoidsFermatCurve (X.deriv_div_ne_zero (σ 3) (σ 2) (by simp))
  have unit : ‖(X.jet v σ).x 0‖ = 1 := generic.isSorted.norm_x_zero
  exact ⟨v, (residue_ne_zero_iff _).2 unit⟩

/-! ### A bounded form of negative degree vanishes -/

namespace CurveWithTwoDerivatives

/-- Each coordinate is as small as one likes at some point of the curve. -/
theorem exists_norm_x_lt (X : CurveWithTwoDerivatives K Ω F) (i : Fin 4) {r : ℝ} (hr : 0 < r) :
    ∃ v, ‖(X.tangentAt v).x i‖ < r := by
  -- For a small constant `ε`, the nonconstant function `xᵢ / (ε xⱼ)` is a unit at some point.
  obtain ⟨j, ne⟩ := exists_ne i
  obtain ⟨ε, pos, small⟩ := NormedField.exists_norm_lt K hr
  obtain ⟨v, unit, -⟩ := X.exists_avoidsFermatCurve (ξ := ε⁻¹ • (X.x i / X.x j))
    (by simpa [norm_pos_iff.1 pos] using X.deriv_div_ne_zero i j ne.symm)
  have ratio : ‖ε‖ = ‖(X.tangentAt v).x i / (X.tangentAt v).x j‖ := by
    rw [x_tangentAt_div]
    simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, inv_mul_eq_one₀ pos.ne'] using unit
  use v
  calc _ = ‖ε‖ * ‖(X.tangentAt v).x j‖ := by simp [ratio, Tangent.ne_zero]
    _ < r := by grw [norm_x_tangentAt_le, mul_one, small]

/-- At no point of the curve do two different coordinates satisfy `xᵢ² = a xⱼ²` with a constant
`a`: points are embeddings of the function field, where this fails (`pow_ne_smul_pow`). -/
theorem sq_sub_mul_sq_ne_zero (X : CurveWithTwoDerivatives K Ω F) (v : Point K Ω L) {i j : Fin 4}
    (hij : i ≠ j) (a : K) :
    (X.tangentAt v).x i ^ 2 - algebraMap K Ω a * (X.tangentAt v).x j ^ 2 ≠ 0 := fun zero ↦ by
  apply X.pow_ne_smul_pow hij two_ne_zero a
  apply ((v : L →+* Ω).comp (algebraMap F L)).injective
  simpa [x_tangentAt, algebraMap.smul, Algebra.smul_def (A := Ω), field, sub_eq_zero] using zero

variable {X : CurveWithTwoDerivatives K Ω F} [IsAlgClosed K] [IsUltrametricDist K] [IsAlgClosed Ω]
  [HasGaussPoint K Ω] [Curve.IsFunctionField K F]

/-- **A bounded form of negative degree vanishes.** Let finitely many unions of affinoids `A i`
cover the points of the curve (embeddings of `L`). Let the `φ i` be rational sections of `O(-n)`,
`n > 0` (`forms`), with `|φ i - φ j| < |φ j|` on the overlap of `A i` and `A j` for `i ≠ j`. If
each `φ i` is bounded on `A i`, then it is zero there. -/
theorem eq_zero_of_bounded_of_degree_neg {ι : Type} [Finite ι] {A : ι → Set (Point K Ω L)}
    {φ : ι → Point K Ω L → Ω} {n : ℕ} (hn : n ≠ 0) (form : ∀ i, φ i ∈ X.forms (-n))
    (affinoid : ∀ i, IsUnionOfAffinoids (A i)) (cover : ∀ v, ∃ i, v ∈ A i)
    (agree : ∀ i j v, i ≠ j → v ∈ A i → v ∈ A j → ‖φ i v - φ j v‖ < ‖φ j v‖) {M : ℝ}
    (bound : ∀ i, ∀ v ∈ A i, ‖φ i v‖ ≤ M) {i₁ v₁} (mem₁ : v₁ ∈ A i₁) : φ i₁ v₁ = 0 := by
  -- The functions `g i = x₀ⁿ φ i` are bounded. Let `r` be their largest value, and suppose that
  -- `r > 0`.
  by_contra ne
  let x (v : Point K Ω L) := (X.tangentAt v).x 0
  let g (i v) := x v ^ n * φ i v
  have M_pos : 0 < M := (norm_pos_iff.2 ne).trans_le (bound i₁ v₁ mem₁)
  have g_le (i v) (mem : v ∈ A i) : ‖g i v‖ ≤ ‖x v‖ * M := by
    grw [norm_mul, norm_pow, bound i v mem,
      pow_le_of_le_one (norm_nonneg _) (X.norm_x_tangentAt_le v 0) hn]
  have analytic (i) : g i ∈ analyticOn (A i) :=
    mem_analyticOn_of_mem_forms (X := X)
      (by simpa using! mul_mem_graded (pow_mem_graded n (X.x_mem_forms 0)) (form i))
      fun v mem ↦ by grw [g_le i v mem, norm_x_tangentAt_le]
  obtain ⟨i₀, v₀, mem₀, largest⟩ := exists_max_of_mem_analyticOn affinoid analytic ⟨i₁, v₁, mem₁⟩
  set r := ‖g i₀ v₀‖
  have pos : 0 < r := (largest i₁ v₁ mem₁).trans_lt' (by simp [g, x, ne, Tangent.ne_zero])
  -- At the scale `r` the `g i` glue, so they are congruent to a constant, of norm `r`.
  have congr (i j v) (hi : v ∈ A i) (hj : v ∈ A j) : CongruentAtScale r (g i v) (g j v) := by
    obtain rfl | hij := eq_or_ne i j
    · exact .refl pos (largest i v hi)
    · exact CongruentAtScale.const_mul ⟨le_rfl, agree i j v hij hi hj⟩ pos
        ((norm_mul ..).ge.trans (largest j v hj))
  obtain ⟨c, constant⟩ := exists_congr_const_of_mem_analyticOn affinoid analytic cover congr
  -- This fails where `x₀` is small.
  obtain ⟨v, small : ‖x v‖ < r / M⟩ := X.exists_norm_x_lt 0 (div_pos pos M_pos)
  obtain ⟨i, mem⟩ := cover v
  have norm_eq : ‖g i v‖ = r := ((constant i v mem).symm.trans (constant i₀ v₀ mem₀)).norm_eq rfl
  exact norm_eq.not_lt ((g_le i v mem).trans_lt ((lt_div_iff₀ M_pos).1 small))

/-- A rational section of `O(-n)`, `n > 0`, that is bounded on the whole curve vanishes. -/
theorem eq_zero_of_mem_forms_of_norm_le {φ : Point K Ω L → Ω} {n : ℕ} (hn : n ≠ 0)
    (form : φ ∈ X.forms (-n)) {M : ℝ} (bound : ∀ v, ‖φ v‖ ≤ M) (v : Point K Ω L) : φ v = 0 :=
  -- The whole curve is the one piece of the cover.
  eq_zero_of_bounded_of_degree_neg (A := fun _ : Unit ↦ .univ) (i₁ := ()) hn (form := fun _ ↦ form)
    (affinoid := fun _ ↦ .const True) (cover := by simp) (agree := by simp)
    (bound := fun _ v _ ↦ bound v) (Set.mem_univ v)

end CurveWithTwoDerivatives

/-! ### The constant plane

Below `P` is a constant plane, not the number `pluckerPairSum` of the earlier files; the common
factor of the minors is written `p`. -/

/-- A *constant plane* for the curve `X`: integral constants `cₖ`, one of them `1`, and at every
point a *moving plane* `∑ eₖ yₖ = 0` through the tangent line such that `eₖ` has the same reduction
as `cₖ`. In use the `eₖ` are the `Eₖ` (`planeCoeff`) divided by a constant. The curve then reduces
into the plane `∑ cₖ xₖ = 0`. The file shows that there is none (`ConstantPlane.false`). -/
structure ConstantPlane (X : CurveWithTwoDerivatives K Ω F) where
  /-- The coefficients of the constant plane. -/
  c : Fin 4 → K
  /-- The coefficients of the moving plane. -/
  e : Point K Ω L → Fin 4 → Ω
  exists_eq_one : ∃ k, c k = 1
  norm_c_le : ∀ k, ‖algebraMap K Ω (c k)‖ ≤ 1
  /-- `|eₖ - cₖ| < 1` at every point. -/
  congruentAtScale : ∀ v k, CongruentAtScale 1 (e v k) (algebraMap K Ω (c k))
  /-- The moving plane contains the tangent line: its minors are multiples `Wᵢⱼ p` of the Plücker
  coordinates. -/
  exists_minor_eq : ∀ v, ∃ p, ∀ i j,
    minor (e v) (X.tangentAt v).x i j = (X.tangentAt v).plucker i j * p
  /-- Where `∑ eₖ xₖ⁸`, which is nearly a multiple of `p²`, reduces to zero, each index occurs in a
  minor that does. Once the plane is built, this is all that is used of the bounds for the forms
  `Hₖ`. -/
  exists_norm_minor_lt : ∀ v, ‖∑ k, e v k * (X.tangentAt v).x k ^ 8‖ < 1 →
    ∀ i, ∃ j ≠ i, ‖minor (e v) (X.tangentAt v).x i j‖ < 1

namespace ConstantPlane

open CurveWithTwoDerivatives

variable {X : CurveWithTwoDerivatives K Ω F} (P : ConstantPlane X)
  (v : Point K Ω (AlgebraicClosure F)) {k l : Fin 4}

/-! #### The reduction

At each point of the curve the constant plane and the moving plane are two close planes, as in
`congruentAtScale_minor`. -/

/-- The coefficients `dₖ` of the reduced plane: the images of the `cₖ` in the residue field. -/
def reducedCoeff (k : Fin 4) : ResidueField (unitBall Ω) := residue _ ⟨_, P.norm_c_le k⟩

theorem exists_reducedCoeff_eq_one : ∃ k, P.reducedCoeff k = 1 :=
  P.exists_eq_one.imp fun k hk ↦ by simp [reducedCoeff, hk]; rfl

/-- The minors `Bᵢⱼ = xᵢ⁶ cⱼ - xⱼ⁶ cᵢ` at `v`, in the coordinates of norm one. All vanish
where the plane is the tangent plane of the surface. -/
abbrev minorAt : Fin 4 → Fin 4 → Ω :=
  minor (fun k ↦ algebraMap K Ω (P.c k)) (X.tangentAt v).x

theorem minorAt_mem_forms (k l : Fin 4) : (P.minorAt · k l) ∈ X.forms 6 :=
  have term (i j) := mul_mem_graded (pow_mem_graded 6 (X.x_mem_forms i)) (const_mem_forms (P.c j))
  sub_mem (term k l) (term l k)

/-- The coefficient `dₖ` is also the residue of `eₖ`. -/
theorem reducedCoeff_eq (k : Fin 4) :
    P.reducedCoeff k = residue _ ⟨_, (P.congruentAtScale v k).symm.norm_le⟩ :=
  (NormedField.residue_eq_residue_iff ..).2 (P.congruentAtScale v k).symm.norm_sub_lt

/-- The reduction of the point at `v` lies in the plane with coefficients `dₖ`. -/
theorem sum_mul_reduction_eq_zero : ∑ k, P.reducedCoeff k * X.reduction v k = 0 := by
  -- The point lies in the moving plane.
  obtain ⟨p, minor_eq⟩ := P.exists_minor_eq v
  simp only [P.reducedCoeff_eq v, reduction, ← map_mul, ← map_sum, NormedField.residue_eq_zero_iff]
  simp [(X.tangentAt v).sum_mul_eq_zero_of_minor_eq minor_eq]

/-- Let the coefficient `dₖ` of the reduced plane (`reducedCoeff`) not be zero, and let all minors
`Bᵢₖ = xᵢ⁶ cₖ - xₖ⁶ cᵢ` have norm less than one at `v`. Then `v` reduces to a point at which the
reduced plane is tangent to the surface (`IsContact`), and `xₖ` is a unit at `v`. -/
theorem isContact_reduction_and_norm_eq_one (hk : P.reducedCoeff k ≠ 0)
    (small : ∀ i, ‖P.minorAt v i k‖ < 1) :
    IsContact P.reducedCoeff (X.reduction v) ∧ ‖(X.tangentAt v).x k‖ = 1 := by
  -- At the reduction `x` the minors vanish. So `xₖ ≠ 0`, and `dᵢ` is `dₖ / xₖ⁶` times `xᵢ⁶`.
  let x := X.reduction v
  have minor_eq (i) : minor P.reducedCoeff x i k = 0 := by
    -- It is the residue of `Bᵢₖ`, which has norm less than one.
    simp only [x, minor, reducedCoeff, reduction, ← map_pow, ← map_mul, ← map_sub,
      NormedField.residue_eq_zero_iff]
    exact small i
  have x_ne : x k ≠ 0 := fun zero ↦ by
    obtain ⟨j, hj : x j ≠ 0⟩ := X.exists_reduction_ne_zero v
    simpa [minor, zero, hj, hk] using minor_eq j
  have tangent (i) : P.reducedCoeff i = P.reducedCoeff k / x k ^ 6 * x i ^ 6 := by
    grind [minor, minor_eq i]
  exact ⟨⟨P.sum_mul_reduction_eq_zero v, _, tangent⟩, (residue_ne_zero_iff _).1 x_ne⟩

variable [IsAlgClosed K] [IsUltrametricDist K] [IsAlgClosed Ω] [HasGaussPoint K Ω]
  [Curve.IsFunctionField K F]

/-! #### The points of contact are separated

Let `cₖ` be a unit, and let `cₖ = a³ cₗ` or `a = 0`. The quotient `W / B` of a Plücker coordinate by
its minor is a form of degree `-4` on the plane section, with poles at the points of contact only.
If these all lay on `s = xₖ² - a xₗ² = 0`, near which the minor `cₖ xₗ⁶ - cₗ xₖ⁶` is `s xₖ⁴` times a
unit for `a ≠ 0`, then `s W / B` would be a regular form of negative degree. As `xₖ ≠ 0` at a point
of contact, the case `a = 0` says that there is such a point. -/

variable [Fact (‖(2 : Ω)‖ < 1)]

/-- The main case of the separation of the points of contact (`contactsSeparate`). Let `k ≠ l` and
`dₖ ≠ 0`, where the `dᵢ` are the residues of the coefficients `cᵢ` of `P`. Let `a` be zero or a cube
root of `cₖ / cₗ`, with `|a| ≤ 1` and the residue `α`. Then some point of contact (`IsContact`) of
the plane `∑ dᵢ xᵢ = 0` with the surface has `xₖ² ≠ α xₗ²`. -/
theorem exists_isContact_ne (hkl : k ≠ l) (hk : P.reducedCoeff k ≠ 0) {a : K}
    (ha : ‖algebraMap K Ω a‖ ≤ 1) (root : a ≠ 0 → a ^ 3 * P.c l = P.c k) :
    ∃ x, IsContact P.reducedCoeff x ∧ x k ^ 2 ≠ residue _ ⟨_, ha⟩ * x l ^ 2 := by
  -- Otherwise `s = xₖ² - a xₗ²` vanishes at all points of contact. Then the forms `s Wᵢₖ / Bᵢₖ` of
  -- degree `-2` glue to a bounded form, which is zero by `eq_zero_of_bounded_of_degree_neg`.
  by_contra! on_quadric
  let x (v : Point K Ω L) := (X.tangentAt v).x
  let B (v i) := P.minorAt v i k
  let s (v) := x v k ^ 2 - algebraMap K Ω a * x v l ^ 2
  have unit : ‖algebraMap K Ω (P.c k)‖ = 1 := (residue_ne_zero_iff _).1 hk
  have x_le (v i n) : ‖x v i ^ n‖ ≤ 1 := Tangent.norm_x_pow_le_one (X.norm_x_tangentAt v) i n
  have s_le (v) : ‖s v‖ ≤ 1 :=
    norm_sub_le_of_both_le (x_le ..) (norm_mul_le_of_norm_le_one ha (x_le ..))
  have s_ne (v) : s v ≠ 0 := X.sq_sub_mul_sq_ne_zero v hkl a
  -- Use the form `φ i = s Wᵢₖ / Bᵢₖ` on the set `A i` where its minor is large; where the terms of
  -- `s` cancel use only `φ l`.
  let q (i v) := (X.tangentAt v).plucker i k / B v i
  let φ (i v) := s v * q i v
  let A (i) := {v | (i = l ∨ ‖x v k ^ 2‖ ≤ ‖s v‖) ∧ ‖s v * x v k ^ 4‖ ≤ ‖B v i‖}
  have power (i n) := pow_mem_graded n (X.x_mem_forms i)
  have form : s ∈ X.forms 2 := sub_mem (power k 2) (mul_mem_graded (const_mem_forms a) (power l 2))
  have degree (i) : φ i ∈ X.forms (2 + (2 - 6)) :=
    mul_mem_graded form (div_mem_forms (X.plucker_mem_forms i k) (P.minorAt_mem_forms i k))
  have affinoid (i) : IsUnionOfAffinoids (A i) :=
    .inter (.union (.const _) (isUnionOfAffinoids_norm_le (power k 2) form))
      (isUnionOfAffinoids_norm_le (mul_mem_graded form (power k 4)) (P.minorAt_mem_forms i k))
  have cover (v) : ∃ i, v ∈ A i := by
    obtain near | far := lt_or_ge ‖s v‖ ‖x v k ^ 2‖
    · exact ⟨l, .inl rfl, norm_mul_le_norm_minor unit ha (by simpa [← map_pow, ← map_mul]) near⟩
    -- At the other points some minor is a unit, for at a point of contact `|s| < 1 = |xₖ²|`.
    obtain ⟨i, large⟩ : ∃ i, 1 ≤ ‖B v i‖ := by
      by_contra! small
      obtain ⟨contact, one : ‖x v k‖ = 1⟩ := P.isContact_reduction_and_norm_eq_one v hk small
      have vanishes : ‖s v‖ < 1 := (NormedField.residue_eq_residue_iff ..).1 <| by
        simpa only [reduction, ← map_pow, ← map_mul] using on_quadric _ contact
      exact far.not_gt (by rwa [norm_pow, one, one_pow])
    exact ⟨i, .inr far, (norm_mul_le_of_norm_le_one (s_le v) (x_le ..)).trans large⟩
  have agree (i j v) (hij : i ≠ j) (hi : v ∈ A i) (hj : v ∈ A j) : ‖φ i v - φ j v‖ < ‖φ j v‖ := by
    -- One of `i`, `j` is not `l`, so the terms of `s` do not cancel.
    have far : ‖x v k ^ 2‖ ≤ ‖s v‖ := by
      obtain rfl | ne := eq_or_ne i l
      · exact hj.1.resolve_left hij.symm
      · exact hi.1.resolve_left ne
    have large {i} (mem : v ∈ A i) : ‖x v k ^ 6‖ ≤ ‖B v i‖ :=
      calc ‖x v k ^ 6‖ = ‖x v k ^ 2‖ * ‖x v k ^ 4‖ := by rw [← norm_mul, ← pow_add]
        _ ≤ ‖B v i‖ := by grw [far, ← norm_mul, mem.2]
    -- So the quotients `W / B` nearly agree; multiply by `s`.
    have close : ‖q i v - q j v‖ < ‖q j v‖ := norm_plucker_div_minor_sub_lt (P.congruentAtScale v)
      (P.exists_minor_eq v) unit (large hi) (large hj)
    rw [← mul_sub, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left close (norm_pos_iff.2 (s_ne v))
  -- On `A i` one has `|φ i| ≤ f`, and `f = max |W|` is bounded.
  obtain ⟨M, speed_le : ∀ v, ‖(X.tangentAt v).plucker‖ ≤ M⟩ := X.exists_norm_plucker_le
  have bound (i v) (mem : v ∈ A i) : ‖φ i v‖ ≤ M :=
    (norm_mul_plucker_div_minor_le (X.norm_x_tangentAt v) P.norm_c_le unit
      (norm_pos_iff.2 (s_ne v)) (s_le v) mem.2).trans (speed_le v)
  -- So `φ i` vanishes at any point `v` of `A i`. But none of its factors does.
  obtain ⟨v, -⟩ := X.exists_norm_x_lt k one_pos
  obtain ⟨i, mem⟩ := cover v
  have zero : φ i v = 0 :=
    eq_zero_of_bounded_of_degree_neg two_ne_zero degree affinoid cover agree bound mem
  have B_ne : B v i ≠ 0 := norm_pos_iff.1 (mem.2.trans_lt' (by simp [s_ne, x, Tangent.ne_zero]))
  have hik : i ≠ k := fun eq ↦ B_ne (by simp [B, eq, minor])
  have W_ne : (X.tangentAt v).plucker i k ≠ 0 := by simpa
  exact mul_ne_zero (s_ne v) (div_ne_zero W_ne B_ne) zero

/-- The points of contact of the reduced plane `∑ dᵢ xᵢ = 0` (`reducedCoeff`) separate its
coordinates: for `k ≠ l` with `dₖ ≠ 0` they do not all satisfy one equation `xₖ² = α xₗ²`. -/
theorem contactsSeparate : ContactsSeparate P.reducedCoeff := by
  intro k l hkl hk α
  by_cases root : α ^ 3 * P.reducedCoeff l = P.reducedCoeff k
  · -- Lift `α` to a cube root `a` of `cₖ / cₗ`.
    have hl : P.reducedCoeff l ≠ 0 := right_ne_zero_of_mul (root.trans_ne hk)
    have unit : ‖algebraMap K Ω (P.c l)‖ = 1 := (residue_ne_zero_iff _).1 hl
    have ne : P.c l ≠ 0 := fun zero ↦ by simp [zero] at unit
    have le : ‖algebraMap K Ω (P.c k / P.c l)‖ ≤ 1 := by
      simpa only [map_div₀, norm_div, unit, div_one] using P.norm_c_le k
    have cube_root : α ^ 3 = residue _ ⟨_, le⟩ := by
      rw [← mul_left_inj' hl, root, reducedCoeff, reducedCoeff, ← map_mul]
      congr
      simp [ne]
    obtain ⟨a, cube : a ^ 3 = P.c k / P.c l, a_le, reduces : residue _ ⟨_, a_le⟩ = α⟩ :=
      exists_pow_eq_and_residue_eq le three_pos cube_root
    exact reduces ▸ P.exists_isContact_ne hkl hk a_le fun _ ↦ (eq_div_iff ne).1 cube
  · -- Otherwise any point of contact serves. The case `a = 0` of the last theorem shows that there
    -- is one.
    obtain ⟨x, hx, -⟩ := P.exists_isContact_ne hkl hk (a := 0) (by simp) (by simp)
    obtain ⟨a, tangent⟩ := hx.tangent
    refine ⟨x, hx, fun eq : x k ^ 2 = α * x l ^ 2 ↦ root ?_⟩
    calc α ^ 3 * P.reducedCoeff l = a * (α * x l ^ 2) ^ 3 := by rw [tangent]; ring
      _ = P.reducedCoeff k := by rw [← eq, tangent, ← pow_mul]

/-! #### The reduced plane contains three lines

All `dₖ` are seventh roots of unity, so the plane is `∑ yₖ = 0` after scaling the coordinates. Where
`y₃` is a unit the quartic bounds `∑ yₖ` (`norm_sum_le_norm_residualQuartic`). The lemmas on
vanishing minors show that the quartic is a unit where `y₃` reduces to zero. -/

/-- A coefficient of the reduced plane has `dᵢ⁸ = dᵢ`: it is zero or a seventh root of unity. -/
theorem reducedCoeff_pow_eight (i : Fin 4) : P.reducedCoeff i ^ 8 = P.reducedCoeff i := by
  obtain ⟨α, eq⟩ := P.contactsSeparate.exists_pow_eight_eq
  obtain ⟨k, one⟩ := P.exists_reducedCoeff_eq_one
  obtain rfl : 1 = α := by simpa [one] using eq k
  simpa using eq i

/-- At the reduction `x` of a point each index `i` has a partner `j ≠ i` such that the minor
`xᵢ⁶ dⱼ - xⱼ⁶ dᵢ` of the reduced plane `∑ dₖ xₖ = 0` (`reducedCoeff`) vanishes. -/
theorem exists_minor_eq_zero (i : Fin 4) :
    ∃ j ≠ i, minor P.reducedCoeff (X.reduction v) i j = 0 := by
  -- As `dₖ⁸ = dₖ`, the sum `∑ dₖ xₖ⁸` is the eighth power of the equation of the plane.
  have zero : ∑ k, P.reducedCoeff k * X.reduction v k ^ 8 = 0 := by
    simpa [P.reducedCoeff_pow_eight] using sum_pow_eight_eq_zero (P.sum_mul_reduction_eq_zero v)
  -- Sum and minors are the residues of those of the moving plane.
  simp only [minor, P.reducedCoeff_eq v, reduction, ← map_pow, ← map_mul, ← map_sub, ← map_sum,
    NormedField.residue_eq_zero_iff] at zero ⊢
  exact P.exists_norm_minor_lt v (by simpa using zero) i

/-- No coefficient of the reduced plane is zero. -/
theorem reducedCoeff_ne_zero (i : Fin 4) : P.reducedCoeff i ≠ 0 := fun zero ↦ by
  -- Otherwise the partner `j` of `i` at a point with `xᵢ ≠ 0` has `dⱼ = 0`, and then all `dₖ`
  -- vanish.
  obtain ⟨v, hv⟩ := X.exists_point_reduction_ne_zero i
  obtain ⟨j, ne, eq⟩ := P.exists_minor_eq_zero v i
  have j_zero : P.reducedCoeff j = 0 := by simpa [minor, zero, hv] using eq
  obtain ⟨k, one⟩ := P.exists_reducedCoeff_eq_one
  simpa [one] using P.contactsSeparate.pow_eight_eq_of_two_indices (α := 0) ne
    (by simp [j_zero]) (by simp [zero]) k

include P in
/-- No coordinate of a point of the curve reduces to zero alone. So where `x₃` reduces to zero, the
quartic does not (`residualQuartic_ne_zero`). -/
theorem exists_reduction_eq_zero {i : Fin 4} (zero : X.reduction v i = 0) :
    ∃ j ≠ i, X.reduction v j = 0 := by
  simpa [minor, zero, P.reducedCoeff_ne_zero] using P.exists_minor_eq_zero v i

include P in
/-- There is no `ConstantPlane`: planes through the tangent lines of the curve (in use,
`planeCoeff`) that satisfy the condition `exists_norm_minor_lt` on small minors do not all reduce to
one plane `∑ dₖ yₖ = 0` over the residue field, of characteristic two. -/
theorem false : False := by
  -- The `dᵢ` are residues of seventh roots of unity `ωᵢ`. In the coordinates `yᵢ = ωᵢ xᵢ` the plane
  -- is `∑ yᵢ = 0`, and `∑ yᵢ` over the quartic is a form of degree `-3` without a pole.
  have seventh (i) : P.reducedCoeff i ^ 7 = 1 := mul_right_cancel₀ (P.reducedCoeff_ne_zero i)
    (by rw [← pow_succ, P.reducedCoeff_pow_eight, one_mul])
  have lift (i) : ∃ ω : K, ω ^ 7 = 1 ∧
      ∃ le : ‖algebraMap K Ω ω‖ ≤ 1, residue _ ⟨_, le⟩ = P.reducedCoeff i :=
    exists_pow_eq_and_residue_eq (by simp) (by norm_num) (by simpa using! seventh i)
  choose ω roots le reducedCoeff_eq using lift
  let y (v : Point K Ω L) (i : Fin 4) : unitBall Ω := ⟨_, le i⟩ * ⟨_, X.norm_x_tangentAt_le v i⟩
  have red_y (v i) : residue _ (y v i) = P.reducedCoeff i * X.reduction v i :=
    reducedCoeff_eq i ▸ map_mul ..
  have red_eq_zero (v i) : residue _ (y v i) = 0 ↔ X.reduction v i = 0 := by
    simp [red_y, P.reducedCoeff_ne_zero]
  have sum_pow (v) : ∑ i, y v i ^ 7 = 0 := by
    simp [y, Subtype.ext_iff, mul_pow, ← map_pow, roots, Tangent.sum_pow]
  have plane (v) : ∑ i, residue _ (y v i) = 0 := by
    simpa only [red_y] using P.sum_mul_reduction_eq_zero v
  -- Where `x₃` reduces to zero, so does another coordinate, and the quartic is a unit.
  have quartic_unit (v) (three : X.reduction v 3 = 0) :
      ‖(residualQuartic (y v)).1‖ = 1 := by
    obtain ⟨i, hi⟩ := X.exists_reduction_ne_zero v
    obtain ⟨j, hj, zero⟩ := P.exists_reduction_eq_zero v three
    have ne : residualQuartic (fun k ↦ residue _ (y v k)) ≠ 0 :=
      residualQuartic_ne_zero (plane v) (hi := (red_eq_zero v i).not.2 hi)
        (three := (red_eq_zero v 3).2 three) hj (zero := (red_eq_zero v j).2 zero)
    exact (residue_ne_zero_iff _).1 (by simpa [residualQuartic] using ne)
  -- So the quartic bounds `∑ yᵢ` there, and also where `y₃` is a unit.
  have dominates (v) : ‖(∑ i, y v i).1‖ ≤ ‖(residualQuartic (y v)).1‖ := by
    obtain three | three := eq_or_ne (X.reduction v 3) 0
    · exact (∑ i, y v i).2.trans (quartic_unit v three).ge
    · exact norm_sum_le_norm_residualQuartic (sum_pow v)
        (plane := (NormedField.residue_eq_zero_iff _).1 (by rw [map_sum, plane]))
        (unit := (residue_ne_zero_iff _).1 ((red_eq_zero v 3).not.2 three))
  -- Both are forms, being homogeneous in the functions `ωᵢ xᵢ`.
  let Y (i) : L := algebraMap K L (ω i) * algebraMap F L (X.x i)
  have sum : (fun v ↦ (∑ i, y v i).1) ∈ X.forms 1 :=
    mem_forms.2 ⟨∑ i, Y i, by simp [Y, y, x_tangentAt, Finset.mul_sum, mul_comm, mul_left_comm]⟩
  have quartic : (fun v ↦ (residualQuartic (y v)).1) ∈ X.forms 4 :=
    mem_forms.2 ⟨residualQuartic Y, fun v ↦ by
      simp [residualQuartic, Y, y, x_tangentAt, zpow_ofNat]
      ring⟩
  -- The quotient has degree `1 - 4` and is bounded by one, so it is zero.
  have zero (v) : (∑ i, y v i).1 / (residualQuartic (y v)).1 = 0 :=
    eq_zero_of_mem_forms_of_norm_le three_ne_zero (div_mem_forms sum quartic) (M := 1)
      (fun w ↦ (norm_div ..).trans_le (div_le_one_of_le₀ (dominates w) (norm_nonneg _))) v
  -- But the curve is neither a line nor the quartic.
  obtain ⟨v, small⟩ := X.exists_norm_x_lt 3 one_pos
  have unit := quartic_unit v ((NormedField.residue_eq_zero_iff _).2 small)
  have quartic_ne : residualQuartic (y v) ≠ 0 := fun zero ↦ by simp [zero] at unit
  have off_lines (i j) (hij : i ≠ j) : y v i ^ 7 + y v j ^ 7 ≠ 0 := by
    simpa [y, Subtype.ext_iff, mul_pow, ← map_pow, roots] using
      (X.tangentAt v).pow_add_pow_ne_zero hij
  have : CharZero Ω := Algebra.charZero_of_charZero K Ω
  have sum_ne : ∑ i, y v i ≠ 0 :=
    sum_ne_zero_of_residualQuartic_ne_zero (sum_pow v) off_lines quartic_ne
  exact div_ne_zero (mod_cast sum_ne) (mod_cast quartic_ne) (zero v)

end ConstantPlane

/-! ### The theorem -/

/-- A curve on `∑ xᵢ⁷ = 0` with a regular vector field and an arithmetic derivative
(`CurveWithTwoDerivatives`) has a constant plane (`ConstantPlane`): the planes `∑ Eₖ yₖ = 0` through
its tangent lines (`planeCoeff`), divided by a constant of the largest norm of an `Eₖ`, all have the
same nonzero reduction. Here `K` and `Ω` are algebraically closed of characteristic zero and residue
characteristic two, `F / K` is a function field, and `Ω` has the norms of `K` and contains a generic
point of the unit disc (`HasGaussPoint`). -/
theorem CurveWithTwoDerivatives.nonempty_constantPlane [Fact (‖(2 : Ω)‖ < 1)] [IsAlgClosed K]
    [IsUltrametricDist K] [IsAlgClosed Ω] [HasGaussPoint K Ω] [Curve.IsFunctionField K F]
    (X : CurveWithTwoDerivatives K Ω F) : Nonempty (ConstantPlane X) := by
  -- Let `t` bound the forms, with `|E_k (v)| = t²`. At this scale the `E` are constants.
  obtain ⟨t, bound : ∀ σ, ∀ v ∈ X.chartDomain σ, (X.jet v σ).IsBoundedBy t,
    σ, v, hσ, k, attained : ‖(X.jet v σ).planeCoeff k‖ = t ^ 2⟩ := X.exists_norm_planeCoeff_eq
  have pos : 0 < t := (bound σ v hσ).pos
  obtain ⟨c, close : ∀ τ, ∀ w ∈ X.chartDomain τ, ∀ i,
      CongruentAtScale (t ^ 2) (algebraMap K Ω (c (τ i))) ((X.jet w τ).planeCoeff i)⟩ :=
    X.exists_congruentAtScale_planeCoeff bound
  -- The constant `b` of the coordinate `σ k` has norm `t²`.
  let b := algebraMap K Ω (c (σ k))
  have norm_b : ‖b‖ = t ^ 2 := (close σ v hσ k).norm_eq attained
  have ne : c (σ k) ≠ 0 := fun zero ↦ by simp [b, zero, eq_comm, pos.ne'] at norm_b
  -- Choose a chart `τ w` at each point `w`. The moving plane is `E / b`, in the original order.
  choose τ hτ using X.exists_mem_chartDomain
  let J (w) := X.jet w (τ w)
  let e (w i) := (J w).planeCoeff ((τ w).symm i) / b
  have divided (w i) : CongruentAtScale 1 (e w i) (algebraMap K Ω (c i / c (σ k))) := by
    have scaled : CongruentAtScale 1 (b⁻¹ * (J w).planeCoeff ((τ w).symm i))
        (b⁻¹ * algebraMap K Ω (c (τ w ((τ w).symm i)))) :=
      (close _ w (hτ w) _).symm.const_mul one_pos (by simp [norm_b, pos.ne'])
    simpa [e, div_eq_inv_mul] using scaled
  -- Its minors are those of `E`, the `Wᵢⱼ P`, divided by `b`.
  have minor_div (w i j) : minor (e w) (X.tangentAt w).x (τ w i) (τ w j) =
      minor (J w).planeCoeff (J w).x i j / b := by simp [e, J, minor, sub_div, mul_div_assoc]
  -- So `exists_norm_minor_planeCoeff_lt` passes from the scale `t²` to the scale one.
  have scale (z : Ω) : ‖z / b‖ < 1 ↔ ‖z‖ < t ^ 2 := by
    rw [norm_div, norm_b, div_lt_one (by positivity)]
  have partner (w) (small : ‖∑ i, e w i * (X.tangentAt w).x i ^ 8‖ < 1) (i) :
      ∃ j ≠ τ w i, ‖minor (e w) (X.tangentAt w).x (τ w i) j‖ < 1 := by
    have sum_eq : ∑ i, e w i * (X.tangentAt w).x i ^ 8 =
        (∑ i, (J w).planeCoeff i * (J w).x i ^ 8) / b := by
      rw [← sum_comp (τ w)]
      simp [e, J, div_mul_eq_mul_div, Finset.sum_div]
    rw [sum_eq, scale] at small
    obtain ⟨j, ne, lt : ‖minor (J w).planeCoeff (J w).x i j‖ < t ^ 2⟩ :=
      (bound _ w (hτ w)).exists_norm_minor_planeCoeff_lt (hτ w).1 small i
    exact ⟨τ w j, (τ w).injective.ne ne, by rwa [minor_div, scale]⟩
  -- As `τ w` is onto, `minor_div` and `partner` hold for all indices.
  exact .intro
    { e
      c i := c i / c (σ k)
      exists_eq_one := ⟨σ k, div_self ne⟩
      norm_c_le i := (divided v i).norm_le
      congruentAtScale := divided
      exists_minor_eq w := ⟨(J w).pluckerPairSum / b, (τ w).surjective.forall₂.2 fun i j ↦ by
        rw [minor_div, Tangent.minor_planeCoeff, mul_div_assoc, Tangent.plucker_perm]⟩
      exists_norm_minor_lt w small := (τ w).surjective.forall.2 (partner w small) }

end Solution

/-- **On a curve of genus at most one on the Fermat septic surface some ratio is constant.** If
`x₀⁷ + ⋯ + x₃⁷ = 0` in a function field of genus at most one over `ℚ̄`, then `xᵢ / xⱼ` is constant
for some `i ≠ j` (trivially if a coordinate is zero). The proof is a 2-adic analogue of the
Ahlfors–Schwarz lemma, by which a regular jet differential of negative degree vanishes on such a
curve. -/
theorem exists_algebraMap_eq_div_of_genus_le_one {F : Type} [Field F]
    [Algebra (AlgebraicClosure ℚ) F]
    [Curve.IsFunctionField (AlgebraicClosure ℚ) F]
      (genus_le : Curve.genus (AlgebraicClosure ℚ) F ≤ 1)
    {x : Fin 4 → F} (sum_eq : ∑ i, x i ^ 7 = 0) :
    ∃ i j, i ≠ j ∧ ∃ a, algebraMap (AlgebraicClosure ℚ) F a = x i / x j := by
  -- An embedding into the algebraic closure of `ℚ₂` gives the field `K` of algebraic numbers a
  -- two-adic norm, which is used from here on.
  set K := AlgebraicClosure ℚ
  let φ : K →ₐ[ℚ] PadicAlgCl 2 := IsAlgClosed.lift
  let : NormedField K := .induced _ _ φ φ.injective
  have two : ‖(2 : K)‖ < 1 := show ‖φ 2‖ < 1 by
    simpa [map_ofNat, ← PadicAlgCl.norm_extends] using Padic.norm_p_lt_one (p := 2)
  let : NontriviallyNormedField K := .ofNormNeOne ⟨2, two_ne_zero, two.ne⟩
  have : IsUltrametricDist K := ⟨fun _ _ _ ↦ _root_.dist_triangle_max (φ _) _ _⟩
  -- If no ratio is constant, the curve has both derivatives, with points in a large field `Ω` over
  -- `K`. Then it has a constant plane, which is absurd.
  by_contra! not_constant
  obtain ⟨Ω, _, _, _, closed, complete, generic⟩ := exists_hasGaussPoint K
  have two_adic : Fact (‖(2 : Ω)‖ < 1) := ⟨by rwa [← norm_algebraMap' Ω, map_ofNat] at two⟩
  obtain ⟨X⟩ : Nonempty (CurveWithTwoDerivatives K Ω F) :=
    nonempty_curveWithTwoDerivatives genus_le sum_eq not_constant
  obtain ⟨P⟩ : Nonempty (ConstantPlane X) := X.nonempty_constantPlane
  exact P.false

end FermatSeptic
