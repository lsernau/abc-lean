import Lib.Elimination.Integral.Growth
import Lib.Theta.Height.GoodReduction
import Lib.Theta.Marking.BundlePoint

/-!
# Integral functions that separate division points

This file constructs coordinates for the `r`-division points on an abelian variety: functions of
`P / r` that, if `r` is a power of two, are integral over the affine coordinates of `P` and tell
apart the division points of one point, even modulo odd primes of good reduction.

The variety is the torus of a period matrix `τ` of genus `g`, embedded by its theta functions of
level four. A point `P` is lifted to the affine cone, and `X P` is the vector of its coordinates
(`bundleCoord`). To treat several points at once, `P` is a family of points `P o`, and `X P` has a
row for each. A product of `r²` entries of `X (P / r)` scales as an entry of `X P` times `r² - 1`
theta nulls. So scales for `X P` and for the nulls give a scale for these products
(`divisionCoord`).

The scaled products commute with the automorphisms of `ℂ` that match the scales and act on torsion
points by a matrix `≡ 1` modulo `32` (`IsMarking.map_divisionCoord`). They are integral by the
duplication formula (`isIntegralOfGrowth_divisionCoord`). At a place of good reduction, if some
scaled null and some scaled entry in each row of `X P` have value at least one, their residues
determine the division point, because reduction is injective on `2`-power torsion and roots of unity
(`divisionClass_eq_of_divisionCoord_sub_lt`). They are the coordinates on covers of families of
abelian varieties in `New.Shimura.GaloisOrbit.UniformizedModel.Division`.

Reference: cf. Mumford, On the equations defining abelian varieties I, 1966, §3 (duplication
formula, Riemann's theta formula), and II, 1967 (towers of `2`-power level).
-/

open Matrix ProfiniteInt Size
open scoped Complex

noncomputable section

namespace SiegelSpace

variable {ι O : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) (s₀ s : ℂ) {r : ℕ}

local notation "X" => bundleCoord τ
local notation "g" => Fintype.card ι

/-- Affine coordinates for the `r`-division point `Q`, with the label `a`, of a family `P` of points
of the affine cone over the torus: the monomials `(X Q)_d ^ (r² - 1) (X Q)_i` in the theta
coordinates `X Q`, times a constant. The coordinates are indexed by a point of the family and a
characteristic. The constant depends on two scales, `s` for `X P` and `s₀` for the theta constants
(nulls). -/
def divisionCoord (P : O → BundlePoint ι) (a : DivisionClass ι O r) (d i : O × ThetaChar ι 4) : ℂ :=
  s * (s₀ * X (a.divide P) d) ^ (r ^ 2 - 1) * X (a.divide P) i

/-- The coordinates depend continuously on the period matrix and on the points. -/
theorem continuous_bundleCoord {A : Type} [TopologicalSpace A] {τ : A → SiegelSpace ι}
    (hτ : Continuous τ) {P : A → O → BundlePoint ι}
    (vector : ∀ o, Continuous fun a => (P a o).vector)
    (central : ∀ o, Continuous fun a => (P a o).central) (i) :
    Continuous fun a => (τ a).bundleCoord (P a) i := by
  have series := continuous_theta_comp hτ (((vector i.1).nsmul 4).const_add i.2.toReal)
  simp only [bundleCoord, thetaBasis, unitaryThetaVector, unitaryTheta_eq_symplecticPhase_mul_theta,
    symplecticPhase, bilinForm_apply]
  fun_prop

variable {τ s₀ s} {P P' Q Q' : O → BundlePoint ι}

/-- **The functions `divisionCoord` commute with automorphisms `σ` of `ℂ`.** Let `σ` act on torsion
points by a matrix `u ≡ 1` modulo `32`, which therefore fixes the characteristics of level four, and
let it carry the division point `a` of `P` to the division point `a'` of `P'`. Let the scales be
such that `σ` maps `s X P` exactly to `s' X P'`, and `s₀` times the nulls of `τ` to `s₀'` times
those of `τ'`. Then `σ` maps the functions at the first division point to the same ones at the
second. -/
theorem IsMarking.map_divisionCoord [NeZero r] {τ' σ u s₀' s'} {a a' : DivisionClass ι O r}
    (hu : IsMarking σ τ τ' u) (level : u.map (reduce (2 * 4 ^ 2)) = 1)
    (carries : IsConjugateBundlePoint σ τ τ' (a.divide P) (a'.divide P'))
    (chart : ∀ i, σ (s * X P i) = s' * τ'.bundleCoord P' i)
    (nulls : ∀ c, σ (s₀ * τ.thetaNull 4 c) = s₀' * τ'.thetaNull 4 c) (d i) :
    σ (τ.divisionCoord s₀ s P a d i) = τ'.divisionCoord s₀' s' P' a' d i := by
  -- The coordinates of the multiple `t Q` of the division point `Q` get the factor `κ α ^ t²`. For
  -- `t = 0` they are the nulls, and for `t = r` the coordinates of `P`.
  obtain ⟨κ, -, α, -, law⟩ := hu.exists_map_bundleCoord_multiple level carries
  have null (c) : σ (τ.thetaNull 4 c) = κ * τ'.thetaNull 4 c := by
    simpa [bundleCoord, multiple, thetaBasis] using congrFun (law 0) (i.1, c)
  have lower (i) : σ (X (a.divide P) i) = κ * α * τ'.bundleCoord (a'.divide P') i := by
    simpa using congrFun (law 1) i
  have upper (i) : σ (X P i) = κ * α ^ r ^ 2 * τ'.bundleCoord P' i := by
    simpa [bundleCoord_multiple_divide] using congrFun (law r) i
  -- The scales get the inverse factors, and all of them cancel.
  obtain ⟨c, ne⟩ := τ'.exists_bundleCoord_ne_zero P' i.1
  obtain ⟨c₀, -, null_ne⟩ := τ'.exists_parity_eq_thetaNull_ne_zero 0
  obtain rfl : σ s * (κ * α ^ r ^ 2) = s' := by
    simpa [upper, ← mul_assoc, ne] using chart (i.1, c)
  obtain rfl : σ s₀ * κ = s₀' := by simpa [null, ← mul_assoc, null_ne] using nulls c₀
  simp only [divisionCoord, map_mul, map_pow, lower, ← pow_sub_one_mul (NeZero.ne (r ^ 2)) α]
  ring

/-! ### Halving

Let `θ` be the vector of the theta functions of level four. -/

local notation "θ" => unitaryThetaVector τ 4

/-- The row `o` of `X P`, which lists the coordinates of the point `P o = (x, a)`, is `exp a` times
the theta basis at `x`. -/
theorem bundleCoord_row (o) :
    (X P ⟨o, ·⟩) = cexp (P o).central • τ.thetaBasis 4 (P o).vector := rfl

/-- If `b ^ r² = s s₀ ^ (r² - 1)`, then each function `divisionCoord` for the scales `s₀` and `s` is
a product of `r²` entries of `b X Q`, for the division point `Q`. -/
theorem divisionCoord_eq [NeZero r] {b} (root : b ^ r ^ 2 = s * s₀ ^ (r ^ 2 - 1))
    (a : DivisionClass ι O r) (d i) : τ.divisionCoord s₀ s P a d i =
      (b * X (a.divide P) d) ^ (r ^ 2 - 1) * (b * X (a.divide P) i) := by
  rw [divisionCoord, mul_pow, ← mul_assoc, ← root, ← pow_sub_one_mul (NeZero.ne (r ^ 2)) b]
  ring

/-- **Induction on halving.** Let `p` be a property of vectors, such as having integral entries.
Suppose that it passes from `e' θ(2 x)` to `e θ(x)` whenever `e⁴ = s₀³ e'`, for all points `x` of
the torus; four theta values at `x` stand for one at `2 x` and three nulls, which have the scale
`s₀`. Let `Q` be a family of points of the cone, whose coordinates `X Q` have a row for each point,
and let `r = 2 ^ j`. Then the property passes from the rows of `s X (r Q)` to those of `b X Q`, for
some `b` with `b ^ r² = s s₀ ^ (r² - 1)`. -/
theorem halving_induction {p : (ThetaChar ι 4 → ℂ) → Prop} {j : ℕ}
    (half : ∀ (e e' : ℂ) x, e ^ 4 = s₀ ^ 3 * e' → p (e' • θ (x + x)) → p (e • θ x))
    (top : ∀ o, p (s • (X (multiple (2 ^ j : ℕ) Q) ⟨o, ·⟩))) :
    ∃ b, b ^ (2 ^ j) ^ 2 = s * s₀ ^ ((2 ^ j) ^ 2 - 1) ∧ ∀ o, p (b • (X Q ⟨o, ·⟩)) := by
  induction j generalizing Q with
  | zero => simpa using top
  | succ j ih =>
    -- Let `b'` serve for `2 Q`, and take `b⁴ = s₀³ b'`.
    obtain ⟨b', power, rows⟩ := ih (Q := multiple (2 : ℕ) Q) (by simpa [pow_succ] using top)
    obtain ⟨b, root⟩ := IsAlgClosed.exists_pow_nat_eq (s₀ ^ 3 * b') four_pos
    refine ⟨b, ?_, fun o ↦ ?_⟩
    · -- With `N = r²`, the exponent `(2 r)² - 1 = 4 N - 1` splits as `3 N + (N - 1)`.
      have square : (2 ^ (j + 1)) ^ 2 = 4 * (2 ^ j) ^ 2 := by ring
      rw [square, pow_mul, root, mul_pow, power, show ∀ N, 4 * N - 1 = 3 * N + (N - 1) by lia]
      ring
    · -- If a row of `X Q` is `a θ(x)`, then that of `X (2 Q)` is `a⁴ θ(x + x)`.
      simp only [bundleCoord_row, thetaBasis, exp_central_multiple, vector_multiple, two_nsmul,
        smul_add, smul_smul] at rows ⊢
      exact half _ _ _ (by linear_combination cexp (Q o).central ^ 4 * root) (rows o)

/-! ### Integrality -/

variable {κ : Type} {t : κ → ℂ} {n : ℕ}

/-- **Integrality passes from `2 x` to `x`.** Let the theta constants times `s₀` be integral over
`ℤ[t]` with growth `(0, n)`, for `n ≥ 2 g` (`IsIntegralOfGrowth`), and let `a⁴ = (2 ^ g s₀)³ a'`. If
the entries of `a' θ(2 x)` have growth `(n, n)`, then so have the entries of `a θ(x)`. -/
theorem isIntegralOfGrowth_mul_unitaryThetaVector_of_add_self (le : 2 * g ≤ n)
    (null : ∀ c, IsIntegralOfGrowth 0 n t (s₀ * τ.thetaNull 4 c)) (a a' x)
    (root : a ^ 4 = (2 ^ g * s₀) ^ 3 * a')
    (top : ∀ c, IsIntegralOfGrowth n n t (a' * θ (x + x) c)) (c) :
    IsIntegralOfGrowth n n t (a * θ x c) := by
  -- Riemann's relation exchanges the points `(x, x, x, x)` and `(2 x, 0, 0, 0)`. So the fourth
  -- power is `4 ^ g` times a sum of `4 ^ g` products of a root of unity and four integral numbers.
  obtain ⟨k, e, riemann⟩ := exists_prod_unitaryThetaVector_eq_sum (by decide) (c := fun _ => c)
    (by simp only [Fin.sum_univ_four, ZModModule.add_self, zero_add])
  have duplication : 2 ^ g * θ x c ^ 4 = ∑ η, thetaRootOfUnity 4 ^ k η *
      (θ (x + x) (e η 0) * ∏ j : Fin 3, τ.thetaNull 4 (e η j.succ)) := by
    simpa [Fin.prod_univ_succ, pow_succ', -mul_eq_mul_left_iff] using riemann τ x 0 x 0
  let term (η) := thetaRootOfUnity 4 ^ k η *
    (a' * θ (x + x) (e η 0) * ∏ j : Fin 3, s₀ * τ.thetaNull 4 (e η j.succ))
  have power := calc (a * θ x c) ^ 4
    _ = (2 ^ (2 * g) : ℕ) * (s₀ ^ 3 * a' * (2 ^ g * θ x c ^ 4)) := by
      push_cast
      linear_combination θ x c ^ 4 * root
    _ = (2 ^ (2 * g) : ℕ) * ∑ η, term η := by
      rw [duplication, Finset.mul_sum]
      congr! 2 with η
      simp only [term, Fin.prod_univ_three]
      ring
  have unity : IsIntegralOfGrowth 0 0 t (thetaRootOfUnity 4) := .of_pow (m := 2 * 4 ^ 2) (by decide)
    (by simpa only [isPrimitiveRoot_thetaRootOfUnity.pow_eq_one] using .one)
  have growth (η) : IsIntegralOfGrowth n (n + 3 * n) t (term η) := by
    simpa using (unity.pow (k η)).mul ((top _).mul (.prod (I := .univ) fun (_ : Fin 3) _ => null _))
  have total : IsIntegralOfGrowth (2 * g + (n + 2 * g)) (0 + (n + 3 * n)) t ((a * θ x c) ^ 4) :=
    power ▸ (IntegrallyDominates.natCast le_rfl).mul (.sum (by simp [two_mul]) fun η _ => growth η)
  exact .of_pow four_pos (total.mono (by omega) (by omega))

/-- **The coordinates of a division point are integral.** Let `r = 2 ^ j`. Let the theta constants
times `s₀` be integral over `ℤ[t]` with growth `(0, n)`, for `n ≥ 2 g` (`IsIntegralOfGrowth`), and
the theta coordinates `X P` times `s` with growth `(n, n)`. Then the scaled monomials of degree `r²`
in the coordinates of an `r`-division point of `P` (`divisionCoord`) are integral with growth
`(r² n, r² n)`, for the scales `2 ^ g s₀` and `s`. The factor `2 ^ g` is the denominator of
Riemann's relation. -/
theorem isIntegralOfGrowth_divisionCoord {j : ℕ} (le : 2 * g ≤ n)
    (null : ∀ c, IsIntegralOfGrowth 0 n t (s₀ * τ.thetaNull 4 c))
    (top : ∀ i, IsIntegralOfGrowth n n t (s * X P i)) (a : DivisionClass ι O (2 ^ j)) (d i) :
    IsIntegralOfGrowth ((2 ^ j) ^ 2 * n) ((2 ^ j) ^ 2 * n) t
      (τ.divisionCoord (2 ^ g * s₀) s P a d i) := by
  -- The function is a product of `r²` integral numbers, by halving from the multiple `r Q` of the
  -- division point, which has the coordinates `X P`.
  rw [← τ.bundleCoord_multiple_divide a] at top
  obtain ⟨b, root, growth⟩ : ∃ b, b ^ (2 ^ j) ^ 2 = s * (2 ^ g * s₀) ^ ((2 ^ j) ^ 2 - 1) ∧
      ∀ o c, IsIntegralOfGrowth n n t (b * X (a.divide P) (o, c)) :=
    halving_induction (p := (∀ c, IsIntegralOfGrowth n n t <| · c))
      (isIntegralOfGrowth_mul_unitaryThetaVector_of_add_self le null) fun _ _ ↦ top _
  -- The growth `r² n` is `(r² - 1) n + n`.
  rw [divisionCoord_eq root, ← Nat.sub_one_add_one (NeZero.ne ((2 ^ j) ^ 2)), add_one_mul]
  exact ((growth ..).pow _).mul (growth ..)

/-! ### Places of good reduction

Let the reduction at the valuation `v` be good. -/

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  (good : τ.HasGoodThetaReduction v)
include good

/-- **Division points with the same reduction differ by a root of unity.** Let `r` be a unit at the
valuation `v`, and let `Q` and `Q'` be `r`-division points of one family of points of the affine
cone, that is `r Q'` is the translate of `r Q` by periods `c`. If their members `o` reduce to the
same point of projective space, then the coordinates of `Q' o` are those of `Q o` times one `r²`-th
root of unity. -/
theorem HasGoodThetaReduction.exists_rootOfUnity_mul_of_sameReduction (unit : v r = 1) {c o}
    (translate : multiple r Q' = period c * multiple r Q)
    (same : v.SameReduction (X Q ⟨o, ·⟩) (X Q' ⟨o, ·⟩)) :
    ∃ ζ : ℂ, ζ ^ r ^ 2 = 1 ∧ ∀ i, X Q' (o, i) = ζ * X Q (o, i) := by
  -- Write `Q' = η Q`. Then `η` is an `r`-torsion point of the cone.
  obtain ⟨η, rfl⟩ := mul_right_surjective Q Q'
  have torsion : multiple r η = period c := by simpa using translate
  -- Reduction is injective on the `r`-torsion of the torus, so `η o` lies over the origin.
  have killed : r • (η o).vector ∈ intVectors _ := by
    rw [← vector_multiple, torsion]
    exact ⟨_, rfl⟩
  have origin : (η o).vector ∈ intVectors _ := by
    rw [bundleCoord_row, bundleCoord_row] at same
    simpa using good.sub_mem_intVectors_of_sameReduction unit same.of_smul (by simpa using killed)
  -- So it acts on the row by a scalar, whose `r²`-th power is one.
  refine ⟨cexp (η o).central, ?_, τ.bundleCoord_mul_of_mem_intVectors _ origin⟩
  rw [← exp_central_multiple, torsion]
  exact Complex.exp_int_mul_two_pi_mul_I _

variable (null : 1 ≤ maxValue v (s₀ • τ.thetaNull 4))
include null

/-- **A large entry passes from `2 x` to `x`**, at a place of good reduction. Let some theta
constant times `s₀` have value at least one (`null`; `maxValue` is the largest value of an entry).
If `e⁴ = s₀³ e'` and `e' θ(2 x)` has an entry of value at least one, then so has `e θ(x)`. -/
theorem one_le_maxValue_of_add_self (e e' : ℂ) (x) (root : e ^ 4 = s₀ ^ 3 * e')
    (large : 1 ≤ maxValue v (e' • θ (x + x))) : 1 ≤ maxValue v (e • θ x) := by
  -- This is the parallelogram law at `(x, x)`.
  have law : maxValue v (θ (x + x)) * maxValue v (τ.thetaNull 4) ^ 3 = maxValue v (θ x) ^ 4 := by
    simpa [mul_assoc, ← pow_succ', ← pow_add] using good.maxValue_parallelogram x x
  refine (one_le_pow_iff_of_nonneg zero_le four_ne_zero).1 ?_
  calc 1 ≤ maxValue v (e' • θ (x + x)) * maxValue v (s₀ • τ.thetaNull 4) ^ 3 :=
        one_le_mul large (one_le_pow₀ null)
    _ = maxValue v (e • θ x) ^ 4 := by
      simp only [maxValue_smul, mul_pow, ← map_pow, root, map_mul, ← law, mul_assoc, mul_left_comm]

/-- **The coordinates of division points (`divisionCoord`) separate them** modulo the maximal ideal,
at a place of good reduction. Let `P` be a family of points of the affine cone over the torus, and
`s₀` and `s` the factors by which the theta nulls and the theta coordinates of `P` are multiplied.
Suppose that then some null (`null`), and some coordinate of each point (`top`), has value at least
one. Let `r = 2 ^ j`. If two `r`-division points of `P` have congruent coordinates, then they are
the same point of projective space, which is to say that their labels (`DivisionClass`) are
equal. -/
theorem divisionClass_eq_of_divisionCoord_sub_lt [Nonempty O] {j : ℕ}
    (top : ∀ o, 1 ≤ maxValue v (s • (X P ⟨o, ·⟩))) {c k : DivisionClass ι O (2 ^ j)}
    (close : ∀ d i, v (τ.divisionCoord s₀ s P c d i - τ.divisionCoord s₀ s P k d i) < 1) :
    c = k := by
  -- At the second point `Q` the functions are products of entries of `b X Q`, whose rows are large.
  let r := 2 ^ j
  let Q := k.divide P
  let Q' := c.divide P
  obtain ⟨b, scale, rows⟩ : ∃ b, b ^ r ^ 2 = s * s₀ ^ (r ^ 2 - 1) ∧
      ∀ o, 1 ≤ maxValue v (b • (X Q ⟨o, ·⟩)) :=
    halving_induction (p := (1 ≤ maxValue v ·)) (one_le_maxValue_of_add_self good null)
      (by simpa only [Q, r, bundleCoord_multiple_divide] using top)
  have unit : v r = 1 := by simp [r, good.apply_two]
  -- Each row `o` has a large entry `a o`. Fix one of them, `d`; the functions `y` for `d` are large
  -- at all of them.
  choose a largest using fun o ↦ exists_eq_maxValue v (b • (X Q ⟨o, ·⟩))
  have one_le (o) : 1 ≤ v (b * X Q (o, a o)) := (rows o).trans_eq (largest o).symm
  inhabit O
  let d : O × _ := (default, a default)
  let y (c : DivisionClass ι O r) := τ.divisionCoord s₀ s P c d
  have large (o) : 1 ≤ v (y k (o, a o)) := by
    simpa [y, divisionCoord_eq scale] using one_le_mul (one_le_pow₀ (one_le _)) (one_le o)
  -- So the rows `o` at `Q` and `Q'` have the same reduction, and differ by a root of unity `ζ o`.
  have same (o) : v.SameReduction (y k ⟨o, ·⟩) (y c ⟨o, ·⟩) := ⟨1, fun i ↦ by
    grw [one_mul, ← le_maxValue v _ (a o), ← large o, close]⟩
  have translate : multiple r Q' = period (c.out * k.out⁻¹) * multiple r Q := by
    simp [Q, Q', r, DivisionClass.divide, mul_assoc]
  have multiples (o) : ∃ ζ : ℂ, ζ ^ r ^ 2 = 1 ∧ ∀ i, X Q' (o, i) = ζ * X Q (o, i) :=
    good.exists_rootOfUnity_mul_of_sameReduction unit translate (same o).of_smul
  choose ζ root coord using multiples
  -- So the row `o` of `y` gets the factor `ω ζ o`, where `ω` comes from the entry `d`. At the large
  -- entry this root of unity is seen to be congruent to `1`, so it is `1`.
  let ω := ζ d.1 ^ (r ^ 2 - 1)
  have inverse (o) : ω * ζ o = 1 := by
    have scaled : y c (o, a o) = ω * ζ o * y k (o, a o) := by
      simp only [y, ω, divisionCoord, Q, Q', coord]
      ring
    have fixed : y c (o, a o) = y k (o, a o) :=
      v.eq_of_pow_eq_pow_of_map_sub_lt_one (n := r ^ 2) (by simp [unit]) (large o)
        (by simp [scaled, ω, mul_pow, pow_right_comm _ _ (r ^ 2), root]) (close ..)
    rwa [scaled, mul_eq_right₀ (v.ne_zero_iff.1 (one_pos.trans_le (large o)).ne')] at fixed
  -- Hence `X Q = ω X Q'`.
  have proportional : Proportional (X Q') (X Q) :=
    ⟨ω, left_ne_zero_of_mul_eq_one (inverse d.1), funext fun ⟨o, i⟩ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, coord, ← mul_assoc, inverse, one_mul]⟩
  simpa using DivisionClass.mk_eq_mk.2 proportional

end SiegelSpace
