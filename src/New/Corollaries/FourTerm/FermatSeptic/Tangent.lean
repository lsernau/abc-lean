import Lib.Padic.TwoAdicCongruence

/-!
# The Fermat surface of degree seven: plan, glossary and tangent vectors

The folder `FourTerm` bounds the height of a vanishing sum of four `N`-th powers with coefficients,
no two terms cancelling, for `N = 7` or `N ≥ 9` (`FourTerm.Main`). It needs that on a curve of genus
at most one on `∑ xᵢ ^ N = 0` some ratio `xᵢ / xⱼ` is constant. The subfolder `FermatSeptic` treats
`N = 7` (`FermatSeptic.Main`).

The idea. A curve of genus at most one has a regular vector field `D`. Attach to each of its points
a plane `∑ Eₖ yₖ = 0` through the tangent line, with coefficients that have no poles and degree zero
in `x` (they do not change under `x ↦ c x`). Such coefficients are regular functions on a complete
curve, hence constant, so the curve lies in one plane; and a plane section is then ruled out
directly. Here all this holds only after reduction modulo a prime above two.

The osculating plane will not do: its coefficients, the minors of `x`, `D x`, `D² x`, have degree
three. What lowers the degree is the canonical 2-form `η = det (x, D x, δ x) / x₀⁶` of the surface
on `D x` and a second vector `δ x`. It has degree `-3`, so the `xₖ⁶ η²` have degree zero. A
derivation over the constants is a multiple of `D` and gives `η = 0`; so `δ` is a 2-adic
derivative, additive only up to errors `√(a b)`. (For `N ≥ 9` a Wronskian of three of the `xᵢ ^ N`,
divided by `(∏ xᵢ) ^ (N - 2)`, is regular of degree `3 N - 4 (N - 2) = 8 - N < 0`, hence zero. For
`N = 7` that degree is `1`.) The proof:
1. The `xₖ⁶ η²` are `η²` times the tangent plane of the surface, but the errors of `δ` make `η`
   depend on the order of the coordinates. Two correction terms, rational in `x` and `D x`, remove
   this dependence modulo two and tilt the plane about the tangent line. The result is `E`;
   `planeCoeff` works out `E₀` (`Tangent`, `PlaneCoeff`, `Fontaine`, `Reordering`).
2. To reduce, divide by a bound: the *scale* is the least `t` with `|E| ≤ t²` and `|H| ≤ t⁷` on the
   curve. The three auxiliary expressions `Hₖ` serve mainly in step 4; skip them at first
   (`RatioLogDeriv`, `SepticForms`, `Derivatives`, `CurveJets`).
3. At this scale the `Eₖ` reduce to constants `cₖ` in characteristic two (`ReduceToConstants`).
4. If all `cₖ` were zero, the `Hₖ` would reduce to constants and map a reduced curve of genus at
   most one onto the Fermat curve of degree seven, which has genus `15` (`PlaneNonzero`).
5. So the curve reduces into the plane `∑ cₖ xₖ = 0`. As `7 + 1 = 2³`, the plane is `∑ xₖ = 0` up to
   roots of unity, and it gives a nonzero regular quotient of degree `-3` (`Main`).

This file sets up tangent vectors over an ultrametric field `Ω`. Two orders can be compared up to an
error that is controlled only away from the lines of the surface, such as `(1, -1, s, -s)`; these
are curves of genus zero, on which the proof has to fail. Vectors near them form the *tubes*. Main
results: a test for a tube (`Tangent.inTube_of_norm_pluckerPairSum_lt`), and that the factor `P` in
the minors of the plane does not depend on the order modulo two
(`Tangent.norm_pluckerPairSum_mul_sub_lt`).

## Glossary

A first reading needs `Wᵢⱼ`, `Aᵢⱼ`, *order*, `η` and `Eₖ`. Used in this file:

* *minor* (`minor`) of a plane `∑ cᵢ yᵢ = 0`: one of the `xᵢ⁶ cⱼ - xⱼ⁶ cᵢ`, the Plücker coordinates
  of the line in which it meets the tangent plane `∑ xᵢ⁶ yᵢ = 0` of the surface at `x`.
* *tangent vector* (`Tangent`): a point `x` with a vector `D x`, recorded by a second plane
  `∑ pᵢ yᵢ = 0` through the tangent line. It carries a second direction `δ x`, recorded by a map
  `δ`, which later files read.
* `Wᵢⱼ` (`plucker`): the minor `xᵢ⁶ pⱼ - xⱼ⁶ pᵢ`, a Plücker coordinate of the tangent line. It
  belongs to the *opposite* pair: with `[k l] = xₖ D xₗ - xₗ D xₖ`, the
  `W₀₁, W₀₂, W₀₃, W₁₂, W₁₃, W₂₃` are `[2 3], [3 1], [1 2], [0 3], [2 0], [0 1]`. The largest norm of
  a `Wᵢⱼ` is `f = ‖T.plucker‖`.
* `Aᵢⱼ` (`planeTerm`): `xⱼ Wᵢⱼ / xᵢ⁶`.
* `P` (`pluckerPairSum`): `x₀ x₁ W₀₁ + x₂ x₃ W₂₃`, which is `D (x₀ x₁ x₂ x₃)` modulo two.
* *order* (`Tangent.perm`): a permutation of the coordinates, never a valuation. It is *sorted*
  (`IsSorted`) if `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1`; then `ν = |x₂|`, and `ν f` is
  `scaledPluckerNorm`.
* *pairing* (`pairing`): one of the splittings `01|23`, `02|13`, `03|12`, numbered `1`, `2`, `3`.
* *tube* of the pairing `ij|kl` (`InTube`): the vectors near a line `xᵢ⁷ + xⱼ⁷ = xₖ⁷ + xₗ⁷ = 0` of
  the surface that point nearly along it: both sums cancel, and `|Wᵢⱼ|, |Wₖₗ| < f`.
* *congruent at scale `r`* (`CongruentAtScale`, `≡`): of norm at most `r`, differing by less than
  `r`. *Modulo two* means congruent at the scale of the natural bound, given `|2| < 1`.

Used in later files:

* *degree*, *weight*: the degree of an expression in `x` (under `x ↦ c x`), and in the vector `D x`.
  So `Wᵢⱼ`, `Aᵢⱼ`, `η` have the degrees `2`, `-3`, `-3` and weight one.
* `Λᵢⱼ` (`ratioLogDeriv`): `Wᵢⱼ / (xₖ xₗ) = ± D log (xₖ / xₗ)`; and `g = Λ₀₃ Λ₁₃ Λ₂₃`.
* *arithmetic derivative* (`IsArithmeticDeriv`): a map `δ` such that the error
  `δ (a + b) - δ a - δ b` is nearly `√(a b)`; not an arithmetic derivation of `New.Vojta`.
* *curve with two derivatives* (`CurveWithTwoDerivatives`): a curve on the surface with no constant
  ratio `xᵢ / xⱼ`, a regular vector field `D`, and such a `δ` at each point.
* *area* `η` (`area`): the canonical 2-form of the surface on `D x` and `δ x`, up to the factor `7`.
* *jet* (`CurveWithTwoDerivatives.jet`): the triple `x`, `D x`, `δ x` at a point of the curve, in a
  given order. A *chart* is an order with the set of points where it is used (`chartDomain`).
* `Eₖ` (`planeCoeff`): `xₖ⁶ (η² - Aₖ₀ A₀₁ - Aₖ₂ A₂₃)`, of weight two; the coefficients of the plane.
* `Hₖ` (`weightSevenForm`): `(Y Λ₀₃)² Λₖ₃` for `k = 0, 1, 2`, where `Y` (`weightTwoForm`) is
  `Λ₁₃ Λ₂₃` plus a multiple of `E₁`. They have degree zero and weight seven. Where `E` is small,
  `Hₖ` is nearly `g² Λₖ₃`; the square is the least power of `g` that cancels the poles of the `Λₖ₃`,
  and it makes `H₀ H₁ H₂` nearly the seventh power `g⁷`.
* *constant plane* (`ConstantPlane`): constants `cₖ` to which the `Eₖ`, over their bound, reduce.
-/

open Equiv IsUltrametricDist TwoAdic

noncomputable section

namespace FermatSeptic

/-- Three distinct indices stand first, second and last in some order. -/
theorem exists_perm_of_nodup {k l m : Fin 4} (distinct : [k, l, m].Nodup) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 3 = m := by
  decide +revert +kernel

/-- The *pairing* of `i ≠ j`: the splitting of the four indices into the pair `i j` and the other
pair. It is named by the partner of `0`, which is the exclusive or of `i` and `j`; so `01|23`,
`02|13`, `03|12` are `1`, `2`, `3`. For `i = j` the value is `0`. -/
abbrev pairing (i j : Fin 4) : Fin 4 := i ^^^ j

/-- The index that is paired with `m` in the pairing named `a`. -/
abbrev partner (a m : Fin 4) : Fin 4 := a ^^^ m

@[simp]
theorem pairing_partner (a m : Fin 4) : pairing (partner a m) m = a := by decide +revert

/-- The exchange `i ↦ 2 + i` of the pairs `01` and `23`, which sends `3` to `1`, keeps every
pairing. -/
@[simp]
theorem pairing_two_add (k : Fin 4) : pairing (2 + k) 1 = pairing k 3 := by decide +revert

@[simp]
theorem pairing_eq_zero_iff (i j : Fin 4) : pairing i j = 0 ↔ i = j := by decide +revert

/-- A symmetric property holds for the pairs of the pairing `01|23` if it holds for `0 1` and
`2 3`. -/
theorem forall_pairing_eq {p : Fin 4 → Fin 4 → Prop} (symm : ∀ i j, p i j → p j i) (fst : p 0 1)
    (snd : p 2 3) : ∀ i j, pairing i j = pairing 2 3 → p i j := by
  simpa +decide [Fin.forall_fin_succ] using ⟨fst, symm _ _ fst, snd, symm _ _ snd⟩

/-- A permutation of the four indices preserves the relation of lying in the same pairing. -/
@[simp]
theorem pairing_apply_eq_iff (σ : Perm (Fin 4)) (i j k l : Fin 4) :
    pairing (σ i) (σ j) = pairing (σ k) (σ l) ↔ pairing i j = pairing k l := by
  decide +revert +kernel

/-- `xₖ⁶ cₗ - xₗ⁶ cₖ`, a Plücker coordinate of the line in which the plane `∑ cᵢ yᵢ = 0` meets the
tangent plane `∑ xᵢ⁶ yᵢ = 0` of the surface at `x`. -/
def minor {R : Type*} [CommRing R] (c x : Fin 4 → R) (k l : Fin 4) : R :=
  x k ^ 6 * c l - x l ^ 6 * c k

/-- A point `x` of the surface `∑ xᵢ⁷ = 0` off the coordinate planes and off the lines
`xᵢ⁷ + xⱼ⁷ = xₖ⁷ + xₗ⁷ = 0`, with a tangent vector. The example is the vector `D x` of a curve on
the surface with a vector field `D`. The vector is recorded by two planes that cut out the line
spanned by `x` and `D x`. One is the tangent plane `∑ xᵢ⁶ yᵢ = 0`, as `∑ xᵢ⁷ = ∑ xᵢ⁶ D xᵢ = 0`. The
other, `∑ pᵢ yᵢ = 0`, is stored. In the example it is `det (y, x, D x) / x₀⁶ = 0` in the coordinates
`1, 2, 3`: then `p₀ = 0` and `p₁ = (x₂ D x₃ - x₃ D x₂) / x₀⁶`, and `p₂`, `p₃` follow by cycling
`1, 2, 3`.

Adding a multiple of the tangent plane to `p` keeps the vector, a factor scales it, and an odd
permutation of the coordinates changes its sign. The `pᵢ` are stored in place of `D x` since they
forget the multiples of `x` in `D x`, are permuted with the coordinates, and make the relations
among the Plücker coordinates identities. A second direction `δ x` at the point is recorded by the
map `δ`; this file does not use it, and later files read the area that it spans with `D x`
(`Tangent.area`). -/
structure Tangent (F : Type*) [Field F] where
  /-- The point. -/
  x : Fin 4 → F
  /-- The coefficients `pᵢ` of a second plane through the tangent line. -/
  plane : Fin 4 → F
  /-- The second direction, as a derivative of elements of the field. -/
  δ : F → F
  ne_zero : ∀ i, x i ≠ 0
  /-- The point lies on none of the lines `xᵢ⁷ + xⱼ⁷ = xₖ⁷ + xₗ⁷ = 0`. -/
  pow_add_pow_ne_zero : ∀ ⦃i j⦄, i ≠ j → x i ^ 7 + x j ^ 7 ≠ 0
  /-- The tangent line meets no edge of the tetrahedron: no Plücker coordinate vanishes. -/
  minor_ne_zero : ∀ i j, i ≠ j → minor plane x i j ≠ 0
  /-- The point lies on the surface. -/
  sum_pow : ∑ i, x i ^ 7 = 0
  /-- The point lies on the second plane. -/
  sum_mul : ∑ i, plane i * x i = 0

namespace Tangent

/-! ### Plücker coordinates -/

section Field

variable {F : Type*} [Field F] (T : Tangent F)

/-- The same tangent vector with the coordinates in the order `σ`. -/
@[simps]
def perm (σ : Perm (Fin 4)) : Tangent F where
  x i := T.x (σ i)
  plane i := T.plane (σ i)
  δ := T.δ
  ne_zero i := T.ne_zero (σ i)
  pow_add_pow_ne_zero _ _ ne := T.pow_add_pow_ne_zero (σ.injective.ne ne)
  minor_ne_zero _ _ ne := T.minor_ne_zero _ _ (σ.injective.ne ne)
  sum_pow := (sum_comp σ fun i ↦ T.x i ^ 7).trans T.sum_pow
  sum_mul := (sum_comp σ fun i ↦ T.plane i * T.x i).trans T.sum_mul

/-- The Plücker coordinate `Wᵢⱼ = xᵢ⁶ pⱼ - xⱼ⁶ pᵢ` of the tangent line, a minor of the two planes
through it. For a vector `D x` it is `± (xₖ D xₗ - xₗ D xₖ)`, where `k l` is the opposite pair. -/
def plucker : Fin 4 → Fin 4 → F := minor T.plane T.x

/-- `Aᵢⱼ = xⱼ Wᵢⱼ / xᵢ⁶`. The plane through the tangent line and the `i`-th vertex of the coordinate
tetrahedron is `∑ⱼ Wᵢⱼ yⱼ / xᵢ⁶ = 0`, and `Aᵢⱼ` is its `j`-th term at the point `x`. The area that
the vector spans with a second tangent vector (`Tangent.area`) is a linear form in the latter with
the coefficients `A₀₁` and `A₂₃`. -/
def planeTerm (i j : Fin 4) : F := T.x j * T.plucker i j / T.x i ^ 6

/-- `P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃`. For a vector `D x` it is `D (x₀ x₁ x₂ x₃)` modulo two. The plane
`∑ Eₖ yₖ = 0` of the file `PlaneCoeff` has the minors `Wₖₗ P` with the tangent plane. -/
def pluckerPairSum : F := T.x 0 * T.x 1 * T.plucker 0 1 + T.x 2 * T.x 3 * T.plucker 2 3

theorem plucker_perm (σ : Perm (Fin 4)) (i j : Fin 4) :
    (T.perm σ).plucker i j = T.plucker (σ i) (σ j) := rfl

theorem plucker_comm (i j : Fin 4) : T.plucker j i = -T.plucker i j := (neg_sub _ _).symm

@[simp]
theorem plucker_self (i : Fin 4) : T.plucker i i = 0 := sub_self _

@[simp]
theorem plucker_eq_zero {i j : Fin 4} : T.plucker i j = 0 ↔ i = j :=
  ⟨not_imp_not.1 (T.minor_ne_zero i j), by simp +contextual⟩

/-- The minors `Bᵢⱼ` of any plane `∑ cⱼ yⱼ = 0` have `∑ⱼ xⱼ Bᵢⱼ = xᵢ⁶ ∑ⱼ cⱼ xⱼ`. -/
theorem sum_mul_minor (c : Fin 4 → F) (i : Fin 4) :
    ∑ j, T.x j * minor c T.x i j = T.x i ^ 6 * ∑ j, c j * T.x j := by
  -- The other terms add up to `-cᵢ ∑ xⱼ⁷ = 0`.
  linear_combination (norm := skip) -c i * T.sum_pow
  simp only [minor, Fin.sum_univ_four]
  ring

/-- The point lies on the plane with the coefficients `Wᵢⱼ` through the `i`-th vertex. -/
theorem sum_mul_plucker (i : Fin 4) : ∑ j, T.x j * T.plucker i j = 0 := by
  rw [plucker, sum_mul_minor, T.sum_mul, mul_zero]

/-- The row relation at the vertex `0`: `x₁ W₀₁ = -(x₂ W₀₂ + x₃ W₀₃)`. -/
theorem mul_plucker_zero_one :
    T.x 1 * T.plucker 0 1 = -(T.x 2 * T.plucker 0 2 + T.x 3 * T.plucker 0 3) :=
  eq_neg_of_add_eq_zero_left (by simpa [Fin.sum_univ_four, add_assoc] using T.sum_mul_plucker 0)

theorem sum_planeTerm (i : Fin 4) : ∑ j, T.planeTerm i j = 0 := by
  simp [planeTerm, ← Finset.sum_div, T.sum_mul_plucker]

/-- The plane with the coefficients `Wₙⱼ` contains the line: `xᵢ⁶ Wₙⱼ - xⱼ⁶ Wₙᵢ = Wᵢⱼ xₙ⁶`. -/
theorem minor_plucker (n i j : Fin 4) :
    minor (T.plucker n) T.x i j = T.plucker i j * T.x n ^ 6 := by
  simp only [plucker, minor]
  ring

/-- A plane whose minors are proportional to the `Wᵢⱼ` passes through the point. -/
theorem sum_mul_eq_zero_of_minor_eq {c : Fin 4 → F} {p : F}
    (minor_eq : ∀ i j, minor c T.x i j = T.plucker i j * p) : ∑ k, c k * T.x k = 0 := by
  -- One has `x₀⁶ ∑ cₖ xₖ = p ∑ xₖ W₀ₖ = 0`.
  simpa [minor_eq, ← mul_assoc, ← Finset.sum_mul, sum_mul_plucker, T.ne_zero]
    using T.sum_mul_minor c 0

theorem pow_add_pow_eq_neg : T.x 0 ^ 7 + T.x 1 ^ 7 = -(T.x 2 ^ 7 + T.x 3 ^ 7) := by
  rw [eq_neg_iff_add_eq_zero, ← add_assoc, ← T.sum_pow, Fin.sum_univ_four]

/-- The sum `x₂⁷ + x₃⁷` times `W₀₂` is a combination of `W₀₁` and `W₂₃`. -/
theorem pow_add_pow_mul_plucker : (T.x 2 ^ 7 + T.x 3 ^ 7) * T.plucker 0 2 =
    -(T.x 2 ^ 6 * (T.x 1 * T.plucker 0 1) + T.x 0 ^ 6 * T.x 3 * T.plucker 2 3) := by
  -- Eliminate `W₀₃` from the row relation and the minor `2 3` of the row.
  have line : T.x 2 ^ 6 * T.plucker 0 3 - T.x 3 ^ 6 * T.plucker 0 2 = T.plucker 2 3 * T.x 0 ^ 6 :=
    T.minor_plucker 0 2 3
  linear_combination T.x 2 ^ 6 * T.mul_plucker_zero_one - T.x 3 * line

end Field

/-! ### Sizes -/

variable {Ω : Type*} [NormedField Ω] (T : Tangent Ω)

/-- The product `ν f` of `ν = |x₂|` and the largest norm `f = ‖T.plucker‖` of a Plücker coordinate
(the sup norm of the matrix). If `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1`, it bounds the terms
`Aᵢⱼ = xⱼ Wᵢⱼ / xᵢ⁶` with `|xⱼ| ≤ |xᵢ|` (`IsSorted.norm_planeTerm_le`): for the units `x₀`, `x₁` use
`x₁ W₀₁ = -(x₂ W₀₂ + x₃ W₀₃)`. An expression of weight `d`, that is, of degree `d` in the vector, is
compared between two such orders at the scale `(ν f)ᵈ`. -/
def scaledPluckerNorm : ℝ := ‖T.x 2‖ * ‖T.plucker‖

/-- The order of the coordinates is sorted: the point has norm one, and
`|x₃| ≤ |x₂| ≤ |x₁| ≤ |x₀|`. -/
@[mk_iff]
structure IsSorted : Prop where
  /-- The largest coordinate has norm one. -/
  norm_x : ‖T.x‖ = 1
  /-- The norms of the coordinates decrease. -/
  antitone : Antitone fun i ↦ ‖T.x i‖

/-- The vector lies in the *tube* of the pairing `a`. For `01|23` this says that the point is
close to a line `x₀⁷ + x₁⁷ = x₂⁷ + x₃⁷ = 0` of the surface, such as `(1, -1, s, -s)`, the leading
terms of both sums cancelling, and that the vector points nearly along it: `W₀₁` and `W₂₃`, which
vanish on the line, are smaller than the largest Plücker coordinate. Two orders are compared up to
an error `(ν f)²`, and the `Eₖ`, `Hₖ` are shown to bound `ν f` only off the tubes
(`IsBoundedBy.scaledPluckerNorm_le`). So in a tube just one order is used, up to the exchange of the
two pairs, which keeps the `Eₖ` exactly. -/
@[mk_iff]
structure InTube (a : Fin 4) : Prop where
  /-- The number `a` names a pairing. -/
  ne_zero : a ≠ 0
  /-- For both pairs `i j` the leading terms of `xᵢ⁷ + xⱼ⁷` cancel and `Wᵢⱼ` is not largest. -/
  lt : ∀ i j, pairing i j = a →
    ‖T.x i ^ 7 + T.x j ^ 7‖ < max ‖T.x i ^ 7‖ ‖T.x j ^ 7‖ ∧ ‖T.plucker i j‖ < ‖T.plucker‖

/-- The vector lies in none of the three tubes. -/
def OffTubes : Prop := ∀ a, ¬T.InTube a

theorem norm_x_pos (i : Fin 4) : 0 < ‖T.x i‖ := norm_pos_iff.2 (T.ne_zero i)

/-- `f = ‖T.plucker‖` is the largest norm of a Plücker coordinate `Wᵢⱼ`. At a point of norm one it
measures the length of the tangent vector. -/
theorem norm_plucker_le_iff {r : ℝ} : ‖T.plucker‖ ≤ r ↔ ∀ i j, ‖T.plucker i j‖ ≤ r := by
  simp only [pi_norm_le_iff_of_nonempty]

theorem norm_plucker_le (i j : Fin 4) : ‖T.plucker i j‖ ≤ ‖T.plucker‖ :=
  T.norm_plucker_le_iff.1 le_rfl i j

theorem norm_plucker_pos : 0 < ‖T.plucker‖ := (T.norm_plucker_le 0 1).trans_lt' (by simp)

theorem scaledPluckerNorm_pos : 0 < T.scaledPluckerNorm :=
  mul_pos (T.norm_x_pos 2) T.norm_plucker_pos

@[simp]
theorem norm_plucker_perm (σ : Perm (Fin 4)) : ‖(T.perm σ).plucker‖ = ‖T.plucker‖ :=
  eq_of_forall_ge_iff fun _ ↦ by
    rw [norm_plucker_le_iff, norm_plucker_le_iff]
    exact σ.forall₂_congr σ .rfl

@[simp]
theorem norm_x_perm (σ : Perm (Fin 4)) : ‖(T.perm σ).x‖ = ‖T.x‖ :=
  σ.surjective.pi_norm_comp T.x

variable {T} {i j n : Fin 4} {r : ℝ} [IsUltrametricDist Ω]

/-- If four numbers have the sum zero, each has at most the norm of another one. -/
theorem _root_.FermatSeptic.exists_ne_norm_le {a : Fin 4 → Ω} (sum_eq : ∑ i, a i = 0) (n : Fin 4) :
    ∃ m ≠ n, ‖a n‖ ≤ ‖a m‖ := by
  simpa [sum_eq] using
    exists_norm_finsetSum_le_of_nonempty (t := .erase .univ n) ⟨n + 1, by simp⟩ a

/-- If `|xᵢ⁶|, |xⱼ⁶| ≤ r`, the minor `i j` of a plane is at most `r` times its largest
coefficient. -/
theorem norm_minor_le (c : Fin 4 → Ω) (hi : ‖T.x i ^ 6‖ ≤ r) (hj : ‖T.x j ^ 6‖ ≤ r) :
    ‖minor c T.x i j‖ ≤ r * ‖c‖ := by
  apply norm_sub_le_of_both_le <;> grw [norm_mul, norm_le_pi_norm c, ‹‖T.x _ ^ 6‖ ≤ r›]

/-- **Modulo two, `P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃` is symmetric in the coordinates.** Let `|2| < 1`, and
let the plane `∑ cₖ yₖ = 0` contain the tangent line, with the minors `Wᵢⱼ p`. Take the coordinates
in any order `σ`. If `|cᵢ xᵢ xⱼ⁷| ≤ r` for all `i ≤ j` in this order, then `P p` differs by less
than `r` from `∑ cₖ xₖ⁸`, which does not depend on the order. -/
theorem norm_pluckerPairSum_mul_sub_lt [Fact (‖(2 : Ω)‖ < 1)] {c : Fin 4 → Ω} {p : Ω}
    (minor_eq : ∀ i j, minor c T.x i j = T.plucker i j * p) (σ : Perm (Fin 4)) (pos : 0 < r)
    (le : ∀ i j, i ≤ j → ‖c (σ i) * T.x (σ i) * T.x (σ j) ^ 7‖ ≤ r) :
    ‖(T.perm σ).pluckerPairSum * p - ∑ k, c k * T.x k ^ 8‖ < r := by
  -- With `zᵢ = cᵢ xᵢ` and `uᵢ = xᵢ⁷` one has `P p = u₀ z₁ - u₁ z₀ + u₂ z₃ - u₃ z₂`. As
  -- `∑ zᵢ = ∑ uᵢ = 0`, this is `∑ zᵢ uᵢ - 2 ∑_{i ≤ j} zᵢ uⱼ`.
  let z (i) := c (σ i) * T.x (σ i)
  let u (i) := T.x (σ i) ^ 7
  have plane : ∑ i, z i = 0 :=
    (T.perm σ).sum_mul_eq_zero_of_minor_eq fun i j ↦ minor_eq (σ i) (σ j)
  have surface : ∑ i, u i = 0 := (T.perm σ).sum_pow
  have eq : ∑ k, c k * T.x k ^ 8 - (T.perm σ).pluckerPairSum * p =
      2 * ∑ i, ∑ j with i ≤ j, z i * u j := by
    linear_combination (norm := skip) -(z 0 + z 1) * surface - (u 2 + u 3) * plane
    simp [z, u, ← sum_comp σ (fun k ↦ c k * T.x k ^ 8), pluckerPairSum, plucker_perm, add_mul,
      mul_assoc, ← minor_eq, minor, Finset.sum_filter, Fin.sum_univ_four]
    ring
  rw [norm_sub_rev, eq]
  exact norm_two_mul_lt pos <| norm_sum_le_of_forall_le_of_nonneg pos.le fun i _ ↦
    norm_sum_le_of_forall_le_of_nonneg pos.le fun j hj ↦ le i j (by simpa using hj)

/-! ### Points of norm one -/

section Normalised

variable (hx : ‖T.x‖ = 1)
include hx

omit [IsUltrametricDist Ω] in
/-- A point of norm one has a coordinate of norm one. -/
theorem exists_unit : ∃ n, ‖T.x n‖ = 1 := (IsGreatest.pi_norm T.x).1.imp fun _ eq ↦ eq.trans hx

omit [IsUltrametricDist Ω] in
/-- At a point of norm one the powers of the coordinates have norm at most one. -/
theorem norm_x_pow_le_one (i : Fin 4) (d : ℕ) : ‖T.x i ^ d‖ ≤ 1 := by
  grw [norm_pow, norm_le_pi_norm T.x, hx, one_pow]

/-- At a point of norm one, `|Wᵢⱼ| ≤ r f` if `|xᵢ⁶|, |xⱼ⁶| ≤ r`. -/
theorem norm_plucker_le_mul (hi : ‖T.x i ^ 6‖ ≤ r) (hj : ‖T.x j ^ 6‖ ≤ r) :
    ‖T.plucker i j‖ ≤ r * ‖T.plucker‖ := by
  -- For a unit `xₙ`, `Wᵢⱼ` is a minor of the row `Wₙₖ` up to a unit.
  obtain ⟨n, unit⟩ := exists_unit hx
  grw [← norm_le_pi_norm T.plucker n]
  · simpa [minor_plucker, unit] using norm_minor_le (T.plucker n) hi hj
  · exact (norm_nonneg _).trans hi

/-- At a point of norm one let the plane `∑ cₖ yₖ = 0` contain the tangent line, with the minors
`Wᵢⱼ p`. Then `f |p| ≤ max |cₖ|`. -/
theorem norm_plucker_mul_le_of_minor_eq {c : Fin 4 → Ω} {p : Ω}
    (minor_eq : ∀ i j, minor c T.x i j = T.plucker i j * p) : ‖T.plucker‖ * ‖p‖ ≤ ‖c‖ := by
  suffices ∀ i j, ‖p * T.plucker i j‖ ≤ ‖c‖ by
    simpa only [mul_comm ‖T.plucker‖, ← norm_smul, pi_norm_le_iff_of_nonempty]
  intro i j
  simpa [minor_eq, mul_comm] using
    norm_minor_le c (norm_x_pow_le_one hx i 6) (norm_x_pow_le_one hx j 6)

/-- If both Plücker coordinates inside a pairing are small, one across it is largest. Let `i j k l`
be the four indices, `xᵢ` a unit and `|xₗ| ≤ |xₖ|`, at a point of norm one, and let `f` be the
largest norm of a Plücker coordinate. If `|Wᵢⱼ| < f` and `|Wₖₗ| < |xₖ|⁶ f`, then `|Wᵢₖ| = f`. -/
theorem norm_plucker_eq_of_lt {k l : Fin 4} (all : ∀ m, m ∈ [i, j, k, l]) (unit : ‖T.x i‖ = 1)
    (le : ‖T.x l‖ ≤ ‖T.x k‖) (fst : ‖T.plucker i j‖ < ‖T.plucker‖)
    (snd : ‖T.plucker k l‖ < ‖T.x k‖ ^ 6 * ‖T.plucker‖) : ‖T.plucker i k‖ = ‖T.plucker‖ := by
  -- Otherwise `Wᵢₗ` is less than `f` too. But the `Wᵢₘ` bound all Plücker coordinates.
  refine (T.norm_plucker_le i k).eq_of_not_lt fun third ↦ ?_
  have pos := T.norm_x_pos k
  have eq : T.x k ^ 6 * T.plucker i l = T.plucker k l * T.x i ^ 6 + T.x l ^ 6 * T.plucker i k := by
    rw [← T.minor_plucker i, minor, sub_add_cancel]
  have fourth : ‖T.plucker i l‖ < ‖T.plucker‖ := by
    refine lt_of_mul_lt_mul_left ?_ (pow_pos pos 6).le
    nth_rw 1 [← norm_pow, ← norm_mul, eq]
    exact norm_add_lt_of_both_lt (by simpa [unit]) (by grw [norm_mul, norm_pow, le, third])
  have entries : ∀ m ∈ [i, j, k, l], ‖T.plucker i m‖ < ‖T.plucker‖ := by
    simp [T.norm_plucker_pos, fst, third, fourth]
  have row : ‖T.plucker i‖ < ‖T.plucker‖ :=
    (pi_norm_lt_iff T.norm_plucker_pos).2 fun m ↦ entries m (all m)
  exact row.not_ge (by simpa [unit] using norm_plucker_mul_le_of_minor_eq hx (T.minor_plucker i))

end Normalised

/-! ### Sorted orders -/

namespace IsSorted

variable (h : T.IsSorted)
include h

omit [IsUltrametricDist Ω] in
theorem three_le (i : Fin 4) : ‖T.x 3‖ ≤ ‖T.x i‖ := h.antitone (by omega)

omit [IsUltrametricDist Ω] in
theorem norm_x_le_one (i : Fin 4) : ‖T.x i‖ ≤ 1 := (norm_le_pi_norm T.x i).trans h.norm_x.le

omit [IsUltrametricDist Ω] in
/-- In a sorted order, if the smallest coordinate `x₃` is a unit, then all four are. -/
theorem norm_x_eq_one (three : 1 ≤ ‖T.x 3‖) (i : Fin 4) : ‖T.x i‖ = 1 :=
  (h.norm_x_le_one i).antisymm (three.trans (h.three_le i))

omit [IsUltrametricDist Ω] in
/-- In a sorted order `x₀` is largest, so it is a unit. -/
theorem norm_x_zero : ‖T.x 0‖ = 1 := by
  obtain ⟨n, unit⟩ := exists_unit h.norm_x
  exact (h.norm_x_le_one 0).antisymm (unit.ge.trans (h.antitone n.zero_le))

/-- In a sorted order `x₀` and `x₁` are units, since a second term of `∑ xᵢ⁷ = 0` has norm one. -/
theorem norm_x_eq_one_of_lt_two (lt_two : i < 2) : ‖T.x i‖ = 1 := by
  obtain ⟨m, ne, le⟩ : ∃ m ≠ 0, 1 ≤ ‖T.x m‖ := by
    simpa [h.norm_x_zero, one_le_pow_iff_of_nonneg] using exists_ne_norm_le T.sum_pow 0
  exact (h.norm_x_le_one i).antisymm (le.trans (h.antitone (by omega)))

theorem norm_x_one : ‖T.x 1‖ = 1 := h.norm_x_eq_one_of_lt_two (by decide)

/-- In a sorted order `|x₃| ≤ |x₂| ≤ |x₁| = |x₀|`. -/
theorem norm_x_le (le : j < 2 ∨ j ≤ i) : ‖T.x i‖ ≤ ‖T.x j‖ := by
  obtain lt | le := le
  · exact (h.norm_x_le_one i).trans_eq (h.norm_x_eq_one_of_lt_two lt).symm
  · exact h.antitone le

/-- In a sorted order `|Wᵢⱼ| ≤ |xₙ|⁶ f` if `|xᵢ|, |xⱼ| ≤ |xₙ|`. -/
theorem norm_plucker_le_pow_mul (hi : ‖T.x i‖ ≤ ‖T.x n‖) (hj : ‖T.x j‖ ≤ ‖T.x n‖) :
    ‖T.plucker i j‖ ≤ ‖T.x n‖ ^ 6 * ‖T.plucker‖ :=
  norm_plucker_le_mul h.norm_x (by grw [norm_pow, hi]) (by grw [norm_pow, hj])

/-- If `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1`, the Plücker coordinates `W₀₁` and `W₂₃`, those of the
pairing `01|23`, have norm at most `|x₂| max |Wₖₗ|`. -/
theorem norm_plucker_le_of_pairing (pair : pairing i j = pairing 2 3) :
    ‖T.plucker i j‖ ≤ T.scaledPluckerNorm := by
  -- For `W₀₁` use the row relation, in which `x₁` is a unit; and `|W₂₃| ≤ |x₂|⁶ f`.
  have fst := calc ‖T.plucker 0 1‖
    _ = ‖T.x 2 * T.plucker 0 2 + T.x 3 * T.plucker 0 3‖ := by
        rw [← norm_neg (_ + _), ← mul_plucker_zero_one, norm_mul, h.norm_x_one, one_mul]
    _ ≤ T.scaledPluckerNorm :=
        norm_add_le_of_both_le (by grw [norm_mul, norm_plucker_le, scaledPluckerNorm])
          (by grw [norm_mul, norm_plucker_le, h.three_le 2, scaledPluckerNorm])
  have snd : ‖T.plucker 2 3‖ ≤ T.scaledPluckerNorm := by
    grw [h.norm_plucker_le_pow_mul le_rfl (h.three_le 2), scaledPluckerNorm,
      pow_le_of_le_one (norm_nonneg _) (h.norm_x_le_one 2) (by simp)]
  -- The bound is symmetric in a pair, as `Wⱼᵢ = -Wᵢⱼ`.
  exact forall_pairing_eq (p := (‖T.plucker · ·‖ ≤ _))
    (fun i j le ↦ by rwa [plucker_comm, norm_neg]) fst snd i j pair

/-- Let `|x₃| ≤ |x₂| ≤ |x₁| = |x₀| = 1`. The term `Aᵢⱼ = xⱼ Wᵢⱼ / xᵢ⁶` of the plane through the
`i`-th vertex has norm at most `|x₂| max |Wₖₗ|` if `|xⱼ| ≤ |xᵢ|`. -/
theorem norm_planeTerm_le (le : ‖T.x j‖ ≤ ‖T.x i‖) : ‖T.planeTerm i j‖ ≤ T.scaledPluckerNorm := by
  -- One has `|Aᵢⱼ| ≤ |xⱼ| f`. This leaves the units `x₀`, `x₁`, for which `|Aᵢⱼ| = |Wᵢⱼ|`.
  obtain le_two | lt := le_or_gt ‖T.x j‖ ‖T.x 2‖
  · have plucker_le : ‖T.plucker i j‖ ≤ ‖T.x i‖ ^ 6 * ‖T.plucker‖ :=
      h.norm_plucker_le_pow_mul le_rfl le
    calc ‖T.planeTerm i j‖ = ‖T.x j‖ * ‖T.plucker i j‖ / ‖T.x i‖ ^ 6 := by simp [planeTerm]
      _ ≤ ‖T.x 2‖ * (‖T.x i‖ ^ 6 * ‖T.plucker‖) / ‖T.x i‖ ^ 6 := by gcongr
      _ = T.scaledPluckerNorm := by
          rw [scaledPluckerNorm]
          field [(T.norm_x_pos i).ne']
  have hi : i < 2 := h.antitone.reflect_lt (lt.trans_le le)
  have hj : j < 2 := h.antitone.reflect_lt lt
  obtain rfl | pair : i = j ∨ pairing i j = pairing 2 3 := by
    clear * - hi hj
    revert i j
    decide
  · simp [planeTerm, T.scaledPluckerNorm_pos.le]
  · simpa [planeTerm, h.norm_x_eq_one_of_lt_two, hi, hj] using h.norm_plucker_le_of_pairing pair

/-- Let `|2| < 1`. The values of `P = x₀ x₁ W₀₁ + x₂ x₃ W₂₃` in a sorted order and in any other
differ by less than `|x₂| max |Wᵢⱼ|`. -/
theorem norm_pluckerPairSum_perm_sub_lt [Fact (‖(2 : Ω)‖ < 1)] (σ : Perm (Fin 4)) :
    ‖(T.perm σ).pluckerPairSum - T.pluckerPairSum‖ < T.scaledPluckerNorm := by
  -- In each order `P x₀⁶` is close to `∑ W₀ₖ xₖ⁸`, as the `xₖ W₀ₖ = x₀⁶ A₀ₖ` are at most `ν f`.
  have term_le (k) : ‖T.plucker 0 k * T.x k‖ ≤ T.scaledPluckerNorm := by
    simpa [planeTerm, h.norm_x_zero, mul_comm] using h.norm_planeTerm_le (h.antitone k.zero_le)
  have close (τ) : ‖(T.perm τ).pluckerPairSum * T.x 0 ^ 6 - ∑ k, T.plucker 0 k * T.x k ^ 8‖ <
      T.scaledPluckerNorm :=
    norm_pluckerPairSum_mul_sub_lt (T.minor_plucker 0) τ T.scaledPluckerNorm_pos fun i j _ ↦ by
      grw [norm_mul, norm_pow, h.norm_x_le_one, one_pow, mul_one, term_le]
  simpa [← sub_mul, h.norm_x_zero] using! norm_sub_lt_of_both_lt (close σ) (close 1)

end IsSorted

omit [IsUltrametricDist Ω] in
/-- A point of norm one has a sorted order. -/
theorem exists_isSorted (hx : ‖T.x‖ = 1) : ∃ σ, (T.perm σ).IsSorted :=
  ⟨Tuple.sort fun i ↦ -‖T.x i‖, by simpa, by simpa using (Tuple.monotone_sort fun i ↦ -‖T.x i‖).neg⟩

/-- A point of norm one is sorted if `x₃` is smallest and `x₂` second smallest. -/
theorem isSorted_of_le (hx : ‖T.x‖ = 1) (three : ‖T.x 3‖ ≤ ‖T.x 2‖) (zero : ‖T.x 2‖ ≤ ‖T.x 0‖)
    (one : ‖T.x 2‖ ≤ ‖T.x 1‖) : T.IsSorted := by
  -- By the equation of the surface `x₁` is at most another coordinate, hence at most `x₀`.
  obtain ⟨m, ne, le⟩ : ∃ m ≠ 1, ‖T.x 1‖ ≤ ‖T.x m‖ := by
    simpa [pow_le_pow_iff_left₀] using exists_ne_norm_le T.sum_pow 1
  have first : ‖T.x 1‖ ≤ ‖T.x 0‖ := by
    obtain rfl | rfl | rfl : m = 0 ∨ m = 2 ∨ m = 3 := by omega
    all_goals linarith
  exact ⟨hx, Fin.antitone_iff_succ_le.2 (by simp [Fin.forall_fin_succ, first, one, three])⟩

/-! ### Tubes -/

omit [IsUltrametricDist Ω] in
theorem inTube_perm (σ : Perm (Fin 4)) :
    (T.perm σ).InTube (pairing i j) ↔ T.InTube (pairing (σ i) (σ j)) := by
  rw [inTube_iff, inTube_iff]
  exact and_congr (by simp) (σ.forall_congr fun _ ↦ σ.forall_congr fun _ ↦ by simp [plucker_perm])

omit [IsUltrametricDist Ω] in
theorem OffTubes.perm (off : T.OffTubes) (σ : Perm (Fin 4)) : (T.perm σ).OffTubes := fun a tube ↦
  off (pairing (σ a) (σ 0)) ((inTube_perm σ).1 (by simpa))

/-- **Test for a tube.** At a point of norm one let `x₀` be a unit, and let `ν` be any number with
`|x₃| ≤ ν ≤ |x₁|, |x₂|`; in a sorted order one may take `|x₂|`. Let `f` be the largest norm of a
Plücker coordinate `Wᵢⱼ`. If `|x₀ x₁ W₀₁ + x₂ x₃ W₂₃| < ν f` and `|W₂₃| < |x₂|⁶ f`, the vector
points nearly along a line `x₀⁷ + x₁⁷ = x₂⁷ + x₃⁷ = 0` (`InTube`). -/
theorem inTube_of_norm_pluckerPairSum_lt (hx : ‖T.x‖ = 1) (unit : ‖T.x 0‖ = 1) {ν : ℝ}
    (three_le : ‖T.x 3‖ ≤ ν) (le_one : ν ≤ ‖T.x 1‖) (le_two : ν ≤ ‖T.x 2‖)
    (small : ‖T.pluckerPairSum‖ < ν * ‖T.plucker‖)
    (snd : ‖T.plucker 2 3‖ < ‖T.x 2‖ ^ 6 * ‖T.plucker‖) : T.InTube (pairing 2 3) := by
  -- The second term of `P` is less than `ν f`, so the first is too. Then `|W₀₂| = f`, and
  -- `(x₂⁷ + x₃⁷) W₀₂` is a combination of `W₀₁` and `W₂₃`.
  set f := ‖T.plucker‖
  have two_pos : 0 < ‖T.x 2‖ := T.norm_x_pos 2
  have ν_pos : 0 < ν := (T.norm_x_pos 3).trans_le three_le
  have two_le : ‖T.x 2‖ ≤ 1 := (norm_le_pi_norm T.x 2).trans hx.le
  have snd_lt : ‖T.plucker 2 3‖ < f := by grw [snd, two_le, one_pow, one_mul]
  have mul_snd : ‖T.x 2 * T.x 3 * T.plucker 2 3‖ < ν * f := by
    grw [norm_mul, norm_mul, two_le, three_le, one_mul, snd_lt]
  have mul_fst : ‖T.x 1 * T.plucker 0 1‖ < ν * f := by
    simpa [pluckerPairSum, unit] using norm_sub_lt_of_both_lt small mul_snd
  have fst : ‖T.plucker 0 1‖ < f := lt_of_mul_lt_mul_left (a := ‖T.x 1‖)
    (by grw [← norm_mul, mul_fst, le_one]) (norm_nonneg _)
  have large : ‖T.plucker 0 2‖ = f :=
    norm_plucker_eq_of_lt hx (by decide) unit (three_le.trans le_two) fst snd
  -- Both terms of the combination are less than `|x₂|⁷ f`.
  have term_fst : ‖T.x 2 ^ 6 * (T.x 1 * T.plucker 0 1)‖ < ‖T.x 2‖ ^ 7 * f :=
    calc _ < ‖T.x 2‖ ^ 6 * (‖T.x 2‖ * f) := by grw [norm_mul, norm_pow, mul_fst, le_two]
      _ = _ := by ring
  have term_snd : ‖T.x 0 ^ 6 * T.x 3 * T.plucker 2 3‖ < ‖T.x 2‖ ^ 7 * f :=
    calc _ = ‖T.x 3‖ * ‖T.plucker 2 3‖ := by simp [unit]
      _ < ‖T.x 2‖ * (‖T.x 2‖ ^ 6 * f) := by grw [three_le, le_two, snd]
      _ = _ := by ring
  have near : ‖T.x 2 ^ 7 + T.x 3 ^ 7‖ < ‖T.x 2‖ ^ 7 := lt_of_mul_lt_mul_right (a := f)
    (calc _ = ‖(T.x 2 ^ 7 + T.x 3 ^ 7) * T.plucker 0 2‖ := by rw [norm_mul, large]
      _ < _ := by
        rw [pow_add_pow_mul_plucker, norm_neg]
        exact norm_add_lt_of_both_lt term_fst term_snd) (norm_nonneg _)
  -- The same sum is `-(x₀⁷ + x₁⁷)`.
  have near' : ‖T.x 0 ^ 7 + T.x 1 ^ 7‖ < ‖T.x 0 ^ 7‖ := by
    grw [pow_add_pow_eq_neg, norm_neg, near, two_le, norm_pow, unit]
  -- The conditions for a tube are symmetric in a pair, and the pairs `0 1` and `2 3` meet them.
  refine ⟨by simp, forall_pairing_eq ?_ ?_ ?_⟩
  · intro i j both
    rwa [add_comm, max_comm, plucker_comm, norm_neg]
  · exact ⟨lt_max_of_lt_left near', fst⟩
  · exact ⟨lt_max_of_lt_left (by rwa [norm_pow]), snd_lt⟩

namespace InTube

variable {a b : Fin 4} (tube : T.InTube a)
include tube

/-- In a tube the two coordinates of a pair have the same norm. -/
theorem norm_x_eq (pair : pairing i j = a) : ‖T.x i‖ = ‖T.x j‖ := by
  simpa [pow_left_inj₀] using norm_eq_of_add_norm_lt_max (tube.lt i j pair).1

variable (hx : ‖T.x‖ = 1)
include hx

/-- Let the vector point nearly along a line of the pairing `a` (`InTube`), and let `xᵢ` and `xⱼ` be
units from different pairs. Then `Wᵢⱼ` has the largest norm among the Plücker coordinates. -/
theorem norm_plucker_eq (hi : ‖T.x i‖ = 1) (hj : ‖T.x j‖ = 1) (ne : i ≠ j)
    (across : pairing i j ≠ a) : ‖T.plucker i j‖ = ‖T.plucker‖ := by
  obtain ⟨m, n, all, first, second⟩ :
      ∃ m n, (∀ k, k ∈ [i, m, j, n]) ∧ pairing i m = a ∧ pairing j n = a := by
    have ha := tube.ne_zero
    clear * - ha ne across
    revert a i j
    decide +kernel
  -- Let `m` and `n` be the partners of `i` and `j`. In the tube `|xₙ| = |xⱼ|` and
  -- `|Wᵢₘ|, |Wⱼₙ| < f`.
  exact norm_plucker_eq_of_lt hx all hi (le := (tube.norm_x_eq second).ge)
    (fst := (tube.lt i m first).2) (snd := by simpa [hj] using (tube.lt j n second).2)

/-- At a point of norm one the three tubes are disjoint. -/
theorem unique (tube' : T.InTube b) : a = b := by
  -- Otherwise a unit coordinate and its partner in `b`, also a unit, lie across the pairs of `a`.
  by_contra ne
  obtain ⟨n, unit⟩ := exists_unit hx
  obtain ⟨m, rfl⟩ : ∃ m, pairing m n = b := ⟨_, pairing_partner b n⟩
  have unit' : ‖T.x m‖ = 1 := (tube'.norm_x_eq rfl).trans unit
  have lt : ‖T.plucker m n‖ < ‖T.plucker‖ := (tube'.lt m n rfl).2
  have eq : ‖T.plucker m n‖ = ‖T.plucker‖ :=
    tube.norm_plucker_eq hx unit' unit (by simpa using tube'.ne_zero) (across := .symm ne)
  exact lt.ne eq

/-- At a point of norm one, a vector in the tube of a pairing has an order by decreasing norm whose
last two indices form a pair. It can be taken increasing on both pairs. -/
theorem exists_isSorted :
    ∃ σ, (T.perm σ).IsSorted ∧ a = pairing (σ 2) (σ 3) ∧ σ 0 < σ 1 ∧ σ 2 < σ 3 := by
  -- Put last the pair that contains the index `m` of a smallest coordinate. A check of all
  -- pairings `a` and all `m` finds such an order that is increasing on both pairs.
  obtain ⟨m, least⟩ := Finite.exists_min fun i ↦ ‖T.x i‖
  obtain ⟨σ, last, rfl, order⟩ : ∃ σ : Perm (Fin 4), (σ 2 = m ∨ σ 3 = m) ∧ a = pairing (σ 2) (σ 3) ∧
      σ 0 < σ 1 ∧ σ 2 < σ 3 := by
    have ha := tube.ne_zero
    clear * - ha
    revert a m
    decide +kernel
  -- In the tube both coordinates of the last pair have the same norm, so both are smallest.
  have pair_eq : ‖T.x (σ 2)‖ = ‖T.x (σ 3)‖ := tube.norm_x_eq rfl
  have two_le (i) : ‖T.x (σ 2)‖ ≤ ‖T.x i‖ := by
    obtain rfl | rfl := last
    · exact least i
    · exact pair_eq.trans_le (least i)
  have sorted : (T.perm σ).IsSorted :=
    isSorted_of_le (by simpa) pair_eq.ge (two_le (σ 0)) (two_le (σ 1))
  exact ⟨σ, sorted, rfl, order⟩

end InTube

end Tangent

end FermatSeptic
