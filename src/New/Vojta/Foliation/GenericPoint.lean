import Lib.Elimination.Derivation.Tangent
import Lib.Elimination.Polynomial.Support
import Lib.Growth.Exponential
import Lib.LinearAlgebra.Subspace.EchelonBasis
import Lib.NumberField.Discriminant.Basic

/-!
# Generic points of large height

This file and `Calculus` let numbers be treated as functions, for the induction on foliations in
step 10 of the overview; `Foliation.Main` has the plan of the folder, and this file its glossary.
Think of a sequence of points `t` over a number field `k` and a unit of height `J → ∞`. Numbers of
height `o(J)` play the constants, the coordinates of `t` have no relation of bounded degree over
them and play independent variables, heights are `O(J)` and errors `o(J)`. In the ultraproduct of
such a sequence the constants form a subfield over which the coordinates of `t` are algebraically
independent. The bounds below make this effective. At first skip them and read: *constant* as height
`o(J)`; *generic* as transcendental over the constants; *small algebraic* as algebraic over them and
`t`; `a J` as `O(J)`, `J / a` as `o(J)`; and `slowest _`, `𝓈 _`, a level, a complexity or the room
as "bounded". The main result, `GenericPoint.adjoin`, is an effective choice of a transcendence
basis.

## The bounds

"No relation of bounded degree over numbers of height `o(J)`" needs two thresholds: equations in use
lie below the first, and `t` has no relation up to the far larger second. Both are *levels*, that is
indices `i` of the slowest growth scale `slowest i = 2 ^ 2 ^ (i ^ 2 + i)`; an algebraic operation
costs a bounded number of levels. An equation of level `i` has *size* (degree, and `log₂` of the
`ℓ¹`-norm) at most `slowest i` and constants of height at most `Λ.heightThreshold i = J / 2 ^
slowest (top - i)`. Four integers `a ≤ A ≪ i ≪ top` are in use. Levels must exceed counts such as `a
= 𝓈 s`; hence terms like `slowest (𝓈 (s + 22))`, the size of equations at a level above bounded
powers of `a`.

* `a` bounds the data of a statement: counts, and numbers of algebraic operations (*complexity*),
  by `a`, heights by `a J`; errors are `J / a`. It is a term `𝓈 s` of a second growth scale, with
  `𝓈 s ^ 𝓈.dim s ≤ 𝓈 (s + 1)`, so `𝓈 (s + 20)` only means "above bounded powers of `a`". In this
  folder `s` is called an index, and *level* always refers to `slowest`.
* `A`, the *room* of the point, is above every `a` in use.
* `i ≥ 200 A`, the *level of the point*, is the first threshold. An operation costs at most `100`
  levels, so equations stay below the level `2 i`; tangent spaces are taken at `2 i` and `3 i`. As
  `i` is far above `A`, counts may serve as exponents in elimination. The second threshold is `A i`.
* `top ≥ 2 A i` only fixes the heights:
  `slowest top ≪ Λ.heightThreshold 1 ≪ Λ.heightThreshold 2 ≪ ⋯ ≪ J`.

The least case, one coordinate `t`: `A = 21`, `i = 4200`, `A i = 88200`, `top = 176400`. The
constants have height at most `J / 2 ^ slowest 172200`. The number `t` is generic if it is no root
of size `slowest 88200` over the numbers of height at most `J / 2 ^ slowest 88200`. With `top`
larger by `10` these roots have height far below `J / 21`, so every `t` of at least that height is
generic.

## Glossary

* *small root* of size `g` over a set `S` (`smallPolyRoots g S`): a root of a nonzero polynomial of
  size `g` in the unknown and elements of `S`; the word is said of the equation, not of the root. A
  tuple has a *small relation* (`HasSmallRelation g S`) if it is a zero of such a polynomial in
  several unknowns.
* *constants* of level `i`: the elements of `k` of height at most `Λ.heightThreshold i`.
* *generic point* of level `i` with room `A`: a tuple `t` with no relation of size `slowest (A * i)`
  over the constants of level `A * i`.
* *small algebraic* of *complexity* `a`: a small root of size `slowest (i + 100 a)` over `t` and the
  constants of level `i`. It counts algebraic operations and rises by one with each. For example
  `√t₁` has complexity `0`, and the rules give its derivative `1 / (2 √t₁)` the complexity `1`.
  `IsSmallAlgebraic` says this of the entries of a tuple; `IsSmallAlgebraicFamily`, a *family with
  the bound* `a`, also bounds the number by `a` and the heights by `a J`. A subspace spanned by
  small algebraic vectors imitates one that is defined over the algebraic functions of `t`.
* `deriv`, `dlog`, `bracket`: derivatives of small algebraic numbers along tangent vectors at `t`,
  by implicit differentiation, and the Lie bracket of vectors with such entries. `dlogNorm f` is the
  seminorm `u ↦ ‖dlog f (u)‖` at a place.
* *foliation* (`IsFoliation`): a subspace `W` at a point `t`, the tangent space of the leaf, that is
  spanned by vector fields and contains their brackets. Numbers `f` with `dlog f` injective give the
  tangent space `T` a norm at each place (`GenericPoint.norm`).
* *height* of a subspace: an average of log norms over the places, the negative of an Arakelov
  degree. A line `k u` has the height `avg log ‖u‖_w` (`AdelicNorm.height`), so "degree `≳ 0`" is
  "height `≲ 0`". The *normal height* `height T - height W` is the height of `T / W`.
* *height of a form*: at most `s` if its log operator norms average at most `s`
  (`IsFormOfHeightLE`); `s` may be negative. A form is a vector of the dual space, so the sign
  turns: a nonzero form on a line `L` has the height `-height L`. `Main` has a table of these signs.
* *first integrals*: numbers whose differentials vanish on `W`.
-/

open NumberField Size Set
open GrowthScale (slowest)

namespace Foliation

/-- The parameters of a ladder of bounds for equations over the number field `k`. Level `s` allows
polynomials of size `slowest s` and constants of height a tiny fraction of `J`. It imitates the
function field case, where constants have height zero and degrees are bounded: what is bounded at
one level is negligible a few levels higher. -/
structure DegreeHeightScale (k : Type) [Field k] [NumberField k] where
  /-- A bound for all levels: at least twice the level up to which a generic point has no relation
  (`GenericPoint.le_top`). The factor two keeps the heights `heightThreshold i` in use far apart. -/
  top : ℕ
  /-- The bound against which heights are measured: constants have height far below `J`, the numbers
  studied have height at most a bounded multiple of `J`. -/
  J : ℝ
  /-- `J` is at least `2 ^ D` times the error term of `k` (that is
  `(1 + log d) ^ D + log |disc k| / d`, `d` the degree), for `D` the size of level `top`. So the
  error term is at most the height of level `0`. -/
  le_J : slowest.exp 2 top * degreeDiscrError k (slowest top) ≤ J

namespace DegreeHeightScale

variable {k : Type} [Field k] [NumberField k] (Λ : DegreeHeightScale k)
    {U ι κ : Type}

/-- The bound for the heights of constants at level `i`: `J / 2 ^ slowest (top - i)`, where
`slowest.exp 2 j = 2 ^ slowest j`. For the levels in use, `i ≤ top / 2`, it grows with `i` by
factors beyond all sizes in use. -/
noncomputable def heightThreshold (i : ℕ) : ℝ := Λ.J / slowest.exp 2 (Λ.top - i)

/-- The constants of level `i`: the elements of `k` of height at most `Λ.heightThreshold i`. -/
noncomputable abbrev constants (i : ℕ) : Set k := numbersOfHeightLE k (Λ.heightThreshold i)

/-- A generic point: a tuple `t` with no small polynomial relation, whose coordinates imitate
independent variables. Computations at the point use the constants of its `level` and polynomials
of a size a little above it, in at most `A = room` operations and variables. No nonzero polynomial
with the size and the constants of the far higher level `A * level` vanishes at `t`. -/
structure GenericPoint (U : Type) [Fintype U] where
  /-- The coordinates. -/
  t : U → k
  /-- The room at the point: a number above all counts of variables and operations, written `A` in
  the comments. -/
  room : ℕ
  /-- The room exceeds the number of coordinates; the margin `20` is slack for short computations.
  -/
  le_room : Fintype.card U + 20 ≤ room
  /-- The level whose constants occur in equations over `t`. -/
  level : ℕ
  /-- A computation of `2 A` operations, each of `100` levels, at most doubles the level. -/
  le_level : 200 * room ≤ level
  /-- The ladder `Λ` reaches twice the level up to which `t` has no relation. -/
  le_top : 2 * (room * level) ≤ Λ.top
  /-- The point has no relation of level `A * level`. The short tangent theorem, applied at a level
  `i`, needs the absence of relations at a level about `a i`, for an `a` below `A`
  (`height_range_dlog_le`). -/
  free : ¬ HasSmallRelation (slowest (room * level)) (Λ.constants (room * level)) t

variable {Λ} {i j n : ℕ} {c : ℝ}

/-! ### Heights -/

theorem one_le_J : 1 ≤ Λ.J :=
  (one_le_mul_of_one_le_of_one_le ((slowest.exp 2).one_le_cast _)
    (one_le_degreeDiscrError ..)).trans Λ.le_J

theorem J_pos : 0 < Λ.J := one_pos.trans_le one_le_J

variable {𝓈 : GrowthScale} {s : ℕ}

theorem J_div_pos : 0 < Λ.J / 𝓈 s := div_pos J_pos (𝓈.cast_pos s)

/-- If `c * 𝓈 s ≤ 𝓈 n`, then `c` errors `J / 𝓈 n` add up to at most the error `J / 𝓈 s`. -/
theorem mul_J_div_le (hc : c * 𝓈 s ≤ 𝓈 n) : c * (Λ.J / 𝓈 n) ≤ Λ.J / 𝓈 s :=
  (mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left (GrowthScale.mul_inv_le_inv hc) J_pos.le)

theorem J_div_le (hn : 𝓈 s ≤ n) : Λ.J / n ≤ Λ.J / 𝓈 s :=
  div_le_div_of_nonneg_left J_pos.le (𝓈.cast_pos s) (Nat.cast_le.2 hn)

theorem constants_mono : Monotone Λ.constants :=
  fun _ _ _ _ low ↦ low.trans (J_div_le ((slowest.exp 2).mono (by omega)))

theorem heightThreshold_le_J : Λ.heightThreshold i ≤ Λ.J :=
  div_le_self J_pos.le ((slowest.exp 2).one_le_cast _)

/-- **The error term of the field is negligible.** For `B` the size of a level `j ≤ top`, the error
term `degreeDiscrError k B`, which is `(1 + log d) ^ B + log |disc k| / d` with `d = [k : ℚ]`, is at
most the bound for the heights of constants at every level. -/
theorem degreeDiscrError_le_heightThreshold (hj : j ≤ Λ.top) :
    degreeDiscrError k (slowest j) ≤ Λ.heightThreshold i :=
  calc _ ≤ degreeDiscrError k (slowest Λ.top) := degreeDiscrError_mono k (slowest.mono hj)
    _ ≤ Λ.J / slowest.exp 2 Λ.top := (le_div_iff₀' ((slowest.exp 2).cast_pos _)).2 Λ.le_J
    _ ≤ _ := J_div_le ((slowest.exp 2).mono (by omega))

theorem one_le_heightThreshold : 1 ≤ Λ.heightThreshold i :=
  (one_le_degreeDiscrError ..).trans (degreeDiscrError_le_heightThreshold le_rfl)

/-- From the level `i` to the next the bound for the heights of constants grows by at least the
factor `2 ^ slowest j`, if `i + j < top`. -/
theorem mul_heightThreshold_le_succ (hij : i + j < Λ.top) :
    slowest.exp 2 j * Λ.heightThreshold i ≤ Λ.heightThreshold (i + 1) := by
  -- The two bounds are `J` divided by the terms `t + 1` and `t ≥ j` of the scale `slowest.exp 2`.
  obtain ⟨t, top_eq⟩ : ∃ t, Λ.top = t + (i + 1) := ⟨Λ.top - (i + 1), by omega⟩
  have le : slowest.exp 2 j * (Λ.J / slowest.exp 2 (t + 1)) ≤ Λ.J / slowest.exp 2 t :=
    mul_J_div_le (by small)
  simpa [heightThreshold, top_eq, Nat.add_sub_assoc] using le

/-- **What is algebraic over constants is constant.** A root of an equation of size `slowest j` over
the constants of level `i` is a constant of level `i + 1`, if `i + j + 3 < top`. -/
theorem mem_constants_of_mem_smallPolyRoots {a : k}
    (ha : a ∈ smallPolyRoots (slowest j) (Λ.constants i))
    (hij : i + j + 3 < Λ.top) : a ∈ Λ.constants (i + 1) :=
  calc absLogHeight₁ a
    _ ≤ slowest.exp 2 (j + 3) * Λ.heightThreshold i :=
        absLogHeight₁_le_two_pow_mul_of_mem_smallPolyRoots ha one_le_heightThreshold fun _ ↦ id
    _ ≤ Λ.heightThreshold (i + 1) := mul_heightThreshold_le_succ hij

namespace GenericPoint

variable [Fintype U] (P : Λ.GenericPoint U)

theorem mul_level_le : 20 * P.level ≤ P.room * P.level :=
  Nat.mul_le_mul_right _ (le_of_add_le_right P.le_room)

/-- A generic point has no relation up to `A` times its level. -/
theorem not_hasSmallRelation (hi : i ≤ P.room * P.level) :
    ¬ HasSmallRelation (slowest i) (Λ.constants i) P.t :=
  mt (·.mono (slowest.mono hi) (constants_mono hi)) P.free

/-- **Error terms are negligible against `J`.** Let `c * 𝓈 s ≤ 2 ^ 𝓈 n`, with `𝓈 n` at most the room
`A` at the point. Then `c (8 (1 + log d) + log |disc k| / d) ≤ J / 𝓈 s`, for `d = [k : ℚ]`. The
second factor is the loss in the geometry of numbers over `k`. -/
theorem mul_logDegreeRootDiscr_le_J_div (hA : 𝓈 n ≤ P.room) {c : ℕ} (hc : c * 𝓈 s ≤ 2 ^ 𝓈 n) :
    c * logDegreeRootDiscr k ≤ Λ.J / 𝓈 s := by
  -- The top level is far above the room, and `J` is above `2 ^ slowest top` times the error of `k`.
  have room_le : 𝓈 n + 3 ≤ Λ.top := by linarith [P.le_level, P.mul_level_le, P.le_top, P.le_room]
  have factor := calc c * 𝓈 s * 8
    _ ≤ 2 ^ (𝓈 n + 3) := by lia
    _ ≤ slowest.exp 2 Λ.top :=
      Nat.pow_le_pow_right two_pos (room_le.trans slowest.strictMono.le_apply)
  rw [le_div_iff₀ (𝓈.cast_pos s), mul_right_comm]
  calc _ ≤ c * 𝓈 s * 8 * degreeDiscrError k (slowest Λ.top) := by
        grw [logDegreeRootDiscr_le_mul_degreeDiscrError k (slowest.one_le Λ.top), mul_assoc _ 8]
    _ ≤ slowest.exp 2 Λ.top * degreeDiscrError k (slowest Λ.top) :=
        mod_cast mul_degreeDiscrError_mono factor le_rfl
    _ ≤ Λ.J := Λ.le_J

variable {P} in
/-- In particular `c` itself, such as a squared dimension, is at most `J / 𝓈 s`. -/
theorem le_J_div (hA : 𝓈 n ≤ P.room) {c : ℕ} (hc : c * 𝓈 s ≤ 2 ^ 𝓈 n) : c ≤ Λ.J / 𝓈 s := by
  grw [← P.mul_logDegreeRootDiscr_le_J_div hA hc, ← one_le_logDegreeRootDiscr k, mul_one]

variable {P} in
/-- The usual error: `c` shares `J / 𝓈 j` and a count `N` add up to at most `J / 𝓈 s`, if
`c * 𝓈 (s + 1) ≤ 𝓈 j`, `N * 𝓈 (s + 1) ≤ 2 ^ 𝓈 n` and `𝓈 n` is at most the room. -/
theorem mul_J_div_add_le (hA : 𝓈 n ≤ P.room) {N : ℕ} (hc : c * 𝓈 (s + 1) ≤ 𝓈 j)
    (hN : N * 𝓈 (s + 1) ≤ 2 ^ 𝓈 n) : c * (Λ.J / 𝓈 j) + N ≤ Λ.J / 𝓈 s := by
  grw [mul_J_div_le hc, le_J_div hA hN, ← two_mul]
  exact mul_J_div_le (by small)

/-! ### Small algebraic numbers -/

/-- The small algebraic numbers of complexity `a` at a generic point: the roots of the nonzero
one-variable polynomials given by an integer polynomial in the unknown, the coordinates and the
constants of the point, whose size is `100 a` levels above that of the point. They imitate algebraic
functions of `t`; a square root of a coordinate is an example. An algebraic operation takes at most
`100` levels, so it raises the complexity by one. -/
noncomputable abbrev smallAlgebraic (a : ℕ) : Set k :=
  smallPolyRoots (slowest (P.level + 100 * a)) (Λ.constants P.level ∪ range P.t)

/-- Every entry of the tuple `y` is small algebraic of complexity `a`. -/
abbrev IsSmallAlgebraic (a : ℕ) (y : ι → k) : Prop := ∀ l, y l ∈ P.smallAlgebraic a

/-- A family `f` of at most `a` numbers, small algebraic of complexity `a`, each of absolute
logarithmic height at most `a J`. -/
structure IsSmallAlgebraicFamily [Fintype ι] (a : ℕ) (f : ι → k) : Prop where
  card_le : Fintype.card ι ≤ a
  isSmallAlgebraic : P.IsSmallAlgebraic a f
  height_le : ∀ l, absLogHeight₁ (f l) ≤ a * Λ.J

variable {P} {a b : ℕ} {x : k} {y : ι → k} {M : Submodule k (ι → k)}

/-- Compares two complexities, which are sums of numerals, multiples of `A` and terms of a growth
scale.
-/
macro "order_le" : tactic =>
  `(tactic| solve | omega | grind only [le_room] | small)

/-- What takes at most `100` levels from numbers of complexity `a` has complexity `a + 1`. -/
theorem mem_smallAlgebraic_succ
    (hx : x ∈ smallPolyRoots (slowest (P.level + 100 * a + 100))
      (Λ.constants P.level ∪ range P.t)) :
    x ∈ P.smallAlgebraic (a + 1) := hx

theorem IsSmallAlgebraic.mono (hy : P.IsSmallAlgebraic a y)
    (hab : a ≤ b := by order_le) : P.IsSmallAlgebraic b y := fun l ↦
  mem_smallPolyRoots_of_le (hy l) (by omega)

/-- A value of a small integer polynomial at no more than `2 a` numbers of complexity `a` has
complexity `a + 1`: eliminating the numbers costs ten levels. -/
theorem IsSmallAlgebraic.mem_of_mem_smallPolyValues [Fintype ι] (hy : P.IsSmallAlgebraic a y)
    (card : Fintype.card ι ≤ 2 * a)
    (hx : x ∈ smallPolyValues (slowest (P.level + 100 * a)) (range y)) :
    x ∈ P.smallAlgebraic (a + 1) :=
  mem_smallAlgebraic_succ <|
    mem_smallPolyRoots_trans_range (y := y) (by small) (by small) (by small)

/-- **The solutions of a linear system are algebraic.** Let `M` be a subspace of `k ^ ι`, `#ι ≤ A`,
spanned by vectors of complexity `a`. Let `V` be cut out in `M` by a family `θ` of linear forms
(possibly empty) that send vectors of complexity `a` to numbers of complexity `b ≥ a`. Then the
vectors of an echelon basis of `V` have complexity `b + 1`. -/
theorem isSmallAlgebraic_echelonBasis [Fintype ι]
    (hM : M.IsSpannedBy (P.IsSmallAlgebraic a)) (card : Fintype.card ι ≤ P.room) (hab : a ≤ b)
    (θ : κ → Module.Dual k (ι → k)) {V : Submodule k (ι → k)}
    (hθ : ∀ i y, P.IsSmallAlgebraic a y → θ i y ∈ P.smallAlgebraic b)
    (cut : ∀ y, y ∈ V ↔ y ∈ M ∧ ∀ i, θ i y = 0) (E : V.EchelonBasis) (s) :
    P.IsSmallAlgebraic (b + 1) (E.row s) := fun l ↦ by
  -- The forms and the entries at the pivots make a linear map `φ` that is injective on `M`. At
  -- a row `y` its entries are `0` and `1`.
  set y := E.row s
  obtain ⟨mem, zero⟩ := (cut y).1 (E.mem s)
  let φ : _ →ₗ[k] κ ⊕ Fin _ → k := .pi (Sum.elim θ (.proj ∘ E.pivot))
  have unique : Disjoint M φ.ker := Submodule.disjoint_def.2 fun u hu killed ↦
    have solution : u ∈ V := (cut u).2 ⟨hu, fun i ↦ congrFun killed (.inl i)⟩
    E.eq_zero_of_pivot solution fun s ↦ congrFun killed (.inr s)
  have hφ (u) (hu : P.IsSmallAlgebraic a u) : P.IsSmallAlgebraic b (φ u) :=
    Sum.forall.2 ⟨(hθ · u hu), fun _ ↦ hu.mono hab _⟩
  have hy : P.IsSmallAlgebraic b (φ y) := by
    rintro (i | s)
    · simp [φ, zero, zero_mem_smallPolyRoots]
    · simp [φ, y, E.row_pivot, ite_mem, zero_mem_smallPolyRoots, one_mem_smallPolyRoots]
  -- Write `y = c B` in a small algebraic basis `B`. Some of the equations form an invertible system
  -- for `c`; solve it by Cramer's rule.
  obtain ⟨B, sized, spans, independent⟩ := hM.exists_basis
  obtain ⟨c, combination : ∑ a, c a • B a = y⟩ :=
    (Submodule.mem_span_range_iff_exists_fun k).1 (spans.ge mem)
  obtain ⟨I, det⟩ := linearIndependent_iff_exists_det_ne_zero.1 (independent.map (spans ▸ unique))
  set N := Matrix.of fun a b ↦ (φ ∘ B) a (I b)
  have solves : Matrix.vecMul c N = φ y ∘ I := by
    ext
    simp [← combination, N, Matrix.vecMul, dotProduct]
  have cramer : c = Matrix.vecMul (φ y ∘ I) N⁻¹ := by
    simp [← solves, N.mul_nonsing_inv det.isUnit]
  have formula : y l = ∑ a, (∑ e, φ y (I e) * N⁻¹ e a) * B a l :=
    calc y l = ∑ a, c a * B a l := by simp [← combination]
      _ = _ := by simp only [cramer, Matrix.vecMul, dotProduct, Function.comp_apply]
  -- The entries of `N` have complexity `b`, that is level `n`. Inverting costs `25` levels.
  let n := P.level + 100 * b
  have rank_le : Module.finrank k M ≤ n := by grind [M.finrank_le_card, P.le_level]
  have few : Module.finrank k M ^ 2 ≤ slowest.dim n :=
    slowest.le_dim_of_le_two_pow (Nat.sq_le_two_pow_succ _) (by omega)
  have inverse (e a) :
      N⁻¹ e a ∈ smallPolyRoots (slowest (n + 25)) (Λ.constants P.level ∪ range P.t) :=
    inv_apply_mem_smallPolyRoots (by simpa) (fun a e ↦ hφ _ (sized a) (I e)) e a
  -- Two products and two sums, with `hy` and `sized`, cost less than the `75` levels left.
  clear hφ
  rw [formula]
  exact mem_smallAlgebraic_succ (by small)

/-! ### Families -/

namespace IsSmallAlgebraicFamily

variable [Fintype ι] [Fintype κ]

theorem mono (h : P.IsSmallAlgebraicFamily a y) (hab : a ≤ b := by small) :
    P.IsSmallAlgebraicFamily b y where
  card_le := h.card_le.trans hab
  isSmallAlgebraic := h.isSmallAlgebraic.mono hab
  height_le l := (h.height_le l).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) Λ.J_pos.le)

/-- At most `a` members of a family with the bound `a` form such a family. -/
theorem comp (h : P.IsSmallAlgebraicFamily a y) (e : κ → ι) (card : Fintype.card κ ≤ a) :
    P.IsSmallAlgebraicFamily a (y ∘ e) :=
  ⟨card, (h.isSmallAlgebraic <| e ·), (h.height_le <| e ·)⟩

/-- Two families with the bounds `a` and `b` together form a family with any bound `n ≥ a + b`. -/
theorem sumElim {z : κ → k} (hy : P.IsSmallAlgebraicFamily a y)
    (hz : P.IsSmallAlgebraicFamily b z) (hn : a + b ≤ n := by small) :
    P.IsSmallAlgebraicFamily n (Sum.elim y z) where
  card_le := by simpa using (add_le_add hy.card_le hz.card_le).trans hn
  isSmallAlgebraic := Sum.rec hy.isSmallAlgebraic.mono hz.isSmallAlgebraic.mono
  height_le := Sum.rec (hy.mono (by omega)).height_le (hz.mono (by omega)).height_le

/-- Families `y s` with the bound `a` together form a family with the bound `b`, if `b` is at least
`a` times their number. -/
theorem sigma {ι : κ → Type} [∀ s, Fintype (ι s)] {y : ∀ s, ι s → k}
    (h : ∀ s, P.IsSmallAlgebraicFamily a (y s))
    (hb : Fintype.card κ * a ≤ b) : P.IsSmallAlgebraicFamily b (Sigma.uncurry y) := by
  have larger (s : κ) : P.IsSmallAlgebraicFamily b (y s) :=
    (h s).mono ((Nat.le_mul_of_pos_left a (Fintype.card_pos_iff.2 ⟨s⟩)).trans hb)
  refine ⟨?_, fun p ↦ (larger p.1).isSmallAlgebraic p.2, fun p ↦ (larger p.1).height_le p.2⟩
  simpa using (Finset.sum_le_card_nsmul .univ _ a fun s _ ↦ (h s).card_le).trans hb

variable (h : P.IsSmallAlgebraicFamily (𝓈 s) y) {z : κ → k} (card : Fintype.card κ ≤ 𝓈 (s + 3))
include h card

/-- **Polynomial values of a small algebraic family form such a family.** Let `y` be at most
`a = 𝓈 s` numbers of complexity `a` and of height at most `a J`. Let `z` be at most `b = 𝓈 (s + 3)`
values at `y` of integer polynomials of size `a`. Then the `z l` have complexity `b` and height at
most `b J`. -/
theorem of_mem_smallPolyValues (hz : ∀ l, z l ∈ Size.smallPolyValues (𝓈 s) (range y)) :
    P.IsSmallAlgebraicFamily (𝓈 (s + 3)) z := by
  refine ⟨card, ?_, fun l ↦ ?_⟩
  · have next : P.IsSmallAlgebraic (𝓈 s + 1) z := fun l ↦
      h.isSmallAlgebraic.mem_of_mem_smallPolyValues (by linarith [h.card_le])
        (smallPolyValues_mono (by small) le_rfl (hz l))
    exact next.mono
  · exact absLogHeight₁_le_mul_of_mem_smallPolyRoots_range (by small) one_le_J h.card_le h.height_le

end IsSmallAlgebraicFamily

/-! ### Adjoining numbers -/

/-- **An effective transcendence basis.** Let a generic point and numbers `ω l` be given, any
`N + 1` of which have an integer relation of the size of the level of the point. Let `B - 20` bound
`N` plus the number of coordinates, and let the room `A` at the point be at least `B ^ (N + 2)`.
Then adding at most `N` of the `ω l` to the coordinates gives a generic point with room `B`, of at
least twice the level, at which all `ω l` have complexity zero. For `ω = (√t₁, x)` with `x`
unrelated to `t` one adds `x`. The levels used are `B ^ n` times that of the point, with
`n ≤ N + 2`; hence the room. -/
theorem adjoin [Fintype κ] (ω : κ → k) {B N : ℕ} (le_B : Fintype.card U + N + 20 ≤ B)
    (room : B ^ (N + 2) ≤ P.room)
    (dependent : ∀ p : Option (Fin N) ↪ κ, HasSmallRelation (slowest P.level) ∅ (ω ∘ p)) :
    ∃ (d : ℕ) (T : Fin d ↪ κ) (Q : Λ.GenericPoint (U ⊕ Fin d)), d ≤ N ∧
      Q.t = Sum.elim P.t (ω ∘ T) ∧ Q.room = B ∧ 2 * P.level ≤ Q.level ∧ Q.IsSmallAlgebraic 0 ω := by
  -- Take the levels `f n = B ^ n * level`, and let `S n` consist of `t` and the constants of `f n`.
  have le_level : 200 * B ≤ P.level := by
    grw [← P.le_level, ← room, ← Nat.le_self_pow (by omega)]
  let f (n : ℕ) := B ^ n * P.level
  let S (n : ℕ) := Λ.constants (f n) ∪ range P.t
  have mono : Monotone f := (pow_right_mono₀ (by omega)).mul_const' _
  have S_mono : Monotone S := (constants_mono.comp mono).union monotone_const
  have start : 2 * P.level ≤ f 1 := Nat.mul_le_mul_right _ (by lia)
  have few (p : Option (Fin N) ↪ κ) : HasSmallRelation (slowest (f 1)) (S 1) (ω ∘ p) :=
    (dependent p).mono (slowest.mono (by omega)) (empty_subset _)
  -- Pigeonhole. The largest number of `ω l` without relation at `f n` is at most `N` for `n = 1`
  -- and never grows, so it stays the same for one step at some `n ≤ N + 1`. Then all `ω l` are
  -- roots at `f n` over a part `T` that is still free at `f (n + 1)`.
  obtain ⟨n, ⟨le_n : 1 ≤ n, n_le : n ≤ 1 + 1 * N⟩, d, T, d_le : d ≤ N,
      root : ∀ l, ω l ∈ smallPolyRoots (slowest (f n)) (S n ∪ range (ω ∘ T)),
      new_free : ¬ HasSmallRelation (slowest (f (n + 1))) (S (n + 1)) (ω ∘ T)⟩ :=
    exists_comp_not_hasSmallRelation (slowest.mono.comp mono) (slowest.one_le (f 1)) S ω (c := 1)
      (N := N) (dependent := few) (mono := S_mono)
  have above : 2 * P.level ≤ f n := start.trans (mono le_n)
  have below : f (n + 1) ≤ P.room * P.level := by
    grw [← room]
    exact mono (show n + 1 ≤ N + 2 by omega)
  -- A relation of the longer point gives one of `t`, or one of the new coordinates over `t`.
  let t' := Sum.elim P.t (ω ∘ T)
  have free : ¬ HasSmallRelation (slowest (f (n + 1))) (Λ.constants (f (n + 1))) t' :=
    fun relation ↦ (hasSmallRelation_sumElim_iff.1 relation).elim
      (P.not_hasSmallRelation below) new_free
  -- So the longer point is generic of level `f n` with room `B`, as `f (n + 1) = B * f n`.
  rw [show f (n + 1) = B * f n by ring] at below free
  let Q : Λ.GenericPoint (U ⊕ Fin d) :=
    { t := t', room := B, level := f n, free
      le_room := by small
      le_level := by linarith only [le_level, above]
      le_top := by grw [below, P.le_top] }
  exact ⟨d, T, Q, d_le, rfl, rfl, above,
    fun l ↦ by simpa [smallAlgebraic, Q, S, t', union_assoc] using root l⟩

end GenericPoint

end DegreeHeightScale

end Foliation

