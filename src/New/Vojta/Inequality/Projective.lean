import Lib.Height.TangentSpace
import New.Vojta.Inequality.Determinant
import New.Vojta.TangentVectors.OffHypersurfaces

/-!
# Upper bounds for the height of a projective point for the canonical class

This file, a side branch of step 12 of the overview, bounds the height `h_K` of a projective point
for the canonical class `K`; the height bounds for abelian varieties (step 14) use it. Let
`y : ι → F` be homogeneous coordinates over a number field, with `y a = 1`; let `e : κ ↪ ι` pick `n`
of them as parameters, and let `h` be the absolute logarithmic height. An equation of *size* `g`
over a set `S ⊆ F` of constants is an integer polynomial of degree at most `g` and `ℓ¹`-norm at most
`2 ^ g` in the variables and the elements of `S`. Then `CanonicalClassHeightLE y S g A e`
(`Lib.Height.TangentSpace`) says that some vectors `v b`, for `b : κ`, are tangent to all equations
of `y` of size `g` over `S`, are dual to the parameters (`v b (e i)` is the identity matrix) and
have `h(frameMinor y v) - 2 n h(y) ≤ A`. Here `frameMinor y v` lists the `n × n` minors of the forms
`y_l dy_m - y_m dy_l` on the `v b`. On a smooth variety of dimension `n` the wedges of `n` such
forms generate `K(2 n)`, so the left side is `h_K` up to a constant of the variety. On `ℙ¹`, with
`y = (1, t)` and `v = (0, 1)`, the minors are `0` and `±1`, and it is `-2 h(y)`. On a smooth plane
curve `f = 0` of degree `N` they are proportional to the gradient of `f`, and it is
`(N - 3) h(y) + O(1)`.

As `y_l dy_m - y_m dy_l = y_l y_m dlog (y_m / y_l)`, a minor is a product of coordinates times a
logarithmic Jacobian of `n` ratios. The product cancels the pole of the Jacobian, so a bound for
these Jacobians bounds `h_K` with no counting function (`LogJacobiansLE.canonicalClassHeightLE`).
`LogJacobianBound` inserts the log Jacobian bound and gets Vojta's inequality with empty divisor.
The main theorem here, `canonicalClassHeightLE_of_not_hasSmallRelation` (for
`New.Abelian.ThetaBound.Szpiro`), needs only the short tangent theorem (step 9). Let `H` lie above
an error term in the degree and discriminant of `F` and far below `h(y)`, and let the constants be
the numbers of height at most `H`. Let each `y l` be a root of a small equation over the parameters
and the constants, and let the parameters have no small relation over the numbers of height at most
a small share of `h(y)`. Then that theorem gives `n` independent short log tangent vectors
(`IsShort`) of total log length at most `ε h(y)`
(`exists_isShort_det_ne_zero_of_not_hasSmallRelation`). Their determinants bound the Jacobians
(`IsShortOver.logJacobiansLE`), and by the product formula the dual basis has the same average bound
(`LogJacobiansLE.exists_dual`), up to `n ^ 2 ≤ ε h(y)`. So `h_K ≤ 2 ε h(y)`.
-/

open MvPolynomial NumberField Real Module LogTangent Size Matrix

namespace Vojta

variable {F κ ι : Type} [Field F] [NumberField F] [Fintype κ] [DecidableEq κ] [Fintype ι]
  {y : ι → F} {a : ι} {σ : GrowthScale} {s : ℕ}

variable (ha : y a = 1) {e : κ ↪ ι}
include ha

/-- **From ratios to the canonical class.** Let `y a = 1`, and write `q (l, m) = y m / y l` for the
point of all ratios, indexed by pairs; so `q (a, l) = y l`. Let `u b`, for `b : κ`, be vectors at
`q`, so that `u b (a, l)` is the velocity of `y l`. Suppose:
* `jacobians`: at each place `w` the forms `dlog q₁ ∧ ⋯ ∧ dlog qₙ` in `n = #κ` ratios have values at
  most `exp (γ w)` on `u`, up to one simple pole where a ratio is no unit, and `γ` has average at
  most `A` (`LogJacobiansLE` with `L = F`, so that its clause on inertia fields is void);
* `tangent`: the `u b` are tangent to the equations of `q` over `S` of size `σ (s + 2)`, a term of a
  growth scale; among them are `q (l, m) * q (a, l) = q (a, m)` for `y l ≠ 0`, which give the
  quotient rule;
* `dual`: the velocities `u b (a, e i)` of the parameters `y (e i)` form the identity matrix.

Then some vectors `v`, tangent to the equations of `y` of the same size over `S` and dual to the
parameters, have `h(frameMinor y v) ≤ 2 n h(y) + A` (`CanonicalClassHeightLE`): the bound `A` for
the logarithmic Jacobians bounds the height for the canonical class, with no counting function. The
hypothesis `0 ≤ A` only spares the check that some minor is nonzero. -/
theorem LogJacobiansLE.canonicalClassHeightLE {S : Set F} {u : κ → ι × ι → F} {A : ℝ}
    (jacobians : LogJacobiansLE F (fun p ↦ y p.2 / y p.1) A u) (hA : 0 ≤ A)
    (tangent : ∀ b, u b ∈ relationTangentSpace (σ (s + 2)) (fun p ↦ y p.2 / y p.1) S)
    (dual : ∀ b i, u b (a, e i) = if b = i then 1 else 0) :
    CanonicalClassHeightLE y S (σ (s + 2)) A e := by
  -- Take `v b l = u b (a, l)`. The pole costs at most a factor `exp |log |x||` for each ratio `x`,
  -- and `Place.abs_mul_mul_exp_abs_log_div_le` absorbs this factor.
  obtain ⟨γ, finite, average_le, det_le⟩ := jacobians
  set q := fun p : ι × ι ↦ y p.2 / y p.1
  have q_eq : q ∘ (a, ·) = y := funext fun l ↦ by simp [q, ha]
  let v (b l) := u b (a, l)
  have keeps (b) : v b ∈ relationTangentSpace (σ (s + 2)) y S := by
    rw [← q_eq]
    exact comp_mem_relationTangentSpace (tangent b) _
  refine ⟨v, keeps, dual, ?_⟩
  -- A minor is a product of coordinates times a determinant of logarithmic derivatives of ratios.
  let p (j : ι × ι) := y j.1 * y j.2
  let Δ (I : κ → ι × ι) := (of fun b i ↦ u b (I i) / q (I i)).det
  have minor_eq (I) : frameMinor y v I = (∏ i, p (I i)) * Δ I := by
    rw [← det_mul_row]
    exact congrArg det (Matrix.ext fun b i ↦ wedge_eq_mul_div ha (tangent b) (I i))
  -- The determinant's poles contribute at most `δ = ∑ |log |q (I i)||`; the product cancels it.
  let μ (w : Place F) := log (⨆ l, w.abs (y l))
  have local_le (w : Place F) (I) :
      w.abs (frameMinor y v I) ≤ exp (2 * Fintype.card κ * μ w + γ w) := by
    let δ := torusLocalHeight (q ∘ I) w
    have le : w.abs (Δ I) ≤ exp (γ w + δ) :=
      (det_le I w).le_of_abs_log_le (torusLocalHeight_nonneg _ w) (abs_log_le_torusLocalHeight _ w)
    have coord_le (l) : w.abs (y l) ≤ exp (μ w) := w.abs_le_exp_log_iSup y l
    calc w.abs (frameMinor y v I)
      _ ≤ w.abs (∏ i, p (I i)) * exp (δ + γ w) := by grw [minor_eq, map_mul, le, add_comm]
      _ = (∏ i, w.abs (p (I i)) * exp |log (w.abs (q (I i)))|) * exp (γ w) := by
          simp [δ, torusLocalHeight, exp_add, exp_sum, Finset.prod_mul_distrib, mul_assoc]
      _ ≤ (∏ _i : κ, exp (μ w) ^ 2) * exp (γ w) := by
          gcongr
          exact w.abs_mul_mul_exp_abs_log_div_le (coord_le _) (coord_le _)
      _ = _ := by simp [← exp_nat_mul, exp_add, mul_assoc, mul_left_comm]
  -- Average over the places.
  obtain zero | ne_zero := eq_or_ne (frameMinor y v) 0
  · rw [zero, absLogHeight_zero]
    positivity [absLogHeight_nonneg y]
  grw [absLogHeight_le_placeAverage ne_zero local_le, placeAverage_add, placeAverage_const_mul,
    ← absLogHeight_eq_placeAverage, average_le]

/-- **The canonical class over constants of low height.** Let `F` have degree `d` and discriminant
`D_F`, and let `H` lie above an error term in `d` and `D_F` and far below `h(y)`; the numbers of
height at most `H` are the constants. If `y` is algebraic over them and the parameters `y ∘ e` by
small equations, and the parameters have no small relation, then `h_K ≤ 2 ε h(y)`, with `ε`
independent of `F`.

All bounds are terms of the scale `𝒮 t = ack 5 t`. Choose first `s`, which fixes
`ε = 1 / 𝒮 (s + 12)`, and then any `r ≥ s + 44`; a larger `r` weakens `free` and strengthens `error`
and `large`. Let `y a = 1`, let `y` have at most `𝒮 s` coordinates, and suppose:
* `error`, `large`: `(1 + log d) ^ 𝒮 r + log |D_F| / d ≤ H ≤ h(y) / 𝒮 (r + 60)`;
* `root`: each `y l` is a root of a nonzero polynomial of size `𝒮 s` over `y ∘ e` and the constants;
* `free`: `y ∘ e` has no relation of size `𝒮 (s + 44)` over the larger set of numbers of height at
  most `h(y) / 𝒮 r`; this takes the place of "off a proper closed set".

Then `h(frameMinor y v) - 2 n h(y) ≤ 2 ε h(y)` for vectors `v` dual to `y ∘ e` and tangent to the
equations of `y` of size `𝒮 (s + 12)` over the constants. The ratios `y m / y l` are roots of that
size, so `exists_isShort_det_ne_zero_of_not_hasSmallRelation` is applied at the index `s + 12`; it
supplies the offsets `44 = 12 + 32` and `60`.

Example: let `y = (1, t, u)` lie on a smooth plane curve of degree `N ≥ 4` with a small equation
over the constants, and take the parameter `t`. A relation as in `free` would give
`h(t) ≤ 2 ^ 𝒮 (s + 47) h(y) / 𝒮 r`, which is impossible for `r` well above `s + 44`, as `u` is a
small root over `t` and the constants. The conclusion `(N - 3) h(y) - O(H) ≤ 2 ε h(y)` contradicts
`H ≪ h(y)`. So `large` fails: `h(y) < 𝒮 (r + 60) H` whenever `error` holds. -/
theorem canonicalClassHeightLE_of_not_hasSmallRelation (card_ι : Fintype.card ι ≤ 𝒮 s)
    {r : ℕ} (le : s + 44 ≤ r) {H : ℝ}
    (error : degreeDiscrError F (𝒮 r) ≤ H) (large : 𝒮 (r + 60) * H ≤ absLogHeight y)
    (root : ∀ l, y l ∈ smallPolyRoots (𝒮 s) (numbersOfHeightLE F H ∪ .range (y ∘ e)))
    (free : ¬ HasSmallRelation (𝒮 (s + 44)) (numbersOfHeightLE F (absLogHeight y / 𝒮 r)) (y ∘ e)) :
    CanonicalClassHeightLE y (numbersOfHeightLE F H) (𝒮 (s + 12))
      (2 * (absLogHeight y / 𝒮 (s + 12))) e := by
  -- Let `q` be the point of all ratios. The pairs `c i = (a, e i)` index the parameters, as
  -- `q (c i) = y (e i)`. The short tangent theorem gives `n` tangent vectors `u` at `q` with an
  -- invertible matrix at `c`, short of total log length at most `J = ε h(y)`.
  let q (p : ι × ι) := y p.2 / y p.1
  let c := e.trans (.sectR a ι)
  rw [show y ∘ e = q ∘ c from funext (by simp [q, c, ha])] at root free
  set J := absLogHeight y / 𝒮 (s + 12)
  have nonneg := absLogHeight_nonneg y
  have heights (p) : absLogHeight₁ (q p) ≤ 𝒮 (s + 12) * absLogHeight y := by
    grw [← 𝒮.one_le_cast, one_mul, absLogHeight₁_div_le_absLogHeight]
  have ratio_root (p) :
      q p ∈ smallPolyRoots (𝒮 (s + 12)) (numbersOfHeightLE F H ∪ .range (q ∘ c)) := by
    small [root p.2, root p.1]
  obtain ⟨u, ℓ, tangent : ∀ b, u b ∈ relationTangentSpace (𝒮 (s + 12)) q (numbersOfHeightLE F H),
      det_ne : (of fun b ↦ u b ∘ c).det ≠ 0, short : ∀ b, IsShort q (ℓ b) (u b),
      total : ∑ b, ℓ b ≤ J⟩ :=
    exists_isShort_det_ne_zero_of_not_hasSmallRelation absorbs_id (count := by small) le error
      large heights c free ratio_root
  -- Short vectors have small logarithmic Jacobians. The term `n ^ 2`, which covers the factorial in
  -- a determinant, costs a second `J`, as `h(y) ≥ 𝒮 (r + 60)`.
  have card_κ : Fintype.card κ ≤ 𝒮 s := (Fintype.card_le_of_embedding e).trans card_ι
  have square_le : (Fintype.card κ ^ 2 : ℝ) ≤ J := (le_div_iff₀ (𝒮.cast_pos _)).2 <| calc
    (Fintype.card κ ^ 2 * 𝒮 (s + 12) : ℝ) ≤ 𝒮 (s + 13) := by small
    _ ≤ 𝒮 (r + 60) * H := by
      grw [← error, ← one_le_degreeDiscrError, mul_one, 𝒮.mono (show s + 13 ≤ r + 60 by omega)]
    _ ≤ absLogHeight y := large
  have length_le : ∑ b, ℓ b + Fintype.card κ ^ 2 ≤ 2 * J := by linarith
  -- All fields are `F`: the Galois group is trivial and the discriminant terms cancel.
  have jacobians : LogJacobiansLE F q (2 * J) u := by
    simpa using (isShortOver_self short).logJacobiansLE F (fun φ _ _ _ ↦ φ.commutes _) length_le
  -- Pass to the vectors `v` dual to the parameters.
  obtain ⟨v, v_mem, dual, v_jacobians : LogJacobiansLE F q (2 * J) v⟩ :=
    jacobians.exists_dual tangent det_ne
  exact v_jacobians.canonicalClassHeightLE ha (by positivity) v_mem dual

end Vojta
