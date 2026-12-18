import Lib.NumberField.Place.LocalError
import Lib.NumberField.Adelic.Volume

/-!
# Osculating flags at a point

This folder bounds the height of a solution of `x₀ + ⋯ + xₙ = 0` in a number field `F`: an abc
inequality for many terms, which is a by-product of the short tangent theorem. Over a function field
one estimates the Wronskian of the rows `x, x', x'', …`. In characteristic zero they span the
hyperplane `H` of vectors with sum zero if the sum is the only linear relation of the `xᵢ` over the
constants. Here *osculating* spaces, with a basis of the sizes that these rows would have, replace
their spans. This file defines them and bounds their heights, `Enlarge` studies a maximal one, and
the main file `New.Corollaries.ManyTermAbc.Main` shows that it is `H` and compares the bounds.

Let `x : ι → F` have nonzero coordinates. Vectors `y` are measured by the largest `|y i / x i|`
(`weightedSupNorm`), as one divides the columns of the Wronskian by the `x i`. The real number `L`
is the height that one derivative may add. The height of an osculating space is bounded above
(`IsOsculating.height_le`), and that of the whole space is zero (`height_weightedSupNorm_top`). A
maximal osculating subspace of `H` is preserved by every map into `H` that acts like a derivative
(`le_comap_of_maximal`, for any subspace `H`).

## Glossary

* mean over the places (`placeAverage`): the sum with weights `[F_w : ℚ_p] / [F : ℚ]`.
* `N_S` (`truncatedCount S`): the number `∑_{v ∈ S} log N v / [F : ℚ]`, for a finite set of primes.
* adelic norm (`AdelicNorm`): a norm at each place whose unit ball is a box; its *sides* are the
  logarithms of the half-widths.
* height of a subspace (`N.height U`): the mean over the places of the logarithm of the largest
  minor of a basis of `U`, measured by `N`. For the maximum norm the line through `x` has the height
  `h(x)`.
* mean log distance at most `r` (`N.MeanLogDistLE U r v`): at each place `w` some vector of `v + U`
  has norm at most `exp (μ w)`, for a function `μ` of finite support and mean at most `r`.
* `IsOsculating`: a space with a basis whose `j`-th vector has mean log distance at most `j L` from
  the span of the earlier ones. The count starts at `j = 0`.
* `ActsLikeDerivative`: modulo `V`, a map has log operator norms of mean at most `L`.
* In `Enlarge`: the hyperplane `sumZero`; a reduced echelon basis of `V` (`EchelonBasis`), the
  entries of all of them (`echelonPoint`), and the map `V → F ^ ι ⧸ V` of a tangent vector there
  (`endOfTangentVector`).
-/

open Real Module Submodule Function NumberField AdelicNorm

namespace VanishingSum

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] (x : ι → F) {w : Place F}

/-! ### The sup norm weighted by a point -/

/-- The *weighted sup norm* for a vector `x` with nonzero coordinates: the adelic norm whose unit
ball at each place is the box `|y i| ≤ |x i|`, so the norm of `y` is the largest `|y i / x i|`. Over
a function field it measures the derivative `x'` by the poles of the logarithmic derivatives
`x' i / x i`. -/
noncomputable def weightedSupNorm : AdelicNorm F (ι → F) ι :=
  { supNorm F ι with
    side w i := log (w.abs (x i))
    hasFiniteSupport_side := by fun_prop
    side_mem w i := by simp }

/-- For the weighted sup norm the whole space has the height zero, by the product formula. -/
theorem height_weightedSupNorm_top : (weightedSupNorm x).height ⊤ = 0 := by
  have det_eq (w : Place F) : ((weightedSupNorm x).forms w).det = 1 := LinearMap.det_id
  calc _ = -placeAverage fun w ↦ ∑ i, log (w.abs (x i)) := by
        simp [height_top_eq, det_eq, placeAverage_neg]
        rfl
    _ = 0 := by rw [placeAverage_sum]; simp [placeAverage_log_abs]

section Norm

variable {x} (hx : ∀ i, x i ≠ 0) {y : ι → F} {r : ℝ}
include hx

theorem weightedSupNorm_le_iff (hr : 0 ≤ r := by positivity) :
    weightedSupNorm x w y ≤ r ↔ ∀ i, w.abs (y i) ≤ w.abs (x i) * r := by
  simp [le_iff _ hr, weightedSupNorm, supNorm, exp_log, hx]

theorem abs_le_mul_weightedSupNorm (i : ι) : w.abs (y i) ≤ w.abs (x i) * weightedSupNorm x w y :=
  (weightedSupNorm_le_iff hx).1 le_rfl i

end Norm

/-! ### Flags -/

variable (L : ℝ) {U V H : Submodule F (ι → F)}

/-- `IsOsculating x L U`: the space `U` has a basis `v₀, v₁, …` such that the logarithmic distances
of `vⱼ` from the span of the earlier vectors, for the norm `max |y i / x i|` (`weightedSupNorm`),
have a mean over the places of at most `j L`.

The model is the span of `x, x', x'', …` over a function field, for the derivation `d / dz`. At a
point with local parameter `π` the logarithmic derivatives of the `x i` by `π` have at most simple
poles, and modulo `x` no poles if all `x i` have the same order. So `L` is the number of points
where two orders differ, plus the degree of the divisor of `dz`, which counts the factors `dπ / dz`.
Modulo the earlier ones, the `j`-th derivative costs this `j` times. -/
inductive IsOsculating : Submodule F (ι → F) → Prop
  /-- The zero space is osculating. -/
  | bot : IsOsculating ⊥
  /-- Add a vector outside `U` of mean log distance at most `j L` from `U`, where `j = dim U`. -/
  | sup_span {U v} (flag : IsOsculating U) (notMem : v ∉ U)
    (near : (weightedSupNorm x).MeanLogDistLE U (finrank F U * L) v) : IsOsculating (U ⊔ F ∙ v)

variable (V) in
/-- The map `V → F ^ ι ⧸ V` induced by `φ` has at each place `w` the operator norm at most
`exp (β w)`, for the norm `max |y i / x i|`, where `β ≥ 0` has finite support and mean at most `L`.
The model is `d / dz` on the span of `x, x', …, x⁽ʲ⁾` over a function field. -/
def ActsLikeDerivative (φ : End F (ι → F)) : Prop :=
  ∃ β, IsEffectiveOfDegreeLE L β ∧
    ∀ w, ∀ y ∈ V, ∃ z ∈ V, weightedSupNorm x w (φ y + z) ≤ exp (β w) * weightedSupNorm x w y

variable {x L}

/-- Let the norm `N` exceed `weightedSupNorm x` at `w` by at most the factor `exp (α w)`. Then the
height of an osculating space of dimension `m` is at most `m a + m (m - 1) / 2 · (L + 1)`, where `a`
is the mean of `α` over the places. -/
theorem IsOsculating.height_le (flag : IsOsculating x L U) {N : AdelicNorm F (ι → F) ι}
    {α : Place F → ℝ} (le : ∀ w y, N w y ≤ exp (α w) * weightedSupNorm x w y)
    (hα : HasFiniteSupport α := by fun_prop) :
    N.height U ≤ finrank F U * placeAverage α + (finrank F U).choose 2 * (L + 1) := by
  -- Each new vector `v` is near the old space for `N` too, and raises the height by its distance,
  -- up to the dimension.
  induction flag with
  | bot => simp
  | @sup_span U v _ notMem near ih =>
    rw [finrank_sup_span_singleton notMem]
    set m := finrank F U
    have near' : N.MeanLogDistLE U (placeAverage α + m * L) v :=
      near.of_le_exp_mul hα fun w z hz ↦ ⟨z, hz, le w _⟩
    calc _ ≤ m * placeAverage α + m.choose 2 * (L + 1) + (placeAverage α + m * L + m) := by
          grw [near'.height_le notMem, ih]
      _ = _ := by
          push_cast [Nat.choose_succ_succ', Nat.choose_one_right]
          ring

/-- Let `V` be maximal among the subspaces of `H` that have a basis whose `j`-th member is within
mean log distance `j L` of the earlier ones (`IsOsculating x L`). Let `φ` take `V` into `H`, with
log norms modulo `V` of mean at most `L` (`ActsLikeDerivative`). Then `φ` takes `V` into itself. -/
theorem le_comap_of_maximal (maximal : Maximal (fun W ↦ W ≤ H ∧ IsOsculating x L W) V)
    {φ : End F (ι → F)} (inside : V ≤ H.comap φ) (hφ : ActsLikeDerivative x L V φ) :
    V ≤ V.comap φ := by
  -- Go up the flag. If `φ` maps `U` into `V`, the image of the next vector `v` is near `V`, so
  -- it would enlarge `V` if it were not in `V`.
  obtain ⟨β, ⟨finite, nonneg, average⟩, bound⟩ := hφ
  have hL : 0 ≤ L := (placeAverage_nonneg nonneg).trans average
  suffices ∀ U, IsOsculating x L U → U ≤ V → U ≤ V.comap φ from this V maximal.prop.2 le_rfl
  intro U flag le
  induction flag with
  | bot => exact bot_le
  | @sup_span U v _ notMem near ih =>
    obtain ⟨le, mem : v ∈ V⟩ : U ≤ V ∧ v ∈ V := by simpa using le
    have rank_le : finrank F U + 1 ≤ finrank F V :=
      finrank_lt_finrank_of_lt (le.lt_of_not_ge fun ge ↦ notMem (ge mem))
    have length_le : placeAverage β + finrank F U * L ≤ finrank F V * L := by
      grw [average, ← rank_le, Nat.cast_succ, add_one_mul, add_comm]
    suffices φ v ∈ V by simpa [ih le]
    by_contra outside
    have larger : IsOsculating x L (V ⊔ F ∙ φ v) :=
      maximal.prop.2.sup_span outside ((near.map mem le (ih le) finite bound).mono length_le)
    have back : V ⊔ F ∙ φ v ≤ V :=
      maximal.le_of_ge ⟨by simpa [maximal.prop.1] using inside mem, larger⟩ le_sup_left
    simp [outside] at back

variable (hx : ∀ i, x i ≠ 0)
include hx

/-- The line through `x` is an osculating space, for every `L`. -/
theorem isOsculating_span_singleton (ne : x ≠ 0) : IsOsculating x L (F ∙ x) := by
  simpa using IsOsculating.bot.sup_span (v := x) ne
    ⟨fun _ ↦ 0, by fun_prop, by simp, by simp [weightedSupNorm_le_iff hx zero_le_one]⟩

/-- The Plücker height of an osculating space of dimension `m` is at most
`m h(x) + m (m - 1) / 2 · (L + 1)`. -/
theorem IsOsculating.height_supNorm_le (flag : IsOsculating x L U) : (supNorm F ι).height U ≤
    finrank F U * absLogHeight x + (finrank F U).choose 2 * (L + 1) := by
  -- The maximum norm exceeds the weighted sup norm by at most the factor `max |x l|`.
  rw [absLogHeight_eq_placeAverage]
  refine flag.height_le fun w y ↦ (supNorm_apply_le_iff w).2 fun i ↦ ?_
  calc w.abs (y i) ≤ w.abs (x i) * weightedSupNorm x w y := abs_le_mul_weightedSupNorm hx i
    _ ≤ exp (log (⨆ l, w.abs (x l))) * weightedSupNorm x w y := by
        grw [← le_exp_log, ← Finite.le_ciSup (w.abs <| x ·) i]

end VanishingSum
