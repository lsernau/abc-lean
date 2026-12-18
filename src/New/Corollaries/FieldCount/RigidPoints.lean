import Lib.Combinatorics.CardBound
import New.Vojta.TangentVectors.OffHypersurfaces

/-!
# Rigid points are few

The folder `FieldCount` shows that only `O(m ^ ε)` number fields of bounded degree are unramified
outside `m` (`UnramifiedOutside`, the main file). Each field gives a rational point that is *rigid*,
that is, has no small first-order deformation (`RelativeMinimum`, to be read next). Rigid points are
few, by the short tangent theorem (step 9 of the overview); this file proves that.

Let `y : ι → ℚ`, let `C` be a set of values of its coordinates that are held constant, and let
`e l ≥ 0`. The point `y` is rigid if no vector `v ≠ 0` is tangent to the small polynomial relations
of `y` over `C`, has `v / y` integral up to simple poles at the primes, and has
`|v l| ≤ |y l| / exp (e l)`. For the single number `y = 12` without relations the poles allow
`3 v / y ∈ ℤ`; so `v = 4` is the least vector, and `y` is rigid if and only if `3 < exp e`.

Main result (`cardLE_rigid`): for arbitrarily small `ε` at most `A exp (ε H) ∏ exp (e l)` points of
height at most `H` are rigid, where `A` depends only on `#ι`, `ε` and the size `g` of the relations.
Let `L` be a small share of `H`. Sort the points into `∏ exp (e l + 2 L)` classes on which
coordinate `l` agrees up to the relative error `exp (-e l - L)`. Suppose coordinate `i` takes more
than `exp L` values in a class. Small hypersurfaces cover no such large grid, so for a bounded `k`
there are points `y 0, …, y k` of the class whose `i`-th coordinates have no small relation. Let `x`
list the coordinates `y j l` and all their differences, of which only the `y j l - y 0 l` matter.
The short tangent theorem and Siegel's lemma give `v ≠ 0` at `x` with `|v| ≤ exp L |x|` that fixes
`y 0` (`exists_isSlowLogTangent_of_not_hasBoundedHeightRelation`). It moves `y j` as it moves the
small difference `y j - y 0`, against the rigidity of `y j` (`hasBoundedHeightRelation_of_close`).
Read by `RelativeMinimum` and `IntegerValues.Derivations`.

## Glossary

* *relation of size `g` over `C`*: a polynomial vanishing at `y` that is an integer polynomial of
  degree at most `g` and `ℓ¹`-norm at most `2 ^ g` in the variables and the elements of `C`. The
  number `12` has none but `0` over `C = ∅` if `g ≤ 3`, and has `X - 12` if `g ≥ 4`.
* *log tangent vector*: a vector `v` tangent at `y` to the zero set of these relations
  (`relationTangentSpace`), measured by `v / y`. It imitates `dy / dt` for rational functions `y` of
  `t`. For `g ≥ 1` the relations `X l - c` and `X l` force `v l = 0` where `y l = c ∈ C` or
  `y l = 0`; in the latter case `v l / y l` is read as `0`.
* *simple poles*: at each prime `p` the vector `v / y` is integral up to a simple pole along the
  orders of `y`, that is, it lies in `ℤₚ ^ ι + ℤₚ (ordₚ y) / p`. These vectors form the lattice of
  `logTangentNorm y`. For one number this says `r v / y ∈ ℤ`, where `r` is the product of the
  primes `p` that do not divide `ordₚ y`; as `12 = 2 ^ 2 * 3`, it has `r = 3`.
* *slow* (`IsSlowLogTangent`): with simple poles and in the box
  `|v l| ≤ |y l| / exp (e l)`, so that `y` moves slowly for its size. A larger `e` is a smaller box.
  The short tangent theorem gives *short* vectors (`LogTangent.IsShort`), which are slow in the
  large box `e = -L`. `Vojta.TangentLift.IsSlow`, met in `RootVelocity`, is another notion: a bound
  at one place, for one number `|s′ / s - c ord(s)| ≤ r`.
* *rigid point* (`rigidPoints`): a point whose only slow log tangent vector is zero.
* `σ s` (`GrowthScale`): a sequence of bounds such as `2 ^ 2 ^ (s + 1) ^ 2`, each at least the
  square of the one before. One takes `s` so large that `σ s` bounds the data, here `#ι`, `g`, and
  `1 / ε` or `H / L`. Offsets such as `σ (s + 26)` only count steps of the proof, and `tower k x` is
  `2 ^ ⋯ ^ 2 ^ x` with `k` twos.
* `U.CardLE x`: the set `U` is finite and has at most `x` elements.
-/

open MvPolynomial NumberField Real Growth Size LogTangent Set

namespace FieldCount

variable {ι : Type} [Fintype ι] {C : Set ℚ} {e : ι → ℝ} {σ : GrowthScale} {s g : ℕ} {H L : ℝ}

/-- `v` is a slow log tangent vector at the point `y`: a vector tangent to the relations of size
`g` over the constants `C`, with `v / y` integral at each prime up to a simple pole along the
orders of `y`, and in the box `|v l| ≤ |y l| / exp (e l)`. It is a lattice point in a box, as in the
geometry of numbers, that deforms `y` to first order with `C` fixed. -/
structure IsSlowLogTangent (g : ℕ) (C : Set ℚ) (e : ι → ℝ) (y v : ι → ℚ) : Prop where
  /-- The derivative along `v` of each relation of size `g` over `C` vanishes at `y`. -/
  tangent : v ∈ relationTangentSpace g y C
  /-- At each prime `v / y` is integral up to a simple pole along the orders of `y`. -/
  mem_lattice : v / y ∈ (logTangentNorm y).lattice
  /-- The logarithmic coordinate `v l / y l` is at most `exp (-e l)` in absolute value. -/
  le (l) : |(v l : ℝ)| ≤ exp (-e l) * |(y l : ℝ)|

/-- A vector tangent to the relations of size `g > 0` over `C` that is short of log length `L` is
slow in the box `|v l| ≤ exp L |y l|`. The condition `g > 0` forces `v l = 0` where `y l = 0`. -/
theorem _root_.LogTangent.IsShort.isSlowLogTangent {y v : ι → ℚ} (short : IsShort y L v)
    (tangent : v ∈ relationTangentSpace g y C) (pos : 0 < g) :
    IsSlowLogTangent g C (fun _ ↦ -L) y v where
  tangent := tangent
  mem_lattice := short.mem_lattice
  le l := by
    obtain zero | ne_zero := eq_or_ne (y l) 0
    · simp [zero, apply_eq_zero_of_eq_zero tangent pos l zero]
    -- At the infinite place `y l` has order zero, so the norm of `v / y` bounds `v l / y l`.
    have le : |(v l : ℝ)| / |(y l : ℝ)| ≤ exp L := by
      simpa using (abs_le_logTangentNorm (l := l) rfl).trans (short (.infinite Rat.infinitePlace))
    rwa [neg_neg, ← div_le_iff₀ (by simpa)]

/-- A slow log tangent vector in a box is one in every larger box, that is, for smaller exponents
`e' ≤ e`. -/
theorem IsSlowLogTangent.mono {e' : ι → ℝ} {y v : ι → ℚ} (slow : IsSlowLogTangent g C e y v)
    (le : e' ≤ e) :
    IsSlowLogTangent g C e' y v :=
  { slow with le l := by grw [slow.le l, le l] }

/-- **Coordinates at rest are constants.** Let `v` be a slow log tangent vector at `y` that vanishes
at the coordinates `c`. Its restriction to any coordinates `f` is a slow log tangent vector over
constants among `y ∘ c`. -/
theorem IsSlowLogTangent.comp {α κ : Type} [Fintype α] [Fintype κ] {g' : ℕ} {y v : ι → ℚ}
    (slow : IsSlowLogTangent g' ∅ e y v) (hg : g ≤ g') {c : α → ι} (rests : v ∘ c = 0)
    (among : C ⊆ range (y ∘ c)) (f : κ → ι) :
    IsSlowLogTangent g C (e ∘ f) (y ∘ f) (v ∘ f) where
  tangent := relationTangentSpace_anti hg among
    (comp_mem_relationTangentSpace_of_comp_eq_zero slow.tangent rests f)
  mem_lattice p := (logTangentNorm_comp_le (ξ := v / y) f).trans (slow.mem_lattice p)
  le l := slow.le (f l)

/-- The logarithmic coordinates of a slow log tangent vector are at most `exp (-e l)`. -/
theorem IsSlowLogTangent.abs_div_le {y v : ι → ℚ} (slow : IsSlowLogTangent g C e y v) (l : ι) :
    |(v l / y l : ℝ)| ≤ exp (-e l) :=
  (abs_div ..).trans_le (div_le_of_le_mul₀ (by positivity) (by positivity) (slow.le l))

/-- The points rigid over `C`: those whose coordinates include the elements of `C` and have
logarithmic height at most `H`, and whose only slow log tangent vector in the box
`|v l| ≤ |y l| / exp (e l)` is zero. The name imitates infinitesimal rigidity, the vanishing of
first-order deformations. -/
def rigidPoints (g : ℕ) (C : Set ℚ) (e : ι → ℝ) (H : ℝ) : Set (ι → ℚ) :=
  {y | C ⊆ range y ∧ (∀ l, absLogHeight₁ (y l) ≤ H) ∧ ∀ v, IsSlowLogTangent g C e y v → v = 0}

/-- There are more rigid points for smaller boxes and larger heights. -/
theorem rigidPoints_mono {e' : ι → ℝ} {H' : ℝ} (he : e ≤ e') (hH : H ≤ H') :
    rigidPoints g C e H ⊆ rigidPoints g C e' H' := fun _ ⟨among, low, rigid⟩ ↦
  ⟨among, fun l ↦ (low l).trans hH, fun v slow ↦ rigid v (slow.mono he)⟩

/-- **The short tangent theorem with a few coordinates held constant.** Let the coordinates `x ∘ e`
of a rational point `x` be a zero of no nonzero polynomial of degree at most `κ` with coefficients
of height at most `L / Q`. Let the coordinates `x ∘ c` have height at most `b L` and be few against
the former: `#α (2 b + 1) + 2 < #τ`. Then `x` can be moved with `x ∘ c` fixed: some log
tangent vector `w ≠ 0` with simple poles vanishes at `c` and has `|w| ≤ exp L |x|`, which is the box
of `IsSlowLogTangent` for the exponents `-L`. A term `σ s` of a growth scale is the size of the
relations, and it bounds the dimension and the ratio of the heights to `L`. The degree `κ` is large
against it, `Q ≥ 2` is arbitrary and `L ≥ Q ^ κ`. -/
theorem exists_isSlowLogTangent_of_not_hasBoundedHeightRelation {τ α : Type} [Fintype τ] [Fintype α]
    {x : ι → ℚ} (card_le : Fintype.card ι ≤ σ s)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ σ s * L) {κ Q : ℕ}
    (hκ : tower 2 (σ (s + 8)) ≤ κ) (hQ : 2 ≤ Q) (hL : Q ^ κ ≤ L) (e : τ ↪ ι)
    (generic : ¬ HasBoundedHeightRelation κ (L / Q) (x ∘ e)) {c : α → ι} {b : ℕ}
    (low : ∀ a, absLogHeight₁ (x (c a)) ≤ b * L)
    (many : Fintype.card α * (2 * b + 1) + 2 < Fintype.card τ) :
    ∃ w ≠ 0, IsSlowLogTangent (σ s) ∅ (fun _ ↦ -L) x w ∧ w ∘ c = 0 := by
  -- The short tangent theorem gives `#τ` independent vectors `u / x` of total length `L`, and
  -- Siegel's lemma a short combination of them that vanishes at `c`. First, the theorem needs a
  -- large degree `κ` and the height bound `σ s * L` above the threshold `Q ^ κ`.
  have large : σ (s + 8) ≤ L :=
    hL.trans' (mod_cast ((le_tower 2 _).trans hκ).trans (Nat.lt_pow_self hQ).le)
  have L_pos : 0 < L := (σ.cast_pos _).trans_le large
  have degree_le : tower 2 ((8 * σ s) ^ 20 * (σ s + 1)) ≤ κ :=
    (tower_mono le_rfl (by small)).trans hκ
  have threshold : Q ^ κ * (0 + degreeDiscrError ℚ κ) ≤ σ s * L := by
    simpa [degreeDiscrError_rat] using hL.trans (le_mul_of_one_le_left L_pos.le (σ.one_le_cast _))
  have family : HasShortFamily τ x (relationTangentSpace (σ s) x) L :=
    (hasBoundedHeightRelation_or_hasShortFamily (hΛ := le_rfl)
      (hC := empty_subset _) e card_le height_le
      (σ.one_le s) (hg := le_tower 2 _) degree_le hQ threshold).resolve_left generic
  obtain ⟨U, le : U ≤ logTangentSpace (σ s) x, rank, height_U⟩ := family.exists_finrank_eq_height_le
  -- Siegel's lemma for the span `U` asks that the costs be less than `L` times the number `#τ - #α`
  -- of free vectors. The costs are the total length `L`, twice the height of each fixed coordinate,
  -- and error terms that add up to at most `L`.
  have error : Fintype.card τ ^ 2 + (Fintype.card (ι ⊕ ι × ι) + 1) ^ 2 * 8 ≤ L :=
    large.trans' (by small [(Fintype.card_le_of_embedding e).trans card_le])
  have room := calc (logTangentNorm x).height U + ∑ a, 2 * absLogHeight₁ (x (c a)) +
        (Fintype.card (ι ⊕ ι × ι) + 1) ^ 2 * logDegreeRootDiscr ℚ
    _ ≤ L + ∑ _a : α, 2 * (b * L) + L := by
      grw [height_U, low, logDegreeRootDiscr_rat]
      linarith
    _ = (Fintype.card α * (2 * b + 1) + 2 - Fintype.card α) * L := by
      simp
      ring
    _ < (Module.finrank ℚ U - Fintype.card α) * L := by
      gcongr
      exact mod_cast rank ▸ many
  obtain ⟨ξ, mem : ξ ∈ U, ne : ξ ≠ 0, zeros : ∀ a, ξ (c a) = 0,
      short : (logTangentNorm x).IsShort L ξ⟩ :=
    (logTangentNorm x).exists_ne_zero_isShort_map_eq_zero U (fun a ↦ isFormOfHeightLE_proj x (c a))
      (fun a ↦ by positivity [absLogHeight₁_nonneg (x (c a))]) L_pos.le room
  -- Write `ξ = w / x` with `w` tangent. As `w` vanishes where `x` does, it vanishes where `ξ` does.
  obtain ⟨w, tangent, rfl⟩ : ∃ w ∈ relationTangentSpace (σ s) x, w / x = ξ := by
    simpa [inv_mul_eq_div] using le mem
  have fixes (a) : w (c a) = 0 :=
    (div_eq_zero_iff.1 (zeros a)).elim id (apply_eq_zero_of_eq_zero tangent (σ.one_le _) _)
  exact ⟨w, fun zero ↦ ne (funext fun l ↦ by simp [zero]),
    IsShort.isSlowLogTangent short tangent (σ.one_le _), funext fixes⟩

variable (card_le : Fintype.card ι ≤ σ s) (hg : g ≤ σ s)
include card_le hg

/-- **Close rigid points lie on small hypersurfaces.** Take `σ (s + 4) + 1` points `y j` without
small first-order deformations (`rigidPoints`) that agree with `y 0` in each coordinate up to the
relative error `exp (-e l - L)`. Then their coordinates number `i` are a zero of a nonzero
polynomial of degree at most `κ` with coefficients of height at most `L / Q`
(`HasBoundedHeightRelation`). A term `σ s` of a growth scale bounds the dimension `#ι`, the size `g`
of the relations and the ratio of the heights to `L`; `κ` is large against `σ s`, `Q ≥ 2` and `L ≥ Q
^ κ`. -/
theorem hasBoundedHeightRelation_of_close {κ Q : ℕ} (hκ : tower 2 (σ (s + 16)) ≤ κ) (hQ : 2 ≤ Q)
    (hL : Q ^ κ ≤ L) {y : Fin (σ (s + 4) + 1) → ι → ℚ}
    (rigid : ∀ j, y j ∈ rigidPoints g C e (σ s * L))
    (close : ∀ j l, exp (e l + L) * |(y j l - y 0 l : ℝ)| ≤ |(y j l : ℝ)|) (i : ι) :
    HasBoundedHeightRelation κ (L / Q) (y · i) := by
  -- Regard the coordinates `y j l` and all their differences as one point `x`, of height `O(L)`.
  choose among y_le no_motion using fun j ↦ mem_ofPred.1 (rigid j)
  let x := pointsAndDifferences y.uncurry
  have one_le : 1 ≤ L := hL.trans' (one_le_pow₀ (mod_cast by omega))
  have x_le : ∀ p, absLogHeight₁ (x p) ≤ σ (s + 8) * L
    | .inl (j, l) => (y_le j l).trans (by gcongr; small)
    | .inr ((j, l), j', l') => calc
      _ ≤ absLogHeight₁ (y j l) + absLogHeight₁ (y j' l') + log 2 := absLogHeight₁_sub_le ..
      _ ≤ (σ s + σ s + 1) * L := by linarith [y_le j l, y_le j' l', log_two_lt_d9]
      _ ≤ _ := by gcongr; small
  -- Without a relation, some `w ≠ 0` with `|w| ≤ exp L |x|` moves `x` and holds `y 0` constant. By
  -- the chain rule it consists of velocities `v j l` and their differences.
  by_contra generic
  have many : Fintype.card ι * (2 * σ s + 1) + 2 < Fintype.card (Fin (σ (s + 4) + 1)) := by
    simpa [Nat.lt_succ_iff] using by small
  obtain ⟨w, ne_zero, slow : IsSlowLogTangent _ ∅ (fun _ ↦ -L) x w,
      fixes : (w ∘ fun l ↦ .inl (0, l)) = 0⟩ :=
    exists_isSlowLogTangent_of_not_hasBoundedHeightRelation (card_le := by small) x_le hκ hQ hL
      (e := (Function.Embedding.sectL _ i).trans .inl) generic
      (c := fun l ↦ .inl (0, l)) (low := y_le 0) many
  obtain ⟨v, rfl⟩ : ∃ v : _ → ι → ℚ, w = pointsAndDifferences v.uncurry :=
    ⟨Function.curry (w ∘ .inl), eq_pointsAndDifferences slow.tangent⟩
  -- As `y 0` is at rest, `v j` is also the velocity of the difference `y j - y 0`. This is small,
  -- so `|v j l| ≤ exp (-e l) |y j l|`.
  have small (j l) : |(v j l : ℝ)| ≤ exp L * |(y j l - y 0 l : ℝ)| := by
    simpa [x, pointsAndDifferences, show v 0 l = 0 from congrFun fixes l] using
      slow.le (.inr ((j, l), (0, l)))
  have in_box (j l) : |(v j l : ℝ)| ≤ exp (-e l) * |(y j l : ℝ)| := by
    -- Use `exp L = exp (-e l) exp (e l + L)`.
    grw [small, ← close, ← mul_assoc, ← exp_add, neg_add_cancel_left]
  -- As a restriction of `w`, the vector `v j` is tangent over `C` with simple poles. So it is a
  -- slow log tangent vector at the rigid point `y j`, hence zero.
  have rests (j) : v j = 0 := by
    have restricted : IsSlowLogTangent g C (fun _ ↦ -L) (y j) (v j) :=
      slow.comp (by small) fixes (among 0) fun l ↦ .inl (j, l)
    exact no_motion j (v j) ⟨restricted.tangent, restricted.mem_lattice, in_box j⟩
  refine ne_zero ?_
  ext (_ | _) <;> simp [pointsAndDifferences, Function.uncurry, rests]

/-- **Close rigid points are few.** A set of points without small first-order deformations
(`rigidPoints`), any two of which agree in each coordinate up to the relative error
`exp (-e l - L)`, has at most `exp (#ι L)` elements. Here a term `σ s` of a growth scale bounds the
dimension `#ι`, the size `g` of the relations and the ratio of the heights to `L`, and `L` is at
least the threefold exponential of a later term. -/
theorem cardLE_of_close (hL : tower 3 (σ (s + 22)) ≤ L) {U : Set (ι → ℚ)}
    (rigid : U ⊆ rigidPoints g C e (σ s * L))
    (close : ∀ y ∈ U, ∀ z ∈ U, ∀ l, exp (e l + L) * |(y l - z l : ℝ)| ≤ |(y l : ℝ)|) :
    U.CardLE (exp (Fintype.card ι * L)) := by
  -- Each coordinate takes at most `exp L` values. For any `k` of these lie on a hypersurface of
  -- degree `κ` and height `L / Q`, and such hypersurfaces cover no larger grid.
  suffices few : ∀ i, ((· i) '' U).CardLE (exp L) from
    (CardLE.pi few).mono (subset_pi_eval_image univ U) (by simp [exp_nat_mul])
  intro i
  -- The twofold exponentials of `σ` form a growth scale `τ`; on it we bound the threshold `Q ^ κ`.
  obtain ⟨τ, hτ⟩ : ∃ τ : GrowthScale, ∀ t, tower 2 (σ t) = τ t :=
    ⟨σ.expSameDim.expSameDim, fun _ ↦ rfl⟩
  let k := σ (s + 4) + 1
  let κ := τ (s + 16)
  let Q := 49 * (κ + 1) ^ k
  have k_le : k ≤ τ (s + 6) := le_trans (by small) ((le_tower 2 _).trans_eq (hτ _))
  have two_le : 2 ≤ Q := by grind [Nat.one_le_pow' k κ]
  have threshold : Q ^ κ ≤ L := by
    refine le_trans (mod_cast ?_) hL
    rw [tower, hτ]
    small
  have relation (t : Fin k → ℚ)
      (ht : ∀ j, t j ∈ (· i) '' U) : HasBoundedHeightRelation κ (L / Q) t := by
    choose y mem eq using ht
    obtain rfl : (y · i) = t := funext eq
    exact hasBoundedHeightRelation_of_close card_le hg (hτ _).le two_le threshold
      (fun j ↦ rigid (mem j))
      (fun j ↦ close _ (mem j) _ (mem 0)) i
  have height_ge : 1 ≤ L / Q := (one_le_div (by positivity)).2
    (threshold.trans' (mod_cast Nat.le_self_pow (Nat.ne_of_gt (τ.one_le _)) Q))
  have exponent_eq : 49 * (κ + 1) ^ k * (L / Q) = L := by simp [Q, field]
  simpa [exponent_eq] using cardLE_of_forall_hasBoundedHeightRelation (by omega) height_ge relation

/-- Let `L` be a large real number and all `e l ≥ 0`. At most `exp (3 #ι L + ∑ e l)` points of
height at most `σ s * L` have no first-order deformation `v` with `exp (e l) |v l| ≤ |y l|`
(`rigidPoints`).
The term `σ s` of a growth scale also bounds `#ι` and the size `g` of the relations. It enters the
threshold for `L` but not the exponent, so the logarithm of the count is a small share of the
height. -/
theorem cardLE_rigid_of_height_le_mul (he : ∀ l, 0 ≤ e l) (hL : tower 3 (σ (s + 22)) ≤ L) :
    (rigidPoints g C e (σ s * L)).CardLE (exp (3 * Fintype.card ι * L) * exp (∑ l, e l)) := by
  -- Numbers of such height fall into at most `exp (e l + 2 L)` classes of nearly equal numbers.
  have one_le : (1 : ℝ) ≤ σ s := σ.one_le_cast s
  have large : 36 * σ s ≤ L := le_trans (mod_cast le_trans (by small) (le_tower 3 _)) hL
  have le_exp : 18 * (σ s * L) ≤ exp L := by
    nlinarith [quadratic_le_exp_of_nonneg (x := L) (by linarith)]
  choose f few close using fun l ↦ exists_classes_mul_abs_sub_le
    (one_le_exp (add_nonneg (he l) (show 0 ≤ L by linarith))) (show 1 ≤ σ s * L by nlinarith)
  let values := {r : ℝ | |log r| ≤ σ s * L}
  have classes : (univ.pi fun l ↦ f l '' values).CardLE (∏ l, exp L * exp (e l + L)) :=
    .pi fun l ↦ (few l).mono subset_rfl (by grw [le_exp])
  -- The rigid points whose coordinates lie in given classes are close, so they are few.
  let classOf (y : ι → ℚ) (l : ι) := f l (y l)
  have maps : MapsTo classOf (rigidPoints g C e (σ s * L)) (univ.pi fun l ↦ f l '' values) := by
    refine fun y ⟨_, y_le, _⟩ l _ ↦ ⟨_, (y_le l).trans' ?_, rfl⟩
    simpa using abs_log_norm_le_finrank_mul_absLogHeight₁ (y l) (Rat.castHom ℂ)
  have fibre (b : ι → SignType × ℤ) :
      {y ∈ rigidPoints g C e (σ s * L) | classOf y = b}.CardLE (exp (Fintype.card ι * L)) :=
    cardLE_of_close card_le hg hL (sep_subset ..) fun y hy z hz l ↦
      close l _ _ (congrFun (hy.2.trans hz.2.symm) l)
  refine (classes.of_fibers maps (by positivity) fun b _ ↦ fibre b).mono subset_rfl (le_of_eq ?_)
  -- Compare the exponents.
  simp only [← exp_add, ← exp_sum]
  simp [Finset.sum_add_distrib]
  ring

/-- **Rigid points are few.** For all `H ≥ 0` and `e l ≥ 0`, at most `A exp (ε H + ∑ e l)` rational
points of height at most `H` are rigid over the constants `C` (`rigidPoints`): they have no log
tangent vector `v ≠ 0` with simple poles and `exp (e l) |v l| ≤ |y l|`. Here `ε = 1 / σ s` and
`A = tower 4 (σ (s + 26))`, where `σ s` is any term of a growth scale that bounds the dimension `#ι`
and the size `g` of the relations. So `ε` is as small as one likes, and `A` does not depend on
`H`. -/
theorem cardLE_rigid (he : ∀ l, 0 ≤ e l) (hH : 0 ≤ H) :
    (rigidPoints g C e H).CardLE (tower 4 (σ (s + 26)) * exp (H / σ s) * exp (∑ l, e l)) := by
  -- Apply the last theorem to `L = L₀ + H / B`, where `B = 3 σ s ^ 2` and `L₀` is the threshold.
  -- The first summand gives the constant, and the second the factor `exp (H / σ s)`.
  have pos : 0 < σ s := σ.one_le s
  let B := 3 * σ s ^ 2
  have B_le : B ≤ σ (s + 3) := show 3 * σ s ^ 2 ≤ _ by small
  let L₀ := tower 3 (σ (s + 3 + 22))
  let L : ℝ := L₀ + H / B
  have H_le := calc H
    _ = B * (H / B) := (mul_div_cancel₀ H (by positivity)).symm
    _ ≤ σ (s + 3) * L := by
        gcongr
        exact le_add_of_nonneg_left L₀.cast_nonneg
  have few : (rigidPoints g C e (σ (s + 3) * L)).CardLE
      (exp (3 * Fintype.card ι * L) * exp (∑ l, e l)) :=
    cardLE_rigid_of_height_le_mul (by small) (by small) he (le_add_of_nonneg_right (by positivity))
  have exponent_le : 2 * (3 * σ s * L₀) ≤ tower 3 (σ (s + 26)) := by
    grw [← mul_assoc, ← mul_assoc, σ.mul_tower_le (by small)]
  refine few.mono (rigidPoints_mono le_rfl H_le) (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc exp (3 * Fintype.card ι * L) ≤ exp (3 * σ s * L) := by gcongr
    _ = exp (3 * σ s * L₀) * exp (H / σ s) := by simp [← exp_add, L, B, field]
    _ ≤ (2 ^ tower 3 (σ (s + 26)) : ℕ) * exp (H / σ s) := by
        grw [exp_le_two_pow (mod_cast exponent_le), Nat.cast_pow, Nat.cast_two]

end FieldCount
