import New.Vojta.TangentVectors.Atlas
import New.Vojta.TangentVectors.Congruence

/-!
# The adelic box of tangent vectors

This file defines the parallelepiped whose successive minima drive the short tangent theorem. Let
`x` be a point over a number field `F`, `f i` polynomials over `𝓞 F`, `z = (0, x)` with a coordinate
`y i = 0` for each `f i`, `q` an integer at whose primes the `x l` are units or zero (`IsPrimeTo`),
and `r` the bound for exponents of charts. Call a prime away from `q` *polar* if
`0 < ∑ |ord (x l)| < r` (`polarPlaces`). The *box* (`tangentBox`) consists of pairs of a number `a`
and a tangent vector `(δy, δx)` at `z`. The number `a` imitates `δπ / π` for a uniformiser `π`, the
common pole of the `δx l / x l`. The conditions, for `x l ≠ 0`:

* above `q`: `a` and `δx l` are integral, and `δy ≡ df(δx)` modulo `q`;
* at a polar prime: `π a`, `δx l / x l - a * ord (x l)` and `δy` are integral;
* at other primes: `a`, `δx l / x l` and `δy` are integral;
* at infinity: `|a| ≤ exp (4 ∑ h(x l))`, `|δx l| ≤ |x l|` and `|δy i| ≤ 1 / q`.

A pair is *box-short* of length `t` if it lies in the box at primes and in `exp t` times the box at
infinity. Then `δx` is short in the sense of `Defs` (`isShort_comp_inr`). If `t < log q`, then
`δy = 0` by the product formula, so `df(δx) ≡ 0` modulo `q` (`isTangentModulo_of_isShort`); this is
why `y` is added, and `Congruence` turns it into tangency. Minkowski's second theorem gives pairs
whose vectors form a basis, with a bound for the sum of their lengths (`exists_frame_sum_le`).
`Minima` uses all three, and `ChartAtPlace` finds coordinates that have integral derivatives along
the box.
-/

open MvPolynomial NumberField AdelicNorm Real Fintype Matrix Function

noncomputable section

namespace LogTangent

variable {F ι κ : Type} [Field F] [NumberField F] {r : ℕ} {q : ℕ+}

/-! ### Orders of the coordinates

At a place `w` the *order* of a number `b` is the real number `-log |b|_w`, and its *valuation* is
the integer `ord b`. `w.arch` is `1` at infinite places and `0` at primes. In this section `z` is
any point; later it is `(0, x)`. -/

section Orders

variable {z : κ → F} {w : Place F}

open Classical in
variable (q z) in
/-- The order of vanishing `-log |z l|_w` of a coordinate at the place `w`, on the logarithmic
scale. A zero coordinate has infinite order and gets the finite substitute `|log |q|_w|`. -/
def coordinateOrder (w : Place F) (l : κ) : ℝ :=
  if z l = 0 then |log (w.abs q)| else -log (w.abs (z l))

theorem exp_neg_coordinateOrder {l} (ne : z l ≠ 0) :
    exp (-coordinateOrder q z w l) = w.abs (z l) := by
  simp [coordinateOrder, ne, exp_log]

/-- `|z l|_w ≤ exp (-order)`. For the equality when `z l ≠ 0` see `exp_neg_coordinateOrder`. -/
theorem abs_le_exp_neg_coordinateOrder (l) : w.abs (z l) ≤ exp (-coordinateOrder q z w l) := by
  by_cases zero : z l = 0 <;> simp [zero, exp_neg_coordinateOrder, exp_nonneg]

/-- The order of a coordinate lies in the group of logarithmic values of the place. -/
theorem coordinateOrder_mem (l) : coordinateOrder q z w l ∈ w.valueGroup := by
  simp [coordinateOrder, ite_mem]

/-- The order of an integral coordinate is nonnegative. -/
theorem coordinateOrder_nonneg {l} (integral : w.abs (z l) ≤ 1) : 0 ≤ coordinateOrder q z w l := by
  simp [coordinateOrder, ite_nonneg, log_nonpos, integral]

@[fun_prop] theorem hasFiniteSupport_coordinateOrder (l) :
    HasFiniteSupport (coordinateOrder q z · l) := by
  unfold coordinateOrder
  split_ifs <;> fun_prop

variable [Fintype κ] (r q z)

/-- The local size `σ = |log |q|_w| + ∑ |log |z l|_w|` of the point and the modulus at a place `w`,
a local height. It bounds the orders of the coordinates, and all errors at `w` are small multiples
of it. -/
abbrev localSize : Place F → ℝ := torusLocalHeight (Option.elim · (q : F) z)

/-- The *polar* places, at which logarithmic derivatives `δ l / z l` are allowed a simple pole: the
primes not above `q` where `0 < ∑ |ord (z l)| < r`. At primes with a larger sum, one simple pole is
negligible against the zeros and poles of the point, and the proof does without it. -/
def polarPlaces : Set (Place F) :=
  {w | (∃ v, w = .finite v) ∧ w.abs q = 1 ∧ localSize q z w ∈ Set.Ioo 0 (r * w.valueGroupStep)}

/-- The order `-log |π|` of a uniformiser at a polar place, and zero elsewhere. -/
abbrev poleSize : Place F → ℝ := (polarPlaces r q z).indicator Place.valueGroupStep

/-- The sum of the orders of the coordinates, less that of a uniformiser if the place is polar. It
is about minus the logarithm of the volume at `w` of the set of the `δ` that occur in `tangentBox`.
By the product formula the average over the places is `2 log q` for each zero coordinate, less the
average of `poleSize`. -/
def localLogCovolume (w : Place F) : ℝ := ∑ l, coordinateOrder q z w l - poleSize r q z w

variable {r q z}

/-- The order of a coordinate is at most the size in absolute value. -/
theorem abs_coordinateOrder_le (l) : |coordinateOrder q z w l| ≤ localSize q z w := by
  unfold coordinateOrder
  split_ifs
  · exact (abs_abs _).trans_le (abs_log_le_torusLocalHeight _ w none)
  · exact (abs_neg _).trans_le (abs_log_le_torusLocalHeight _ w (some l))

theorem localSize_mem : localSize q z w ∈ w.valueGroup := sum_mem (by simp)

theorem finite_polarPlaces : (polarPlaces r q z).Finite :=
  (hasFiniteSupport_torusLocalHeight _).subset fun _ ⟨_, _, pos, _⟩ ↦ pos.ne'

theorem poleSize_mem_Icc : poleSize r q z w ∈ Set.Icc 0 (localSize q z w) :=
  ⟨Set.indicator_apply_nonneg fun _ ↦ w.valueGroupStep_nonneg, Set.indicator_apply_le'
    (fun ⟨_, _, pos, _⟩ ↦ w.valueGroupStep_le localSize_mem pos) fun _ ↦ torusLocalHeight_nonneg ..⟩

theorem poleSize_le_valueGroupStep : poleSize r q z w ≤ w.valueGroupStep :=
  Set.indicator_le_self' (fun w _ ↦ w.valueGroupStep_nonneg) w

@[fun_prop] theorem hasFiniteSupport_poleSize : (poleSize r q z).HasFiniteSupport :=
  finite_polarPlaces.subset Set.support_indicator_subset

@[fun_prop] theorem hasFiniteSupport_localLogCovolume :
    (localLogCovolume r q z).HasFiniteSupport := by
  unfold localLogCovolume
  fun_prop

/-- At a polar place the valuation of some coordinate is a divisor of `r !`. -/
theorem exists_ord_dvd_factorial {v} (polar : .finite v ∈ polarPlaces r q z) :
    ∃ l, v.ord (z l) ∣ (r.factorial : ℤ) := by
  -- Some valuation is not zero, and all are less than `r` in absolute value.
  obtain ⟨-, unit, pos, lt⟩ := polar
  obtain ⟨l, ne⟩ : ∃ l, v.ord (z l) ≠ 0 := by
    contrapose! pos with zero
    simp [torusLocalHeight, unit, Place.log_abs_finite v (z _), zero]
  have ord_lt : (v.ord (z l)).natAbs < r := Place.natAbs_ord_lt_of_abs_log_lt (w := .finite v)
    ((abs_log_le_torusLocalHeight _ _ (some l)).trans_lt lt)
  exact ⟨l, Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 ne) ord_lt.le)⟩

end Orders

/-! ### The box

A pair is a function on `Unit ⊕ ι ⊕ ι`, whose three parts are `a`, `δy` and `δx`. In comments `δ` is
the tangent vector `(δy, δx)`; the Lean variable `δ` is the whole pair, with `a = δ (.inl ())` and
the `l`-th coordinate `δ (.inr l)` of the vector. -/

variable [Fintype ι] [DecidableEq ι] (f : ι → MvPolynomial ι (𝓞 F)) (x : ι → F)

local notation "z" => Sum.elim (0 : ι → F) x

/-- Four times the total height of `x`, the room for the number `a` at infinity. -/
local notation "h" => 4 * ∑ l, absLogHeight₁ (x l)

variable (r q) in
/-- The vector `ord (z l) * z l` at a polar place `w`, and zero elsewhere. At a polar place
it is the derivative of `z` if `δπ / π = 1` and the unit parts of the `z l` are constant; the box
subtracts `a` times it from `δ`. -/
def poleDirection : Place F → ι ⊕ ι → F :=
  (polarPlaces r q z).indicator fun w l ↦ w.ord (z l) * z l

omit [DecidableEq ι] in
variable (r q) in
theorem finite_range_poleDirection : (Set.range (poleDirection r q x)).Finite :=
  Filter.Eventually.finite_range (finite_polarPlaces.subset Set.support_indicator_subset)

/-- The matrix of the linear forms that define the box at a place: `a`, and
`δ l - dc l (δx) - a * d l` for each coordinate `l` of `z`. Here `c` is the centre of the charts
(`centre`): zero, or `(f(x), 0)` if `sheared` (above `q`), which replaces `δy` by `δy - df(δx)`.
The vector `d` will be `poleDirection`. The matrix is block triangular, of determinant one. -/
def boxForms (sheared : Bool) (d : ι ⊕ ι → F) : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) F :=
  fromBlocks 1 0 (-replicateCol Unit d)
    (fromBlocks 1 (-(Derivation.jacobian pderiv (centre f sheared ∘ .inl)).map (aeval x)) 0 1)

variable (r q) in
/-- The adelic parallelepiped of the pairs `(a, δ)` of a number and a tangent vector at
`z = (0, x)`, given at each place `w` by linear forms and the logarithms `side` of their bounds.
Pairs are indexed by `Unit ⊕ ι ⊕ ι`, for `a`, `δy` and `δx`. The integer `q` is the modulus of
tangency to the `f i`, and `r` bounds the valuations at polar places (`polarPlaces`). The
forms `δ l - dc l (δ) - a * ord (z l) * z l`, without the second term off `q` and without the third
off the polar places, are at most `exp (-order)` (`coordinateOrder`). The number `a` has at most a
simple pole at polar places and is integral at other primes. For one coordinate `z = π` the box is
`|a| ≤ |π|⁻¹`, `|δ - a π| ≤ |π|`, so that `δ / z ∈ π⁻¹ 𝓞`. At infinity the bound for `a` is `exp h`,
`h = 4 ∑ h(x l)`. So `(1, 0)` has length `-h`, and no nonzero pair is much shorter
(`neg_add_le_of_isShort`). A basis of pairs has one member more than a basis of vectors; the bound
lowers the sum of all minima by `h`, and leaving out a member raises it by at most `h + log r !`. -/
def tangentBox : AdelicNorm F (Unit ⊕ ι ⊕ ι → F) (Unit ⊕ ι ⊕ ι) where
  forms w := toLin' (boxForms f x (sheared := w.abs q < 1) (poleDirection r q x w))
  side w := Sum.elim (fun _ ↦ poleSize r q z w + w.arch * h) (-coordinateOrder q z w ·)
  injective w := mulVec_injective_iff_isUnit.2 (by simp [isUnit_iff_isUnit_det, boxForms])
  finite_range := by
    -- Both arguments of `boxForms` take finitely many values.
    refine (Set.finite_univ.image2 (fun sheared d ↦ toLin' (boxForms f x sheared d))
      (finite_range_poleDirection r q x)).subset ?_
    rintro _ ⟨w, rfl⟩
    exact Set.mem_image2_of_mem (Set.mem_univ _) (Set.mem_range_self w)
  hasFiniteSupport_side := .pi fun o ↦ by
    cases o <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  side_mem w := Sum.rec (by simp [add_mem, Set.indicator, ite_mem])
    fun l ↦ neg_mem (coordinateOrder_mem l)

variable {f x} {w : Place F} {δ : Unit ⊕ ι ⊕ ι → F} {t : ℝ}

/-- The number `a` of the pair `(a, δ)` at a polar place, and zero elsewhere. -/
local notation "a(" w ")" => Set.indicator (polarPlaces r q z) (fun _ ↦ δ (Sum.inl ())) w

/-- The `x`-part of the tangent vector, and the `l`-th form of the box at `w`. -/
local notation "δx" => δ ∘ Sum.inr ∘ Sum.inr
local notation "L(" w ", " l ")" => AdelicNorm.forms (tangentBox r q f x) w δ (Sum.inr l)

/-- The `l`-th form of the box at `w` is `δ l - dc l (δx) - z l * a * ord (z l)`, with the centre
`c` of the charts at `w`; the last term occurs only at polar places. -/
theorem tangentBox_forms_inr (l) : L(w, l) =
    δ (.inr l) - derivAlong x δx (centre f (w.abs q < 1) l) - z l * (a(w) * w.ord (z l)) := by
  have forms_eq (sheared d) : (boxForms f x sheared d *ᵥ δ) (.inr l) =
      δ (.inr l) - derivAlong x δx (centre f sheared l) - d l * δ (.inl ()) := by
    rw [boxForms, fromBlocks_mulVec, fromBlocks_mulVec]
    -- The centre is `0` in the second block, where the matrix has no Jacobian.
    cases l <;> simp [derivAlong_apply, mulVec, dotProduct, mul_comm, sub_eq_add_neg, add_comm]
  have last : poleDirection r q x w l * δ (.inl ()) = z l * (a(w) * w.ord (z l)) := by
    by_cases polar : w ∈ polarPlaces r q z <;> simp [poleDirection, polar, mul_rotate, mul_assoc]
  rw [← last]
  exact forms_eq ..

omit [DecidableEq ι] in
/-- Twice the local height of `x`, plus `t` at infinity, has mean at most `h + t`. This function
will bound the logarithms of the coordinates of a box-short pair. -/
theorem placeAverage_two_mul_add_le :
    placeAverage (fun w ↦ 2 * torusLocalHeight x w + w.arch * t) ≤ h + t := by
  rw [placeAverage_add, placeAverage_const_mul, placeAverage_arch_mul]
  linarith [(isEffectiveOfDegreeLE_torusLocalHeight x).placeAverage_le]

variable (short : (tangentBox r q f x).IsShort t δ)
include short

/-- On a box-short pair of length `t` the `l`-th form is at most `exp (-order (z l))` at primes, and
`exp t` times that at infinite places. -/
theorem abs_forms_le (w : Place F) (l) :
    w.abs L(w, l) ≤ exp (w.arch * t) * exp (-coordinateOrder q z w l) := by
  simpa [← exp_add, add_comm] using! (isShort_iff _).1 short w (.inr l)

/-- The bound of the box for the number `a` in a box-short pair `(a, δ)`. -/
theorem abs_inl_le (w : Place F) : w.abs (δ (.inl ())) ≤
    exp (poleSize r q z w + w.arch * (h + t)) := by
  simpa [tangentBox, boxForms, fromBlocks_mulVec, mul_add, add_assoc] using
    (isShort_iff _).1 short w (.inl ())

/-- In a box-short pair of length `t` the number `a` has at most a simple pole at a polar place.
Elsewhere `a(w)` is zero. -/
theorem abs_indicator_le (w : Place F) :
    w.abs a(w) ≤ exp (poleSize r q z w) * exp (w.arch * t) := by
  by_cases polar : w ∈ polarPlaces r q z
  · obtain ⟨v, rfl⟩ := polar.1
    simpa [polar] using abs_inl_le short (.finite v)
  · simp [polar, exp_nonneg]

/-- Let the pair `(a, δ)` be box-short of length `t` (`short`). Then `δ l / z l - a(w) * ord (z l)`
has absolute value at most `1` at each prime `w` and `exp t` at each infinite place (`w.arch` is
`0` and `1`). Here `a(w)` is `a` at polar places and `0` elsewhere. If `z l = 0`, the expression
is `0`, as `δ l / 0 = 0` and `ord 0 = 0`. -/
theorem abs_div_sub_le (w : Place F) (l) :
    w.abs (δ (.inr l) / z l - a(w) * w.ord (z l)) ≤ exp (w.arch * t) := by
  by_cases zero : z l = 0
  · simp [zero, exp_nonneg]
  -- A nonzero coordinate has the centre zero, so this is a form of the box divided by `z l`.
  have form_eq : L(w, l) = δ (.inr l) - z l * (a(w) * w.ord (z l)) := by
    cases l <;> simp_all [tangentBox_forms_inr]
  calc _ = w.abs L(w, l) / w.abs (z l) := by rw [div_sub' zero, map_div₀, form_eq]
    _ ≤ exp (w.arch * t) * w.abs (z l) / w.abs (z l) := by
        grw [abs_forms_le short, exp_neg_coordinateOrder zero]
    _ = _ := by simp [zero]

/-- **Box-short vectors are short.** For a box-short pair `(a, δ)` of length `t` the `x`-part of `δ`
is short of length `t` as a log tangent vector at `x` (`logTangentNorm`). That is, at a prime
`δ l / x l = c * ord (x l) + b l` with `b l` integral and `c` having at most a simple pole, and at
an infinite place `|δ l / x l| ≤ exp t`. -/
theorem isShort_comp_inr : IsShort x t δx := fun w ↦ by
  refine logTangentNorm_le_iff.2 ⟨a(w), ?_, (abs_div_sub_le short w <| .inr ·)⟩
  grw [abs_indicator_le short, poleSize_le_valueGroupStep]

variable (coprime : ∀ l, IsPrimeTo (x l) q)
include coprime

/-- Let the pair `(a, δ)` lie in the box (`tangentBox`) at the primes, and let `q` be prime to `x`.
Then all coordinates `δ l` of the tangent vector are integral at each prime that divides `q`. -/
theorem abs_vector_le_one_of_above (above : w.abs q < 1) (l) : w.abs (δ (.inr l)) ≤ 1 := by
  obtain v | v := w
  · simp at above
  -- Here `δ l` is a form `L l` plus the derivative `D l` of the centre, and both are integers.
  let O := (v.valuation F).integer
  have mem {a : F} : (Place.finite v).abs a ≤ 1 ↔ a ∈ O := Place.abs_finite_le_one_iff v
  let D (l) := derivAlong x δx (centre f true l)
  have split (l) : δ (.inr l) = L(.finite v, l) + D l := by
    simp [D, tangentBox_forms_inr, polarPlaces, above, above.ne]
  have point_le (l) : (Place.finite v).abs (z l) ≤ 1 := by
    cases l <;> simp [(coprime _).abs_le_one above]
  have form_mem (l) : L(.finite v, l) ∈ O := by
    grw [← mem, abs_forms_le short, ← coordinateOrder_nonneg (point_le l)]
    simp
  -- The coordinates of `x` have the centre zero; the others an integral polynomial in `x`.
  have vector_mem (j) : δx j ∈ O := by simpa [split, D] using form_mem (.inr j)
  have centre_mem : D l ∈ O := by
    simp only [D, derivAlong_apply]
    exact sum_mem fun j _ ↦ mul_mem (vector_mem j)
      (eval₂_mem (fun _ _ ↦ v.valuation_le_one _) fun j ↦ mem.1 (point_le (.inr j)))
  rw [mem, split]
  exact add_mem (form_mem l) centre_mem

/-- Let `q` be prime to `x`, as in the rest of the file. Let `(a, δ)` be box-short of length `t`
(`tangentBox`), and let the coordinate `z l` be zero.
Then `|δ l|_w` is at most `1` at primes, where `w.arch = 0`, and at most `exp t / q` at infinite
places. -/
theorem abs_le_of_eq_zero {l} (zero : z l = 0) (w : Place F) :
    w.abs (δ (.inr l)) ≤ exp (w.arch * (t - log q)) := by
  by_cases above : w.abs q < 1
  · -- The place is a prime above `q`, where the bound is `1`.
    simpa [arch_eq_zero_of_above above] using abs_vector_le_one_of_above short coprime above l
  -- Elsewhere the centre is zero, so the coordinate is a form of the box.
  -- Its order `|log |q||` is `log q` at infinity and nonnegative at primes.
  have le_order : w.arch * log q ≤ coordinateOrder q z w l := by
    cases w <;> simp [coordinateOrder, zero, le_abs_self]
  calc w.abs (δ (.inr l)) = w.abs L(w, l) := by simp [tangentBox_forms_inr, above, zero, centre]
    _ ≤ exp (w.arch * t) * exp (-coordinateOrder q z w l) := abs_forms_le short w l
    _ ≤ _ := by grw [← le_order, ← exp_add, mul_sub, sub_eq_add_neg]

/-- The coordinates of a box-short vector are at most `exp (2 ∑ |log |x l||)` at `w`, times `exp t`
if `w` is infinite. -/
theorem abs_le_exp_torusLocalHeight (w : Place F) (l) :
    w.abs (δ (.inr l)) ≤ exp (2 * torusLocalHeight x w + w.arch * t) := by
  obtain zero | ne := eq_or_ne (z l) 0
  · grw [abs_le_of_eq_zero short coprime zero, ← torusLocalHeight_nonneg, ← log_natCast_nonneg]
    simp
  -- Otherwise it is a coordinate of `x`, and the lattice bounds `δ l / x l`.
  obtain _ | l := l
  · simp at ne
  have point_le : w.abs (x l) ≤ exp (torusLocalHeight x w) :=
    le_exp_of_log_le (le_of_abs_le (abs_log_le_torusLocalHeight x w l))
  calc _ = w.abs (x l) * w.abs ((δx / x) l) := by simp [mul_div_cancel₀, show x l ≠ 0 from ne]
    _ ≤ exp (torusLocalHeight x w) * (exp (torusLocalHeight x w) * exp (w.arch * t)) := by
        grw [point_le, abs_le_exp_torusLocalHeight_mul (x := x), isShort_comp_inr short w]
    _ = _ := by simp [two_mul, exp_add, mul_assoc]

/-- If `δ ≠ 0`, a box-short pair `(a, δ)` has length `t ≥ -4 ∑ h(x l)`, by the product formula. -/
theorem neg_le_of_isShort (ne_zero : δ ∘ .inr ≠ 0) : -h ≤ t := by
  obtain ⟨l, ne⟩ := ne_iff.1 ne_zero
  have nonneg := placeAverage_nonneg_of_abs_le ne (abs_le_exp_torusLocalHeight short coprime · l)
  linarith [nonneg.trans placeAverage_two_mul_add_le]

/-- Every nonzero box-short pair has length `t ≥ -4 ∑ h(x l) - log r !`. -/
theorem neg_add_le_of_isShort (ne_zero : δ ≠ 0) : -(h + log r.factorial) ≤ t := by
  by_cases! zero : ∃ l, δ (.inr l) ≠ 0
  · linarith [neg_le_of_isShort short coprime (ne_iff.2 zero), log_natCast_nonneg r.factorial]
  -- For a pair `(a, 0)` the number `a r !` is an integer. Apply the product formula to it.
  have le (w : Place F) :
      w.abs (δ (.inl ()) * r.factorial) ≤ exp (w.arch * (h + t + log r.factorial)) := by
    by_cases polar : w ∈ polarPlaces r q z
    · -- At a polar prime all `a * ord (z l)` are integral, and some `ord (z l)` divides `r !`.
      obtain ⟨v, rfl⟩ := polar.1
      obtain ⟨l, c, eq⟩ := exists_ord_dvd_factorial polar
      have integral : (Place.finite v).abs (δ (.inl ()) * v.ord (z l)) ≤ 1 := by
        simpa [zero, polar] using! abs_div_sub_le short (.finite v) l
      grw [← Int.cast_natCast, eq, Int.cast_mul, ← mul_assoc, map_mul, integral,
        AbsoluteValue.intCast_le_pow_arch]
      simp
    -- Elsewhere `a` has no pole, and `|r !|` is at most `r !` at infinity and `1` at primes.
    grw [map_mul, abs_inl_le short, w.abs.natCast_le_pow_arch]
    cases w <;> simp [polar, exp_add, exp_log, r.factorial_pos]
  have ne : δ (.inl ()) * r.factorial ≠ 0 := by
    simpa [r.factorial_ne_zero, _root_.funext_iff, zero, Unique.exists_iff] using ne_zero
  have nonneg : 0 ≤ h + t + log r.factorial := by simpa using placeAverage_nonneg_of_abs_le ne le
  linarith

/-- Let `q` be prime to `x`, and let `(a, δ)` lie in the box at the primes and in `exp t` times the
box at infinity, `t ≥ 0`.
Then `a` and the coordinates of `δ` have height at most `2 h + t`, where `h = 4 ∑ h(x l)`. -/
theorem absLogHeight₁_le_of_isShort (ht : 0 ≤ t) (o) : absLogHeight₁ (δ o) ≤ 2 * h + t := by
  -- The local height of `x` bounds the pole of `a` too, as a polar place is not above `q`.
  have nonneg := sum_absLogHeight₁_nonneg x
  have local_nonneg (w) : 0 ≤ torusLocalHeight x w := torusLocalHeight_nonneg ..
  have pole_le (w) : poleSize r q z w ≤ torusLocalHeight x w := by
    by_cases polar : w ∈ polarPlaces r q z
    · exact poleSize_mem_Icc.2.trans (by simp [torusLocalHeight, polar.2.1])
    · simpa [polar] using local_nonneg w
  have le (w : Place F) : w.abs (δ o) ≤ exp (2 * torusLocalHeight x w + w.arch * (h + t)) := by
    obtain _ | l := o
    · grw [abs_inl_le short w, pole_le]
      gcongr
      linarith [local_nonneg w]
    · grw [abs_le_exp_torusLocalHeight short coprime w l, ← nonneg]
      simp
  calc _ ≤ placeAverage fun w ↦ 2 * torusLocalHeight x w + w.arch * (h + t) :=
        absLogHeight₁_le_placeAverage (fun w ↦ by positivity [local_nonneg w]) le
    _ ≤ h + (h + t) := placeAverage_two_mul_add_le
    _ = 2 * h + t := by ring

variable (lt : t < log q)
include lt

/-- Let `q` be prime to `x`. The vector of a box-short pair of length `t < log q` vanishes at
the zero coordinates of `z`, by the product formula. In particular `δy = 0`. -/
theorem eq_zero {l} (zero : z l = 0) : δ (.inr l) = 0 := by_contra fun ne ↦ lt.not_ge <| by
  simpa using placeAverage_nonneg_of_abs_le ne (abs_le_of_eq_zero short coprime zero)

/-- **Box-short vectors are tangent modulo `q`.** Let `q` be prime to `x`. Along the vector
`δx` of a box-short pair of length `t < log q` the derivative of each `f i` at `x` is divisible by
`q` at the primes above `q`. -/
theorem isTangentModulo_of_isShort : IsTangentModulo f x q δx := fun w above i ↦ by
  -- Above `q` the form for `y i` is `δy i - df i (δx)`, where `δy i = 0`, and its bound is `|q|`.
  have prime : w.arch = 0 := arch_eq_zero_of_above above
  have form_eq : L(w, .inl i) = -derivAlong x δx (f i) := by
    simp [tangentBox_forms_inr, above, centre, eq_zero short coprime lt (l := .inl i) rfl]
  have order_eq : coordinateOrder q z w (.inl i) = -log (w.abs q) := by
    simp [coordinateOrder, w.abs_log_abs_natCast, prime]
  simpa [form_eq, order_eq, prime, exp_log] using abs_forms_le short w (.inl i)

omit short lt in
variable (r f) in
/-- **Minkowski's second theorem for the box.** Let `q` be prime to `x`. There are box-short
pairs `(a, δ)`, the columns of `Y`, whose `δ` form a basis and whose lengths `t k` add up to at most
the average of `localLogCovolume` over the places plus `(r ^ 2 + (n + 2) ^ 2) φ`. Here `n` is the
dimension and `φ = logDegreeRootDiscr F = 8 (1 + log d) + log |disc F| / d`, `d = [F : ℚ]`, is a
crude constant of Minkowski type for `F`. -/
theorem exists_frame_sum_le : ∃ (Y : Matrix (Unit ⊕ ι ⊕ ι) (ι ⊕ ι) F) (t : ι ⊕ ι → ℝ),
    Y.toRows₂.det ≠ 0 ∧ (∀ k, (tangentBox r q f x).IsShort (t k) (Y.col k)) ∧
      ∑ k, t k ≤ placeAverage (localLogCovolume r q z) +
        (r ^ 2 + (card (ι ⊕ ι) + 2) ^ 2) * logDegreeRootDiscr F := by
  -- Take a basis of minima of the pairs, and leave out one member. The bound `exp h` for `a` at
  -- infinity pays for this. The forms have determinant one, so the sides give the volume.
  have local_eq (w : Place F) : log (w.abs ((tangentBox r q f x).forms w).det) -
      ∑ o, (tangentBox r q f x).side w o = localLogCovolume r q z w - w.arch * h := by
    simp [tangentBox, boxForms, localLogCovolume]
    ring
  have volume : (tangentBox r q f x).height ⊤ = placeAverage (localLogCovolume r q z) - h := by
    rw [AdelicNorm.height_top_eq, funext local_eq, placeAverage_sub, placeAverage_arch_mul]
  obtain ⟨y, t, short, sum_le⟩ :=
    (tangentBox r q f x).exists_basis_isShort_sum_le_height (ι := Unit ⊕ ι ⊕ ι) (by simp)
  -- The `δ` of all members span, so those of some members `p k` are a basis.
  have independent : LinearIndependent F fun l o ↦ y o (.inr l) :=
    ((linearIndependent_col_iff_row (A := of y)).2 y.linearIndependent).comp _ Sum.inr_injective
  obtain ⟨p, det_ne⟩ := linearIndependent_iff_exists_det_ne_zero.1 independent
  refine ⟨of fun o k ↦ y (p k) o, fun k ↦ t (p k), det_ne, fun k ↦ short (p k), ?_⟩
  -- Extend `p` to a permutation `σ`. The one member that is left out is `σ (.inl ())`.
  have injective : p.Injective :=
    (linearIndependent_cols_of_det_ne_zero det_ne).injective.of_comp (f := fun o l ↦ y o (.inr l))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ p Sum.inr_injective injective
  have sum_eq : ∑ o, t o = t (σ (.inl ())) + ∑ k, t (p k) := by
    simp [← Equiv.sum_comp σ t, hσ]
  have omitted : -(h + log r.factorial) ≤ t (σ (.inl ())) :=
    neg_add_le_of_isShort (short _) coprime (y.ne_zero _)
  have card_eq : (card (Unit ⊕ ι ⊕ ι) : ℝ) = card (ι ⊕ ι) + 1 := by simp [add_comm]
  rw [card_eq] at sum_le
  linarith [log_factorial_le_sq r,
    le_mul_of_one_le_right (sq_nonneg (r : ℝ)) (one_le_logDegreeRootDiscr F)]

end LogTangent
