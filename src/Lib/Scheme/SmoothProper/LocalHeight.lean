import Lib.Elimination.Arithmetic.Shadow
import Lib.NumberField.Place.LocalError
import Lib.Scheme.SmoothProper.Variety

/-!
# Heights and counting functions as averages over places

This file translates the local heights and counting functions of `Definitions.Variety.WeilFunction`
into averages over the places of a number field.

Let `V` be a smooth proper variety over a number field `k`, and `P` a point with values in a finite
extension `F`. The normalised absolute value `w.norm x` is `|x|_w ^ d_w`, where `|·|_w` extends the
usual real or `p`-adic absolute value of `ℚ` and `d_w` is the local degree. We divide a local height
by `d_w` (`LocalHeight.normalised`) and sum with the weights `d_w / [F : ℚ]` (`placeAverage`).
This average is the height (`LocalHeight.height_eq_placeAverage`). If each term is first replaced
by its minimum with `-log |π|_w`, for a uniformiser `π` (zero at infinite places), and almost all
terms vanish, the average is at most the truncated counting function outside a finite set `S` of
places plus a constant that depends only on `S`
(`LocalHeight.placeAverage_min_le_truncatedCount_add`). Finally `isWeilFunction_iff` and
`hasModulus_iff` say in these terms that a local height is within `|log |N|_w|` of `-log |f|_w` on
the bounded parts of charts (`boundedPart`), for local equations `f` (`IsMBoundedOn`); then, at a
point off the divisor, it vanishes at almost all places (`HasModulus.hasFiniteSupport_normalised`).
These results are used in `Lib.Scheme.SmoothProper.Weil` and `New.Vojta.Inequality.Scheme.Main`.
-/

open AlgebraicGeometry Module Set NumberField Real

/-! ### The two normalisations of the absolute values -/

namespace NumberField.Place

variable {F : Type} [Field F] [NumberField F] (w : Place F)

theorem logNorm_nonneg : 0 ≤ w.logNorm := by
  cases w with
  | infinite _ => exact le_rfl
  | finite _ => exact log_natCast_nonneg _

/-- The normalised absolute value at `w` is `|x|_w` raised to the local degree. -/
theorem norm_eq_abs_pow (x : F) : w.norm x = w.abs x ^ w.localDegree := by
  cases w with
  | infinite v => rfl
  | finite v => exact (abs_finite_pow_localDegree v x).symm

/-- The logarithm of the norm of the prime `w` is the local degree times `-log |π|_w`, for a
uniformiser `π`. Both sides are zero at an infinite place. -/
theorem logNorm_eq_mul : w.logNorm = w.localDegree * w.valueGroupStep := by
  cases w with
  | infinite v => simp [logNorm]
  | finite v => exact (localDegree_mul_valueGroupStep v).symm

/-- The bound that an integer `N` gives at `w` is `exp |log |N|_w|` raised to the local degree. -/
theorem bound_eq_exp_pow (N : ℕ+) : w.bound N = exp |log (w.abs N)| ^ w.localDegree := by
  have pos : 0 < w.abs (N : ℕ) := w.abs.pos (by simp)
  rw [exp_abs_log pos, bound, norm_eq_abs_pow, ← inv_pow]
  exact (pow_left_monotoneOn.map_max pos.le (inv_pos.2 pos).le).symm

/-- The bound of `x` by an integer `N` at `w` says that `|x|_w ≤ exp |log |N|_w|`. -/
theorem norm_le_bound_iff {x : F} {N : ℕ+} :
    w.norm x ≤ w.bound N ↔ w.abs x ≤ exp |log (w.abs N)| := by
  rw [norm_eq_abs_pow, bound_eq_exp_pow]
  exact pow_le_pow_iff_left₀ (w.abs.nonneg x) (exp_pos _).le w.localDegree_pos.ne'

end NumberField.Place

namespace SmoothProperVariety

/-! ### Heights and counting functions -/

namespace LocalHeight

variable {k F : Type} [Field k] [Field F] [NumberField F] [Algebra k F] {V : SmoothProperVariety k}
  (l : V.LocalHeight) (P : V.Point F)

/-- The local height of `P` at `w` divided by the local degree of `w`. For a Weil function it is
close to `-log |f(P)|_w` on the bounded parts (`boundedPart`) of a chart on which `f` is an equation
of the divisor. Here `|·|_w` extends an absolute value of `ℚ`. -/
noncomputable def normalised (w : Place F) : ℝ := l F P w / w.localDegree

theorem apply_eq_mul_normalised (w : Place F) : l F P w = w.localDegree * l.normalised P w :=
  (mul_div_cancel₀ _ (mod_cast w.localDegree_pos.ne')).symm

/-- The bound by `N` for the difference between a local height and `-log` of the norm of `x` holds
iff the normalised local height is within `|log |N|_w|` of `-log |x|_w`. -/
theorem abs_add_log_norm_le_iff {w : Place F} {x : F} {N : ℕ+} :
    |l F P w + log (w.norm x)| ≤ log (w.bound N) ↔
      |l.normalised P w + log (w.abs x)| ≤ |log (w.abs N)| := by
  rw [l.apply_eq_mul_normalised P, w.norm_eq_abs_pow, w.bound_eq_exp_pow, log_pow, log_pow, log_exp,
    ← mul_add, abs_mul, Nat.abs_cast, mul_le_mul_iff_right₀ (mod_cast w.localDegree_pos)]

/-- The height of `P` is the average over the places of `F` of the normalised local heights. -/
theorem height_eq_placeAverage : l.height P = placeAverage (l.normalised P) := by
  rw [height, finsum_congr (l.apply_eq_mul_normalised P), placeAverage]

variable [NumberField k]

/-- The truncated counting function of `P` outside `S` is the average over the places of `F` not
above `S` of the normalised local heights, truncated at the step of the value group. -/
theorem truncatedCount_eq_placeAverage (S : Finset (Place k)) : l.truncatedCount P S =
    placeAverage ({w : Place F | w.under k ∉ S}.indicator
      fun w ↦ min (l.normalised P w) w.valueGroupStep) := by
  classical
  have min_eq (w : Place F) :
      min (l F P w) w.logNorm = w.localDegree * min (l.normalised P w) w.valueGroupStep := by
    rw [l.apply_eq_mul_normalised P, w.logNorm_eq_mul, mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  simp [truncatedCount, placeAverage, finsum_eq_if, indicator_apply, min_eq]

variable {l P}

omit [NumberField k] in
theorem hasFiniteSupport_min_valueGroupStep (finite : Function.HasFiniteSupport (l.normalised P)) :
    Function.HasFiniteSupport fun w ↦ min (l.normalised P w) w.valueGroupStep :=
  Set.Finite.subset finite fun w ↦ mt fun zero ↦ by simp [zero, w.valueGroupStep_nonneg]

/-- **Leaving out `S` lowers the truncated count by at most a constant.** Suppose that the local
heights of `P` vanish at almost all places. Divide each by its local degree, and truncate it at
multiplicity one, that is, at `-log |π|_w` for a uniformiser `π`. The weighted sum over all places
is at most the truncated counting function outside `S` plus `∑ log N(v)` over the primes `v` in
`S`. -/
theorem placeAverage_min_le_truncatedCount_add (finite : Function.HasFiniteSupport (l.normalised P))
    (S : Finset (Place k)) : placeAverage (fun w ↦ min (l.normalised P w) w.valueGroupStep) ≤
      l.truncatedCount P S + ∑ v ∈ S, v.logNorm := by
  -- Let the cost of a place above `S` be the step `-log |π|` of the place below.
  classical
  let step := indicator S (Place.valueGroupStep (K := k))
  let cost (w : Place F) := step (w.under k)
  have finite_step : step.HasFiniteSupport := S.finite_toSet.subset support_indicator_subset
  have finite_cost : cost.HasFiniteSupport := Place.hasFiniteSupport_comp_under F finite_step
  have finite_min := hasFiniteSupport_min_valueGroupStep finite
  set L := ∑ v ∈ S, v.logNorm
  have cost_le := calc
    placeAverage cost = placeAverage step := placeAverage_under F
    _ = L / finrank ℚ k := by
      simp +contextual [L, placeAverage_eq_sum (T := S), step, Place.logNorm_eq_mul]
    _ ≤ L := div_le_self (Finset.sum_nonneg fun v _ ↦ v.logNorm_nonneg) (mod_cast finrank_pos)
  -- Above `S` each term is at most its cost, and the other terms are counted.
  grw [← cost_le, truncatedCount_eq_placeAverage, ← placeAverage_add]
  refine placeAverage_mono fun w ↦ ?_
  by_cases above : w.under k ∈ S <;>
    simp [cost, step, above, w.valueGroupStep_le_valueGroupStep_under k]

end LocalHeight

/-! ### Comparison of a local height with local equations -/

/-- The factorial `n!` as a positive integer. Every positive integer divides it for large `n`. -/
def factorial (n : ℕ) : ℕ+ := ⟨n.factorial, n.factorial_pos⟩

variable {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k} {q s : ℕ}
  {𝒜 : V.Atlas q s} {D : V.Divisor} {f : Fin (q + 1) → V.K} {l : V.LocalHeight} {M N : ℕ+}

variable (V) in
/-- An algebraic point `P` of `V` together with a place `w` of its field of values `F`. Local
heights are functions of such pairs. -/
structure PointAtPlace where
  {F : Type}
  [field : Field F]
  [numberField : NumberField F]
  [algebra : Algebra k F]
  P : V.Point F
  w : Place F

attribute [instance] PointAtPlace.field PointAtPlace.numberField PointAtPlace.algebra

omit [NumberField k] in
/-- A statement about all pairs is a statement about all number fields `F` over `k`, points over `F`
and places of `F`. -/
theorem PointAtPlace.forall {p : PointAtPlace V → Prop} : (∀ x, p x) ↔
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) w, p ⟨P, w⟩ :=
  ⟨fun h _ _ _ _ _ _ ↦ h _, fun h _ ↦ h ..⟩

/-- For a rational function `a` on `V`, the function `log |a(P)|_w` of a point and a place, where
`|·|_w` extends an absolute value of `ℚ`. It is `0` where `a` vanishes or is not regular. -/
noncomputable abbrev logAbs (a : V.K) (x : PointAtPlace V) : ℝ :=
  log (x.w.abs (x.P.specialization a))

/-- The *bounded part* of the chart `U`: the pairs `(P, w)` such that `P` lies in `U` and the values
at `P` of the coordinates `t` are at most `max |M|_w |M|_w⁻¹ = exp |log |M|_w|`. At a prime that
does not divide `M` this says that they are integral. -/
def boundedPart (U : V.X.affineOpens) (t : Fin s → V.K) (M : ℕ+) : Set (PointAtPlace V) :=
  {x | x.P.pt ∈ U.1 ∧ ∀ j, x.w.abs (x.P.specialization (t j)) ≤ exp |log (x.w.abs M)|}

variable {E E' : Set (PointAtPlace V)} {φ ψ : PointAtPlace V → ℝ}

variable (D E φ) in
/-- The function `φ` of a point and a place is *`M_k`-bounded* on `E`, off the divisor `D`: there
it is at most `|log |N|_w|` in absolute value, for one integer `N`. So it is bounded above each
place of `ℚ` and zero above almost all (Lang, Fundamentals of Diophantine Geometry, ch. 10). -/
def IsMBoundedOn : Prop := ∃ N : ℕ+, ∀ x ∈ E, x.P.pt ∉ D.support → |φ x| ≤ |log (x.w.abs N)|

section Bounded

omit [NumberField k]

open Filter

/-- All large factorials bound an `M_k`-bounded function. -/
theorem IsMBoundedOn.eventually (h : IsMBoundedOn D E φ) :
    ∀ᶠ n in atTop, ∀ x ∈ E, x.P.pt ∉ D.support → |φ x| ≤ |log (x.w.abs (factorial n))| := by
  obtain ⟨N, le⟩ := h
  filter_upwards [eventually_ge_atTop N.1] with n late x hx hD using (le x hx hD).trans <|
    x.w.abs_log_abs_le_of_dvd n.factorial_ne_zero (Nat.dvd_factorial N.pos late)

/-- A difference of `M_k`-bounded functions is `M_k`-bounded. -/
theorem IsMBoundedOn.sub :
    IsMBoundedOn D E φ → IsMBoundedOn D E' ψ → IsMBoundedOn D (E ∩ E') (φ - ψ) := by
  rintro ⟨N, le⟩ ⟨N', le'⟩
  refine ⟨N * N', fun x ⟨hx, hx'⟩ hD ↦ ?_⟩
  grw [PNat.mul_coe, x.w.abs_log_abs_mul N.ne_zero N'.ne_zero, Pi.sub_apply, abs_sub, le x hx hD,
    le' x hx' hD]

/-- A function is `M_k`-bounded if it is pieced together from finitely many such functions. -/
theorem IsMBoundedOn.of_cover {ι : Type*} [Finite ι] {E' ψ : ι → _}
    (h : ∀ i, IsMBoundedOn D (E' i) (ψ i)) (cover : ∀ x ∈ E, ∃ i, x ∈ E' i ∧ φ x = ψ i x) :
    IsMBoundedOn D E φ := by
  obtain ⟨n, le⟩ := (eventually_all.2 fun i ↦ (h i).eventually).exists
  refine ⟨factorial n, fun x hx ↦ ?_⟩
  obtain ⟨i, mem, eq⟩ := cover x hx
  exact eq ▸ le i x mem

/-- A local height `l` is a Weil function of `D` iff each point has a chart with an equation `f`
such that the normalised `l + log |f|` is `M_k`-bounded on the bounded parts of the chart. -/
theorem isWeilFunction_iff : D.IsWeilFunction l ↔ ∀ y, ∃ U f s, ∃ t : Fin s → V.K, y ∈ U.1 ∧
    D.IsEquationOn U f ∧ IsCoordinates U t ∧
      ∀ M, IsMBoundedOn D (boundedPart U t M) fun x ↦ l.normalised x.P x.w + logAbs f x := by
  -- Translate the norms on the left, and write out the pairs on the right.
  simp only [Divisor.IsWeilFunction, Place.norm_le_bound_iff, l.abs_add_log_norm_le_iff,
    imp.swap (a := _ ∉ D.support)]
  simp only [IsMBoundedOn, PointAtPlace.forall, boundedPart, mem_ofPred_eq, and_imp]
  rfl

end Bounded

/-- Let `f i` be functions on the charts of an atlas, in the uses equations of `D`. The integer `N`
is a modulus of the local height `l` for the bound `M` (`Atlas.HasModulus`) iff on the bounded part
for `M` of each chart `i`, off `D`, the normalised local height is within `|log |N|_w|` of
`-log |f i (P)|_w`. -/
theorem hasModulus_iff : 𝒜.HasModulus D f l M N ↔ ∀ i, ∀ x ∈ boundedPart (𝒜.U i) (𝒜.t i) M,
    x.P.pt ∉ D.support → |l.normalised x.P x.w + logAbs (f i) x| ≤ |log (x.w.abs N)| := by
  -- Translate the norms on the left, and write out the pairs on the right.
  simp only [Atlas.HasModulus, Place.norm_le_bound_iff, l.abs_add_log_norm_le_iff,
    imp.swap (a := _ ∉ D.support)]
  rw [forall_comm (α := Fin _)]
  simp only [PointAtPlace.forall, boundedPart, mem_ofPred_eq, and_imp]
  rfl

/-- A modulus for the bound `M'` is a modulus for each bound `M` that divides `M'`. -/
theorem Atlas.HasModulus.of_dvd {M' : ℕ+} (h : 𝒜.HasModulus D f l M' N) (dvd : (M : ℕ) ∣ M') :
    𝒜.HasModulus D f l M N := by
  rw [hasModulus_iff] at h ⊢
  refine fun i x ⟨mem, abs_le⟩ ↦ h i x ⟨mem, fun j ↦ ?_⟩
  grw [abs_le j, exp_le_exp]
  exact x.w.abs_log_abs_le_of_dvd M'.ne_zero dvd

open Filter in
/-- Let a local height be within `|log |N|_w|` of `-log |f i|_w` on the bounded parts of the charts
(`HasModulus`). At a point off the divisor it vanishes at almost all places. -/
theorem Atlas.HasModulus.hasFiniteSupport_normalised {F : Type} [Field F] [NumberField F]
    [Algebra k F] {P : V.Point F} (h : 𝒜.HasModulus D f l M N) (hD : P.pt ∉ D.support) :
    Function.HasFiniteSupport (l.normalised P) := by
  -- Let `P` lie in the chart `i`. At almost all places its coordinates are integral, `N` is a
  -- unit, and `f i (P)` is a unit or zero.
  obtain ⟨i, hU⟩ := 𝒜.covers P.pt
  have unit (x : F) : ∀ᶠ w : Place F in cofinite, log (w.abs x) = 0 :=
    Place.hasFiniteSupport_log_abs x
  change ∀ᶠ w in cofinite, l.normalised P w = 0
  filter_upwards [eventually_all.2 fun j ↦ unit (P.specialization (𝒜.t i j)),
    unit (P.specialization (f i)), unit (N : ℕ)] with w log_t log_f log_N
  have bound (j) : w.abs (P.specialization (𝒜.t i j)) ≤ exp |log (w.abs M)| := by
    grw [le_exp_log (w.abs _), log_t, ← abs_nonneg]
  simpa [log_f, log_N] using hasModulus_iff.1 h i ⟨P, w⟩ ⟨hU, bound⟩ hD

end SmoothProperVariety
