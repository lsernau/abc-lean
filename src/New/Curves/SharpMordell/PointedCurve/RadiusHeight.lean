import Lib.Curve.LowGenus.DegreeOne
import Lib.NumberField.Place.Degree
import Lib.NumberField.Place.LogBound
import New.Curves.SharpMordell.PointedCurve.Radius

/-!
# The height of a pointed curve as the degree of its radii

This file defines the height that `HeightBound.Main` bounds for the sharp Mordell inequality: the
degree of the cotangent line `ψ` at the centre. Let `x` be the normal form of a pointed curve over
the field `Ω` of algebraic numbers (see the glossary in `PointedCurve.Defs`). A *radius* at a place
is a number `r` such that the uniformiser `r t` has a Weierstrass form with coordinates of absolute
value at most one in the pole orders from `2 g` on (`IsRadius`). It gives a disc without marks,
to first order `|t| < 1 / |r|`, at an infinite place up to a constant factor, so the height measures
`t` against the largest such discs.

For radii `r w` in one number field, the *degree* of `log |r w|_w` is its average: the sum over the
places, weighted by the local degrees and divided by the degree of the field (`placeAverage`). This
is an Arakelov degree, not the degree of an algebraic number. Over `Ω`, degree *at most* `h`
(`arithmeticPlaces.DegreeLE`) means: for each `b > h` some `c ≠ 0` has `|r w|_w ≤ |c|_w` at the
primes and `|r w|_w ≤ exp b |c|_w` at the infinite places. By the product formula for `c` this
bounds the average by `h`. `RadiiHeightLE x h` says that there are such radii at all places; the
height is the infimum of these `h`. It does not depend on `t` (`RadiiHeightLE.scale`), and one
number field suffices (`RadiiHeightLE.exists_intermediateField`). In genus zero it lies within
`log 2` of the height of the differences of the marks (`radiiHeightLE_absLogHeight_sub`,
`RadiiHeightLE.absLogHeight_sub_le`); for the centre `∞` and the marks `0, 1, λ` that is the height
of `(1 : λ : λ - 1)`.
-/

open AbsoluteValue Curve Function NumberField Real Size

noncomputable section

namespace PointedCurve

variable {Ω : Type} [Field Ω] {g n : ℕ} {x : WeierstrassCoord g n → Ω} {h h' : ℝ}

variable (x h) in
/-- The *height of the radii* of the normal form `x` is at most `h`; we also say that `x` has radii
of degree at most `h`. This means that at each place `w` of `Ω` there is a radius `r w` for the unit
ball, and `log |r w|_w` has degree at most `h` (`arithmeticPlaces.DegreeLE`). The curve has discs
`|t| < 1 / |r w|`, to first order, without marks; at an infinite place this holds up to a constant
factor. Up to a constant the infimum of such `h` is the height of the cotangent line at the
centre. -/
def RadiiHeightLE : Prop := ∃ r : AbsoluteValue Ω ℝ → Ω,
  (∀ w, w.IsPlace → IsRadius x {a | w a ≤ 1} (r w)) ∧
    arithmeticPlaces.DegreeLE (fun w ↦ log (w (r w))) h

/-- Let `ψ` be a real function of the places, of degree at most `h`. If each place `w` has a radius
`r` with `log |r| ≤ ψ w`, then there are radii of degree at most `h`. -/
theorem radiiHeightLE_of_log_le {ψ : AbsoluteValue Ω ℝ → ℝ} (degree : arithmeticPlaces.DegreeLE ψ h)
    (radius : ∀ w, w.IsPlace → ∃ r, IsRadius x {a | w a ≤ 1} r ∧ log (w r) ≤ ψ w) :
    RadiiHeightLE x h := by
  choose! r radius le using radius
  exact ⟨r, radius, degree.of_le le⟩

/-- A bound for the degree of the radii may be raised. -/
theorem RadiiHeightLE.mono (radii : RadiiHeightLE x h) (le : h ≤ h') : RadiiHeightLE x h' :=
  radii.imp fun _ ↦ .imp_right (·.trans_le le)

/-- A bound for the radii of `x` is one for `scale μ x`, a normal form for `t / μ`. -/
theorem RadiiHeightLE.scale (radii : RadiiHeightLE x h) {μ : Ω} (hμ : μ ≠ 0) :
    RadiiHeightLE (scale μ x) h := by
  -- The radii are multiplied by `μ`, and `log |μ|` has degree zero.
  obtain ⟨r, radius, degree⟩ := radii
  have degree : arithmeticPlaces.DegreeLE (fun w ↦ log (w μ) + log (w (r w))) h := by
    simpa using (degreeLE_log μ).add degree
  exact radiiHeightLE_of_log_le degree fun w hw ↦
    ⟨μ * r w, (radius w hw).mul hμ, by simp [log_mul, hμ, (radius w hw).ne_zero]⟩

/-- Let `r` be a radius for the ball `|a| ≤ C`, and let `|s| ≥ 1`. Then `r s` is a radius for the
ball `|a| ≤ C'` if `C / |s| ≤ C'`, as all weights are at least one. -/
theorem IsRadius.mul_of_one_le {w : AbsoluteValue Ω ℝ} {C C' : ℝ} {r s : Ω}
    (radius : IsRadius x {a | w a ≤ C} r) (one_le : 1 ≤ w s) (le : C / w s ≤ C') :
    IsRadius x {a | w a ≤ C'} (r * s) := by
  obtain ⟨z, form, small : ∀ p : High g n, w (z p) ≤ C⟩ := radius
  have ne : s ≠ 0 := w.pos_iff.1 (one_pos.trans_le one_le)
  refine ⟨PointedCurve.scale s⁻¹ z, by simpa [scale_scale, ne] using form, fun p : High g n ↦ ?_⟩
  calc w (s⁻¹ ^ p.1.weight * z p) = w (z p) / w s ^ p.1.weight := by simp [div_eq_inv_mul]
    _ ≤ w (z p) / w s := by grw [← le_self_pow₀ one_le p.1.weight_pos.ne']
    _ ≤ C' := by grw [small, le]

/-- Dividing the size of the ball by `exp |log |N||`, which is `max (|N|, 1 / |N|)` if `N ≠ 0`,
multiplies the size of a radius by the same factor. -/
theorem IsRadius.exists_isRadius_div {w : AbsoluteValue Ω ℝ} {C : ℝ} {r : Ω}
    (radius : IsRadius x {a | w a ≤ C} r) (N : Ω) : ∃ r',
      IsRadius x {a | w a ≤ C / exp |log (w N)|} r' ∧ log (w r') = log (w r) + |log (w N)| := by
  obtain ⟨s, abs_s⟩ := w.exists_apply_eq_exp_abs_log N
  have radius' : IsRadius x {a | w a ≤ C / exp |log (w N)|} (r * s) :=
    radius.mul_of_one_le (by simp [abs_s]) (by rw [abs_s])
  exact ⟨_, radius', by simp [abs_s, log_mul, radius.ne_zero]⟩

/-- The loss `1 + 2 log N`, with `N = 9 q²` and `q = baseOrder g`, in passing from radii to the
discs of the disc height (`IsDivisorDisc`), where functions are given by series with coefficients
of absolute value at most one. It is used in the folders `Ring`, `Pair` and `Family`, not in this
file. The series that
solve a Weierstrass equation have such coefficients if those of the equation are at most
`min (|N|_w, 1 / |N|_w)` (`Weierstrass.abs_coeff_root_le_one`): at an infinite place there are at
most `q²` of them, and their sizes then add up to at most `1 / 9`. Dividing the radii by this number
raises the average of their logarithms by `2 log N`. The term `1` pays for the passage to a number
field. -/
def discLoss (g : ℕ) : ℝ := 1 + 2 * log (9 * baseOrder g ^ 2 : ℕ)

/-- **Two radii serve all places.** Let `x` have radii of degree at most `h`, and let `q > exp h` be
rational. Then some number `c` is a radius at all primes, and `c q` is one at all infinite places.
Here `w.arch` is `0` at the primes and `1` at the infinite places. -/
theorem RadiiHeightLE.exists_forall_isRadius [CharZero Ω] (radii : RadiiHeightLE x h) {q : ℚ}
    (lt : exp h < q) :
    ∃ c, ∀ w : AbsoluteValue Ω ℝ, w.IsPlace → IsRadius x {a | w a ≤ 1} (c * q ^ w.arch) := by
  -- The bound for the degree gives `c` with `|r w| ≤ |c| q ^ w.arch`, and radii may be raised.
  obtain ⟨r, radius, degree⟩ := radii
  have pos : (0 : ℝ) < q := (exp_pos h).trans lt
  obtain ⟨c, ne, log_le : ∀ w : AbsoluteValue Ω ℝ, w.IsPlace →
      log (w (r w)) ≤ log (w c) + log q * w.arch⟩ :=
    degree (log q) ((lt_log_iff_exp_lt pos).2 lt)
  refine ⟨c, fun w hw ↦ ?_⟩
  have size : w (q ^ arch w) = q ^ arch w := by
    obtain σ | padic := hw
    · simpa using pos.le
    · simp [arch, padic.isNonarchimedean]
  have larger : w (r w) ≤ w (c * q ^ w.arch) :=
    calc _ ≤ exp (log (w c) + log q * w.arch) := by grw [← log_le w hw, ← le_exp_log]
      _ = _ := by simp [size, exp_add, exp_log, exp_mul, ne, pos]
  -- The form that `r w` bounds is bounded by the larger number too.
  obtain ⟨z, form, le⟩ := (isRadius_iff_exists_mem_forms w).1 (radius w hw)
  exact (isRadius_iff_exists_mem_forms w).2 ⟨z, form, fun p ↦ by grw [le, larger]⟩

section Closed

variable [IsAlgClosed Ω]

/-- Bounded coordinates serve as well as integral ones, up to a loss. Let `ψ` be a real function of
the places, of degree at most `h`, and let `N` be a natural number. At each place `w` let some
uniformiser `r t` with `log |r| ≤ ψ w` have a Weierstrass form with coordinates of absolute value
at most `exp |log |N||` (`IsRadius` for that ball). Then there are radii for the unit balls whose
logarithms have degree at most `h + 2 log N`. -/
theorem radiiHeightLE_of_isRadius [CharZero Ω] (N : ℕ) {ψ : AbsoluteValue Ω ℝ → ℝ}
    (degree : arithmeticPlaces.DegreeLE ψ h) (radius : ∀ w, w.IsPlace →
      ∃ r, IsRadius x {c | w c ≤ exp |log (w N)|} r ∧ log (w r) ≤ ψ w) :
    RadiiHeightLE x (h + 2 * log N) := by
  refine radiiHeightLE_of_log_le (degree.add (degreeLE_abs_log_natCast N)) fun w hw ↦ ?_
  obtain ⟨r, radius, le⟩ := radius w hw
  obtain ⟨r', radius', log_eq⟩ := radius.exists_isRadius_div N
  exact ⟨r', by simpa using radius', by grw [log_eq, le]⟩

/-- Let `φ` be a finitely supported function of the places of a number field, and `x` a point over
it. If each place has a radius `r` with `log |r| ≤ φ v`, then over `Ω` the point has radii of degree
at most the average of `φ`. -/
theorem radiiHeightLE_placeAverage {E : Type} [Field E] [NumberField E] [Algebra E Ω]
    {x : WeierstrassCoord g n → E} {φ : NumberField.Place E → ℝ} (finite : HasFiniteSupport φ)
    (radius : ∀ v, ∃ r, IsRadius x {a | v.abs a ≤ 1} r ∧ log (v.abs r) ≤ φ v) :
    RadiiHeightLE (algebraMap E Ω ∘ x) (placeAverage φ) := by
  obtain ⟨F, degree, eq⟩ := exists_hasDegree_placeAverage Ω φ finite
  refine radiiHeightLE_of_log_le degree.upper fun w hw ↦ ?_
  obtain ⟨v, liesOver⟩ := hw.exists_liesOver E
  obtain ⟨r, radius, le⟩ := radius v
  exact ⟨algebraMap E Ω r, .map (by simpa [liesOver.apply] using radius),
    by rwa [eq liesOver, liesOver.apply]⟩

/-- **Finitely many forms serve all places.** Let `x` be the normal form for the uniformiser `t`,
and `a` a number. There is a finite set `Z` of vectors with this property. At each place where `a`
is a radius (`a t` has an integral Weierstrass form), some `z ∈ Z` lists the coordinates of such a
form: `scale a z` is a form for `t`, and `z` is of size at most one in the pole orders from `2 g`
on. -/
theorem exists_finite_forall_isRadius [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω]
    (x : WeierstrassCoord g n → Ω) (a : Ω) :
    ∃ Z : Set (WeierstrassCoord g n → Ω), Z.Finite ∧ ∀ w, IsPlace w → IsRadius x {c | w c ≤ 1} a →
      ∃ z ∈ Z, scale a z ∈ forms x ∧ ∀ p : High g n, w (z p) ≤ 1 := by
  -- Let `K` contain `x` and `a`. The form `y` over `K` is integral outside a finite set `S` of
  -- places.
  obtain ⟨K, _, subset⟩ := exists_intermediateField_subset ℚ ((Set.finite_range x).insert a)
  lift a to K using subset (by simp)
  lift x to WeierstrassCoord g n → K using fun p ↦ subset (by simp)
  let ι := algebraMap K Ω
  let y := scale a⁻¹ x
  let S := support fun (v : NumberField.Place K) p ↦ log⁺ (v.abs (y p))
  have hS : S.Finite := show HasFiniteSupport _ by fun_prop
  -- The places above a place `v` of `K` are conjugate. So if `a` is a radius at one of them, the
  -- conjugates of one form `z v` serve all of them.
  have above (v : NumberField.Place K)
      (radius : ∃ u, IsPlace u ∧ u.LiesOver v.abs ∧ IsRadius (ι ∘ x) {c | u c ≤ 1} a) :
      ∃ z, ∀ w, IsPlace w → w.LiesOver v.abs → ∃ γ : Gal(Ω/K),
        scale (ι a) (γ ∘ z) ∈ forms (ι ∘ x) ∧ ∀ p : High g n, w (γ (z p)) ≤ 1 := by
    obtain ⟨u, hu, below_u, z, form, integral⟩ := radius
    refine ⟨z, fun w hw below ↦ ?_⟩
    obtain ⟨γ, size⟩ := hw.exists_algEquiv_apply_eq hu below below_u
    have fixes (b : K) : γ b = b := γ.commutes b
    exact ⟨γ, by simpa [comp_def, scale, ι, fixes] using! map_mem_forms (γ : Ω →+* Ω) form,
      fun p ↦ (size _).trans_le (integral p)⟩
  choose! z above using above
  -- Take `y` and the conjugates of the `z v` with `v ∈ S`. A vector has finitely many conjugates.
  have finite (v) : (MulAction.orbit Gal(Ω/K) (z v)).Finite :=
    MulAction.finite_orbit_pi fun p ↦ (Algebra.IsAlgebraic.isAlgebraic (R := K) _).finite_orbit _
  refine ⟨_, (hS.biUnion fun v _ ↦ finite v).insert (ι ∘ y), fun w hw radius ↦ ?_⟩
  obtain ⟨v, below⟩ := hw.exists_liesOver K
  by_cases mem : v ∈ S
  · obtain ⟨γ, serves⟩ := above v ⟨w, hw, below, radius⟩ w hw below
    exact ⟨_, .inr (Set.mem_biUnion mem ⟨γ, rfl⟩), serves⟩
  · have integral : ∀ p, v.abs (y p) ≤ 1 := by simpa [S, funext_iff, posLog_eq_zero_iff] using mem
    refine ⟨ι ∘ y, .inl rfl, ?_, fun p ↦ (below.apply _).trans_le (integral p)⟩
    simpa [y, ι, map_scale, scale_scale, radius.ne_zero] using! radius.isModuliPoint

/-- **Radii over a number field.** Let `x` have radii (factors that make its Weierstrass equations
integral) whose logarithms are at most `h < h'` on average (`RadiiHeightLE`). Then there is a number
field `E` that contains a given one `M` and the coordinates of `x`, with a radius `r v ∈ E` at each
place `v` of `E`. Almost all `|r v|_v` are one, and `log |r v|_v` is at most `h'` on average. -/
theorem RadiiHeightLE.exists_intermediateField (radii : RadiiHeightLE x h) (lt : h < h') {F : Type}
    [Field F] [NumberField F] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (M : IntermediateField F Ω)
    [FiniteDimensional F M] :
    ∃ (E : IntermediateField F Ω) (_ : NumberField E) (y : WeierstrassCoord g n → E)
      (r : NumberField.Place E → E), M ≤ E ∧ algebraMap E Ω ∘ y = x ∧
      (∀ v, IsRadius y {a | v.abs a ≤ 1} (r v)) ∧
      (HasFiniteSupport fun v : NumberField.Place E ↦ log (v.abs (r v))) ∧
        placeAverage (fun v ↦ log (v.abs (r v))) ≤ h' := by
  -- Take a rational `q` with `h < log q < h'`, and the radii `c` and `c q`. Adjoin to `M` the
  -- numbers `c` and `x`, and finitely many forms for these two radii.
  have := Algebra.charZero_of_charZero F Ω
  have := Algebra.IsAlgebraic.trans ℚ F Ω
  obtain ⟨q, lower : exp h < q, upper⟩ := exists_rat_btwn (exp_lt_exp.2 lt)
  have q_pos : (0 : ℝ) < q := (exp_pos h).trans lower
  obtain ⟨c, radius⟩ := radii.exists_forall_isRadius lower
  choose Z finite serves using exists_finite_forall_isRadius x
  let V := insert x (Z c ∪ Z (c * q))
  have hV : V.Finite := by simp [V, finite]
  obtain ⟨E₀, _, subset⟩ := exists_intermediateField_subset F
    ((hV.biUnion fun z _ ↦ Set.finite_range z).insert c)
  let E := M ⊔ E₀
  have : NumberField E := .of_module_finite F E
  replace subset : insert c (⋃ z ∈ V, Set.range z) ⊆ E := subset.trans (le_sup_right (a := M))
  -- From here on `c` and `x` are taken over `E`.
  lift c to E using subset (.inl rfl)
  lift x to WeierstrassCoord g n → E using fun p ↦ subset (by simp [V])
  -- At a place `v` take the form `z` that serves a place `w` above it; it lies in `E`.
  let r (v : NumberField.Place E) : E := c * q ^ v.arch
  have radius_below (v : NumberField.Place E) : IsRadius x {a | v.abs a ≤ 1} (r v) := by
    obtain ⟨w, hw, below⟩ := v.exists_isPlace Ω
    obtain ⟨z, mem, form, integral⟩ := serves _ w hw (radius w hw)
    rw [below.arch_eq] at mem form
    -- The radius is `c` at a finite place and `c q` at an infinite one.
    have mem_V : z ∈ V := by cases v <;> simp_all [V]
    lift z to WeierstrassCoord g n → E using fun p ↦ subset (.inr (Set.mem_biUnion mem_V ⟨p, rfl⟩))
    exact ⟨z, mem_forms_of_map (algebraMap E Ω) (by simpa [r, map_scale] using! form),
      fun p ↦ (below.apply _).ge.trans (integral p)⟩
  have size (v : NumberField.Place E) : log (v.abs (r v)) = log (v.abs c) + v.arch * log q := by
    -- The rational `q > 0` has size `q` at an infinite place, and `v.arch = 0` at a finite one.
    have ne : r v ≠ 0 := (radius_below v).ne_zero
    cases v <;> simp_all [r, log_mul, ← Rat.norm_cast_real]
  refine ⟨E, ‹_›, x, r, le_sup_left, rfl, radius_below, ?_⟩
  simp only [size]
  refine ⟨by fun_prop, ?_⟩
  -- By the product formula for `c` the average is `log q`.
  calc _ = log q := by rw [placeAverage_add, placeAverage_log_abs, placeAverage_arch_mul, zero_add]
    _ ≤ h' := (log_le_iff_le_exp q_pos).2 upper.le

end Closed

variable {L : Type} [Field L] [Algebra Ω L] {D : Pointed Ω L n} {t u : L}

/-- Each uniformiser at the centre has a normal form with the same bounds for the radii as `x`. -/
theorem _root_.Curve.Pointed.IsNormalForm.exists_radiiHeightLE_iff [IsAlgClosed Ω]
    [IsFunctionField Ω L] (normal : D.IsNormalForm t x) (hu : D.centre.ord u = 1) :
    ∃ x' : WeierstrassCoord g n → Ω, D.IsNormalForm u x' ∧ ∀ h, RadiiHeightLE x' h ↔
      RadiiHeightLE x h := by
  -- If `u = μ t + ⋯`, then `x` rescaled by `μ⁻¹` is a normal form for `u`.
  obtain ⟨μ, hμ, tangent⟩ := Place.exists_isTangent_smul D.deg_centre normal.ord_eq hu
  refine ⟨_, (normal.scale (inv_ne_zero hμ)).of_isTangent (by rwa [inv_inv]),
    fun h ↦ ⟨fun radii ↦ ?_, (·.scale (inv_ne_zero hμ))⟩⟩
  simpa [scale_scale, hμ] using radii.scale hμ

/-!
### Genus zero

Let `u = 1 / t + ⋯` be a coordinate on the line with its pole at the centre (`IsMonic t 1 u`), and
let `δ` list the differences of its values at the marks.
-/

variable [IsAlgClosed Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω] [IsFunctionField Ω L]
  {x : WeierstrassCoord 0 n → Ω} (normal : D.IsNormalForm t x)
  (hu : D.centre.IsMonic t 1 u) {δ : Fin n × Fin n → Ω}
  (hδ : ∀ p, δ p = (D.marked p.1).value u - (D.marked p.2).value u)
include normal hu hδ

/-- **In genus zero the marks bound the radii.** Let `x` be the normal form of a pointed curve of
genus zero for the uniformiser `t`, and let `δ (i, j) = u (P i) - u (P j)` for the marked points
`P i` and a coordinate `u = 1 / t + ⋯`. Then `x` has radii of degree at most the absolute
logarithmic height of `δ` as a point of projective space (`RadiiHeightLE`). -/
theorem radiiHeightLE_absLogHeight_sub : RadiiHeightLE x (absLogHeight δ) := by
  -- Subtract from `u` its value at a mark `j`. The powers are a form. Its coordinates are zero or
  -- powers of the differences `δ (i, j)`, so the largest of these differences is a radius.
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (by grind [normal.two_le])
  let j := Classical.arbitrary (Fin n)
  let z : WeierstrassCoord 0 n → Ω
    | .coeff _ _ => 0
    | .value k i => δ (i, j) ^ k.1
  obtain ⟨_, form⟩ : ∃ f, D.IsWeierstrassForm t f z :=
    normal.exists_isWeierstrassForm_pow hu ((D.marked j).value u) (fun _ _ ↦ rfl) (by simp [z, hδ])
  have degree : arithmeticPlaces.DegreeLE (fun w ↦ log (⨆ p, w (δ p))) (absLogHeight δ) :=
    (hasDegree_log_iSup fun _ _ ↦ Algebra.IsIntegral.isIntegral _).upper
  refine radiiHeightLE_of_log_le degree fun w _ ↦ ?_
  obtain ⟨l, largest⟩ := Finite.exists_max fun i ↦ w (δ (i, j))
  have le : ∀ p : WeierstrassCoord 0 n, w (z p) ≤ w (δ (l, j)) ^ p.weight
    | .coeff _ _ => (map_zero w).trans_le (by positivity)
    | .value k i => (map_pow w ..).trans_le (pow_le_pow_left₀ (w.nonneg _) (largest i) _)
  have radius : IsRadius x {c | w c ≤ 1} (δ (l, j)) :=
    (isRadius_iff_exists_mem_forms w).2 ⟨z, mem_forms_of_isWeierstrassForm normal form, (le ·)⟩
  exact ⟨_, radius, log_le_log (w.pos radius.ne_zero) (Finite.le_ciSup (w <| δ ·) (l, j))⟩

/-- **In genus zero the radii bound the marks.** Let `x` be the normal form for the uniformiser `t`,
and let `δ (i, j) = u (P i) - u (P j)` for the marked points `P i` and a coordinate
`u = 1 / t + ⋯`. If `x` has radii of degree at most `h` (`RadiiHeightLE`), then the height of `δ` is
at most `h + log 2`: each difference is at most twice a radius, and at most a radius at a prime. -/
theorem RadiiHeightLE.absLogHeight_sub_le (radii : RadiiHeightLE x h) :
    absLogHeight δ ≤ h + log 2 := by
  -- There are two marks, and the values of `u` at them differ.
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by simpa using normal.two_le)
  obtain ⟨i, j, ij⟩ := exists_pair_ne (Fin n)
  have ne : δ ≠ 0 :=
    ne_iff.2 ⟨(i, j), by simpa [hδ, sub_eq_zero] using (D.injective_value hu).ne ij⟩
  obtain ⟨r, radius, degree⟩ := radii
  refine (degree.add (degreeLE_mul_arch _)).absLogHeight_le (fun w hw p ↦ ?_) ne
  show w (δ p) ≤ exp (log (w (r w)) + log 2 * w.arch)
  obtain ⟨z, mem, small⟩ := (isRadius_iff_exists_mem_forms w).1 (radius w hw)
  obtain ⟨f', form⟩ := exists_isWeierstrassForm_of_mem_forms mem normal.exists_form
  -- The member of order one of the form differs from `u` by a function without poles, a constant.
  -- So each difference is one of two coordinates of weight one, of size at most `|r w|`.
  have one : 1 ∈ Set.Ioc 0 (baseOrder 0) := ⟨one_pos, (prime_baseOrder 0).one_le⟩
  have pole := hu.mem_poleOrders
  have monic := form.monic 1 one pole
  have no_pole : ∀ P : Curve.Place Ω L, P.1 (u - f' 1) ≤ 1 := by
    simpa [Divisor.mem_sections] using monic.isMonic_iff_sub_mem.1 hu
  obtain ⟨c, constant : algebraMap Ω L c = u - f' 1⟩ :=
    exists_algebraMap_eq_of_valuation_le_one no_pole
  let value (i) := z (.value ⟨1, one⟩ i)
  have shifted (i) : (D.marked i).value u = c + value i := by
    rw [eq_add_of_sub_eq constant.symm, map_add, Place.value_algebraMap,
      form.value_eq ⟨1, one⟩ _ pole]
  have eq : δ p = value p.1 - value p.2 := by
    rw [hδ, shifted, shifted, add_sub_add_left_eq_sub]
  have value_le (i) : w (value i) ≤ w (r w) := (small ⟨_, zero_le⟩).trans_eq (pow_one _)
  have le : w (value p.1 - value p.2) ≤ exp (log 2 * w.arch) * w (r w) := by
    simpa [exp_mul, exp_log] using w.sub_le_two_pow_arch_mul (value_le _) (value_le _)
  grw [eq, le, exp_add, ← le_exp_log, mul_comm]

end PointedCurve
