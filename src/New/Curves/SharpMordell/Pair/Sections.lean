import Definitions.Curve.FormValue
import Lib.Curve.Pointed.Splitting
import Lib.Curve.Scheme.Pluriform
import Lib.Curve.Weierstrass.Series
import Lib.Mass.Disc
import Lib.Mass.Scheme
import New.Curves.SharpMordell.PointedCurve.RadiusHeight

/-!
# Radii bound the values of differentials on a curve

The sharp Mordell inequality also holds for a height defined by differentials. This file
bounds that height by the radii, which `PointedCurve.HeightBound.Main` bounds in terms of the
conductor. It is used by `Pair.HeightBound`.

Let `C` be a smooth projective curve over a number field `F` with a rational base point `x`, a
uniformiser `t` at `x` and a set `T` of allowed poles, the *marks*. A *radius* at a place is a
number `r` such that `r t` has integral Weierstrass equations and values at the marks, as when
`|a₄| ≤ |r|⁴`, `|a₆| ≤ |r|⁶` for an elliptic curve (`IsRadius`). A differential `φ (dt) ^ m` has
*norm at most one* at an infinite place if its *mass* `∫ |φ (dt) ^ m| ^ (2 / m)` is at most one, and
at a finite place if it is *logarithmic*: at each valuation ring above the place, an integral
multiple of some `(du / u) ^ m`. This imitates, with no choice of a model, the integral sections of
the log canonical sheaf of a semistable model, which `dX / X` generates at a node `X Y = π`. The
predicate `CanonicalLe x T m h` says that `∑ log |φ(x)|_v ≤ h` for each choice of such differentials
with poles in `T`, one at each place `v` of `F`. So `h` bounds an Arakelov degree of the fibre of
`ω(T) ^ m` at `x`, the `m`-th power of the cotangent line.

**Main theorem** (`IsBaseChange.canonicalLe_of_radiiHeightLE`): if `log |r|` is at most `h` on
average (`RadiiHeightLE`), this sum is at most `m [F : ℚ] (h + c)`, where `c` depends on the genus
only. The reason is that `r t` is to first order a coordinate of a unit disc without marks, on which
the differential is regular.
-/

open Function Module NumberField PointedCurve

/-!
### The mass bounds the value at the base point

Here `D` is a complex curve of genus `g` with marks and the base point `D.centre`. In this part `u`
is the given uniformiser and `t = r u` the rescaled one. A *Weierstrass form* for `t` consists of
functions `f k = t ^ (-k) + ⋯` with no other pole. Let `y = f q` be the *base function*, where
`q = baseOrder g` is the least prime above `4 g + 2`. Each `f = f k`, `k < q`, has an equation
`f ^ q + ∑ cᵢⱼ fⁱ yʲ = y ^ k`. The *coordinates* `z : WeierstrassCoord g n → ℂ` are the `cᵢⱼ` and
the values at the marks. Only those of the orders `k ≥ 2 g` (`High g n`) are bounded, since these
orders occur on every curve.

The unit disc about the base point is the region `|y| > 1`, with the coordinate
`y ^ (-1 / q) = t + ⋯`. It is enough that the terms `f ^ q` and `y ^ k` dominate the equations,
which holds if the coordinates are at most `1 / (9 q²)`. Replacing `t` by `N t` divides a coordinate
of weight `w` by `N ^ w`. So the factor `N = 9 q²` turns the bound `1` into `1 / (9 q²)`, and the
constant `discLoss g = 1 + 2 log (9 q²)` covers the loss.

For a place `Q`, the inequality `Q.1 φ ≤ .exp (m * Q.ordForm (diff ℂ u))` says `ord φ ≥ -m ord du`:
the differential `φ (du) ^ m` has no pole at `Q`. It recurs throughout the file.
-/

open AlgebraicGeometry.Scheme (localRing)

namespace Curve.Pointed

variable {L : Type} [Field L] [Algebra ℂ L] [IsFunctionField ℂ L] {g m n : ℕ} {D : Pointed ℂ L n}
  {t u φ : L} {f : ℕ → L} {z : WeierstrassCoord g n → ℂ}

open Weierstrass in
/-- Take functions `f k = t ^ (-k) + ⋯` with no pole off the base point, and their equations over
`y = f q`, `q = baseOrder g` (`IsWeierstrassForm`). For `k ≥ 2 g` let the coefficients of these
equations and the values at the marked points be at most `1 / (9 q²)`. Then the region `|y| > 1`
around the pole of `y` contains no marked point and no zero of `dy`; it plays the part of a unit
disc. -/
theorem IsWeierstrassForm.notMem_range_and_ordForm_diff_nonpos (form : D.IsWeierstrassForm t f z)
    (small : ∀ p : High g n, ‖z p‖ ≤ 1 / (9 * baseOrder g ^ 2 : ℕ)) {P : Place ℂ L}
    (ne : P ≠ D.centre) (large : 1 < ‖P.value (f (baseOrder g))‖) :
    P ∉ Set.range D.marked ∧ P.ordForm (diff ℂ (f (baseOrder g))) ≤ 0 := by
  have q_pos : 0 < baseOrder g := (prime_baseOrder g).pos
  constructor
  · -- The value of `y` at a mark is a coordinate, so it is not large.
    rintro ⟨i, rfl⟩
    refine large.not_ge ?_
    calc ‖(D.marked i).value (f (baseOrder g))‖
      _ = ‖z (spaceValue g 0 i)‖ := congrArg _ (form.value_eq_spaceValue 0 i)
      _ ≤ 1 / (9 * baseOrder g ^ 2 : ℕ) := small _
      _ ≤ 1 := by grw [one_div, Nat.cast_inv_le_one]
  · -- A zero of `dy` gives a critical point of the equation `c` between `y` and `f (q - 1)`.
    by_contra! ramified : 0 < P.ordForm (diff ℂ (f (baseOrder g)))
    let c := z ∘ .coeff (spaceRow g 0)
    have critical : (P.value (f (baseOrder g)), P.value (f (spaceRow g 0))) ∈ criticalPoints c :=
      (form.pair 0).value_mem_criticalPoints ne ramified.ne'
    -- But its coefficients are so small that it has no critical point with `|y| > 1`.
    have sum_le : 9 * ∑ p, ‖c p‖ ≤ 1 :=
      mul_sum_le_one q_pos (Nat.sub_le ..) fun p ↦ small (spaceCoeff 0 p)
    exact notMem_criticalPoints q_pos sum_le large critical

/-- **The mass of a differential bounds its value.** Let `u` be a uniformiser at the base point of
a complex curve with marked points; the vector `η` lists the coefficients of its normalised
equations. Let `r` be a radius (`IsRadius`): some functions `(r u) ^ (-k) + ⋯`, `k ≥ 2 g`, with no
other pole have equations with coefficients, and values at the marked points, of size at most one.
If `ω = φ (du)^m` has poles only at the marked points and `∫ |ω|^(2/m) ≤ 1`, then the value `a`
of `φ` at the base point has `|a| ≤ (|r| exp c) ^ m`, where `c = discLoss g` depends on the genus
only. -/
theorem IsNormalForm.norm_value_le_of_mass_le_one {η : WeierstrassCoord g n → ℂ}
    (normal : D.IsNormalForm u η) {r : ℂ} (radius : IsRadius η {a | ‖a‖ ≤ 1} r)
    (regular : ∀ Q ∉ Set.range D.marked, Q.1 φ ≤ .exp (m * Q.ordForm (diff ℂ u))) (hm : 0 < m)
    (mass_le : mass u m φ ≤ 1) {a} (value : D.centre ∈ fibre ℂ φ a) :
    ‖a‖ ≤ (‖r‖ * Real.exp (discLoss g)) ^ m := by
  -- For `N = 9 q²` the uniformiser `r N u` has a form with coordinates of size at most `1 / N`.
  let N := 9 * baseOrder g ^ 2
  have q_pos : 0 < baseOrder g := (prime_baseOrder g).pos
  have q_le : baseOrder g ≤ N := by grind [baseOrder_lt_sq g]
  obtain ⟨z, mem, small⟩ : IsRadius η {a | ‖a‖ ≤ 1 / N} (r * N) :=
    radius.mul_of_one_le (w := NormedField.toAbsoluteValue ℂ)
      (show 1 ≤ ‖(N : ℂ)‖ from mod_cast q_pos.trans_le q_le) (by simp)
  obtain ⟨f', form⟩ := (scale_mem_forms_iff normal).1 mem
  -- Where the base function `y` of this form is large, there is no marked point, so `ω` has no
  -- pole, and `dy` has no zero. So the mass bounds the value.
  have loss : N * N ≤ Real.exp (discLoss g) := by
    grw [discLoss, ← zero_le_one, zero_add, two_mul, Real.exp_add, Real.exp_log (by positivity)]
  calc ‖a‖ ≤ ‖r * N * baseOrder g‖ ^ m :=
        form.monic_base.norm_value_le_of_mass_le_one q_pos hm value (mass_le := mass_le)
          fun P ne large ↦
            (form.notMem_range_and_ordForm_diff_nonpos small ne large).imp_left (regular P)
    _ = (‖r‖ * (N * baseOrder g)) ^ m := by simp [mul_assoc]
    _ ≤ _ := by grw [q_le, loss]

end Curve.Pointed

/-!
### Values and integrality of forms, read on places

The file `Definitions.Curve.FormValue` defines uniformisers (`IsParameter`), differentials
with poles in `T` and a nonzero value at `x` (`IsSection`), and logarithmic differentials
(`IsLogarithmic`). These lemmas restate them in terms of the places of the function field.
-/

namespace SmoothCurve

open AlgebraicGeometry CategoryTheory Curve

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
  {C : SmoothCurve F} {C' : SmoothCurve Ω} {p : C'.X ⟶ C.X} {T : Set C.X} {g m n : ℕ}

open KaehlerDifferential in
/-- At each place take an `m`-fold differential with poles in `T`, of norm at most one and nonzero
at `x`. Then the logarithms of the sizes of the values at `x` have a sum of at most `h`. -/
def CanonicalLe (x : C.Point) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop :=
  ∀ (t : C.field) (s : InfinitePlace F → C.field) (a : InfinitePlace F → F)
    (s' : FinitePlace F → C.field) (a' : FinitePlace F → F), IsParameter x t →
    (∀ v, IsSection x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.mass σ m (s v) t ≤ 1) →
    (∀ v, IsSection x T m t (s' v) (a' v) ∧ IsLogarithmic (s' v • power F m (D F _ t)) v.1) →
    {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

omit [NumberField F] in
/-- The generators of the maximal ideal at a rational point `x` are the functions of order one. -/
theorem isParameter_iff {x : C.Point} {t : C.field} : IsParameter x t ↔ x.place.ord t = 1 := by
  simp only [IsParameter, x.vanishesAt_centre, x.mem_localRing_centre]
  set P := x.place
  -- Both sides of `IsParameter` bound the valuation of `f`. Compare at `t` and at a uniformiser.
  have vanishes_iff (f) : P.1 f < 1 ↔ P.1 f ≤ .exp (-1) :=
    WithZero.lt_exp_iff_le_exp_sub_one (n := 0)
  have dvd_iff (f) : (∃ a, P.1 a ≤ 1 ∧ f = t * a) ↔ P.1 f ≤ P.1 t := by
    simp [P.1.le_iff_exists_mul_eq (b := t), eq_comm, mul_comm]
  simp only [vanishes_iff, dvd_iff]
  refine ⟨fun ht ↦ ?_, fun ht f ↦ by rw [P.valuation_eq_exp_neg_one_of_ord_eq_one ht]⟩
  have size : P.1 t = .exp (-1) :=
    le_antisymm ((ht t).2 le_rfl) (by simpa using ht P.uniformizer)
  exact P.ord_eq_neg_of_valuation_eq_exp size

/-- For a uniformiser `t` at `x`, the differential `φ (dt) ^ m` has its poles in `T` and the nonzero
value `a` at `x` (`IsSection`) if and only if it is regular at the places off `T`, `φ` has the value
`a` at `x` and `a ≠ 0`. -/
theorem isSection_iff {x : C.Point} {t φ : C.field} {a : F} (ht : x.place.ord t = 1) :
    IsSection x T m t φ a ↔ (∀ P, C.point P ∉ T → P.1 φ ≤ .exp (m * P.ordForm (diff F t))) ∧
      x.place ∈ fibre F φ a ∧ a ≠ 0 := by
  rw [IsSection, smul_power_mem_pluriforms_iff (x.place.diff_ne_zero_of_ord_eq_one ht),
    x.vanishesAt_centre, mem_fibre]

omit [NumberField F] in
/-- The differential `φ (dt) ^ m` is logarithmic at `v` if and only if at each valuation ring above
`v` the function `φ` is an integral multiple of the `m`-th power of some logarithmic derivative. -/
theorem isLogarithmic_iff {K : Type} [Field K] [Algebra F K] [IsFunctionField F K] {t φ : K}
    (dt : diff F t ≠ 0) {v : AbsoluteValue F ℝ} :
    IsLogarithmic (φ • power F m (diff F t)) v ↔ ∀ V : ValuationSubring K,
      (∀ a, algebraMap F K a ∈ V ↔ v a ≤ 1) →
        ∃ c ∈ V, ∃ u, c * (u⁻¹ * derivation F t u) ^ m = φ := by
  simp only [IsLogarithmic, eq_comm (a := φ • _), smul_power_eq_smul_power_iff dt,
    formRatio_smul_left, Curve.derivation_apply]

/-!
### One place

From here on `p : C' → C` is the base change to `Ω` (`hp`), the point `x'` lies above `x` (`above`),
and the distinct marks `y i ≠ x'` (`ne`, `distinct`) include the points above `T` (`hT`).
-/

variable (hp : IsBaseChange p) {x : C.Point} {x' : C'.Point} (above : p x'.centre = x.centre)
  {y : Fin n → C'.Point} {ne : ∀ i, y i ≠ x'} {distinct : y.Injective}
  (hT : p ⁻¹' T ⊆ Set.range fun i ↦ (y i).centre)
include hp above hT

namespace IsSection

variable {t φ : C.field} {a : F} (hφ : IsSection x T m t φ a) (ht : x.place.ord t = 1)
include hφ ht

omit [IsAlgClosed Ω] in
/-- Let the differential `φ (dt) ^ m` have its poles in `T`, and let `φ` have the value `a` at `x`.
Pull both back along `p` to the base change `C'`, with the point `x'` above `x` and marks `y i` that
include the points above `T`. Then `φ` has the value `a` at `x'`, and the differential has no pole
off the `y i`. -/
theorem mem_fibre_and_regular_fieldMap : x'.place ∈ fibre Ω (hp.fieldMap φ) (algebraMap F Ω a) ∧
    ∀ Q ∉ Set.range fun i ↦ (y i).place,
      Q.1 (hp.fieldMap φ) ≤ .exp (m * Q.ordForm (diff Ω (hp.fieldMap t))) := by
  obtain ⟨regular, value, -⟩ := (isSection_iff ht).1 hφ
  refine ⟨(hp.isExtension above).mem_fibre value, fun Q unmarked ↦ ?_⟩
  -- The image of `Q` is off `T`. Its local ring contains that of a place `P` where the form is
  -- regular.
  have off : p (C'.point Q) ∉ T := fun mem ↦ unmarked (point_mem_range_centre_iff.1 (hT mem))
  obtain ⟨P, le, at_P⟩ : ∃ P : Place F C.field, (∀ f ∈ P.ring, f ∈ localRing (p (C'.point Q))) ∧
      P.1 φ ≤ .exp (m * P.ordForm (diff F t)) := by
    obtain eq | ⟨P, eq⟩ := eq_genericPoint_or_exists_point_eq (p (C'.point Q))
    · -- At the generic point all functions are regular; take the place of `x`.
      exact ⟨x.place, by simp [eq, localRing_genericPoint],
        by simpa [x.place.ordForm_diff_of_ord_eq_one ht] using fibre.valuation_le_one value⟩
    · exact ⟨P, by simp [← eq], regular P (eq ▸ off)⟩
  -- So the ring of `Q` contains that of `P`, and regular forms pull back to constant extensions.
  simp only [← hp.fieldMap_mem_localRing_iff, mem_localRing_point] at le
  exact hp.isConstantExtension.valuation_map_le
    (x.place.transcendental_of_ord_ne_zero (by omega)) le at_P

-- The coordinates `η` of the normal form for `t` name the curve in `IsRadius`.
variable {r : Ω} {η : WeierstrassCoord g n → Ω}
  (normal : (x'.pointed ne distinct).IsNormalForm (hp.fieldMap t) η)
include normal

/-- **The bound at a finite place.** Let `w` be a place of `Ω` above the prime `l`, and let `r` be a
radius for the unit ball of `w` and the uniformiser `t`. If above `l` the differential `φ (dt) ^ m`
is an integral multiple of some `(du / u) ^ m`, then its value `a / r ^ m` on the tangent vector
dual to `r t` is at most one at `w`. -/
theorem apply_le_of_isLogarithmic {w : AbsoluteValue Ω ℝ} {l}
    (below : w.LiesOver (Place.finite l).abs) (radius : IsRadius η {c | w c ≤ 1} r)
    (logarithmic : IsLogarithmic (φ • power F m (diff F t)) (FinitePlace.mk l).1) :
    w (algebraMap F Ω a) ≤ w r ^ m := by
  -- The valuation ring `W` of `w` lies above `l`.
  let W := w.valuationSubring below.isNonarchimedean
  have hW (c : F) : algebraMap F Ω c ∈ W ↔ FinitePlace.mk l c ≤ 1 := by
    rw [FinitePlace.apply_le_one_iff_valuation_le_one, FinitePlace.maximalIdeal_mk]
    exact below.apply_le_one_iff_valuation_le_one
  -- At the Gauss point `V` of the disc of `r t` the differential is `c (du / u) ^ m`, `c` integral.
  obtain ⟨_, ⟨V, P⟩, disc⟩ := (isRadius_iff_exists_isTangentDisc (O := W) normal).1 radius
  set π := hp.fieldMap
  have ht' : x'.place.ord (π t) = 1 := normal.ord_eq
  have dt := x.place.diff_ne_zero_of_ord_eq_one ht
  have dt' := x'.place.diff_ne_zero_of_ord_eq_one ht'
  obtain ⟨c, hc : π c ∈ V.ring, u, multiple : c * (u⁻¹ * derivation F t u) ^ m = φ⟩ :=
    (isLogarithmic_iff dt).1 logarithmic (V.ring.comap π) fun c ↦
      .trans (by simp [π, hp.fieldMap_algebraMap, V.algebraMap_mem_iff]) (hW c)
  have du : diff Ω (π u) = π (derivation F t u) • diff Ω (π t) := by
    rw [← derivation_smul_diff dt', hp.isConstantExtension.derivation_map dt]
  have norm_le : V.norm (π φ) * V.formNorm (diff Ω (π t)) ^ m ≤ 1 :=
    calc _ = V.norm (π c) * V.formNorm ((π u)⁻¹ • diff Ω (π u)) ^ m := by
          simp [← multiple, du, V.formNorm_smul, mul_pow, mul_assoc]
      _ ≤ 1 := by grw [V.norm_le_one_iff.2 hc, V.formNorm_inv_smul_diff_le_one, one_pow, mul_one]
  -- It has no pole on the disc, so its value at the base point is integral in the parameter `r t`.
  obtain ⟨value, regular⟩ := hφ.mem_fibre_and_regular_fieldMap hp above hT ht
  obtain ⟨b, integral : w b ≤ 1, eq : x'.place.value (π φ) = r ^ m * b⟩ :=
    disc.exists_value_eq_pow_mul regular norm_le
  grw [← fibre.value_eq value, eq, map_mul, map_pow, integral, mul_one]

omit [IsAlgClosed Ω] in
/-- **The bound at an infinite place.** Let `r` be a radius for the unit ball of `σ : Ω → ℂ` and the
uniformiser `t`. If `m > 0` and `∫ |φ (dt) ^ m| ^ (2 / m) ≤ 1` on the complex points above `σ`, then
the value `a / r ^ m` of the differential on the tangent vector dual to `r t` is at most `exp (m c)`
under `σ`, where `c = discLoss g` depends on the genus only. -/
theorem norm_le_of_mass_le_one {σ : Ω →+* ℂ} (radius : IsRadius η {c | ‖σ c‖ ≤ 1} r) (hm : 0 < m)
    (mass_le : C.mass (σ.comp (algebraMap F Ω)) m φ t ≤ 1) :
    ‖σ (algebraMap F Ω a)‖ ≤ (‖σ r‖ * Real.exp (discLoss g)) ^ m := by
  -- Reduce to a complex curve by the base change `q : C'' → C'` along `σ`. Each point `w` of
  -- `C'` lifts to a point `up w`. Let `D` be the complex curve `C''` with the lifted marks.
  algebraize [σ, σ.comp (algebraMap F Ω)]
  have := σ.charZero
  obtain ⟨C'', q, hq⟩ := C'.exists_isBaseChange ℂ
  obtain ⟨up, below, injective, preimage⟩ := hq.exists_point_above
  let D := (up x').pointed (fun i ↦ injective.ne (ne i)) (injective.comp distinct)
  have pullback : (x'.pointed ne distinct).IsExtension D σ hq.fieldMap :=
    ⟨hq.isExtension (below x'), fun i ↦ hq.isExtension (below (y i))⟩
  -- It is a base change of `C`, and its marks include the points above `T`.
  set π := (hq.comp hp).fieldMap
  have centre : (q ≫ p) (up x').centre = x.centre := by simp [below, above]
  have marks : (q ≫ p) ⁻¹' T ⊆ Set.range fun i ↦ (up (y i)).centre :=
    (Set.preimage_mono hT).trans (preimage y).le
  -- The normal form, the differential and its mass pass to `D`.
  have normal' : D.IsNormalForm (π t) (σ ∘ η) :=
    hq.fieldMap_comp hp t ▸ pullback.isNormalForm normal
  obtain ⟨value : D.centre ∈ fibre ℂ (π φ) (σ (algebraMap F Ω a)), regular⟩ :=
    hφ.mem_fibre_and_regular_fieldMap (hq.comp hp) centre marks ht
  replace mass_le : Curve.mass (π t) m (π φ) ≤ 1 := by rwa [← (hq.comp hp).mass_eq]
  exact normal'.norm_value_le_of_mass_le_one radius.map regular hm mass_le value

end IsSection

/-! ### All places -/

open AbsoluteValue in
/-- **Radii bound differentials**: if `log |r|` is at most `h` on average over the places, then
`∑ log |φ(x)|_v ≤ m [F : ℚ] (h + c)` for differentials of norm at most one (`CanonicalLe`), where
`c = discLoss g` depends on the genus only.

Let `p : C' → C` be the base change to the algebraic closure `Ω`, with the point `x'` above `x` and
marks `y i ≠ x'` that include the points above `T`. Let `ξ` be the coordinates of a normal
Weierstrass form of `C'` for a uniformiser `u`. A radius at a place is a number `r` such that the
equations for `r u` can be made integral, and `RadiiHeightLE ξ h` is the bound on the average. The
sum is over the places `v` of `F`, for any uniformiser `t` at `x` and differentials `φ (dt) ^ m` on
`C`, one for each `v`, with poles in `T` and nonzero values `φ(x)`, almost all of size one. They
have mass at most one at infinity and are logarithmic at the primes. -/
theorem IsBaseChange.canonicalLe_of_radiiHeightLE [Algebra.IsAlgebraic F Ω] {u}
    {ξ : WeierstrassCoord g n → Ω}
    (normal : (x'.pointed ne distinct).IsNormalForm u ξ) {h : ℝ} (radii : RadiiHeightLE ξ h)
    (hm : 0 < m) :
    CanonicalLe x T m (m * finrank ℚ F * (h + discLoss g)) := by
  -- Let `c v` be the value of the differential at the place `v`, and `r w` the radii for `t`.
  intro t s a s' b ht ha hb finite
  rw [isParameter_iff] at ht
  have : CharZero Ω := Algebra.charZero_of_charZero F Ω
  have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ F Ω
  have value_ne {φ b} (hφ : IsSection x T m t φ b) : b ≠ 0 := hφ.2.2
  let c : NumberField.Place F → Fˣ
    | .infinite v => .mk0 _ (value_ne (ha v).1)
    | .finite v => .mk0 _ (value_ne (hb (.mk v)).1)
  obtain ⟨η, normal_η, radii_iff : ∀ h, RadiiHeightLE η h ↔ RadiiHeightLE ξ h⟩ :=
    normal.exists_radiiHeightLE_iff ((hp.isExtension above).ord_map.trans ht)
  obtain ⟨r, radius, degree⟩ := (radii_iff h).2 radii
  -- At a place `w` above `v` the value is at most `|r w| ^ m`, up to a constant at infinity.
  have centre_le (v) (w : AbsoluteValue Ω ℝ) (hw : w.IsPlace) (below : w.LiesOver v.abs) :
      w (algebraMap F Ω (c v)) ≤ (w (r w) * Real.exp (discLoss g * w.arch)) ^ m := by
    replace radius : IsRadius η {a | w a ≤ 1} (r w) := radius w hw
    obtain ⟨σ, rfl, rfl⟩ | ⟨l, rfl⟩ := hw.exists_eq_place_or_finite below
    · obtain ⟨isSection, mass_le⟩ := ha (.mk (σ.comp (algebraMap F Ω)))
      rw [AbsoluteValue.arch_place, Nat.cast_one, mul_one]
      exact isSection.norm_le_of_mass_le_one hp above hT ht normal_η radius hm (mass_le _ rfl)
    · obtain ⟨isSection, logarithmic⟩ := hb (.mk l)
      simpa [below.arch_eq] using!
        isSection.apply_le_of_isLogarithmic hp above hT ht normal_η below radius logarithmic
  -- So `e = log |c|` lies below a function `ψ` of degree at most `m (h + discLoss g)`.
  let e (v : NumberField.Place F) := Real.log (v.abs (c v))
  let ψ (w : AbsoluteValue Ω ℝ) := m * (Real.log (w (r w)) + discLoss g * w.arch)
  have support : HasFiniteSupport e :=
    (FinitePlace.hasFiniteSupport_log_abs_iff (by simp)).2 (by simpa [c] using finite)
  have e_le (v) (w : AbsoluteValue Ω ℝ) (hw : w.IsPlace) (below : w.LiesOver v.abs) :
      e v ≤ ψ w := by
    simpa [ψ, Real.log_mul, below.apply, (radius w hw).ne_zero] using
      Real.log_le_log (by simp) (centre_le v w hw below)
  have upper : arithmeticPlaces.DegreeLE ψ (m * (h + discLoss g)) :=
    (degree.add (degreeLE_mul_arch _)).const_mul m
  -- As `e ≤ ψ`, the degree of `ψ` is also at least the average of `e`.
  have average : placeAverage e ≤ m * (h + discLoss g) :=
    (degreeGE_placeAverage e_le).le upper
  calc _ = finrank ℚ F * placeAverage e := by
        simp [e, FinitePlace.finrank_mul_placeAverage_log_abs support, c]
    _ ≤ m * finrank ℚ F * (h + discLoss g) := by grw [average, mul_left_comm, mul_assoc]

end SmoothCurve

