import Lib.Curve.Weierstrass.Series
import New.Curves.SharpMordell.PointedCurve.RadiusHeight
import Lib.Curve.Pointed.Expansion
import Lib.NumberField.Place.Limit

/-!
# The height defined by discs, compared with radii

The sharp Mordell inequality is stated with discs but proved with radii; this file
compares the two for `g > 0`. Let `A ⊆ F⸨X⸩` be the ring of the functions regular off a rational
point of a curve over a number field `F`, `χ i` the evaluations at the marks, and `x` the normal
form (`HasNormalForm`; forms, `scale` and `High` are in the glossary in `PointedCurve.Defs`).

* A *disc* of scale `μ` at a place is an expansion in a parameter `X / μ + ⋯` in which monic
  functions of the pole orders `2 g, …, 4 g` have coefficients and values at the marks at most one
  (`IsDivisorDisc`). The height is the infimum, over all choices of discs, of the sum of `-log |μ|`
  over the places of an extension `E / F`,
  divided by `[E : F]` (`DivisorHeightLe`, where the marks are the zeros of an ideal).
* A *radius* is an `r` such that for the parameter `r X` some Weierstrass form has coordinates at
  most one in the pole orders `k ≥ 2 g`: the values of its functions `f k` at the marks and the
  coefficients of their equations over the base function. It imitates `|a₄| ≤ |r|⁴`, `|a₆| ≤ |r|⁶`,
  with the disc `|X| < 1 / |r|`. So `r` corresponds to `1 / μ`. `RadiiHeightLE x h` says that for
  some radii the average of `log |r|` over the places, its *degree*, is at most `h`.

**Results.** `RadiiHeightLE x h` gives `DivisorHeightLe g I ([F : ℚ] (h + discLoss g))`, since power
series that solve the equations give discs (`HasNormalForm.divisorHeightLe`). Conversely
`DivisorHeightLe g I ([F : ℚ] h)` gives `RadiiHeightLE x (h + c)`, with `c` independent of the curve
and of `F`, by a compactness argument over all places (`exists_forall_radiiHeightLE`).
-/

open DiscHeight Curve Function LaurentSeries Module NumberField
  PointedCurve Weierstrass
open scoped LaurentSeries

noncomputable section

namespace SharpMordell

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
  {A : Subalgebra F F⸨X⸩} {g n : ℕ} {h : ℝ}
  {χ : Fin n → A →ₐ[F] Ω} {x : WeierstrassCoord g n → Ω}

section Height

variable {I : Ideal A}

/-- **The height as an average over places.** The height measures the tangent vector `d/dX` against
discs. The curve with the divisor `I` has height at most `[F : ℚ] h` (`DivisorHeightLe`) if and only
if some number field `E` holds all zeros `ψ i` of `I` (in this file `ψ` is a list of marks, not the
cotangent line) and numbers `r w` for its places `w`, almost all of absolute value one, such that:
* in some parameter `r w X + ⋯` there are functions of the pole orders `2 g, …, 4 g`, with leading
  coefficient one, whose coefficients and values at the `ψ i` have absolute value at most one; to
  first order this is the disc `|X| < 1 / |r w|`;
* the average of `log |r w|` is at most `h`. Here the absolute values extend those of `ℚ`, and the
  average is weighted by the local degrees (`placeAverage`). -/
theorem divisorHeightLe_iff [NumberField F] [Module.Finite F (A ⧸ I)] :
    DivisorHeightLe g I (finrank ℚ F * h) ↔
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
        (ψ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E) (r : NumberField.Place E → E), AreZeros I ψ ∧
        (∀ w, ∃ ι, IsDivisorDisc g ψ w.abs ι (r w)⁻¹) ∧
        (HasFiniteSupport fun w : NumberField.Place E ↦ Real.log (w.abs (r w))) ∧
        placeAverage (fun w ↦ Real.log (w.abs (r w))) ≤ h := by
  refine exists₄_congr fun E _ _ _ ↦ exists_congr fun ψ ↦ ?_
  -- The two normalisations of a finite place have the same unit ball, hence the same discs.
  have same_discs (v : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
      IsDivisorDisc g ψ v.1 ι μ ↔ IsDivisorDisc g ψ (Place.finite v.maximalIdeal).abs ι μ := by
    simp only [IsDivisorDisc, Place.abs_finite_le_one_iff, ← v.apply_le_one_iff_valuation_le_one]
    rfl
  -- Multiplied by the degree, the average `x` over the places is the sum in the definition.
  have scaled (x : ℝ) : x ≤ h ↔ finrank ℚ E * x ≤ finrank F E * (finrank ℚ F * h) := by
    rw [← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E), finrank_mul_finrank,
      mul_le_mul_iff_right₀ (mod_cast finrank_pos)]
  -- If there are discs of the scales `(r w)⁻¹`, then the two bounds for the scales agree.
  have same_bound {r : NumberField.Place E → E}
      (disc : ∀ w, ∃ ι, IsDivisorDisc g ψ w.abs ι (r w)⁻¹) :
      {v : FinitePlace E | v (r (.finite v.maximalIdeal))⁻¹ ≠ 1}.Finite ∧
        -(∑ v : InfinitePlace E, v.mult * Real.log (v (r (.infinite v))⁻¹) +
          ∑ᶠ v : FinitePlace E, Real.log (v (r (.finite v.maximalIdeal))⁻¹)) ≤
          finrank F E * (finrank ℚ F * h) ↔
      (HasFiniteSupport fun w : NumberField.Place E ↦ Real.log (w.abs (r w))) ∧
        placeAverage (fun w ↦ Real.log (w.abs (r w))) ≤ h := by
    have ne (w) : r w ≠ 0 := by simpa using (disc w).choose_spec.1
    simp only [map_inv₀, inv_ne_one, ← FinitePlace.hasFiniteSupport_log_abs_iff ne]
    refine and_congr_right fun support ↦ ?_
    rw [scaled, FinitePlace.finrank_mul_placeAverage_log_abs support]
    simp [finsum_neg_distrib, add_comm]
  simp only [same_discs]
  constructor
  · -- Glue the scales at the infinite and at the finite places.
    rintro ⟨μ, ν, injective, vanish, infinite, finite, bound⟩
    let r : NumberField.Place E → E
      | .infinite v => (μ v)⁻¹
      | .finite v => (ν (.mk v))⁻¹
    have disc : ∀ w, ∃ ι, IsDivisorDisc g ψ w.abs ι (r w)⁻¹
      | .infinite v => by simpa [r] using! infinite v
      | .finite v => by simpa [r, FinitePlace.maximalIdeal_mk] using finite (.mk v)
    exact ⟨r, ⟨‹_›, rfl, injective, vanish⟩, disc, (same_bound disc).1 (by simpa [r] using bound)⟩
  · rintro ⟨r, zeros, disc, bound⟩
    exact ⟨_, _, zeros.injective, zeros.vanish, fun v ↦ disc (.infinite v), fun v ↦ disc _,
      (same_bound disc).2 bound⟩

end Height

/-!
### Expansions of the ring in another parameter

The ring `A` sits in the function field `L` of a curve `D` over `Ω` (`IsRingOf`). The maps are:
* `e : A → L`, which sends a series to the function with this expansion;
* `ι : L → Ω⸨X⸩`, the expansion along the uniformiser `t`, so that `ι (e a) = a`;
* `κ : L → Ω⸨X⸩`, the expansion in another parameter, which gives a disc;
* `κ' : A → E⸨X⸩`, the restriction of `κ` to `A`, with coefficients in a subfield of `Ω`.
-/

namespace IsRingOf

variable {L : Type} [Field L] [Algebra Ω L] {D : Pointed Ω L n} {t : L} {ι κ : L →ₐ[Ω] Ω⸨X⸩}
  {e : A →+* L} (ring : IsRingOf χ D t ι e)
include ring

/-- **An expansion restricts to a substitution**, the converse of `exists_isExpansionAlong`. Let `κ`
be an expansion in a parameter `r t + ⋯`, in which the functions `e a` have their Laurent
coefficients in a subfield `M` of `Ω`. Then `κ` restricts to a map from `A` to the series over `M`
that acts on orders and leading coefficients like `X ↦ X / r + ⋯` (`IsSubstitution`). -/
theorem exists_isSubstitution [IsFunctionField Ω L] {M : IntermediateField F Ω} {r : M}
    (along : D.centre.IsExpansionAlong (algebraMap M Ω r • t) κ)
    (mem : ∀ a m, (κ (e a)).coeff m ∈ M) :
    ∃ κ' : A →ₐ[F] M⸨X⸩, IsSubstitution κ' r⁻¹ ∧ ∀ a, κ (e a) = mapRingHom M.val (κ' a) := by
  -- The series `κ (e a)` come from series `κ' a` over `M`.
  let ε := M.val
  have injective := (ε : M →+* Ω).injective
  obtain ⟨κ', series⟩ : ∃ κ' : A →+* M⸨X⸩, ∀ a, mapRingHom ε (κ' a) = κ (e a) :=
    RingHom.exists_comp_eq_of_forall_mem_range (mapRingHom_injective injective)
      (κ.toRingHom.comp e) fun a ↦ exists_mapRingHom_eq fun m ↦ ⟨⟨_, mem a m⟩, rfl⟩
  have linear (c) : κ' (algebraMap F A c) = algebraMap F _ c :=
    mapRingHom_injective injective <| by
      rw [series, ring.algebraMap_eq, κ.commutes, IsScalarTower.algebraMap_apply F M M⸨X⸩,
        mapRingHom_algebraMap]
      rfl
  refine ⟨⟨κ', linear⟩, fun a ↦ ?_, fun a ↦ (series a).symm⟩
  -- Both `κ' a` and `a` have the order of the function `e a`. Compare their coefficients there.
  have order_eq := calc (κ' a).order
    _ = D.centre.ord (e a) := by rw [← along.order_map, ← series, order_mapRingHom injective]
    _ = a.1.order := by
      rw [← ring.order_map, ring.series, order_mapRingHom (algebraMap F Ω).injective]
  have start : StartsWith (κ (e a)) a.1.order
      ((ε r)⁻¹ ^ a.1.order * algebraMap F Ω (a.1.coeff a.1.order)) :=
    ring.startsWith_smul along (ring.series a ▸ (startsWith_order a.1).map _)
  exact ⟨order_eq, injective <| by
    simpa [HahnSeries.leadingCoeff_eq, order_eq, ← series] using start.coeff_eq⟩

/-- Suppose that the series `κ' a` of the members of `A` and their values `ψ i a` at the marks lie
in a field `E` that `ε` embeds in `Ω`. Then `y = ∑ c a • e a`, with `c a ∈ E`, is regular off the
base point, has the series `∑ c a • κ' a` and has the values `∑ c a * ψ i a`. -/
theorem expansion_sum_and_value_sum {ε : E →ₐ[F] Ω} {κ' : A → E⸨X⸩}
    (series : ∀ a, κ (e a) = mapRingHom ε (κ' a)) {ψ : Fin n → A →ₐ[F] E}
    (hψ : ∀ i, ε.comp (ψ i) = χ i) (c : A →₀ E) {y} (hy : (c.sum fun a r ↦ ε r • e a) = y) :
    y ∈ D.centre.affineRing ∧ κ y = mapRingHom ε (c.sum fun a r ↦ r • κ' a) ∧
      ∀ i, (D.marked i).value y = ε (c.sum fun a r ↦ r * ψ i a) := by
  subst hy
  refine ⟨sum_mem fun a _ ↦ Subalgebra.smul_mem _ (ring.regular a) _, ?_, fun i ↦ ?_⟩
  · simp [Finsupp.sum, smul_eq_algebraMap_mul, Algebra.smul_def, series, mapRingHom_algebraMap]
  · simp [Finsupp.sum, ring.value, ← hψ]

end IsRingOf

/-! ### From radii to discs -/

variable [IsAlgClosed Ω]

/-- **A Weierstrass form with coordinates near zero gives a disc.** Let the curve have its normal
form `y` over the number field `M`. Let `q = baseOrder g` be the pole order of the base function of
the equations, and `N = 9 q²`. Suppose that for the parameter `r X` the curve has some other
Weierstrass form over `M` whose coordinates in the pole orders from `2 g` on have absolute value at
most `min (|N|, 1 / |N|)` at the place `w` (`IsRadius`). This bound, which is `1` at the primes that
do not divide `N`, makes the equations solvable in series with coefficients at most one. Then there
is a disc of scale `1 / r` (`IsDivisorDisc`): in some parameter `r X + ⋯` there are monic functions
of the pole orders `2 g, …, 4 g` whose coefficients and values at the marked points have absolute
value at most one at `w`. -/
theorem HasNormalForm.exists_isDivisorDisc {M : IntermediateField F Ω} [NumberField M]
    {ψ : Fin n → A →ₐ[F] M} {y : WeierstrassCoord g n → M}
    (point : HasNormalForm (fun i ↦ M.val.comp (ψ i)) (algebraMap M Ω ∘ y)) (hg : 0 < g)
    {w : NumberField.Place M} {r : M}
    (radius :
      IsRadius y {a | w.abs a ≤ 1 / Real.exp |Real.log (w.abs (9 * baseOrder g ^ 2 : ℕ))|} r) :
    ∃ κ, IsDivisorDisc g ψ w.abs κ r⁻¹ := by
  -- Let `κ` expand the form `f` in the parameter that makes its base function a monomial. Then
  -- `κ (f k)` is the series that solves the `k`-th equation, and small equations have roots with
  -- coefficients at most one (`abs_coeff_root_le_one`). The longer part shows that `κ` descends to
  -- `M`, by comparison with the expansion `ι` in `t` that identifies `A` with the functions `e a`.
  obtain ⟨⟨L, D, t, normal⟩, ι, e, ring⟩ := point
  have hr := radius.ne_zero
  obtain ⟨z, hz, small⟩ := radius
  have := Algebra.charZero_of_charZero M Ω
  let ε := algebraMap M Ω
  -- As the curve has the normal form `y` for `t`, it has the form `z` for `r t`.
  obtain ⟨f, form⟩ : ∃ f, D.IsWeierstrassForm (ε r • t) f (ε ∘ z) := by
    rw [← scale_mem_forms_iff normal, ← map_scale]
    exact map_mem_forms ε hz
  obtain ⟨κ, along : D.centre.IsExpansionAlong (ε r • t) κ,
      base : κ (f (baseOrder g)) = .single (-baseOrder g : ℤ) 1⟩ :=
    (form.pair 0).exists_isExpansionAlong_single form.isUnit_baseOrder
  -- The `k`-th equation has coefficients in `M`, so its root `κ (f k)` is a series `s` over `M`.
  have unit : IsUnit (baseOrder g : M) := (Nat.cast_ne_zero.2 (prime_baseOrder g).ne_zero).isUnit
  have descent (k : equationOrders g) (pole : k.1 ∈ D.centre.poleOrders) :
      ∃ s, StartsWith s (-k) 1 ∧ IsRoot (z ∘ .coeff k) (.single (-baseOrder g : ℤ) 1) s ∧
        mapRingHom ε s = κ (f k) := by
    obtain ⟨-, monic, solves : IsRoot _ (κ (f (baseOrder g))) (κ (f k))⟩ :=
      (form.pairAt k pole).series along
    rw [base] at solves
    exact solves.exists_mapRingHom_eq monic form.isUnit_baseOrder fun _ ↦ (unit.pow 2).dvd
  -- So `f k` is a function over `M` for `κ`: regular off the centre, with its coefficients and its
  -- values at the marks, which are coordinates, in `M`.
  have over_κ (k) (row : k ∈ equationOrders g) (pole : k ∈ D.centre.poleOrders) :
      f k ∈ D.functionsOver M κ := by
    obtain ⟨s, -, -, series⟩ := descent ⟨k, row⟩ pole
    refine ⟨(form.pairAt ⟨k, row⟩ pole).isMonic_snd.regular, fun m ↦ ?_, fun i ↦ ?_⟩
    · simp [← series, ε]
    · simp [form.value_eq ⟨k, row.1, row.2.le⟩ i pole, ε]
  -- The form `r ^ k f k` for `t` has coordinates in `M`. So its members lie in `A ⊗ M`, the ring of
  -- the functions over `M` for `ι`, and generate it. Hence `κ` embeds `A` in `M⸨X⸩`.
  have values (i a) : M.val.comp (ψ i) a ∈ M := (ψ i a).2
  have A_over_ι : ∀ a, e a ∈ D.functionsOver M ι := ring.mem_functionsOver values
  have scaled : D.IsWeierstrassForm t (fun k : ℕ ↦ r ^ k • f k) (ε ∘ scale r z) := by
    have ne : ε r ≠ 0 := by simpa
    have rescaled : D.IsWeierstrassForm ((ε r)⁻¹ • ε r • t) (fun k : ℕ ↦ ε r ^ k • f k)
        (scale (ε r) (ε ∘ z)) := form.scale ne
    rw [inv_smul_smul₀ ne, ← map_scale] at rescaled
    simpa only [← map_pow, ε, algebraMap_smul] using rescaled
  have over_ι (k) (row : k ∈ equationOrders g) :
      k ∈ D.centre.poleOrders → r ^ k • f k ∈ D.functionsOver M ι :=
    scaled.mem_functionsOver ring.toIsExpansionAlong (ring.exists_isMonic_mem A_over_ι)
      (rat_mem := by simp) (mem := by simp [ε]) ⟨row.1, row.2.le⟩
  have le : D.functionsOver M ι ≤ D.functionsOver M κ :=
    scaled.functionsOver_le ring.toIsExpansionAlong fun k row pole ↦
      ⟨over_ι k row pole, Subalgebra.smul_mem _ (over_κ k row pole) _⟩
  have coeff_mem (a) : ∀ m, (κ (e a)).coeff m ∈ M := (le (A_over_ι a)).2.1
  obtain ⟨κ', subst : IsSubstitution κ' r⁻¹, hκ' : ∀ a, κ (e a) = mapRingHom M.val (κ' a)⟩ :=
    ring.exists_isSubstitution along coeff_mem
  -- It remains to find the function of each pole order `2 g ≤ k ≤ 4 g` in the disc `κ'`.
  refine ⟨κ', inv_ne_zero hr, subst, fun k hk ↦ ?_⟩
  -- The member `f k` is a combination `c` of members of `A`. Its series is the root `s` of its
  -- equation, and its values at the marks are coordinates.
  have row : k ∈ equationOrders g := by grind [lt_baseOrder g]
  have pole : k ∈ D.centre.poleOrders := form.mem_poleOrders hk.1
  let order : Set.Ioc 0 (baseOrder g) := ⟨k, row.1, row.2.le⟩
  obtain ⟨s, monic, solves, series : mapRingHom ε s = κ (f k)⟩ := descent ⟨k, row⟩ pole
  have mem_span : r ^ k • f k ∈ Submodule.span M (Set.range e) :=
    (ring.span_range_eq values).ge (over_ι k row pole)
  obtain ⟨c, hc⟩ : ∃ c : A →₀ M, (c.sum fun a r ↦ r • e a) = f k :=
    Finsupp.mem_span_range_iff_exists_finsupp.1
      ((Submodule.smul_mem_iff _ (pow_ne_zero k hr)).1 mem_span)
  obtain ⟨-, series_eq : κ (f k) = mapRingHom ε (c.sum fun a r ↦ r • κ' a),
      value_eq : ∀ i, (D.marked i).value (f k) = ε (c.sum fun a r ↦ r * ψ i a)⟩ :=
    ring.expansion_sum_and_value_sum hκ' (fun _ ↦ rfl) c hc
  have s_eq : s = c.sum fun a r ↦ r • κ' a :=
    mapRingHom_injective ε.injective (series.trans series_eq)
  have z_eq (i) : (c.sum fun a r ↦ r * ψ i a) = z (.value order i) :=
    ε.injective ((value_eq i).symm.trans (form.value_eq order i pole))
  -- As the coordinates are small, the coefficients of `s` and the values at the marks are at most
  -- one.
  have coeff_le : ∀ m, w.abs (s.coeff m) ≤ 1 :=
    abs_coeff_root_le_one (prime_baseOrder g).pos row.2.le monic solves
      fun p ↦ small ⟨.coeff ⟨k, row⟩ p, hk.1⟩
  have value_le (i) : w.abs (c.sum fun a r ↦ r * ψ i a) ≤ 1 := by
    calc _ = w.abs (z (.value order i)) := by rw [z_eq]
      _ ≤ 1 / Real.exp |_| := small ⟨.value order i, hk.1⟩
      _ ≤ 1 := div_le_self zero_le_one (Real.one_le_exp (abs_nonneg _))
  obtain ⟨order_eq, leading⟩ := (startsWith_iff_order_eq one_ne_zero).1 monic
  exact ⟨c, s, s_eq, order_eq, leading, coeff_le, value_le⟩

variable [NumberField F]

section Algebraic

variable [Algebra.IsAlgebraic F Ω]

/-- **The radii bound the height.** Let the curve, of genus `g > 0`, be marked at all zeros of the
ideal `I`. Suppose that at each place the uniformiser, multiplied by a suitable number (the radius),
has a Weierstrass form with coordinates of absolute value at most one in the pole orders from `2 g`
on, and that the logarithms of the radii have degree at most `h`. Then the height `DivisorHeightLe`
of the curve with the divisor `I` is at most `[F : ℚ] (h + discLoss g)`. The constant `discLoss g`,
which depends only on the genus, is the loss in passing from equations to series. The converse is
`exists_forall_radiiHeightLE`. -/
theorem HasNormalForm.divisorHeightLe (point : HasNormalForm χ x) (hg : 0 < g) {I : Ideal A}
    (zeros : AreZeros I χ) (radii : RadiiHeightLE x h) :
    DivisorHeightLe g I (finrank ℚ F * (h + discLoss g)) := by
  -- The values at the marks lie in a finite extension `M` of `F`. Take a field `E ⊇ M` with
  -- integral forms at all places. The zeros `ψ i` have values in `E`.
  obtain rfl := zeros.finrank_eq
  obtain ⟨M, _, -, values⟩ := zeros.exists_finrank_le_pow
  obtain ⟨E, _, y, r, le, rfl, radius, support, average⟩ :=
    radii.exists_intermediateField (lt_add_one h) M
  let ψ (i) : A →ₐ[F] E := (χ i).codRestrict E.toSubalgebra fun a ↦ le (values i a)
  have zeros_ψ : AreZeros I ψ := (areZeros_comp_iff E.val).1 zeros
  -- Multiply the radii by numbers of the size `max (|N|, 1 / |N|)`. The logarithm of this size is
  -- `2 log N` on average.
  let N := 9 * baseOrder g ^ 2
  choose r' near_zero log_eq using fun w ↦ (radius w).exists_isRadius_div N
  have support' : HasFiniteSupport fun w : NumberField.Place E ↦ Real.log (w.abs (r' w)) := by
    simp only [log_eq]
    fun_prop
  have average' : placeAverage (fun w ↦ Real.log (w.abs (r' w))) ≤ h + discLoss g := by
    simp only [log_eq]
    grw [placeAverage_add, average, Place.placeAverage_abs_log_abs_natCast, add_assoc, discLoss]
  -- The forms of the new radii are small, so they give discs.
  have disc (w : NumberField.Place E) : ∃ κ, IsDivisorDisc g ψ w.abs κ (r' w)⁻¹ :=
    HasNormalForm.exists_isDivisorDisc point hg (near_zero w)
  have := zeros.finite
  exact divisorHeightLe_iff.2 ⟨E, _, ‹_›, _, ψ, r', zeros_ψ, disc, support', average'⟩

end Algebraic

/-! ### From discs to radii -/

variable (Ω n) [CharZero Ω]

open Filter in
/-- **Bounded series give bounded equations, uniformly.** For `g > 0` there is a natural number `N`,
depending only on `g`, `n` and `Ω`, with this property. Let `C` be a pointed curve over `Ω`,
algebraically closed of characteristic zero, with the uniformiser `t` and the normal form `x`
(`CurveOf`), and `w` a place of `Ω`. Let `κ` send functions to their Laurent series at the centre in
a parameter `X` with `μ t = X + ⋯`; here `μ` is the reciprocal of the scale of the disc. For
`2 g ≤ l ≤ 4 g` let some function `X ^ (-l) + ⋯` with no other pole have coefficients and values at
the marks of `w`-absolute value at most one. Then `μ t` has a Weierstrass form whose coordinates in
the orders from `2 g` on have `w`-absolute value at most `exp |log (w N)|`, which is
`max (w N, 1 / w N)` if `N ≠ 0` (`IsRadius`). -/
theorem exists_forall_isRadius (hg : 0 < g) : ∃ N : ℕ,
    ∀ {x : WeierstrassCoord g n → Ω} (C : CurveOf x) {w : AbsoluteValue Ω ℝ}
      {μ : Ω} {κ}, w.IsPlace →
      C.D.centre.IsExpansionAlong (μ • C.t) κ →
      (∀ l ∈ Set.Icc (2 * g) (4 * g), ∃ a, C.D.centre.IsMonic (μ • C.t) l a ∧
        (∀ m, w ((κ a).coeff m) ≤ 1) ∧ ∀ i, w ((C.D.marked i).value a) ≤ 1) →
      IsRadius x {c | w c ≤ Real.exp |Real.log (w N)|} μ := by
  -- Otherwise for each `m` the bound with `N = m!` fails on some curve at some place `w m`. In the
  -- ultrapower of `Ω` let `W` be the limit of these places: the valuation ring of the families that
  -- obey such a bound for one `N`. Its members obey the bound with `m!` for almost all `m`.
  by_contra! unbounded
  choose x C w μ κ place along small large using fun m : ℕ ↦ unbounded m.factorial
  obtain ⟨W, -, mem_iff, bounded⟩ := exists_valuationSubring_of_isPlace place
  have mem {a : ℕ → Ω} (le : ∀ m, w m (a m) ≤ 1) : (hyperfilter ℕ).classOf a ∈ W :=
    (mem_iff a).2 ⟨1, .of_forall (by simpa using le)⟩
  -- The limit of the `μ m` is a radius at `W`. So almost all of them are no exceptions.
  have radius : IsRadius ((hyperfilter ℕ).classOf ∘ swap x) W ((hyperfilter ℕ).classOf μ) := by
    refine isRadius_classOf_of_isMonic C ⟨2 * g, by grind [lt_baseOrder g]⟩ le_rfl along
      fun l hl ↦ ?_
    choose a monic coeff_le value_le using fun m ↦ small m l (by grind)
    exact ⟨a, monic, fun k ↦ mem (coeff_le · k), fun i ↦ mem (value_le · i)⟩
  exact (radius.eventually bounded).exists.elim large

/-- **The height bounds the radii.** Let `g > 0`. There is a constant `c`, depending only on `g`,
`n` and `Ω`, with this property. Let a curve with the normal form `x` be marked at all `n` zeros of
the ideal `I`, and let the height of `d / dX`, measured against discs at all places as in
`divisorHeightLe_iff`, be at most `[F : ℚ] h`. Then at each place there is a number `r`, the radius,
such that for the parameter `r X` the curve has a Weierstrass form with coordinates of absolute
value at most one in the pole orders from `2 g` on, and the average of `log |r|` over the places is
at most `h + c`. -/
theorem exists_forall_radiiHeightLE (hg : 0 < g) : ∃ c : ℝ,
    ∀ {F : Type} [Field F] [NumberField F] [Algebra F Ω] {A : Subalgebra F F⸨X⸩} {I : Ideal A}
    {χ : Fin n → A →ₐ[F] Ω} {x : WeierstrassCoord g n → Ω}
    {h : ℝ}, AreZeros I χ → HasNormalForm χ x →
      DivisorHeightLe g I (finrank ℚ F * h) → RadiiHeightLE x (h + c) := by
  obtain ⟨N, isRadius⟩ := exists_forall_isRadius Ω n hg
  refine ⟨2 * Real.log N, ?_⟩
  -- The height bound gives the zeros `ψ j` of `I` over a number field `E`, and at each place `v` a
  -- disc of the scale `(r v)⁻¹`, where `log |r v|` has an average of at most `h`.
  rintro F _ _ _ A I χ x h zeros ⟨C, ι, e, ring⟩ height_le
  have := zeros.finite
  obtain ⟨E, _, _, _, ψ, r, zeros_ψ, disc, support, average⟩ := divisorHeightLe_iff.1 height_le
  -- Embed `E` in `Ω`. The marks are among the zeros `ψ j`.
  let ε : E →ₐ[F] Ω := IsAlgClosed.lift
  choose σ marks using fun i ↦
    ((areZeros_comp_iff ε).2 zeros_ψ).mem_range_of_forall_eq_zero (zeros.vanish i)
  -- The function `log |r v|` extends to a function `G` of the places `w` of `Ω`.
  let := ε.toAlgebra
  obtain ⟨G, near, G_eq⟩ := AbsoluteValue.exists_hasDegree_placeAverage Ω _ support
  have degree : AbsoluteValue.arithmeticPlaces.DegreeLE G h := near.upper.trans_le average
  refine radiiHeightLE_of_isRadius N degree fun w place ↦ ?_
  -- The disc at the place `v` below `w` is an expansion along `r v * t`.
  obtain ⟨v, above⟩ := place.exists_liesOver E
  have size (a) : w (ε a) = v.abs a := above.apply a
  obtain ⟨κ, ne, subst, functions⟩ := disc v
  obtain ⟨ι', along, series⟩ : ∃ ι', C.D.centre.IsExpansionAlong (ε (r v) • C.t) ι' ∧
      ∀ a, ι' (e a) = mapRingHom ε (κ a) := by
    simpa only [map_inv₀, inv_inv] using ring.exists_isExpansionAlong ne subst ε
  -- Its bounded series are those of combinations of members of `A`. So `r v` is a radius up to `N`.
  have radius : IsRadius x {c | w c ≤ Real.exp |Real.log (w N)|} (ε (r v)) := by
    refine isRadius C place along fun l hl ↦ ?_
    obtain ⟨c, _, rfl, order, leadingCoeff, coeff_le, value_le⟩ := functions l hl
    obtain ⟨regular, series_eq, value_eq⟩ := ring.expansion_sum_and_value_sum series marks c rfl
    exact ⟨_, along.isMonic_of_eq_mapRingHom regular series_eq order leadingCoeff,
      by simpa [series_eq, size] using coeff_le,
      fun i ↦ by simpa [value_eq, size] using value_le (σ i)⟩
  exact ⟨_, radius, by rw [size, G_eq above]⟩

end SharpMordell
