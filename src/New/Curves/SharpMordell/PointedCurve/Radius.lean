import New.Curves.SharpMordell.PointedCurve.Defs

/-!
# Radii, discs and good reduction

This file gives the geometric meaning of radii, the local terms of the height in the sharp Mordell
inequality, and computes them at good reduction. Let `x` be the normal form of a pointed curve over
`L`, with the uniformiser `t` (see the glossary and the example in `PointedCurve.Defs`). A
Weierstrass form has monic functions `f k = t ^ (-k) + ⋯`; the *row* `k` of its coordinates `z`
lists the equation of `f k` over the base function (`.coeff k p`) and the values of `f k` at the
marks (`.value k i`). If `z` is a form for `a t`, then `scale a z` is one for `t`, like
`(a⁴ z₄, a⁶ z₆)`. A *radius* at a valuation ring `O` is a number `a` such that `a t` has a form that
is integral in the rows `k ≥ 2 g` (`IsRadius`), like `|a₄| ≤ |a|⁴` and `|a₆| ≤ |a|⁶`.

**Results.** A radius is not zero (`IsRadius.ne_zero`), and its powers bound a form for `t`
(`isRadius_iff_exists_mem_forms`). Over an algebraically closed field, `a` is a radius if and only
if the centre lies in a residue disc without marks and with a parameter `a t + ⋯`
(`isRadius_iff_exists_isTangentDisc`). To first order this disc is
`|t| < 1 / |a|`. If `x` has good reduction (`IsGoodAt`, which asks that the
residue characteristic be zero or exceed `baseOrder g ^ 2`), then the least radius is a unit
(`IsLeastRadiusAt.valuation_eq_one`), since the disc of a good model is the largest. Radii pass to
and from ultraproducts, for the compactness arguments in `Monodromy.FuchsianGroup`, `Ring.Disc` and
`Family`. `IsGoodOver` is the hypothesis of the height bound at a good prime.
-/

open IsLocalRing Curve

namespace PointedCurve

variable {L : Type} [Field L] {g n : ℕ} {O : ValuationSubring L} {x z : WeierstrassCoord g n → L}
    {μ a : L}

/-- Let `L` be algebraically closed, `x` the normal form of `(D, t)`, and `a ≠ 0`. If the vector `z`
rescaled by `a` is a form of `x`, then `z` lists the coordinates of a Weierstrass form for the
uniformiser `a t`. -/
theorem exists_isWeierstrassForm_smul {F : Type} [Field F] [Algebra L F] [IsFunctionField L F]
    [IsAlgClosed L] {D : Pointed L F n} {t : F} (normal : D.IsNormalForm t x)
    (hz : scale a z ∈ forms x) (ne : a ≠ 0) : ∃ f, D.IsWeierstrassForm (a • t) f z := by
  obtain ⟨_, form⟩ := exists_isWeierstrassForm_of_mem_forms hz normal.exists_form
  exact ⟨_, by simpa [scale_scale, ne] using form.scale (inv_ne_zero ne)⟩

/-- **At good reduction no radius is small.** Over an algebraically closed field let `x` have good
reduction at `O`. Then each radius `a ≠ 0` has `|a| ≥ 1`. -/
theorem IsGoodAt.one_le_valuation [IsAlgClosed L] (good : IsGoodAt x O) (radius : IsRadius x O a)
    (ne : a ≠ 0) : 1 ≤ O.valuation a := by
  -- An integral form for `a t` gives a disc of radius `1 / |a|`, and the disc of the good model is
  -- the largest.
  obtain ⟨C, c, model⟩ := good L (.id L) O rfl
  obtain ⟨z, mem, integral⟩ := radius
  obtain ⟨f, form⟩ := exists_isWeierstrassForm_smul C.isNormalForm mem ne
  obtain ⟨c', u, disc : C.D.IsTangentDisc (a • C.t) u c', -⟩ := form.exists_isTangentDisc integral
  exact model.one_le_valuation disc

/-- **No curve stays integral under all rescalings.** Let `x` be the normal form of a pointed curve
over `L`, with the uniformiser `t`. Some algebraically closed extension has a valuation ring `U ⊇ L`
and a number `ε ≠ 0` such that no list of functions `(ε t) ^ (-k) + ⋯` has equations and values at
the marks that are integral over `U`: the number `ε` is not a radius (`IsRadius`). This shows that
forms and radii are not zero, here and in `AttainedRadius`. -/
theorem IsModuliPoint.exists_not_isRadius (hx : IsModuliPoint x) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (τ : L →+* Ω) (U : ValuationSubring Ω),
      (∀ c, τ c ∈ U) ∧ ∃ ε : Ω, ε ≠ 0 ∧ ¬IsRadius (τ ∘ x) U ε := by
  -- In the algebraic closure of `L(X)` the variable `X` is not integral over `L`, so it has a pole
  -- at some `U ⊇ L`. Let `ε = 1 / X`.
  let Ω := AlgebraicClosure (RatFunc L)
  let X := algebraMap (RatFunc L) Ω .X
  have free : Transcendental L X :=
    (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X
  obtain ⟨U, constants, pole⟩ : ∃ U : ValuationSubring Ω, U.IsOver L ∧ X ∉ U := by
    simpa [isIntegral_iff_forall_mem_valuationSubring] using mt IsIntegral.isAlgebraic free
  have small : U.valuation X⁻¹ < 1 := U.inv_mem_nonunits_iff.2 (.inr pole)
  -- At `U` the curve is constant, so it has good reduction, and `|ε| < 1` is too small.
  have ne : X⁻¹ ≠ 0 := inv_ne_zero free.ne_zero
  exact ⟨Ω, _, inferInstance, algebraMap L Ω, U, constants, X⁻¹, ne,
    fun radius ↦ small.not_ge ((hx.isGoodAt constants).one_le_valuation radius ne)⟩

/-- **No Weierstrass form has all coordinates zero.** Let `x` be the normal form of a pointed curve
of genus `g`. Let `z` list the coefficients of the equations of monic functions
`f k = t ^ (-k) + ⋯` on it, and their values at the marked points. Then one of these numbers with
`k ≥ 2 g` (`High`) is not zero. -/
theorem exists_ne_zero_of_mem_forms (hz : z ∈ forms x) : ∃ p : High g n, z p ≠ 0 := by
  -- Otherwise `z` stays integral after any rescaling, so that each `ε ≠ 0` is a radius.
  by_contra! zero
  obtain ⟨_, _, _, τ, U, -, ε, ne, not_radius⟩ :=
    (IsModuliPoint.of_mem_forms hz).exists_not_isRadius
  exact not_radius ⟨scale ε⁻¹ (τ ∘ z), by simpa [scale_scale, ne] using map_mem_forms τ hz,
    fun p ↦ by simp [scale, zero p]⟩

/-- The vector of powers of a form is not zero. -/
theorem powers_ne_zero (hz : z ∈ forms x) : powers z ≠ 0 :=
  let ⟨p, ne⟩ := exists_ne_zero_of_mem_forms hz
  Function.ne_iff.2 ⟨p, pow_ne_zero _ ne⟩

/-- A vector rescaled by zero is not a form. -/
theorem ne_zero_of_scale_mem_forms (hz : scale a z ∈ forms x) : a ≠ 0 := by
  rintro rfl
  simpa [scale, (WeierstrassCoord.weight_pos _).ne'] using exists_ne_zero_of_mem_forms hz

/-- A radius is not zero. -/
theorem IsRadius.ne_zero {B : Set L} (h : IsRadius x B a) : a ≠ 0 :=
  ne_zero_of_scale_mem_forms h.choose_spec.1

section Size

variable {F Γ : Type} [CommGroupWithZero Γ] [LinearOrder Γ] [ZeroLEOneClass Γ] [PosMulStrictMono Γ]
  [FunLike F L Γ] [MonoidWithZeroHomClass F L Γ] [NonnegHomClass F L Γ] (v : F)

/-- **A radius bounds a form by its powers.** Let `x` be the normal form for the uniformiser `t`,
and `v` a valuation or an absolute value. Then `a t` has a Weierstrass form with coordinates in the
unit ball of `v` (`IsRadius`) if and only if `t` has one with coordinates `|z p| ≤ |a| ^ p.weight`,
like `|a₄| ≤ |a|⁴` and `|a₆| ≤ |a|⁶`; only the pole orders from `2 g` on count. -/
theorem isRadius_iff_exists_mem_forms : IsRadius x {c | v c ≤ 1} a ↔
    ∃ z ∈ forms x, ∀ p : High g n, v (z p) ≤ v a ^ p.1.weight := by
  refine ⟨fun ⟨z, form, small⟩ ↦ ⟨scale a z, form, fun p ↦ ?_⟩, fun ⟨z, form, le⟩ ↦ ?_⟩
  · simpa [scale] using mul_le_of_le_one_right (pow_nonneg (apply_nonneg v a) _) (small p)
  · -- Some coordinate is not zero, so we can divide by `a`.
    obtain ⟨q, ne⟩ := exists_ne_zero_of_mem_forms form
    have pos {c} (ne : c ≠ 0) : 0 < v c := (apply_nonneg v c).lt_of_ne' ((map_ne_zero v).2 ne)
    have a_ne : a ≠ 0 := by
      rintro rfl
      simpa [q.1.weight_pos.ne'] using (pos ne).trans_le (le q)
    refine ⟨scale a⁻¹ z, by simpa [scale_scale, a_ne] using form, fun p ↦ ?_⟩
    simpa [scale, inv_mul_le_one₀ (pow_pos (pos a_ne) _)] using le p

end Size

section Curve

variable {F : Type} [Field F] [Algebra L F] [IsFunctionField L F] [IsAlgClosed L]
  {D : Pointed L F n} {t : F} (normal : D.IsNormalForm t x)
include normal

/-- Let `L` be algebraically closed and `x` the normal form of `(D, t)`. The vector `z` rescaled by
`a` is a form of `x` if and only if `z` is the coordinate vector of a Weierstrass form for the
uniformiser `a t`. Each side implies `a ≠ 0`. -/
theorem scale_mem_forms_iff : scale a z ∈ forms x ↔ ∃ f, D.IsWeierstrassForm (a • t) f z := by
  refine ⟨fun hz ↦ ?_, fun ⟨_, form⟩ ↦ ?_⟩
  · exact exists_isWeierstrassForm_smul normal hz (ne_zero_of_scale_mem_forms hz)
  · have ne : a ≠ 0 := fun zero ↦ by simpa [zero] using form.ord_eq
    exact mem_forms_of_isWeierstrassForm normal (by simpa [ne] using form.scale ne)

/-- **Radii and discs.** Let `L` be algebraically closed. The number `a` is a radius if and only if
over `O` the centre lies in a residue disc with a parameter `a t + ⋯` and without marks
(`IsTangentDisc`). -/
theorem isRadius_iff_exists_isTangentDisc :
    IsRadius x O a ↔ ∃ u, ∃ c : Branch O F, D.IsTangentDisc (a • t) u c := by
  -- An integral form for `a t` gives a disc, and conversely.
  simp only [IsRadius, scale_mem_forms_iff normal]
  refine ⟨fun ⟨_, ⟨_, form⟩, integral⟩ ↦ ?_, fun ⟨_, _, disc⟩ ↦ ?_⟩
  · obtain ⟨c, u, disc, -⟩ := form.exists_isTangentDisc integral
    exact ⟨u, c, disc⟩
  · obtain ⟨_, z, form, integral⟩ := disc.exists_isWeierstrassForm normal.toIsOfGenus
    exact ⟨z, ⟨_, form⟩, integral⟩

/-- **Two given functions lie in some Weierstrass form.** Over an algebraically closed field `L` let
`y` and `u` have no pole off the centre and start with `(a t) ^ (-q)` and `(a t) ^ (-k)` there,
where `q = baseOrder g` and `0 < k < q`. Then some Weierstrass form for `a t` has `y` as its base
function and `u` as its `f k`: the row `k` of its coordinates `z` lists the equation of `u` over `y`
and the values of `u` at the marks. -/
theorem exists_scale_mem_forms (k : equationOrders g) {y u : F}
    (hy : D.centre.IsMonic (a • t) (baseOrder g) y) (hu : D.centre.IsMonic (a • t) k u) :
    ∃ z, scale a z ∈ forms x ∧ Weierstrass.IsRoot (z ∘ .coeff k) y u ∧
      ∀ i, z (.value ⟨k, k.2.1, k.2.2.le⟩ i) = (D.marked i).value u := by
  -- Complete `y` and `u` to a form. It keeps them, since they are monic of the right orders.
  obtain ⟨f, z, form, keeps⟩ :=
    normal.toIsOfGenus.exists_isWeierstrassForm hy.ord_eq (Function.update (fun _ ↦ y) k u)
  obtain rfl : f (baseOrder g) = y := by simpa [k.2.2.ne', hy] using keeps (baseOrder g)
  obtain rfl : f k = u := by simpa [hu] using keeps k
  have pole := hu.mem_poleOrders
  exact ⟨z, (scale_mem_forms_iff normal).2 ⟨f, form⟩, form.isRoot k pole,
    fun i ↦ (form.value_eq _ i pole).symm⟩

end Curve

/-- **One integral equation makes a radius.** Over an algebraically closed field `L` let `z` be the
coordinates of a Weierstrass form for the uniformiser `a t`. Let one of its functions `f k`, with
`k ≥ 2 g`, have the coefficients of its equation and its values at the marks, the row `k`, in `O`.
Then some form for `a t` has this property for all `k ≥ 2 g`: the number `a` is a radius. -/
theorem isRadius_of_row [IsAlgClosed L] (hz : scale a z ∈ forms x)
    (k : equationOrders g) (high : 2 * g ≤ k.1) (coeff_mem : ∀ p, z (.coeff k p) ∈ O)
    (value_mem : ∀ i, z (.value ⟨k, k.2.1, k.2.2.le⟩ i) ∈ O) : IsRadius x O a := by
  -- Let `C` be the curve of `x` and `f` the functions of the form.
  obtain ⟨C : CurveOf x, -⟩ := hz L (.id L)
  obtain ⟨f, form : C.D.IsWeierstrassForm (a • C.t) f z⟩ :=
    (scale_mem_forms_iff C.isNormalForm).1 hz
  have pole := form.mem_poleOrders high
  -- Read the equation as one over the line of `f k`; its coefficients only change sign and order.
  have pair : C.D.centre.IsWeierstrassPair (a • C.t) (f k) (f (baseOrder g))
      fun p ↦ -z (.coeff k p.swap) := (form.pairAt k pole).swap
  have values (i) : (C.D.marked i).value (f k) ∈ O :=
    (form.value_eq ⟨k, _⟩ i pole).substr (value_mem i)
  -- An integral equation, over a function with integral values at the marks, gives a disc.
  obtain ⟨c, u, disc, -⟩ := Pointed.exists_isTangentDisc pair (by simp [coeff_mem]) values
  exact (isRadius_iff_exists_isTangentDisc C.isNormalForm).2 ⟨u, c, disc⟩

/-!
### Radii in ultraproducts

`IsRadius` makes sense for any set `B` in place of a valuation ring, such as the unit ball of an
infinite place. The map `classOf` sends a family to its class in the ultraproduct, called its
*limit*. By Łoś's theorem the limit of normal forms `x i` is the normal form of a curve over the
ultraproduct, the *limit curve*.
-/

section Limit

open Filter Ultrafilter.Ultraproduct

variable {ι : Type} {𝒰 : Ultrafilter ι} {E : ι → Type} [∀ i, Field (E i)]
  {x : WeierstrassCoord g n → ∀ i, E i} {a : ∀ i, E i} {B : ∀ i, Set (E i)} {W : Set (𝒰.Product E)}

/-- A limit of radii for the sets `B i` is a radius for each set that contains the limits of
members of the `B i`. -/
theorem IsRadius.classOf (mem : ∀ c, (∀ᶠ i in 𝒰, c i ∈ B i) → 𝒰.classOf c ∈ W)
    (h : ∀ᶠ i in 𝒰, IsRadius (x · i) (B i) (a i)) : IsRadius (𝒰.classOf ∘ x) W (𝒰.classOf a) := by
  obtain ⟨z, hz⟩ := skolem.1 h
  obtain ⟨form, small⟩ := eventually_and.1 hz
  refine ⟨𝒰.classOf ∘ Function.swap z, ?_, fun p ↦ mem _ (small.mono fun _ small ↦ small p)⟩
  rw [← map_scale, classOf_mem_forms_iff]
  exact form

/-- If almost all terms of each member of `W` lie in the sets `B i`, then almost all terms of a
radius for `W` are radii for the `B i`. -/
theorem IsRadius.eventually (h : IsRadius (𝒰.classOf ∘ x) W (𝒰.classOf a))
    (mem : ∀ c, 𝒰.classOf c ∈ W → ∀ᶠ i in 𝒰, c i ∈ B i) :
    ∀ᶠ i in 𝒰, IsRadius (x · i) (B i) (a i) := by
  obtain ⟨z, form, small⟩ := h
  obtain ⟨z, rfl⟩ := (classOf_surjective 𝒰).comp_left z
  rw [← map_scale, classOf_mem_forms_iff] at form
  filter_upwards [form, eventually_all.2 fun p ↦ mem _ (small p)] with i form small
  exact ⟨(z · i), form, small⟩

open LaurentSeries Modular Weierstrass in
/-- **Bounded series give a radius.** On the curves `C i` over algebraically closed fields `E i` let
`κ i` be Laurent expansions in parameters `a i * t + ⋯`, and let `0 < k < baseOrder g` and
`k ≥ 2 g`. For `k ≤ l ≤ 2 k` let there be functions `u i` with the expansions `X ^ (-l) + ⋯` and no
other pole. Suppose that each coefficient of these expansions, and each value at a mark, has its
class in the valuation ring `O` of the ultraproduct. Then on the curve over the ultraproduct the
uniformiser `a t` has a Weierstrass form that is integral over `O` in the orders from `2 g` on
(`IsRadius`). -/
theorem isRadius_classOf_of_isMonic [∀ i, IsAlgClosed (E i)] (C : ∀ i, CurveOf (x · i))
    {O : ValuationSubring (𝒰.Product E)} (k : equationOrders g) (high : 2 * g ≤ k.1)
    {κ : ∀ i, (C i).F →ₐ[E i] LaurentSeries (E i)}
    (along : ∀ i, (C i).D.centre.IsExpansionAlong (a i • (C i).t) (κ i))
    (bounded : ∀ l ∈ Set.Icc k.1 (2 * k), ∃ u : ∀ i, (C i).F,
      (∀ i, (C i).D.centre.IsMonic (a i • (C i).t) l (u i)) ∧
      (∀ m, 𝒰.classOf (fun i ↦ (κ i (u i)).coeff m) ∈ O) ∧
      ∀ j, 𝒰.classOf (fun i ↦ ((C i).D.marked j).value (u i)) ∈ O) :
    IsRadius (𝒰.classOf ∘ x) O (𝒰.classOf a) := by
  -- Divide the base order by `k`. Take forms `z i` that contain `u i`, of order `k`, and have a
  -- base function `u i ^ l * v i`.
  obtain ⟨l, r, hr, base_eq⟩ : ∃ l, ∃ r ∈ Set.Icc k.1 (2 * k), k * l + r = baseOrder g :=
    ⟨(baseOrder g - k) / k, k + (baseOrder g - k) % k,
      by grind [Nat.mod_lt (baseOrder g - k) k.2.1], by grind [Nat.div_add_mod (baseOrder g - k) k]⟩
  obtain ⟨u, hu, u_coeff, u_value⟩ := bounded k (by grind)
  obtain ⟨v, hv, v_coeff, -⟩ := bounded r hr
  have base (i) : (C i).D.centre.IsMonic (a i • (C i).t) (baseOrder g) (u i ^ l * v i) := by
    simpa only [base_eq] using ((hu i).pow l).mul (hv i)
  choose z term root value using fun i ↦
    exists_scale_mem_forms (C i).isNormalForm k (base i) (hu i)
  -- By Łoś's theorem their limit is a form.
  have limit : scale (𝒰.classOf a) (𝒰.classOf ∘ Function.swap z) ∈ forms (𝒰.classOf ∘ x) := by
    rw [← map_scale, classOf_mem_forms_iff]
    exact .of_forall term
  -- The expansions of `u` and `v` are series over the product of the fields, with coefficients in
  -- the ring `R` of the families whose limits lie in `O`. So the equation has coefficients in `R`.
  let R := O.toSubring.comap 𝒰.classOf
  obtain ⟨U, hU, U_eq⟩ := exists_startsWith_forall_eq fun i ↦ ((along i).isMonic_iff.1 (hu i)).2
  obtain ⟨V, hV, V_eq⟩ := exists_startsWith_forall_eq fun i ↦ ((along i).isMonic_iff.1 (hv i)).2
  have U_mem : U ∈ coeffSubring R := by simpa only [← U_eq] using! u_coeff
  have V_mem : V ∈ coeffSubring R := by simpa only [← V_eq] using! v_coeff
  have monic : StartsWith (U ^ l * V) (-(baseOrder g)) 1 := by
    convert (hU.pow l).mul hV using 1 <;> simp [← base_eq, add_comm, mul_comm]
  have solves : IsRoot (fun p i ↦ z i (.coeff k p)) (U ^ l * V) U := .of_forall fun i ↦ by
    simpa [U_eq, V_eq] using! (root i).algHom (κ i)
  have coeff_mem : ∀ p, (z · (.coeff k p)) ∈ R :=
    solves.coeff_mem monic hU (coprime_baseOrder k) (mul_mem (pow_mem U_mem l) V_mem) U_mem
  have value_mem (j) : (z · (.value ⟨k, k.2.1, k.2.2.le⟩ j)) ∈ R := by
    simpa only [value] using! u_value j
  exact isRadius_of_row limit k high coeff_mem value_mem

end Limit

/-! ### Good reduction -/

/-- Good reduction is preserved by rescaling with a unit of `O`. -/
theorem IsGoodAt.scale (good : IsGoodAt x O) (hμ : O.valuation μ = 1) : IsGoodAt (scale μ x) O := by
  -- Keep the curve and its model, and divide the uniformiser by `μ`.
  rintro Ω _ _ ρ U rfl
  obtain ⟨C, c, model⟩ := good Ω ρ U rfl
  have unit : U.valuation (ρ μ) = 1 := (U.valuation_comap_eq_one_iff ρ).1 hμ
  have normal : C.D.IsNormalForm ((ρ μ)⁻¹ • C.t) (ρ ∘ PointedCurve.scale μ x) :=
    map_scale ρ ▸ C.isNormalForm.scale (U.ne_zero_of_valuation_eq_one unit)
  exact ⟨⟨_, _, _, normal⟩, c,
    { model with toIsTangentDisc := model.toIsTangentDisc.smul (by simpa) }⟩

/-- If `x` has good reduction at `O`, then `1` is a lower bound for its radii: every radius at a
valuation ring above `O` of an algebraically closed extension has valuation at least one. -/
theorem IsGoodAt.isBelowRadii_one (good : IsGoodAt x O) : IsBelowRadii x O 1 := by
  rintro Ω _ _ ρ U rfl a radius
  simpa using good.map.one_le_valuation radius radius.ne_zero

/-- If `x` has good reduction at `O`, then `μ` is a lower bound for the radii of `x` rescaled by
`μ ≠ 0`. -/
theorem IsGoodAt.isBelowRadii_scale (good : IsGoodAt x O) (hμ : μ ≠ 0) :
    IsBelowRadii (PointedCurve.scale μ x) O μ := by
  simpa using good.isBelowRadii_one.scale hμ

/-- Over an algebraically closed field `1` is a least radius at good reduction: the residue disc of
the centre makes it a radius. -/
theorem IsGoodAt.isLeastRadiusAt_one [IsAlgClosed L] (good : IsGoodAt x O) :
    IsLeastRadiusAt x O 1 :=
  have ⟨C, _, model⟩ := good L (.id L) O rfl
  ⟨(isRadius_iff_exists_isTangentDisc C.isNormalForm).2
    ⟨_, _, by simpa using model.toIsTangentDisc⟩, good.isBelowRadii_one⟩

/-- Two least radii have the same size. -/
theorem IsLeastRadiusAt.valuation_eq (h : IsLeastRadiusAt x O a) (h' : IsLeastRadiusAt x O μ) :
    O.valuation a = O.valuation μ :=
  (h.isBelowRadii.valuation_le_of_isRadius h'.isRadius).antisymm
    (h'.isBelowRadii.valuation_le_of_isRadius h.isRadius)

/-- If `a` is a least radius of `x`, then `μ a` is one of `x` rescaled by `μ ≠ 0`. -/
theorem IsLeastRadiusAt.scale (h : IsLeastRadiusAt x O a) (hμ : μ ≠ 0) :
    IsLeastRadiusAt (scale μ x) O (μ * a) :=
  ⟨h.isRadius.mul hμ, h.isBelowRadii.scale hμ⟩

/-- **The least radius at good reduction** is a unit of `O`. Good reduction (`IsGoodAt`) includes
that the residue characteristic is zero or exceeds `baseOrder g ^ 2`. -/
theorem IsLeastRadiusAt.valuation_eq_one (h : IsLeastRadiusAt x O a) (good : IsGoodAt x O) :
    O.valuation a = 1 := by
  -- Over the algebraic closure `1` is a least radius too.
  obtain ⟨U, rfl⟩ := O.exists_liesOver (L := AlgebraicClosure L)
  simpa [U.valuation_comap_eq_one_iff] using h.map.valuation_eq good.map.isLeastRadiusAt_one

/-! ### The hypothesis of the height bound -/

/-- The normal form `x` has good reduction at `O` without a ramified extension of `F`, here a
subfield of the constants `L`: the coordinates are unramified over `F`, and a rescaling by a number
in `F` is good. The second condition is asked only if the factorial `weightMultiple g` is a unit,
that is, if the residue characteristic is zero or exceeds `baseOrder g ^ 2`; for smaller ones
nothing is good (`IsGoodAt`). The height bound `IsModuliPoint.radiiHeightLE` asks this at the primes
outside `S`, since its right side pays for bad reduction and for ramification over `F` only in `S`.
On the line with the marks `0` and `d` it says that inertia fixes `d` and, in large characteristic,
that `|d|` is the absolute value of a number in `F`. -/
structure IsGoodOver (F : Type) [Field F] [Algebra F L] (x : WeierstrassCoord g n → L)
    (O : ValuationSubring L) : Prop where
  /-- Let the residue characteristic not divide `weightMultiple g`. After the uniformiser is divided
  by some `μ ≠ 0` in `F`, the marked curve has a smooth model over `O` on which the marks and the
  centre stay distinct and the uniformiser reduces to a uniformiser at the centre. -/
  exists_isGoodAt (unit : IsUnit (weightMultiple g : O)) :
    ∃ μ ≠ (0 : F), IsGoodAt (scale (algebraMap F L μ) x) O
  /-- Each coordinate lies in the inertia field of `O`, the field fixed by its inertia group. -/
  mem_inertiaField (p) : x p ∈ O.inertiaField F

end PointedCurve
