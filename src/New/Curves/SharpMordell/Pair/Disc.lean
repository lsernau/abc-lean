import Lib.Curve.Divisor.RiemannRoch
import Lib.Curve.LowGenus.DegreeOne
import Lib.Polynomial.Roots.LinearFactors
import New.Curves.SharpMordell.Pair.Dictionary
import New.Curves.SharpMordell.Ring.Disc

/-!
# The disc height through Weierstrass equations

The sharp Mordell inequality bounds the *disc height* of a curve, while its proof bounds the
coefficients of Weierstrass equations. This file shows that the two agree up to a constant, for
`Pair.HeightBound` and `Family.WeilHeight`. Take a `Pair`: a curve of genus `g` over a number field,
a rational base point, and a reduced divisor `Δ` of degree `n` off it. Let `t` be a uniformiser at
the base point. A function is *monic* of order `k` in `t` if it is `t⁻ᵏ + ⋯` with no other pole.

For `g > 0` a *disc* at a place is a parameter `u = a t + ⋯` such that for each `k` from `2 g` to
`4 g` some function that is monic of order `k` in `u` has coefficients and values on `Δ` of size at
most `1`. One should picture the unit disc `|u| < 1`, about `|t| < 1 / |a|`, which misses `Δ`. The
disc height is the infimum of the averages of `log |a|` over the places (`Pair.DiscLe`); for `g = 0`
it is the height of the differences of the points of `Δ`. A *radius* is an `a` such that `a t` has
integral Weierstrass equations and values on `Δ`; so it is the reciprocal of the size of a disc. For
`Y² = X³ + a₄ X + a₆`, `Δ = ∅` and `t = -X / Y`, at a prime with `|a₄| ≤ |a|⁴`, `|a₆| ≤ |a|⁶`, the
functions `X / a²`, `-Y / a³`, `X² / a⁴` have integral expansions in `a t`.

Main results, at the end of the file: if `2 g + n ≥ 2`, the same infimum over radii
(`RadiiHeightLE`) is the disc height up to a constant in `g` and `n` (`Split.discLe`,
`exists_forall_radiiHeightLE_of_discLe`). For `g > 0` this comes from `Ring.Disc`. For `g = 0`,
prepared in the first part, the largest difference is a radius, and at most twice any radius.
-/

open DiscHeight SharpMordell LaurentSeries NumberField
open Module PointedCurve Function
open scoped LaurentSeries
open AlgebraicGeometry.Scheme (localRing VanishesAt)

namespace SmoothCurve

variable {F E Ω : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω]
  {P : Pair F} {j : P.C.field →ₐ[F] F⸨X⸩} {h : ℝ} {g m n : ℕ}

namespace Pair

/-!
### Pairs of genus zero

The predicate `P.IsPolynomial u f` says that the curve is the projective line with the coordinate
`u`, that the base point `P.x` is `u = ∞`, and that `Δ` is the zero set of the monic polynomial `f`.
A *splitting* `τ : P.Split Ω n` is the base change of the pair to `Ω`, with the points of `Δ`
numbered as *marks* `τ.y i`; the map `τ.change.fieldMap` pulls functions back to it
(`Pair.Dictionary`).
-/

open Polynomial

omit [NumberField F] in
/-- Let `u` be regular off the base point. The polynomials in `u` that vanish on the divisor are the
multiples of a monic polynomial `f` of degree at most `deg Δ`: they form an ideal `I` of
codimension at most `deg Δ`, and `f` is the minimal polynomial of `X` modulo `I`. -/
theorem exists_monic_dvd_iff {u} (regular : u ∈ P.x.place.affineRing) : ∃ f : F[X], f.Monic ∧
    f.natDegree ≤ P.degree ∧ ∀ p, f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p) := by
  obtain ⟨I : Ideal F[X], mem_iff, _, le⟩ :=
    P.exists_ideal_finrank_quotient_le_degree (aeval ⟨u, regular⟩)
  refine ⟨minpoly F (Ideal.Quotient.mkₐ F I .X), minpoly.monic (.of_finite F _),
    (minpoly.natDegree_le _).trans le, fun p ↦ ?_⟩
  rw [minpoly.dvd_iff, aeval_algHom_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem, mem_iff, ← Subalgebra.aeval_coe]

/-- A pair of genus zero is the line with a coordinate `u` and the zeros of a polynomial `f`.
Riemann–Roch gives `u`, with a simple pole at the base point and no other pole. -/
theorem exists_isPolynomial_of_genus_eq_zero (hP : P.C.genus = 0) : ∃ u f, P.IsPolynomial u f := by
  obtain ⟨u, regular, pole, adjoin_eq⟩ :=
    Curve.exists_adjoin_eq_top_of_genus_eq_zero
      (P.C.genus_eq_genus_field.symm.trans hP) P.x.deg_place
  have singular : u ∉ localRing P.x.centre := by
    simp [P.x.mem_localRing_centre, pole, ← WithZero.exp_zero]
  obtain ⟨f, monic, -, dvd_iff⟩ := exists_monic_dvd_iff regular
  exact ⟨u, f, adjoin_eq, singular, monic, dvd_iff⟩

namespace IsPolynomial

variable {u : P.C.field} {f : F[X]} (hf : P.IsPolynomial u f)
include hf

omit [NumberField F] in
/-- The function `t = 1 / u` is a uniformiser at the base point, and `u` is monic of order one: it
is `t⁻¹ + ⋯` there and has no other pole. -/
theorem isMonic : P.x.place.IsMonic u⁻¹ 1 u := by
  -- A generator of the function field has degree one, so its pole is simple and the only one. The
  -- leading term `t⁻¹` is `u` itself.
  obtain ⟨generates, pole, -⟩ := hf
  rw [P.x.mem_localRing_centre, Curve.Place.valuation_le_one_iff, not_le] at pole
  have degree := IntermediateField.finrank_eq_one_iff_eq_top.2 generates
  have simple : P.x.place.ord u = -1 := by grind [P.x.place.abs_ord_le_finrank u]
  have regular : u ∈ P.x.place.affineRing :=
    P.x.place.mem_affineRing_of_finrank_le P.x.deg_place simple.le degree.le
  have ne : u ≠ 0 := fun zero ↦ by simp [zero] at pole
  exact ⟨by simp [simple], regular, by simp [Curve.mem_fibre, ne]⟩

/-- A pair whose function field is generated by a coordinate `u` has genus zero. -/
theorem genus_eq_zero : P.C.genus = 0 := P.C.genus_eq_genus_field.trans <|
  P.x.place.genus_eq_zero_of_one_mem_poleOrders P.x.deg_place hf.isMonic.mem_poleOrders

/-- Over the field of a splitting `τ`, the polynomial `f` of the divisor is the product of the
linear factors `X - β`, where `β` runs through the values of the coordinate `u` at the marks. -/
theorem map_eq_prod (τ : P.Split E n) : f.map (algebraMap F E) =
    ∏ i, (.X - .C ((τ.y i).place.value (τ.change.fieldMap u))) := by
  -- These `n` distinct values are roots of `f`, and `f` has degree at most `n`.
  let β (i) := (τ.y i).place.value (τ.change.fieldMap u)
  let a : P.x.place.affineRing := ⟨u, hf.isMonic.regular⟩
  have ⟨_, _, monic, dvd_iff⟩ := hf
  have root (i) : aeval (β i) f = 0 := by
    have β_eq : β i = evalHom (τ.mem_points i) a := τ.value_fieldMap i a
    rw [β_eq, aeval_algHom_apply, evalHom_eq_zero_iff]
    simpa [← Subalgebra.aeval_coe] using (dvd_iff f).1 dvd_rfl _ (τ.mem_points i).2
  have distinct : Injective β :=
    τ.pointed.injective_value ((τ.change.isExtension τ.point).isMonic hf.isMonic)
  have dvd : ∏ i, (.X - .C (β i)) ∣ f.map (algebraMap F E) :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C distinct) fun i ↦ by
      simpa [dvd_iff_isRoot] using root i
  have degree_le : f.natDegree ≤ n := by
    obtain ⟨p, monic_p, le, dvd_iff_p⟩ := exists_monic_dvd_iff a.2
    have dvd : f ∣ p := (dvd_iff p).2 ((dvd_iff_p p).1 dvd_rfl)
    grw [natDegree_le_of_dvd dvd monic_p.ne_zero, le, τ.eq_degree]
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C ..) (monic.map _) dvd (by simpa)

/-- If the polynomial `f` of the divisor in the coordinate `u` splits into `n` linear factors over
an extension, the divisor has degree `n`. -/
theorem degree_eq {α : Fin n → E}
    (hα : f.map (algebraMap F E) = ∏ i, (.X - .C (α i))) : P.degree = n := by
  -- Over an algebraic closure `f` has one linear factor for each point of the divisor.
  obtain ⟨τ⟩ := P.nonempty_split (AlgebraicClosure F)
  calc P.degree = f.natDegree := by simpa using congr(natDegree $(hf.map_eq_prod τ)).symm
    _ = n := by simpa using congr(natDegree $hα)

end IsPolynomial

/-!
### The disc height and the radii

A *Weierstrass form* of the marked curve `τ.pointed` consists of monic functions `f k` of the
orders `0 < k ≤ q` that occur, where `q = baseOrder g` is the least prime above `4 g + 2`. For
`0 < k < q` the orders are coprime, so `f = f k` has an equation `f^q + ∑ cᵢⱼ fⁱ yʲ = y^k` over
`y = f q`, of the same shape as `Y² = X³ + ⋯`. The *coordinates* of the form are the `cᵢⱼ` and the
values at the marks. A radius bounds only the coordinates of the orders `k ≥ 2 g`. One form is
singled out as *normal* (`IsNormalForm`), like the short equation `Y² = X³ + a X + b` of an elliptic
curve. In genus zero the powers of a coordinate `u - α` that vanishes at a mark are a form, so with
two marks `α`, `β` the number `β - α` is a radius.

In this part `x` is the vector of the coordinates of a normal form for the uniformiser `t`
(the hypothesis `normal`); the base point is `P.x`, and the polynomial of `Δ` is now `p`. At a
finite place the monic functions of a disc have size above `1` where the parameter has size below
`1`, as the leading term dominates; so this residue disc misses `Δ`. In `Ring.Disc` the parameter
`a t + ⋯` is written `X / μ + ⋯`.
-/

variable [CharZero Ω] [Algebra.IsAlgebraic F Ω]

/-- The height of the differences of the roots of a polynomial, computed in a number field `E` over
which it splits and divided by `[E : ℚ]`, is their absolute height in an algebraic closure. -/
theorem diffHeight_div_finrank [NumberField E] {p : F[X]} {α : Fin m → E} {β : Fin n → Ω}
    (hα : p.map (algebraMap F E) = ∏ i, (.X - .C (α i)))
    (hβ : p.map (algebraMap F Ω) = ∏ i, (.X - .C (β i))) :
    diffHeight α / finrank ℚ E = absLogHeight fun l : Fin n × Fin n ↦ β l.1 - β l.2 := by
  -- Embedded in `Ω`, both lists are the roots of `p`, and the height depends only on the members.
  have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ F Ω
  let ε : E →ₐ[F] Ω := IsAlgClosed.lift
  have splits : (p.map (algebraMap F E)).Splits := hα ▸ .prod fun _ _ ↦ .X_sub_C _
  have roots : Set.range (ε ∘ α) = Set.range β := by
    rw [Set.range_comp, ← rootSet_eq_range_of_map_eq_prod hα, splits.image_rootSet,
      rootSet_eq_range_of_map_eq_prod hβ]
  choose a eq_α using fun i ↦ roots.ge ⟨i, rfl⟩
  choose b eq_β using fun i ↦ roots.le ⟨i, rfl⟩
  rw [diffHeight, ← absLogHeight_eq_logHeight_div_finrank, ← absLogHeight_map ε]
  exact le_antisymm (absLogHeight_le_of_range_subset fun l ↦ .inr ⟨l.map b b, by simp [eq_β]⟩)
    (absLogHeight_le_of_range_subset fun l ↦ .inr ⟨l.map a a, by simp [← eq_α]⟩)

variable {τ : P.Split Ω n} {t} {x : WeierstrassCoord g n → Ω} (normal : τ.pointed.IsNormalForm t x)
include normal

omit [IsAlgClosed Ω] [CharZero Ω] [Algebra.IsAlgebraic F Ω] in
/-- The genus of a pair is that of a normal form of its splitting. -/
theorem Split.genus_eq : P.C.genus = g := τ.change.genus_eq.symm.trans normal.genus_eq

omit [CharZero Ω] [Algebra.IsAlgebraic F Ω] in
/-- The passage to rings of series, in which `Ring.Disc` and discs are stated. Let `x`
be the coordinates of the normal Weierstrass form of the marked curve for the uniformiser `t`, and
let `j` be a Laurent expansion at the base point. The ring `regularOff j` of the series of the
functions with no other pole, with the evaluations `τ.character hj` at the marks, is that of a curve
with a normal form `x'` (`HasNormalForm`). The vectors `x` and `x'` have the same bounds `h` for the
average of `log |r|` over the places, for suitable radii `r` (`RadiiHeightLE`). -/
theorem Split.exists_hasNormalForm (hj : IsExpansion P.x j) :
    ∃ x' : WeierstrassCoord g n → Ω, HasNormalForm (τ.character hj) x' ∧ ∀ h, RadiiHeightLE x' h ↔
      RadiiHeightLE x h := by
  obtain ⟨s, ι, e, ring⟩ := τ.exists_isRingOf hj
  obtain ⟨x', normal', same⟩ := normal.exists_radiiHeightLE_iff ring.ord_eq
  exact ⟨x', ⟨⟨_, _, _, normal'⟩, ι, e, ring⟩, same⟩

/-- **In genus zero the radii measure the differences of the marks.** Let `α i` be the roots of the
polynomial of the divisor in a number field `E`, and `H` the height over `E` of the vector of the
differences `α i - α j`. Call `r` a radius at a place if scaling by `r` gives an integral
Weierstrass form. If `H ≤ [E : ℚ] h`, there are radii with `log |r|` at most `h` on average over the
places (`RadiiHeightLE`). Conversely, such radii give `H ≤ [E : ℚ] (h + log 2)`. -/
theorem Split.radiiHeightLE_diffHeight [NumberField E] {u p} (hp : P.IsPolynomial u p)
    {α : Fin m → E} (hα : p.map (algebraMap F E) = ∏ i, (.X - .C (α i))) :
    (diffHeight α ≤ finrank ℚ E * h → RadiiHeightLE x h) ∧
      (RadiiHeightLE x h → diffHeight α ≤ finrank ℚ E * (h + Real.log 2)) := by
  -- The roots are the values at the marks of the pull-back `v` of `u`. In a normal form for which
  -- `v` is monic, the radii measure the differences of its values.
  have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ F Ω
  obtain rfl : g = 0 := (τ.genus_eq normal).symm.trans hp.genus_eq_zero
  have pos : (0 : ℝ) < finrank ℚ E := mod_cast finrank_pos
  let v := τ.change.fieldMap u
  let δ (l : Fin n × Fin n) := (τ.y l.1).place.value v - (τ.y l.2).place.value v
  have height_eq : diffHeight α / finrank ℚ E = absLogHeight δ :=
    diffHeight_div_finrank hα (hp.map_eq_prod τ)
  -- Let `z` be the normal form for the uniformiser `1 / v`.
  have monic := (τ.change.isExtension τ.point).isMonic hp.isMonic
  obtain ⟨z, normal_z, same : ∀ h, RadiiHeightLE z h ↔ RadiiHeightLE x h⟩ :=
    normal.exists_radiiHeightLE_iff monic.ord_eq
  have radii : RadiiHeightLE z (absLogHeight δ) :=
    radiiHeightLE_absLogHeight_sub normal_z monic fun _ ↦ rfl
  have converse : RadiiHeightLE z h → absLogHeight δ ≤ h + Real.log 2 :=
    RadiiHeightLE.absLogHeight_sub_le normal_z monic fun _ ↦ rfl
  simp only [← div_le_iff₀' pos, height_eq, ← same]
  exact ⟨radii.mono, converse⟩

/-- **Radii bound the disc height.** Let `τ` split the divisor of the pair `P` into `n` marks, and
let `x` be the coordinates of a normal Weierstrass form of the marked curve, of genus `g`. Let `x`
have radii `r` (scalings that make it integral) with `log |r|` at most `h` on average over the
places (`RadiiHeightLE`). Then the pair has discs of height at most `h + discLoss g`
(`Pair.DiscLe`). The constant `discLoss g = 1 + 2 log (9 q²)`, where `q = baseOrder g` is the
least prime above `4 g + 2`, pays for passing from integral equations to integral power series
that solve them. -/
theorem Split.discLe (radii : RadiiHeightLE x h) : P.DiscLe (h + discLoss g) := by
  refine ⟨fun E _ _ _ u p m α hp hα ↦ ?_, fun j I hg hj hI ↦ ?_⟩
  · -- The line.
    have loss_le : Real.log 2 ≤ discLoss g :=
      Real.log_two_le_one.trans (le_add_of_nonneg_right (by positivity))
    calc diffHeight α ≤ finrank ℚ E * (h + Real.log 2) :=
          (τ.radiiHeightLE_diffHeight normal hp hα).2 radii
      _ ≤ finrank ℚ E * (h + discLoss g) := by grw [loss_le]
  · -- Positive genus: the affine ring of the pair has a normal form `x'` with the same radii, and
    -- these give discs that miss the divisor.
    obtain rfl : P.C.genus = g := τ.genus_eq normal
    obtain ⟨x', form : HasNormalForm _ x', same⟩ := τ.exists_hasNormalForm normal hj
    show DivisorHeightLe P.C.genus I (finrank ℚ F * (h + discLoss P.C.genus))
    exact form.divisorHeightLe hg (τ.areZeros hj hI) ((same h).2 radii)

end Pair

variable (Ω g n) in
/-- **The disc height bounds the radii**, the converse of `Split.discLe`. There is a constant `c`
that depends on `g`, `n` and `Ω` only such that, if a pair has disc height (`Pair.DiscLe`) at most
`h`, its normal Weierstrass form `x` has radii `r` (scalings that make it integral) with `log |r|`
at most `h + c` on average over the places (`RadiiHeightLE`). -/
theorem exists_forall_radiiHeightLE_of_discLe [CharZero Ω] : ∃ c : ℝ,
    ∀ {F : Type} [Field F] [NumberField F] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] {P : Pair F}
    {τ : P.Split Ω n} {t} {x : WeierstrassCoord g n → Ω} {h},
      τ.pointed.IsNormalForm t x → P.DiscLe h → RadiiHeightLE x (h + c) := by
  obtain rfl | hg := g.eq_zero_or_pos
  · -- The line, with `c = 0`: over a number field `E` that splits the divisor, the height of the
    -- differences of the roots bounds the radii and is bounded by the disc height.
    refine ⟨0, fun {F _ _ _ _ P τ t x h} normal hP ↦ ?_⟩
    obtain ⟨u, p, hp⟩ := Pair.exists_isPolynomial_of_genus_eq_zero (τ.genus_eq normal)
    obtain ⟨E, _, -, ⟨σ⟩⟩ :=
      P.exists_numberField_split F (k := AlgebraicClosure F) Set.finite_empty
    have splits := hp.map_eq_prod σ
    simpa using (τ.radiiHeightLE_diffHeight normal hp splits).1 (hP.1 E u p _ _ hp splits)
  -- Positive genus: the affine ring of the pair has a normal form `x'` with the same radii, and for
  -- this ring the bound is known.
  obtain ⟨c, hc⟩ := exists_forall_radiiHeightLE Ω n hg
  refine ⟨c, fun {F _ _ _ _ P τ t x h} normal hP ↦ ?_⟩
  obtain rfl : P.C.genus = g := τ.genus_eq normal
  obtain ⟨j, hj⟩ := exists_isExpansion P.x
  obtain ⟨I, hI⟩ := Pair.exists_isIdeal hj
  obtain ⟨x', form : HasNormalForm _ x', same⟩ := τ.exists_hasNormalForm normal hj
  have discs : DivisorHeightLe P.C.genus I (finrank ℚ F * h) := hP.2 j I hg hj hI
  exact (same (h + c)).1 (hc (τ.areZeros hj hI) form discs)

end SmoothCurve
