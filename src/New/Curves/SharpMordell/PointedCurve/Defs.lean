import Lib.Growth.Ackermann
import Lib.Valuation.Extension.Basic
import Lib.Curve.Weierstrass.Copy
import Lib.Curve.Weierstrass.Good
import Lib.Elimination.Specialization.SmallPartner
import Lib.Elimination.Arithmetic.Shadow
import Lib.NumberField.Place.ValuationRing
import Lib.Valuation.ZariskiRiemann.Ultraproduct

/-!
# Pointed curves in Weierstrass coordinates

The folder `SharpMordell` proves the sharp Mordell inequality: the height of the
cotangent line at a rational point of a curve is at most `1 + ε` times the logarithmic conductor,
plus a constant. The subfolder `PointedCurve` proves it in coordinates. A curve with a point and a
tangent vector there is described by a vector `x` of Weierstrass coefficients, and these vectors
stand in for the moduli space. The cotangent line becomes `ψ`, the logarithm of the least rescaling
that makes the coefficients integral. By monodromy and a Milnor–Wood inequality `K + D - ψ` is
pseudo-effective, with `K` the canonical class and `D` the locus of bad reduction (`Positive`).
Vojta's inequality turns this into the height bound (`HeightBound.Main`, the main file).

Read `Defs`, `Radius`, `AttainedRadius`, `PsiDivisor`; then `Hodge`, `Monodromy` (with the folder
`MilnorWood`) and `Positive`; then `RadiusHeight` and `HeightBound`. The folders `Ring`, `Pair` and
`Family` translate the bound to rings of Laurent series, to curves as schemes with a point and a
divisor, and to Weil heights in families; `SharpMordell.Main` concludes.

This file defines moduli points, good reduction and radii. It shows that integer polynomials of
bounded size detect forms (`mem_forms_of_sameSmallRelations`) and good reduction
(`isGoodAt_of_preservesIntegrality`); both stand at the end. So, without equations for
the moduli space, a curve can be spread out to a family and reduced modulo primes.

## Glossary

Pointed curves are defined in `Lib.Curve.Pointed.Monic`, forms, coordinates, weights and `scale` in
`Lib.Curve.Weierstrass.Form`, `CurveOf` in
`Lib.Curve.Weierstrass.Extension`, certificates in `Lib.Curve.Weierstrass.Good`, sizes in
`Lib.Elimination.Ball` and `Lib.Growth.Ackermann`, `ψ` in `PsiDivisor`, the other words here.

* *pointed curve*: a curve of genus `g` with a rational point (the *centre*), a uniformiser `t`
  there and `n` further rational points (the *marks*). The hypothesis `2 g + n ≥ 2`, a part of the
  notion of a form, says that the curve without its centre and marks is hyperbolic.
* *Weierstrass form*, or *form* (`IsWeierstrassForm`; not a differential form): functions
  `f k = t ^ (-k) + ⋯` with no other pole, one for each `0 < k ≤ q` that is not a gap, where
  `q = baseOrder g` is the least prime above `4 g + 2`. The last, `y = f q`, is the *base function*.
  For `0 < k < q` the functions `y` and `f k` generate the function field, and they satisfy one
  equation `f k ^ q + ∑ c i j * f k ^ i * y ^ j = y ^ k`, summed over `i k + j q < k q`. For `g = 1`
  the orders are `2, …, 7`; the classical `y² = x³ + a₄ x + a₆` serves only as a model in
  examples.
* *coordinates* (`WeierstrassCoord`): the `c i j` (`WeierstrassCoord.coeff`), of *weight* `k q - i k
  - j q`, and the values of `f k` at the marks (`WeierstrassCoord.value`), of weight `k`. Those of
  one `k` form the *row* `k`. `High` indexes those of the rows `k ≥ 2 g`, which are never gaps.
  The weights are at most `q²`, so they divide `weightMultiple g = (q²)!`.
* `scale μ` multiplies a coordinate of weight `w` by `μ ^ w`, like `a₄ ↦ μ⁴ a₄`. This gives the
  coordinates for the uniformiser `t / μ`.
* *normal form* (`IsNormalForm`): one may add functions of lower order to each `f k`, and this moves
  the coordinates; those that can be set freely, like `a₁, a₂, a₃`, vanish in the normal form. Its
  vector of coordinates `x` and the pointed curve with its tangent vector determine each other. So
  `x` is called a *moduli point* (`IsModuliPoint`). (In the structure `Pair` the letter `x` is the
  rational point, here the centre.) `C : CurveOf x` is such a curve, with the function field `C.F`,
  the centre and marks `C.D` and the uniformiser `C.t`. The set `forms x` lists the coordinates of
  all its forms for `t`.
* *powers* (`powers`): the coordinates raised to the common weight `weightMultiple g`, like
  `(a₄³, a₆²)`.
* *good* (`IsGoodAt`): `weightMultiple g` is a unit, the curve has smooth reduction with the centre
  and the marks distinct, and the residue disc of the centre has a parameter `t + ⋯`. So it depends
  on the tangent vector, unlike `Pair.IsGoodAt` for schemes; `IsGoodOver` (in `Radius`) allows a
  rescaling. A *certificate* (`IsCertificate`) shows goodness on the coordinates of one form, as an
  integral equation with a unit discriminant does.
* *radius* (`IsRadius`): a number `a` such that the uniformiser `a t` has a form that is integral in
  the rows `k ≥ 2 g`, like `|a₄| ≤ |a|⁴` and `|a₆| ≤ |a|⁶`. It plays the part of Tate's scaling
  factor `u`, which makes `a₄ / u⁴` and `a₆ / u⁶` integral; the least one imitates the passage to a
  minimal equation. Lower rows are not tested, since a smaller order may be a gap on the curve or on
  its reduction. A radius gives a disc `|t| < 1 / |a|` without marks, so the least radius belongs to
  the largest disc.
* `ψ` (`IsPsiDivisor`): `log |a|` for the least radius `a`, as a function of the valuation.
* *small*: an integer polynomial has *size* `N` if its degree is at most `N` and the absolute values
  of its coefficients add up to at most `2 ^ N`. A *small root* over `B` (`smallPolyRoots`) is a
  root of a nonzero such polynomial in one variable and members of `B`, as `√2` is for `N = 2`; its
  absolute value need not be small. Sizes are terms `𝒮 s = ack 5 s` of a fast growing sequence
  (`𝒮`). The index `s` is the *level*; it is *large* if `g + n + 1000 ≤ s`.

## Example

Let `g = 0` and `n = 2`: the line with a coordinate `u`, the centre `∞`, `t = 1 / u` and the marks
`u = 0` and `u = d`. Then `q = 3`, and `f k = u ^ k` for `k = 1, 2, 3` is a form, with the equations
`f 1 ^ 3 = y` and `f 2 ^ 3 = y ^ 2`. Its only nonzero coordinates are the values `d, d², d³` at the
second mark. The normal form starts with `f 1 = u` or `u - d`. At a valuation ring `a` is a radius
if and only if `|d| ≤ |a|`, so `ψ = log |d|`, and the moduli point is good if and only if `d` and
`9!` are units.
-/

open IsLocalRing MvPolynomial Set Size Curve

noncomputable section

namespace PointedCurve

variable {L L' : Type} [Field L] [Field L'] {g n : ℕ}

/-- Each coordinate raised to the power that gives it the weight `weightMultiple g`, a common
multiple of all weights. These map the weighted projective space of the moduli points to an ordinary
projective space. -/
def powers {R : Type} [Monoid R] (x : WeierstrassCoord g n → R) (p : WeierstrassCoord g n) : R :=
  x p ^ (weightMultiple g / p.weight)

/-- The vectors `z` such that over each algebraically closed extension some pointed curve has a
normal form with the coordinates `x` and a Weierstrass form (`Pointed.IsWeierstrassForm`) with the
coordinates `z`. The model case is the set of Weierstrass equations of an elliptic curve with a
given invariant differential. -/
def forms (x : WeierstrassCoord g n → L) : Set (WeierstrassCoord g n → L) :=
  {z | ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ρ : L →+* Ω),
    ∃ (C : CurveOf (ρ ∘ x)) (f : ℕ → C.F), C.D.IsWeierstrassForm C.t f (ρ ∘ z)}

/-- The vector `x` is a *moduli point*, a point of the moduli space of pointed curves with a tangent
vector: over each algebraically closed extension it is the coordinate vector of the normal form of a
pointed curve (`IsModuliPoint.of_mem_forms`). -/
abbrev IsModuliPoint (x : WeierstrassCoord g n → L) : Prop := x ∈ forms x

/-- The pointed curve with the normal form `x` has good reduction at `O`: over each algebraically
closed extension with a valuation ring above `O`, the number `weightMultiple g` is a unit and the
curve has a smooth model on which the marks and the centre have distinct specialisations and the
residue disc of the centre has the uniformiser as a coordinate. -/
def IsGoodAt (x : WeierstrassCoord g n → L) (O : ValuationSubring L) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ρ : L →+* Ω) (U : ValuationSubring Ω), U.comap ρ = O →
    ∃ (C : CurveOf (ρ ∘ x)) (c : Branch U C.F), C.D.IsSmoothModel g C.t c

/-- The number `a` is a radius of `x` for `B`, a valuation ring or the unit ball of an absolute
value: the uniformiser `a t` has a Weierstrass form `z` whose coordinates in the pole orders
`k ≥ 2 g` lie in `B`. The functions `(a t) ^ (-k) + ⋯` of that form, multiplied by `a ^ k`, are a
form for `t` with the coordinates `scale a z`; this is what the definition asks, as when
`|a₄| ≤ |a|⁴` and `|a₆| ≤ |a|⁶` for an elliptic curve. For `a ≠ 0` and a valuation ring of an
algebraically closed field, some function `a t + ⋯` then maps a disc around the centre onto
the open unit disc. So `|a|` is the reciprocal of the size of that disc as measured by `t`. -/
def IsRadius (x : WeierstrassCoord g n → L) (B : Set L) (a : L) : Prop :=
  ∃ z, scale a z ∈ forms x ∧ ∀ p : High g n, z p ∈ B

/-- The valuation of `a` is at most that of every radius of `x` at the valuation rings above `O` of
algebraically closed extensions: `a` is a lower bound for the radii. -/
def IsBelowRadii (x : WeierstrassCoord g n → L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ (L' : Type) [Field L'] [IsAlgClosed L'] (ρ : L →+* L')
    (U : ValuationSubring L'), U.comap ρ = O →
    ∀ b, IsRadius (ρ ∘ x) U b → U.valuation (ρ a) ≤ U.valuation b

/-- `a` is a radius of `x` at `O`, and no radius at a valuation ring above `O` has a smaller
valuation. -/
structure IsLeastRadiusAt (x : WeierstrassCoord g n → L) (O : ValuationSubring L) (a : L) :
    Prop where
  /-- The number is a radius over the field itself. -/
  isRadius : IsRadius x O a
  /-- No radius over an extension is smaller. -/
  isBelowRadii : IsBelowRadii x O a

variable {x z : WeierstrassCoord g n → L} {μ ν a : L} {p : WeierstrassCoord g n}
    {O : ValuationSubring L}

/-! ### Scaling and powers -/

@[simp] theorem scale_one : scale 1 x = x := by
  ext p
  simp [scale]

/-- Rescaling by `ν` and then by `μ` is rescaling by `μ ν`. -/
theorem scale_scale : scale μ (scale ν x) = scale (μ * ν) x := by
  ext p
  simp [scale, mul_pow, mul_assoc]

/-- Rescaling commutes with maps of rings. -/
theorem map_scale {R S : Type} [CommRing R] [CommRing S] {x : WeierstrassCoord g n → R} {μ : R}
    (ρ : R →+* S) : ρ ∘ scale μ x = scale (ρ μ) (ρ ∘ x) := by
  ext p
  simp [scale]

theorem map_powers (ρ : L →+* L') (p : WeierstrassCoord g n) :
    ρ (powers x p) = powers (ρ ∘ x) p := map_pow ..

/-- Rescaling by `μ` multiplies all powers by `μ ^ weightMultiple g`. -/
theorem powers_scale (p : WeierstrassCoord g n) : powers (scale μ x) p =
    μ ^ weightMultiple g * powers x p := by
  have dvd : p.weight ∣ weightMultiple g := Nat.dvd_factorial p.weight_pos p.weight_le
  rw [powers, scale, mul_pow, ← pow_mul, Nat.mul_div_cancel' dvd, powers]

/-- A subring that contains the coordinates contains their powers. -/
theorem powers_mem {T : Type*} [SetLike T L] [SubmonoidClass T L] {A : T} (mem : x p ∈ A) :
    powers x p ∈ A :=
  pow_mem mem _

/-- A subring that contains a coordinate and `μ` contains the rescaled coordinate. -/
theorem scale_mem {T : Type*} [SetLike T L] [SubmonoidClass T L] {A : T} (hμ : μ ∈ A)
    (mem : x p ∈ A) : scale μ x p ∈ A :=
  mul_mem (pow_mem hμ _) mem

/-- The same curve with the uniformiser divided by `μ`, that is, with the tangent vector multiplied
by `μ`. -/
def CurveOf.scale (C : CurveOf x) (hμ : μ ≠ 0) : CurveOf (scale μ x) :=
  ⟨C.F, C.D, μ⁻¹ • C.t, C.isNormalForm.scale hμ⟩

/-- A form of `x`, rescaled by `μ ≠ 0`, is a form of the rescaled vector. -/
theorem scale_mem_forms (hμ : μ ≠ 0) (hz : z ∈ forms x) : scale μ z ∈ forms (scale μ x) := by
  intro Ω _ _ ρ
  obtain ⟨C, f, form⟩ := hz Ω ρ
  rw [map_scale, map_scale]
  exact ⟨C.scale ((map_ne_zero ρ).2 hμ), _, form.scale ((map_ne_zero ρ).2 hμ)⟩

theorem IsModuliPoint.scale (hx : IsModuliPoint x) (hμ : μ ≠ 0) :
    IsModuliPoint (scale μ x) := scale_mem_forms hμ hx

/-- If `a` is a radius of `x`, then `μ a` is a radius of `x` rescaled by `μ ≠ 0`. -/
theorem IsRadius.mul {B : Set L} (h : IsRadius x B a) (hμ : μ ≠ 0) :
    IsRadius (scale μ x) B (μ * a) :=
  h.imp fun _ ↦ .imp_left fun form ↦ scale_scale (μ := μ) ▸ scale_mem_forms hμ form

/-- A number of at least the valuation of a radius is a radius. -/
theorem IsRadius.mono (h : IsRadius x O a) (le : O.valuation a ≤ O.valuation μ) :
    IsRadius x O μ := by
  obtain ⟨z, form, integral⟩ := h
  obtain ⟨c, rfl⟩ := (O.valuation_le_iff ..).1 le
  exact ⟨scale c z, by rwa [scale_scale, mul_comm], fun p ↦ scale_mem c.2 (integral p)⟩

/-- If `a` is below all radii of `x`, then `μ a` is below all radii of `x` rescaled by `μ ≠ 0`. -/
theorem IsBelowRadii.scale (h : IsBelowRadii x O a) (hμ : μ ≠ 0) :
    IsBelowRadii (scale μ x) O (μ * a) := by
  intro M _ _ ρ U above b radius
  have ne : ρ μ ≠ 0 := (map_ne_zero ρ).2 hμ
  replace radius : IsRadius (ρ ∘ x) U ((ρ μ)⁻¹ * b) := by
    simpa [map_scale, scale_scale, ne] using radius.mul (inv_ne_zero ne)
  simpa [le_inv_mul_iff₀, zero_lt_iff, ne] using h M ρ U above _ radius

/-- A number of at most the valuation of a lower bound for the radii is a lower bound. -/
theorem IsBelowRadii.mono (h : IsBelowRadii x O a) (le : O.valuation μ ≤ O.valuation a) :
    IsBelowRadii x O μ := by
  rintro M _ _ ρ U rfl b radius
  exact ((U.isEquiv_valuation_comap ρ).le_iff_le.1 le).trans (h M ρ U rfl b radius)

/-! ### Base change -/

variable {ρ : L →+* L'} {U : ValuationSubring L'}

/-- Good reduction passes to a valuation ring above the given one. -/
theorem IsGoodAt.map (h : IsGoodAt x (U.comap ρ)) : IsGoodAt (ρ ∘ x) U :=
  fun M _ _ τ V above ↦ h M (τ.comp ρ) V (above ▸ rfl)

/-- A lower bound for the radii remains one at a valuation ring above the given one. -/
theorem IsBelowRadii.map (h : IsBelowRadii x (U.comap ρ) a) : IsBelowRadii (ρ ∘ x) U (ρ a) :=
  fun M _ _ τ V above ↦ h M (τ.comp ρ) V (above ▸ rfl)

/-- The image of a form under a map of fields is a form. -/
theorem map_mem_forms (ρ : L →+* L') (hz : z ∈ forms x) : ρ ∘ z ∈ forms (ρ ∘ x) :=
  fun Ω _ _ τ ↦ hz Ω (τ.comp ρ)

theorem IsModuliPoint.map (hx : IsModuliPoint x) (ρ : L →+* L') : IsModuliPoint (ρ ∘ x) :=
  map_mem_forms ρ hx

/-- A vector that has a form is a moduli point. -/
theorem IsModuliPoint.of_mem_forms (hz : z ∈ forms x) : IsModuliPoint x :=
  fun Ω _ _ ρ ↦ (hz Ω ρ).imp fun C _ ↦ C.isNormalForm.exists_form

/-- A vector with a radius is a normal form. -/
theorem IsRadius.isModuliPoint {B : Set L} (h : IsRadius x B a) : IsModuliPoint x :=
  .of_mem_forms h.choose_spec.1

/-- A radius for the preimage of `B` maps to a radius for `B`. -/
theorem IsRadius.map {B : Set L'} (h : IsRadius x (ρ ⁻¹' B) a) : IsRadius (ρ ∘ x) B (ρ a) :=
  have ⟨z, form, small⟩ := h
  ⟨ρ ∘ z, map_scale ρ ▸ map_mem_forms ρ form, small⟩

/-- A lower bound for the radii over extensions also bounds each radius over the field itself. -/
theorem IsBelowRadii.valuation_le_of_isRadius (h : IsBelowRadii x O a) (radius : IsRadius x O μ) :
    O.valuation a ≤ O.valuation μ := by
  obtain ⟨U, rfl⟩ := O.exists_liesOver (L := AlgebraicClosure L)
  exact (U.isEquiv_valuation_comap _).le_iff_le.2 (h _ _ U rfl _ radius.map)

/-- A least radius remains one at a valuation ring above the given one. -/
theorem IsLeastRadiusAt.map (h : IsLeastRadiusAt x (U.comap ρ) a) :
    IsLeastRadiusAt (ρ ∘ x) U (ρ a) :=
  ⟨h.isRadius.map, h.isBelowRadii.map⟩

/-! ### Sizes -/

section Level

/- The margin of `1000` levels above `g + n` leaves room for the `980` that a copy of a curve costs
(`IsNormalForm.exists_copy`). -/
variable {s : ℕ} (hs : g + n + 1000 ≤ s)
include hs

/-- For a large level `s` the number of coordinates is at most `𝒮 s`. -/
theorem card_weierstrassCoord_le_size : Fintype.card (WeierstrassCoord g n) ≤ 𝒮 s :=
  𝒮.le_size_of_level_le card_weierstrassCoord_le (by omega)

theorem weight_le_size (p : WeierstrassCoord g n) : p.weight ≤ 𝒮 s :=
  p.weight_le.trans baseOrder_sq_le

theorem div_weight_le_size (p : WeierstrassCoord g n) : weightMultiple g / p.weight ≤ 𝒮 s :=
  (Nat.div_le_self _ _).trans weightMultiple_le_size

/-- For a large level `s` each coordinate is a root of a nonzero polynomial of size `𝒮 (s + 12)`
over the powers. -/
theorem mem_smallPolyRoots_powers (p : WeierstrassCoord g n) :
    x p ∈ smallPolyRoots (𝒮 (s + 12)) (range (powers x)) :=
  mem_smallPolyRoots_of_pow_mem_smallPolyRoots (mem_smallPolyRoots_of_mem ⟨p, rfl⟩)
    (Nat.div_pos (p.weight_le.trans (Nat.self_le_factorial _)) p.weight_pos)
    (div_weight_le_size hs p)

end Level

/-!
### Recognition by small polynomials

The set `pairs x x'` matches each `x p` with its *partner* `x' p` in a second field.
`SameSmallRelations` says that the same small integer polynomials vanish on both sides.
`PreservesIntegrality` adds that a quotient of small polynomials that is integral on the first side
is integral on the second, as for a map of valued fields. A plane model of the curve can then be
copied to the second side, with its marks and equations. The lemmas of this section treat one curve
over an algebraically closed field; the main theorems follow them.

Good reduction is copied by way of a *certificate* (`IsCertificate W z`), which imitates an integral
equation with a unit discriminant. Here `W` is a valuation ring and `z` the coordinates of a form.
They lie in `W` in the rows `k ≥ 2 g`, the number `weightMultiple g` is a unit, and the base
function `y` separates, modulo the maximal ideal, the marks and also the critical points of two
plane models. Let `G(y, a) = 0` and `H(y, b) = 0` be the equations of `a = f (q - 1)` and
`b = f (q - 2)`. Then `criticalValues z` lists the values of `y` at the zeros of `∂G / ∂y` on the
first curve and of `∂H / ∂y` on the second. If the two lists are incongruent, then at each point of
the reduction off the centre `a` or `b` is a local coordinate.
-/

variable {s : ℕ} {x' z' : WeierstrassCoord g n → L'}

section Closed

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsFunctionField Ω F]
  {D : Pointed Ω F n} {t : F} {f : ℕ → F} {x z : WeierstrassCoord g n → Ω}

/-- Over an algebraically closed field, a form of `x` is the coordinate vector of a Weierstrass form
of every curve that has a form with the coordinates `x`, since one form determines the curve. -/
theorem exists_isWeierstrassForm_of_mem_forms (hz : z ∈ forms x) :
    (∃ f, D.IsWeierstrassForm t f x) → ∃ f, D.IsWeierstrassForm t f z := by
  rintro ⟨_, form'⟩
  obtain ⟨C, f, form⟩ := hz Ω (.id Ω)
  obtain ⟨_, form₀⟩ := C.isNormalForm.exists_form
  obtain ⟨_, extension, tangent⟩ := form₀.exists_algEquiv_of_coord_eq form'
  exact ⟨_, (extension.isWeierstrassForm form).of_isTangent tangent⟩

variable (normal : D.IsNormalForm t x)
include normal

/-- Over an algebraically closed field, `z` is a form of `x` as soon as one curve has the normal
form `x` and a Weierstrass form with the coordinates `z`. -/
theorem mem_forms_of_isWeierstrassForm (form : D.IsWeierstrassForm t f z) : z ∈ forms x :=
  -- An extension `τ` keeps all equations between the coordinates, so the curve has a copy there.
  fun _ _ _ τ ↦ normal.exists_copy form (sameSmallRelations_graph_of_injective τ.injective univ)
    (by simp) (by simp) le_rfl

/-- The coordinates of a normal form over an algebraically closed field are a moduli point. -/
theorem _root_.Curve.Pointed.IsNormalForm.isModuliPoint : IsModuliPoint x :=
  normal.exists_form.elim fun _ ↦ mem_forms_of_isWeierstrassForm normal

variable {W : ValuationSubring Ω} {c : Branch W F}

open Pointed in
/-- **A smooth model over a second field.** Let the curve with the normal form `x` have a smooth
model over the valuation ring `W` that keeps its marked points apart (`IsSmoothModel`). Let `y`,
over a second algebraically closed field, satisfy the same integer polynomial equations of size at
most `𝒮 s` as `x`, with `s` large for `g` and `n`, and let each quotient of two such polynomials
that lies in `W` at `x` lie in `V` at `y`. Then some curve with the normal form `y` has such a model
over `V`. -/
theorem exists_copy_isSmoothModel (good : D.IsSmoothModel g t c)
    (hs : g + n + 1000 ≤ s) {Ω' : Type} [Field Ω'] [IsAlgClosed Ω'] {V : ValuationSubring Ω'}
    {y : WeierstrassCoord g n → Ω'} (near : PreservesIntegrality 𝒮 s W V (pairs x y)) :
    ∃ (C : CurveOf y) (c' : Branch V C.F), C.D.IsSmoothModel g C.t c' := by
  -- The model has a certificate `z`. It has partners `z'` that preserve integrality, at the cost of
  -- `11` of the `1000` levels.
  obtain ⟨f, z, form, certificate⟩ := good.exists_isCertificate
  obtain ⟨z', keeps : PreservesIntegrality 𝒮 (g + n + 989) W V (pairs x y ∪ pairs z z')⟩ :=
    (near.of_level_le hs).exists_union_pairs
      (𝒮.le_size_of_level_le card_weierstrassCoord_le (by omega)) z
  -- They are a certificate, and a form of a curve `C` with the normal form `y`.
  have certificate' : IsCertificate V z' :=
    certificate.of_preservesIntegrality form keeps subset_union_right
  obtain ⟨C, f', form' : C.D.IsWeierstrassForm C.t f' z'⟩ :=
    normal.exists_copy form keeps.sameSmallRelations (.inl ⟨·, rfl⟩) (.inr ⟨·, rfl⟩)
  obtain ⟨u, tangent : C.D.centre.IsTangent C.t u,
      model : ∃ c' : Branch V C.F, C.D.IsSmoothModel g u c'⟩ :=
    form'.exists_isSmoothModel certificate'
  exact ⟨⟨C.F, C.D, u, C.isNormalForm.of_isTangent tangent⟩, model⟩

/-- Over an algebraically closed field, `x` has good reduction as soon as one curve with the normal
form `x` has a good model: an extension of valued fields preserves equations and integrality. -/
theorem isGoodAt_of_isSmoothModel (good : D.IsSmoothModel g t c) : IsGoodAt x W :=
  fun _ _ _ τ _ above ↦ exists_copy_isSmoothModel normal good le_rfl
    (preservesIntegrality_pairs (.id Ω) τ x absorbs_id fun _ _ mem ↦ above.ge mem)

end Closed

/-! ### The main theorems -/

section SameSmallRelations

variable (hs : g + n + 1000 ≤ s) {A : Set (L × L')} (alike : SameSmallRelations (𝒮 s) A)
  (hx' : ∀ p, (x p, x' p) ∈ A) (hz' : ∀ p, (z p, z' p) ∈ A)
include hs alike hx' hz'

/-- **Small polynomials detect forms.** If `(x, z)` over `L` and `(x', z')` over `L'` satisfy the
same integer polynomial equations of size at most `𝒮 s`, with `s` large, and `z` is a form of `x`,
then `z'` is a form of `x'`. -/
theorem mem_forms_of_sameSmallRelations (hz : z ∈ forms x) : z' ∈ forms x' := by
  -- The equations stay the same in algebraically closed extensions `ρ` and `τ`. There a curve with
  -- the forms `x` and `z` has a copy with the forms `x'` and `z'`.
  intro Ω' _ _ τ
  let ρ := algebraMap L (AlgebraicClosure L)
  obtain ⟨C, f, form⟩ := hz _ ρ
  rw [← sameSmallRelations_image_prodMap_iff ρ.injective τ.injective] at alike
  exact C.isNormalForm.exists_copy form alike (⟨_, hx' ·, rfl⟩) (⟨_, hz' ·, rfl⟩)

/-- The hypotheses are symmetric, so `z` is a form of `x` if and only if `z'` is a form of `x'`. -/
theorem mem_forms_iff_of_sameSmallRelations : z ∈ forms x ↔ z' ∈ forms x' :=
  ⟨mem_forms_of_sameSmallRelations hs alike hx' hz',
    mem_forms_of_sameSmallRelations hs alike.swap (⟨_, hx' ·, rfl⟩) (⟨_, hz' ·, rfl⟩)⟩

end SameSmallRelations

/-- If the image of `z'` in a field is a form of the image of `x'`, then `z'` is a form of `x'`. -/
theorem mem_forms_of_map (ρ : L' →+* L) : ρ ∘ z' ∈ forms (ρ ∘ x') → z' ∈ forms x' :=
  (mem_forms_iff_of_sameSmallRelations le_rfl
    (sameSmallRelations_graph_of_injective ρ.injective univ)
    (by simp) (by simp)).2

open Filter Ultrafilter.Ultraproduct in
/-- **Łoś's theorem for Weierstrass forms.** Over an ultraproduct of fields, the class of the
vectors `z i` is a form of the class of the `x i` if and only if `z i` is a form of `x i` for almost
all `i`. So limits of forms are forms, and forms reduce to forms modulo almost all primes. -/
theorem classOf_mem_forms_iff {ι : Type} {𝒰 : Ultrafilter ι} {E : ι → Type} [∀ i, Field (E i)]
    {x z : WeierstrassCoord g n → ∀ i, E i} :
    𝒰.classOf ∘ z ∈ forms (𝒰.classOf ∘ x) ↔ ∀ᶠ i in 𝒰, (z · i) ∈ forms (x · i) := by
  -- Almost all terms of `y = (x, z)` satisfy the same small equations as its class.
  let y := Sum.elim x z
  have alike : ∀ᶠ i in 𝒰, SameSmallRelations (𝒮 (g + n + 1000)) (pairs (y · i) (𝒰.classOf ∘ y)) :=
    sameSmallRelations_classOf_iff.1 (sameSmallRelations_pairs_iff_aeval_eq_zero.2 fun _ _ ↦ .rfl)
  have same : ∀ᶠ i in 𝒰, (z · i) ∈ forms (x · i) ↔ 𝒰.classOf ∘ z ∈ forms (𝒰.classOf ∘ x) :=
    alike.mono fun i alike ↦
      mem_forms_iff_of_sameSmallRelations le_rfl alike (⟨.inl ·, rfl⟩) (⟨.inr ·, rfl⟩)
  rw [eventually_congr same, eventually_const]

/-- **Good reduction is an open condition**, detected by small polynomials. Let `x` have good
reduction at `O`. Let `x'` satisfy the same integer polynomial equations of size at most `𝒮 s`, with
`s` large, and let each quotient of two such polynomials that lies in `O` at `x` lie in `U` at `x'`.
Then `x'` has good reduction at `U`. -/
theorem isGoodAt_of_preservesIntegrality (hs : g + n + 1000 ≤ s)
    (good : IsGoodAt x O) (near : PreservesIntegrality 𝒮 s O U (pairs x x')) : IsGoodAt x' U := by
  -- Pass to algebraically closed extensions `ρ` and `τ`, and copy a smooth model.
  rintro Ω' _ _ τ V rfl
  let ρ := algebraMap L (AlgebraicClosure L)
  obtain ⟨W, rfl : W.comap ρ = O⟩ := O.exists_liesOver (L := AlgebraicClosure L)
  obtain ⟨C, c, model⟩ := good _ ρ W rfl
  -- The vectors `ρ ∘ x` and `τ ∘ x'` are two images of the vector `y = (x, x')` over `L × L'`. As
  -- both sides have the same relations, the small polynomials in `y` are zero or units.
  let y (p : WeierstrassCoord g n) : L × L' := (x p, x' p)
  have unit : ∀ a ∈ smallPolyValues (𝒮 s) (range y), a ≠ 0 → IsUnit a :=
    fun _ ↦ near.sameSmallRelations.isUnit_of_mem_smallPolyValues_of_ne_zero
  have extended : PreservesIntegrality 𝒮 s W V (pairs (ρ ∘ x) (τ ∘ x')) :=
    preservesIntegrality_pairs (ρ.comp (.fst ..)) (τ.comp (.snd ..)) y near.absorbs near.mem unit
  -- So the smooth model of `C` is copied to a curve with the normal form `τ ∘ x'`.
  exact exists_copy_isSmoothModel C.isNormalForm model hs extended

/-- Good reduction descends: if the image of `x` has good reduction at `U`, then `x` has good
reduction at the preimage of `U`. -/
theorem IsGoodAt.comap (good : IsGoodAt (ρ ∘ x) U) : IsGoodAt x (U.comap ρ) :=
  isGoodAt_of_preservesIntegrality le_rfl good
    (preservesIntegrality_pairs ρ (.id L) x absorbs_id fun _ _ ↦ id)

/-- Let `x` be the normal form of a pointed curve over a field `L` (`IsModuliPoint`). Then `x` has
good reduction at the trivial valuation. Being a moduli point forces `weightMultiple g ≠ 0` in `L`,
which excludes the small characteristics. -/
theorem IsModuliPoint.isGoodAt_top (hx : IsModuliPoint x) : IsGoodAt x ⊤ := by
  -- Over the algebraic closure a general form is a certificate for the trivial valuation.
  let Ω := AlgebraicClosure L
  obtain ⟨⟨_, _, _, normal⟩, -⟩ := hx Ω (algebraMap L Ω)
  obtain ⟨f, z, form, marks, apart⟩ := normal.exists_general_form normal.ord_eq
  have unit {b : Ω} (ne : b ≠ 0) : 1 ≤ (⊤ : ValuationSubring Ω).valuation b :=
    (ValuationSubring.valuation_top_eq_one_iff.2 ne).ge
  have certificate : IsCertificate ⊤ z :=
    { integral := by simp
      marks ne := unit (sub_ne_zero.2 (marks.ne ne))
      apart _ ha _ hb := unit (sub_ne_zero.2 (apart.ne_of_mem ha hb))
      tame := (ValuationSubring.valuation_eq_one_iff ..).2
        (ValuationSubring.valuation_top_eq_one_iff.2 form.weightMultiple_ne_zero) }
  -- It gives a smooth model there, and good reduction descends to `L`.
  obtain ⟨u, tangent, c, model⟩ := form.exists_isSmoothModel certificate
  exact (isGoodAt_of_isSmoothModel (normal.of_isTangent tangent) model).comap

/-- Let `ρ` map `L` into a valuation ring `U` of a second field. Then the constant curve `ρ ∘ x` has
good reduction at `U`, for each point `x` over `L`. -/
theorem IsModuliPoint.isGoodAt (hx : IsModuliPoint x) (mem : ∀ c, ρ c ∈ U) :
    IsGoodAt (ρ ∘ x) U :=
  have comap_eq : U.comap ρ = ⊤ := top_unique fun c _ ↦ mem c
  .map (comap_eq ▸ hx.isGoodAt_top)

end PointedCurve
