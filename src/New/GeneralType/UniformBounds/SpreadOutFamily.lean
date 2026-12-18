import Lib.Elimination.Specialization.Dense
import Lib.Pluricanonical.FibrePower.Copies
import Lib.Pluricanonical.Moduli.Small

/-!
# Spreading out a variety with points

This folder proves uniform bounds for rational points on varieties of general type, that is, bounds
in the degrees of the equations that ignore their coefficients. As in the work of Caporaso, Harris
and Mazur, a variety with many rational points is one point of a fibre power of a family over `ℚ`.
The moduli of the variety with the points marked are coordinates on a quotient of this power that is
of general type, so the general type bound (`GeneralType.BigPairs.Main`) bounds their height. Over
`ℚ` numbers of bounded height satisfy equations of bounded size, which is absurd for a general
point. Over a number field the bound contains the logarithm of the discriminant, which no degree
controls, so it only gives a model of small height. The main theorem, that rational points are not
dense, is in `Theorem`. Read `SpreadOutFamily`, `ModuliHeight` and
`Theorem`, then `Cover` (fields of bounded degree) and `Curve` (uniform Mordell).

This file builds the family and its fibre power. Take a curve `y² = a₀ + a₁ x + ⋯ + a₆ x⁶` with
points `(xᵢ, yᵢ)`, `i ≤ N`. The tuple of the `aⱼ`, `xᵢ`, `yᵢ` is one point of the `N`-th fibre power
of the family of all such curves, a variety over `ℚ`. The aim is a family for which this point lies
on no small hypersurface, so that it behaves like the generic point. The *size* of an integer
polynomial bounds its degree and logarithmic height. Let `V` be a geometrically irreducible variety
over a field `K` of characteristic zero, with function field `R` (`Theorem` writes `k` and `K`). Let
it have boundedly many coordinates and coefficients, and equations of bounded size in these, and let
the `l`-canonical map be generically finite for a bounded `l`. Main results: `V` is a member of a
family over `ℚ` of bounded size whose generic fibre is of general type, above a point of the base
that lies on no hypersurface of a far larger size (`exists_spreadOutFamily`); and if the rational
points of `V` are dense up to such a degree, many of them are values of independent generic points
of the generic fibre (`SpreadOutFamily.nonempty_spreadOutPoints`).

First find the base: take a variety over `ℚ` through the tuple of the coefficients, and cut it as
long as the tuple lies on a hypersurface of not much larger size; this replaces Noetherian
induction. Above it, put indeterminates for the parameters of a point of `V` and solve the equations
for the other coordinates. For the generic point this gives the generic fibre, and for the other
points copies of it, as small equations pass between functions and their values.
`Faltings.Shafarevich.GeneralType.SmallModel` uses the family too, with no points. The Shafarevich
conjecture, which names the namespace, plays no part in this folder.

## Glossary

* *scale*, *level* (`GrowthScale`): an increasing sequence of bounds `σ s` for degrees, logarithmic
  heights and counts; `s` is the level. An offset such as `s + 2420` is a crude count of the steps
  of a proof, each of which costs a few levels.
* *absorbs* (`Absorbs`): `σ` absorbs the row `ack m` of Ackermann's function if applying that row
  costs one level: `ack m (σ s) ≤ σ.dim (s + 1)`, where `σ.dim ≤ σ` is a second sequence, which
  bounds numbers of variables. For `m ≥ 4` an example is `σ = σ.dim = ack (m + 1)`.
* *small* (`smallPolyRoots`): a root of a nonzero polynomial of size at most `σ s` over given
  elements. The bound is on the equation, not on the absolute value.
* *constants*: finitely many chosen elements of the ground field, such as the
  coefficients of `V`, over which sizes are measured.
* *small relation* (`HasSmallRelation`): a nonzero polynomial of bounded size over the constants
  that vanishes at a tuple.
* *small model* (`IsSmallModel`): few coordinates of a variety, all among the `smallFunctions`, the
  small roots over its parameters (a transcendence basis among the coordinates) and the constants.
* *small generators* (`IsSmallFamily σ s S W`): few functions `W` that are small over independent
  parameters and constants from `S`; the name means a family of functions, not of varieties.
  For `S = univ` every coefficient is a constant, which counts as one more variable, so no height
  is bounded, as for `t` and `y` with `y² = f(t)` and `f` of bounded degree.
* *big system* (`HasBigPluricanonicalSystem`): the `l`-canonical map is generically finite.
* *specialisation* (`Specialization`): a homomorphism from a subring of one field to another field,
  such as evaluation at a point. `SpecializesOver K x w` says that `w` satisfies all equations of
  `x` over `K`.
* *generic up to size* `g` (`IsGenericUpTo`): said of a specialisation that is defined on the roots
  of size `g` over given elements. It creates no smaller relation among them.
* *generic up to level* `t` (`IsGenericAtLevel σ s t`): the same for a whole variety with equations
  of size `σ s`. All functions of level `t` are defined at the point, so it lies on no hypersurface
  of smaller size.
* *pluricanonical generic point* (`IsPluricanonicalGenericPoint`), for short pluricanonical point:
  the generic point of a birational `m`-canonical image.
* *fibre power* (`IsFibrePower`): the field generated by independent (`IsFreeFamily`) copies of a
  function field.
* *spread-out family* (`SpreadOutFamily`): a family of varieties over a small model over `ℚ`, whose
  generic fibre `R₀ / K₀` has a small pluricanonical point and small moduli, with `R / K` as its
  member at a point of the base that is generic up to a high level.
* *spread-out points* (`SpreadOutPoints`): a point of a fibre power of such a family, generic up to
  a high level, that consists of rational points and the generic point of `R / K`.
* *cross-ratios* (`crossRatio`): for points of `ℙ^(r - 1)`, the quotients `[e'] [f'] / ([e] [f])` of
  determinants, where `e, f` and `e', f'` are two divisions of the same `2 r` points into halves.
* *moduli*, *covariants* (`HasModuli`): functions `τ` on the base and a transcendence basis `z` of
  the fibre such that the cross-ratios of many generic points are small over `τ` and the values of
  `z`, and conversely. The `z` are not the coordinates `x`; see `SpreadOutPoints.markedModuli`.
* *dense up to degree `b`* (`IsDenseUpToDegree`): every hypersurface of degree at most `b` through
  the points contains the variety.
-/

open FunctionField Set Size Uniform IntermediateField Function Specialization

namespace Shafarevich

variable {K R ι I : Type} [Field K] [Field R] [Algebra K R] [Finite ι] {σ : GrowthScale}
  {s t l : ℕ} {𝔠 : Finset K} {x : ι → R}

/-! ### Families of general type -/

variable (σ t 𝔠 x) in
/-- A *spread-out family*: a family of varieties of general type over `ℚ` through the variety with
the generic point `x` and the coefficients `𝔠`. The coefficients are values, at a point `v` of the
base that lies on no small hypersurface, of functions on the base, and `f` restricts functions on
the generic fibre to the member above `v`.
```
       f
  R₀  ⇢  R
  ∪      ∪
  K₀  ⇢  K
       v
```
The generic fibre is geometrically irreducible and has a birational `m`-canonical image and moduli
with small equations. These equations, over the coefficients, and those of the base have degree and
logarithmic height at most `σ t`.

The fields come in three groups.
* The family: `X` and `Y` are coordinates on the base and on the generic fibre, and `𝔠₀` are the
  coefficients of the fibre.
* The member: `v` evaluates functions on the base, and `f` restricts functions on the fibre. So
  `f ∘ u` is the tuple of functions `u` read on the given variety.
* The invariants: `ξ` is the `m`-canonical map to `ℙ^(r - 1)`, the `q` functions `τ` on the base
  are the moduli, and the *covariants* `z` are intrinsic parameters on the fibre (`moduli`).

For example, take a curve `y² = a₀ + a₁ x + ⋯ + a₆ x⁶`, where the `aⱼ` have no small relation. Then
`K₀ = ℚ(A₀, …, A₆)`, the field `R₀` is that of `Y² = ∑ Aⱼ Xʲ` over `K₀`, `v` puts `aⱼ` for `Aⱼ`,
and `f` also puts `x`, `y` for `X`, `Y`. One may take `m = 3`, `r = 5`, the ratios
`ξ = (1, X, X², X³, Y)` of the forms `ξₐ (dX / Y)³`, and `q = 3` absolute invariants `τ` of the
sextic; a covariant `z` is given at `SpreadOutPoints.markedModuli`. If the `aⱼ` have small
relations, the base is a subvariety of the space of coefficients. -/
structure SpreadOutFamily : Type 1 where
  /-- The function field of the base. -/
  K₀ : Type
  /-- The function field of the generic fibre. -/
  R₀ : Type
  /-- The indices of the coordinates of the base. -/
  γ : Type
  [fieldBase : Field K₀]
  [fieldFibre : Field R₀]
  [charZeroBase : CharZero K₀]
  [algebraFibre : Algebra K₀ R₀]
  [regular : IsIntegrallyClosedIn K₀ R₀]
  [finite : Finite γ]
  /-- A model of the base over `ℚ`. -/
  X : AffineModel ℚ K₀ γ
  /-- The point of the base below the member, as evaluation of functions. -/
  v : Specialization K₀ K
  /-- The coefficients of the generic fibre. -/
  𝔠₀ : Finset K₀
  /-- A model of the generic fibre. -/
  Y : AffineModel K₀ R₀ ι 𝔠₀
  /-- Restriction of functions to the member. -/
  f : Specialization R₀ R
  /-- The base has equations of size `σ t`, and all functions with an equation of size
  `σ (t + 8000)` have values at `v`. The margin covers all functions that later proofs meet. -/
  base : X.IsGenericAtLevel σ t (t + 8000) v
  /-- The generic fibre has equations of size `σ t`, and all functions with an equation of size
  `σ (t + 7000)` restrict to the member. -/
  fibre : Y.IsGenericAtLevel σ t (t + 7000) f
  /-- On the base the restriction is evaluation at `v`. -/
  above : f.LiesOver v
  /-- The coefficients are small functions on the base. -/
  subset : ↑𝔠₀ ⊆ X.smallFunctions σ t
  /-- Their values are the coefficients of the member. -/
  image : v '' 𝔠₀ = 𝔠
  /-- The coordinates of the generic fibre restrict to those of the member. -/
  value : f ∘ Y.x = x
  adjoin_x : adjoin K (range x) = ⊤
  /-- The parameters of the generic fibre restrict to parameters of the member. -/
  basis : IsTranscendenceBasis K (x ∘ Y.basisIndex)
  /-- The power of the canonical class. -/
  m : ℕ
  /-- The dimension of the space of `m`-canonical forms. -/
  r : ℕ
  /-- The generic point of the `m`-canonical image. -/
  ξ : Fin r → R₀
  /-- The number of moduli. -/
  q : ℕ
  /-- The moduli of the generic fibre. -/
  τ : Fin q → K₀
  /-- The covariants: a transcendence basis of the generic fibre whose values at many points are
  algebraic over the cross-ratios of these points. -/
  z : Fin Y.n → R₀
  /-- The `ξ` are the ratios of a basis of the forms and generate `R₀`; they are few and small over
  the coefficients and `z`. The cross-ratios of generic points are small over `τ` and the values of
  `z`, and conversely if the points are many. -/
  moduli : HasModuli σ t m 𝔠₀ ξ (range τ) z
  /-- The moduli are independent, so they are coordinates on the image of the base in moduli. -/
  independent : AlgebraicIndependent ℚ τ
  /-- The `ξ` are small functions on the generic fibre. -/
  ξ_mem (a) : ξ a ∈ Y.smallFunctions σ t
  /-- So are the `z`. -/
  z_mem (a) : z a ∈ Y.smallFunctions σ t

namespace SpreadOutFamily

attribute [instance] fieldBase fieldFibre charZeroBase algebraFibre regular finite

variable (𝓕 : SpreadOutFamily σ t 𝔠 x)

/-- The point of the base is defined on the small roots over the coefficients. -/
theorem isGenericUpTo_base {r} (le : r ≤ t + 7900 := by omega) : 𝓕.v.IsGenericUpTo (σ r) 𝓕.𝔠₀ :=
  𝓕.base.isGenericUpTo 𝓕.subset

/-- These roots restrict to constants on the member, namely to their values at the point of the
base. -/
theorem value_algebraMap {a} (root : a ∈ smallPolyRoots (σ t) 𝓕.𝔠₀) :
    𝓕.f (algebraMap _ _ a) = algebraMap K R (𝓕.v a) :=
  (𝓕.above a (𝓕.isGenericUpTo_base le_self_add root)).2

/-- If a function on the generic fibre has an equation of size (degree and logarithmic height) `σ t`
over the coefficients and small functions `u`, then its restriction to the member has one over the
coefficients `𝔠` and the restrictions `f ∘ u`. -/
theorem value_mem_smallPolyRoots {u : Fin 𝓕.Y.n → 𝓕.R₀} (hu : ∀ j, u j ∈ 𝓕.Y.smallFunctions σ t) {a}
    (root : a ∈ smallPolyRoots (σ t) (algebraMap 𝓕.K₀ _ '' 𝓕.𝔠₀ ∪ range u)) :
    𝓕.f a ∈ smallPolyRoots (σ t) (algebraMap K R '' 𝔠 ∪ range (𝓕.f ∘ u)) := by
  have generic : 𝓕.f.IsGenericUpTo (σ (t + 1)) (algebraMap 𝓕.K₀ _ '' 𝓕.𝔠₀ ∪ range u) :=
    𝓕.fibre.isGenericUpTo (𝓕.Y.union_range_subset_smallFunctions hu)
  rw [← 𝓕.image, ← 𝓕.above.image (𝓕.isGenericUpTo_base le_rfl).subset, range_comp, ← image_union]
  exact generic.val_mem_smallPolyRoots root

/-- The image of the generic point of the member on the pluricanonical model generates `R / K`. -/
theorem adjoin_comp_eq_top : adjoin K (range (𝓕.f ∘ 𝓕.ξ)) = ⊤ := by
  -- The coordinates are rational in the `ξ`, and all are small. So the same holds for the values.
  have fibre := 𝓕.fibre
  have family (a) : IsSmallFamily σ (t + 7) (𝓕.𝔠₀ : Set 𝓕.K₀) (insert (𝓕.Y.x a) (range 𝓕.ξ)) :=
    fibre.isSmallFamily fibre.absorbs (insert_subset (fibre.x_mem a) (range_subset_iff.2 𝓕.ξ_mem))
  have generic : 𝓕.f.IsGenericUpTo (σ (t + 107)) (algebraMap 𝓕.K₀ _ '' 𝓕.𝔠₀ ∪ range 𝓕.ξ) :=
    fibre.isGenericUpTo (𝓕.Y.union_range_subset_smallFunctions 𝓕.ξ_mem)
  have rational (a) : 𝓕.Y.x a ∈ adjoin 𝓕.K₀ (range 𝓕.ξ) := 𝓕.moduli.adjoin_eq_top ▸ mem_top
  have rational_value (a) : 𝓕.f (𝓕.Y.x a) ∈ adjoin K (𝓕.f '' range 𝓕.ξ) :=
    𝓕.above.map_mem_adjoin fibre.absorbs (family a) 𝓕.isGenericUpTo_base generic (rational a)
  -- These values are the generators `x` of `R / K`.
  rw [range_comp, eq_top_iff, ← 𝓕.adjoin_x, adjoin_le_iff, range_subset_iff]
  exact fun a ↦ congrFun 𝓕.value a ▸ rational_value a

/-- The functions `z` restrict to a transcendence basis of `R / K`: the generators `f ∘ ξ` are
algebraic over their restrictions, whose number is the dimension. -/
theorem isTranscendenceBasis_value : IsTranscendenceBasis K (𝓕.f ∘ 𝓕.z) :=
  have algebraic : Algebra.IsAlgebraic (Algebra.adjoin K (range (𝓕.f ∘ 𝓕.z))) R :=
    Subalgebra.isAlgebraic_of_adjoin_eq_top _ 𝓕.adjoin_comp_eq_top <| forall_mem_range.2 fun a ↦
      isAlgebraic_adjoin_of_mem_smallPolyRoots_union
        (𝓕.value_mem_smallPolyRoots 𝓕.z_mem (𝓕.moduli.subset_smallPolyRoots ⟨a, rfl⟩))
  algebraic.isTranscendenceBasis_of_le_trdeg_of_finite K _ 𝓕.basis.cardinalMk_eq_trdeg.le

end SpreadOutFamily

/-- **Spreading out a variety of general type.** A variety of general type with bounded equations is
a member of a family over `ℚ` with bounded equations whose generic fibre is of general type.

Precisely, let `σ` absorb `ack 4`, and let `K` be algebraically closed in `R`. Let the coordinates
`Z` of `R / K` have equations of *size* (degree and logarithmic height) `σ s` over the finite set
`𝔠 ⊆ K`, with at most `σ.dim s` coordinates and constants in all (`IsSmallModel`). Let the
`l`-canonical map be generically finite, `l ≤ σ s`. Then `Z` belongs to a `SpreadOutFamily` of some
level `t ≥ s`. Each cut of the base raises the level by a fixed amount, and the number of cuts is at
most `σ.dim s`; so `t` is only bounded by `σ (s + 2940)`, with a margin for the later estimates,
which stay below the level `t + 13000`. The offsets are crude counts of steps. -/
theorem exists_spreadOutFamily [CharZero K] [IsIntegrallyClosedIn K R]
    {Z : AffineModel K R ι 𝔠} (hZ : Z.IsSmallModel σ s) (hσ : σ.Absorbs (ack 4))
    (big : HasBigPluricanonicalSystem K R l) (hl : l ≤ σ s) :
    ∃ t ≥ s, t + 13000 ≤ σ (s + 2940) ∧ Nonempty (SpreadOutFamily σ t 𝔠 Z.x) := by
  -- The small roots `C` over the constants form a point `v` of a small variety `X` over `ℚ`,
  -- generic up to a high level. Its own level `u` is above those of the steps on the fibre. The
  -- family will have the level `t = u + 50`; so `u + 8050 = t + 8000`, `u + 7050 = t + 7000`.
  have absorbs := hσ.id_of_ack
  let C := smallPolyRoots (σ (s + 2400)) (𝔠 : Set K)
  have few : (𝔠 : Set K).ncard ≤ σ.dim s := by simpa using le_of_add_le_right hZ.dim_le
  obtain ⟨u, ⟨le_u : s + 2410 ≤ u, u_le : u ≤ s + 2410 + (8050 + 130) * (𝔠 : Set K).ncard⟩,
      K₀, _, _, X : AffineModel ℚ K₀ C, v : Specialization K₀ K,
      base : X.IsGenericAtLevel σ u (u + 8050) v, values : v ∘ X.x = (↑), -⟩ :=
    AffineModel.exists_isGenericAtLevel_smallPolyRoots absorbs (s := s + 2400)
      (few.trans (by small)) 8050
  -- So `Z` is a general member of a family `Y` over `X`.
  have onto : C ⊆ v '' X.smallFunctions σ u := fun a ha ↦
    ⟨_, base.x_mem ⟨a, ha⟩, congrFun values _⟩
  obtain ⟨𝔠₀, subset : (𝔠₀ : Set K₀) ⊆ X.smallFunctions σ u, image : v '' 𝔠₀ = 𝔠,
      R₀, _, _, Y : AffineModel K₀ R₀ ι 𝔠₀, f : Specialization R₀ R,
      fibre : Y.IsGenericAtLevel σ s (u + 7050) f, above : f.LiesOver v, value : f ∘ Y.x = Z.x,
      member : Y.HasGeneralMember σ s f 𝔠⟩ :=
    hZ.exists_hasGeneralMember absorbs (t := u + 7050) (by omega)
      (base.isGenericUpTo subset_rfl) onto
  -- Hence the generic fibre is geometrically irreducible and of general type, and it has a small
  -- pluricanonical point `ξ`, moduli `τ₀` and covariants `z`.
  have : IsIntegrallyClosedIn K₀ R₀ := member.isIntegrallyClosedIn hσ
  have big₀ : HasBigPluricanonicalSystem K₀ R₀ l := member.hasBigPluricanonicalSystem hσ big hl
  obtain ⟨m, r, ξ, small : IsSmallPluricanonicalPoint σ (s + 1470) m 𝔠₀ ξ Y.parameters⟩ :=
    member.exists_isSmallPluricanonicalPoint hσ big₀ hl
  obtain ⟨τ₀, z, moduli₀ : HasModuli σ (s + 1970) m 𝔠₀ ξ τ₀ z,
      z_small : range z ⊆ Y.smallFunctions σ (s + 1970)⟩ :=
    small.exists_hasModuli absorbs
  -- The moduli are small functions on `X`, so they are small over independent ones `τ` among them.
  have τ₀_small : τ₀ ⊆ X.smallFunctions σ (u + 20) :=
    fun a ha ↦ mem_smallPolyRoots_of_subset_smallPolyRoots absorbs (moduli₀.small ha) subset
  obtain ⟨q, τ, independent : AlgebraicIndependent ℚ τ, among : range τ ⊆ τ₀,
      root : τ₀ ⊆ smallPolyRoots (σ (u + 30)) (range τ)⟩ :=
    (base.mono le_self_add).exists_algebraicIndependent_subset τ₀_small
  -- The `τ` are moduli of level `u + 50`, and the family has this level.
  have moduli : HasModuli σ (u + 50) m 𝔠₀ ξ (range τ) z :=
    moduli₀.of_subset absorbs among (by omega) root
  -- It is bounded since `u - s` is at most a constant times the number of constants.
  have room : u + 50 + 13000 ≤ σ (s + 2940) := calc
    _ ≤ s + 2410 + (8050 + 130) * σ.dim s + 50 + 13000 := by grw [u_le, few]
    _ ≤ _ := by small [show 13000 ≤ σ (s + 20) by small]
  -- All other bounds hold at levels below `u + 50`, so they persist at this level.
  exact ⟨u + 50, by omega, room, ⟨{
    K₀, X, v, 𝔠₀, R₀, Y, f, m, r, ξ, q, τ, z
    above, image, value, moduli, independent
    subset := subset.trans (X.smallFunctions_mono le_self_add)
    base := base.mono le_self_add
    fibre := fibre.mono (by omega)
    adjoin_x := Z.adjoin_x
    basis := value ▸ member.basis
    ξ_mem a := Y.smallFunctions_mono (by omega) (small.subset_smallPolyRoots ⟨a, rfl⟩)
    z_mem a := Y.smallFunctions_mono (by omega) (z_small ⟨a, rfl⟩), .. }⟩⟩

/-! ### Lifts of points -/

namespace SpreadOutFamily

variable (𝓕 : SpreadOutFamily σ t 𝔠 x) {L : Type} [Field L] [Algebra 𝓕.K₀ L]

/-- Let `w` be a point of the member whose parameters satisfy no equation of size (degree and
logarithmic height) `σ t` over the coefficients. Then all its coordinates have equations of
this size over its parameters and the coefficients. -/
theorem mem_smallPolyRoots_of_specializesOver {w : ι → R} (point : SpecializesOver K x w)
    (free : ¬ HasSmallRelation (σ t) (algebraMap K R '' 𝔠) (w ∘ 𝓕.Y.basisIndex)) (a) :
    w a ∈ smallPolyRoots (σ t) (algebraMap K R '' 𝔠 ∪ range (w ∘ 𝓕.Y.basisIndex)) := by
  -- This holds for the generic point `x`. Read its equation as a relation `P` of the parameters and
  -- the coordinate, listed by `j`.
  have root : x a ∈ smallPolyRoots (σ t) (algebraMap K R '' 𝔠 ∪ range (x ∘ 𝓕.Y.basisIndex)) := by
    simpa only [← 𝓕.value] using! 𝓕.value_mem_smallPolyRoots
      (fun _ ↦ 𝓕.fibre.x_mem _) (𝓕.fibre.x_mem a)
  let j (o : Option _) := o.elim a 𝓕.Y.basisIndex
  obtain ⟨P, small, ne, zero⟩ :
      ∃ P ∈ smallPolysOver (σ t) (𝔠 : Set K) _, P ≠ 0 ∧ P.aeval (x ∘ j) = 0 :=
    hasSmallRelation_iff_exists_aeval_eq_zero.1 (hasSmallRelation_optionElim_iff.2 (.inr root))
  -- It holds at `w`, where it is not a relation of the parameters alone.
  have related : HasSmallRelation (σ t) (algebraMap K R '' 𝔠) (w ∘ j) :=
    hasSmallRelation_iff_exists_aeval_eq_zero.2 ⟨P, small, ne, point.comp j P zero⟩
  exact (hasSmallRelation_optionElim_iff.1 related).resolve_left free

/-- **Lifts of points are copies of the generic point.** Let `w` be a point over an extension `L` of
`K₀` whose value at `g` lies on the member. Here `g` extends the point of the base and is defined on
the roots of size (degree and logarithmic height) `σ (t + 157)` over `w` and the coefficients, a
bound above that for the equations of the generic fibre. If the parameters of `w` are independent,
then `w` is the image of the generic point under an embedding of `R₀`. -/
theorem exists_algHom_comp_eq {w : ι → L} {g : Specialization L R} (above : g.LiesOver 𝓕.v)
    (tame : g.IsGenericUpTo (σ (t + 157)) (algebraMap 𝓕.K₀ L '' 𝓕.𝔠₀ ∪ range w))
    (point : SpecializesOver K x (g ∘ w))
    (independent : AlgebraicIndependent 𝓕.K₀ (w ∘ 𝓕.Y.basisIndex)) :
    ∃ e : 𝓕.R₀ →ₐ[𝓕.K₀] L, e ∘ 𝓕.Y.x = w := by
  -- The equations of the generic fibre pass to the member, to the value of `w`, and back to `w`.
  have := Fintype.ofFinite ι
  have fibre := 𝓕.fibre
  set Y := 𝓕.Y
  have family : IsSmallFamily σ (t + 7) (𝓕.𝔠₀ : Set 𝓕.K₀) (range Y.x) :=
    fibre.isSmallFamily fibre.absorbs (range_subset_iff.2 fibre.x_mem)
  have to_w : SpecializesOver 𝓕.K₀ Y.x w :=
    family.specializesOver_of_liesOver fibre.absorbs (card := by small [fibre.card_le])
      (base := 𝓕.isGenericUpTo_base) 𝓕.above above
      (defined := fun a ↦ fibre.mem_domain (fibre.x_mem a)) tame
      (values := by rwa [𝓕.value])
  -- The dimension does not drop, so this specialisation is generic.
  have dim_le : pointDim 𝓕.K₀ Y.x ≤ pointDim 𝓕.K₀ w := by
    rw [pointDim, Y.adjoin_x, topEquiv.trdeg_eq, Y.basis.trdeg_eq_fintypeCard]
    exact_mod_cast independent.card_le_pointDim
  exact to_w.exists_algHom_comp_eq (to_w.symm_of_pointDim_le dim_le) Y.adjoin_x

/-- The parameters of a fibre power of the family: the coefficients, and the parameters of the
copies `e i` of the generic fibre. -/
abbrev parameters (e : I → 𝓕.R₀ →ₐ[𝓕.K₀] L) : Set L :=
  fibrePowerParameters 𝓕.𝔠₀ 𝓕.Y.parameters e

/-- **Points without small relations lift to independent generic points.** Take at most
`σ (t + 211)` points `p i` of the member whose parameters jointly satisfy no equation of size
(degree and logarithmic height) `σ (t + 7120)` over the coefficients. They are the values of
independent copies of the generic point of the generic fibre, at a point `g` above that of the base,
and `g` is defined on the roots of size `σ (t + 7000)` over the parameters. -/
theorem exists_isFibrePower [Finite I] (few : Nat.card I ≤ σ (t + 211)) {p : I → ι → R}
    (points : ∀ i, SpecializesOver K x (p i))
    (free : ¬ HasSmallRelation (σ (t + 7120)) (algebraMap K R '' 𝔠)
      (uncurry (p · ∘ 𝓕.Y.basisIndex))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra 𝓕.K₀ L) (e : I → 𝓕.R₀ →ₐ[𝓕.K₀] L)
      (g : Specialization L R), IsFibrePower 𝓕.K₀ e ∧ g.LiesOver 𝓕.v ∧
        (∀ i a, g (e i (𝓕.Y.x a)) = p i a) ∧ g.IsGenericUpTo (σ (t + 7000)) (𝓕.parameters e) := by
  -- Lift all points at once, as one point of a variety `W` over `K₀` whose parameters are those of
  -- the points. Each lift has independent parameters, so it is a copy of the generic point.
  -- Let `T` list the parameters of all points. All coordinates are small over them.
  have hσ := 𝓕.base.absorbs
  set Y := 𝓕.Y
  obtain ⟨_, ⟨number⟩⟩ := Finite.exists_equiv_fin (I × Fin Y.n)
  let T := Prod.map id Y.basisIndex ∘ number.symm
  have root (i a) :
      p i a ∈ smallPolyRoots (σ (t + 220)) (algebraMap K R '' 𝔠 ∪ range (uncurry p ∘ T)) := by
    have single : ¬ HasSmallRelation (σ t) (algebraMap K R '' 𝔠) (p i ∘ Y.basisIndex) :=
      fun related ↦ free <|
        .of_comp (e := (i, ·)) (related.mono (by small) le_rfl) (Prod.mk_right_injective i)
    have listed : range (p i ∘ Y.basisIndex) ⊆ range (uncurry p ∘ T) :=
      range_subset_iff.2 fun j ↦ ⟨number (i, j), by simp [T]⟩
    exact smallPolyRoots_mono (by small) (by grw [listed])
      (𝓕.mem_smallPolyRoots_of_specializesOver (points i) single a)
  -- Hence the points lift to the coordinates `w` of a variety `W` over `K₀` with the parameters
  -- `T`.
  have card : Nat.card (I × ι) + 𝓕.𝔠₀.card ≤ σ.dim (t + 220) := by
    simpa using by small [le_of_add_le_left 𝓕.fibre.dim_le, le_of_add_le_right 𝓕.fibre.dim_le]
  rw [← 𝓕.image] at root free
  obtain ⟨L, _, _, W, g, tame : W.IsGenericAtLevel σ (t + 220) (t + 7000) g, above,
      values : g ∘ W.x = uncurry p, rfl, index : W.basisIndex = T⟩ :=
    AffineModel.exists_isGenericAtLevel_liesOver hσ (t := t + 7000) 𝓕.isGenericUpTo_base card
      (p := uncurry p) (T := T) (Prod.rec root)
      fun related ↦ free (.of_comp related number.symm.injective)
  let w := curry W.x
  have parameters : W.parameters ∘ number = uncurry (w · ∘ Y.basisIndex) := by
    ext ⟨_, _⟩
    simp [index, w, T]
  have independent : AlgebraicIndependent 𝓕.K₀ (uncurry (w · ∘ Y.basisIndex)) := by
    rw [← parameters]
    exact W.basis.1.comp _ number.injective
  -- The lifts are copies of the generic point.
  have copy (i) : ∃ e : 𝓕.R₀ →ₐ[𝓕.K₀] L, e ∘ Y.x = w i :=
    have on_member : SpecializesOver K x (g ∘ w i) :=
      (congr($values ∘ (i, ·)) : g ∘ w i = p i) ▸ points i
    have generic : g.IsGenericUpTo (σ (t + 157)) (algebraMap 𝓕.K₀ L '' 𝓕.𝔠₀ ∪ range (w i)) :=
      tame.isGenericUpTo (W.union_range_subset_smallFunctions fun _ ↦ tame.x_mem _)
    𝓕.exists_algHom_comp_eq above generic on_member
      (independent.comp (i, ·) (Prod.mk_right_injective i))
  choose e he using copy
  -- The copies generate `L`, and their parameters are those of `W`.
  have coordinate (i a) : e i (Y.x a) = W.x (i, a) := congrFun (he i) a
  have generate : range W.x ⊆ ⋃ i, range (e i) := by simp [range_subset_iff, ← coordinate]
  have same : (w · ∘ Y.basisIndex) = fun i ↦ e i ∘ Y.parameters :=
    funext fun i ↦ congr($(he i) ∘ Y.basisIndex).symm
  rw [same] at parameters independent
  have isFree : IsFreeFamily 𝓕.K₀ e := .of_isTranscendenceBasis Y.basis independent
  have power : IsFibrePower 𝓕.K₀ e := ⟨eq_top_mono (adjoin.mono _ _ _ generate) W.adjoin_x, isFree⟩
  have among : 𝓕.parameters e ⊆ algebraMap 𝓕.K₀ L '' 𝓕.𝔠₀ ∪ range W.parameters :=
    union_subset_union (by simp) (range_subset_iff.2 fun c ↦ ⟨number c, congrFun parameters c⟩)
  exact ⟨L, _, _, e, g, power, above, by simpa [coordinate] using congrFun values,
    tame.generic.mono le_rfl among⟩

end SpreadOutFamily

variable (σ t 𝔠 x) in
/-- *Spread-out points*: rational points of the member of a spread-out family, the *old* points
`some i`, and its generic point, the *new* point `none`, seen as values of independent generic
points of the generic fibre. There are `σ (t + 210)` old points, enough for the fibre power theorem.
The generic points generate the function field `L` of a fibre power, and the values are taken at a
point `g` of it that lies on no small hypersurface.
```
             e i       g
  K₀  ⊆  R₀  ⟶  L  ⇢  R  ⊇  K
```
Here `e i` reads a function on the fibre at the generic point `i`, and `g` evaluates; so
`g ∘ e i` evaluates it at the point `i` of the member. For points `(xᵢ, yᵢ)` on the curve above, `L`
has one pair `(Xᵢ, Yᵢ)` for each point, `e i` puts `Xᵢ`, `Yᵢ` for `X`, `Y`, and `g` puts the numbers
for the letters. The generic point is put among the points because the cross-ratios of all points
then generate `R` over `K`, so that their equations give a model of `R`. -/
structure SpreadOutPoints : Type 1 extends SpreadOutFamily σ t 𝔠 x where
  /-- The field that independent copies of `R₀` generate over `K₀`. -/
  L : Type
  [fieldPower : Field L]
  [algebraPower : Algebra K₀ L]
  /-- The copies of the generic fibre. -/
  e : Option (Fin (σ (t + 210))) → R₀ →ₐ[K₀] L
  /-- The point of the fibre power, as evaluation of functions. -/
  g : Specialization L R
  /-- The copies are independent and generate `L`. -/
  power : IsFibrePower K₀ e
  /-- All functions with an equation of size `σ (t + 7000)` over the parameters have values. -/
  tame : g.IsGenericUpTo (σ (t + 7000)) (toSpreadOutFamily.parameters e)
  /-- The new point is the generic point of the member: evaluation there is the restriction `f`. -/
  comp_none : g ∘ e none = f
  /-- The parameters of the old points have their values in `K`. -/
  rational : g '' toSpreadOutFamily.parameters (e ∘ some) ⊆ range (algebraMap K R)

attribute [instance] SpreadOutPoints.fieldPower SpreadOutPoints.algebraPower

instance (𝓕 : SpreadOutPoints σ t 𝔠 x) : CharZero 𝓕.L := Algebra.charZero_of_charZero 𝓕.K₀ _

/-- **Spreading out rational points.** Let each hypersurface of degree at most `σ (t + 7130)`
through the rational points of the member of a family contain the member. Then many of these points
and the generic point are values of independent generic points of the generic fibre
(`SpreadOutPoints`). -/
theorem SpreadOutFamily.nonempty_spreadOutPoints (𝓕 : SpreadOutFamily σ t 𝔠 x)
    (dense : IsDenseUpToDegree K (σ (t + 7130)) x (rationalPoints K x)) :
    Nonempty (SpreadOutPoints σ t 𝔠 x) := by
  -- There are many rational points `q` whose parameters have no small relation.
  let I := Fin (σ (t + 210))
  have count : (𝔠 : Set K).ncard + Nat.card I * Fintype.card (Fin 𝓕.Y.n) ≤ σ (t + 7120) := by
    grw [← 𝓕.image, ncard_image_le]
    simpa [I] using by small [𝓕.moduli.n_le, le_of_add_le_right 𝓕.fibre.dim_le]
  obtain ⟨q : I → ι → K, points : ∀ i, q i ∈ rationalPoints K x,
      general : ¬ HasSmallRelation (σ (t + 7120)) (𝔠 : Set K) (uncurry (q · ∘ 𝓕.Y.basisIndex))⟩ :=
    dense.exists_not_hasSmallRelation 𝓕.base.absorbs 𝓕.basis.1 𝔠.finite_toSet count
  -- Add the generic point. Its parameters are independent over `K`, so those of the family `p` have
  -- no small relation either, and `p` lifts to copies `e` of the generic fibre.
  let p (o : Option I) : ι → R := o.elim x (algebraMap K R ∘ q ·)
  have on_member : ∀ o, SpecializesOver K x (p o)
    | none => .refl _
    | some i => .trans (points i) (.algHom_comp _ (Algebra.ofId K R))
  have free : ¬ HasSmallRelation (σ (t + 7120)) (algebraMap K R '' 𝔠)
      (uncurry (p · ∘ 𝓕.Y.basisIndex)) := fun related ↦ by
    obtain among_q | at_generic := related.uncurry_option
    · exact general ((hasSmallRelation_map_iff (algebraMap K R).injective).1 among_q)
    · exact at_generic.not_algebraicIndependent (by simp [p, range_subset_iff]) 𝓕.basis.1
  obtain ⟨L, _, _, e : Option I → 𝓕.R₀ →ₐ[𝓕.K₀] L, g : Specialization L R,
      power : IsFibrePower 𝓕.K₀ e, liesOver : g.LiesOver 𝓕.v,
      value : ∀ o a, g (e o (𝓕.Y.x a)) = p o a,
      tame : g.IsGenericUpTo (σ (t + 7000)) (𝓕.parameters e)⟩ :=
    𝓕.exists_isFibrePower (by simpa [I] using by small) on_member free
  -- The coefficients and the coordinates of the old points have their values in `K`.
  have rational : g '' 𝓕.parameters (e ∘ some) ⊆ range (algebraMap K R) := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩ | ⟨⟨i, j⟩, rfl⟩, rfl⟩
    · exact ⟨_, (liesOver c ((𝓕.isGenericUpTo_base le_rfl).subset hc)).2.symm⟩
    · exact ⟨_, (value (some i) _).symm⟩
  -- Evaluation at the new point restricts to the member. It replaces the restriction `𝓕.f`, and
  -- all other data of the family stay.
  let f : Specialization 𝓕.R₀ R := g.comp (ofRingHom (e none).toRingHom)
  have above : f.LiesOver 𝓕.v := fun a ha ↦ by
    simpa [f, Specialization.comp] using liesOver a ha
  have fibre : 𝓕.Y.IsGenericAtLevel σ t (t + 7000) f := { 𝓕.fibre with
    generic a ha := ⟨trivial, tame (map_mem_smallPolyRoots_fibrePowerParameters e none ha)⟩ }
  exact ⟨{ 𝓕 with
    L, e, g, f, above, fibre, power, tame, rational
    value := funext (value none)
    comp_none := rfl, .. }⟩

end Shafarevich
