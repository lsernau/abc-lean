import Lib.Birational.Effective.Theorem
import Lib.Projective.IntegralModel
import New.Faltings.Shafarevich.ModuliHeight
import Lib.Pluricanonical.Moduli.Theorem
import New.Faltings.Shafarevich.GeneralType.GaloisDescent
import New.GeneralType.UniformBounds.SpreadOutFamily

/-!
# A small birational equation for a variety of general type

This file proves the height bound behind the effective Shafarevich theorem for varieties of general
type; *scale*, *level*, *small* and *low* are as in the glossary of `GaloisDescent`. Let `K` be a
number field and `R / K` the function field of a variety of general type with good reduction outside
`S` (`HasSmoothReduction`). The main theorem, `Shafarevich.exists_isBoundedHypersurfaceModel`
at the end, says that `R` is the function field of a hypersurface of bounded degree with low
coefficients. `Count` and `Main` use it. The proof has four steps.

1. The coefficients of the equations, however high, are a point of a small variety over `ℚ` that
   lies on no small hypersurface of it. So the variety is a fibre of a family of bounded size over
   `ℚ` (`SpreadOutFamily`). By effective bigness the generic fibre has a small birational
   pluricanonical image (`exists_spreadOutFamily`).
2. The moduli `τ` are functions on the base that determine this image up to projective equivalence
   and finitely many choices. By the theorem of Viehweg and Zuo, in the generality of Popa and
   Schnell, they carry a logarithmic tensor, so good reduction makes their values low
   (`SpreadOutFamily.moduli_mem_lowNumbersOfLevel`).
3. Low moduli and good reduction give few small pluricanonical forms that span all over `K`
   (`HasModuli.exists_span_eq_pluriforms`, in `GaloisDescent`).
4. These forms generate `R`, and a primitive element among their combinations gives the equation
   (`SpreadOutFamily.exists_isHypersurfaceModel_of_mem_lowNumbersOfLevel`).
-/

open NumberField IsDedekindDomain FunctionField Module Set Size MvPolynomial
open IntermediateField hiding map
open ProjectiveIdeal

namespace Shafarevich

variable {K R : Type} [Field K] [NumberField K] [Field R] [Algebra K R] {σ : GrowthScale}
    {s t e n : ℕ}

/-- A *bounded hypersurface model*: the field `R` is the function field of the affine hypersurface
`χ = 0` over `K`, with generic point `t`, where `χ` has at most `σ e` variables, degree at most
`σ e` and coefficients of absolute height at most `([K : ℚ] + 2) ^ σ e * cond S`. As `χ` determines
`R`, Northcott's theorem bounds the number of fields with such a model. -/
structure IsBoundedHypersurfaceModel (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : GrowthScale)
    (e : ℕ) (t : Fin (n + 1) → R) (χ : MvPolynomial (Fin (n + 1)) K) : Prop where
  /-- The coordinates `t` generate `R` over `K`. -/
  adjoin_eq_top : adjoin K (range t) = ⊤
  ne_zero : χ ≠ 0
  /-- `χ` generates the ideal of the relations of `t`. -/
  aeval_eq_zero_iff (P) : aeval t P = 0 ↔ χ ∣ P
  card_le : n + 1 ≤ σ e
  totalDegree_le : χ.totalDegree ≤ σ e
  coeff_mem (α) : χ.coeff α ∈ lowNumbersOfLevel S σ e

/-! ### The values of the moduli

A family `𝓕 : SpreadOutFamily σ t C x`, defined in `New.GeneralType.UniformBounds.SpreadOutFamily`,
has the given variety, with the generic point `x` and the coefficients `C ⊆ K`, as a member.
* The base has the function field `K₀` and the model `X` over `ℚ`. The specialization `v` from `K₀`
  to `K` evaluates functions at the point below the member; it sends the finite set `𝔠₀` onto `C`.
* The generic fibre has the function field `R₀ / K₀`, the model `Y` with the coefficients `𝔠₀`, and
  the pluricanonical point `ξ`: the ratios of a basis of the `r`-dimensional space of forms of
  weight `m`. The specialization `f` from `R₀` to `R` extends `v` and sends the coordinates of `Y`
  to `x`.
* The level `t` bounds the base, and the generic fibre over the base.
* The moduli `τ` lie in `K₀` and are independent over `ℚ`, and `z` is a transcendence basis of
  `R₀ / K₀` (`HasModuli`). Cross ratios (`crossRatio`) are the projective invariants of points of
  `ℙ^(r - 1)`, quotients of products of determinants. Those of independent generic points of the
  pluricanonical image are small over `τ` and the values of `z` at the points; conversely, if the
  points are many, `τ` and these values are small over the cross ratios. Such `z` exist
  (`IsSmallPluricanonicalPoint.exists_hasModuli`) because a variety of general type has finitely
  many birational automorphisms: given the moduli, the cross ratios of many points determine each
  point up to finitely many choices.

For example, let the member be the curve `y² = f(x) = a₀ + ⋯ + a₆ x⁶` of genus two, where the `aⱼ`
have no small relation. Then `C = {a₀, …, a₆}`, `K₀ = ℚ(A₀, …, A₆)`, the field `R₀` is that of
`Y² = ∑ Aⱼ Xʲ`, and `f` puts `aⱼ`, `x`, `y` for the letters. For `m = 3` the point `ξ` is
`(1, X, X², X³, Y)`. The model for `τ` is Igusa's three absolute invariants. The function `X` cannot
serve as `z`, as a change of coordinate `X ↦ X + c` keeps all cross ratios. A model for `z` is
`H³ / (I₂ f⁴)`, where `H` is the Hessian of the sextic and `I₂` its invariant of degree two. -/

namespace SpreadOutFamily

open Function Matrix Uniform

variable {N : ℕ} {C : Finset K} {x : Fin N → R} (𝓕 : SpreadOutFamily σ t C x)

section Equations

variable {κ : Type} {D : ℕ} (size : N + D ≤ σ t)
include size

omit [NumberField K] in
/-- **Smooth equations of the member make the generic fibre a smooth model.** The family `𝓕` has a
base with function field `K₀`, and the variety with generic point `x` is its member over the point
at which `v` evaluates functions. Let `y₀ j` be forms of degree `D` in `N` variables, `N + D ≤ σ t`,
with coefficients among the coefficients `𝔠₀ ⊆ K₀` of the generic fibre `Y`. Let `x` have a
coordinate `1` and satisfy the forms `v ∘ y₀ j`. If the forms `y₀ j` are integral over a valuation
ring `O` of `K₀` and satisfy the Jacobian criterion in the dimension of `Y` there, then the
coordinates of `Y` give a smooth projective model over `O`. -/
theorem isSmoothModel_of_definesSmoothSystemOver {y₀ : κ → Form 𝓕.K₀ N D}
    (mem : ∀ j α, y₀ j α ∈ 𝓕.𝔠₀) (one : 1 ∈ range x)
    (zero : ∀ j, aeval x (Form.poly (𝓕.v ∘ y₀ j)) = 0) {O : ValuationSubring 𝓕.K₀}
    (smooth : DefinesSmoothSystemOver (𝓕.Y.n + 1) O y₀) : IsSmoothModel O 𝓕.Y.n 𝓕.Y.x := by
  -- The forms vanish on the generic fibre too.
  -- The restriction `f` to the member keeps small relations among small functions. It sends the
  -- coefficients `y₀` to their values and the coordinates to `x`.
  let G := pairs (uncurry y₀) (𝓕.v ∘ uncurry y₀)
  have alike : SameSmallRelations (σ (t + 2))
      (Prod.map (algebraMap _ _) (algebraMap K R) '' G ∪ pairs 𝓕.Y.x x) := by
    refine (𝓕.fibre.sameSmallRelations (r' := t)).mono le_rfl ?_
    rintro _ (⟨_, ⟨⟨j, α⟩, rfl⟩, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, mem_smallPolyRoots_of_mem (.inl ⟨_, mem j α, rfl⟩),
        Prod.ext rfl (𝓕.value_algebraMap (mem_smallPolyRoots_of_mem (mem j α)))⟩
    · exact ⟨_, 𝓕.fibre.x_mem j, Prod.ext rfl (congrFun 𝓕.value j)⟩
  -- The equation `x b = 1` is small, so it holds on the generic fibre.
  have one₀ : 1 ∈ range 𝓕.Y.x := one.imp fun b ↦ (alike.eq_one_iff (.inr ⟨b, rfl⟩)).2
  -- So do the forms: pair their coefficients with the values, to small forms `P` over `K₀ × K`.
  have zero₀ (j) : aeval 𝓕.Y.x (y₀ j).poly = 0 := by
    let P := Form.poly fun α ↦ (y₀ j α, 𝓕.v (y₀ j α))
    have small : P ∈ smallPolysOver (σ (t + 2)) G (Fin N) :=
      Form.poly_mem_smallPolysOver size fun α ↦ ⟨(j, α), rfl⟩
    have same : aeval 𝓕.Y.x (P.map (.fst ..)) = 0 ↔ aeval x (P.map (.snd ..)) = 0 :=
      sameSmallRelations_image_algebraMap_union_pairs.1 alike P small
    rw [Form.map_poly, Form.map_poly] at same
    exact same.2 (zero j)
  exact smooth.isSmoothModel zero₀ one₀ 𝓕.Y.adjoin_x
    (by simpa using 𝓕.Y.basis.1.cardinalMk_le_trdeg)

/-- **The values of the moduli have small height.** Let the point `x` have a coordinate `1` and
satisfy forms `y j` of degree `D` in `N` variables, `N + D ≤ σ t`, with coefficients in `C`, and let
these forms satisfy the Jacobian criterion at each prime outside `S`. Let the scale `σ`
absorb `ack 4`. Then the values of the moduli `τ` are low, of absolute height at most
`([K : ℚ] + 2) ^ σ (t + 9000) * cond S`, where `cond S` is `1 + log |disc K|` plus the sum of the
`log N(𝔭)` over `S`. This is the height bound for functions that carry a tensor with logarithmic
poles, applied to the tensor of Viehweg and Zuo, whose poles lie where the family degenerates. -/
theorem moduli_mem_lowNumbersOfLevel [Finite κ] {y : κ → Form K N D} (mem : ∀ j α, y j α ∈ C)
    (one : 1 ∈ range x) (zero : ∀ j, aeval x (y j).poly = 0) (hσ : σ.Absorbs (ack 4))
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (good : ∀ 𝔭 ∉ S, DefinesSmoothSystemOver (𝓕.Y.n + 1) 𝔭.valuationRing y) (l) :
    𝓕.v (𝓕.τ l) ∈ lowNumbersOfLevel S σ (t + 9000) := by
  -- The values are low by the height bound for small moduli (in `ModuliHeight`). It asks for a
  -- small model of the base with a point, for equations, and for a logarithmic tensor on the
  -- moduli.
  have absorbs := hσ.id_of_ack
  -- The coefficients of `y` are the values of coefficients `y₀` of the generic fibre.
  have lift (j α) : ∃ a ∈ 𝓕.𝔠₀, 𝓕.v a = y j α := 𝓕.image.ge (mem j α)
  choose y₀ mem₀ value using lift
  obtain rfl : (𝓕.v ∘ y₀ ·) = y := funext₂ value
  set X := 𝓕.X
  set v := 𝓕.v
  -- All is measured at level `t + 5000`, where `v` is generic with a margin of `3000`.
  have tame : X.IsGenericAtLevel σ (t + 5000) (t + 8000) v := 𝓕.base.mono (by omega)
  have coefficients : ↑𝓕.𝔠₀ ⊆ X.smallFunctions σ t := 𝓕.subset
  -- The moduli are small over the coefficients, so they are small functions on `X`.
  have τ_small : range 𝓕.τ ⊆ X.smallFunctions σ (t + 5000) := fun a ha ↦
    mem_smallPolyRoots_of_subset_smallPolyRoots absorbs (𝓕.moduli.small ha) coefficients
  -- The equations have small coefficients. The boundary `Δ` is where they are singular; their
  -- values at `v` are singular only at the primes of `S`.
  let Δ : Set (ValuationSubring 𝓕.K₀) := {O | ¬ DefinesSmoothSystemOver (𝓕.Y.n + 1) O y₀}
  have meets : X.MeetsBoundaryOnlyAt σ (t + 5000) Δ v S :=
    𝓕.base.meetsBoundaryOnlyAt_singular size (coefficients <| mem₀ · ·) (le := by omega) good
  -- The `τ` carry a Viehweg–Zuo tensor of logarithmic forms (`HasViehwegZuoSheaf`) in few factors,
  -- and `Δ` misses the valuation rings that contain all small functions.
  have smooth (O) (off : O ∉ Δ) : IsSmoothModel O 𝓕.Y.n 𝓕.Y.x :=
    𝓕.isSmoothModel_of_definesSmoothSystemOver size mem₀ one zero (of_not_not off)
  obtain ⟨d, d_le, tensor⟩ : ∃ d ≤ σ (t + 200) * 𝓕.Y.n, HasViehwegZuoSheaf ℚ Δ 𝓕.τ d :=
    𝓕.moduli.viehweg_zuo 𝓕.independent absorbs X.fg smooth
  have factors : d ≤ σ (t + 5000) := by
    have n_le : 𝓕.Y.n ≤ σ t := 𝓕.moduli.n_le
    grw [d_le]
    small
  have small : X.IsAlgebraicOverTensorRatios σ (t + 5000) Δ 𝓕.τ :=
    tame.isAlgebraicOverTensorRatios_of_hasViehwegZuoSheaf hσ τ_small 𝓕.independent
      meets.hasPolesAlong tensor factors
  -- The moduli have level `t + 5000`, and the height bound costs `4000` more.
  exact tame.moduli_mem_lowNumbersOfLevel hσ meets small l

end Equations

/-- **Moduli of small height give a small birational equation.** Let `R` have étale charts over
the primes outside `S` (`good`), and let the `l`-canonical map be generically finite, `l ≤ σ t`. Let
`K` be algebraically closed in `R`, and let the scale `σ` absorb `ack 4`. Let the values of the
moduli `τ` have absolute height at most `([K:ℚ] + 2) ^ σ (t + 9000) * cond S`. Then `R` is the
function field of a hypersurface over `K` of degree at most `σ e`, with coefficients of height at
most `([K:ℚ] + 2) ^ σ e * cond S`, for any `e ≥ t + 13000` (a crude count of steps). -/
theorem exists_isHypersurfaceModel_of_mem_lowNumbersOfLevel [IsIntegrallyClosedIn K R]
    (hσ : σ.Absorbs (ack 4)) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (good : ∀ 𝔭 ∉ S, HasLocalCoordinates 𝔭.valuationRing R 𝓕.Y.n) {l : ℕ}
    (big : HasBigPluricanonicalSystem K R l) (l_le : l ≤ σ t)
    (low : ∀ j, 𝓕.v (𝓕.τ j) ∈ lowNumbersOfLevel S σ (t + 9000)) (le : t + 13000 ≤ e) :
    ∃ (w : Fin (𝓕.Y.n + 1) → R) (χ : MvPolynomial _ K), IsBoundedHypersurfaceModel S σ e w χ := by
  -- The values `z'` of `z` are a transcendence basis. The forms of the small weight `m` are spanned
  -- by few `u` that are small over them and low numbers.
  have absorbs := hσ.id_of_ack
  have : CharZero R := Algebra.charZero_of_charZero K R
  set n := 𝓕.Y.n
  let z' := 𝓕.f ∘ 𝓕.z
  have basis : IsTranscendenceBasis K z' := 𝓕.isTranscendenceBasis_value
  have n_le : n ≤ σ t := 𝓕.moduli.n_le
  let m := (n + 2) * l + 1
  have m_le : m ≤ σ (t + 9000) := by small
  obtain ⟨r, few : r ≤ σ (t + 11420), u, spans : Submodule.span K (range u) = pluriforms K z' m,
      u_small⟩ :=
    𝓕.moduli.exists_span_eq_pluriforms hσ
      (tame := 𝓕.fibre.isGenericUpTo (𝓕.Y.union_range_subset_smallFunctions 𝓕.z_mem))
      (value := fun _ ↦ 𝓕.value_algebraMap)
      (top := 𝓕.adjoin_comp_eq_top) basis good (le := by omega) (forall_mem_range.2 low) m_le
  -- The canonical map is birational in this weight, so the `u` generate `R`.
  have birational : IsBirationalSystem K (pluriforms K z' m : Set R) :=
    (big.exists_ne_zero_and_isBirationalSystem basis).2
  have generate : adjoin K (range u) = ⊤ := (birational.of_subset_span spans.ge).adjoin_eq_top
  -- Let `w` consist of a small primitive element over `K(z')` and of `z'`.
  obtain ⟨θ, -, root, contains : adjoin K (range u) ≤ adjoin K (insert θ (range z'))⟩ :=
    exists_primitive_element_mem_smallPolyRoots (finite_range u) (by small)
      (range_subset_iff.2 u_small)
  have primitive : adjoin K (insert θ (range z')) = ⊤ := eq_top_mono contains generate
  let w : Fin (n + 1) → R := Fin.cons θ z'
  obtain ⟨χ, irreducible, degree, coeff_mem, minimal : ∀ Q, aeval w Q = 0 ↔ χ ∣ Q⟩ :=
    exists_small_irreducible_relation absorbs (w := w) (by small) (e := (finSuccEquiv n).symm)
      basis.1 root
  -- The coefficients of its minimal equation `χ` are small over low numbers, so low.
  have coeff_low (α) : χ.coeff α ∈ lowNumbersOfLevel S σ e :=
    mem_lowNumbersOfLevel_of_mem_smallPolyRoots subset_rfl (coeff_mem α)
  have card : n + 1 ≤ σ (t + 9000) := by small
  exact ⟨w, χ, by rwa [Fin.range_cons], irreducible.ne_zero, minimal,
    card.trans (σ.mono (by omega)), degree.trans (σ.mono (by omega)), coeff_low⟩

end SpreadOutFamily

/-! ### A small equation -/

/-- **An integral model of general type has a small birational equation.** Let the generators `x`
of `R / K`, one of which is `1`, be a zero of forms `y i` of degree `D` in `N` variables,
as many as there are monomials of degree `D`.
Let these forms be integral and satisfy the Jacobian criterion at the primes outside `S`, and
let `R / K` have dimension `n` and general type (`IsOfLogGeneralType` with no boundary), with `K`
algebraically closed in `R`. Let `σ` be a sequence of bounds that grows at each step by at least
`ack 6`, with `N + D ≤ σ s`, and let `e = σ (s + 2955)`; the offset is a crude count of steps.
Then `R` is the function field of a hypersurface over `K` of degree at most
`σ e`, with coefficients of absolute height at most `([K : ℚ] + 2) ^ σ e * cond S`, where
`cond S = 1 + ∑_{v ∈ S} log N v + log |D_K|`.

The level `e` is a value of `σ`, so the bounds have `σ` twice. The reason is step 1: the
base is found by cutting with small equations, up to one for each of the coefficients, whose number
is only bounded by a value of `σ`, and each cut costs a fixed number of levels. The row `ack 6`, in
place of `ack 4`, is needed for effective bigness. -/
theorem exists_isBoundedHypersurfaceModel_of_definesSmoothSystemOver [IsIntegrallyClosedIn K R]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {N D : ℕ} {x : Fin N → R}
    (top : adjoin K (range x) = ⊤) (dim : Algebra.trdeg K R = n)
    {y : Exponent N D → Form K N D} (one : 1 ∈ range x)
    (zero : ∀ i, aeval x (y i).poly = 0)
    (smooth : ∀ 𝔭 ∉ S, DefinesSmoothSystemOver (n + 1) 𝔭.valuationRing y)
    (general : IsOfLogGeneralType K R) (hσ : σ.Absorbs (ack 6)) (degree : N + D ≤ σ s) :
    ∃ (w : Fin (n + 1) → R) (χ : MvPolynomial (Fin (n + 1)) K),
      IsBoundedHypersurfaceModel S σ (σ (s + 2955)) w χ := by
  -- The variety is a fibre of a bounded family over `ℚ`. Good reduction makes the values of the
  -- moduli of this family low, and low moduli give the equation.
  classical
  have strong : σ.Absorbs (ack 4) := hσ.of_ack_le (by norm_num)
  have absorbs := strong.id_of_ack
  have : CharZero R := Algebra.charZero_of_charZero K R
  -- The point `x` is a small model `Z` over the coefficients `C`, as the system is smooth over `K`.
  let C := Finset.univ.image (Function.uncurry y)
  obtain ⟨Z, rfl⟩ := AffineModel.exists_x_eq top C
  obtain rfl : Z.n = n := by simpa [Z.basis.trdeg_eq_fintypeCard] using dim
  have level : Z.IsSmallModel σ (s + 15) := by
    obtain ⟨𝔭, off⟩ := S.exists_notMem
    -- The `N` coordinates and the coefficients, one for each pair of exponents, are few.
    have few : Nat.card (Fin N) + C.card ≤ σ.dim (s + 15) := by
      grw [Finset.card_image_le, Finset.card_univ, Fintype.card_prod, Nat.card_fin]
      small [card_exponent_le absorbs degree]
    have root (i) :
        Z.x i ∈ smallPolyRoots (σ (s + 15)) (algebraMap K R '' C ∪ range Z.parameters) := by
      rw [Fintype.coe_image_univ]
      exact mem_smallPolyRoots_of_definesSmoothSystem
        (smooth 𝔭 off).isSmooth zero one absorbs degree
        Z.basis.1 i
    exact ⟨few, root⟩
  -- The canonical map is generically finite in a small weight `l`.
  have n_le : Z.n ≤ σ s := Z.n_le_card.trans (by simpa using le_of_add_le_left degree)
  obtain ⟨l, l_le_ack : l ≤ ack 6 (Z.n + 3), big : HasBigPluricanonicalSystem K R l⟩ :=
    general.exists_hasBigPluricanonicalSystem dim.le
  have l_le : l ≤ σ (s + 5) := by
    have absorbed : ack 6 (Z.n + 3) ≤ σ.dim (s + 3) := hσ (s + 2) _ (by small)
    small [l_le_ack.trans absorbed]
  -- Spread `Z` out at a level `t`, to a family `𝓕`. The later estimates stay below `t + 13000`,
  -- hence below `σ (s + 2955)`.
  obtain ⟨t, le_t : s + 15 ≤ t, below : t + 13000 ≤ σ (s + 2955),
      ⟨𝓕 : SpreadOutFamily σ t C Z.x⟩⟩ :=
    exists_spreadOutFamily level strong big (by small)
  have same : Z.n = 𝓕.Y.n := by simpa using Z.basis.cardinalMk_eq 𝓕.basis
  rw [same] at smooth dim ⊢
  -- The equations are smooth outside `S`, so the moduli of the family have low values.
  have in_C (i α) : y i α ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ (i, α))
  have low (j) : 𝓕.v (𝓕.τ j) ∈ lowNumbersOfLevel S σ (t + 9000) :=
    𝓕.moduli_mem_lowNumbersOfLevel (size := by small) (mem := in_C) one zero strong smooth j
  -- The model `Z` is smooth outside `S`, so the small model that these values give descends to `K`.
  have good (𝔭) (off : 𝔭 ∉ S) : HasLocalCoordinates 𝔭.valuationRing R 𝓕.Y.n :=
    ((smooth 𝔭 off).isSmoothModel zero one Z.adjoin_x dim.ge).hasLocalCoordinates
  exact 𝓕.exists_isHypersurfaceModel_of_mem_lowNumbersOfLevel strong good big (by small) low below

/-- **A variety of general type with good reduction has a small birational equation.** Let `I`
define a smooth, geometrically integral variety of dimension `n` and general type in `N` homogeneous
coordinates, cut out in degree `d` (`IsSmoothVariety`), with good reduction outside
`S`. In the degree `D = ack (3 N + 8) (N + d + 2)` a birational model of it has equations that are
integral and smooth outside a
finite set of primes (`exists_integralModel`). Let `σ` be a sequence of bounds that grows at each
step by at least `ack (3 N + 8)`, so that `D` is small, and let `e = σ (N + d + 2985) + 1`. Then the
variety has a function field `R`, with generic point `x`, that is also the function field of a
hypersurface `χ = 0` in affine `(n + 1)`-space over `K`, with generic point `w`. The degree of `χ`
is at most `σ e`, and its coefficients have absolute height at most
`([K : ℚ] + 2) ^ σ e * cond S`. The offset `2985` is `30` to bound `N + D` and the `2955` of the
previous theorem; the last level pays for passing from the finite set of primes to `S`. -/
theorem exists_isBoundedHypersurfaceModel {S : Finset (HeightOneSpectrum (𝓞 K))} {N d : ℕ}
    {I : Ideal (MvPolynomial (Fin N) K)} (hI : IsSmoothVariety n d I) (general : IsOfGeneralType I)
    (good : ∀ v ∉ S, HasSmoothReduction n I v) (hσ : σ.Absorbs (ack (3 * N + 8))) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), IsGenericZero I x ∧
      ∃ (w : Fin (n + 1) → R) (χ : MvPolynomial (Fin (n + 1)) K),
        IsBoundedHypersurfaceModel S σ (σ (N + d + 2985) + 1) w χ := by
  -- Take a generic point `x`. Good reduction allows coordinates that depend on the prime. One
  -- system `ξ`, with equations `y`, serves outside a set `S'` of not much larger conductor.
  obtain ⟨R, _, _, x, hx, _⟩ := exists_isGenericZero hI
  set D := ack (3 * N + 8) (N + d + 2)
  have D_le : D ≤ σ.dim (N + d + 3) := hσ _ _ σ.strictMono.le_apply
  obtain ⟨y, S', ξ, one, top, zero,
      cond_le : cond S' ≤ σ.exp (finrank ℚ K + 2) (N + 9) * cond S, smooth⟩ :=
    exists_integralModel hI hx good le_rfl
  have dim : Algebra.trdeg K R = n :=
    (isSmoothModel_of_isGenericZero hI hx).hasLocalCoordinates.trdeg_eq
  have degree : N + D ≤ σ (N + d + 30) := by small
  obtain ⟨w, χ, model : IsBoundedHypersurfaceModel S' σ (σ (N + d + 2985)) w χ⟩ :=
    exists_isBoundedHypersurfaceModel_of_definesSmoothSystemOver top dim one zero smooth
      (general R x hx).isOfLogGeneralType (hσ.of_ack_le (by omega)) degree
  -- Passing from `S'` to `S` costs the factor in `cond_le`, which one more step absorbs.
  have lower : N + d + 2985 ≤ σ (N + d + 2985) := σ.strictMono.le_apply
  exact ⟨R, _, _, x, hx, w, χ, { model with
    card_le := model.card_le.trans (σ.mono le_self_add)
    totalDegree_le := model.totalDegree_le.trans (σ.mono le_self_add)
    coeff_mem α := lowNumbersOfLevel_subset_of_cond_le cond_le (by omega) (model.coeff_mem α) }⟩

end Shafarevich
