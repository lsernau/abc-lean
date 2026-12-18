import Lib.Elimination.Root.Gauss
import Lib.Height.GaloisDescent
import Lib.Pluricanonical.Birational
import Lib.Pluricanonical.Transport
import Lib.Pluricanonical.Values
import Lib.Pluricanonical.GeneralType
import Lib.Projective.Variety
import Lib.Valuation.Derivation.Algebraic
import Lib.Valuation.AbsoluteValue.ValuativeCriteria
import Lib.Pluricanonical.FibrePower.Copies
import Lib.Pluricanonical.Moduli.Model

/-!
# Galois descent of small pluricanonical forms

This folder proves the effective Shafarevich theorem for varieties of general type (`Main`). A
variety with good reduction outside `S` is a fibre of a bounded family over `ℚ`, whose moduli have
values of height linear in the conductor `cond S`. By this file few forms of such height then span
the pluricanonical forms over the ground field `K`, which gives a birational model (`SmallModel`).
Northcott's theorem counts the models (`Count`). Read the files in the order `GaloisDescent`,
`SmallModel`, `Count`, `Main`. The theorem for curves (`New.Curves.Shafarevich.Main`) bounds the
moduli in another way and then uses this file too.

Here `K` is a number field, `R / K` the function field of the variety, and `z` a transcendence
basis. Main result (`HasModuli.exists_span_eq_pluriforms`): if the moduli are low numbers of `K`
and the reduction is good outside `S`, the regular forms of `R` are spanned over `K` by few
`f (dz)^m` with `f` small over `z` and low numbers. This is an effective, birational form of the
known principle that a variety with finitely many automorphisms has finitely
many twists with good reduction outside `S`; the reference proves it for complete intersections up
to linear isomorphism, without heights. The idea is that inertia at a prime of good reduction acts
trivially on reductions. Over a finite Galois extension `L` the field `Ω = L R` has generators that
are small over `z` and the moduli, so the regular forms are spanned by small `ψ (dz)^m`. Enlarge `S`
so that at each prime of `L` not above it all small functions are integral at a Gauss point above
the prime. There `ψ` is a regular function on the smooth model times a power of an integral
Jacobian, so inertia fixes `ψ` modulo the prime. Small functions that are congruent there are
equal, as the inverse of their difference
is small too (`Size.eq_of_valuation_sub_lt_one`); so inertia fixes `ψ`. An effective Hilbert 90
(`Lib.Height.GaloisDescent`) brings the forms down to `K` (`exists_span_eq_pluriforms`).

## Glossary

* conductor, `cond S`: the number `1 + ∑_{v ∈ S} log N v + log |D_K|`.
* scale, level (`GrowthScale`): a fast growing sequence `σ`; a quantity at most `σ s` has level `s`.
  `σ.Absorbs f` says that applying `f` costs one level, `ack m` is a row of Ackermann's function,
  and `σ.exp (X + 2) s = (X + 2) ^ σ s`. Offsets such as `s + 2460` only count steps; only their
  order matters.
* small root over `W` (`smallPolyRoots g W`): a root of an integer polynomial in one variable and
  elements of `W`, of degree at most `g` and length at most `2 ^ g` (of size `g`), that is nonzero
  once these elements are put in. For example, `√(z + c)` is a small root over `z` and `c`,
  whatever the height of `c`.
* small function (`smallFunctions`): a small root over the chosen transcendence basis and finitely
  many chosen constants, which in this file are low numbers. `IsSmallModel` says that the
  coordinates of an affine model (`AffineModel`), which generate the function field, are few and
  small.
* low number (`lowNumbersOfLevel`): a number of absolute height at most
  `([K : ℚ] + 2) ^ σ s * cond S`.
* smooth model over `A` (`IsSmoothModel A n x`): homogeneous coordinates `x` whose local rings over
  `A` are étale over `n` of the affine coordinates. `HasLocalCoordinates` keeps only that each
  valuation ring over `A` contains such a ring, a chart.
* moduli (`HasModuli`): few constants `τ` such that the cross ratios of general points of a
  pluricanonical image are small over `τ` and the values of `z`, and conversely if the points are
  many.
* pluricanonical forms (`pluriforms K z m`): the functions `f` such that `f (dz)^m` has no pole at a
  prime divisor; `m` is the weight. `formsAt` asks for no pole at one valuation ring.
* Gauss point (`IsGaussFamily`): a valuation at which a polynomial in `z` has the value of its
  largest coefficient.
* family through a variety (`SpreadOutFamily`, see `SmallModel`): a variety over a function field
  over `ℚ`, with small coordinates, that specializes to the given one.
* bounded hypersurface model (`IsBoundedHypersurfaceModel`, in `SmallModel`): an affine hypersurface
  `χ = 0` of bounded degree and height with function field `R`.

Reference: Javanpeykar, Loughran, Complete intersections: moduli, Torelli, and good reduction, 2017,
Thm 4.10.
-/

open NumberField IsDedekindDomain FunctionField Module Set Size Submodule
open IntermediateField hiding map

variable {K L R Ω : Type} [Field K] [Field L] [Field R] [Field Ω] [Algebra K R] [Algebra K Ω]
  [Algebra L Ω] {σ : GrowthScale} {n r s m : ℕ} {V : ValuationSubring Ω} {j : R →ₐ[K] Ω}

/-- **Partial derivatives preserve a tame Gauss point.** Let `L` have characteristic zero, let `z`
be a transcendence basis of `Ω / L`, and `d` the degree of `Ω` over `F = L(z)`. If `V` extends a
Gauss norm of `F` and contains the inverse of `d!`, then each `∂/∂zᵢ` maps `V` into `V`. -/
theorem IsTranscendenceBasis.mapsTo_partials [CharZero L] {z : Fin n → Ω}
    (hz : IsTranscendenceBasis L z) [FiniteDimensional (adjoin L (range z)) Ω]
    (isGauss : V.valuation.IsGaussFamily L z)
    (tame : ((finrank (adjoin L (range z)) Ω).factorial : Ω)⁻¹ ∈ V) (i : Fin n) :
    MapsTo (partials L z i) V V := fun a ha ↦ by
  -- This holds on `F`. So `d! ∂/∂zᵢ` maps `V` into `V`.
  have : CharZero Ω := Algebra.charZero_of_charZero L Ω
  set F := adjoin L (range z)
  have on_base (c : F) : V.valuation (partials L z i c) ≤ V.valuation c :=
    isGauss.derivation_le (by grind [hz.1.partials_apply, zero_le_one]) c.2
  have multiple : (finrank F Ω).factorial * partials L z i a ∈ V :=
    V.factorial_mul_derivation_mem _ on_base ha
  simpa [Nat.factorial_ne_zero] using mul_mem tame multiple

/-! ### Descent of forms -/

namespace Shafarevich

variable [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))} (hσ : σ.Absorbs (ack 4))
include hσ

section BaseChange

variable [NumberField L] [Algebra K L] [IsScalarTower K L Ω] (hj : IsFieldBaseChange L j)
include hj

omit hσ in
/-- **At a good prime a regular form is an integral combination of functions defined over `K`.** Let
`j : R → Ω` be the base change of `R / K` to `L`, and `z` a transcendence basis of `R / K`. Let `V`
be a valuation ring of `Ω` that each `∂/∂zᵢ` maps into itself (`preserved`), and let `R` have local
coordinates over `V ∩ K`, as a smooth proper model gives (`good`). If `ψ (dz)^m` has no pole at the
valuation rings over `V ∩ L` (`regular`), then `ψ` is a combination of functions in `V ∩ R` with
coefficients in `V ∩ L`. -/
theorem mem_span_inter_range_of_mem_formsAt
    (good : HasLocalCoordinates ((V.comap (algebraMap L Ω)).comap (algebraMap K L)) R n)
    {z : Fin n → R} (hz : IsTranscendenceBasis K z)
    (preserved : ∀ i, MapsTo (partials L (j ∘ z) i) V V) {ψ : Ω}
    (regular : ∀ U : ValuationSubring Ω, U.IsOver (V.comap (algebraMap L Ω)) →
      ψ ∈ formsAt L ∅ U (j ∘ z) m) :
    ψ ∈ span (V.comap (algebraMap L Ω)) (↑V ∩ range j) := by
  -- The ring `A = V ∩ L` lies above `A₀ = V ∩ K`. It contains the integers of `L`, so it is
  -- Noetherian by the theorem of Krull and Akizuki.
  set A := V.comap (algebraMap L Ω)
  set A₀ := A.comap (algebraMap K L)
  have integers : A.IsOver (𝓞 L) := .of_isIntegral (k₀ := ℤ) (intCast_mem A) _
  have : IsNoetherianRing A := integers.toSubalgebra.isNoetherianRing_of_krullDimLE_one
  let : Algebra A₀ A := RingHom.toAlgebra <| (algebraMap K L).restrict A₀ A fun _ ↦ id
  have : IsScalarTower A₀ A Ω := .of_algebraMap_eq fun a ↦ IsScalarTower.algebraMap_apply K L Ω a
  -- Take a chart `C` over `A₀` below `V`, and extend it to `A`. Its coordinates are `u`.
  have below : (V.comap (j : R →+* Ω)).IsOver A₀ :=
    (V.isOver_comap_iff (j.restrictScalars A₀)).2 (.of_tower (show V.IsOver A from (·.2)) A₀)
  obtain ⟨C, u₀, inside : ∀ a ∈ C, j a ∈ V, chart₀⟩ := good _ below
  let u := j ∘ u₀
  have basis : IsTranscendenceBasis L (j ∘ z) := hj.isTranscendenceBasis hz
  have chart : IsLocalCoordinates (Algebra.adjoin A (j '' C)) u :=
    chart₀.adjoin (j := j.restrictScalars A₀) hj.adjoin_range basis.trdeg_eq_fintypeCard.ge
  -- The partial derivatives preserve `V` and `R`, so the Jacobian `J` of `u` lies in `B = V ∩ R`.
  let B : Subring Ω := V.toSubring ⊓ (j : R →+* Ω).range
  have subset : j '' C ⊆ B := image_subset_iff.2 fun a ha ↦ And.intro (inside a ha) ⟨a, rfl⟩
  have stable (i) : MapsTo (partials L (j ∘ z) i) B B := by
    rintro _ ⟨ha, a, rfl⟩
    exact ⟨preserved i ha, partials K z i a, (hz.partials_algHom basis.1 i a).symm⟩
  set J := jacobian (partials L (j ∘ z)) u
  have J_mem : J ∈ B := jacobian_mem fun b i ↦ stable i (subset ⟨_, chart₀.mem b, rfl⟩)
  -- The form is regular over `A`, so by Hartogs' theorem `ψ = b J ^ m` with `b` in the chart.
  obtain ⟨b, hb, multiple : ψ = b * J ^ m⟩ :=
    chart.exists_eq_mul_jacobian_pow basis fun U _ ↦ regular U
  have mem : ψ ∈ Algebra.adjoin A (B : Set Ω) := multiple ▸
    mul_mem (Algebra.adjoin_mono subset hb) (pow_mem (Algebra.subset_adjoin J_mem) m)
  exact (Algebra.adjoin_coe_eq_span A B).le mem

/-- **The pluricanonical forms over `K` are spanned by few small forms.** Let `R / K`, with `K`
algebraically closed in `R` and with transcendence basis `z`, have local coordinates over the primes
outside `S` (`good`), and let `Ω = L R` be its base change to a finite Galois extension `L` (`hj`).
Let `Ω` be generated over `L` by the roots of size `σ s` over `z` and a set `C` (`top`) of low
numbers of level `s` (`low`), with `#C + n ≤ σ.dim s`. For `m ≤ σ (s + 10)` the regular forms
`f (dz)^m` of `R` are spanned over `K` by at most `σ (s + 2420)` functions `f` that are roots of
size `σ (s + 2460)` over `z` and the low numbers of level `s + 2460`. The scale `σ` absorbs
`ack 4`. -/
theorem exists_span_eq_pluriforms [IsGalois K L] [IsIntegrallyClosedIn K R]
    (good : ∀ l ∉ S, HasLocalCoordinates l.valuationRing R n)
    (fg : Algebra.EssFiniteType K R) {z : Fin n → R} (hz : IsTranscendenceBasis K z) {C : Set K}
    [Finite C] (top :
      adjoin L (smallPolyRoots (σ s) (algebraMap L Ω '' (algebraMap K L '' C) ∪ range (j ∘ z))) = ⊤)
    (low : C ⊆ lowNumbersOfLevel S σ s) (size : C.ncard + n ≤ σ.dim s)
    (m_le : m ≤ σ (s + 10)) :
    ∃ r ≤ σ (s + 2420), ∃ u : Fin r → R, span K (range u) = pluriforms K z m ∧
      ∀ q, u q ∈ smallPolyRoots (σ (s + 2460))
        (algebraMap K R '' lowNumbersOfLevel S σ (s + 2460) ∪ range z) := by
  -- Over `L` the forms are spanned by small ones, which are integral combinations of rational
  -- functions at the primes outside `S`; so they descend to `K`. First, the small roots over the
  -- set `G` of the `z` and the image `𝔠` of `C` in `L` are a small model `X` of `Ω / L`.
  have absorbs := hσ.id_of_ack
  obtain ⟨𝔠, h𝔠⟩ := (toFinite (algebraMap K L '' C)).exists_finset_coe
  rw [← h𝔠] at top
  let G := algebraMap L Ω '' 𝔠 ∪ range (j ∘ z)
  let X := AffineModel.ofSmallRoots (hj.isTranscendenceBasis hz) top
  have few_constants : 𝔠.card ≤ C.ncard := by grw [← ncard_coe_finset, h𝔠, ncard_image_le]
  have hX : X.IsSmallModel σ (s + 10) :=
    AffineModel.isSmallModel_ofSmallRoots _ _ absorbs (by omega)
  -- The forms over `L` are spanned by the small forms `P`, and by the forms over `K`.
  let P := ↑(pluriforms L (j ∘ z) m) ∩ X.smallFunctions σ (s + 1460)
  have spans : span L P = span L (j '' pluriforms K z m) :=
    (hX.span_pluriforms_inter_smallFunctions hσ m_le).trans (pluriforms_baseChange fg hz hj)
  have P_small : P ⊆ smallPolyRoots (σ (s + 1460)) G := inter_subset_right
  -- Outside a small set `S' ⊇ S` the small constants are integral. There the members of `P` are
  -- integral combinations of integral rational functions.
  obtain ⟨S', cond_le, outside : ∀ l ∉ S', l ∉ S ∧ ∀ O : ValuationSubring L,
      O.LiesOver l.valuationRing → smallPolyRoots (σ (s + 2413)) (algebraMap K L '' C) ⊆ O⟩ :=
    exists_cond_le_forall_smallPolyRoots_subset (L := L) (s := s + 2413) absorbs
      (low.trans lowNumbersOfLevel_mono) (by small)
  have integral (l) (hl : l ∉ S') (O : ValuationSubring L) (above : O.LiesOver l.valuationRing) :
      ∃ V : ValuationSubring Ω, V.LiesOver O ∧ smallPolyRoots (σ (s + 1472)) G ⊆ V ∧
        P ⊆ span O (↑V ∩ range j) := by
    -- By Gauss's lemma a Gauss point `V` above `O` contains the small functions.
    have constants : smallPolyRoots (σ (s + 2413)) (𝔠 : Set L) ⊆ O := h𝔠 ▸ (outside l hl).2 O above
    obtain ⟨V, rfl, isGauss⟩ := O.exists_isGaussFamily X.basis.1
    have subset : X.smallFunctions σ (s + 2410) ⊆ V :=
      isGauss.smallPolyRoots_subset_valuationSubring constants
    refine ⟨V, rfl, subset.trans' (smallPolyRoots_mono (by small) le_rfl), fun ψ ⟨form, small⟩ ↦ ?_⟩
    -- The degree `d` of `Ω / L(z)` is bounded. So `d!` is a small integer, and its inverse lies in
    -- `V`.
    have := Fintype.ofFinite (smallPolyRoots (σ s) G)
    let d := finrank (adjoin L (range X.parameters)) Ω
    obtain ⟨_, degree : d ≤ σ (s + 11)⟩ :=
      finrank_le_of_adjoin_eq_top X.adjoin_x hX.card_le hX.x_mem
    have tame : (d.factorial : Ω)⁻¹ ∈ V := subset (by small)
    -- Hence the partial derivatives preserve `V`. Also `ψ` is regular over `V ∩ L`.
    have preserved (i) : MapsTo (partials L (j ∘ z) i) V V := X.basis.mapsTo_partials isGauss tame i
    have regular (U : ValuationSubring Ω) (hU : U.IsOver (V.comap (algebraMap L Ω))) :
        ψ ∈ formsAt L ∅ U (j ∘ z) m := by
      refine hX.mem_formsAt hσ m_le ?_ form small
      rintro _ ⟨c_small, c, rfl⟩
      exact hU ⟨c, subset c_small⟩
    have charts : HasLocalCoordinates l.valuationRing R n := good l (outside l hl).1
    exact mem_span_inter_range_of_mem_formsAt hj (above ▸ charts) hz preserved regular
  -- The set `G` is the image of the set `B ⊆ R` of `C` and `z`. So by the effective Hilbert 90 the
  -- forms over `K` are spanned by few small `u`.
  let B := algebraMap K R '' C ∪ range z
  have image : G = j '' B := by
    simp [B, G, h𝔠, image_union, image_image, range_comp, ← IsScalarTower.algebraMap_apply]
  rw [image] at P_small integral
  have few_B : B.ncard ≤ σ (s + 1460) := by
    grw [ncard_union_le, ncard_image_le, ncard_range_le_card]
    small
  obtain ⟨r, r_le : r ≤ σ (s + 1467), u, span_u, u_small : ∀ q, u q ∈ smallPolyRoots (σ (s + 1510))
      (algebraMap K R '' lowNumbersOfLevel S' σ (s + 1500) ∪ B)⟩ :=
    hj.isDisjointCompositum.exists_descent_of_integral_span absorbs few_B spans P_small integral
  -- Numbers that are low for `S'` are low for `S`.
  have low' : lowNumbersOfLevel S' σ (s + 1500) ∪ C ⊆ lowNumbersOfLevel S σ (s + 2460) :=
    union_subset (lowNumbersOfLevel_subset_of_cond_le cond_le) (low.trans lowNumbersOfLevel_mono)
  refine ⟨r, by small, u, span_u, fun q ↦ smallPolyRoots_mono (by small) ?_ (u_small q)⟩
  grw [← union_assoc, ← image_union, low']

end BaseChange

open Specialization in
/-- **Moduli of small height and good reduction give few small forms that span over `K`.** *Size*
bounds the degree and the logarithmic length of an integer equation, and a number of `K` is *low*
for `e` if its height is at most `([K : ℚ] + 2) ^ σ e * cond S`. Let `R₀ / K₀` be the generic fibre
of a family, with `K₀` of characteristic zero and algebraically closed in `R₀`. The generic point
`ξ` of its `l`-canonical image, with `r` coordinates, has equations of size `σ s` over a
transcendence basis `z` and elements `b` of `K₀`, and it has the moduli `τ` (`HasModuli`). Let `f`
evaluate functions on a member `R / K` (with `K` algebraically closed in `R`), which may be
`R₀ / K₀` itself: it is a ring homomorphism from a subring of `R₀` that holds the roots of size
`σ (s + 102)` over `b` and `z` (`tame`), and it takes `ξ` to generators, `z` to a transcendence
basis `z' = f ∘ z`, and the roots `a ∈ K₀` of size `σ s` over `b` to constants `v a`. Let `R` have
étale charts over the primes outside `S` (`good`), and let the `v a`, `a ∈ τ`, be low for some
`e ≥ s + 120`. Then for `m ≤ σ e` the regular forms `u (dz')^m` are spanned over `K` by at most
`σ (e + 2420)` of them, with each `u` a root of size `σ (e + 2460)` over `z'` and the low numbers
for `e + 2460`. The scale `σ` absorbs `ack 4`, and the offsets only count steps. -/
theorem HasModuli.exists_span_eq_pluriforms {K₀ R₀ : Type} [Field K₀] [CharZero K₀] [Field R₀]
    [Algebra K₀ R₀] [IsIntegrallyClosedIn K₀ R₀] [IsIntegrallyClosedIn K R] {l e : ℕ}
    {b : Finset K₀} {ξ : Fin r → R₀} {τ : Set K₀} {z : Fin n → R₀}
    (moduli : HasModuli σ s l b ξ τ z) {f : Specialization R₀ R}
    (tame : f.IsGenericUpTo (σ (s + 102)) (algebraMap K₀ R₀ '' b ∪ range z))
    {v : K₀ → K}
    (value : ∀ a ∈ smallPolyRoots (σ s) b, f (algebraMap K₀ R₀ a) = algebraMap K R (v a))
    (top : adjoin K (range (f ∘ ξ)) = ⊤) (basis : IsTranscendenceBasis K (f ∘ z))
    (good : ∀ l ∉ S, HasLocalCoordinates l.valuationRing R n) (le : s + 120 ≤ e)
    (low : MapsTo v τ (lowNumbersOfLevel S σ e)) (m_le : m ≤ σ e) :
    ∃ q ≤ σ (e + 2420), ∃ u : Fin q → R, span K (range u) = pluriforms K (f ∘ z) m ∧
      ∀ a, u a ∈ smallPolyRoots (σ (e + 2460))
        (algebraMap K R '' lowNumbersOfLevel S σ (e + 2460) ∪ range (f ∘ z)) := by
  -- Over a finite Galois extension `L` the field `L R` has small generators over the values of the
  -- moduli; apply `Shafarevich.exists_span_eq_pluriforms`. Let `L` be the Galois closure of the
  -- field of the small roots over the values `B` of `b`. Its height and ramification do not matter.
  have absorbs := hσ.id_of_ack
  let E := AlgebraicClosure K
  let B := algebraMap K E '' (v '' b)
  have : Finite (smallPolyRoots (σ (s + 120)) B) := finite_smallPolyRoots (toFinite B)
  let L := FiniteGaloisIntermediateField.adjoin K (smallPolyRoots (σ (s + 120)) B)
  have : NumberField L := .of_module_finite K L
  have splits : ContainsSmallPolyRoots (σ (s + 120)) (algebraMap K L ∘ v '' b) :=
    .of_subset_range (algebraMap L E) fun a ha ↦
      ⟨⟨a, FiniteGaloisIntermediateField.subset_adjoin K _ (by simpa [B, image_image] using ha)⟩,
        rfl⟩
  -- Let `j : R → Ω` be the base change to `L`. The value of `ξ` generates `Ω`. So the small roots
  -- over the values of `τ` and `z` generate `Ω / L`.
  have fg : Algebra.EssFiniteType K R := .of_adjoin_eq_top (finite_range _) top
  obtain ⟨Ω, _, _, _, _, j, hj : IsFieldBaseChange L j⟩ := exists_isFieldBaseChange K R L
  have point : adjoin L (range (j ∘ f ∘ ξ)) = ⊤ :=
    (adjoin_range_comp_of_adjoin_eq_top j top).trans hj.adjoin_range
  have value' (a) (ha : a ∈ smallPolyRoots (σ s) b) :
      j (f (algebraMap K₀ R₀ a)) = algebraMap L Ω (algebraMap K L (v a)) := by
    rw [value a ha, j.commutes, IsScalarTower.algebraMap_apply K L]
  have generates : adjoin L (smallPolyRoots (σ e)
      (algebraMap L Ω '' (algebraMap K L ∘ v '' τ) ∪ range (j ∘ f ∘ z))) = ⊤ :=
    moduli.adjoin_smallPolyRoots_eq_top absorbs
      (tame.comp (isGenericUpTo_ofRingHom j.toRingHom)) point
      value' splits le
  rw [image_comp] at generates
  -- The values of `τ` are low and few, so the forms descend to `K`.
  obtain ⟨finite_τ, few_τ : τ.ncard ≤ σ (s + 7)⟩ := moduli.finite_and_ncard_le absorbs
  have : Finite τ := finite_τ
  have size : (v '' τ).ncard + n ≤ σ.dim e := (σ.dim_mono le).trans' (by small [moduli.n_le])
  exact Shafarevich.exists_span_eq_pluriforms hσ hj good fg basis generates low.image_subset size
    (by small)

end Shafarevich

