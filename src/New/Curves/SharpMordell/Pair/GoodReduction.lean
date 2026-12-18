import Lib.Curve.Reduction.Good
import Lib.Valuation.Inertia.Basic
import New.Curves.SharpMordell.Pair.Dictionary
import New.Curves.SharpMordell.PointedCurve.Defs

/-!
# Good reduction of a pair

At each prime of good reduction the height bound behind the sharp Mordell inequality
(`Pair.HeightBound`) needs a smooth model in the sense of valuation rings, and unramified marks.
This file derives these two known facts from good reduction in the sense of schemes.

A *pair* `P` is a smooth projective curve `C` of genus `g` over a field `F` with a rational base
point `x` and a reduced divisor `Δ` off `x`. It has good reduction at a valuation ring `O` of `F`
(`Pair.IsGoodAt`; `PointedCurve.IsGoodAt` is the notion for Weierstrass coordinates) if `C` has a
smooth proper model over `O` on which `x + Δ` extends to a closed subscheme `Z` étale over `O`. Let
`W` be a valuation ring above `O` in an extension `Ω` of `F`; the *marks* are the `Ω`-points of `Δ`.
* Let `Ω` be algebraically closed of characteristic zero, and let the residue characteristic be zero
  or large for `g`, as Weierstrass equations require. Then the curve has a smooth model over `W`
  (`Curve.Model`) on which `x` and the marks stay distinct, so its normal Weierstrass form, rescaled
  by a number in `F`, is good (`exists_isGoodAt_scale`).
* The inertia group of `W` fixes the marks (`apply_evalAt`).

The model comes from `HasEtaleReduction.exists_isSmoothModel`, where a local equation of `Z` is a
coordinate of the residue disc, so it has one zero there. Inertia fixes the marks because `W`-valued
points of the étale scheme `Z` with the same reduction are equal.

Reference: good reduction: Deuring, Reduktion algebraischer Funktionenkörper nach Primdivisoren des
Konstantenkörpers, 1942 (per Green, Roquette); Liu, Algebraic Geometry and Arithmetic Curves, 2002,
§10.1.
-/

open SharpMordell AlgebraicGeometry CategoryTheory CommRingCat Curve IsLocalRing PointedCurve

namespace SmoothCurve.Pair.IsGoodAt

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {O : ValuationSubring F}
    {W : ValuationSubring Ω} {P : Pair F}
  (good : P.IsGoodAt O) (hW : W.LiesOver O)
include good hW

/-- **The marked curve has good reduction at `W`.** Let `F` have characteristic zero and let `Ω` be
algebraically closed. Let `weightMultiple g = (q²)!` be a unit in `W`, where `g` is the genus and
`q = baseOrder g` is the least prime above `4 g + 2`; the construction of Weierstrass equations
divides by numbers up to `q²`. Let `τ` be the base change of the pair `P` to `Ω`, with the marks
numbered, and let `ξ` be its normal Weierstrass form (`IsNormalForm`, the analogue of the short
equation of an elliptic curve) for a uniformiser `s` over `F`. Then for some `μ ≠ 0` in `F` the
normal form `scale μ ξ` for `s / μ` is good at `W` (`PointedCurve.IsGoodAt`): on some smooth model
the marks and the base point stay distinct, and the residue disc of the base point has a parameter
`s / μ + ⋯`. -/
theorem exists_isGoodAt_scale [CharZero F] [IsAlgClosed Ω] {n}
    (unit : IsUnit (weightMultiple P.C.genus : W)) {τ : P.Split Ω n} {s : P.C.field}
    {ξ : WeierstrassCoord P.C.genus n → Ω}
    (normal : τ.pointed.IsNormalForm (τ.change.fieldMap s) ξ) :
    ∃ μ ≠ (0 : F), PointedCurve.IsGoodAt (scale (algebraMap F Ω μ) ξ) W := by
  -- The base point and the marks lie above `x + Δ`. So the marked curve has a smooth model, on
  -- which the residue disc of the base point has a coordinate `a` over `F`.
  obtain ⟨a, c, smooth_model⟩ := HasEtaleReduction.exists_isSmoothModel good τ.change hW
    normal.toIsOfGenus (.inl (τ.x.point_place ▸ τ.point))
    (fun l ↦ .inr (τ.divisor.ge ⟨l, (τ.y l).point_place.symm⟩)) unit
  -- Over `F` we have `a = μ s + ⋯`, so the normal form for `a` is `ξ` rescaled by `1 / μ`.
  let π := τ.change.fieldMap
  have centre := τ.change.isExtension τ.point
  obtain ⟨μ, ne, tangent : P.x.place.IsTangent (μ • s) a⟩ := Place.exists_isTangent_smul
    P.x.deg_place (centre.ord_map.symm.trans normal.ord_eq)
    (centre.ord_map.symm.trans smooth_model.ord_eq_one)
  have tangent' : τ.x.place.IsTangent ((algebraMap F Ω μ⁻¹)⁻¹ • π s) (π a) := by
    simpa [Place.IsTangent, Algebra.smul_def, centre.commutes] using centre.mem_fibre tangent
  have scaled : τ.pointed.IsNormalForm (π a) (scale (algebraMap F Ω μ⁻¹) ξ) :=
    (normal.scale (by simpa)).of_isTangent tangent'
  exact ⟨μ⁻¹, inv_ne_zero ne, isGoodAt_of_isSmoothModel scaled smooth_model⟩

/-- **Inertia fixes the points of the divisor.** Let the automorphism `τ` of `Ω / F` lie in the
inertia group of `W`, and let `q` be an `Ω`-valued point of the divisor of the pair. Then `τ` fixes
the value at `q` of each rational function. -/
theorem apply_evalAt {τ : Gal(Ω/F)} (hτ : τ ∈ W.inertia Gal(Ω/F)) {q} (hq : q ∈ P.points Ω)
    (a : P.C.field) : τ (evalAt q a) = evalAt q a := by
  -- The left side is the value at the conjugate point, so it is enough that `τ` fixes `q`.
  let σ := Spec.map (ofHom (τ : Ω →+* Ω))
  suffices σ ≫ q = q from
    (evalAt_specMap_comp (τ : Ω →+* Ω)).symm.trans congr(evalAt $this a)
  -- The point lies on `Z`, which is proper. So it extends to a `W`-point `χ` of a chart `c` of `Z`.
  obtain ⟨𝒳, Z, t, i, z, -, proper : IsProper t, square : IsPullback i P.C.hom t _,
    closed : IsClosedImmersion z, etale : Etale (z ≫ t), marked : i ⁻¹' Set.range z = _⟩ := good
  obtain ⟨r, on_Z⟩ : ∃ r, r ≫ z = q ≫ i := exists_comp_eq_of_mem_range z (marked.ge (.inr hq.2))
  have over_O : r ≫ z ≫ t = Spec.algebraMap O Ω := by
    rw [reassoc_of% on_Z, square.w, reassoc_of% hq.1, ← Spec.map_comp]
    rfl
  obtain ⟨-, l, generic : Spec.algebraMap W Ω ≫ l = r, -⟩ : ∃ y, IsCentre r W y :=
    exists_isCentre _ over_O (hW.ge ·.2)
  obtain ⟨c, mem⟩ := exists_affineChart (z ≫ t) (l (closedPoint W))
  obtain ⟨χ, rfl : l = Spec.map (ofHom χ) ≫ c.ι⟩ := exists_eq_specMap_comp c.ι l mem
  have r_eq : r = Spec.map (ofHom (W.subtype.comp χ)) ≫ c.ι :=
    generic.symm.trans (Spec.map_comp_assoc ..).symm
  -- With values in `Ω` it is a map `ξ` over `O`. Its conjugate by `τ` has the same reduction. As
  -- `Z` is unramified, the two are equal.
  have linear : (W.subtype.comp χ).comp (algebraMap O _) = algebraMap O Ω := by
    simpa [r_eq, c.ι_comp, ← Spec.map_comp, Spec.map_inj, CommRingCat.hom_ext_iff] using! over_O
  let ξ : c.Ring →ₐ[O] Ω := ⟨W.subtype.comp χ, fun a ↦ congr($linear a)⟩
  have fixed : (τ.toAlgHom.restrictScalars O).comp ξ = ξ :=
    W.algHom_ext_of_valuation_sub_lt_one (χ · |>.2) fun a ↦ hτ _ (χ a).2
  have fixed_r : σ ≫ r = r := by
    rw [r_eq, ← Spec.map_comp_assoc]
    exact congr(Spec.map (ofHom ($fixed).toRingHom) ≫ c.ι)
  -- A point of the generic fibre is given by its images in `𝒳` and in `Spec F`.
  have in_model : (σ ≫ q) ≫ i = q ≫ i := by rw [Category.assoc, ← on_Z, reassoc_of% fixed_r]
  have over_F : (σ ≫ q) ≫ P.C.hom = q ≫ P.C.hom := by
    rw [Category.assoc, hq.1]
    exact Spec.map_comp_algebraMap τ.toAlgHom
  exact square.hom_ext in_model over_F

end SmoothCurve.Pair.IsGoodAt
