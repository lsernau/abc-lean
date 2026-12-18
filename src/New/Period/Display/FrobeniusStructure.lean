import Lib.Padic.Display.Extension
import Lib.Padic.Display.Ordinary
import Lib.Padic.Display.Witt
import New.Period.Display.Link
import New.Period.IntegralModel.Frobenius.Main

/-!
# The de Rham bundle on a chart is a Fontaine–Laffaille module

Crystalline Frobenius acts on the de Rham cohomology of a family of abelian varieties. This file
constructs its analogue on a Shimura variety that need not parametrise abelian varieties; it
attaches an isocrystal to each point modulo `p`. Let `p` be a large prime at which the variety and
its de Rham bundle, a flat bundle of Lie algebras, have good reduction and the group splits
(`DeRhamPrime`). A *chart* is an affine open set of the model with étale coordinates and a basis of
the bundle. A *framed point* is a point of a chart with another basis of the fibre, after inverting
`p`. A Hecke map *links* two framed points (`IsHeckeTranslate`, in `Link`) if it carries one to the
other with their bases, as an isogeny of elliptic curves identifies their de Rham cohomology.

**Main result** (`exists_frobeniusStructure`), known for Shimura varieties: the `p`-adic completion
of a chart has a lift of Frobenius with a flat isomorphism `Φ` from the pulled back bundle to the
bundle, `Φ μ(p)⁻¹` integral and invertible for the Hodge cocharacter `μ` (strong divisibility: it
is a *display*, like `u diag(1, p)` on the Dieudonné module of an elliptic curve), and on the
ordinary locus it is induced by the Hecke map `frobeniusStep` (see below), up to parallel
transport. In the sources `Φ` comes from the rigidity of the flat bundle. Hecke maps prime to `p`
commute with `Φ` (`exists_isValue_of_translatesTo`), and `New.Period.Crystalline` compares
it with the tower at `p`.

Idea: the ordinary locus is where a substitute for the Hasse invariant is a unit. There a
Hecke map (`frobeniusStep`) lifts Frobenius; it sends a point to its *parent*, the analogue of the
quotient by the canonical subgroup. Its Jacobian matrix is `p` times an invertible one, so
`μ(p)` times its matrix on the bundle, the *gauge matrix*, is integral and invertible. Modulo
`p ^ m` the poles off the ordinary locus have an order polynomial in `m`, and Dwork's trick removes
them. A Hecke map prime to `p` links the parents at the generic point modulo `p`, over which Taylor
expansions lie. Used in `Inner`, `CanonicalSubgroup` and `Points`.

Reference: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024 (arXiv 2405.12392), Prop 7.7, Thm 7.9 (from Esnault-Groechenig crystallinity); lift on the
ordinary locus: Madapusi, Youcis, On canonicity for integral models of Shimura varieties with
hyperspecial level, 2026, Lemma 7.4.10, Thm 7.4.21.
-/

open Matrix MulSemiringAction MvPowerSeries Pointwise

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime.Chart

open MinusculeChevalleyLattice.Chart.FrobeniusStructure

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m}
  (c : e.Chart) {c' : e.Chart} {ψ : T.Symmetry} {A B F : Type} [CommRing A] [CommRing B]
  [CommRing F] [Algebra A F] [Algebra ℚ F] [IsRationalization A F]

/-! ### Taylor expansions -/

section

variable {c} {k : Type} [CommRing k] [IsDomain k]

/-- **Taylor expansions lie over the generic point modulo `p`.** The kernel of the Taylor expansion
at a point of the chart in a domain of characteristic `p` is generic. -/
theorem isGenericIdeal_ker_taylor (x : c.ring →+* k) (special : (p : k) = 0) :
    c.IsGenericIdeal (RingHom.ker (c.bundle.taylor x)) :=
  AffineChart.isGenericIdeal_ker special (c.bundle.taylor_coord x)

/-- For a perfect domain `k` of characteristic `p`, the functions whose Taylor expansion at a point
over `W(k)` is divisible by `p` form a generic ideal. -/
theorem isGenericIdeal_comap_taylor [CharP k p] [PerfectRing k p] (x : c.ring →+* WittVector p k) :
    c.IsGenericIdeal ((Ideal.span {↑p}).comap (c.bundle.taylor x)) := by
  -- It is the kernel of the Taylor expansion at the reduction of the point.
  rw [← ker_map_eq_span WittVector.ker_constantCoeff, RingHom.comap_ker, c.bundle.map_comp_taylor]
  exact isGenericIdeal_ker_taylor _ (by simp)

end

/-! ### The Frobenius structure -/

local notation "𝓑" => SplitPrime.ordinaryRing e.toSplitPrime e.frobeniusStep c.toAffineChart

/-- Let `𝓑` be `ordinaryRing`, modulo each power of `p` the ring of functions on the ordinary locus
of the chart, on which the Hecke map
`frobeniusStep` lifts Frobenius. It contains the ring of the chart, the translate of that ring and
the Taylor coefficients of its elements. The Jacobian matrix of this map is `p U` with `U`
invertible over `𝓑`. These are the conditions `HasGaugeIn`, with `1` the exponent of `p`; they make
`μ(p)` times the matrix of the map on the bundle invertible over `𝓑` (`HasGaugeIn.divided`). -/
theorem hasGaugeIn_ordinaryRing : c.HasGaugeIn c e.frobeniusStep 𝓑 1 := by
  have h := e.isFrobeniusStep
  obtain ⟨U, jacobian⟩ := h.exists_jacobian_eq c.toAffineChart
  exact {
    le := e.ring_le_ordinaryRing e.frobeniusStep c.toAffineChart
    smul_mem := h.smul_mem _
    coeff_taylor_mem _ := h.coeff_taylor_mem _
    exists_jacobian_eq := ⟨_, Subring.map_subtype_mem_generalLinear U, by rwa [pow_one]⟩ }

local notation "ι" => algebraMap 𝓑 (PadicCompletion p 𝓑)

/-- **The de Rham bundle on a chart is a Fontaine–Laffaille module.** The bundle has a Frobenius
structure `Fr`, a lift of Frobenius with a flat, strongly divisible isomorphism over it. On the
ordinary locus it is induced by `frobeniusStep`, up to parallel transport: over the `p`-adic
completion of `𝓑` the connection transports `Fr` to the pair given by `frobeniusStep` and its action
on the bundle (`IsParallelTransport`). -/
theorem exists_frobeniusStructure : ∃ Fr : c.bundle.FrobeniusStructure (algebraMap _ _),
    c.bundle.IsParallelTransport (Fr.image (c.hasGaugeIn_ordinaryRing.source.map ι))
      (c.hasGaugeIn_ordinaryRing.target.map ι) := by
  -- Over `𝓑` the symmetry lifts the `p`-th power map, and acts on the bundle by a flat isomorphism
  -- `V⁻¹ μ(p)`. It keeps brackets, as the symmetry links the two projections of its graph over `𝓑`.
  have gauge := c.hasGaugeIn_ordinaryRing
  have value : gauge.IsValue gauge.source gauge.target := ⟨.id _, rfl, by simp⟩
  let f : c.ring →+* 𝓑 := e.toOrdinaryRing e.frobeniusStep c.toAffineChart
  let ordinary : c.bundle.FrobeniusStructure f :=
    { frob := gauge.target
      bracket_eq := by simpa using! value.isHeckeTranslate.bracket_eq
      isDisplay := ⟨gauge.divided.1⁻¹, by simp⟩
      dvd_sub_pow := e.isFrobeniusStep.dvd_frobenius_sub_pow _
      isHorizontal := gauge.isHorizontal }
  -- A Frobenius extends from the locus where a function is a unit, if the Taylor expansions of this
  -- function do not vanish modulo `p`. Take the substitute `G` for the Hasse invariant: `𝓑`
  -- consists of limits of fractions over its powers, and Taylor expansions lie over the generic
  -- point.
  obtain ⟨G, dense : f.IsDenseAway p G, poles : ∀ b, b ∈ f.polynomialPoles p G⟩ :=
    e.isFrobeniusStep.exists_isDenseAway c.toAffineChart
  have ne {k : Type} [Field k] (x : c.ring →+* k) (special : (p : k) = 0) :
      c.bundle.taylor x G ≠ 0 :=
    have := RingHom.ker_isPrime (c.bundle.taylor x)
    e.isFrobeniusStep.notMem_of_isCoprime dense.isCoprime (isGenericIdeal_ker_taylor x special)
  -- The extension also needs that `f` is injective modulo `p`, which density gives, and `p` large.
  exact ordinary.exists_frobeniusStructure dense.isInjectiveMod poles ne (by grind [e.lt_prime])

/-- **The Frobenius structure** on the de Rham bundle, the analogue of the crystalline Frobenius of
a family of abelian varieties. On the ordinary locus it is induced, up to parallel transport, by
the analogue of the quotient by the canonical subgroup. -/
def frobeniusStructure : c.bundle.FrobeniusStructure (algebraMap _ (PadicCompletion p c.ring)) :=
  c.exists_frobeniusStructure.choose

/-! ### Parents -/

variable {c} {y w : Framed m c.ring A}

variable (y w) in
/-- The framed point `w` is the *parent* of `y`: `y` extends to a point of the ordinary ring,
which `frobeniusStep` takes to `w`. It imitates the quotient of an ordinary elliptic curve by its
canonical subgroup, with the frame that the isogeny induces. -/
abbrev IsParent : Prop := c.hasGaugeIn_ordinaryRing.IsValue y w

/-- The image of a point under Frobenius is parallel to its parent. -/
theorem IsParent.isParallelTransport [IsPadicRing p A] (h : IsParent y w) :
    c.bundle.IsParallelTransport (c.frobeniusStructure.image y) w := by
  obtain ⟨ℓ, below, rfl⟩ := h
  simpa [frobeniusStructure, ← image_smul, c.hasGaugeIn_ordinaryRing.smul_map_source below] using
    (c.exists_frobeniusStructure.choose_spec.map (ℓ.extendToCompletion p)).smul (g := y.h)

/-- **Links commute with `frobeniusStep`.** Over an integral domain of characteristic zero let this
symmetry link `y` to `w` and `y'` to `w'`, and let `ψ` link `y` to `y'` and `w` to a frame `z` at
the point of `w'`. Then `z = w'`, as both ways round the square are links from `y`. -/
theorem IsHeckeTranslate.eq_of_frobeniusStep [IsDomain A] [CharZero A] {y' w' z}
    (link : c.IsHeckeTranslate c' ψ y y') (link' : c.IsHeckeTranslate c' ψ w z)
    (step : c.IsHeckeTranslate c e.frobeniusStep y w)
    (step' : c'.IsHeckeTranslate c' e.frobeniusStep y' w') (same : z.x = w'.x) : z = w' := by
  obtain ⟨κ, hκ, first⟩ := step.exists_trans link'
  obtain ⟨κ', hκ', second⟩ := link.exists_trans step'
  exact first.eq_of_comp_eq second (j := algebraMap A (AlgebraicClosure (FractionRing A)))
    (congrArg _ same) (by simp [hκ.2, hκ'.2, e.away_frobeniusStep])

/-! ### Hecke maps prime to `p` -/

/-- Let the point `ξ` of the tower of congruence covers lie above a point `x` of the chart over the
valuation ring `O` that reduces to the generic point modulo `p`. One symmetry `φ` gives the
parents (`IsParent`) of all translates prime to `p`: for every `χ` integral at `p`, each framed
point over `O` below `ξ χ`, in any chart, has a parent below `ξ φ χ`. -/
theorem exists_forall_isParent_below_translate {Ω : Type} [Field Ω] {O : ValuationSubring Ω}
    {ξ : T.Point Ω} {x : c.ring →+* O} (values : ξ.IsAbove x)
    (generic : c.IsGenericIdeal ((IsLocalRing.maximalIdeal O).comap x)) :
    ∃ φ, ∀ {c' : e.Chart} (y : Framed m c'.ring O), ∀ χ ∈ T.integralGroup p,
      (ξ.translate χ).IsAbove y.x →
        ∃ w, IsParent y w ∧ ((ξ.translate φ).translate χ).IsAbove w.x := by
  -- Up to a scalar `ξ` is the generic point under an embedding `ℓ` of the function field, on
  -- which `O` induces a Gauss place. Let `φ` be a Frobenius element of this place.
  obtain ⟨ℓ, multiple : (c.J.ξ.map ℓ).IsMultiple ξ, gauss : T.IsGaussPlace v (O.comap ℓ)⟩ :=
    AffineChart.exists_isGauss_comap values generic
  obtain ⟨φ, lift⟩ := e.exists_isCanonicalLift gauss
  refine ⟨φ, fun y χ hχ below ↦ ?_⟩
  -- The conjugate `χ⁻¹ φ χ` leads to the parent at the place of `ξ χ`.
  have image : (ξ.translate χ).IsMultiple (c.J.ξ.map (ℓ.comp (toRingHom _ _ χ))) :=
    (multiple.translate χ).symm.trans ((c.J.isMarking_ξ χ).map ℓ)
  have parent :
      e.IsExtremalNeighbour O (ξ.translate χ) ((χ⁻¹ * φ * χ) • e.baseVertex) e.baseVertex :=
    (SplitPrime.IsExtremalNeighbour.comap_iff image).1
      (lift.comap (e.conj_smul_baseVertex_mem hχ lift.mem_neighborsBelow))
  have away : (χ⁻¹ * φ * χ).away p = 1 := by simp [lift.away_eq_one]
  -- So `y` extends to a point `i` of `𝓑` whose image lies below `ξ χ (χ⁻¹ φ χ) = ξ φ χ`.
  obtain ⟨i, restricts, above⟩ := parent.exists_comp_eq away below
  exact ⟨_, ⟨i, restricts, rfl⟩, by simpa [← Point.translate_mul, mul_assoc] using! above⟩

variable (hψ : ψ ∈ T.integralGroup p)
include hψ

/-- For `ψ` integral at `p`, the entries of the gauge matrix are integral functions on the
intersection of the first chart with the translate of the second. -/
theorem hasGaugeIn_overlap : c.HasGaugeIn c' ψ (c.ring ⊔ ψ • c'.ring) 0 :=
  hasGaugeIn_sup le_rfl le_rfl (fun _ ↦ e.isEtaleTower.coeff_taylor_mem_overlap hψ)
    fun _ ↦ e.isEtaleTower.coeff_taylor_mem_overlap (inv_mem hψ)

local notation "𝔤" => hasGaugeIn_overlap (c := c) (c' := c') hψ

/-- A point of the overlap is determined by its image in `c`, so `y` has at most one value. -/
theorem eq_of_isValue_overlap {y' z'} (value : (𝔤).IsValue y y') (value' : (𝔤).IsValue y z') :
    y' = z' := by
  obtain ⟨s, below, rfl⟩ := value
  obtain ⟨s', below', rfl⟩ := value'
  rw [e.isEtaleTower.overlap_ext hψ (below.trans below'.symm)]

/-- If `ψ` carries the point of `y` to `x'` (`TranslatesTo`), then `y` has a value at `x'`. -/
theorem exists_isValue_overlap {x'} (joins : TranslatesTo ψ y.x x') :
    ∃ y', (𝔤).IsValue y y' ∧ y'.x = x' :=
  have ⟨s, below, image⟩ := joins
  ⟨_, ⟨s, below, rfl⟩, image⟩

section

variable [IsPadicRing p A] [IsDomain A] [(Ideal.span {(p : A)}).IsPrime]

/-- **Generically `ψ` commutes with taking parents.** Let `p` be prime in the `p`-adic domain `A`.
Let the framed point `y` over `A` reduce to the generic point modulo `p`, and let `ψ`, integral at
`p` (`integralGroup`), link it to `y'`. There is a map `π` of `A` to a `p`-adic ring, a completion
at the generic point modulo `p`: it is injective modulo `p` and inverts what `p` does not divide.
Over it `y` and `y'` have parents (`IsParent`) that are a value of the universal pair on the overlap
of `c` with the translate of `c'`. -/
theorem exists_isParent_overlap
    (generic : c.IsGenericIdeal ((Ideal.span {(p : A)}).comap y.x)) {y'}
    (link : c.IsHeckeTranslate c' ψ y y') :
    ∃ (B : Type) (_ : CommRing B) (_ : IsPadicRing p B) (π : A →+* B),
      π.IsInjectiveMod p ∧ (∀ a, ¬↑p ∣ a → IsUnit (π a)) ∧
        ∃ w w', IsParent (y.map π) w ∧ IsParent (y'.map π) w' ∧ (𝔤).IsValue w w' := by
  -- The ideal `(p)` is the centre of a valuation ring `O` of an algebraically closed field.
  obtain ⟨_, _, _, _, O, j, centre : (IsLocalRing.maximalIdeal O).comap j = .span {↑p}, embeds⟩ :=
    exists_valuationSubring_comap_eq p A
  rw [← centre] at generic
  replace link := link.map j
  -- The points lie below some `ξ` and `ξ ψ`, so their parents lie below `ξ φ` and `ξ φ ψ`.
  obtain ⟨ξ, linkAt⟩ := link.specialise O.subtype
  obtain ⟨φ, parents⟩ := exists_forall_isParent_below_translate linkAt.source generic
  obtain ⟨w, parent, above⟩ := parents (y.map j) 1 (one_mem _) (by simpa using! linkAt.source)
  obtain ⟨w', parent', above'⟩ := parents (y'.map j) ψ hψ linkAt.target
  -- Hence `ψ` carries the point of `w` to that of `w'`, and the frame that it carries over is that
  -- of `w'`, by `eq_of_frobeniusStep`.
  obtain ⟨z, across : (𝔤).IsValue w z, point : z.x = w'.x⟩ := exists_isValue_overlap hψ
    (translatesTo_of_isAbove O.subtype_injective (by simpa using! above) above')
  obtain rfl : z = w' :=
    link.eq_of_frobeniusStep across.isHeckeTranslate parent.isHeckeTranslate
      parent'.isHeckeTranslate point
  -- Pass to the completion of `O`.
  let κ := algebraMap O (PadicCompletion p O)
  have unit (a : A) (prime : ¬↑p ∣ a) : IsUnit (κ (j a)) :=
    .map κ (by simpa [← Ideal.mem_span_singleton, ← centre] using prime)
  exact ⟨_, _, inferInstance, κ.comp j, embeds, unit, _, _, by simpa using parent.map κ,
    by simpa using parent'.map κ, across.map κ⟩

/-- **Generically `ψ` keeps the matrix of Frobenius.** Let the symmetry `ψ` be integral at `p`, and
let `p` be prime in the `p`-adic domain `A`, which has a Frobenius lift `φ`. Let `y` be a point of
the chart `c` over `A`, with a basis of its fibre, that reduces to the generic point modulo `p`. Let
`y`, `y'` be a value of the universal pair on the intersection of `c` with the translate of the
chart `c'` by `ψ`. Then Frobenius has the same matrix at `y` and `y'`. -/
theorem isocrystal_eq_of_generic
    (generic : c.IsGenericIdeal ((Ideal.span {(p : A)}).comap y.x)) {y'}
    (value : (𝔤).IsValue y y') {φ : A →+* A} (hφ : φ.IsFrobeniusLift p) :
    c'.frobeniusStructure.isocrystal φ y' = c.frobeniusStructure.isocrystal φ y := by
  -- In the completion `π` at the generic point modulo `p` the symmetry `ψ` links the parents.
  obtain ⟨_, _, _, π, embeds, -, w, w', parent, parent', across⟩ :=
    exists_isParent_overlap hψ generic value.isHeckeTranslate
  -- The parents are parallel to `b φ(y)` and `b' φ(y')`.
  set b := c.frobeniusStructure.isocrystal φ y
  set b' := c'.frobeniusStructure.isocrystal φ y'
  have parallel {c : e.Chart} {y w} (parent : IsParent (.map y π) w) :
      c.bundle.IsParallelTransport w ((c.frobeniusStructure.isocrystal φ y • y.map φ).map π) :=
    parent.isParallelTransport.of_left (by simpa using (isParallelTransport_isocrystal hφ y).map π)
  -- The gauge matrix is horizontal, so the second parent is parallel to `b φ(y')` too.
  obtain ⟨z, joined, follows⟩ := across.exists_isParallelTransport (parallel parent)
  obtain rfl : z = (b • y'.map φ).map π :=
    eq_of_isValue_overlap hψ joined (((value.map φ).smul b).map π)
  -- So `b = b'` in the completion, and `A` embeds in it, being injective modulo `p`.
  have frames : b • y'.map φ = b' • y'.map φ :=
    Framed.map_injective embeds.injective ((parallel parent').unique follows)
  simpa using congr(($frames).h).symm

end

open WittVector renaming frobenius → σ in
/-- **Hecke maps prime to `p` commute with crystalline Frobenius.** Let `z` be a framed point over
the Witt vectors of a perfect domain, and let the change of basis `k` give its integral structure,
and its Hodge filtration modulo `J` (`IsStandardIn`). Let `ψ` carry the reduction of `z` by a local
map `π` to a point `s` (`TranslatesTo`). Then `z` lies in the overlap of the first chart with the
translate of the second, and its image `z'` under `ψ`, with the basis carried over (`IsValue`),
lifts `s` and has the same matrix of Frobenius, integral structure and filtration. -/
theorem exists_isValue_of_translatesTo {R : Type} [CommRing R] [IsDomain R] [CharP R p]
    [PerfectRing R p] [Algebra (WittVector p R) F] [IsRationalization (WittVector p R) F]
    {z : Framed m c.ring (WittVector p R)} {π : _ →+* B} [IsLocalHom π] {s k J}
    (joins : TranslatesTo ψ (π.comp z.x) s) (standard : c.bundle.IsStandardIn z k J) :
    ∃ z', π.comp z'.x = s ∧ (𝔤).IsValue z z' ∧
      c'.frobeniusStructure.isocrystal σ z' = c.frobeniusStructure.isocrystal σ z ∧
        c'.bundle.IsStandardIn z' k J := by
  -- The Taylor expansion `y` of `z` extends to the intersection of the charts, so has a value `y'`.
  -- At the origin this gives `z'`.
  let A := MvPowerSeries (Fin D.dim) (WittVector p R)
  let y : Framed m c.ring A := ⟨c.bundle.taylor z.x, z.h.map (C : _ →+* A).rationalize⟩
  have origin : y.map constantCoeff = z :=
    Framed.ext (RingHom.ext (by simp [y, A])) (by simp [y, A])
  rw [← origin] at joins standard ⊢
  obtain ⟨_, extended, lifts⟩ :=
    e.isEtaleTower.exists_comp_eq_of_translatesTo hψ (π := π.comp constantCoeff) (x := y.x) joins
  obtain ⟨y', value : (𝔤).IsValue y y', rfl⟩ := exists_isValue_overlap hψ extended
  -- As `A / p` is a domain, the two families have the same matrix of Frobenius.
  let Φ : A →+* A := frobenius p σ
  have hΦ : Φ.IsFrobeniusLift p := isFrobeniusLift_frobenius WittVector.isFrobeniusLift_frobenius
  have series : c'.frobeniusStructure.isocrystal Φ y' = c.frobeniusStructure.isocrystal Φ y :=
    isocrystal_eq_of_generic hψ (y := y) (isGenericIdeal_comap_taylor z.x) value hΦ
  -- Put `X = 0` in the value and in this equation.
  replace value := value.map constantCoeff
  refine ⟨y'.map constantCoeff, lifts, value, ?_, ?_⟩
  · simpa only [map_isocrystal hΦ constantCoeff_comp_frobenius.symm] using
      congr(($series).map (constantCoeff : A →+* _).rationalize)
  · -- The two frames differ by the gauge matrix at a point `ℓ` of the overlap, which is integral.
    have link := value.isHeckeTranslate
    obtain ⟨ℓ, -, frame⟩ := value
    exact link.isStandardIn ((𝔤).divided.1.map ℓ) (by simp [← frame]) standard

end HermitianDatum.CongruenceTower.DeRhamPrime.Chart


