import Lib.Abelian.Reduction.Multipliers
import Lib.Abelian.Semistable.SmoothValuation
import Lib.Abelian.Semistable.Semiabelian

/-!
# Components of a closed fibre and multiplication by `n`

This file is a step in showing that a semistable model of an abelian variety computes its stable
Faltings height (`Lib.Abelian.Semistable.Multipliers`). Let `𝒩` be a smooth model over `𝓞 L` of an
abelian variety `A`, and `w` a prime of the number field `L`. A *component* of the fibre over `w` is
given by its generic point `z` and the valuation `v` of the function field whose ring is the local
ring at `z`. It has *uniform denominators* if each rational vector field on `A` has a nonzero
constant multiple that preserves the rings of all the valuations `v ∘ [n]^*`. On a semistable or
semi-abelian model, some component over each prime has this property
(`exists_hasUniformDenominators_of_locallyQuasiFinite`,
`HasSemiabelianReduction.exists_hasUniformDenominators`). Indeed `z` lies on a complete part of a
fibre of `[n]`, because `[n]` is quasi-finite, or universally closed on a semi-abelian group. A
function without poles there is constant, so `[n]` does not contract the component: `v ∘ [n]^*` is
again a component (`IsFibreComponent.comap_of_universallyClosed`).
The components are disjoint, because the fibre is smooth, and a model is quasi-compact (and
separated) by definition, so there are only finitely many (`finite_setOf_isFibreComponent`), and on
each of them a vector field has a denominator.

Reference: a step towards Milne, *Abelian Varieties* (notes v2.0), 2008, I Thm 17.3 and IV §6;
Pazuki, *Heights, ranks and regulators of abelian varieties*, 2016, Prop. 3.4(1); SGA 7, IX.
-/

open CategoryTheory AlgebraicGeometry Limits MonObj NumberField IsDedekindDomain IsLocalRing
  FunctionField TopologicalSpace
open CommRingCat (ofHom)
open scoped NNReal

namespace AbelianVariety.SmoothModel

variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
  {𝒩 : SmoothModel A (𝓞 L)}
  {w : HeightOneSpectrum (𝓞 L)} {v : Valuation A.functionField ℝ≥0} {x z : 𝒩.left}
  {φ : A.functionField} {c : L}

instance : IsNoetherian 𝒩.left :=
  have := 𝒩.quasiCompact
  𝒩.hom.isNoetherian_source

instance : 𝒩.left.IsSeparated :=
  have := 𝒩.separated
  𝒩.hom.isSeparated_source

/-! ### Components of a closed fibre -/

variable (w v z) in
/-- The point `z` of the model and the valuation `v` of the function field describe a *component* of
the fibre over `w`: the local ring at `z` is the ring of `v`, which lies above `w`. So `z` is the
generic point of an irreducible component of the fibre, and `v` measures the order of vanishing
along it. -/
structure IsFibreComponent : Prop where
  /-- The valuation ring of `v` meets `L` in that of `w`. -/
  liesOver : v.valuationSubring.LiesOver w.valuationRing
  /-- The local ring at `z` is the valuation ring of `v`. -/
  stalk_eq : 𝒩.isModel.stalk z = integerSubalgebra L v

/-- A function that is regular at a point `x` of a component has no pole along that component. -/
theorem IsFibreComponent.subset (h : IsFibreComponent w v z) (hx : z ⤳ x) :
    (𝒩.isModel.stalk x : Set A.functionField) ⊆ v.valuationSubring :=
  (𝒩.isModel.stalk_le_of_specializes hx).trans_eq h.stalk_eq

/-- A member of `w` vanishes along each component of the fibre over `w`. -/
theorem IsFibreComponent.valuation_lt_one (h : IsFibreComponent w v z) {a} (ha : a ∈ w.asIdeal) :
    v.valuationSubring.valuation (algebraMap (𝓞 L) A.functionField a) < 1 :=
  h.liesOver.comap_isEquiv.lt_one_iff_lt_one.2 ((w.valuation_lt_one_iff_mem a).2 ha)

/-- Every point of a component of the fibre over `w` lies over `w`. -/
theorem IsFibreComponent.hom_eq (h : IsFibreComponent w v z) (hx : z ⤳ x) :
    𝒩.hom x = ⟨_, w.isPrime⟩ := by
  refine PrimeSpectrum.ext (w.isMaximal.eq_of_le (𝒩.hom x).isPrime.ne_top fun a ha ↦ ?_).symm
  exact 𝒩.isModel.mem_asIdeal_iff.2
    fun unit ↦ (h.valuation_lt_one ha).ne (unit.valuation_eq_one (h.subset hx))

/-- Let `x` be a point of the model `𝒩` over the prime `w`, and `φ` a rational function. If `φ` is
regular at `x` but a constant multiple `c φ` is not, then `c φ` has a pole along a component of the
fibre through `x`. -/
theorem exists_isFibreComponent_of_notMem_stalk (hx : 𝒩.hom x = ⟨_, w.isPrime⟩)
    (mem : φ ∈ 𝒩.isModel.stalk x) (notMem : c • φ ∉ 𝒩.isModel.stalk x) :
    ∃ v z, IsFibreComponent w v z ∧ z ⤳ x ∧ c • φ ∉ 𝒩.isModel.stalk z := by
  -- The function `c φ` has a pole at a generisation `z` whose local ring `O` is a valuation ring.
  -- This smooth place contains `φ`, so not `c`; it is the ring of a valuation above a prime `w'`.
  obtain ⟨z, specializes, pole, valuation⟩ := 𝒩.isModel.exists_specializes_stalk_eq_notMem notMem
  let O := 𝒩.isModel.stalk z
  have place : IsSmoothPlace L O := ⟨valuation, inferInstance, inferInstance⟩
  have constant : algebraMap L _ c ∉ O := fun c_mem ↦ pole <|
    Algebra.smul_def c φ ▸ mul_mem c_mem (𝒩.isModel.stalk_le_of_specializes specializes mem)
  obtain ⟨w', v, above, ring_eq⟩ := exists_valuation_of_isSmoothPlace place constant
  have component : IsFibreComponent w' v z := ⟨above, ring_eq⟩
  -- Both primes lie below `x`.
  rw [component.hom_eq specializes] at hx
  obtain rfl : w' = w := HeightOneSpectrum.ext congr(($hx).asIdeal)
  exact ⟨v, z, component, specializes, pole⟩

/-- Every point over `w` lies on a component of the fibre over `w`. -/
theorem exists_isFibreComponent_specializes (hx : 𝒩.hom x = ⟨_, w.isPrime⟩) :
    ∃ v z, IsFibreComponent w v z ∧ z ⤳ x := by
  -- Take a pole of the constant `1 / p`.
  have := Algebra.charZero_of_charZero L A.functionField
  have notMem : (w.p : L)⁻¹ • (1 : A.functionField) ∉ 𝒩.isModel.stalk x := by
    simpa [Algebra.smul_def, hx, w.natCast_mem_iff, IsUnitIn, w.prime_p.ne_zero] using
      𝒩.isModel.mem_asIdeal_iff (y := x) (r := w.p)
  obtain ⟨v, z, component, specializes, -⟩ :=
    exists_isFibreComponent_of_notMem_stalk hx (one_mem _) notMem
  exact ⟨v, z, component, specializes⟩

namespace IsFibreComponent

variable (h : IsFibreComponent w v z)
include h

/-- The ring of a component is a smooth place. -/
theorem isSmoothPlace : IsSmoothPlace L (integerSubalgebra L v) :=
  ⟨v.valuationSubring.mem_or_inv_mem, h.stalk_eq ▸ inferInstance, h.stalk_eq ▸ inferInstance⟩

/-- A component has `dim A` integral functions whose residues are algebraically independent over
those of `L`. -/
theorem exists_isGaussFamily : ∃ S : Fin A.dim → _, v.IsGaussFamily L S :=
  ((isSmoothPlace_iff h.liesOver A.trdeg_functionField).1 h.isSmoothPlace).2

/-- The stalk of the model `𝒩` at the generic point `z` of a component is isomorphic to the
valuation ring of `v`, its image in the function field. -/
noncomputable def stalkEquiv : 𝒩.left.presheaf.stalk z ≃+* v.valuationSubring :=
  (𝒩.isModel.stalkMap z).equivOfRangeEq (𝒩.isModel.stalkMap_injective z) congr($h.stalk_eq)

/-- The generic point of a component is the centre of its valuation ring. -/
theorem isCentre : IsCentre 𝒩.functionFieldPoint v.valuationSubring z :=
  𝒩.isModel.isCentre_of_dominates <| h.stalk_eq ▸ ⟨le_rfl,
    fun _ _ unit ↦ (v.valuationSubring.valuation_eq_one_iff_isUnitIn.1 unit).2.2⟩

/-- **The components of a fibre are disjoint**: two components through one point have the same
generic point. -/
theorem eq_of_specializes (hx : z ⤳ x) {v' z'} (h' : IsFibreComponent w v' z') (hx' : z' ⤳ x) :
    z' = z := by
  -- As the fibre is smooth, `w` generates a prime `𝔭` of the local ring `B` at `x`. It is the
  -- centre of some valuation ring `U`.
  let B := 𝒩.isModel.stalk x
  let 𝔭 := w.asIdeal.map (algebraMap _ B)
  have le {v z} (h : IsFibreComponent w v z) (hx : z ⤳ x) : 𝔭 ≤ centre B _ (h.subset hx) :=
    Ideal.map_le_iff_le_comap.2 fun _ hr ↦ (mem_centre (h.subset hx)).2 (h.valuation_lt_one hr)
  have : 𝔭.IsPrime := w.asIdeal.isPrime_map_of_formallySmooth _ B
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (le h hx))
  obtain ⟨U, hU, eq : 𝔭 = centre B U hU⟩ := exists_eq_centre 𝔭
  obtain ⟨π, mem, ne⟩ := w.asIdeal.ne_bot_iff.1 w.ne_bot
  have ne_top : U ≠ ⊤ :=
    ne_top_of_valuation_lt_one (by simpa) ((mem_centre hU).1 (eq.le (Ideal.mem_map_of_mem _ mem)))
  -- The ring of a component through `x` is a localisation of `B` that lies in `U`. As a Noetherian
  -- valuation ring it has dimension at most one, so it is `U`.
  have ring_eq {v z} (h : IsFibreComponent w v z) (hx : z ⤳ x) : v.valuationSubring = U := by
    have local_eq : (localAt B v.valuationSubring : Set A.functionField) = v.valuationSubring :=
      congr($((𝒩.isModel.stalk_eq_localAt_stalk h.isCentre hx).symm.trans h.stalk_eq))
    have sub : v.valuationSubring ≤ U :=
      local_eq.ge.trans (localAt_subset_of_centre_le _ hU (eq.ge.trans (le h hx)))
    have := isNoetherianRing_of_ringEquiv _ h.stalkEquiv
    exact ValuationSubring.eq_of_le_of_ne_top _ sub ne_top
  -- On the separated model this ring has only one centre.
  exact IsCentre.unique (ring_eq h' hx' ▸ h'.isCentre) (ring_eq h hx ▸ h.isCentre)

/-- If `φ` is regular at `x` and a constant multiple `c φ` has no pole on the component through `x`,
then `c φ` is regular at `x`. -/
theorem mem_stalk (hx : z ⤳ x) (mem : φ ∈ 𝒩.isModel.stalk x)
    (regular : c • φ ∈ 𝒩.isModel.stalk z) : c • φ ∈ 𝒩.isModel.stalk x := by
  by_contra notMem
  obtain ⟨v', z', h', hx', pole⟩ :=
    exists_isFibreComponent_of_notMem_stalk (h.hom_eq hx) mem notMem
  exact pole (h.eq_of_specializes hx h' hx' ▸ regular)

open Filter in
/-- Each vector field, multiplied by a high power of the residue characteristic, maps the local ring
at the generic point `z` of a component into itself. -/
theorem eventually_derivation_mem (D : Derivation L A.functionField A.functionField) :
    ∀ᶠ e : ℕ in atTop, ∀ φ ∈ 𝒩.isModel.stalk z,
      (w.p : L) ^ e • D φ ∈ 𝒩.isModel.stalk z := by
  -- It is enough to be integral on coordinates `T`.
  let p : L := w.p
  obtain ⟨T, chart⟩ : ∃ T : Fin A.dim → _, IsLocalCoordinates (𝒩.isModel.stalk z) T :=
    exists_isLocalCoordinates_of_formallySmooth _ (A.trdeg_functionField.trans (by simp))
  have small (l) : ∀ᶠ e : ℕ in atTop, v (p ^ e • D (T l)) ≤ 1 := by
    simpa [p, Algebra.smul_def] using
      v.eventually_pow_mul_le_one h.liesOver.map_p_lt_one (D (T l))
  filter_upwards [eventually_all.2 small] with e on_coordinates
  exact chart.derivation_apply_mem_of_forall_apply_mem (p ^ e • D)
    fun l ↦ h.stalk_eq.ge (on_coordinates l)

end IsFibreComponent

variable (𝒩 w) in
/-- A closed fibre has finitely many components. -/
theorem finite_setOf_isFibreComponent : {z : 𝒩.left | ∃ v, IsFibreComponent w v z}.Finite := by
  -- The fibre is closed in a Noetherian space, so it is a finite union of irreducible closed sets.
  have closed : IsClosed (𝒩.hom ⁻¹' {⟨_, w.isPrime⟩}) :=
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 w.isMaximal).preimage 𝒩.hom.continuous
  obtain ⟨S, finite, isClosed, irreducible, cover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible closed
  -- Each of them lies on the component through its generic point `ξ`, so it meets no other.
  have single (t) (ht : t ∈ S) : {z ∈ t | ∃ v, IsFibreComponent w v z}.Finite := by
    obtain ⟨ξ, generic⟩ := QuasiSober.sober (irreducible t ht) (isClosed t ht)
    obtain ⟨v', z', h', near⟩ := exists_isFibreComponent_specializes (cover.ge ⟨t, ht, generic.mem⟩)
    exact (Set.finite_singleton z').subset fun z ⟨mem, v, h⟩ ↦
      h'.eq_of_specializes (near.trans (generic.specializes mem)) h specializes_rfl
  refine (finite.biUnion single).subset fun z ⟨v, h⟩ ↦ ?_
  obtain ⟨t, ht, mem⟩ := cover.le (h.hom_eq specializes_rfl)
  exact Set.mem_biUnion ht ⟨mem, v, h⟩

/-! ### The image of a component under an endomorphism

Here `f` is an endomorphism of the model, and `i` the pull-back of functions along it. -/

namespace IsFibreComponent

variable (h : IsFibreComponent w v z) {f : 𝒩.left ⟶ 𝒩.left}
  {i : A.functionField →ₐ[L] A.functionField}
  (hf : 𝒩.functionFieldPoint ≫ f = Spec.map (ofHom (i : _ →+* _)) ≫ 𝒩.functionFieldPoint)
include h

local notation "O" => v.valuationSubring

variable (f) in
/-- Let a component have the generic point `z` and the valuation ring `O`, which is the local ring
at `z`. The pull-back of germs along the endomorphism `f` of the model embeds the residue field of
the point `f z` in the residue field of `O`. -/
noncomputable def residueMap : 𝒩.left.residueField (f z) →+* ResidueField O :=
  (ResidueField.mapEquiv h.stalkEquiv).toRingHom.comp (f.residueFieldMap z).hom

/- The endomorphism `f` restricts to a universally closed morphism `g` from a subscheme `Y` that
contains `z` to a subscheme `Y'`. So the part in `Y` of each fibre of `f` is complete. -/
variable {Y Y' : Scheme.{0}} {j : Y ⟶ 𝒩.left} {j' : Y' ⟶ 𝒩.left} [IsPreimmersion j]
  [IsPreimmersion j'] {g : Y ⟶ Y'} [UniversallyClosed g] (restricts : j ≫ f = g ≫ j')
  (mem : z ∈ Set.range j)
include hf restricts mem

/-- Let `z` be the generic point of a component of the fibre over `w`, with the local ring `O`. Let
the endomorphism `f`, with the pull-back `i` of functions, be universally closed on a subscheme `Y`
through `z`. Let `b` be regular at `f z`, and let the constant multiple `a = c • i b` lie in `O`.
Then the residue of `a` is algebraic over the residue field of `f z`. (It is a function without
poles on a complete variety, the closure of `z` in the part in `Y` of its fibre under `f`.) -/
theorem isIntegralElem_residue {a : O} {b} (hb : b ∈ 𝒩.isModel.stalk (f z))
    (ha : a.1 = c • i b) : (h.residueMap f).IsIntegralElem (residue O a) := by
  -- Read `a` as a germ at `z`. We show that its residue lies in each valuation ring `V` over the
  -- residue field of `f z`.
  obtain ⟨a, rfl⟩ := h.stalkEquiv.surjective a
  suffices (f.residueFieldMap z).hom.IsIntegralElem (𝒩.left.residue z a) from this.map _
  algebraize [(f.residueFieldMap z).hom]
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦ ?_
  -- The points `z` and `f z`, with values in their residue fields, come from points `p` of `Y` and
  -- `r` of `Y'`, and `g` maps `p` to `r`.
  have lift {Z} (j : Z ⟶ 𝒩.left) [IsPreimmersion j] {x} (hx : x ∈ Set.range j) :
      ∃ p, p ≫ j = 𝒩.left.fromSpecResidueField x :=
    exists_comp_eq_of_mem_range j ((Scheme.fromSpecResidueField_apply x _).symm ▸ hx)
  have commutes (y) : j' (g y) = f (j y) := congr($restricts.symm y)
  obtain ⟨p, hp : p ≫ j = 𝒩.left.fromSpecResidueField z⟩ := lift j mem
  obtain ⟨r, hr : r ≫ j' = 𝒩.left.fromSpecResidueField (f z)⟩ :=
    lift j' (mem.elim fun x hx ↦ ⟨g x, by rw [commutes, hx]⟩)
  have square : p ≫ g = Spec.map (f.residueFieldMap z) ≫ r := by
    simp [← cancel_mono j', hr, ← restricts, reassoc_of% hp]
  -- The ring `V` has the centre `r s` on `Y'`, and by the valuative criterion a centre `y` above
  -- it.
  obtain ⟨_, ⟨s, rfl⟩, on_Y' : IsCentre (p ≫ g) V (r s)⟩ :=
    exists_isCentre_mem_range square.symm hV
  obtain ⟨y, on_Y, above : g y = r s⟩ := on_Y'.exists_lift
  have centre : IsCentre (𝒩.left.fromSpecResidueField z) V (j y) := hp ▸ on_Y.comp j
  have near : z ⤳ j y := Scheme.fromSpecResidueField_apply z _ ▸ centre.specializes
  have same : f (j y) = f z :=
    calc f (j y) = j' (r s) := by rw [← commutes, above]
      _ = f z := by simpa using congr($hr s)
  -- As `y` lies in the fibre of `f` through `z`, the function `i b` is regular at `j y`, and so is
  -- `c • i b`. Hence the germ is that of a section `σ` near `j y`.
  let M := 𝒩.isModel
  have pullback_mem : i b ∈ M.stalk (j y) := M.map_mem_stalk M hf (by rwa [same])
  have multiple_mem : c • i b ∈ M.stalk (j y) := h.mem_stalk near pullback_mem ⟨a, ha⟩
  obtain ⟨U, hU, σ, value : sectionValue _ U σ = c • i b⟩ := M.mem_stalk.1 multiple_mem
  have hz : z ∈ U := near.mem_open U.isOpen hU
  obtain rfl : 𝒩.left.presheaf.germ U z hz σ = a :=
    M.stalkMap_injective z ((M.stalkMap_germ hz σ).trans (value.trans ha.symm))
  -- The residue of the germ is the value of `σ` at `z`, which lies in `V` as `U` holds the centre.
  have residue_eq : 𝒩.left.residue z (𝒩.left.presheaf.germ U z hz σ) =
      sectionValue (𝒩.left.fromSpecResidueField z) U σ := by
    rw [← sectionValue_fromSpecStalk]
    exact (sectionValue_specMap_comp (le_preimage_fromSpecStalk hz) _ σ).symm
  exact residue_eq ▸ centre.sectionValue_mem hU σ

/-- Let `f` be universally closed on a subscheme `Y` through the generic point `z` of a component.
If the pull-back `t` under `f` of a rational function is regular at `z`, its residue is algebraic
over the residue field of `f z`. That is, the residue field of `v ∘ i` is algebraic over it. -/
theorem isIntegralElem_residue_of_mem_fieldRange {t : O} (ht : t.1 ∈ i.fieldRange) :
    (h.residueMap f).IsIntegralElem (residue O t) := by
  -- Let `t = i a / i b`. A constant multiple `u` of `i b` is a unit, and `u t` is the same multiple
  -- of `i a`.
  obtain ⟨φ, eq : i φ = t⟩ := ht
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝒩.isModel.stalk (f z)) φ
  have ne : i b ≠ 0 := by simpa using hb
  obtain ⟨c, hc⟩ := exists_valuation_eq_of_isSmoothPlace h.liesOver h.isSmoothPlace (i b)
  have unit : v (c⁻¹ • i b) = 1 := by simp [Algebra.smul_def, ← hc, ne]
  let u : O := ⟨_, unit.le⟩
  have product : (u * t).1 = c⁻¹ • i a := by simp [u, ← eq, mul_div_cancel₀ _ ne]
  have u_ne : residue O u ≠ 0 := (v.residue_eq_zero_iff_lt_one u).not.2 unit.not_lt
  -- The residues of `u` and `u t` are algebraic.
  algebraize [h.residueMap f]
  have denominator := h.isIntegralElem_residue hf restricts mem (a := u) b.2 rfl
  have numerator := h.isIntegralElem_residue hf restricts mem a.2 product
  simpa [u_ne] using! (IsIntegral.inv denominator).mul numerator

/-- **A map with complete fibres does not contract a component.** Let the endomorphism `f` of the
model induce `i` on the function field. Let a component of a closed fibre have the valuation `v` and
the generic point `z`, and let `f` be universally closed on a subscheme through `z`. Then `f z` is
the generic point of a component over the same prime, with the valuation `v ∘ i`. -/
theorem comap_of_universallyClosed : IsFibreComponent w (v.comap i.toRingHom) (f z) := by
  -- The valuation `v ∘ i` dominates the local ring `B` at `f z`. The residues of `i B` lie in `k`,
  -- and the residues of all pull-backs are algebraic over them.
  let B := 𝒩.isModel.stalk (f z)
  have below : Dominates ((O).comap i.toRingHom) B :=
    𝒩.isModel.dominates_comap_stalk (hf ▸ h.isCentre.comp f)
  let ρ (b : B) : O := ⟨i b, below.subset b.2⟩
  let k := Algebra.adjoin (v.constantResidueField L) (Set.range (residue O ∘ ρ))
  have values : ∀ b, h.residueMap f b ∈ k := residue_surjective.forall.2 fun b ↦
    Algebra.subset_adjoin ⟨⟨_, b, rfl⟩,
      congrArg (residue O) (Subtype.ext (𝒩.isModel.stalkMap_stalkMap _ hf z b).symm)⟩
  have pullback (t : O) (ht : t.1 ∈ i.fieldRange) : IsIntegral k (residue O t) :=
    .of_comp (f := (h.residueMap f).codRestrict k values)
      (h.isIntegralElem_residue_of_mem_fieldRange hf restricts mem ht)
  -- The field of pull-backs has full transcendence degree, so by Abhyankar's inequality `dim A`
  -- pull-backs `i T` have independent residues. Exchange them for a family `S` in `B`.
  obtain ⟨_, gauss⟩ := h.exists_isGaussFamily
  have dim := A.trdeg_functionField
  obtain ⟨T, gauss_T⟩ : ∃ T : Fin A.dim → _, v.IsGaussFamily L (i ∘ T) :=
    (gauss.exists_comap i dim.ge dim.le (by simp)).imp fun _ ↦
      (v.isGaussFamily_comap_algHom_iff i).1
  let T' (l) : O := ⟨i (T l), gauss_T.le_one l⟩
  obtain ⟨S, independent : AlgebraicIndependent _ (residue O ∘ ρ ∘ S)⟩ :=
    ((v.isGaussFamily_iff_algIndependent_residue rfl rfl T').1 gauss_T).exists_comp_of_isAlgebraic
      fun l ↦ (pullback _ ⟨T l, rfl⟩).isAlgebraic
  have gauss_S : (v.comap i.toRingHom).IsGaussFamily L (B.val ∘ S) :=
    (v.isGaussFamily_comap_algHom_iff i).2
      ((v.isGaussFamily_iff_algIndependent_residue rfl rfl (ρ ∘ S)).2 independent)
  -- So the normal ring `B` is the ring of `v ∘ i`.
  have above : (v.comap i.toRingHom).valuationSubring.LiesOver w.valuationRing := by
    -- The map `i` fixes the constants.
    rw [← h.liesOver]
    ext c
    simp
  have : IsIntegrallyClosed B := .of_formallySmooth (𝓞 L) B
  have basis : IsTranscendenceBasis L (B.val ∘ S) :=
    A.isTranscendenceBasis_of_algebraicIndependent gauss_S.algebraicIndependent
  exact ⟨above, gauss_S.eq_integerSubalgebra basis below fun l ↦ (S l).2⟩

end IsFibreComponent

/-! ### Multiplication by `n` -/

variable (𝒩) in
/-- The endomorphism `f` of the model restricts to multiplication by `n` on the generic fibre. -/
def ExtendsNsmul (n : ℕ) (f : 𝒩.left ⟶ 𝒩.left) : Prop :=
  𝒩.generic ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic

/-- If `f` extends `[n]` to the model, it acts by the pull-back `[n]^*` of functions on the generic
point of the model (`functionFieldPoint`). -/
theorem ExtendsNsmul.functionFieldPoint_comp {n : ℕ} {f} (hf : 𝒩.ExtendsNsmul n f) (hn : n ≠ 0) :
    𝒩.functionFieldPoint ≫ f =
      Spec.map (ofHom (A.nsmulPullback hn : _ →+* _)) ≫ 𝒩.functionFieldPoint := by
  -- `P` is the generic point of `A`, as a point with values in the function field.
  let P := (A.pointOfEmbedding (.id L _)).toMul
  have P_eq : P.left = A.toOver.left.fromSpecStalk _ :=
    congr($(Spec.map_id _) ≫ _).trans (Category.id_comp _)
  calc 𝒩.functionFieldPoint ≫ f = (P ≫ 𝟙 A.toOver ^ n).left ≫ 𝒩.generic := by
        rw [functionFieldPoint, Category.assoc, hf, ← P_eq, ← Over.comp_left_assoc]
    _ = (A.pointOfEmbedding (.comp (.id L _) (A.nsmulPullback hn))).toMul.left ≫ 𝒩.generic := by
        rw [A.pointOfEmbedding_comp_nsmulPullback, AbelianVariety.toMul_nsmul]
    _ = _ := Category.assoc ..

variable (𝒩 w) in
/-- If all the valuations `v ∘ [n]^*`, `n ≠ 0`, are components of the fibre over `w`, then `v` has
uniform denominators: each vector field has a nonzero constant multiple that preserves their
rings. -/
theorem hasUniformDenominators_of_isFibreComponent (image : ∀ (n : ℕ) (hn : n ≠ 0),
    ∃ z : 𝒩.left, IsFibreComponent w (v.comap (A.nsmulPullback hn).toRingHom) z) :
    A.HasUniformDenominators v.valuationSubring := by
  -- One power of the residue characteristic serves for the finitely many components.
  intro D
  obtain ⟨e, preserves⟩ := ((𝒩.finite_setOf_isFibreComponent w).eventually_all.2
    fun _ ⟨_, h⟩ ↦ h.eventually_derivation_mem D).exists
  refine ⟨w.p ^ e, by simp [w.prime_p.ne_zero], fun n hn φ le ↦ ?_⟩
  obtain ⟨z, h⟩ := image n hn
  exact h.stalk_eq.le (preserves z ⟨_, h⟩ φ (h.stalk_eq.ge le))

/-- Let the model be *semistable*: all its fibres are nonempty, and multiplication `[n]` by each
`n > 0` extends to a locally quasi-finite endomorphism of it. (This excludes an additive group in a
fibre of characteristic `p`, as `[p]` contracts it.) Then the fibre over each prime has a component
`v` with uniform denominators: each vector field has a nonzero constant multiple that preserves the
rings of all `v ∘ [n]^*`, `n ≠ 0`. -/
theorem exists_hasUniformDenominators_of_locallyQuasiFinite (onto : Surjective 𝒩.hom)
    (multiple : ∀ n : ℕ, 0 < n → ∃ f, LocallyQuasiFinite f ∧ 𝒩.ExtendsNsmul n f)
    (w : HeightOneSpectrum (𝓞 L)) : ∃ v, ∃ z : 𝒩.left, IsFibreComponent w v z ∧
    A.HasUniformDenominators v.valuationSubring := by
  obtain ⟨x, hx⟩ := onto.surj ⟨_, w.isPrime⟩
  obtain ⟨v, z, component, -⟩ := exists_isFibreComponent_specializes hx
  refine ⟨v, z, component, 𝒩.hasUniformDenominators_of_isFibreComponent w fun n hn ↦ ?_⟩
  -- The fibre of `f` through `z` is finite over the residue field of `f z`, so complete.
  obtain ⟨f, _, hf⟩ := multiple n hn.bot_lt
  have : IsFinite (f.fiberToSpecResidueField (f z)) := inferInstance
  exact ⟨f z, component.comap_of_universallyClosed (hf.functionFieldPoint_comp hn) (f.fiber_fac _)
    ⟨_, f.fiberι_asFiber z⟩⟩

end AbelianVariety.SmoothModel

/-! ### Semi-abelian models -/

namespace AbelianVariety.SmoothModel

open GroupScheme

variable {L : Type} [Field L] {A : AbelianVariety L} {𝒢 : SmoothModel A (𝓞 L)}
  {law : GrpObj (Over.mk 𝒢.hom)}

open scoped CategoryTheory.Obj in
open MonoidalCategory CartesianMonoidalCategory in
/-- A group law on a smooth model that extends the group law of `A` is commutative. -/
theorem IsLaw.isCommMonObj (h : IsLaw 𝒢 law) : IsCommMonObj (Over.mk 𝒢.hom) := by
  -- The isomorphism `ψ` of `A` with the generic fibre `F 𝒢` is the homomorphism `φ`, as both
  -- projections agree. So the generic fibre is commutative.
  obtain ⟨φ, φ_fst⟩ := h
  let e := Spec.algebraMap (𝓞 L) L
  let F := Over.pullback e
  let ψ : A.toOver ≅ F.obj (.mk 𝒢.hom) := Over.isoMk 𝒢.isPullback.isoPullback
  have same : ψ.hom = φ.hom.hom := Over.OverMorphism.ext <| pullback.hom_ext
    (𝒢.isPullback.isoPullback_hom_fst.trans φ_fst.symm) (ψ.hom.w.trans φ.hom.hom.w.symm)
  have : IsMonHom ψ.hom := same ▸ φ.hom.isMonHom_hom
  have generic : IsCommMonObj (F.obj (.mk 𝒢.hom)) := .of_mono ψ.inv
  -- The square `T` of the model is flat, so its generic fibre is schematically dense, like `e`.
  let T := Over.mk 𝒢.hom ⊗ Over.mk 𝒢.hom
  have : Flat T.hom := inferInstanceAs (Flat (pullback.fst 𝒢.hom 𝒢.hom ≫ 𝒢.hom))
  -- The model is separated, and two maps from `T` to it commute on the generic fibre.
  have comm (x y : T ⟶ Over.mk 𝒢.hom) : x * y = y * x := by
    have on_generic : F.map (x * y) = F.map (y * x) := by rw [F.map_mul, F.map_mul, _root_.mul_comm]
    ext1
    refine ext_of_isSchemeTheoreticallyDominant (Z := 𝒢.left) (pullback.fst T.hom e) ?_
    simpa [F] using! congr(($on_generic).left ≫ pullback.fst _ _)
  exact ⟨by simpa [MonObj.mul_eq_mul, MonObj.comp_mul] using comm (snd _ _) (fst _ _)⟩

/-- The fibre of a model with semi-abelian reduction over each prime has a component `v` with
uniform denominators: each vector field has a nonzero constant multiple that preserves the rings of
all `v ∘ [n]^*`, `n ≠ 0`. -/
theorem HasSemiabelianReduction.exists_hasUniformDenominators [NumberField L]
    (h : HasSemiabelianReduction 𝒢)
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v, ∃ z : 𝒢.left, 𝒢.IsFibreComponent w v z ∧
    A.HasUniformDenominators v.valuationSubring := by
  -- The fibre `G` over `w` is a closed subscheme with an open semi-abelian subgroup `G₀`.
  obtain ⟨law, isLaw, fibres⟩ := h
  let := Ideal.Quotient.field w.asIdeal
  let q := Ideal.Quotient.mk w.asIdeal
  let G := baseChange q (.mk (.mk 𝒢.hom))
  obtain ⟨G₀, j : G₀ ⟶ G, isOpen, semiabelian⟩ := fibres _ q Ideal.Quotient.mk_surjective
  have : IsClosedImmersion (Spec.map (ofHom q)) :=
    .spec_of_surjective _ Ideal.Quotient.mk_surjective
  let fibre : G.X.left ⟶ 𝒢.left := pullback.fst _ _
  have : IsClosedImmersion fibre := inferInstanceAs (IsClosedImmersion (pullback.fst 𝒢.hom _))
  have point : Set.range (Spec.map (ofHom q)) = {⟨_, w.isPrime⟩} :=
    Set.range_unique.trans (congrArg _ (PrimeSpectrum.ext Ideal.mk_ker))
  have range_eq : Set.range fibre = 𝒢.hom ⁻¹' {⟨_, w.isPrime⟩} :=
    point ▸ Scheme.Pullback.range_fst ..
  -- The component through the origin lies in the fibre, so it meets the open part `G₀`.
  let i := j.hom.hom.left ≫ fibre
  let origin := j.hom.hom.left (η[G₀.X].left (closedPoint (𝓞 L ⧸ w.asIdeal)))
  obtain ⟨v, z, component, near : z ⤳ fibre origin⟩ :=
    𝒢.exists_isFibreComponent_specializes (range_eq.le ⟨origin, rfl⟩)
  have mem : z ∈ Set.range i := by
    obtain ⟨y, rfl⟩ := range_eq.ge (component.hom_eq specializes_rfl)
    obtain ⟨x, rfl⟩ := (fibre.isEmbedding.specializes_iff.1 near).mem_open
      j.hom.hom.left.isOpenEmbedding.isOpen_range ⟨_, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨v, z, component, 𝒢.hasUniformDenominators_of_isFibreComponent w fun n hn ↦ ?_⟩
  -- The group `G₀` is commutative and Noetherian, because the model is. For such a semi-abelian
  -- group `[n]` is universally closed.
  have commutative : IsCommMonObj G₀.X :=
    have : IsCommMonObj (Over.mk 𝒢.hom) := isLaw.isCommMonObj
    have : IsCommMonObj G.X := Functor.isCommMonObj_obj (F := Over.pullback _) (M := Over.mk 𝒢.hom)
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    .of_mono j.hom.hom
  have noetherian : NoetherianSpace G₀.X.left := i.isEmbedding.isInducing.noetherianSpace
  have closed : UniversallyClosed (𝟙 G₀.X ^ n).left := semiabelian.universallyClosed_pow hn
  -- Multiplication `f` by `n` on the model induces `[n]` on the generic fibre and on `G₀`.
  obtain ⟨φ, φ_fst⟩ := isLaw
  let f := 𝟙 (Over.mk 𝒢.hom) ^ n
  have extends_mul : 𝒢.ExtendsNsmul n f.left := by
    simpa only [φ_fst] using! pow_comp_fst φ n
  have restricts : i ≫ f.left = (𝟙 G₀.X ^ n).left ≫ i := pow_comp_fst j n
  exact ⟨_, component.comap_of_universallyClosed
    (extends_mul.functionFieldPoint_comp hn) restricts mem⟩

end AbelianVariety.SmoothModel
