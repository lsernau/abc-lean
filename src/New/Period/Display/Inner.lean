import Lib.Padic.Ring.WittValuation
import New.Period.Display.FrobeniusStructure

/-!
# Displays lie in the identity component

At a point modulo `p` of a Shimura variety of adjoint type, the matrix of Frobenius is an
automorphism of a Lie algebra. This file shows that it is inner, so that results on connected groups
apply to it. Let `p` be a large prime at which the variety and its de Rham bundle, a flat bundle of
Lie algebras, have good reduction and the fibre is a split Lie algebra (`DeRhamPrime`); `G°` is the
identity component of its automorphism group. A *framed point* `y` over `W(K)`, `K` algebraically
closed, is a point of the integral model with a basis of the fibre over `W(K)[1/p]`, in which
Frobenius is `b σ`. If the change of basis `f` gives the lattice of `y` and its Hodge filtration
modulo `p` (`IsStandardIn`), the matrix `f⁻¹ b σ(f)` is the *display*, as for a Dieudonné module.

**Main result**, a known one (`Chart.display_mem_identityComponent`): every display lies in `G°`.
The component of the display is constant under specialisation. Each point is a specialisation of
the centre of a Gauss place, and any two Gauss places are conjugate, so one point is enough. The
base point of the domain is its own parent (`IsParent`) up to level: in a basis over `ℤ_p`
(`exists_isHeckeTranslateAt_map_frobenius`), `b` comes from a rational automorphism of the domain,
like the Frobenius endomorphism of a CM elliptic curve. At the prime `2` it acts as a deck map,
and deck maps are inner. Used in `Points` and `ToralLift.SelfIsogeny`.

Reference: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024 (arXiv 2405.12392), Prop 7.7.
-/

open Matrix WittVector
open PadicPlace (inertiaHom)

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m}
  {K : Type} [Field K] [CharP K p] [IsAlgClosed K]

/-! ### Split points -/

local notation "ι" => v.wittEmbedding

/-- An element `τ` of inertia fixes the point `x` under `ξ` if and only if `τ(ξ) = ξ κ`
(`IsMarking`) for some deck map `κ` that changes only the level structure at `p`
(`inertiaGroup`). -/
theorem Chart.inertiaHom_comp_eq_iff {c : e.Chart} {ξ : T.Point ℂ} {τ : v.inertia}
    {x : c.ring →+* v.ring} (under : ξ.IsAbove x) :
    (inertiaHom τ).comp x = x ↔ ∃ κ ∈ T.inertiaGroup p, ξ.IsMarking τ κ := by
  have conjugate : (ξ.map (τ.1 : ℂ →+* ℂ)).IsAbove ((inertiaHom τ).comp x) :=
    Point.IsAbove.map under _
  refine ⟨fun eq ↦ c.exists_isMultiple under isClosed_inertiaGroup (by rwa [eq] at conjugate),
    fun ⟨κ, hκ, marking⟩ ↦ RingHom.ext fun a ↦ Subtype.ext ?_⟩
  -- As `κ` fixes the functions of the chart, `ξ κ` lies over the same point.
  have moved := c.isAbove_translate under hκ
  exact congr($(conjugate.unique (moved.multiple marking)) a)

section

variable (e) {y : D.domain} (mem : HasRatiosIn v.padicInt (T.baseModel.θ y))
include mem

include e in
/-- Let the ratios of the coordinates of the point `y` of the domain lie in `ℤ_p` (`mem`), and let
the field automorphism `τ` of `ℂ` preserve the absolute value of `v`. Then the conjugate by `τ` of
the point of the tower at `y` is, up to scale, its translate (`IsMarking`) by some deck map `κ`, a
symmetry that fixes the coordinates `θ` (`deckGroup`). -/
theorem exists_isMarking_of_isometry {τ : ℂ ≃+* ℂ} (isometry : ∀ a, v.abs (τ a) = v.abs a) :
    ∃ κ ∈ T.deckGroup, (Point.ofCone (y, 1)).IsMarking τ κ := by
  -- As `τ` fixes `ζ` and the image of `y` in the lowest model, it has a marking from `y` to `y`.
  have same : Proportional (T.θ y) (τ ∘ T.θ y) :=
    mem.proportional_comp fun a ↦ v.apply_eq_of_mem_range_ofPadic isometry a.2.2
  obtain ⟨u, marking⟩ : ∃ u, T.Marking τ y y u :=
    exists_marking_of_proportional (v.apply_eq_of_mem_range_ofPadic isometry e.ζ_mem) y.2 y.2
      same.symm
  obtain ⟨κ, deck, -, -, marks⟩ := marking.exists_isMultiple
  exact ⟨κ, deck, marks⟩

include e in
/-- For `τ` in inertia at `v` this deck map lies in the inertia group of the tower. -/
theorem exists_isMarking (τ : v.inertia) :
    ∃ κ ∈ T.inertiaGroup p, (Point.ofCone (y, 1)).IsMarking τ κ :=
  have ⟨κ, deck, marking⟩ := e.exists_isMarking_of_isometry mem τ.2.abs_map
  ⟨κ, e.isEtaleTower.hasInertiaIn isClosed_inertiaGroup
    (Point.isIntegralOver_ofCone fun b i ↦ (mem b i).1) τ.2.mem_inertia deck marking, marking⟩

/-- **A point with coordinates in `ℤ_p` is defined over `W`.** If all ratios `θ_i / θ_j` of
nonzero coordinates of a point `y` of the domain lie in `ℤ_p`, then for some chart evaluation
at `y` is defined on the ring of the chart and is a homomorphism `x` to the Witt vectors `W` of the
residue field of `v`, embedded in `ℂ` (`Point.IsAbove`). -/
theorem exists_isAbove_witt : ∃ (c : e.Chart) (x : c.ring →+* v.Witt),
    (Point.ofCone (y, 1)).IsAbove ((ι).comp x) := by
  -- The point reduces to a point of some chart, where it has values `x` in the valuation ring.
  obtain ⟨c, x, values⟩ := e.exists_isAbove (Point.isIntegralOver_ofCone fun i j ↦ (mem i j).1)
  -- Inertia fixes them, as its markings lie in the inertia group of the tower.
  have fixed (τ : v.inertia) : (inertiaHom τ).comp x = x :=
    (Chart.inertiaHom_comp_eq_iff values).2 (e.exists_isMarking mem τ)
  obtain ⟨x₀, eq⟩ := RingHom.exists_comp_eq_of_forall_mem_range v.ofWitt_injective x fun f ↦
    v.mem_range_ofWitt fun τ ↦ congr(($(fixed τ) f).1)
  exact ⟨c, x₀, fun f ↦ by simpa [PadicPlace.wittEmbedding, eq] using values f⟩

end

/-- **A split point has a standard frame over `ℤ_p`.** Let `y` be *split* (`IsSplitAt`): all
ratios of its coordinates lie in `ℤ_p`, and a triangular matrix over `ℤ_p` is an isomorphism from
its fibre to the split Lie algebra. Let `φ` be a Frobenius
automorphism of `ℂ` at `v`, and let the deck transformation `ψ` carry `y` to its conjugate under `φ`
(`IsMarking`). Then below `y` there is a point `z` over the Witt vectors `W`, with a basis of the
fibre that is adapted to its lattice and Hodge filtration, which `ψ` carries with this basis to its
image `σ(z)` under the Frobenius of `W` (`IsHeckeTranslateAt`). -/
theorem exists_isHeckeTranslateAt_map_frobenius {y : D.domain} (split : T.IsSplitAt v e.hodge y)
    {φ : ℂ ≃+* ℂ} (hφ : v.IsFrobeniusPow 1 φ) {ψ} (deck : ψ ∈ T.deckGroup)
    (marking : (Point.ofCone (y, 1)).IsMarking φ ψ) :
    ∃ (c : e.Chart) (z : Framed m c.ring v.Witt), c.bundle.IsStandardIn z (1 : GL _ v.WittField) ∧
      c.IsHeckeTranslateAt c ψ (.ofCone (y, 1)) (z.map ι) ((z.map frobenius).map ι) := by
  -- The point `y` lies over some `x` over `W`, and `y ψ` over its Frobenius image.
  obtain ⟨c, x, values : (Point.ofCone (y, 1)).IsAbove ((ι).comp x)⟩ :=
    e.exists_isAbove_witt split.hasRatiosIn
  have target :
      ((Point.ofCone (y, 1)).translate ψ).IsAbove ((ι).comp (frobenius.comp x)) := by
    have image : (φ : ℂ →+* ℂ).comp ι = (ι).comp frobenius := RingHom.ext hφ.map_ofWitt
    rw [← RingHom.comp_assoc, ← image]
    exact values.translate_of_isMarking marking
  -- An isomorphism over `ℤ_p` from the fibre gives one over `W`, say `k`, which respects the
  -- filtrations. So the point `z` with the frame `k` is standard.
  obtain ⟨Q, upper, lie⟩ := split.exists_smul_table_eq c values
  let j := ofPadicInt p v.Residue
  let k := Q.map j
  have comp : (ι).comp j = v.ofPadic.comp PadicInt.Coe.ringHom :=
    RingHom.ext fun z ↦ by simpa [v.ofWittField_algebraMap] using! v.ofWittField_ofPadic z
  have table : k • c.table.map x = e.hodge.table _ := by
    refine StructureConstants.map_injective v.wittEmbedding_injective ?_
    rw [← comp, GeneralLinearGroup.map_comp] at lie
    simpa [StructureConstants.map_smul] using! lie
  let z : Framed m c.ring v.Witt := ⟨x, k.rationalize⟩
  have standard : c.bundle.IsStandardIn z (1 : GL _ v.WittField) :=
    .of_smul_eq (inv_smul_eq_iff.2 table.symm)
      (inv_mem (MinusculeChevalleyLattice.map_mem_triangularMod bot_le upper)) (by simp [z])
  -- Frobenius fixes `k`, and a deck transformation keeps the frame.
  have rational : k.map frobenius = k :=
    Units.ext (Matrix.ext fun _ _ ↦ frobenius_eq_self_iff.2 ⟨_, rfl⟩)
  have frame : ((z.map frobenius).map ι).h = (z.map ι).h := by simp [-Framed.map_map, z, rational]
  exact ⟨c, z, standard, Chart.isHeckeGraph_of_mem_deckGroup deck values
    (fun a ↦ evaluationGraph.of_compSMul (target a)) frame⟩

/-! ### From one point to all -/

namespace Chart

open MinusculeChevalleyLattice Chart.FrobeniusStructure

variable {c c' : e.Chart} {s : c.ring →+* K} {s' : c'.ring →+* K} {K' : Type}
    [Field K'] [CharP K' p]
  [IsAlgClosed K']

local notation "π" => WittVector.constantCoeff (p := p)
local notation "σ" => WittVector.frobenius (p := p)

variable (s) in
/-- The point `s` modulo `p` of a chart of the integral model is *inner*: at each lift of `s` to
`W(K)`, with a basis of the fibre that gives the lattice and the Hodge filtration modulo `p`, the
matrix of Frobenius (the display) lies in the identity component `G°` of the automorphism group of
the split Lie algebra. The notion serves to pass this property from the base point of the domain to
all points. -/
def IsInner : Prop := ∀ ⦃y : Framed m c.ring (WittVector p K)⦄, (π).comp y.x = s →
  c.bundle.IsStandardIn y 1 → c.frobeniusStructure.isocrystal σ y ∈ e.hodge.identityComponent _

/-- One lift decides: the reduction of a point `z` over `W(K)` in a standard frame is inner if and
only if the matrix of Frobenius at `z` lies in the identity component. -/
theorem isInner_iff {z : Framed m c.ring (WittVector p K)} (standard : c.bundle.IsStandardIn z 1) :
    IsInner ((π).comp z.x) ↔
      c.frobeniusStructure.isocrystal σ z ∈ e.hodge.identityComponent _ := by
  refine ⟨fun inner ↦ inner rfl standard, fun inner y same standard' ↦ ?_⟩
  -- Another lift `y` is parallel to some `g z`. Both `z` and `g z` have the split bracket, so `g`
  -- is an automorphism.
  have hσ := isFrobeniusLift_frobenius (p := p) (k := K)
  let g := c.bundle.transport y z
  have parallel : c.bundle.IsParallelTransport y (g • z) :=
    c.bundle.isParallelTransport_transport
      ((RingHom.eqModIdeal_iff_comp_eq ker_constantCoeff).2 same.symm)
  have aut : g ∈ e.hodge.autGroup _ := by
    simpa using (standard.smul g).inv_mul_mem_autGroup_iff.2
      (standard'.of_isParallelTransport parallel).smul_table
  -- The display of `y` is the twisted conjugate by `g` of that of `z`.
  have conj : c.frobeniusStructure.isocrystal σ y = g * c.frobeniusStructure.isocrystal σ z *
      (g.map (σ : _ →+* WittVector p K).rationalize)⁻¹ := by
    rw [← isocrystal_eq_of_isParallelTransport hσ parallel, isocrystal_smul hσ]
  rw [conj]
  exact e.hodge.isLargeCharacteristic_of_charZero.mul_mul_map_inv_mem_identityComponent _ aut inner

/-- Let the point `s` modulo `p` specialise to `s'`. The displays lie in the identity component at
one of them (`IsInner`) if and only if they do at the other. -/
theorem isInner_iff_of_ker_le {s' : c.ring →+* K'} (le : RingHom.ker s ≤ RingHom.ker s') :
    IsInner s ↔ IsInner s' := by
  -- Both are values of a point over a valuation ring `R` of `K`. Lift it to the local ring `W(R)`.
  obtain ⟨R, x₀, value, -, rfl, rfl⟩ := s.exists_valuationSubring_comp_eq s' le
  have : IsLocalRing (WittVector p R) := (π).domain_isLocalRing
  obtain ⟨x, rfl : (π).comp x = x₀⟩ := c.bundle.exists_lift x₀ (constantCoeff_surjective p)
  obtain ⟨h, adapted : c.bundle.IsStandardIn ⟨x, h⟩ 1 ⊥⟩ :=
    c.bundle.exists_isStandardIn (F := Rationalization _) x (constantCoeff_surjective p)
      (c.bundle.isSplitBracket_valuationSubring _)
  let z : Framed m c.ring (WittVector p R) := ⟨x, h⟩
  have standard : c.bundle.IsStandardIn z 1 := adapted.mono bot_le
  have display : e.hodge.IsDisplay p _ (c.frobeniusStructure.isocrystal σ z) := by
    simpa using isDisplay_isocrystal isFrobeniusLift_frobenius standard
  have lie : c.frobeniusStructure.isocrystal σ z ∈ e.hodge.autGroup _ := by
    simpa using isocrystal_mem_autGroup isFrobeniusLift_frobenius standard
  -- The component of a display over a local ring can be read off at each value `ρ`.
  have iff {E : Type} [Field E] [CharP E p] [IsAlgClosed E] (ρ : R →+* E) :
      IsInner (ρ.comp ((π).comp x)) ↔
        c.frobeniusStructure.isocrystal σ z ∈ e.hodge.identityComponent _ := by
    let j := WittVector.map (p := p) ρ
    rw [← display.map_mem_identityComponent_iff lie (c.bundle.isLargeCharacteristic.map x)
      j.rationalize,
      map_isocrystal isFrobeniusLift_frobenius (frobenius_comp_map ρ)]
    exact isInner_iff (z := z.map j) (by simpa using standard.map j.span_natCast_le_comap)
  exact (iff R.subtype).trans (iff value).symm

/-- Let a symmetry `κ` of the tower preserve the integral model at `v` (`integralGroup`) and carry
`s` to `s'`. If `s'` is inner, then so is `s`. -/
theorem IsInner.of_translatesTo (inner : IsInner s') {κ} (hκ : κ ∈ T.integralGroup p)
    (joins : TranslatesTo κ s s') : IsInner s := by
  rintro y rfl standard
  obtain ⟨z, reduces, -, kept, standard'⟩ := exists_isValue_of_translatesTo hκ joins standard
  exact kept ▸ inner reduces standard'

omit [IsAlgClosed K] in
variable (s) in
/-- Each point modulo `p` is a specialisation of the centre of a Gauss place, namely of the kernel
of its Taylor expansion. -/
theorem exists_isGauss_apply_eq_zero :
    ∃ V, T.IsGaussPlace v V ∧ ∀ a : c.ring, V.valuation a < 1 → s a = 0 := by
  have := RingHom.ker_isPrime (c.bundle.taylor s)
  obtain ⟨V, place, centre⟩ := (isGenericIdeal_ker_taylor s (by simp)).exists_isGauss
  refine ⟨V, place, fun a small ↦ ?_⟩
  simpa using congrArg MvPowerSeries.constantCoeff ((centre a).1 small)

open IsLocalRing in
/-- If the displays lie in the identity component (`IsInner`) at one point `s'` modulo `p`, they do
so at every point `s` modulo `p` of every chart. -/
theorem IsInner.of_isInner {s' : c'.ring →+* K'} (inner : IsInner s') (s : c.ring →+* K) :
    IsInner s := by
  -- The two points are specialisations of the centres of conjugate Gauss places `V` and `κ⁻¹ V`.
  obtain ⟨V, place, zero⟩ := exists_isGauss_apply_eq_zero s
  obtain ⟨V', place', zero'⟩ := exists_isGauss_apply_eq_zero s'
  obtain ⟨κ, hκ, rfl⟩ := place.exists_comap_eq place'
  -- The functions on the two charts give points `x` and `x'` over `V`, which `κ` joins.
  have mem {c : e.Chart} {V} (place : T.IsGaussPlace v V) (a) (ha : a ∈ c.ring) : a ∈ V :=
    (AffineChart.mem_integers.1 ha.1).2 V place
  let x : c.ring →+* V := Subring.inclusion (T := V.toSubring) (mem place)
  let x' : c'.ring →+* V := smulHom (S := V.toSubring) κ (mem place')
  have joins : TranslatesTo κ x x' := ⟨Subring.inclusion (T := V.toSubring)
    (sup_le (mem place) (Subring.map_le_iff_le_comap.2 (mem place'))), rfl, rfl⟩
  -- Being inner passes from `s'` to the reduction of `x'`, to that of `x`, and to `s`.
  let ρ := (algebraMap _ (AlgebraicClosure (ResidueField V))).comp (residue V)
  have := V.charP_residueField Fact.out place.lt
  have small {a : V} (root : ρ a = 0) : V.valuation a < 1 := by
    simpa [ρ, V.valuation_lt_one_iff] using root
  have first : IsInner (ρ.comp x') := (isInner_iff_of_ker_le (s := ρ.comp x') fun a root ↦
    zero' a ((V.valuation_comap_lt_one_iff _).2 (small root))).2 inner
  have second : IsInner (ρ.comp x) :=
    first.of_translatesTo (deckGroup_le_integralGroup hκ) (joins.comp ρ)
  exact (isInner_iff_of_ker_le (s := ρ.comp x) fun a root ↦ zero a (small root)).1 second

/-- **At the base point `frobeniusStep` gives the Frobenius conjugate.** Let `z` be a framed point
over the Witt vectors `W` of the residue field of `v`, with the Frobenius `σ`. Let the base point
of the domain lie over `z`, and let a deck map `κ` carry it, with the basis, to a point over `σ(z)`
(`IsHeckeTranslateAt`). Then `frobeniusStep`, the analogue of the quotient by the canonical
subgroup, carries `z` to `σ(z)` with its basis multiplied by the matrix `b` of Frobenius at `z`. -/
theorem isHeckeTranslate_basePoint {z : Framed m c.ring v.Witt} {κ} (deck : κ ∈ T.deckGroup)
    (conjugate : c.IsHeckeTranslateAt c κ T.basePoint (z.map ι) ((z.map σ).map ι)) :
    c.IsHeckeTranslate c e.frobeniusStep z (c.frobeniusStructure.isocrystal σ z • z.map σ) := by
  -- The parent `w` of `z` lies under `y γ φ`, for the step `φ` and some `γ`. As `γ φ` leads to the
  -- same vertex as the reflex norm `β`, it is `β δ` for a deck map `δ`, and `y β δ = y δ`.
  have source : T.basePoint.IsAbove (z.map v.ofWitt).x := conjugate.source
  obtain ⟨γ, hγ, vertex, t, below, values⟩ :=
    e.isFrobeniusStep.exists_extension_of_isExtremalNeighbour source
      e.isExtremalNeighbour_basePoint
  let δ := (e.torusHecke e.μ)⁻¹ * (γ * e.frobeniusStep)
  have hδ : δ ∈ T.deckGroup := e.inv_mul_mem_deckGroup e.torusHecke_mem
    (mul_mem (deckGroup_le_integralAwayGroup hγ.1) e.isFrobeniusStep.mem) vertex
  obtain ⟨w, parent, above⟩ : ∃ w, IsParent (z.map v.ofWitt) w ∧
      (T.basePoint.translate δ).IsAbove w.x := by
    refine ⟨_, ⟨t, below, rfl⟩, values.multiple ?_⟩
    obtain ⟨a, size, scale⟩ := e.exists_basePoint_smul_eq
    have fixes : T.basePoint.IsMultiple (T.basePoint.translate (e.torusHecke e.μ)) :=
      ⟨a, v.ring.valuation.ne_zero_iff.1 (by simp [size, NeZero.ne p]), scale⟩
    simpa [δ, ← Point.translate_mul] using Point.IsMultiple.translate fixes.symm δ
  -- Deck maps fix the coordinates, so `σ(z)` and `w` have those of `z`.
  have target : (T.basePoint.translate κ).IsAbove ((z.map σ).map v.ofWitt).x := conjugate.target
  have ratio (i) : ((z.map σ).map v.ofWitt).x (c.ratio i) = w.x (c.ratio i) := by
    rw [ratio_eq_of_mem_deckGroup deck source target, ratio_eq_of_mem_deckGroup hδ source above]
  -- So `w` and `b σ(z)`, two parallel transports of the image of `z` with the same coordinates, are
  -- equal.
  obtain rfl : (c.frobeniusStructure.isocrystal σ z • z.map σ).map v.ofWitt = w :=
    parent.isParallelTransport.unique
      (by simpa using (isParallelTransport_isocrystal isFrobeniusLift_frobenius z).map v.ofWitt)
      fun i ↦ ratio (c.J i.succ)
  exact parent.isHeckeTranslate.of_map v.ofWitt_injective

variable (e) in
/-- At some point modulo `p` the displays lie in the identity component (`IsInner`), namely at the
reduction of the base point of the domain. -/
theorem exists_isInner : ∃ (c : e.Chart) (s : c.ring →+* v.Residue), IsInner s := by
  -- The base point `y` lies over some `z`, and its Frobenius conjugate `y κ` over `σ(z)`.
  let y := D.basePoint
  obtain ⟨φ, hφ⟩ := v.exists_isFrobenius
  obtain ⟨κ, deck : κ ∈ T.deckGroup, marking⟩ :=
    e.exists_isMarking_of_isometry e.isSplitAt.hasRatiosIn hφ.abs_map
  obtain ⟨c, z, standard : c.bundle.IsStandardIn z 1,
      conjugate : c.IsHeckeTranslateAt c κ T.basePoint (z.map ι) ((z.map σ).map ι)⟩ :=
    exists_isHeckeTranslateAt_map_frobenius e.isSplitAt hφ deck marking
  -- Up to inertia `η`, `frobeniusStep` times `κ⁻¹` links `z` to `b z`.
  let b := c.frobeniusStructure.isocrystal σ z
  have back : c.IsHeckeTranslate c κ⁻¹ (b • z.map σ) (b • z) :=
    (conjugate.isHeckeTranslate.of_map v.wittEmbedding_injective).symm.smul b
  obtain ⟨η, hη, around : c.IsHeckeTranslate c (e.frobeniusStep * η * κ⁻¹) z (b • z)⟩ :=
    (isHeckeTranslate_basePoint deck conjugate).exists_trans back
  -- Under the map `E` to the fibre at `z` the matrix `b` is then a rational automorphism `α`.
  let E := c.fibreMap y (z.map ι).h
  obtain ⟨α, away : (Symmetry.hecke T α).away p = (e.frobeniusStep * η * κ⁻¹).away p, -, -,
      gauge : (b.map (ι).rationalize).1 * E = E * α.1.1.map Rat.cast⟩ :=
    around.exists_hecke ι conjugate.source
  -- Away from `p` both `frobeniusStep` and `η` are trivial, so `α` acts at `2` as `κ⁻¹`.
  replace away : (Symmetry.hecke T α).away p = κ⁻¹.away p := by
    simp [away, hη.2, e.away_frobeniusStep]
  have same : (Symmetry.hecke T α).component 2 = κ⁻¹.component 2 :=
    Symmetry.away_eq_away_iff.1 away 2 e.ne_two.symm
  -- So `α` is inner like the deck map `κ⁻¹`: read both in `ℂ` by a place `w` over `2`.
  obtain ⟨w⟩ : Nonempty (PadicPlace 2) := inferInstance
  have rational : α.1.map (Rat.castHom ℂ) ∈ D.elementaryGroup ⊤ := by
    rw [← Symmetry.map_component_hecke (T := T) w, same]
    exact map_component_mem_elementaryGroup w (inv_mem deck)
  -- As `E` is a homomorphism to the split algebra, `α` has an inner image `a`, and `a = b`.
  have lie : c.bundle.bracket (z.map ι) = e.hodge.table ℂ := by
    rw [MinusculeChevalleyLattice.Chart.bracket_map, ← standard.smul_table, one_smul,
      LieLattice.map_table]
  obtain ⟨a, elementary : a ∈ e.hodge.elementaryGroup _,
      a_eq : a.1 * E = E * α.1.1.map Rat.cast⟩ :=
    (isHom_fibreMap conjugate.source lie).exists_mem_elementaryGroup D.isKilling rational
  obtain rfl : b.map (ι).rationalize = a :=
    Units.ext (mul_fibreMap_injective conjugate.source _ (gauge.trans a_eq.symm))
  have inner : b ∈ e.hodge.identityComponent v.WittField :=
    (e.hodge.isLargeCharacteristic_of_charZero.map_mem_identityComponent_iff_of_injective
      (ι).rationalize.injective).1
      (e.hodge.elementaryGroup_le_identityComponent elementary)
  exact ⟨c, _, (isInner_iff standard).2 inner⟩

/-- **The display lies in the identity component.** Let `y` be a framed point over `W(K)` with the
isocrystal `b`, and let `f` be any frame that gives its lattice and its Hodge filtration modulo `p`.
Then the display `f⁻¹ b σ(f)` lies in the identity component of the automorphism group of the split
Lie algebra over `W(K)[1/p]`. -/
theorem display_mem_identityComponent {y : Framed m c.ring (WittVector p K)} {f}
    (standard : c.bundle.IsStandardIn y f) : f⁻¹ * c.frobeniusStructure.isocrystal σ y *
      f.map (σ : _ →+* WittVector p K).rationalize ∈ e.hodge.identityComponent _ := by
  -- The point `f⁻¹ y` is standard in the frame `1`, and its matrix of Frobenius is `f⁻¹ b σ(f)`.
  obtain ⟨_, _, base⟩ := exists_isInner e
  have inner : c.frobeniusStructure.isocrystal σ (f⁻¹ • y) ∈ e.hodge.identityComponent _ :=
    base.of_isInner ((π).comp y.x) rfl (by simpa using standard.smul f⁻¹)
  simpa [isocrystal_smul isFrobeniusLift_frobenius] using inner

/-- Let the standard basis give the lattice and the Hodge filtration of a point `y` over `W(R)`, for
a perfect ring `R` of characteristic `p`. Under a map from `R` to the field `K` its matrix of
Frobenius goes to that of a standard point over `W(K)`, so into the identity component. -/
theorem map_isocrystal_mem_identityComponent {R : Type} [CommRing R] [CharP R p] [PerfectRing R p]
    (j : R →+* K) {y : Framed m c.ring (WittVector p R)} (standard : c.bundle.IsStandardIn y 1 ⊥) :
    (c.frobeniusStructure.isocrystal σ y).map (WittVector.map j).rationalize ∈
      e.hodge.identityComponent _ := by
  rw [map_isocrystal isFrobeniusLift_frobenius (WittVector.frobenius_comp_map j)]
  simpa using display_mem_identityComponent (y := y.map (WittVector.map j)) (standard.map bot_le)

end Chart

end HermitianDatum.CongruenceTower.DeRhamPrime
