import Lib.Chevalley.Building.Contraction
import Lib.Padic.Field.Complete
import Lib.Padic.Period.Chain
import New.Period.Crystalline.PeriodPoint

/-!
# Igusa lifts

This file lifts the generic point of a Shimura variety, at a place above the ordinary locus, to a
point over Fontaine's ring `A_inf` on which Frobenius is a branch of a Hecke correspondence, and
computes Hecke maps on such lifts. `T` is the tower of all congruence covers, `p` a large split
prime of good reduction (`DeRhamPrime`), `μ` the Hodge cocharacter, `M` its centraliser (the Levi
subgroup), and `C` a complete algebraically closed field over `ℚ_p`, with `θ : A_inf → 𝒪_C` and the
Frobenius `φ`. A *symmetry* `ψ`, a Hecke map times a deck map, moves a point `ξ` of `T` to `ξ ψ`. A
*period point* `(y, X)` is a point `y` over `A_inf` of an affine chart of the integral model, with a
basis of the de Rham fibre and a basis `X` of its `ℤ_p`-lattice of Fontaine and Laffaille. It is an
*Igusa lift* of `ξ` for a symmetry `β` of type `μ(p)` (`IsIgusa`) if `θ φʲ y` is the image of `ξ βʲ`
for all `j ∈ ℤ`, the lift of Frobenius on the ordinary locus takes `y` to `φ(y)` with the matrix
`μ(p)`, and `X` lies in `M`; the model is `y(q) = [q♭]` on a modular curve.

Main results: the generic point has an Igusa lift for a suitable `β` that keeps the place and leads
to the parent (`exists_isIgusa`), as the points `ξ βʲ` form a chain of `p`-th powers modulo `p`.
Between lifts of `ξ` and `ξ κ`, for `β` and `κ⁻¹ β κ`, the matrix of `κ` commutes with Frobenius, so
lies in `M(ℚ_p)` (`IsIgusa.exists_isHeckeMatrix`). A symmetry with an integral matrix is integral at
`p` if it is so after Frobenius (`IsIgusa.mem_integralGroup`). Read by `Crystalline.Gauss`;
`Crystalline.Main` uses `exists_isAbove_of_eventually`. The glossary is in `Crystalline.Slope`.

Reference: step of crystallinity; ordinary locus: Katz, Serre-Tate local moduli, 1981; Igusa tower.
-/

open Matrix MinusculeChevalleyLattice ChevalleyLattice Chart.FrobeniusStructure CompleteField
  GeneralLinearGroup AInf
open WittVector (frobenius isFrobeniusLift_frobenius fontaineTheta)
open MulSemiringAction (toRingHom toRingEquiv)
open DeRhamPlus (ofCris ofCris_injective ofPadic theta)

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime.Chart

variable {n m p : ℕ} [Fact p.Prime] {C L : CompleteField p} {D : HermitianDatum n}
  {T : D.CongruenceTower} [T.IsCanonical] {v : PadicPlace p} [T.GoodReduction v]
  {e : T.DeRhamPrime v m}
  {c c' : e.Chart} {ρ : T.FunctionField →+* C} {ξ : T.Point C} {β β' ψ κ : T.Symmetry}
  {P : c.PeriodPoint C.ring}
  {P' : c'.PeriodPoint C.ring}

local notation "A" => AInf p (CompleteField.ring C)
local notation "θ" => fontaineTheta (CompleteField.ring C) p
local notation "𝔮" => GeneralLinearGroup.map (DeRhamPlus.ofPadic p (CompleteField.ring C))
local notation "𝔢" => GeneralLinearGroup.map (algebraMap _ (DeRham p _))
local notation "μ" => cocharacter e.hodge.toChevalleyLattice e.hodge.μ
local notation "μₚ" => cocharacterAtPrime p e.hodge.toChevalleyLattice e.hodge.μ
local notation "s" => stepDown e.hodge p
local notation "𝐊" => Subring.generalLinear (Fin m) (PadicInt.subring p)

/-- **Points of the tower from families.** This glues points `η j` of the tower over fields `K j` to
one point `ζ`, as in an ultraproduct, compatibly with all symmetries; it serves the chain `ξ βʲ`
over `A_inf` and limits along ultrafilters. Fix a filter `𝓕` on the indices and ring maps
`Θ j : R → K j` and `i : R → Ω`, with `Ω` algebraically closed of characteristic not `p`. Suppose
that `i w = i w'` as soon as `Θ j w = Θ j w'` for almost all `j`, so that `i w` is a limit of the
family `Θ j w`. Let `x` be an `R`-point of the chart such that `Θ j x` gives the values of the
functions at `η j` for all `j` (`Point.IsAbove`). Then `i x` gives the values at some point `ζ` over
`Ω`. Moreover, for each symmetry `χ`, an `Ω`-point `y` of a chart gives the values at `ζ χ` if each
`y f` is such a limit `i w`, where `Θ j w` is the value of `f` at `η j χ` for almost all `j`. -/
theorem exists_isAbove_of_eventually {I R Ω : Type} [CommRing R] [Field Ω] [IsAlgClosed Ω]
    [NeZero (p : Ω)] {K : I → Type} [∀ j, Field (K j)] (𝓕 : Filter I) {η : ∀ j, T.Point (K j)}
    {Θ : ∀ j, R →+* K j} {i : R →+* Ω}
    (same : ∀ w w', (∀ᶠ j in 𝓕, Θ j w = Θ j w') → i w = i w')
    {x : c.ring →+* R} (above : ∀ j, (η j).IsAbove ((Θ j).comp x)) :
    ∃ ζ : T.Point Ω, ζ.IsAbove (i.comp x) ∧
      ∀ χ {c' : e.Chart} {y : c'.ring →+* Ω}, (∀ f, ∃ w, i w = y f ∧
        ∀ᶠ j in 𝓕, (f.1, Θ j w) ∈ evaluationGraph ((η j).translate χ).toRingHom) →
      (ζ.translate χ).IsAbove y := by
  -- Let `G j` consist of the pairs `(f, w)` where `f` has the value `Θ j w` at `η j`, let `Γ`
  -- consist of those that lie in almost all `G j`, and `Γ'` of their images `(f, i w)`.
  let G (j) := (evaluationGraph (η j).toRingHom).comap ((RingHom.id _).prodMap (Θ j))
  let Γ : Subring (T.FunctionField × R) :=
    { carrier := {q | ∀ᶠ j in 𝓕, q ∈ G j}
      one_mem' := .of_forall fun _ ↦ one_mem _
      zero_mem' := .of_forall fun _ ↦ zero_mem _
      neg_mem' mem := mem.mono fun _ ↦ neg_mem
      mul_mem' mem mem' := (mem.and mem').mono fun _ h ↦ mul_mem h.1 h.2
      add_mem' mem mem' := (mem.and mem').mono fun _ h ↦ add_mem h.1 h.2 }
  let Γ' := Γ.map ((RingHom.id _).prodMap i)
  have mem (f : c.ring) : (f.1, i.comp x f) ∈ Γ' := ⟨(f, x f), .of_forall (above · f), rfl⟩
  -- A function has only one value at `η j`, so `Γ'` is the graph of a map.
  have graph : Γ'.IsGraph := by
    rintro _ _ _ ⟨⟨_, w⟩, most, ⟨⟩⟩ ⟨⟨_, w'⟩, most', ⟨⟩⟩
    exact same w w' ((most.and most').mono fun _ h ↦ evaluationGraph.unique h.1 h.2)
  -- This map is evaluation at a point `ζ`, also on translated charts.
  obtain ⟨ζ, source, common⟩ := c.exists_isAbove_isGraph graph mem
  refine ⟨ζ, source, fun χ _ y values ↦
    AffineChart.isAbove_translate_of_isGraph χ common le_sup_right fun f ↦ le_sup_left (a := Γ') ?_⟩
  obtain ⟨w, eq, most⟩ := values f
  exact ⟨(χ • f.1, w), most.mono fun _ ↦ smul_mem_evaluationGraph_iff.2, Prod.ext rfl eq⟩

/-- **Points whose parent is the Frobenius conjugate.** The *parent* of an ordinary point
(`IsParent`) imitates the quotient by the canonical subgroup: it is the image under the lift of
Frobenius `frobeniusStep`. Let the point `x` over `A_inf` extend to a point `ℓ` of the ring on which
that lift is defined (`ordinaryRing`), and let the image of `ℓ` be the conjugate of `x` under the
Frobenius `φ` of `A_inf`, as for a Serre–Tate lift. Then some basis `h` identifies the fibre at `x`
with the split Lie algebra and its Hodge filtration (`IsStandardIn`), and the parent of `(x, h)`,
with its induced basis, is `μ(p) φ(x, h)`. -/
theorem exists_isStandardIn_isParent {x : c.ring →+* A} {ℓ : _ →+* A}
    (below : ℓ.comp (e.toOrdinaryRing ..) = x)
    (image : ∀ a, ℓ (e.isFrobeniusStep.frobenius _ a) = frobenius (x a)) :
    ∃ h, c.bundle.IsStandardIn ⟨x, h⟩ (1 : GL _ (Rationalization A)) ⊥ ∧
      IsParent ⟨x, h⟩ ((μₚ : GL _ (Rationalization A)) • Framed.map ⟨x, h⟩ frobenius) := by
  -- In each basis the parent of `y` is `b φ(y)`, with `b` the matrix of Frobenius. Hecke maps
  -- preserve the filtration, so `b` does.
  have hφ := isFrobeniusLift_frobenius (p := p) (k := PreTilt C.ring p)
  have := (θ).charZero
  have parent (h) : IsParent ⟨x, h⟩
      (c.frobeniusStructure.isocrystal frobenius ⟨x, h⟩ • Framed.map ⟨x, h⟩ frobenius) := by
    have parent : IsParent ⟨x, h⟩ _ := ⟨ℓ, below, rfl⟩
    rwa [parent.isParallelTransport.unique (isParallelTransport_isocrystal hφ _) fun _ ↦
      (image _).symm]
  obtain ⟨h : GL _ (Rationalization A), standard⟩ := c.bundle.exists_isStandardIn x
    fontaineTheta_surjective (c.bundle.isSplitBracket_valuationSubring _)
  let b := c.frobeniusStructure.isocrystal frobenius ⟨x, h⟩
  have filtered : b ∈ e.hodge.parabolic _ e.hodge.μ := by
    simpa using (parent h).isHeckeTranslate.inv_mul_mem_filtered standard
      ((standard.map bot_le).smul _)
  -- The matrix `b` also lies in the identity component, as one sees over `W(K)`, `K = C♭`.
  let K := FractionRing (PreTilt C.ring p)
  let j := algebraMap (PreTilt C.ring p) K
  have display : e.hodge.IsDisplay p A b := by
    simpa using isDisplay_isocrystal hφ (standard.mono bot_le)
  have inner : b.map (WittVector.map j).rationalize ∈ e.hodge.identityComponent _ :=
    map_isocrystal_mem_identityComponent j standard
  -- So `b` is `μ(p)` in another frame `q` that preserves the filtration.
  obtain ⟨q, hq, conj : q⁻¹ * b * q.map frobenius.rationalize = μₚ⟩ :=
    display.exists_conj_eq (c.bundle.isLargeCharacteristic.map x) filtered inner
  have eq : c.frobeniusStructure.isocrystal frobenius (q⁻¹ • ⟨x, h⟩) = μₚ := by
    rw [isocrystal_smul hφ]
    simpa using conj
  have standard' : c.bundle.IsStandardIn (q⁻¹ • ⟨x, h⟩) (1 : GL _ (Rationalization A)) ⊥ := by
    simpa using (standard.mul hq).smul q⁻¹
  exact ⟨_, standard', eq ▸ parent _⟩

/-- **Hecke translates descend from the algebraic closure.** Let `z`, `z'` be framed points (points
with a basis of the de Rham fibre) over a field `E` of characteristic zero. If over the algebraic
closure of `E` the Hecke translate of `z` by `κ` is `z'` up to a change of basis, then a change of
basis over `E` makes it so over `E`. -/
theorem IsHeckeTranslate.exists_of_algebraicClosure {E : Type} [Field E] [CharZero E]
    {z : Framed m c.ring E} {z' : Framed m c'.ring E} {G : GL (Fin m) (AlgebraicClosure E)}
    (link : c.IsHeckeTranslate c' κ (z.map (algebraMap E _))
      (G • z'.map (algebraMap E (AlgebraicClosure E)))) :
    ∃ G₀ : GL (Fin m) E, c.IsHeckeTranslate c' κ z (G₀ • z') := by
  -- The basis of a Hecke translate is unique, so the Galois group fixes `G`.
  let Ω := AlgebraicClosure E
  have fixed (ρ : Ω →ₐ[E] Ω) : G.map ρ = G := by
    have moved := link.map (ρ : Ω →+* Ω)
    rw [Framed.map_smul, z.map_map, z'.map_map, ρ.comp_algebraMap] at moved
    simpa [Ω] using congr($(moved.eq_of_comp_eq link (j := .id _) rfl).h)
  obtain ⟨G₀, rfl⟩ := G.exists_map_eq_of_forall_mem_range (algebraMap E Ω) fun i j ↦
    IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun ρ ↦ congr($(fixed ρ.toAlgHom).1 i j)
  exact ⟨G₀, .of_map (algebraMap E Ω).injective (by simpa using link)⟩

namespace PeriodPoint

variable (P ξ β) in
/-- The period point `P = (y, X)` is an *Igusa lift* of the point `ξ` of the tower for the symmetry
`β`, of type `μ(p)` at `p` and trivial at the other primes: the points `θ φʲ y` lie under the
translates `ξ βʲ`, `j ∈ ℤ`, the lift of Frobenius on the ordinary locus takes `y` to `φ(y)`, and `X`
respects the slope decomposition. On such lifts the matrices of symmetries can be computed. The
model is `y(q) = [q♭]` on a modular curve, with `θ φʲ y(q) = q ^ p ^ j`; the name recalls the Igusa
tower, over which the graded pieces of the slope filtration are trivialised. -/
structure IsIgusa : Prop where
  /-- The component of `β` at `p` lies in `μ(p) M(ℤ_p)`. -/
  standard : e.localComponent β * e.stepDown p ∈ e.padicIntegralLevi p
  /-- `β` is trivial at the primes other than `p`. -/
  away : β.away p = 1
  /-- `θ φʲ y` gives the values at `ξ βʲ`. -/
  isAbove_zpow (j : ℤ) : (ξ.translate (β ^ j)).IsAbove ((thetaTwist p _ j).comp P.y.x)
  /-- The parent of `y`, its image under the lift of Frobenius on the ordinary locus, is `φ(y)` with
  the basis of the fibre changed by `μ(p)`. -/
  isParent : IsParent P.y ((μₚ : GL _ (Rationalization A)) • P.y.map frobenius)
  /-- `X` preserves the grading by `μ`, whose degrees are the slopes of Frobenius. -/
  mem_levi : P.X ∈ e.hodge.levi _ e.hodge.μ

/-- **Igusa lifts exist.** Let `ρ` embed the function field in `C`. Let `β` raise the residues of
the place `O` that `ρ` induces to the `p`-th power and move the base vertex to a parent there. Let
it be trivial away from `p`, with its component at `p` in `μ(p) M(ℤ_p)`. Let the homogeneous
coordinates of `ξ` be a multiple (`IsMultiple`) of those of the image of the generic point under
`ρ`. Then `ξ` has an Igusa lift for `β` on some chart. -/
theorem exists_isIgusa
    (standard : e.localComponent β * e.stepDown p ∈ e.padicIntegralLevi p)
    (away : β.away p = 1) (power : (C.ring.comap ρ).IsFrobenius p β)
    (leads : e.IsExtremalNeighbour (C.ring.comap ρ) c.J.ξ (β • e.baseVertex) e.baseVertex)
    (multiple : ξ.IsMultiple (c.J.ξ.map ρ)) :
    ∃ (c' : e.Chart) (P : c'.PeriodPoint C.ring), P.IsIgusa ξ β := by
  -- The ring of some chart lies in `O`. The inclusion extends to a point `x` of the ordinary ring,
  -- and `β x` is its parent.
  have step := e.isFrobeniusStep
  obtain ⟨c', _, values⟩ := e.exists_isAbove leads.toIsIntegralOver
  obtain ⟨x, rfl, above⟩ := leads.exists_comp_eq away values
  set ι := e.toOrdinaryRing e.frobeniusStep c'.toAffineChart
  -- At the translate of the generic point by `χ` the values are those of `χ x`.
  have moved (χ : T.Symmetry) : (c.J.ξ.translate χ).IsAbove
      ((toRingHom _ _ χ).comp ((C.ring.comap ρ).subtype.comp (x.comp ι))) :=
    (values.translate_of_isMarking (c.J.isMarking_ξ χ) :)
  have image (a) : x (step.frobenius _ a) = β • (x (ι a)).1 :=
    evaluationGraph.unique (above a) (moved β a)
  -- So the translates `z j` are the values of a point `y` over `A_inf`.
  let σ (j : ℤ) := (ρ.comp (toRingHom _ _ (β ^ j))).restrict (C.ring.comap ρ) C.ring fun a ↦
    (MulAction.mem_stabilizer_set.1 (Subgroup.zpow_mem _ power.mem_stabilizer j) a).2
  let z (j : ℤ) := (σ j).comp x
  have chain (j a) : z (j + 1) (ι a) = z j (step.frobenius _ a) :=
    Subtype.ext (congrArg ρ (by simp [image, _root_.zpow_add_one, mul_smul]))
  obtain ⟨_, dense, -⟩ := step.exists_isDenseAway c'.toAffineChart
  obtain ⟨y, value : ∀ j b, thetaTwist p _ j (y b) = z j b, comm⟩ :=
    dense.exists_thetaTwist_eq (step.dvd_frobenius_sub_pow _) chain
  obtain ⟨h, standard', parent⟩ := exists_isStandardIn_isParent rfl comm
  -- Its Frobenius matrix `μ(p)` has a period frame `μ(τ)⁻¹`, which lies in the torus.
  have := Fact.mk e.lt_prime
  obtain ⟨-, τ, -, -, frame⟩ := e.hodge.exists_isPeriodFrame_cocharacter p C.ring
  refine ⟨c', ⟨_, _, standard', by simpa [isocrystal_eq parent.isParallelTransport] using frame⟩,
    { standard
      away
      isAbove_zpow j a := ?_
      isParent := parent
      mem_levi := inv_mem cocharacter_mem_gradedAut }⟩
  -- Apply `ρ`: the values at `ξ βʲ` are those of `z j`, which is `θ φʲ y`.
  have translate : (ξ.translate (β ^ j)).IsAbove ((z j).comp ι) :=
    ((moved (β ^ j)).map ρ).multiple (multiple.translate _).symm
  simpa [value] using! translate a

namespace IsIgusa

variable (h : P.IsIgusa ξ β)
include h

/-- On the noncompact factors, too, the component of `β` lies in `μ(p) M(ℤ_p)`. -/
theorem step : e.hodgeComponent β * s ∈ e.hodge.padicIntegralLevi p := by
  rw [← restrict_stepDown, hodgeComponent_eq, ← map_mul]
  exact ⟨restrict_mem_padicIntegralGroup h.standard.1,
    (e.isHodgeProjection_padic.restrict_mem_levi_iff ..).2 h.standard.2⟩

/-- `β` is an isogeny: it is integral on the compact factors, as `μ(p)` fixes them. -/
theorem mem_isogenyGroup : β ∈ e.isogenyGroup :=
  mem_integralOnCompact_of_mul_stepDown_mem h.standard.1

/-- The point `θ y` gives the values at `ξ`. -/
theorem isAbove : ξ.IsAbove P.value := by simpa using! h.isAbove_zpow 0

/-- The point `θ φ y` gives the values at `ξ β`. -/
theorem isAbove_frobenius : (ξ.translate β).IsAbove (((θ).comp frobenius).comp P.y.x) := by
  simpa using! h.isAbove_zpow 1

/-- The matrix of Frobenius at `y` is `μ(p)`. -/
theorem isocrystal_eq : c.frobeniusStructure.isocrystal frobenius P.y = μₚ :=
  MinusculeChevalleyLattice.Chart.FrobeniusStructure.isocrystal_eq h.isParent.isParallelTransport

/-- Base change along a map `f` of the valuation rings of complete fields preserves Igusa lifts: if
`P` lifts `ξ`, then `f P` lifts each point `ξ'` whose homogeneous coordinates are a multiple of
those of `f ξ`. -/
theorem map (f : C.ring →+* L.ring) {ξ' : T.Point L}
    (multiple : ξ'.IsMultiple (ξ.map f.rationalize)) :
    (P.map f).IsIgusa ξ' β where
  standard := h.standard
  away := h.away
  isAbove_zpow j a := by
    -- The map `f` commutes with `θ φʲ`.
    simpa [PeriodPoint.map, thetaTwist_map] using!
      (h.isAbove_zpow j).map_ring f (multiple.translate _) a
  isParent := by
    -- It commutes with Frobenius.
    simpa [PeriodPoint.map, WittVector.frobenius_comp_map] using h.isParent.map (AInf.map p f)
  mem_levi := map_mem_gradedAut _ h.mem_levi

/-- Let `τ` be a unit of `B_dR` such that `μ(τ)⁻¹` is a basis of the lattice of Fontaine and
Laffaille for the Frobenius matrix `μ(p)` (`IsPeriodFrame`); the example is a period `t` with
`φ t = p t`. Then the basis `X` of an Igusa lift is `μ(τ)⁻¹ k` with `k ∈ M(ℚ_p) ∩ GL_m(ℤ_p)`, since
both are bases of one lattice and lie in `M`. -/
theorem exists_mem_levi_eq_mul {τ} (frame : e.hodge.IsPeriodFrame μₚ 1 1 (μ τ)⁻¹) :
    ∃ k ∈ e.hodge.levi ℚ_[p] e.hodge.μ ⊓ 𝐊, P.X = (μ τ)⁻¹ * 𝔢 (𝔮 k) := by
  have := Fact.mk e.lt_prime
  have own : e.hodge.IsPeriodFrame μₚ 1 1 P.X := by simpa [h.isocrystal_eq] using P.isPeriodFrame
  obtain ⟨k, hk, matrix : P.X = (μ τ)⁻¹ * 𝔢 (𝔮 k)⟩ :=
    own.exists_eq_mul e.isLargeCharacteristic_hodge frame
  have graded : μ τ * P.X ∈ e.hodge.levi _ e.hodge.μ := mul_mem cocharacter_mem_gradedAut h.mem_levi
  rw [matrix, mul_inv_cancel_left, map_mem_gradedAut_iff DeRham.algebraMap_injective,
    map_mem_gradedAut_iff (RingHom.injective _)] at graded
  exact ⟨k, ⟨graded, padicIntegralGroup_le_generalLinear hk⟩, matrix⟩

section

variable (h' : P'.IsIgusa (ξ.translate κ) β') (conj : SemiconjBy κ β' β)
include h' conj

/-- Let `y`, `y'` be Igusa lifts of `ξ` and `ξ κ`, for `β` and `β' = κ⁻¹ β κ`, and let `i` map
`A_inf` to an algebraically closed field `Ω` of characteristic zero. Then `κ` relates the lifts over
`Ω` too: `i y` and `i y'` give the values of the functions of the charts at some point `η` of the
tower and at `η κ` (`Point.IsAbove`). -/
theorem exists_isAbove {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (i : A →+* Ω) :
    ∃ η : T.Point Ω, η.IsAbove (i.comp P.y.x) ∧
      (η.translate κ).IsAbove (i.comp P'.y.x) := by
  -- Glue the points `ξ βʲ`, `j ∈ ℤ`, along the filter `⊤`, where "almost all" means "all".
  -- An element `w` of `A_inf` is determined by the values `θ φʲ w` for all `j`.
  let Θ (j) := C.ring.subtype.comp (thetaTwist p _ j)
  have same (w w' : A) (all : ∀ᶠ j in ⊤, Θ j w = Θ j w') : i w = i w' :=
    congrArg i (isInjectiveMod_pi_thetaTwist.injective (funext fun j ↦ by simpa [Θ] using all j))
  obtain ⟨η, source, values⟩ := exists_isAbove_of_eventually ⊤ same h.isAbove_zpow
  refine ⟨η, source, values κ fun a ↦ ⟨P'.y.x a, rfl, fun j ↦ ?_⟩⟩
  -- `θ φʲ y'` gives the values at `ξ κ β'ʲ`, which is `ξ βʲ κ`.
  have swap : (ξ.translate κ).translate (β' ^ j) = (ξ.translate (β ^ j)).translate κ := by
    simp only [← Point.translate_mul, (conj.zpow_right j).eq]
  simpa only [swap] using! h'.isAbove_zpow j a

/-- Let `y`, `y'` be Igusa lifts of `ξ` and `ξ κ`, for `β` and `β' = κ⁻¹ β κ`. Over `A_inf` the
Hecke translate of `y` by `κ` (`IsHeckeTranslate`) is `y'`, with the basis of its fibre changed by
an element of `M(ℚ_p)`. -/
theorem exists_isHeckeTranslate : ∃ g ∈ e.hodge.levi ℚ_[p] e.hodge.μ, c.IsHeckeTranslate c' κ P.y
    (g.map (WittVector.ofPadicInt p _ : _ →+* A).rationalize • P'.y) := by
  -- Map the points to `z`, `z'` over `E = W(K)[1 / p]`. Over the algebraic closure `Ω` of `E` the
  -- translate of `z` is some `G • z'`.
  let K := FractionRing (PreTilt C.ring p)
  let E := FractionRing (WittVector p K)
  let Ω := AlgebraicClosure E
  let ι : A →+* E := (algebraMap (WittVector p K) E).comp (WittVector.map (algebraMap ..))
  let i := algebraMap E Ω
  let z := P.y.map ι
  let z' := P'.y.map ι
  obtain ⟨η, source, target⟩ := h.exists_isAbove h' conj (i.comp ι)
  obtain ⟨G, link⟩ := exists_isHeckeTranslateAt (y := z.map i) (y' := z'.map i) source target
  -- It descends to `E`.
  obtain ⟨G₀, link₀⟩ := link.isHeckeTranslate.exists_of_algebraicClosure
  -- It preserves the bracket and commutes with the lift of Frobenius, which acts as `μ(p) σ`.
  have aut : G₀ ∈ e.hodge.autGroup E := by simpa using
    (link₀.inv_mul_mem_filtered (P.isStandardIn_map ι) ((P'.isStandardIn_map ι).smul G₀)).1
  let σ : E →+* E := (frobenius : WittVector p K →+* _).rationalize
  have swap : σ.comp ι = ι.comp frobenius :=
    RingHom.ext (by simp [σ, ι, E, WittVector.frobenius_map])
  have square : μₚ • (G₀ • z').map σ = G₀ • μₚ • z'.map σ :=
    link₀.eq_of_frobeniusStep ((link₀.map σ).smul _)
      (by simpa [z, swap] using h.isParent.isHeckeTranslate.map ι)
      (.smul (by simpa [z', swap] using h'.isParent.isHeckeTranslate.map ι) G₀) rfl
  -- So `G₀` is rational, and the relation descends to `A_inf`.
  obtain ⟨g, hg, rfl⟩ := exists_mem_levi_map_ofPadic_eq aut
    (by simpa [← mul_assoc] using congr(($square).h).symm)
  have injective : Function.Injective ι :=
    (IsFractionRing.injective _ E).comp (WittVector.map_injective _ (IsFractionRing.injective _ K))
  refine ⟨g, hg, .of_map injective ?_⟩
  rw [Framed.map_smul, map_rationalize_map_rationalize]
  convert link₀
  exact RingHom.rationalize_eq_of_map_algebraMap (by simp [ι, E])

/-- Let `P`, `P'` be Igusa lifts of `ξ` and `ξ κ`, for `β` and `β' = κ⁻¹ β κ`. Then `κ` has a matrix
in their bases `X`, `X'` (`IsHeckeMatrix`) that lies in the Levi subgroup `M(ℚ_p)`. -/
theorem exists_isHeckeMatrix : ∃ g ∈ e.hodge.levi ℚ_[p] e.hodge.μ, P.IsHeckeMatrix κ P' (𝔮 g) := by
  obtain ⟨g, hg, link⟩ := h.exists_isHeckeTranslate h' conj
  -- Write `X = μ(τ)⁻¹ k` and `X' = μ(τ)⁻¹ k'`. As `g` commutes with `μ(τ)`, the matrix is
  -- `k⁻¹ g k'`.
  have := Fact.mk e.lt_prime
  obtain ⟨-, τ, -, -, frame⟩ := e.hodge.exists_isPeriodFrame_cocharacter p C.ring
  obtain ⟨k, ⟨hk, -⟩, hX⟩ := h.exists_mem_levi_eq_mul frame
  obtain ⟨k', ⟨hk', -⟩, hX'⟩ := h'.exists_mem_levi_eq_mul frame
  have commute : Commute (μ τ) (𝔢 (𝔮 g)) :=
    commute_cocharacter_of_mem_gradedAut (map_mem_gradedAut _ (map_mem_gradedAut _ hg)) τ
  have matrix : P.X * 𝔢 (𝔮 (k⁻¹ * g * k')) = 𝔢 (𝔮 g) * P'.X := by
    simp [hX, hX', mul_assoc, commute.inv_left.left_comm]
  -- Over `B_dR⁺` the translate of `y` is `g y'` itself.
  exact ⟨_, mul_mem (mul_mem (inv_mem hk) hg) hk', 𝔮 g, _, link.map _,
    by simpa using! FlatChart.IsParallelTransport.refl, matrix⟩

end

/-- Let `P = (y, X)` be an Igusa lift of `ξ` for `β`. Then `μ(p)` is the matrix of `β` from `P` to
some period point that lifts the image of `ξ β` (`heckeMatrices` is the set of such matrices). So
the lattice of Fontaine and Laffaille at `ξ β` has the basis `X μ(p)`. The notation `s` stands for
`μ(p)⁻¹` (`stepDown`), and `𝔮` takes matrices over `ℚ_p` to matrices over `B_dR⁺`. -/
theorem inv_stepDown_mem_heckeMatrices : 𝔮 s⁻¹ ∈ P.heckeMatrices ξ β := by
  -- The period point is `Q = (φ y, X)`.
  have eq : c.frobeniusStructure.isocrystal frobenius (P.y.map frobenius) = μₚ := by
    rw [← map_isocrystal isFrobeniusLift_frobenius rfl, h.isocrystal_eq, map_cocharacterAtPrime]
  let Q : c.PeriodPoint C.ring := ⟨P.y.map frobenius, P.X, P.isStandardIn_map _,
    h.isocrystal_eq.trans eq.symm ▸ P.isPeriodFrame⟩
  obtain ⟨γ, compares⟩ :=
    PeriodPoint.exists_isHeckeMatrix (P' := Q) h.isAbove h.isAbove_frobenius
  -- The lift of Frobenius carries `y` to `μ(p) φ y`, so `X γ = μ(p) X` for the matrix `γ` of `β`.
  have link : c.IsHeckeTranslate c e.frobeniusStep P.y ((μₚ : GL _ (Rationalization A)) • Q.y) :=
    h.isParent.isHeckeTranslate
  have matrix : P.X * 𝔢 γ = μₚ * P.X := by
    simpa using compares.mul_eq (g := 1) (G := μₚ) (link.map (DeRhamPlus.ofAInf p _))
      (by simpa using .refl) (by simpa using .refl) (by simp [h.away, e.away_frobeniusStep])
  -- As `X` commutes with `μ(p)`, this gives `γ = μ(p)`.
  rw [commute_cocharacter_of_mem_gradedAut h.mem_levi, mul_right_inj] at matrix
  obtain rfl : γ = μₚ := map_injective DeRham.algebraMap_injective (by simpa using matrix)
  exact ⟨c, Q, h.isAbove_frobenius, by simpa [cocharacter_neg] using compares⟩

/-- An integral matrix between Igusa lifts identifies their fibres over the crystalline period ring
`Cris`, where Frobenius acts. Let `X`, `X'` be the bases of two Igusa lifts and `g ∈ GL_m(ℤ_p)`. If
`G = X g X'⁻¹` lies in `GL_m(B_dR⁺)`, then it is the image of an invertible matrix over `Cris` that
preserves the Hodge filtration modulo Fontaine's element `π = [ε] - 1`. -/
theorem exists_map_ofCris_eq {ξ'} (h' : P'.IsIgusa ξ' β') {g G} (hg : g ∈ 𝐊)
    (eq : P.X * 𝔢 (𝔮 g) = 𝔢 G * P'.X) : ∃ Δ : GL _ (Cris p C.ring), Δ.map (ofCris p _) = G ∧
      Δ ∈ e.hodge.triangularMod e.hodge.μ (.span {Cris.fontainePi p _}) := by
  -- One has `G = μ(t)⁻¹ u μ(t)` with a matrix `u` over `ℤ_p`.
  have := Fact.mk e.lt_prime
  obtain ⟨t, τ, dvd, ht, frame⟩ := e.hodge.exists_isPeriodFrame_cocharacter p C.ring
  obtain ⟨k, ⟨-, hk⟩, hX⟩ := h.exists_mem_levi_eq_mul frame
  obtain ⟨k', ⟨-, hk'⟩, hX'⟩ := h'.exists_mem_levi_eq_mul frame
  obtain ⟨w : GL _ ℤ_[p], hw : w.rationalize = _⟩ :=
    Subring.mem_generalLinear_iff_exists_map.1 (mul_mem (mul_mem hk hg) (inv_mem hk'))
  let u := w.map ((algebraMap A (Cris p C.ring)).comp (WittVector.ofPadicInt p _))
  have value : u.map (ofCris p _) = 𝔮 w.rationalize := ext (by simp [u])
  have conj : 𝔢 G = (μ τ)⁻¹ * 𝔢 (u.map (ofCris p _)) * μ τ := by
    simp [value, hw, ← mul_inv_eq_of_eq_mul eq, hX, hX', mul_assoc]
  -- The entry `u i j` is divided by `t ^ d i j`. If `d i j > 0` it vanishes under `θ`, so it is
  -- zero.
  let deg := e.hodge.degree (-e.hodge.μ)
  let d i j := (deg j - deg i).toNat
  have regular : ∀ i j, deg i < deg j → ofCris p _ t ^ d i j ∣ (u.map (ofCris p _)).1 i j :=
    (e.hodge.exists_map_eq_cocharacter_conj_iff DeRham.algebraMap_injective ht).1
      ⟨G, by simpa [cocharacter_neg] using conj⟩
  have zero : Cris.theta p _ t = 0 := by simpa using map_dvd (Cris.theta p _) dvd
  have divisible (i j) (lt : deg i < deg j) : t ^ d i j ∣ u.1 i j := by
    have order : d i j ≠ 0 := by simpa [d]
    have entry : (theta p C.ring C).comp (ofPadic p _) (w i j) = 0 := by
      simpa [value, zero, order] using map_dvd (theta p _ C) (regular i j lt)
    simp [u, PadicInt.coe_eq_zero.1 ((map_eq_zero _).1 entry)]
  obtain ⟨Δ, hΔ⟩ :=
    (e.hodge.exists_map_eq_cocharacter_conj_iff DeRham.ofCris_injective ht).2 divisible
  -- The other entries are multiplied by powers of `t`.
  have power (i j lt) :
      t ^ (e.hodge.degree e.hodge.μ j - e.hodge.degree e.hodge.μ i).toNat ∣ Δ.1 i j :=
    (e.hodge.exists_map_eq_cocharacter_conj_iff DeRham.ofCris_injective ht).1
      ⟨u, by simp [hΔ, cocharacter_neg, mul_assoc]⟩ i j lt
  exact ⟨Δ, map_injective DeRham.algebraMap_injective (by simpa [cocharacter_neg, conj] using! hΔ),
    fun i j lt ↦ Ideal.mem_span_singleton.2 ((dvd.pow (by simpa)).trans (power i j lt))⟩

/-- **Integrality at `p` descends from the Frobenius images if the lattices agree.** Let `P`, `P'`
be Igusa lifts of `ξ` and `ξ ψ`, for `β` and `β'`, and let `ψ` have a matrix `g ∈ GL_m(ℤ_p)` in
their bases. If the symmetry `β⁻¹ ψ β'`, which carries the Frobenius image `ξ β` to `ξ ψ β'`, is
integral at `p` (`integralGroup`: of the lowest level there), then so is `ψ`. -/
theorem mem_integralGroup (h' : P'.IsIgusa (ξ.translate ψ) β') {g} (hg : g ∈ 𝐊)
    (matrix : P.IsHeckeMatrix ψ P' (𝔮 g)) (parent : β⁻¹ * ψ * β' ∈ T.integralGroup p) :
    ψ ∈ T.integralGroup p := by
  -- Over `B_dR⁺` the translate `z` of `P` is a parallel transport of `Δ • P'`, and `Δ` lies over
  -- the period ring.
  obtain ⟨_, z, link : c.IsHeckeTranslate c' ψ P.toDeRhamPlus z, parallel, eq⟩ := matrix
  obtain ⟨Δ, rfl, triangular⟩ := h.exists_map_ofCris_eq h' hg eq
  have standard {J} : c'.bundle.IsStandardIn z 1 J := isStandardIn_of_isHeckeTranslate link
  have filtered : Δ ∈ e.hodge.parabolic _ e.hodge.μ _ :=
    ⟨.of_map (mem_filtered_of_isParallelTransport standard parallel).1 ofCris_injective, triangular⟩
  -- There `y = Δ • P'` is standard modulo `π`. As Taylor series converge on `(π)`, transport modulo
  -- `π` takes it to a point `z'` that is exactly standard.
  let ι := algebraMap A (Cris p C.ring)
  let y := Δ.rationalize • P'.y.map ι
  have near : c'.bundle.IsStandardIn y 1 (.span {Cris.fontainePi p _}) := by
    simpa using ((P'.isStandardIn_map ι).smul Δ.rationalize).mul ⟨_, inv_mem filtered, rfl⟩
  have := Fact.mk e.lt_prime
  have := Cris.convergentDividedPowers_pi (p := p) (O := C.ring)
  have := Cris.isAdicComplete_pi (p := p) (O := C.ring)
  obtain ⟨z', moved, final : c'.bundle.IsStandardIn z' 1 ⊥⟩ := near.exists_isParallelTransport
  -- In `B_dR⁺`, where `ξ` divides `π`, this gives `z = z'`. So `ψ` carries `P` to `z'` over the
  -- period ring.
  have move : c'.bundle.IsParallelTransport (Δ.map (ofCris p _) • P'.toDeRhamPlus)
      (z'.map (ofCris p _))
      (.span {DeRhamPlus.fontaineXi p _}) := by
    simpa [y, ι] using moved.map_of_le (ψ := ofCris p _)
      (by simpa [Ideal.mem_span_singleton] using Cris.associated_pi.dvd)
  have flag : (z'.map (ofCris p _)).flag e.hodge = z.flag e.hodge := by
    simpa [standard.flag_eq] using (final.map (π := ofCris p _) bot_le).flag_eq
  obtain rfl : z'.map (ofCris p _) = z := standard.eq_of_flag_eq (parallel.trans move) flag
  replace link : c.IsHeckeTranslate c' ψ (P.y.map ι) z' := .of_map ofCris_injective (by simpa [ι])
  -- The map `j = θ φ` sends `π` to zero, so `y` and `z'` have the same image. Hence for some `κ` in
  -- inertia, `κ ψ` and `β⁻¹ ψ β'` carry `ξ β` to points above one point. So they differ by inertia.
  let j := (Cris.theta p C.ring).comp (Cris.frobenius p _)
  have comp : j.comp ι = (θ).comp frobenius := RingHom.ext (by simp [j, ι])
  have value : z'.map j = y.map j := moved.map_eq_of_le_ker (by simp [j])
  let j' := C.ring.subtype.comp j
  obtain ⟨κ, hκ : κ ∈ T.inertiaGroup p, linkAt : c.IsHeckeTranslateAt c' (κ * ψ) (ξ.translate β)
      ((P.y.map ι).map j') (z'.map j')⟩ :=
    link.exists_isHeckeTranslateAt j' (by simpa only [← comp] using! h.isAbove_frobenius)
  have target : ((ξ.translate β).translate (κ * ψ)).IsAbove (j.comp z'.x) := linkAt.target
  have same : j.comp z'.x = j.comp y.x := congr($(value).x)
  have image : ((ξ.translate ψ).translate β').IsAbove (j.comp y.x) := by
    simpa only [← comp] using! h'.isAbove_frobenius
  have inertial : (κ * ψ)⁻¹ * (β⁻¹ * ψ * β') ∈ T.inertiaGroup p :=
    mem_inertiaGroup_of_away_eq_one target
      (by simpa only [same, ← Point.translate_mul, mul_assoc, mul_inv_cancel_left] using image)
      (by simp [h.away, h'.away, hκ.2])
  -- Inertia is integral. Cancel the integral factors `β⁻¹ ψ β'` and `κ`.
  have integral : κ * ψ ∈ T.integralGroup p := by
    simpa only [mul_mem_cancel_right parent, inv_mem_iff] using
      (deckGroup_le_integralGroup inertial.1 : _ ∈ T.integralGroup p)
  exact (mul_mem_cancel_left (deckGroup_le_integralGroup hκ.1)).1 integral

end IsIgusa

end PeriodPoint

end HermitianDatum.CongruenceTower.DeRhamPrime.Chart
