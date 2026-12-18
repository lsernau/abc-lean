import Lib.Curve.Reduction.AlmostAll
import Lib.NodalModel.AffineChart
import Lib.NodalModel.Deformation

/-!
# Nodes and fibres of a nodal model

This file compares two definitions of a nodal model and describes its singular points. Let
`f : 𝒳 ⟶ Spec A` be a proper flat model, over a Dedekind domain, of a smooth curve `C`. A nodal
chart is an affine open set that is a complete intersection curve with unramified singular locus. A
point is a node of thickness `m` (`IsThick`) if it is étale locally the origin of `x y = π ^ m` for
a uniformiser `π`. A geometric node over a prime `P` (`Node f P`) is a point at a node with values
in an algebraic closure of the residue field at `P`, together with its thickness.

A *nodal model* is a proper flat model with reduced geometric fibres that is covered by nodal charts
(`NodalModel.IsModel`); the charts already make the fibres
reduced (`IsModel.of_isNodal`). A proper flat model is nodal if and only if every point of a
geometric fibre is smooth or an ordinary double point (`IsModel.formallySmooth_or_isNode`,
`IsModel.of_fibres`); the charts are found by dropping equations until a smooth or a plane
curve remains. Then the points that are not smooth are the nodes (`IsModel.not_formallySmooth_iff`),
each has a unique thickness (`IsModel.isThick_unique`), and there are finitely many geometric nodes
(`IsModel.finite_node`). `Lib.NodalModel.Scheme` builds on this.

Reference: The Stacks project, Algebraic Curves §53.20, Lemma 53.20.1; Semistable Reduction, Lemmas
55.14.2-3.
-/

open CategoryTheory AlgebraicGeometry Algebra Limits TensorProduct

noncomputable section

namespace Curve

variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)}

/-! ### Nodal charts -/

/-- On a flat model of a curve that is locally of finite presentation, every smooth point lies in an
affine chart whose ring is a nodal curve, that is, has a derivation `δ` with `IsNodal δ`. -/
theorem exists_isNodal_of_formallySmooth {E : Type} [Field E] [Algebra A E] [IsFractionRing A E]
    (C : SmoothCurve E) {i : C.X ⟶ 𝒳} [Flat f] [LocallyOfFinitePresentation f]
    (fibre : IsPullback i C.hom f (Spec.algebraMap A E)) {y : 𝒳}
    (smooth : (f.stalkMap y).hom.FormallySmooth) :
    ∃ (c : AffineChart f) (δ : Derivation A c.Ring c.Ring), y ∈ Set.range c.ι ∧ IsNodal δ := by
  -- Take any affine chart `c` around `y`. It has the fraction field `E(C)`, so near `y` it has
  -- one étale coordinate, and such a ring is nodal.
  algebraize [(algebraMap E C.field).comp (algebraMap A E)]
  have h : IsModel f (C.generic ≫ i) := C.isModel.of_isPullback fibre
  have : SurjectiveOnStalks (C.generic ≫ i) := surjectiveOnStalks_comp_of_isPullback fibre
  obtain ⟨U, B, hy, chart⟩ := h.exists_isAffineChart y
  obtain ⟨p, rfl⟩ := chart.range_fromSpec.ge hy
  let c := chart.toAffineChart
  have : IsFractionRing B C.field := chart.isFractionRing
  have := c.finitePresentation
  have : IsSmoothAt A p.asIdeal := (c.formallySmooth_stalkMap_iff p).1 smooth
  obtain ⟨s, hs, u, hu⟩ := exists_isEtaleCoordinates_away E p.asIdeal
  obtain ⟨δ, hδ⟩ := hu.exists_isNodal
  exact ⟨c.away s, δ, c.mem_range_away p hs, hδ⟩

/-! ### Thickness and geometric nodes -/

/-- The thickness of a node is positive. -/
theorem pos_of_isThick {P : Ideal A} {y : 𝒳} {m : ℕ} (h : IsThick f P y m) : 0 < m := by
  -- The parameter of a node lies in the prime under it, so it is not `1`.
  obtain ⟨c, p, rfl⟩ := exists_affineChart f y
  obtain ⟨π, -, -, node : IsNode f (c.ι p) (π ^ m)⟩ := h
  have mem : π ^ m ∈ p.asIdeal.under A := ((c.isNode_iff p _).1 node).mem_under
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  exact p.isPrime.one_notMem (by simpa using mem)

/-- A point with values in an algebraic closure of the residue field at `P` lies over `P`. -/
theorem asIdeal_apply_of_comp_eq {P : Ideal A} [P.IsPrime]
    {y : Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳}
    (comp_eq : y ≫ f = Spec.algebraMap A _) :
    (f (y (IsLocalRing.closedPoint _))).asIdeal = P :=
  congr(($comp_eq _).asIdeal).trans <|
    (congrArg (Ideal.comap _) (IsLocalRing.maximalIdeal_eq_bot (R := AlgebraicClosure _))).trans
      P.ker_algebraMap_algebraicClosure

end Curve

namespace NodalModel.Node

variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)} {P : Ideal A} [P.IsPrime]
  (q : Node f P)

/-- The point of `𝒳` that underlies a geometric node. A geometric node includes a morphism from the
spectrum of an algebraically closed field to `𝒳`, and this is its image. -/
abbrev centre : 𝒳 := q.1.1 (IsLocalRing.closedPoint _)

/-- The centre of a geometric node is a node of the thickness that the geometric node records. -/
theorem isThick : IsThick f (f q.centre).asIdeal q.centre q.1.2 :=
  (Curve.asIdeal_apply_of_comp_eq q.2.1).symm ▸ q.2.2

/-- A geometric node of thickness `m` in an affine chart comes from a homomorphism `ρ` on the ring
of the chart, whose kernel is a node `x y = π ^ m` for some `π ∈ P`. -/
theorem exists_point_eq (c : Curve.AffineChart f) (mem : q.centre ∈ Set.range c.ι) :
    ∃ ρ, c.point ρ = q.1.1 ∧ ∃ π ∈ P, Curve.IsNodeAt (RingHom.ker ρ) (π ^ q.1.2) := by
  -- The node maps into the chart, so it comes from some `ρ`, whose kernel is its centre.
  obtain ⟨ρ, point_eq⟩ := c.exists_point_eq q.2.1 fun z ↦
    Subsingleton.elim (IsLocalRing.closedPoint _) z ▸ mem
  obtain ⟨π, hπ, -, node⟩ := q.2.2
  rw [← point_eq, c.point_closedPoint] at node
  exact ⟨ρ, point_eq, π, hπ, (c.isNode_iff _ _).1 node⟩

end NodalModel.Node

namespace NodalModel.IsModel

open Curve

variable {A E : Type} [CommRing A] [Field E] [Algebra A E] {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)}
  {C : SmoothCurve E} {i : C.X ⟶ 𝒳}

/-! ### The nodes of a nodal model -/

section Nodes

variable (h : IsModel C f i)
include h

/-- Every point of a fibre of a nodal model over a field is smooth or an ordinary double point. -/
theorem formallySmooth_or_isNode {k : Type} [Field k] (o : Spec (.of k) ⟶ Spec (.of A))
    (y : ↥(pullback f o)) :
    ((pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (pullback.snd f o) y 0 := by
  -- A point `y` of the fibre over `k` lies above a point `p` of a nodal chart with ring `B`. So it
  -- is a prime `q` of `k ⊗ B`, and the statement is known for this ring.
  obtain ⟨φ, rfl⟩ := Spec.map_surjective o
  let : Algebra A k := φ.hom.toAlgebra
  obtain ⟨c, δ, ⟨p, hp⟩, hδ⟩ := exists_isChart_iff.1 (h.nodes (pullback.fst f (Spec.map φ) y))
  let fibre := c.baseChange (A' := k) (.of_hasPullback f (Spec.map φ))
  obtain ⟨q, rfl⟩ : ∃ q, fibre.ι q = y := c.exists_baseChange_ι_eq p _ hp
  have affine : IsSmoothAt k q.asIdeal ∨ IsNodeAt q.asIdeal (0 : k) := hδ.isSmoothAt_or_isNodeAt k q
  exact affine.imp (fibre.formallySmooth_stalkMap_iff q).2 (fibre.isNode_iff q 0).2

variable [IsDedekindDomain A]

/-- **The thickness of a node is unique**, over a Dedekind domain. -/
theorem isThick_unique {y : 𝒳} {m m' : ℕ} (thick : IsThick f (f y).asIdeal y m)
    (thick' : IsThick f (f y).asIdeal y m') : m' = m := by
  -- On a nodal chart the point is a node `x y = π ^ m` and a node `x y = π' ^ m'` of the ring, for
  -- uniformisers `π` and `π'`. So each exponent is at most the other.
  obtain ⟨c, δ, ⟨p, rfl⟩, hδ⟩ := exists_isChart_iff.1 (h.nodes y)
  simp only [IsThick, c.asIdeal_apply, c.isNode_iff] at thick thick'
  obtain ⟨π, -, hπ, node⟩ := thick
  obtain ⟨π', -, hπ', node'⟩ := thick'
  exact (node'.exponent_le hδ node hπ).antisymm (node.exponent_le hδ node' hπ')

/-- Two geometric nodes with the same geometric point are equal, since their thicknesses agree. -/
theorem node_ext {P : Ideal A} [P.IsPrime] {q q' : Node f P} (eq : q.1.1 = q'.1.1) : q = q' := by
  have centre_eq : q'.centre = q.centre := congr($eq.symm _)
  exact Subtype.ext <| Prod.ext eq <| h.isThick_unique (centre_eq ▸ q'.isThick) q.isThick

variable [IsFractionRing A E]

section NodalChart

variable (c : AffineChart f) {δ : Derivation A c.Ring c.Ring} (hδ : Curve.IsNodal δ)
include hδ

omit [IsDedekindDomain A] in
/-- The singular ideal of a nodal chart of a nodal model lies over a nonzero ideal of `A`, since the
generic fibre is smooth. -/
theorem under_singularIdeal_ne_bot : (singularIdeal δ).under A ≠ ⊥ := by
  intro eq_bot
  let := rightAlgebra (R := A) (A := E) (B := c.Ring)
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := (algebraMap A E).domain_nontrivial
  -- The generic fibre of the chart is a smooth nodal curve, so its singular ideal is the unit
  -- ideal.
  obtain ⟨δ', hδ', ideal_eq⟩ := hδ.baseChange E
  have eq_top : (singularIdeal δ).map (algebraMap _ (E ⊗[A] c.Ring)) = ⊤ :=
    ideal_eq.symm.trans (hδ'.smooth_iff.1 (c.baseChange h.fibre).smooth)
  -- But it is the localisation at the nonzero constants, and none of them lies in the ideal.
  refine (IsLocalization.map_algebraMap_ne_top_iff_disjoint
    (algebraMapSubmonoid c.Ring (nonZeroDivisors A)) _ _).2 (Set.disjoint_left.2 ?_) eq_top
  rintro _ ⟨a, ha, rfl⟩ mem
  exact nonZeroDivisors.ne_zero ha (eq_bot.le mem)

/-- Only finitely many geometric nodes, over all primes together, have their centre in a given nodal
chart. -/
theorem finite_node_mem_range :
    {q : Σ P : PrimeSpectrum A, Node f P.asIdeal | q.2.centre ∈ Set.range c.ι}.Finite := by
  -- The nodes lie over the primes that divide the ideal under the singular ideal. Over each prime
  -- there are finitely many singular points, and a node is determined by its point.
  have finite_divisors : {I : Ideal A | I ∣ (singularIdeal δ).under A}.Finite :=
    (UniqueFactorizationMonoid.fintypeSubtypeDvd _ (h.under_singularIdeal_ne_bot c hδ)).finite
  have finite_primes : {P : PrimeSpectrum A | P.asIdeal ∣ (singularIdeal δ).under A}.Finite :=
    finite_divisors.preimage fun _ _ _ _ ↦ PrimeSpectrum.ext
  have finite_nodes (P : PrimeSpectrum A) :
      {q : Node f P.asIdeal | q.1.1 ∈ c.point '' {ρ | singularIdeal δ ≤ RingHom.ker ρ}}.Finite :=
    ((hδ.finite_singular _).image c.point).preimage fun _ _ _ _ ↦ h.node_ext
  refine (finite_primes.sigma fun P _ ↦ finite_nodes P).subset ?_
  rintro ⟨P, q⟩ mem_range
  obtain ⟨ρ, point_eq, π, -, node⟩ := q.exists_point_eq c mem_range
  have singular : singularIdeal δ ≤ RingHom.ker ρ := node.singularIdeal_le hδ
  have under : (RingHom.ker ρ).under A = P.asIdeal :=
    ρ.under_ker.trans P.asIdeal.ker_algebraMap_algebraicClosure
  exact ⟨Ideal.dvd_iff_le.2 ((Ideal.comap_mono singular).trans_eq under), ρ, singular, point_eq⟩

end NodalChart

/-- Let a point of a nodal model be not smooth. Then the prime under it is not zero, and for each
uniformiser `π` at this prime the point is a node `x y = π ^ m` for some `m`. -/
theorem exists_isNode_pow {y : 𝒳} (singular : ¬ (f.stalkMap y).hom.FormallySmooth) :
    (f y).asIdeal ≠ ⊥ ∧
      ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → ∃ m : ℕ, IsNode f y (π ^ m) := by
  -- On a nodal chart the point is a zero of the singular ideal, which lies over a nonzero ideal.
  obtain ⟨c, δ, ⟨p, rfl⟩, hδ⟩ := exists_isChart_iff.1 (h.nodes y)
  have ne : (singularIdeal δ).under A ≠ ⊥ := h.under_singularIdeal_ne_bot c hδ
  rw [c.not_formallySmooth_iff_le hδ] at singular
  simp only [c.asIdeal_apply, c.isNode_iff]
  refine ⟨ne_bot_of_le_ne_bot ne (Ideal.comap_mono singular), fun π hπ hπ' ↦ ?_⟩
  -- The uniformiser `π` generates the prime `P` under the point locally.
  let P := p.asIdeal.under A
  have generates : P.map (algebraMap A (Localization.AtPrime P)) = .span {algebraMap A _ π} :=
    Ideal.map_eq_span_singleton_of_notMem_sq hπ hπ' _
      fun e ↦ (IsLocalization.AtPrime.isUnit_to_map_iff _ _ e).2
  -- So the point is a node, and its parameter is not zero.
  obtain ⟨_, rfl | ⟨m, rfl⟩, node⟩ := hδ.exists_isNodeAt singular generates
  · exact absurd (node.under_singularIdeal_eq_bot hδ) ne
  · exact ⟨m, node⟩

/-- On a nodal model, a point is not smooth if and only if it is a node of some thickness. -/
theorem not_formallySmooth_iff (y : 𝒳) :
    ¬ (f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick f (f y).asIdeal y m := by
  refine ⟨fun singular ↦ ?_, fun ⟨m, π, _, _, node⟩ ↦ ?_⟩
  · -- The prime under the point is not zero, so it has a uniformiser `π`.
    obtain ⟨ne, node⟩ := h.exists_isNode_pow singular
    obtain ⟨π, hπ, hπ'⟩ : ∃ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 :=
      IsConcreteLE.exists_of_lt (Ideal.pow_lt_self _ ne Ideal.IsPrime.ne_top' 2 le_rfl)
    exact (node π hπ hπ').imp fun _ node ↦ ⟨π, hπ, hπ', node⟩
  · -- On a nodal chart a node is a zero of the singular ideal.
    obtain ⟨c, δ, ⟨p, rfl⟩, hδ⟩ := exists_isChart_iff.1 (h.nodes y)
    exact (c.not_formallySmooth_iff_le hδ p).2 (((c.isNode_iff p _).1 node).singularIdeal_le hδ)

/-- Every singular geometric point of a nodal chart is a node. Precisely, let `ρ` map the ring of
the chart to the algebraic closure of the residue field at `P` and annihilate all values of the
Jacobian derivation `δ`. Then the point of `𝒳` given by `ρ`, with a suitable thickness, is a
geometric node over `P`. -/
theorem exists_node_of_singular (c : AffineChart f) {δ : Derivation A c.Ring c.Ring}
    (hδ : Curve.IsNodal δ) {P : Ideal A} [P.IsPrime]
    {ρ : c.Ring →ₐ[A] AlgebraicClosure P.ResidueField}
    (singular : ∀ b, ρ (δ b) = 0) : ∃ q : Node f P, q.1.1 = c.point ρ := by
  -- The point lies at the kernel `p` of `ρ`. It is not smooth, so has a thickness `m`.
  let p : Spec (.of c.Ring) := ⟨_, RingHom.ker_isPrime ρ⟩
  obtain ⟨m, thick⟩ := (h.not_formallySmooth_iff (c.ι p)).1 <|
    (c.not_formallySmooth_iff_le hδ p).2 (singularIdeal_le_iff.2 singular)
  rw [← c.point_closedPoint, asIdeal_apply_of_comp_eq (c.point_comp ρ)] at thick
  exact ⟨⟨(c.point ρ, m), c.point_comp ρ, thick⟩, rfl⟩

/-- A nodal model has finitely many geometric nodes, over all primes together. -/
theorem finite_node : Finite (Σ P : PrimeSpectrum A, Node f P.asIdeal) := by
  -- Each point has a neighbourhood, a nodal chart, with finitely many nodes, and `𝒳` is compact.
  have := h.proper
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace f
  have locally : LocallyFinite fun q : Σ P : PrimeSpectrum A, Node f P.asIdeal ↦ {q.2.centre} := by
    intro y
    obtain ⟨c, δ, mem, hδ⟩ := exists_isChart_iff.1 (h.nodes y)
    exact ⟨_, c.ι.opensRange.isOpen.mem_nhds mem, by simpa using h.finite_node_mem_range c hδ⟩
  exact Set.finite_univ_iff.1 (locally.finite_of_compact (by simp))

/-- A nodal model has finitely many geometric nodes over each prime. -/
theorem finite_node_at (P : Ideal A) [P.IsPrime] : Finite (Node f P) :=
  have := h.finite_node
  .of_injective _ (sigma_mk_injective (β := fun P : PrimeSpectrum A ↦ Node f P.asIdeal)
    (i := ⟨P, ‹_›⟩))

/-- A smooth model has no geometric nodes. -/
theorem isEmpty_node_of_smooth [Smooth f] (P : Ideal A) [P.IsPrime] : IsEmpty (Node f P) :=
  ⟨fun q ↦ (h.not_formallySmooth_iff q.centre).2 ⟨_, q.isThick⟩
    (f.smoothLocus_eq_top.ge (x := q.centre) trivial)⟩

end Nodes

/-! ### Criteria for a nodal model -/

variable (fibre : IsPullback i C.hom f (Spec.algebraMap A E)) [IsProper f]
include fibre

/-- A proper flat model that is covered by affine charts whose rings are nodal curves is a nodal
model: its geometric fibres are reduced. -/
theorem of_isNodal [Flat f] (charts : ∀ y, ∃ (c : AffineChart f) (δ : Derivation A c.Ring c.Ring),
    y ∈ Set.range c.ι ∧ Curve.IsNodal δ) : IsModel C f i := by
  suffices reduced : GeometricallyReduced f from
    ⟨fibre, ‹_›, ‹_›, reduced, fun y ↦ exists_isChart_iff.2 (charts y)⟩
  -- A point `z` of the fibre `𝒴` over a field `k` lies on the base change of a nodal chart, whose
  -- ring is reduced.
  refine ⟨geometrically_iff_of_commRing.2 fun k _ _ 𝒴 j g square ↦ ?_⟩
  refine @isReduced_of_isReduced_stalk 𝒴 fun z ↦ ?_
  obtain ⟨c, δ, ⟨p, hp⟩, hδ⟩ := charts (j z)
  obtain ⟨q, rfl⟩ := c.exists_baseChange_ι_eq p square hp
  have : _root_.IsReduced (c.baseChange square).Ring := hδ.isReduced k
  exact isReduced_of_injective ((c.baseChange square).ι.stalkMap q).hom
    (ConcreteCategory.bijective_of_isIso _).injective

variable [IsFractionRing A E]

/-- A smooth proper model is a nodal model. -/
theorem of_smooth [Smooth f] : IsModel C f i :=
  .of_isNodal fibre fun y ↦ exists_isNodal_of_formallySmooth C fibre
    (f.smoothLocus_eq_top.ge (x := y) trivial)

/-- **Fibrewise criterion.** A proper flat model over a Dedekind domain is a nodal model if every
point of every geometric fibre is smooth or an ordinary double point, that is, étale locally the
origin of `x y = 0`. -/
theorem of_fibres [IsDedekindDomain A] [Flat f]
    (fibres : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) y,
      ((pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (pullback.snd f o) y 0) :
    IsModel C f i := by
  -- Present an affine chart around a point, and use induction on the number of equations.
  refine .of_isNodal fibre fun y ↦ ?_
  obtain ⟨c, p, rfl⟩ := exists_affineChart f y
  obtain ⟨n, m, ⟨P⟩⟩ : ∃ n m, Nonempty (CoordinatePresentation A c.Ring n m) :=
    ⟨_, _, ⟨.ofPresentation (.ofFinitePresentation A _)⟩⟩
  induction m generalizing c n with
  | zero =>
    -- Without equations the coordinates are étale coordinates of the chart, so it is smooth.
    have : Algebra.Smooth A c.Ring := (P.etale.of_surjective P.surjective (e := id)
      Function.injective_id (by simpa using P.ker_eq)).smooth
    exact exists_isNodal_of_formallySmooth C fibre
      ((c.formallySmooth_stalkMap_iff p).2 inferInstance)
  | succ m ih => ?_
  -- A geometric point above `p` gives a point `q` of a fibre, which is smooth or a node.
  obtain ⟨k, _, _, _, ρ, ker_eq⟩ := p.asIdeal.exists_algHom_ker_eq A
  let q := RingHom.ker (AlgHom.liftEquiv A k c.Ring k ρ)
  let c' := c.baseChange (.of_hasPullback f (Spec.algebraMap A k))
  have smooth_or_node : IsSmoothAt k q ∨ IsNodeAt q (0 : k) :=
    (fibres k _ (c'.ι ⟨q, RingHom.ker_isPrime _⟩)).imp (c'.formallySmooth_stalkMap_iff _).1
      (c'.isNode_iff _ 0).1
  have near {s} (hs : 1 ⊗ₜ s ∉ q) : c.ι p ∈ Set.range (c.away s).ι :=
    c.mem_range_away p (by simpa [q, ← ker_eq] using hs)
  -- Near a node, a single equation cuts out a nodal curve.
  by_cases single : IsNodeAt q (0 : k) ∧ m = 0
  · obtain ⟨node, rfl⟩ := single
    obtain ⟨s, hs, δ, hδ⟩ := node.exists_away_isNodal P
    exact ⟨c.away s, δ, near hs, hδ⟩
  -- In all other cases an equation can be dropped on a smaller chart.
  obtain ⟨s, hs, n, ⟨Q⟩⟩ :
      ∃ s, 1 ⊗ₜ s ∉ q ∧ ∃ n, Nonempty (CoordinatePresentation A (Localization.Away s) n m) := by
    obtain smooth | node := smooth_or_node
    · exact exists_presentation_of_isSmoothAt P q
    · exact node.exists_presentation P (Nat.pos_of_ne_zero (not_and.1 single node))
  obtain ⟨p', hp'⟩ := near hs
  exact hp' ▸ ih (c.away s) p' n Q

end NodalModel.IsModel
