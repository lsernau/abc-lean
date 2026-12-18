import Lib.Birational.Dimension
import Lib.Curve.Divisor.RiemannRoch
import Lib.Valuation.Gauss.ValuationRing
import Lib.BDivisor.LogCanonical
import Lib.Complex.Multivalued.FunctionField
import Lib.Complex.Multivalued.RiemannExistence
import Lib.Polynomial.Roots.LinearFactors
import New.Curves.SharpMordell.MilnorWood.OrderedMonodromy

/-!
# From a monodromy to a tower of function fields

The analogue in every dimension of the Milnor–Wood bound (`MilnorWood.Pseudoeffective`) is proved by
counting sections on finite covers; this file constructs their function fields. Let `K / k` be a
function field, `k ⊆ ℂ`, and `ρ` a homomorphism from the fundamental group of an affine model of `K`
to a countable, residually finite group `G`. As in `MilnorWood.OrderedMonodromy`, the small loops of
arcs have translation numbers given by a divisor `ψ`, and lie in the kernel of `ρ` outside a
boundary `Δ` (`OrderedMonodromy`). The divisor `ψ` plays no part in building the fields; it is
carried along for later files.

An *algebraic monodromy tower*, or *tower*, is such a monodromy with a Galois extension `Ω` of `K`
in the meromorphic functions on the universal cover that is fixed by the kernel of `ρ` and by no
other loop. Its *levels* are the finite Galois subextensions of `Ω`. Main results: for `k`
countable, some tower has the pull-backs of `ψ` and `Δ` after an extension of `k`
(`OrderedMonodromy.exists_algebraicMonodromyTower`). If `ℂ / k` has infinite transcendence degree,
the levels are unramified off `Δ` (`AlgebraicMonodromyTower.exists_hasRamificationIndex_one`). In
the proof the Riemann existence theorem gives, for each `j ≠ 1` in `G`, an equation for a finite
quotient of `G` in which `j` is not trivial, and the roots generate `Ω`. On `ℂˣ` with `G = π₁ = ℤ`
and `Δ = {0, ∞}` the quotient `ℤ / n` gives the equation `Xⁿ = x` and the level `K(x ^ (1 / n))`.

Reference: Riemann existence: Grothendieck, Raynaud, SGA 1, 1971, XII Thm 5.1; cf. Grauert, Remmert,
Komplexe Räume, 1958; trivial local monodromy means unramified: routine.
-/

open ComplexPoint Function FunctionField CartierBDivisor meromorphicGerms Polynomial Topology
open scoped Cardinal

variable {k K σ : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype σ]
  {ξ : σ → K} {M : EtaleModel k ξ} {ψ : CartierBDivisor k K} {Δ : Set (ValuationSubring K)}

/-!
### The field of the tower

A model `M` (`EtaleModel`) is an affine variety with the ring `M.ring`, finite étale over the
complement of a hypersurface in affine space. A term `B : M.Cover` is a universal cover of its
complex points, with the space `B.Y`, the fundamental group `B.group`, the ring `B.p.holomorphic`
and its fraction field `B.p.Meromorphic`. The point below `y` is written `B y`, so `B y a` is the
value there of a regular function `a`, and `algebraMap` takes `a` to the function `y ↦ B y a`. An
ordered monodromy `A` is such a cover with more data, so the same notation applies to it.

The first result pulls a monodromy and its functions back along a map of models, as
`exists_algebraicMonodromyTower` and `MilnorWood.MeromorphicLevels` need.
-/

/-- **Pull-back.** Let `K' ⊇ K` be a field over an algebraically closed `k'`, `k ⊆ k' ⊆ ℂ`, and let
the ring of a model `M'` of `K'` contain that of `M`. For a monodromy `ρ` on `M` there are a
homomorphism `π` of the fundamental groups and a monodromy on `M'`, for the pull-backs of `ψ` and
`Δ`, with the same kernel as `ρ ∘ π`. The proof takes `ρ ∘ π` itself, for the `π` that `M' → M`
induces. The holomorphic functions on the universal cover pull back by an equivariant map `θ` that
extends the inclusion of rings. It is injective if `M' → M` is a local homeomorphism. -/
theorem OrderedMonodromy.exists_comap (A : OrderedMonodromy M ψ Δ) {k' K' σ' : Type} [Field k']
    [IsAlgClosed k'] [Algebra k' ℂ] [Field K'] [Algebra k' K'] [Fintype σ']
    {ξ' : σ' → K'} {M' : EtaleModel k' ξ'} [Algebra K K'] [Algebra k k'] [Algebra k K']
    [IsScalarTower k K K'] [IsScalarTower k k' K'] [IsScalarTower k k' ℂ]
    (le : Set.MapsTo (algebraMap K K') M.ring M'.ring) :
    ∃ (A' : OrderedMonodromy M' (pullback k' K' ψ) {O | O.comap (algebraMap K K') ∈ Δ})
      (π : A'.group →* A.group) (θ : A.p.holomorphic →ₐ[ℂ] A'.p.Meromorphic),
      (∀ h, A'.ρ h = 1 ↔ A.ρ (π h) = 1) ∧
      (∀ a, θ (algebraMap M.ring _ a) = algebraMap K' _ (algebraMap K K' a)) ∧
      (∀ h f, h • θ f = θ (π h • f)) ∧ (IsLocalHomeomorph (restrict le) → Injective θ) := by
  -- Lift the map of complex points to a map `F` of the universal covers, and compose with `F`.
  obtain ⟨B⟩ : Nonempty M'.Cover := inferInstance
  obtain ⟨y, start⟩ := A.surjective (restrict le (B (Classical.arbitrary _)))
  obtain ⟨F, π, rfl, above : A ∘ F = restrict le ∘ B,
    moves : ∀ h y, F (h • y) = π h • F y, hF⟩ := A.exists_map B le start
  let θ : A.p.holomorphic →ₐ[ℂ] B.p.holomorphic := (AlgHom.pi fun y ↦ A.p.holomorphic.eval (F y))
    |>.codRestrict _ fun f ↦ f.2.comp (by fun_prop) hF
  -- Read the values of `θ` as meromorphic functions.
  let ι := IsScalarTower.toAlgHom ℂ B.p.holomorphic B.p.Meromorphic
  have regular (a) : ι (θ (algebraMap M.ring _ a)) = algebraMap K' _ (algebraMap K K' a) := by
    refine (congrArg ι ?_).trans (B.algebraMap_coe ⟨_, le a.2⟩).symm
    ext y
    show A (F y) a = restrict le (B y) a
    rw [← comp_apply (f := A), above, comp_apply]
  have smul_θ (h : B.group) (f) : h • ι (θ f) = ι (θ (π h • f)) := by
    refine (algebraMap.smul' ..).symm.trans (congrArg ι ?_)
    ext y
    show f.1 (F (h⁻¹ • y)) = f.1 ((π h)⁻¹ • F y)
    rw [moves, map_inv]
  -- Over a local homeomorphism `F` is one too, so it is open. A function that vanishes on its
  -- image is zero by the identity theorem.
  have injective (etale : IsLocalHomeomorph (restrict le)) : Injective (ι ∘ θ) := by
    have composite : IsLocalHomeomorph (A ∘ F) := above ▸ etale.comp B.branch.isLocalHomeomorph
    have isOpen : IsOpenMap F := (composite.of_comp A.branch.isLocalHomeomorph F.2).isOpenMap
    refine (IsFractionRing.injective ..).comp <| (injective_iff_map_eq_zero θ).2 fun f zero ↦ ?_
    have vanishes (y) : f.1 (F y) = 0 := congr(($zero).1 y)
    have near : ∀ᶠ y in 𝓝 (F (Classical.arbitrary _)), f.1 y = 0 :=
      Filter.mem_of_superset (isOpen.range_mem_nhds _) (Set.range_subset_iff.2 vanishes)
    exact Subtype.ext (_root_.funext (f.2.eq_of_eventually_eq near))
  -- The monodromy `A.comap` is `A.ρ ∘ π` on the cover `B`.
  exact ⟨A.comap le above moves, π, ι.comp θ, fun _ ↦ .rfl, regular, smul_θ, injective⟩

namespace FunctionField

variable (ψ Δ) in
/-- An *algebraic monodromy tower*: a monodromy `ρ` on a model of `K` whose loops have the
translation numbers `ψ` and are trivial off `Δ`, and a Galois extension `Ω` of `K` that consists of
meromorphic functions on the universal cover and is fixed by the kernel of `ρ` and by no other loop.
So the image of `ρ` is a subgroup of the Galois group. On `ℂˣ` with `G = ℤ` one can take
for `Ω` the field generated by the roots `x ^ (1 / n)` of the coordinate. -/
structure AlgebraicMonodromyTower where
  /-- The dimension of `K / k`. -/
  {n : ℕ}
  /-- The coordinates of the model. -/
  {ξ : Fin n → K}
  /-- The étale model of `K`. -/
  {model : EtaleModel k ξ}
  /-- The monodromy `ρ`, with the universal cover of the model. -/
  monodromy : OrderedMonodromy model ψ Δ
  /-- The Galois extension of `K`, in general of infinite degree. -/
  Ω : Type
  [field : Field Ω]
  [algebra : Algebra K Ω]
  [isGalois : IsGalois K Ω]
  /-- Its members are meromorphic functions on the universal cover. -/
  φ : Ω →ₐ[K] monodromy.p.Meromorphic
  /-- The loops that fix all these functions are those with trivial monodromy. -/
  fixes_iff (h : monodromy.group) : (∀ x, h • φ x = φ x) ↔ monodromy.ρ h = 1

attribute [instance] AlgebraicMonodromyTower.field AlgebraicMonodromyTower.algebra
  AlgebraicMonodromyTower.isGalois

open IntermediateField in
/-- **A tower from equations.** For each `j` let the meromorphic functions `r j i` be all the roots
of a polynomial over `K`. If the loops that fix all `r j i` are those with trivial monodromy, there
is an algebraic monodromy tower for `ψ` and `Δ`. The proof takes the field that these functions
generate. -/
theorem AlgebraicMonodromyTower.nonempty_of_roots {n : ℕ} {ξ : Fin n → K} {M : EtaleModel k ξ}
    (A : OrderedMonodromy M ψ Δ) {ι : Type} {I : ι → Type} [∀ j, Fintype (I j)]
    {r : ∀ j, I j → A.p.Meromorphic}
    (rational : ∀ j, ∏ i, (X - C (r j i)) ∈ lifts (algebraMap K _))
    (fixes : ∀ h, (∀ j i, h • r j i = r j i) ↔ A.ρ h = 1) :
    Nonempty (AlgebraicMonodromyTower ψ Δ) := by
  -- The field `Ω` is a compositum of splitting fields, so it is Galois.
  choose Q (factors : ∀ j, (Q j).map _ = ∏ i, (X - C (r j i))) using rational
  have roots (j) : (Q j).rootSet _ = .range (r j) := rootSet_eq_range_of_map_eq_prod (factors j)
  have splits (j) : ((Q j).map (algebraMap K A.p.Meromorphic)).Splits :=
    factors j ▸ .prod fun _ _ ↦ .X_sub_C _
  let E (j) := adjoin K ((Q j).rootSet A.p.Meromorphic)
  have normal (j) : Normal K (E j) :=
    have := adjoin_rootSet_isSplittingField (splits j)
    .of_isSplittingField (Q j)
  have : CharZero K := (algebraMap K A.p.Meromorphic).charZero
  let Ω := ⨆ j, E j
  have : IsGalois K Ω := {}
  -- A loop `h` fixes it iff it fixes the roots, which generate it.
  refine ⟨A, Ω, Ω.val, fun h ↦ .trans ?_ (fixes h)⟩
  calc (∀ x : Ω, h • x.1 = x) ↔ ∀ x ∈ adjoin K (⋃ j, .range (r j)), h • x = x := by
        simp only [Ω, E, roots, adjoin_iUnion, Subtype.forall]
    _ ↔ ∀ j i, h • r j i = r j i := by
        simp only [forall_mem_adjoin_smul_eq_self_iff, Set.forall_mem_iUnion, Set.forall_mem_range]

/-- **A monodromy gives an algebraic monodromy tower** (by Riemann existence). Let `k` be countable,
and let a model of `K` carry a monodromy `A` in a countable, residually finite group, with
translation numbers `ψ` and trivial off `Δ`. Then there is an algebraically closed field `k'`
between `k` and `ℂ` such that each base change `K' = K k'` (the function field of a component of
the model over `k'`, `IsFieldBaseChange`) has a tower (`AlgebraicMonodromyTower`) for the
pull-backs of `ψ` and `Δ`. The pull-back of `Δ` is the set of valuation rings of `K'` that lie over
a member of `Δ`. The proof takes the pull-back of `A` as its monodromy; the statement does not
record this.

The field must grow to hold the coefficients of the equations. It is taken with the cardinality of
the continuum, so that `MilnorWood.Halving` can view it as an ultraproduct of fields of positive
characteristic, and with `ℂ / k'` of infinite transcendence degree, which leaves room for generic
points; this is possible as `k` and the set of coefficients are countable. Both are stated as
`Fact`, the form in which the later files assume them. -/
theorem _root_.OrderedMonodromy.exists_algebraicMonodromyTower [Countable k]
    {n : ℕ} {ξ : Fin n → K} {M : EtaleModel k ξ} (A : OrderedMonodromy M ψ Δ) :
    ∃ k' : IntermediateField k ℂ,
      IsAlgClosed k' ∧ Fact (#k' = 𝔠) ∧ Fact (ℵ₀ ≤ Algebra.trdeg k' ℂ) ∧
      ∀ (K' : Type) [Field K'] [Algebra k K'] [Algebra k' K'] [Algebra K K']
        [IsScalarTower k k' K'] [IsScalarTower k K K'],
        IsFieldBaseChange k' (IsScalarTower.toAlgHom k K K') →
          Nonempty (AlgebraicMonodromyTower (pullback k' K' ψ)
            {O | O.comap (algebraMap K K') ∈ Δ}) := by
  -- Each `j ≠ 1` in the group lies outside a normal subgroup `N j` of finite index. It is the
  -- stabiliser of holomorphic functions `t j i`, the roots of a polynomial `P j`. Its coefficients
  -- are complex combinations of regular functions, so they are regular over a larger field `k'`.
  choose N (avoids : ∀ j, j.1 ∉ N j) using fun j : {g : A.G // g ≠ 1} ↦
    Group.exists_finiteIndexNormalSubgroup_notMem j.1 j.2
  choose I _ t (fixes : ∀ j h, (∀ i, h • t j i = t j i) ↔ A.ρ h ∈ N j) coeff_mem_span using
    fun j ↦ A.riemann_existence_galois ((N j).comap A.ρ)
  let P (j) := ∏ i, (X - C (t j i))
  choose c (coeff_eq : ∀ j l, (c j l).sum (fun a r ↦ r • algebraMap M.ring _ a) = (P j).coeff l)
    using fun j l ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (coeff_mem_span j l)
  -- The countably many constants `c` lie in a field `k'` as required.
  let S := (⋃ (j) (l), Set.range (c j l)) ∪ Set.range (algebraMap k ℂ)
  obtain ⟨k₀, subset, closed, card, v, basis⟩ : ∃ k₀ : Subfield ℂ, S ⊆ k₀ ∧
      IsAlgClosed k₀ ∧ #k₀ = 𝔠 ∧ ∃ v : ℕ → ℂ, IsTranscendenceBasis k₀ v :=
    Complex.exists_subfield_isTranscendenceBasis ℕ
      (by simp [S, (c _ _).finite_range.countable, Set.countable_range])
  have room : ℵ₀ ≤ Algebra.trdeg k₀ ℂ := by simp [← basis.cardinalMk_eq_trdeg]
  let k' : IntermediateField k ℂ := k₀.toIntermediateField fun c ↦ subset (.inr ⟨c, rfl⟩)
  have : IsAlgClosed k' := closed
  -- Let `K' = K k'`, with a model `M'` that has the same coordinates as `M`.
  refine ⟨k', ‹_›, ⟨card⟩, ⟨room⟩, fun K' _ _ _ _ _ _ ext ↦ ?_⟩
  have : Algebra.EssFiniteType k' K' := ext.fg M.fg_field
  obtain ⟨M' : EtaleModel k' (algebraMap K K' ∘ ξ), -,
      ring_le : Set.MapsTo (algebraMap K K') M.ring M'.ring⟩ :=
    M.ring.exists_etaleModel (ext.isTranscendenceBasis M.isTranscendenceBasis) ∅
  -- It remains to build the tower on `M'`. Pull back the monodromy to `A'`, and the holomorphic
  -- functions by `θ`.
  obtain ⟨A', π, θ, ρ_eq_one : ∀ h, A'.ρ h = 1 ↔ A.ρ (π h) = 1,
      regular : ∀ a, θ (algebraMap M.ring _ a) = algebraMap K' _ (algebraMap K K' a),
      smul_θ : ∀ h f, h • θ f = θ (π h • f), injective⟩ := A.exists_comap ring_le
  -- Both models are étale over affine space by the same coordinates, so `M' → M` is étale.
  have base : M.etale.domain ∘ restrict ring_le = M'.etale.domain := rfl
  have etale : IsLocalHomeomorph (restrict ring_le) :=
    .of_comp (base ▸ M'.etale.domain.isLocalHomeomorph) M.etale.domain.isLocalHomeomorph
      (restrict ring_le).2
  -- The equations of the functions `θ (t j i)` have coefficients in `K'`.
  have : IsScalarTower k' K' A'.p.Meromorphic := A'.isScalarTower_meromorphic
  have rational (j l) : θ ((P j).coeff l) ∈ (algebraMap K' A'.p.Meromorphic).range := by
    -- The coefficient is a sum of constants of `k'` times members of `K`.
    rw [← coeff_eq, map_finsuppSum]
    refine sum_mem fun a _ ↦ ?_
    let c' : k' := ⟨c j l a, subset (.inl (Set.mem_iUnion₂.2 ⟨j, l, a, rfl⟩))⟩
    use c' • algebraMap K K' a
    simp only [map_smul, regular, algebraMap.coe_smul]
    rfl
  have lifts (j) : ∏ i, (X - C (θ (t j i))) ∈ lifts (algebraMap K' _) := by
    have equation : ∏ i, (X - C (θ (t j i))) = (P j).map θ := by simp [P, Polynomial.map_prod]
    simp only [equation, lifts_iff_coeff_lifts, coeff_map]
    exact rational j
  -- As `θ` is injective, a loop fixes them if and only if its monodromy lies in all `N j`.
  refine AlgebraicMonodromyTower.nonempty_of_roots A' lifts fun h ↦ ?_
  calc (∀ j i, h • θ (t j i) = θ (t j i))
    _ ↔ ∀ j i, π h • t j i = t j i := by simp only [smul_θ, (injective etale).eq_iff]
    _ ↔ ∀ j, A.ρ (π h) ∈ N j := by simp only [fixes]
    _ ↔ A.ρ (π h) = 1 := ⟨fun all ↦ of_not_not fun ne ↦ avoids ⟨_, ne⟩ (all _), by simp +contextual⟩
    _ ↔ A'.ρ h = 1 := (ρ_eq_one h).symm

/-! ### The levels -/

namespace AlgebraicMonodromyTower

variable (A : AlgebraicMonodromyTower ψ Δ)

/-- The *levels* of the tower: the finite Galois extensions of `K` in `Ω`, the function fields of
finite covers. Any two lie in a third, so one can speak of all large levels (`Filter.atTop`). -/
abbrev Level := FiniteGaloisIntermediateField K A.Ω

noncomputable instance : Algebra k A.Ω := .compHom _ (algebraMap k K)

instance : IsScalarTower k K A.Ω := .of_algebraMap_eq' rfl

instance [Algebra.EssFiniteType k K] (E : A.Level) : Algebra.EssFiniteType k E := .comp k K _

variable [Fact (ℵ₀ ≤ Algebra.trdeg k ℂ)]

/-- **The levels are unramified off `Δ`**, if `ℂ / k` has infinite transcendence degree: above each
prime divisor `O` outside `Δ` lies a valuation ring of the level with ramification index one. The
reason is that an arc which crosses `O` transversally has trivial monodromy, so the members of `Ω`
are single valued along it. -/
theorem exists_hasRamificationIndex_one (E : A.Level) {O : ValuationSubring K}
    (hO : IsDivisorial k O) (outside : O ∉ Δ) :
    ∃ O' : ValuationSubring E, HasRamificationIndex O' O 1 := by
  -- An arc `c` transversal to `O` has trivial monodromy, so it extends to an arc `c'` of the level.
  obtain ⟨c, h, τ, lift, rfl, transversal⟩ := A.monodromy.exists_isArcLift hO
  have trivial : A.monodromy.ρ h = 1 := (A.monodromy.localMonodromy lift).2 outside
  obtain ⟨c', above : c'.germ.comp _ = c.germ, -⟩ :=
    A.monodromy.exists_arc_of_smul_eq (A.φ.comp E.1.val) lift ((A.fixes_iff h).2 trivial ·)
  -- It is again transversal, so the orders at both rings are orders along the arcs.
  have germ_eq (a) : c'.germ (algebraMap K E a) = c.germ a := congr($above a)
  have transversal' : ∃ π, place.ord (c'.germ π) = 1 :=
    transversal.imp' (algebraMap K E) fun π simple ↦ by rwa [germ_eq]
  refine ⟨holomorphic.comap c'.germ, by ext; simp [germ_eq], one_pos, fun a ↦ ?_⟩
  simp [c.ord_comap_holomorphic transversal, c'.ord_comap_holomorphic transversal', germ_eq]

end AlgebraicMonodromyTower

end FunctionField
