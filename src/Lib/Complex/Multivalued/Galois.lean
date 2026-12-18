import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.Complex.Variety.FiniteEtale
import Lib.Complex.Multivalued.Liouville
import Lib.Complex.RiemannDomain.Ring

/-!
# Branches of a finite étale cover

This file compares a finite étale algebra with the holomorphic functions on a universal cover. Let
`k ⊆ ℂ`, let `B` be finite étale over `k[z, 1 / Δ]`, with variables `z` indexed by `σ`, and let
`p : Y → ℂ^σ ∖ {Δ = 0}` be the universal covering. A *branch* is a continuous map over the base from
`Y` to the complex points of `B`. A function on `Y` has *moderate growth*, or is *moderate*, if it
is holomorphic and of polynomial growth in `z`, `1 / Δ`.

Each function on the points that is moderate along the branches comes from `ℂ ⊗ B`
(`exists_eq_of_mem_moderateGrowth`). Indeed, traces (sums over the branches) lie in
`ℂ[z, 1 / Δ]` by Liouville's theorem, and the separability idempotent recovers a function from its
traces. So the indicator of the image of a branch is an idempotent. If `ℂ ⊗ B` is a domain, each
branch is therefore onto: `Y` is the universal cover of the points (`ComplexPoint.Cover`), and these
are connected (`ComplexPoint.connectedSpace`). Used in this folder,
`Lib.Complex.Variety.Irreducible`, `Lib.BDivisor.MaximumPrinciple` and
`New.Shimura.GaloisOrbit.Families.FamilyThroughPair`.

Reference: Harris, Galois groups of enumerative problems, 1979; Grothendieck, Raynaud, Revêtements
étales et groupe fondamental (SGA 1), 1971.
-/

open AlgHom MvPolynomial Set MulAction UniversalCover
open scoped TensorProduct

variable {σ : Type} {p : UniversalCover σ}

namespace UniversalCover.Branch

variable {X : Type*} [TopologicalSpace X] [T2Space X] {q : RiemannDomain X (σ → ℂ)}
  {e c : p.Branch q} {x y : p.Y}

/-- Two branches with values in a Hausdorff Riemann domain that meet at one point are equal. -/
theorem eq_of_apply_eq (meet : e y = c y) : e = c :=
  Subtype.ext <| DFunLike.ext' <| (T2Space.isSeparatedMap q).eq_of_comp_eq
    q.isLocalHomeomorph.isLocallyInjective e.1.continuous c.1.continuous (e.2.trans c.2.symm) y meet

/-- If `e x = c y` for two branches, then a deck transformation takes `x` to `y` and `e` to `c`. -/
theorem exists_smul_eq (same : e x = c y) : ∃ γ : deck p, γ • x = y ∧ γ • e = c := by
  -- The points `x` and `y` lie in one fibre of `p`, so some `γ` takes `x` to `y`.
  have fibre : p y = p x := by rw [← c.apply_eq, ← same, e.apply_eq]
  obtain ⟨γ, rfl : γ • x = y⟩ := p.exists_smul_eq fibre
  -- The branches `γ • e` and `c` meet there, since `(γ • e) (γ • x) = e x`.
  have meet : (γ • e) (γ • x) = c (γ • x) := by simpa using same
  exact ⟨γ, rfl, eq_of_apply_eq meet⟩

omit [T2Space X] in
/-- A branch that is fixed by a deck transformation is invariant under it, as a map. -/
theorem apply_smul {γ : deck p} (fixes : γ • e = e) (y : p.Y) : e (γ • y) = e y :=
  congr($(inv_smul_eq_iff.2 fixes.symm) y)

/-- **Extension by zero.** Let the moderate function `f` on `Y` depend only on the point `e y`, for
a branch `e`. The function on `X` that is `f y` at `e y` and zero outside the image of `e` is
moderate along each branch `c`. -/
theorem extend_comp_mem_moderateGrowth [Fintype σ] {f : p.Y → ℂ} (hf : f ∈ p.moderateGrowth)
    (factors : f.FactorsThrough e) (c : p.Branch q) :
    Function.extend e f 0 ∘ c ∈ p.moderateGrowth := by
  by_cases! meets : ∃ y x, e x = c y
  · -- If `c` meets `e`, it is a translate of `e`, and we get a translate of `f`.
    obtain ⟨γ, -, rfl⟩ := exists_smul_eq meets.choose_spec.choose_spec
    simpa [Function.comp_def, factors.extend_apply] using p.comp_smul_mem_moderateGrowth hf γ⁻¹
  · -- Otherwise we get zero.
    simp [Function.comp_def, Function.extend_apply', meets, ← Pi.zero_def]

end UniversalCover.Branch

namespace ComplexPoint

variable [Fintype σ] {k B : Type*} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B]
  {z : σ → B} {Δ : MvPolynomial σ k}
  (hz : Algebra.FiniteEtaleAway z Δ)

local notation "E" =>
  UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz))

variable (eq : p.discr = Δ.map (algebraMap k ℂ))
include eq

omit [Fintype σ] in
/-- The base of the universal covering is the set `Δ ≠ 0`. -/
theorem base_eq : p.base = {ξ | aeval ξ Δ ≠ 0} := by simp [UniversalCover.base, eq, aeval_def]

/-- Evaluation at a point `y` is a bijection from the branches to the complex points of `B` over
`p y`. -/
theorem bijOn_branch (y : p.Y) : BijOn (fun e : E ↦ e y) univ (hz.etale.domain ⁻¹' {p y}) :=
  p.bijOn_branch (base_eq eq ▸ isCoveringMapOn hz) y

/-- A finite étale algebra has finitely many branches. -/
theorem finite_branch : Finite E :=
  p.finite_branch (base_eq eq ▸ isCoveringMapOn hz) (finite_fiber hz)

/-- Each complex point of `B` lies in the image of some branch. -/
theorem exists_branch_apply_eq (x : ComplexPoint k B) : ∃ (e : E) (y : p.Y), e y = x :=
  p.exists_branch_apply_eq (base_eq eq ▸ isCoveringMapOn hz)
    ((base_eq eq).ge (aeval_ne_zero hz x))

/-- Along a branch each element of `B` is a moderate function. -/
theorem branch_mem_moderateGrowth (e : E) (b : B) : (e · b) ∈ p.moderateGrowth :=
  have above (y) : e y ∘ z = p y := e.apply_eq y
  have holomorphic : p.Holomorphic (e · b) :=
    (holomorphic_apply hz.etale b).comp e.1.continuous e.holomorphic
  -- At `e y` the exhaustion of the points of `B` is the exhaustion of the base at `p y`.
  have same (y) : Δ.exhaustion (e y ∘ z) = p.discr.exhaustion (p y) := by
    simp only [above, eq, exhaustion, aeval_map_algebraMap]
  ⟨holomorphic, (isPolyBounded_apply hz b).comp (by simpa only [same] using! isPolyBounded_self)⟩

include hz in
/-- A moderate function `f` on `Y` (holomorphic, of polynomial growth in `z`, `1 / Δ`) that all deck
transformations fix is the function of an element `a` of `ℂ ⊗ B`: at each complex point over `p y`
the value of `a` is `f y`. -/
theorem exists_liftEquiv_eq_of_invariant {f : p.Y → ℂ} (hf : f ∈ p.moderateGrowth)
    (invariant : ∀ (γ : deck p) y, f (γ • y) = f y) :
    ∃ a : ℂ ⊗[k] B, ∀ (x : ComplexPoint k B) y, x ∘ z = p y → liftEquiv k ℂ B ℂ x a = f y := by
  -- By Liouville's theorem `f Δ ^ N = P`. Take `a = P u ^ N` for the inverse `u` of `Δ` in `B`.
  obtain ⟨N, P, rational⟩ := p.exists_mul_pow_eq_eval hf invariant
  obtain ⟨u, inverse : aeval z Δ * u = 1⟩ := hz.isUnit.exists_right_inv
  refine ⟨aeval (1 ⊗ₜ z ·) P * 1 ⊗ₜ (u ^ N), fun x y above ↦ ?_⟩
  have unit : eval (p y) p.discr * x u = 1 := by
    simpa [eq, ← above, comp_aeval_apply] using! congr(x $inverse)
  calc _ = eval (p y) P * x u ^ N := by simp [comp_aeval_apply, ← above, Function.comp_def]
    _ = f y := by rw [← rational, mul_assoc, ← mul_pow, unit, one_pow, mul_one]

/-- **Functions of moderate growth on a finite étale cover are regular.** Let `F` be a function on
the complex points of `B` that is moderate along each branch `e` (a continuous map from `Y` to these
points, over the base). Then `F` is the function of an element `a ∈ ℂ ⊗ B`. -/
theorem exists_eq_of_mem_moderateGrowth {F : ComplexPoint k B → ℂ}
    (hF : ∀ e : E, F ∘ e ∈ p.moderateGrowth) :
    ∃ a : ℂ ⊗[k] B, ∀ x, liftEquiv k ℂ B ℂ x a = F x := by
  -- The trace `T b` of `b F` is moderate and single valued, so an element `t b` of `ℂ ⊗ B`.
  classical
  have := finite_branch hz eq
  have := Fintype.ofFinite E
  let T (b y) := ∑ c : E, c y b * F (c y)
  have moderate (b) : T b ∈ p.moderateGrowth := by
    simpa only [Finset.sum_fn] using!
      sum_mem (t := .univ) fun c _ ↦ mul_mem (branch_mem_moderateGrowth hz eq c b) (hF c)
  have invariant (b) (γ : deck p) (y) : T b (γ • y) = T b y :=
    (Fintype.sum_equiv (toPerm γ) _ _ (by simp)).symm
  choose t trace using fun b ↦ exists_liftEquiv_eq_of_invariant hz eq (moderate b) (invariant b)
  -- Take `a = ∑ b' t b`, where `∑ b' ⊗ b` is the separability idempotent.
  obtain ⟨S, diagonal⟩ := exists_sum_mul_eq_indicator_diagonal hz.etale
  refine ⟨∑ s ∈ S, 1 ⊗ₜ s.1 * t s.2, fun x ↦ ?_⟩
  -- Just one branch takes the value `x = e y` at `y`.
  obtain ⟨e, y, rfl⟩ := exists_branch_apply_eq hz eq x
  have indicator (c : E) : ∑ s ∈ S, e y s.1 * c y s.2 = if c = e then 1 else 0 := by
    rw [diagonal _ _ ((c.apply_eq y).trans (e.apply_eq y).symm)]
    simp [(bijOn_branch hz eq y).injOn.eq_iff]
  calc _ = ∑ s ∈ S, e y s.1 * T s.2 y := by simp [trace _ (e y) y (e.apply_eq y)]
    _ = ∑ c : E, (∑ s ∈ S, e y s.1 * c y s.2) * F (c y) := by
        simpa [T, Finset.sum_mul, Finset.mul_sum, mul_assoc] using Finset.sum_comm
    _ = F (e y) := by simp [indicator]

/-- If `ℂ ⊗ B` is a domain, each branch is onto. A branch is a continuous map from the universal
covering `Y` of `ℂ^σ ∖ {Δ = 0}` to the complex points of `B` that commutes with the projections to
`ℂ^σ`. -/
theorem surjective_branch [IsDomain (ℂ ⊗[k] B)] (e : E) : Function.Surjective e := by
  -- The indicator of the image of `e` extends the constant `1` by zero. So it is the function of an
  -- idempotent `a` of the domain `ℂ ⊗ B`, and this idempotent is not `0`.
  classical
  obtain ⟨a, value⟩ : ∃ a, ∀ x, liftEquiv k ℂ B ℂ x a = if x ∈ range e then 1 else 0 := by
    simpa [Function.extend_def] using exists_eq_of_mem_moderateGrowth hz eq
      (Branch.extend_comp_mem_moderateGrowth (one_mem _) fun _ _ _ ↦ rfl)
  have := hz.etale.smooth
  -- `a * a - a` vanishes at each complex point, so it is zero by the Nullstellensatz.
  have idempotent : IsIdempotentElem a := sub_eq_zero.1 <|
    IsAlgClosed.eq_zero_of_forall_algHom_eq_zero <|
      (liftEquiv k ℂ B ℂ).surjective.forall.2 (by simp +contextual [value])
  obtain rfl | rfl := IsIdempotentElem.iff_eq_zero_or_one.1 idempotent
  · simpa using value (e (Classical.arbitrary p.Y))
  · exact fun x ↦ by simpa using (value x).symm

omit eq

variable (z Δ) in
/-- A universal cover of the complex points of an algebra `B` that is finite étale over
`k[z, 1 / Δ]`. It is a universal covering `p` of the base `ℂ^σ ∖ {Δ = 0}` together with a
continuous map over the base onto these points. For the curve `y² = x` over `x ≠ 0` take
`ζ ↦ (x, y) = (e^ζ, e^(ζ/2))` on `ℂ`. -/
structure Cover extends p : UniversalCover σ where
  /-- The algebra `B` is finite étale over `k[z, 1 / Δ]`. -/
  finiteEtale : Algebra.FiniteEtaleAway z Δ
  /-- The hypersurface that is removed from the base of `p` is `Δ = 0`. -/
  discr_eq : p.discr = Δ.map (algebraMap k ℂ)
  /-- The continuous map from the covering space to the complex points of `B`, over the base. -/
  branch : p.Branch finiteEtale.etale.domain
  /-- Each complex point of `B` lies under a point of the covering space. -/
  surjective : Function.Surjective branch.1

include hz in
/-- If `B` is finite étale over `k[z, 1 / Δ]` and `ℂ ⊗ B` is a domain, then the complex points of
`B` have a universal cover. -/
theorem nonempty_cover [IsDomain (ℂ ⊗[k] B)] : Nonempty (Cover z Δ) := by
  have := hz.etale.smooth
  obtain ⟨x⟩ : Nonempty (ComplexPoint k B) := (liftEquiv k ℂ B ℂ).nonempty
  have ne : Δ.map (algebraMap k ℂ) ≠ 0 :=
    ne_zero_of_map ((aeval_map_algebraMap ..).trans_ne (aeval_ne_zero hz x))
  obtain ⟨p, eq⟩ := exists_universalCover ne
  obtain ⟨e, -⟩ := exists_branch_apply_eq hz eq x
  exact ⟨⟨p, hz, eq, e, surjective_branch hz eq e⟩⟩

namespace Cover

variable (c : Cover z Δ)

instance : CoeFun (Cover z Δ) fun c ↦ c.Y → ComplexPoint k B := ⟨(·.branch)⟩

/-- The fundamental group of the complex points of `B`: the deck transformations of `Y` over the
base that leave the map from `Y` to these points invariant. -/
noncomputable def group : Subgroup (deck c.p) := stabilizer _ c.branch

instance : c.group.FiniteIndex :=
  have := finite_branch c.finiteEtale c.discr_eq
  finite_orbit_iff.1 (toFinite _)

/-- Some number `N` of turns along any loop `γ` of the base closes up on the complex points. -/
theorem exists_pow_mem_group : ∃ N : ℕ+, ∀ γ : deck c.p, γ ^ (N : ℕ) ∈ c.group :=
  -- Take the index of the largest normal subgroup `H` of the deck group that lies in the
  -- fundamental group.
  let H := c.group.normalCore
  ⟨⟨H.index, Subgroup.FiniteIndex.index_ne_zero.pos⟩,
    fun γ ↦ c.group.normalCore_le (H.pow_index_mem γ)⟩

/-- The map to the complex points is invariant under the fundamental group. -/
@[simp] theorem apply_smul (h : c.group) (y : c.Y) : c (h • y) = c y :=
  c.branch.apply_smul h.2 y

/-- The complex points are the quotient of the cover by the fundamental group. -/
theorem isQuotientCoveringMap : IsQuotientCoveringMap c c.group where
  __ := c.branch.isLocalHomeomorph.isOpenMap.isQuotientMap c.branch.1.continuous c.surjective
  apply_eq_iff_mem_orbit {x y} := by
    refine ⟨fun same ↦ ?_, fun ⟨h, moves⟩ ↦ moves ▸ c.apply_smul h y⟩
    obtain ⟨γ, rfl, fixes⟩ := Branch.exists_smul_eq same.symm
    exact ⟨⟨γ, fixes⟩, rfl⟩
  disjoint y :=
    -- A neighbourhood disjoint from its translates under all deck transformations serves.
    have ⟨U, hU, apart⟩ := c.p.isQuotientCoveringMap.disjoint y
    ⟨U, hU, fun h meets ↦ Subtype.ext (apart h meets)⟩

/-- A function on the cover that is invariant under the fundamental group is a function on the
complex points. -/
theorem factorsThrough {V : Type*} (f : c.Y → V) (invariant : ∀ (h : c.group) y, f (h • y) = f y) :
    f.FactorsThrough c := fun _ y same ↦ by
  obtain ⟨h, rfl⟩ := c.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 same
  exact invariant h y

/-- An element of `B` is a moderate function on the cover. -/
theorem apply_mem_moderateGrowth (b : B) : (c · b) ∈ c.p.moderateGrowth :=
  branch_mem_moderateGrowth c.finiteEtale c.discr_eq c.branch b

/-- A tuple of elements of `B` is a holomorphic map on the cover. -/
theorem holomorphic_comp {ν : Type*} [Fintype ν] (f : ν → B) : c.p.Holomorphic (c · ∘ f) :=
  fun y ↦ .pi fun i ↦ (c.apply_mem_moderateGrowth (f i)).1 y

/-- Regular functions pull back to holomorphic functions on the universal cover. -/
noncomputable instance : Algebra B c.p.holomorphic :=
  ((RingHom.pi fun y ↦ (c y).toRingHom).codRestrict _ fun b ↦
    (c.apply_mem_moderateGrowth b).1).toAlgebra

@[simp] theorem algebraMap_apply (b : B) (y : c.Y) : (algebraMap B c.p.holomorphic b).1 y = c y b :=
  rfl

/-- **Invariant functions of moderate growth are regular.** A moderate function on the universal
cover that is invariant under the fundamental group of the complex points is a `ℂ`-linear
combination of pull-backs of elements of `B`. -/
theorem mem_span_of_invariant {f : c.p.holomorphic} (hf : f.1 ∈ c.p.moderateGrowth)
    (invariant : ∀ h : c.group, h • f = f) :
    f ∈ Submodule.span ℂ (range (algebraMap B c.p.holomorphic)) := by
  -- It depends only on the point under `y`, so it is the function of some `a ∈ ℂ ⊗ B`.
  have factors : f.1.FactorsThrough c :=
    c.factorsThrough _ fun h y ↦ congr($(invariant h⁻¹).1 y)
  obtain ⟨a, value⟩ := exists_eq_of_mem_moderateGrowth c.finiteEtale c.discr_eq
    (Branch.extend_comp_mem_moderateGrowth hf factors)
  -- Write `a = ∑ S b ⊗ b`. Then `f = ∑ S b • b`.
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finsupp_right a
  refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨S, Subtype.ext (funext fun y ↦ ?_)⟩
  simpa [Finsupp.sum, factors.extend_apply] using value (c y)

end Cover

include hz in
/-- **Connectedness.** If `B` is finite étale over `k[z, 1 / Δ]` and `ℂ ⊗ B` is a domain, the
complex points of `B` are connected: they are the image of the universal cover. -/
theorem connectedSpace [IsDomain (ℂ ⊗[k] B)] : ConnectedSpace (ComplexPoint k B) :=
  have ⟨c⟩ := nonempty_cover hz
  c.surjective.connectedSpace c.branch.isLocalHomeomorph.continuous

end ComplexPoint
