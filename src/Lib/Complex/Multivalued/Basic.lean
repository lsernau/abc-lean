import Lib.Analysis.PolyBounded
import Lib.Complex.Holomorphic.Extension
import Lib.Complex.Holomorphic.ZeroSet
import Lib.Complex.RiemannDomain.Plurisubharmonic
import Lib.Polynomial.Norm.Exhaustion
import Lib.Polynomial.Norm.Growth
import Lib.Topology.PrincipalCovering
import Lib.Topology.UniversalCover

/-!
# Multivalued functions off a hypersurface

This file sets up multivalued holomorphic functions of polynomial growth on the complement of a
hypersurface, as functions on its universal covering. Let `Δ` be a nonzero polynomial in finitely
many variables, indexed by `σ`, and `p : Y → ℂ^σ ∖ {Δ = 0}` a universal covering (`UniversalCover`,
with the space `p.Y`; one exists by `MvPolynomial.exists_universalCover`). The group `deck p` of
deck transformations acts simply transitively on the fibres (`isQuotientCoveringMap`). A subgroup
`H` of finite index stands for the finite cover `Y / H`, and a function on that cover is an
`H`-invariant function on `Y`.

The functions of moderate growth form an algebra on which `deck p` acts, and a power of `Δ` clears
their poles (`MvPolynomial.exists_isPolyBounded_mul_pow`). A holomorphic map from a convex open set
to the base lifts to `Y` (`exists_lift`). The other files of this folder build on this one.

## Glossary

* monodromy group: the group `deck p`.
* branch (`Branch`): a continuous map from `Y` to another space over the base, such as `± √z`.
* translate (`translate`): the function `y ↦ f (γ⁻¹ y)`, for `γ` representing a coset of `H`.
* exhaustion (`MvPolynomial.exhaustion`): `2 + ‖ξ‖ + 1 / |Δ(ξ)|`, large near infinity and near
  `Δ = 0`.
* of moderate growth, or moderate (`moderateGrowth`): holomorphic on `Y` and bounded by a power of
  the exhaustion.
-/

open MvPolynomial Set Filter Topology MulAction

/-- A universal covering of the complement of the hypersurface `discr = 0` in `ℂ^σ`: a simply
connected space with its projection. An example is `exp : ℂ → ℂ ∖ {0}`, on which `log z` and `√z`
are functions. -/
structure UniversalCover (σ : Type) extends TopCat.{0}, RiemannDomain carrier (σ → ℂ) where
  /-- The polynomial `Δ` whose zero set is removed from `ℂ^σ`. -/
  discr : MvPolynomial σ ℂ
  /-- The projection maps onto the complement of the hypersurface. -/
  range_eq : range toFun = {ξ | eval ξ discr ≠ 0}
  isCoveringMapOn : IsCoveringMapOn toFun {ξ | eval ξ discr ≠ 0}
  [simplyConnectedSpace : SimplyConnectedSpace carrier]

attribute [instance] UniversalCover.simplyConnectedSpace

/-- For a nonzero polynomial `Δ`, the complement of `Δ = 0` in `ℂ^σ` has a universal covering. -/
theorem MvPolynomial.exists_universalCover {σ : Type} [Fintype σ] {Δ : MvPolynomial σ ℂ}
    (ne : Δ ≠ 0) : ∃ p : UniversalCover σ, p.discr = Δ := by
  -- The complement is open and connected.
  have connected : IsConnected {ξ | eval ξ Δ ≠ 0} :=
    ⟨(dense_eval_ne_zero ne).nonempty, Δ.isPreconnected_eval_ne_zero⟩
  obtain ⟨Y, _, c, _, -, isCoveringMapOn, range_eq⟩ :=
    Δ.isOpen_eval_ne_zero.exists_simplyConnectedSpace_isCoveringMapOn (σ → ℂ) connected
  let p : UniversalCover σ :=
    { toTopCat := .of Y
      toFun := c
      isLocalHomeomorph := isCoveringMapOn.isLocalHomeomorph fun y ↦ range_eq.le ⟨y, rfl⟩
      discr := Δ
      range_eq
      isCoveringMapOn }
  exact ⟨p, rfl⟩

namespace UniversalCover

variable {σ : Type} {X V : Type*} (p : UniversalCover σ)

/-- The covering space, written `Y` in the comments. -/
abbrev Y : Type := p.carrier

instance : LocallyPathConnectedSpace p.Y := p.locallyPathConnectedSpace

instance [Finite σ] : LocallyCompactSpace p.Y := p.locallyCompactSpace

instance : CoeFun (UniversalCover σ) fun p ↦ p.Y → σ → ℂ := ⟨fun p ↦ p.toFun⟩

/-! ### The base and the monodromy group -/

/-- The base `ℂ^σ ∖ {Δ = 0}` of the covering. -/
abbrev base : Set (σ → ℂ) := {ξ | eval ξ p.discr ≠ 0}

/-- The polynomial `Δ` does not vanish at the projection of a point. -/
theorem eval_discr_ne_zero (y : p.Y) : eval (p y) p.discr ≠ 0 := p.range_eq.le ⟨y, rfl⟩

/-- The projection is a covering of the base. -/
theorem isCoveringMap : IsCoveringMap (codRestrict p p.base p.eval_discr_ne_zero) :=
  have all : univ = p ⁻¹' p.base := (eq_univ_of_forall p.eval_discr_ne_zero).symm
  p.isCoveringMapOn.isCoveringMap_restrictPreimage.comp_homeomorph
    ((Homeomorph.Set.univ p.Y).symm.trans (.setCongr all))

/-- The universal covering is a Hausdorff space. -/
instance : T2Space p.Y := p.isCoveringMap.isSeparatedMap.t2Space p.isCoveringMap.continuous

/-- The polynomial `Δ` is not zero, as `Y` is not empty. -/
theorem discr_ne_zero : p.discr ≠ 0 :=
  ne_zero_of_map (p.eval_discr_ne_zero (Classical.arbitrary p.Y))

@[simp] theorem apply_smul (γ : deck p) (y : p.Y) : p (γ • y) = p y := deck.proj_smul γ y

variable [TopologicalSpace X] {q : X → σ → ℂ}

variable (q) in
/-- The branches of the multivalued map `q⁻¹`: the continuous maps `e : Y → X` with `q ∘ e = p`. For
`q z = z ^ 2` the branches are `± √z`. -/
abbrev Branch := {e : C(p.Y, X) // q ∘ e = p}

instance : CoeFun (p.Branch q) fun _ ↦ p.Y → X := ⟨(·.1)⟩

/-- A branch `e` of `q⁻¹` is a map over the base: `q ∘ e = p`. -/
theorem Branch.apply_eq {p : UniversalCover σ} (e : p.Branch q) (y : p.Y) : q (e y) = p y :=
  congrFun e.2 y

/-- A branch with values in a Riemann domain is a local homeomorphism. -/
theorem Branch.isLocalHomeomorph {p : UniversalCover σ} {q : RiemannDomain X (σ → ℂ)}
    (e : p.Branch q) : IsLocalHomeomorph e :=
  .of_comp (e.2.symm.subst p.isLocalHomeomorph) q.isLocalHomeomorph e.1.continuous

/-- A branch with values in a Riemann domain takes sheets to sheets. -/
theorem Branch.comp_sheet {p : UniversalCover σ} {q : RiemannDomain X (σ → ℂ)} (e : p.Branch q)
    (y : p.Y) : e ∘ p.sheet y =ᶠ[𝓝 (p y)] q.sheet (e y) := by
  have continuous := e.1.continuous.continuousAt.comp (p.continuousAt_sheet y)
  simpa using! q.eventuallyEq_sheet_comp continuous
    ((p.eventually_apply_sheet y).mono fun _ ↦ (e.apply_eq _).trans)

/-- The monodromy group acts on the branches by `(γ • e) y = e (γ⁻¹ • y)`. -/
instance : MulAction (deck p) (p.Branch q) where
  smul γ e := ⟨e.1.comp γ⁻¹.1, congr($(e.2) ∘ _).trans γ⁻¹.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_branch_apply (γ : deck p) (e : p.Branch q) (y : p.Y) :
    (γ • e) y = e (γ⁻¹ • y) := rfl

instance (H : Subgroup (deck p)) : ContinuousConstSMul H p.Y := ⟨fun h ↦ continuous_const_smul h.1⟩

/-- Let `q` be a covering over the base. Exactly one branch takes a given point `y` to a given point
of the fibre of `q` over `p y`. -/
theorem bijOn_branch (hq : IsCoveringMapOn q p.base) (y : p.Y) :
    BijOn (fun e : p.Branch q ↦ e y) univ (q ⁻¹' {p y}) := by
  have lift {x} (hx : q x = p y) : ∃! e : C(p.Y, X), e y = x ∧ q ∘ e = p :=
    hq.existsUnique_continuousMap_lifts ⟨_, p.continuous⟩ hx p.eval_discr_ne_zero
  refine ⟨fun e _ ↦ congrFun e.2 y, fun e _ e' _ eq ↦ ?_, fun x hx ↦ ?_⟩
  · exact Subtype.ext ((lift (congrFun e'.2 y)).unique ⟨eq, e.2⟩ ⟨rfl, e'.2⟩)
  · obtain ⟨e, through, above⟩ := (lift hx).exists
    exact ⟨⟨e, above⟩, trivial, through⟩

/-- A covering over the base with finite fibres has finitely many branches. -/
theorem finite_branch (hq : IsCoveringMapOn q p.base) (finite : ∀ ξ, (q ⁻¹' {ξ}).Finite) :
    Finite (p.Branch q) :=
  finite_univ_iff.1 ((p.bijOn_branch hq (Classical.arbitrary _)).finite_iff_finite.2 (finite _))

/-- Let `q` be a covering over the base. Each point over the base lies in the image of a branch. -/
theorem exists_branch_apply_eq (hq : IsCoveringMapOn q p.base) {x : X} (hx : q x ∈ p.base) :
    ∃ (e : p.Branch q) (y : p.Y), e y = x := by
  obtain ⟨y, above⟩ := p.range_eq.ge hx
  obtain ⟨e, -, through⟩ := (p.bijOn_branch hq y).surjOn above.symm
  exact ⟨e, y, through⟩

/-- A continuous map over the base that fixes a point is the identity. -/
theorem eq_id_of_apply_eq {g : p.Y → p.Y} (hg : Continuous g) (above : ∀ y, p (g y) = p y) {x}
    (fixed : g x = x) : g = id :=
  p.isCoveringMap.eq_of_comp_eq hg continuous_id (funext fun y ↦ Subtype.ext (above y)) x fixed

/-- Two points of one fibre differ by a deck transformation. -/
theorem exists_smul_eq {x y : p.Y} (eq : p y = p x) : ∃ γ : deck p, γ • x = y := by
  -- A branch `e` of `p` takes `x` to `y`, and `e'` takes `y` back. Both composites are lifts of `p`
  -- that fix a point, so they are the identity.
  obtain ⟨e, -, rfl : e x = y⟩ := (p.bijOn_branch p.isCoveringMapOn x).surjOn eq
  obtain ⟨e', -, back : e' (e x) = x⟩ := (p.bijOn_branch p.isCoveringMapOn _).surjOn eq.symm
  have inverse (e e' : p.Branch p) {x} (back : e' (e x) = x) : Function.LeftInverse e' e :=
    congrFun <| p.eq_id_of_apply_eq (e'.1.comp e.1).continuous (by simp [Branch.apply_eq]) back
  let γ : p.Y ≃ₜ p.Y :=
    { toFun := e, invFun := e', left_inv := inverse e e' back,
      right_inv := inverse e' e (x := e x) (by rw [back]) }
  exact ⟨⟨γ, e.2⟩, rfl⟩

/-- The monodromy group acts freely. -/
instance : IsCancelSMul (deck p) p.Y := isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ _ fixed ↦
  Subtype.ext <| DFunLike.ext' <| p.eq_id_of_apply_eq γ.1.continuous (p.apply_smul γ) fixed

/-- The projection to the base is the quotient by the monodromy group, which acts freely and
properly discontinuously. -/
theorem isQuotientCoveringMap :
    IsQuotientCoveringMap (codRestrict p p.base p.eval_discr_ne_zero) (deck p) :=
  have fibre {x y} : p y = p x ↔ y ∈ orbit (deck p) x :=
    ⟨p.exists_smul_eq, fun ⟨γ, moves⟩ ↦ moves ▸ p.apply_smul γ x⟩
  (isQuotientCoveringMap_iff_isCoveringMap_and ..).2 ⟨p.isCoveringMap,
    (surjective_codRestrict _).2 p.range_eq, inferInstance, inferInstance,
    Subtype.ext_iff.trans fibre⟩

/-- **Functoriality.** A continuous map `g : ℂ^τ → ℂ^σ` that sends the base of `c` into that of `p`
lifts to a map `j` of the universal coverings that takes a given `x` to a given `y` over `g (c x)`,
and `j` is equivariant for a homomorphism `ρ` of the monodromy groups. -/
theorem exists_map {τ : Type} (c : UniversalCover τ)
    {g : (τ → ℂ) → σ → ℂ} (hg : Continuous g) (mem : ∀ x, g (c x) ∈ p.base) {x y}
    (above : p y = g (c x)) : ∃ (j : C(c.Y, p.Y)) (ρ : deck c →* deck p), j x = y ∧
      (∀ x, p (j x) = g (c x)) ∧ ∀ γ x, j (γ • x) = ρ γ • j x := by
  let g' : C(c.Y, p.base) := ⟨_, (hg.comp c.continuous).subtype_mk mem⟩
  obtain ⟨j, ρ, start, lifts, moves⟩ := p.isQuotientCoveringMap.exists_equivariant_lift
    (H := deck c) g' (by simp [g']) (Subtype.ext above)
  exact ⟨j, ρ, start, fun x ↦ congr(($lifts x).1), moves⟩

section Translate

variable {p} {H : Subgroup (deck p)} {f : p.Y → V}

/-- The translate `y ↦ f (γ⁻¹ y)` of a function by a representative `γ` of a coset of `H`. For an
`H`-invariant function it does not depend on `γ`, and the values at `y` of the translates are the
values of `f` on the fibre of `Y / H` over `p y`, like the conjugates of an algebraic function. -/
noncomputable def translate (f : p.Y → V) (c : deck p ⧸ H) (y : p.Y) : V := f (c.out⁻¹ • y)

variable (invariant : ∀ (h : H) y, f (h • y) = f y)
include invariant

/-- The translate of an `H`-invariant function by the coset of `γ` is `y ↦ f (γ⁻¹ y)`. -/
theorem translate_mk (γ : deck p) (y : p.Y) : translate f (γ : deck p ⧸ H) y = f (γ⁻¹ • y) := by
  obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul H γ
  simpa only [translate, eq, mul_inv_rev, mul_smul] using! invariant h⁻¹ _

/-- The monodromy group permutes the translates of an invariant function. -/
theorem translate_smul (γ : deck p) (c : deck p ⧸ H) (y : p.Y) :
    translate f (γ • c) (γ • y) = translate f c y := by
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective c
  simp [translate_mk invariant, mul_smul, -QuotientGroup.mk_mul]

end Translate

/-- Let `w` be continuous and invariant under a subgroup `H` of finite index. Its largest
value on the fibre through `y` is `translate w c y = w (γ⁻¹ y)`, for `γ` in some coset `c` of `H`,
and every larger `M` bounds `w` on the whole part of the cover above a neighbourhood of `p y`. -/
theorem exists_eventually_lt_of_invariant {w : p.Y → ℝ} (hw : Continuous w) {H : Subgroup (deck p)}
    [H.FiniteIndex] (invariant : ∀ (h : H) y, w (h • y) = w y) (y : p.Y) :
    ∃ c : deck p ⧸ H, ∀ M, translate w c y < M → ∀ᶠ x in comap p (𝓝 (p y)), w x < M := by
  -- The finitely many translates are below `M` near `y`.
  obtain ⟨c, largest⟩ := Finite.exists_max (translate (H := H) w · y)
  refine ⟨c, fun M lt ↦ ?_⟩
  have near : ∀ᶠ z in 𝓝 y, ∀ c : deck p ⧸ H, translate w c z < M := eventually_all.2 fun c ↦
    ((hw.comp (continuous_const_smul _)).tendsto y).eventually_lt_const ((largest c).trans_lt lt)
  -- A value of `w` above a point near `p y` is the value of a translate near `y`.
  filter_upwards [preimage_mem_comap (p.isOpenMap.image_mem_nhds near)] with z ⟨z', lt, eq⟩
  obtain ⟨γ, rfl⟩ := p.exists_smul_eq eq.symm
  simpa [translate_mk invariant] using lt ↑γ⁻¹

variable [Fintype σ]

/-- A branch `e` of `q⁻¹` is a holomorphic map: its coordinates `q ∘ e` are holomorphic. -/
theorem Branch.holomorphic {p : UniversalCover σ} (e : p.Branch q) : p.Holomorphic (q ∘ e) :=
  e.2.symm.subst p.holomorphic_proj

/-- A function on a Riemann domain has the same derivatives as its pull-back along a branch. -/
theorem Branch.fderiv_comp {p : UniversalCover σ} {q : RiemannDomain X (σ → ℂ)}
    (e : p.Branch q) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : X → F) (y v) :
    p.fderiv ℂ (fun y ↦ f (e y)) y v = q.fderiv ℂ f (e y) v := by
  have same : fderiv ℂ (f ∘ e ∘ p.sheet y) (p y) = fderiv ℂ (f ∘ q.sheet (e y)) (p y) :=
    ((e.comp_sheet y).fun_comp f).fderiv_eq
  simpa only [RiemannDomain.fderiv, e.apply_eq] using! congr($same v)

/-- The translate of a holomorphic function is holomorphic. -/
theorem holomorphic_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : p.Y → F}
    (hf : p.Holomorphic f) (γ : deck p) : p.Holomorphic (fun y ↦ f (γ • y)) :=
  hf.comp (by fun_prop) (by simpa [Function.comp_def] using p.holomorphic_proj)

/-- The monodromy group acts on the holomorphic functions by `(γ • f) y = f (γ⁻¹ • y)`. -/
noncomputable instance : MulSemiringAction (deck p) p.holomorphic where
  smul γ f := ⟨_, p.holomorphic_comp_smul f.2 γ⁻¹⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- A polynomial in the coordinates of the base is a holomorphic function on a Riemann domain. -/
theorem _root_.RiemannDomain.holomorphic_aeval {k : Type*} [CommRing k] [Algebra k ℂ]
    (q : RiemannDomain X (σ → ℂ)) (P : MvPolynomial σ k) : q.Holomorphic (fun x ↦ aeval (q x) P) :=
  RiemannDomain.holomorphic_comp_proj fun _ ↦
    .aeval_mvPolynomial (analyticAt_pi_iff.1 analyticAt_id) P

variable {p} in
/-- A holomorphic map `g` from a convex open set to the base has a holomorphic lift to the cover
that takes `z` to any prescribed point above `g z`. -/
theorem exists_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} {g : E → σ → ℂ}
    (hs : IsOpen s) (convex : Convex ℝ s) (hg : AnalyticOnNhd ℂ g s) (maps : MapsTo g s p.base)
    {z : E} (hz : z ∈ s) {x : p.Y} (hx : p x = g z) :
    ∃ β, (∀ w ∈ s, p.IsHolomorphicAt β w) ∧ EqOn (p ∘ β) g s ∧ β z = x := by
  obtain ⟨β, continuousOn, lifts, through⟩ :=
    p.isCoveringMapOn.exists_continuousOn_lift convex hg.continuousOn maps hz hx
  have analytic : AnalyticOnNhd ℂ (p ∘ β) s := hg.congr hs (EqOn.symm lifts)
  exact ⟨β, fun w hw ↦ ⟨continuousOn.continuousAt (hs.mem_nhds hw), analytic w hw⟩, lifts, through⟩

/-! ### Functions of moderate growth -/

/-- The points of the base, the complement of `Δ = 0`, at which the exhaustion `2 + ‖ξ‖ + |Δ(ξ)|⁻¹`
is at most `2 ^ T`: they are bounded and keep away from the hypersurface. -/
def sublevelSet (T : ℕ) : Set (σ → ℂ) := {ξ ∈ p.base | p.discr.exhaustion ξ ≤ 2 ^ T}

/-- The algebra of holomorphic functions on a Riemann domain that are `O((1 + ‖w‖) ^ N)` for some
`N`, for a given real or vector function `w`. It allows moderate growth on any cover of the base. -/
def _root_.RiemannDomain.moderateGrowth {σ W : Type*} [Fintype σ] [SeminormedAddCommGroup W]
    (p : RiemannDomain X (σ → ℂ)) (w : X → W) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | p.Holomorphic f ∧ IsPolyBounded ⊤ f w}
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  algebraMap_mem' c := ⟨RiemannDomain.holomorphic_const c, isPolyBounded_const c⟩

/-- The algebra of functions of *moderate growth* (*moderate* functions, for short): the holomorphic
functions on `Y` that are bounded by a power of the exhaustion `2 + ‖ξ‖ + |Δ(ξ)|⁻¹` at `ξ = p y`.
Examples are the polynomials in `ξ` and `1 / Δ(ξ)`, and the holomorphic functions integral over
them. -/
noncomputable def moderateGrowth :
    Subalgebra ℂ (p.Y → ℂ) := p.toRiemannDomain.moderateGrowth fun x ↦ p.discr.exhaustion (p x)

/-- A polynomial in the coordinates of the base has moderate growth. -/
theorem eval_mem_moderateGrowth (P : MvPolynomial σ ℂ) :
    (fun x ↦ eval (p x) P) ∈ p.moderateGrowth :=
  ⟨p.holomorphic_aeval P, (p.discr.isPolyBounded_exhaustion p).aeval_mvPolynomial P⟩

/-- A translate of a function of moderate growth has moderate growth. -/
theorem comp_smul_mem_moderateGrowth {f : p.Y → ℂ} (hf : f ∈ p.moderateGrowth) (γ : deck p) :
    (fun y ↦ f (γ • y)) ∈ p.moderateGrowth :=
  ⟨p.holomorphic_comp_smul hf.1 γ, hf.2.comp (by simpa using isPolyBounded_self)⟩

end UniversalCover

