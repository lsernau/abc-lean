import Lib.Analysis.Calculus.Matrix
import Lib.Complex.Holomorphic.Extension
import Lib.Complex.Levi.Calculus
import Lib.Complex.RiemannDomain.Sheet

/-!
# Holomorphic functions on a Riemann domain

This file develops the calculus of analytic functions on a Riemann domain, that is, a space `X`
with a local homeomorphism `p` to a normed space `E`. Analyticity at `x` and the derivative
`p.fderiv 𝕜 f x` are defined through the sheet `p.sheet x`, the local inverse of `p` through `x`,
so the rules valid on `E` carry over.

The first part holds over `ℝ` and over `ℂ`: derivatives can be computed on any continuous section of
`p`, and on a connected domain an analytic function that is constant near one point is constant (the
identity theorem, `Analytic.eq_of_eventually_eq`). Sums, products, composites and derivatives of
holomorphic functions are holomorphic; derivatives commute. A map into `X` is holomorphic at a point
if it is continuous there with analytic projection (`IsHolomorphicAt`). The holomorphic functions
form a `ℂ`-algebra (`holomorphic`), on which each vector of `E` acts as a derivation (`derivation`).
On a connected domain of finite dimension, a bounded function that is holomorphic off the zeros of a
holomorphic `δ ≠ 0` extends across them (`exists_holomorphic_extension`). The files on
plurisubharmonic and meromorphic functions on a Riemann domain build on this one.
-/

open Filter Set Topology

namespace RiemannDomain

variable {X E F G : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {p : RiemannDomain X E} {f g : X → F} {x : X}

/-! ### Real or complex analytic functions -/

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜 G]

/-- If `f` is analytic at `s ξ`, where `s` is a continuous section of the projection near `ξ`, then
`f ∘ s` is analytic at `ξ`. -/
theorem IsSectionOn.analyticAt_comp {s : E → X} {B : Set E} {ξ : E} (hs : p.IsSectionOn s B)
    (hξ : B ∈ 𝓝 ξ) (hf : AnalyticAt 𝕜 (f ∘ p.sheet (s ξ)) (p (s ξ))) : AnalyticAt 𝕜 (f ∘ s) ξ :=
  (hs.apply_eq ξ (mem_of_mem_nhds hξ) ▸ hf).congr ((hs.eventuallyEq_sheet hξ).fun_comp f).symm

/-- The derivative can be computed on any continuous section of the projection. -/
theorem IsSectionOn.fderiv_eq {s : E → X} {B : Set E} {ξ : E} (hs : p.IsSectionOn s B)
    (hξ : B ∈ 𝓝 ξ) : p.fderiv 𝕜 f (s ξ) = _root_.fderiv 𝕜 (f ∘ s) ξ := by
  rw [fderiv, hs.apply_eq ξ (mem_of_mem_nhds hξ),
    ((hs.eventuallyEq_sheet hξ).fun_comp f).fderiv_eq]

variable (𝕜) in
/-- At all points near `x`, the derivative of `f` can be computed on the sheet through `x`. -/
theorem eventually_fderiv_eq (f : X → F) (x : X) :
    (fun ξ ↦ p.fderiv 𝕜 f (p.sheet x ξ)) =ᶠ[𝓝 (p x)] _root_.fderiv 𝕜 (f ∘ p.sheet x) :=
  (eventually_mem_nhds_iff.2 (p.sheet_source_mem_nhds x)).mono fun _ ↦
    (p.isSectionOn_sheet x).fderiv_eq

/-- The derivative of a pair of functions is the pair of their derivatives. -/
theorem fderiv_prodMk {g : X → G} (hf : AnalyticAt 𝕜 (f ∘ p.sheet x) (p x))
    (hg : AnalyticAt 𝕜 (g ∘ p.sheet x) (p x)) (w : E) :
    p.fderiv 𝕜 (fun y ↦ (f y, g y)) x w = (p.fderiv 𝕜 f x w, p.fderiv 𝕜 g x w) :=
  congr($(hf.differentiableAt.fderiv_prodMk hg.differentiableAt) w)

namespace Analytic

/-- An analytic function on a Riemann domain is continuous. -/
theorem continuous (hf : p.Analytic 𝕜 f) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ p.continuousAt_of_comp_sheet (hf x).continuousAt

/-- The composite of an analytic function with a sheet is analytic at each point of the domain of
the sheet. -/
theorem analyticAt_comp_sheet (hf : p.Analytic 𝕜 f) {ξ : E} (hξ : ξ ∈ (p.sheet x).source) :
    AnalyticAt 𝕜 (f ∘ p.sheet x) ξ :=
  (p.isSectionOn_sheet x).analyticAt_comp ((p.sheet x).open_source.mem_nhds hξ) (hf _)

variable [NormedSpace ℝ E]

/-- A real or complex analytic function with derivative zero is locally constant. -/
theorem isLocallyConstant [IsRCLikeNormedField 𝕜] (hf : p.Analytic 𝕜 f)
    (zero : ∀ y, p.fderiv 𝕜 f y = 0) : IsLocallyConstant f := by
  -- The composite of `f` with the sheet through `x` has derivative zero where it is defined.
  refine (IsLocallyConstant.iff_eventually_eq f).2 fun x ↦
    p.eventually_nhds_iff_eventually_sheet.2 ?_
  let s := p.sheet x
  have isOpen : IsOpen (s.source ∩ f ∘ s ⁻¹' {f x}) :=
    s.open_source.isOpen_inter_preimage_of_fderiv_eq_zero
      (fun _ hξ ↦ (hf.analyticAt_comp_sheet hξ).differentiableWithinAt)
      (fun _ hξ ↦ ((p.isSectionOn_sheet x).fderiv_eq (s.open_source.mem_nhds hξ)).symm.trans
        (zero _)) _
  exact mem_of_superset (isOpen.mem_nhds ⟨p.mem_sheet_source x, by simp [s]⟩) inter_subset_right

/-- The **identity theorem**: on a connected Riemann domain, an analytic function that equals `c`
near one point equals `c` everywhere. -/
theorem eq_of_eventually_eq [PreconnectedSpace X] [CompleteSpace F] (hf : p.Analytic 𝕜 f) {c : F}
    (near : ∀ᶠ y in 𝓝 x, f y = c) (y : X) : f y = c := by
  -- The points near which `f = c` form an open set `S`. It remains to see that `S` is closed.
  let S := {y | ∀ᶠ z in 𝓝 y, f z = c}
  suffices closed : IsClosed S by
    have everywhere : S = univ :=
      IsClopen.eq_univ ⟨closed, isOpen_setOfPred_eventually_nhds⟩ ⟨x, near⟩
    exact (eq_univ_iff_forall.1 everywhere y).self_of_nhds
  -- On the sheet through a limit point `w` this is the identity theorem for germs.
  refine isClosed_of_closure_subset fun w limit ↦ p.eventually_nhds_iff_eventually_sheet.2 <|
    (hf w).eventuallyEq_of_frequently_eventuallyEq analyticAt_const ?_
  have meets : ∃ᶠ ξ in 𝓝 (p w), p.sheet w ξ ∈ S := by
    rwa [mem_closure_iff_frequently, ← p.map_sheet_nhds] at limit
  exact (meets.and_eventually (p.sheet_source_mem_nhds w)).mono
    fun ξ ⟨mem, source⟩ ↦ (p.sheet w).continuousAt source mem

/-- On a connected Riemann domain, a nonzero analytic function is nonzero on a dense set. -/
theorem dense_ne_zero [PreconnectedSpace X] [CompleteSpace F] (hf : p.Analytic 𝕜 f) (ne : f ≠ 0) :
    Dense {y | f y ≠ 0} := fun _ ↦
  mem_closure_iff_frequently.2 <| not_eventually.1 fun near ↦
    ne (funext (hf.eq_of_eventually_eq near))

end Analytic

end Field

namespace Analytic

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
  [FiniteDimensional 𝕜 F] (hf : p.Analytic 𝕜 f) (L : F →ₗ[𝕜] G)
include hf

/-- The image of an analytic function under a linear map on a finite-dimensional space is
analytic. -/
theorem map : p.Analytic 𝕜 (L <| f ·) := (L.analyticAt_comp <| hf ·)

/-- A linear map on a finite-dimensional space commutes with the directional derivatives of an
analytic function. -/
theorem fderiv_map (x : X) (w : E) : p.fderiv 𝕜 (L <| f ·) x w = L (p.fderiv 𝕜 f x w) :=
  L.fderiv_comp_apply (hf x) w

end Analytic

variable [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]

/-! ### Examples -/

theorem holomorphic_const (c : F) : p.Holomorphic (fun _ ↦ c) :=
  fun _ ↦ analyticAt_const

/-- The pull-back of an analytic function on `E` by the projection is holomorphic. -/
theorem holomorphic_comp_proj {g : E → F} (hg : ∀ x, AnalyticAt ℂ g (p x)) :
    p.Holomorphic (g ∘ p) :=
  fun x ↦ (hg x).congr (p.comp_comp_sheet g x).symm

theorem holomorphic_proj : p.Holomorphic p :=
  holomorphic_comp_proj (g := id) fun _ ↦ analyticAt_id

/-- An open set as a Riemann domain: the projection is the inclusion. -/
def _root_.IsOpen.riemannDomain {B : Set E} (hB : IsOpen B) : RiemannDomain B E :=
  ⟨(↑), hB.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩

theorem _root_.IsOpen.holomorphic_iff {B : Set E} (hB : IsOpen B) {g : E → F} :
    hB.riemannDomain.Holomorphic (g ·) ↔ AnalyticOnNhd ℂ g B :=
  ⟨fun h ξ hξ ↦ (h ⟨ξ, hξ⟩).congr (hB.riemannDomain.comp_comp_sheet g _),
    fun h ↦ holomorphic_comp_proj fun ξ ↦ h ξ ξ.2⟩

/-- The derivative of the projection is the identity. -/
theorem fderiv_proj (x : X) : p.fderiv ℂ p x = .id ℂ E :=
  (p.comp_comp_sheet id x).fderiv_eq.trans fderiv_id

/-! ### Holomorphic maps to a Riemann domain -/

variable (p) in
/-- The map `β` from a complex normed space to the Riemann domain is holomorphic at `w`: it is
continuous there, and its projection to `E` is analytic. -/
structure IsHolomorphicAt (β : G → X) (w : G) : Prop where
  continuousAt : ContinuousAt β w
  analyticAt : AnalyticAt ℂ (p ∘ β) w

variable (p) in
/-- A sheet is holomorphic on its domain of definition. -/
theorem isHolomorphicAt_sheet (x : X) (ξ : E) (hξ : ξ ∈ (p.sheet x).source) :
    p.IsHolomorphicAt (p.sheet x) ξ :=
  ⟨(p.sheet x).continuousAt hξ, holomorphic_proj.analyticAt_comp_sheet hξ⟩

/-- A holomorphic map to `X` stays holomorphic after an analytic change of the parameter. -/
theorem IsHolomorphicAt.comp {β : G → X} {γ : F → G} {z : F} (hβ : p.IsHolomorphicAt β (γ z))
    (hγ : AnalyticAt ℂ γ z) : p.IsHolomorphicAt (β ∘ γ) z :=
  ⟨hβ.continuousAt.comp hγ.continuousAt, hβ.analyticAt.comp hγ⟩

/-! ### Operations on holomorphic functions -/

namespace Holomorphic

theorem comp_left {h : F → G} (hf : p.Holomorphic f) (hh : ∀ x, AnalyticAt ℂ h (f x)) :
    p.Holomorphic (fun y ↦ h (f y)) :=
  fun x ↦ AnalyticAt.comp (g := h) (f := f ∘ p.sheet x) (by simpa using hh x) (hf x)

theorem add (hf : p.Holomorphic f) (hg : p.Holomorphic g) :
    p.Holomorphic (fun y ↦ f y + g y) :=
  fun x ↦ (hf x).add (hg x)

theorem sub (hf : p.Holomorphic f) (hg : p.Holomorphic g) :
    p.Holomorphic (fun y ↦ f y - g y) :=
  fun x ↦ (hf x).sub (hg x)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → F} (hf : ∀ i ∈ s, p.Holomorphic (f i)) :
    p.Holomorphic (fun y ↦ ∑ i ∈ s, f i y) :=
  fun x ↦ s.analyticAt_fun_sum fun i hi ↦ hf i hi x

theorem mul {a b : X → ℂ} (ha : p.Holomorphic a) (hb : p.Holomorphic b) :
    p.Holomorphic (fun y ↦ a y * b y) :=
  fun x ↦ (ha x).mul (hb x)

theorem smul {a : X → ℂ} (ha : p.Holomorphic a) (hf : p.Holomorphic f) :
    p.Holomorphic (fun y ↦ a y • f y) :=
  fun x ↦ (ha x).smul (hf x)

theorem inv {a : X → ℂ} (ha : p.Holomorphic a) (h₀ : ∀ x, a x ≠ 0) :
    p.Holomorphic (fun y ↦ (a y)⁻¹) :=
  ha.comp_left fun x ↦ analyticAt_inv (h₀ x)

/-! ### Restriction to sections and along maps -/

/-- The composite of a holomorphic function with a continuous section of the projection over an open
set is analytic on that set. -/
theorem analyticOnNhd_comp_section (hf : p.Holomorphic f) {s : E → X} {B : Set E}
    (hs : p.IsSectionOn s B) (hB : IsOpen B) : AnalyticOnNhd ℂ (f ∘ s) B :=
  fun _ hξ ↦ hs.analyticAt_comp (hB.mem_nhds hξ) (hf _)

/-- If `f` is holomorphic and the map `β` is holomorphic at `w`, then `f ∘ β` is analytic at `w`. -/
theorem analyticAt_comp {β : G → X} {w : G} (hf : p.Holomorphic f) (hβ : p.IsHolomorphicAt β w) :
    AnalyticAt ℂ (f ∘ β) w :=
  ((hf (β w)).comp (f := p ∘ β) hβ.analyticAt).congr
    ((p.eventuallyEq_sheet_comp hβ.continuousAt .rfl).fun_comp f).symm

/-- If `f` is holomorphic and `β` is a holomorphic map between Riemann domains (that is, continuous
with `p ∘ β` holomorphic), then `f ∘ β` is holomorphic. -/
theorem comp {T : Type*} [TopologicalSpace T] {q : RiemannDomain T G} {β : T → X}
    (hf : p.Holomorphic f) (hβ : Continuous β) (hβ' : q.Holomorphic (p ∘ β)) :
    q.Holomorphic (f ∘ β) :=
  fun t ↦ hf.analyticAt_comp ⟨hβ.continuousAt.comp (q.continuousAt_sheet t), hβ' t⟩

/-! ### Derivatives -/

/-- The **chain rule** for a holomorphic function `f` and a map `β` that is holomorphic at `w`. -/
protected theorem fderiv_comp {β : G → X} {w : G} (hf : p.Holomorphic f)
    (hβ : p.IsHolomorphicAt β w) :
    _root_.fderiv ℂ (f ∘ β) w = p.fderiv ℂ f (β w) ∘L _root_.fderiv ℂ (p ∘ β) w :=
  ((p.eventuallyEq_sheet_comp hβ.continuousAt .rfl).fun_comp f).fderiv_eq.trans
    (_root_.fderiv_comp w (hf (β w)).differentiableAt hβ.analyticAt.differentiableAt)

/-- The chain rule along a disc `γ` through `p x`, lifted to the sheet through `x`. -/
theorem deriv_comp_sheet (hf : p.Holomorphic f) {γ : ℂ → E} (hγ : AnalyticAt ℂ γ 0)
    (centre : γ 0 = p x) :
    deriv (fun t ↦ f (p.sheet x (γ t))) 0 = p.fderiv ℂ f x (deriv γ 0) :=
  ((hf x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    hγ.differentiableAt.hasDerivAt centre.symm).deriv

/-- The derivatives of a holomorphic function are holomorphic. -/
theorem fderiv_apply [CompleteSpace F] (hf : p.Holomorphic f) (v : E) :
    p.Holomorphic (fun y ↦ p.fderiv ℂ f y v) := fun x ↦
  ((hf x).fderiv_apply v).congr ((p.eventually_fderiv_eq ℂ f x).symm.fun_comp (· v))

/-- The derivatives of a holomorphic function in two directions commute. -/
protected theorem fderiv_fderiv_comm [CompleteSpace F] (hf : p.Holomorphic f)
    (v w : E) : p.fderiv ℂ (fun y ↦ p.fderiv ℂ f y w) x v =
      p.fderiv ℂ (fun y ↦ p.fderiv ℂ f y v) x w := by
  have second (v w) : p.fderiv ℂ (p.fderiv ℂ f · w) x v =
      _root_.fderiv ℂ (_root_.fderiv ℂ (f ∘ p.sheet x)) (p x) v w := by
    have near : (p.fderiv ℂ f · w) ∘ p.sheet x =ᶠ[𝓝 (p x)] (_root_.fderiv ℂ (f ∘ p.sheet x) · w) :=
      (p.eventually_fderiv_eq ℂ f x).fun_comp (· w)
    rw [fderiv, near.fderiv_eq]
    simp [fderiv_clm_apply (hf x).fderiv.differentiableAt]
  rw [second, second, (hf x).contDiffAt.isSymmSndFDerivAt_of_omega.eq]

end Holomorphic

/-! ### Domains over the line -/

/-- A Riemann domain over `ℂ ^ Unit`, read as one over `ℂ`. -/
def overLine (p : RiemannDomain X (Unit → ℂ)) : RiemannDomain X ℂ :=
  ⟨(p · ()), (Homeomorph.funUnique Unit ℂ).isLocalHomeomorph.comp p.isLocalHomeomorph⟩

theorem holomorphic_overLine_iff {p : RiemannDomain X (Unit → ℂ)} :
    p.overLine.Holomorphic f ↔ p.Holomorphic f :=
  ⟨(·.comp continuous_id <| p.holomorphic_proj.map (.proj ())),
    (·.comp continuous_id fun x ↦ .pi fun _ ↦ p.overLine.holomorphic_proj x)⟩

/-! ### Removable singularities -/

/-- **Riemann's extension theorem** on a connected Riemann domain of finite dimension. Let `δ ≠ 0`
be holomorphic. If outside its zeros `f` is holomorphic and `‖f‖ ≤ B`, where `B` is continuous on
the whole domain, then `f` agrees there with a holomorphic map that has the same bound. -/
theorem exists_holomorphic_extension [PreconnectedSpace X] [FiniteDimensional ℂ E] [CompleteSpace F]
    {δ : X → ℂ} (hδ : p.Holomorphic δ) (nonzero : δ ≠ 0)
    (hf : ∀ y, δ y ≠ 0 → AnalyticAt ℂ (f ∘ p.sheet y) (p y))
    {B : X → ℝ} (hB : Continuous B) (bound : ∀ y, δ y ≠ 0 → ‖f y‖ ≤ B y) :
    ∃ g, p.Holomorphic g ∧ (∀ y, δ y ≠ 0 → g y = f y) ∧ ∀ y, ‖g y‖ ≤ B y := by
  -- Let `g` be the extension of `f` by limits from the dense set `A` where `δ ≠ 0`.
  let A := {y | δ y ≠ 0}
  have dense : Dense A := hδ.dense_ne_zero nonzero
  let g := extendFrom A f
  have extend : ∀ y ∈ A, g y = f y := extendFrom_extends
    fun y ne ↦ (p.continuousAt_of_comp_sheet (hf y ne).continuousAt).continuousWithinAt
  suffices hg : p.Holomorphic g from ⟨g, hg, extend, dense.induction
    (fun y ne ↦ (congrArg norm (extend y ne)).trans_le (bound y ne))
    (isClosed_le hg.continuous.norm hB)⟩
  -- On the sheet `s` through `x` the theorem on the base gives an analytic extension `h`.
  intro x
  let s := p.sheet x
  have often : ∃ᶠ ξ in 𝓝 (p x), δ (s ξ) ≠ 0 := by
    simpa [mem_closure_iff_frequently, ← p.map_sheet_nhds] using! dense x
  have bounded : ∀ᶠ ξ in 𝓝 (p x), δ (s ξ) ≠ 0 → AnalyticAt ℂ (f ∘ s) ξ ∧ ‖f (s ξ)‖ ≤ B x + 1 := by
    filter_upwards [eventually_mem_nhds_iff.2 (p.sheet_source_mem_nhds x),
      p.eventually_nhds_iff_eventually_sheet.1 ((hB.tendsto x).eventually_le_const (lt_add_one _))]
      with ξ near le ne
    exact ⟨(p.isSectionOn_sheet x).analyticAt_comp near (hf _ ne), (bound _ ne).trans le⟩
  obtain ⟨h, hh, eq⟩ := SeveralVariables.exists_analyticAt_extension_of_norm_le (hδ x) often bounded
  -- The sheet is a homeomorphism, so it preserves limits, and these are the values of `h`.
  refine hh.congr ?_
  filter_upwards [p.sheet_source_mem_nhds x, hh.eventually_continuousAt, eq.eventually_nhds]
    with ξ hξ limit eq
  refine (extendFrom_eq (dense _) ?_).symm
  rw [← s.map_nhdsWithin_preimage_eq hξ, tendsto_map'_iff]
  exact limit.continuousWithinAt.tendsto.congr' (eventually_nhdsWithin_iff.2 eq)

/-! ### The algebra of holomorphic functions -/

variable (p) in
/-- The `ℂ`-algebra of complex-valued functions that are holomorphic on the whole Riemann domain. -/
def holomorphic : Subalgebra ℂ (X → ℂ) where
  carrier := {f | p.Holomorphic f}
  mul_mem' := Holomorphic.mul
  add_mem' := Holomorphic.add
  algebraMap_mem' := holomorphic_const

variable (p) in
/-- Differentiation in the direction `v`, in the coordinates given by the projection, as a
derivation of the algebra of holomorphic functions. -/
noncomputable def derivation (v : E) : Derivation ℂ p.holomorphic p.holomorphic :=
  .mk'
    { toFun f := ⟨(p.fderiv ℂ f.1 · v), f.2.fderiv_apply v⟩
      map_add' f g := Subtype.ext <| funext fun x ↦
        congr($(fderiv_add (f.2 x).differentiableAt (g.2 x).differentiableAt) v)
      map_smul' c f := Subtype.ext <| funext fun x ↦
        congr($(fderiv_const_smul (f.2 x).differentiableAt c) v) }
    fun f g ↦ Subtype.ext <| funext fun x ↦ by
      simpa using! congr($(fderiv_mul (f.2 x).differentiableAt
        (g.2 x).differentiableAt) v)

end RiemannDomain
