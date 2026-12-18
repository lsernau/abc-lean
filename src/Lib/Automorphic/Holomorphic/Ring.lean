import Lib.Automorphic.Form
import Lib.Complex.RiemannDomain.Ring
import Lib.Complex.Holomorphic.VanishingConditions

/-!
# The ring of holomorphic functions on a hermitian domain

This file makes the holomorphic functions on a hermitian symmetric domain into a ring with
derivations, so that commutative and differential algebra apply to them. The domain lies in the real
Lie algebra `Fin n → ℝ`. A chart is a Harish-Chandra embedding of it in `ℂ ^ N`, `N = D.dim`. It
makes the domain a Riemann domain, that is, a space with a local homeomorphism to `ℂ ^ N`. All
charts give the same ring `D.holomorphic` of holomorphic functions (`Chart.holomorphic_eq`).

So the partial derivatives of any chart are commuting derivations of this ring (`Chart.derivation`,
`Chart.isCommuting_derivation`). Automorphic forms are defined as functions on the whole Lie
algebra; `toHolomorphic` restricts such a function to the domain, and each element of the ring is
such a restriction (`exists_isHolomorphic_apply_eq`). In the ring the forms of one weight make the
space `formSpace`. `Holomorphic.Slash` lets automorphisms act on the ring.
-/

open Matrix Filter Topology

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {f : (Fin n → ℝ) → ℂ} {y : Fin n → ℝ}

namespace Chart

variable (c : D.Chart)

/-- The domain as a Riemann domain over `ℂ ^ N`, with the coordinates of a chart as the local
homeomorphism. -/
def riemannDomain : RiemannDomain D.domain (Fin D.dim → ℂ) :=
  ⟨fun y => c.coord y, c.isOpenEmbedding_coord.isLocalHomeomorph⟩

/-- Near the coordinates of `y`, the local inverse of the projection of the Riemann domain that
passes through `y` agrees with the inverse of the chart. -/
theorem sheet_eventuallyEq (y : D.domain) :
    Subtype.val ∘ c.riemannDomain.sheet y =ᶠ[𝓝 (c.coord y)] c.point := by
  filter_upwards [c.riemannDomain.eventually_apply_sheet y] with v coord_eq
  exact (c.point_coord (Subtype.prop _)).symm.trans (congrArg _ coord_eq)

/-- The restriction of `f` to the domain is holomorphic on the Riemann domain of a chart if and only
if `f` is holomorphic. -/
theorem restrict_mem_holomorphic_iff :
    D.restrict f ∈ c.riemannDomain.holomorphic ↔ D.IsHolomorphic f := by
  -- Both sides say that `f` is analytic in the chart at the coordinates of each point.
  have sheet (y : D.domain) : AnalyticAt ℂ (D.restrict f ∘ c.riemannDomain.sheet y) (c.coord y) ↔
      AnalyticAt ℂ (f ∘ c.point) (c.coord y) :=
    analyticAt_congr ((c.sheet_eventuallyEq y).fun_comp f)
  rw [IsHolomorphic, c.isHolomorphic_iff]
  refine ⟨fun hf v hv => ?_, fun hf y => (sheet y).2 (hf _ (c.coord_mem y.2))⟩
  simpa only [c.coord_point hv] using (sheet ⟨_, c.point_mem hv⟩).1 (hf _)

end Chart

/-! ### The ring -/

/-- Each function on the domain extends to the real Lie algebra. -/
theorem restrict_surjective : Function.Surjective D.restrict :=
  Subtype.val_injective.surjective_comp_right

variable (D) in
/-- The domain as a Riemann domain, by the coordinates of `fixedChart`. -/
def riemannDomain : RiemannDomain D.domain (Fin D.dim → ℂ) := D.fixedChart.riemannDomain

/-- The `ℂ`-algebra of holomorphic functions on the domain, as a subalgebra of all functions on
it. -/
abbrev holomorphic : Subalgebra ℂ (D.domain → ℂ) := D.riemannDomain.holomorphic

/-- The restriction of `f` to the domain lies in the ring of holomorphic functions if and only if
`f` is holomorphic. -/
theorem restrict_mem_holomorphic : D.restrict f ∈ D.holomorphic ↔ D.IsHolomorphic f :=
  D.fixedChart.restrict_mem_holomorphic_iff

variable (D) in
open scoped Classical in
/-- The restriction of a function to the domain, as an element of the ring of holomorphic functions.
It is defined to be zero if the function is not holomorphic. -/
def toHolomorphic (f : (Fin n → ℝ) → ℂ) : D.holomorphic :=
  if hf : D.restrict f ∈ D.holomorphic then ⟨_, hf⟩ else 0

/-- Evaluation at a point of the domain, as a homomorphism from the holomorphic functions to `ℂ`. -/
abbrev evalAtPoint (y : D.domain) : D.holomorphic →ₐ[ℂ] ℂ := D.holomorphic.eval y

/-- If `f` agrees on the domain with an element `F` of the ring, then `toHolomorphic f` is `F`. -/
theorem toHolomorphic_eq_of_forall_apply_eq {F : D.holomorphic} (eq : ∀ y : D.domain, F.1 y = f y) :
    D.toHolomorphic f = F := by
  obtain ⟨F, hF⟩ := F
  obtain rfl : F = D.restrict f := funext eq
  exact dite_eq_left hF

/-- For holomorphic `f`, the element `toHolomorphic f` is the restriction of `f` to the domain. -/
theorem val_toHolomorphic (hf : D.IsHolomorphic f) : (D.toHolomorphic f).1 = D.restrict f :=
  congrArg Subtype.val (dite_eq_left (restrict_mem_holomorphic.2 hf))

/-- For holomorphic `f`, the element `toHolomorphic f` has the same values as `f` on the domain. -/
theorem toHolomorphic_apply (hf : D.IsHolomorphic f) (y : D.domain) :
    (D.toHolomorphic f).1 y = f y :=
  congrFun (val_toHolomorphic hf) y

/-- Each element `F` of the ring has the values of a function `f` on the Lie algebra that is
holomorphic on the domain. -/
theorem exists_isHolomorphic_apply_eq (F : D.holomorphic) :
    ∃ f, D.IsHolomorphic f ∧ ∀ y : D.domain, F.1 y = f y :=
  have ⟨f, eq⟩ := restrict_surjective F.1
  ⟨f, restrict_mem_holomorphic.1 (eq ▸ F.2), congrFun eq.symm⟩

/-! ### Forms in the ring -/

variable {Γ : Subgroup D.aut} {w : ℕ} {κ : Type} {θ : (Fin n → ℝ) → κ → ℂ}

variable (D Γ w) in
/-- The forms of weight `w` as elements of the ring of holomorphic functions on the domain.
Dimensions of spaces of forms refer to this space, since in `automorphicForms` the values off the
domain are arbitrary. -/
def formSpace : Submodule ℂ D.holomorphic :=
  (((D.automorphicForms Γ w).map D.restrict.toLinearMap).comap D.holomorphic.val.toLinearMap).copy
    {F | ∃ f ∈ D.automorphicForms Γ w, D.restrict f = F} rfl

instance : SetLike.GradedMonoid (D.formSpace Γ) where
  one_mem := ⟨1, one_mem_automorphicForms, rfl⟩
  mul_mem _ _ _ _ :=
    fun ⟨f, hf, eq⟩ ⟨g, hg, eq'⟩ => ⟨f * g, mul_mem_automorphicForms hf hg, congr($eq * $eq')⟩

variable (D θ) in
/-- The `i`-th component of a vector-valued function `θ`, as an element of the ring of holomorphic
functions. It is zero if that component is not holomorphic. -/
def holomorphicComponent (i : κ) : D.holomorphic := D.toHolomorphic (θ · i)

theorem toHolomorphic_mem_formSpace (hf : f ∈ D.automorphicForms Γ w) :
    D.toHolomorphic f ∈ D.formSpace Γ w :=
  ⟨f, hf, (val_toHolomorphic hf.1.1).symm⟩

theorem evalAtPoint_comp_holomorphicComponent (hθ : ∀ i, D.IsHolomorphic (θ · i)) (x : D.domain) :
    evalAtPoint x ∘ D.holomorphicComponent θ = θ x :=
  funext fun j ↦ toHolomorphic_apply (hθ j) x

/-- The value of `P (θ)` at a point is the value of `P` at the values of the functions `θ`. -/
theorem aeval_holomorphicComponent_apply (hθ : ∀ i, D.IsHolomorphic (θ · i))
    (P : MvPolynomial _ ℂ) (x : D.domain) :
    (P.aeval (D.holomorphicComponent θ)).1 x = P.eval (θ x) :=
  evalAtPoint_comp_holomorphicComponent hθ x ▸ P.comp_aeval_apply _ (evalAtPoint x)

/-- A homogeneous polynomial of degree `j` in forms of weight `w` is a form of weight `w j`. -/
theorem aeval_holomorphicComponent_mem_formSpace (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ w) {j}
    {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous j) :
    P.aeval (D.holomorphicComponent θ) ∈ D.formSpace Γ (w * j) :=
  ⟨_, eval_mem_automorphicForms hθ hP, .symm <| funext <|
    aeval_holomorphicComponent_apply (isHolomorphic_of_mem_automorphicForms <| hθ ·) P⟩

/-! ### Partial derivatives -/

namespace Chart

variable (c : D.Chart)

/-- All charts give the same ring of holomorphic functions. -/
theorem holomorphic_eq : D.holomorphic = c.riemannDomain.holomorphic := by
  ext F
  obtain ⟨f, rfl⟩ := restrict_surjective F
  rw [c.restrict_mem_holomorphic_iff, restrict_mem_holomorphic]

/-- The `p`-th partial derivative in the chart `c`, as a derivation of the ring of holomorphic
functions: that of the Riemann domain of `c`, which has the same ring. -/
def derivation (p : Fin D.dim) : Derivation ℂ D.holomorphic D.holomorphic :=
  let e := Subalgebra.equivOfEq _ _ c.holomorphic_eq
  let δ := c.riemannDomain.derivation (Pi.single p 1)
  .mk' (e.symm.toLinearMap ∘ₗ δ ∘ₗ e.toLinearMap) (by simp)

/-- The partial derivatives of a chart commute with each other. -/
theorem isCommuting_derivation : Derivation.IsCommuting c.derivation :=
  fun _ _ F ↦ Subtype.ext (funext fun _ ↦ (c.holomorphic_eq.le F.2).fderiv_fderiv_comm ..)

/-- The derivation `c.derivation q`, applied to `F`, is the `q`-th partial derivative of any
function that agrees with `F` on the domain. -/
theorem derivation_apply_eq_partialDeriv {F : D.holomorphic}
    (eq : ∀ y : D.domain, F.1 y = f y) (q : Fin D.dim) (y : D.domain) :
    (c.derivation q F).1 y = c.partialDeriv q f y := by
  obtain ⟨F, hF⟩ := F
  obtain rfl : F = D.restrict f := funext eq
  -- Near the coordinates of `y` the sheet of the Riemann domain is the inverse of the chart.
  exact congr($(((c.sheet_eventuallyEq y).fun_comp f).fderiv_eq) _)

end Chart

end HermitianDatum
