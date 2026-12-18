import Lib.Abelian.Form.InvariantField
import Lib.Derivation.ComplexFlow
import Lib.Topology.Monodromy

/-!
# The exponential map of an abelian variety

This file constructs the exponential map `ℂ^g → A(ℂ)` of an abelian variety `A` of dimension `g`
over a subfield `K` of `ℂ`. The étale coordinates at the origin identify the tangent space there
with `ℂ^g` and give a basis `Vₗ` of invariant vector fields. The *logarithmic derivative* of an
analytic map to `A(ℂ)` is its derivative, translated to the origin (`HasLogDerivAt`). The main
result is that there is an analytic homomorphism whose logarithmic derivative is the identity at
every point (`exists_exp`).

Logarithmic derivatives are additive and obey the chain rule, and two maps with the same constant
logarithmic derivative differ locally by a constant. So the translates of a germ with a constant
logarithmic derivative glue to a homomorphism, by the monodromy theorem. The integral curve of `Vₗ`
through the origin exists for short complex times and has the `l`-th unit vector as logarithmic
derivative, so it extends to a one-parameter subgroup. The exponential map is the sum of these `g`
subgroups. `Lib.Abelian.Analytic.Uniformization` shows that it is onto, with a lattice as kernel.

Reference: Milne, Abelian Varieties (notes v2.0), 2008, I Prop. 2.1(a); Mumford, Abelian Varieties,
1970, §1.
-/

open AlgebraicGeometry Filter Metric Topology TrivSqZeroExt

noncomputable section

/-! ### The first jet of an analytic function -/

/-- The functions `E → ℂ` on a real or complex normed space that are analytic at `z`, as an algebra
over a subfield `K` of `ℂ`. Its elements are functions on all of `E`, not germs. -/
def analyticAtSubalgebra (𝕜 K : Type) {E : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [Field K]
    [Algebra K ℂ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (z : E) : Subalgebra K (E → ℂ) where
  carrier := {f | AnalyticAt 𝕜 f z}
  mul_mem' := .mul
  add_mem' := .add
  algebraMap_mem' _ := analyticAt_const

variable {K E : Type} [Field K] [Algebra K ℂ] [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

/-- The first jet at `z`: the homomorphism `f ↦ f(z) + df(z)` from the functions analytic at `z` to
the ring `ℂ ⊕ E*`, in which the linear maps `E → ℂ` have product zero. -/
def analyticAtSubalgebra.firstJet :
    analyticAtSubalgebra ℂ K z →ₐ[K] TrivSqZeroExt ℂ (E →L[ℂ] ℂ) where
  toFun f := (f.1 z, fderiv ℂ f.1 z)
  map_one' := TrivSqZeroExt.ext rfl (fderiv_const_apply 1)
  map_zero' := TrivSqZeroExt.ext rfl (fderiv_const_apply 0)
  map_add' f g := TrivSqZeroExt.ext rfl (fderiv_add f.2.differentiableAt g.2.differentiableAt)
  map_mul' f g := TrivSqZeroExt.ext rfl (fderiv_mul' f.2.differentiableAt g.2.differentiableAt)
  commutes' _ := TrivSqZeroExt.ext rfl (fderiv_const_apply _)

namespace AbelianVariety

open analyticAtSubalgebra
open Subalgebra (eval)

variable {A : AbelianVariety K} {p q : E → A.points (algebraMap K ℂ)}
  {θ : E →L[ℂ] Fin A.dim → ℂ}

/-! ### The logarithmic derivative of an analytic map -/

variable (A p) in
/-- The map `p` on a complex normed space is analytic at `z` and has the *logarithmic derivative*
`θ` there: its derivative, translated to the origin, is the linear map `θ` to `ℂ^g`. Here analytic
means that near `z` the map is given by a point of `A` with values in the ring of functions analytic
at `z`. -/
def HasLogDerivAt (z : E) (θ : E →L[ℂ] Fin A.dim → ℂ) : Prop :=
  ∃ Q : A.points (algebraMap K (analyticAtSubalgebra ℂ K z)),
    (fun w ↦ A.mapPoints (eval w) Q) =ᶠ[𝓝 z] p ∧
      A.tangentCoord (A.mapPoints firstJet Q) = (.proj · ∘L θ)

namespace HasLogDerivAt

variable (hp : A.HasLogDerivAt p z θ)
include hp

omit hp in
theorem sum {ι : Type} [Fintype ι] {p : ι → _} {θ : ι → _}
    (hp : ∀ i, A.HasLogDerivAt (p i) z (θ i)) :
    A.HasLogDerivAt (∑ i, p i) z (∑ i, θ i) := by
  choose P hP moves using hp
  exact ⟨∑ i, P i, (eventually_all.2 hP).mono (by simp +contextual), by ext; simp [moves]⟩

/-- A translation does not change the logarithmic derivative. -/
theorem const_add (P) : A.HasLogDerivAt (P + p ·) z θ := by
  -- Add the image of `P` over the constant functions. Its jet is the zero vector at `P`.
  obtain ⟨Q, hQ, moves⟩ := hp
  let ι := (Pi.constAlgHom K E ℂ).codRestrict (analyticAtSubalgebra ℂ K z) fun _ ↦ analyticAt_const
  have value (w) : (eval w).comp ι = .id K ℂ := rfl
  have jet : firstJet.comp ι = inlAlgHom .. :=
    AlgHom.ext fun a ↦ TrivSqZeroExt.ext rfl (fderiv_const_apply a)
  refine ⟨A.mapPoints ι P + Q, hQ.mono fun w eq ↦ ?values, ?velocity⟩
  case values => simp [← eq, A.mapPoints_mapPoints, value, A.mapPoints_id]
  case velocity => simp [A.mapPoints_mapPoints, jet, moves]

theorem congr (eq : p =ᶠ[𝓝 z] q) : A.HasLogDerivAt q z θ :=
  hp.imp fun _ ⟨value, moves⟩ ↦ ⟨value.trans eq, moves⟩

/-- **The chain rule.** If `p` has the logarithmic derivative `θ` at `z = φ w`, and `φ` is analytic
at `w` with the derivative `φ'`, then `p ∘ φ` has the logarithmic derivative `θ ∘ φ'` at `w`. -/
theorem comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : F → E}
    {φ' : F →L[ℂ] E} {w : F} (eq : φ w = z) (hφ : HasFDerivAt φ φ' w)
    (analytic : AnalyticAt ℂ φ w := by fun_prop) : A.HasLogDerivAt (p ∘ φ) w (θ ∘L φ') := by
  -- Pull back functions along `φ`. On jets this composes the linear forms with `φ'`.
  subst eq
  obtain ⟨Q, hQ, moves⟩ := hp
  -- Let `pull f = f ∘ φ`, and let `push` send the jet `a + ℓ` to `a + ℓ ∘ φ'`.
  let pull : analyticAtSubalgebra ℂ K (φ w) →ₐ[K] analyticAtSubalgebra ℂ K w :=
    (AlgHom.pi (eval <| φ ·)).codRestrict _ fun f ↦ f.2.comp analytic
  let push : TrivSqZeroExt ℂ (E →L[ℂ] ℂ) →ₐ[K] TrivSqZeroExt ℂ (F →L[ℂ] ℂ) :=
    mapSemilinear (.id K ℂ) (φ'.precomp ℂ).toLinearMap
  have push_apply (a ℓ) : push (a, ℓ) = (a, ℓ ∘L φ') := Prod.ext (add_zero _) (zero_add _)
  -- By the chain rule for functions the jet of `f ∘ φ` is the push of the jet of `f`.
  have jet : firstJet.comp pull = push.comp firstJet := AlgHom.ext fun f ↦ by
    have chain : fderiv ℂ (f.1 ∘ φ) w = fderiv ℂ f.1 (φ w) ∘L φ' :=
      (f.2.differentiableAt.hasFDerivAt.comp w hφ).fderiv
    exact (congrArg (f.1 (φ w), ·) chain).trans (push_apply ..).symm
  refine ⟨A.mapPoints pull Q, ?values, ?velocity⟩
  case values => simpa only [A.mapPoints_mapPoints] using! hQ.comp_tendsto hφ.continuousAt
  case velocity =>
    -- The map `push` composes the coordinates of the jet of `Q` with `φ'`.
    rw [A.mapPoints_mapPoints, jet, ← A.mapPoints_mapPoints]
    exact (tangentCoord_mapPoints ..).trans (congrArg ((· ∘L φ') ∘ ·) moves)

variable {U : A.toOver.left.Opens} (mem : PointMem (p z) U) (s : Γ(A.toOver.left, U))
include mem

/-- Let `p` have the logarithmic derivative `θ` at `z`, and let `s` be a section over an open set
`U` that contains `p z`. Then `w ↦ s(p w)` is analytic at `z`. If `U` is affine, its derivative in
the direction `v` is `∑ₗ (Vₗ s)(p z) (θ v)ₗ`. -/
theorem analyticAt_and_fderiv_eq : AnalyticAt ℂ (fun w ↦ pointValue (p w) U s) z ∧
    ∀ (hU : IsAffineOpen U) v, fderiv ℂ (fun w ↦ pointValue (p w) U s) z v =
      ∑ l, pointValue (p z) U (A.invariantVectorFieldOn hU l s) * θ v l := by
  -- The value `g` of `s` is a fraction `a / d`, both near `z` and at the jet `Z`.
  obtain ⟨Q, hQ, moves⟩ := hp
  have mem_Q : PointMem (A.mapPoints (eval z) Q) U := by rwa [hQ.eq_of_nhds]
  obtain ⟨a, d, d_ne : d.1 z ≠ 0, fraction⟩ := mem_Q.exists_pointValue_mul_eq s
  have product : ∀ᶠ w in 𝓝 z, d.1 w ≠ 0 ∧ pointValue (p w) U s * d.1 w = a.1 w := by
    filter_upwards [hQ, d.2.continuousAt.eventually_ne d_ne] with w eq ne
    exact ⟨ne, by simpa only [← eq] using! (fraction (eval w) ne.isUnit).2⟩
  have analytic : AnalyticAt ℂ (fun w ↦ pointValue (p w) U s) z :=
    (a.2.div d.2 d_ne).congr (product.mono fun w ⟨ne, eq⟩ ↦ div_eq_of_eq_mul ne eq.symm)
  refine ⟨analytic, fun hU v ↦ ?_⟩
  let g : analyticAtSubalgebra ℂ K z := ⟨_, analytic⟩
  let Z := A.mapPoints firstJet Q
  have unit : IsUnit (firstJet d) := isUnit_iff_isUnit_fst.2 d_ne.isUnit
  have near : (g * d).1 =ᶠ[𝓝 z] a.1 := product.mono fun _ ↦ And.right
  have jet : firstJet g = pointValue Z U s := unit.mul_right_cancel <|
    calc firstJet g * firstJet d = firstJet (g * d) := (map_mul ..).symm
      _ = firstJet a := TrivSqZeroExt.ext near.eq_of_nhds near.fderiv_eq
      _ = pointValue Z U s * firstJet d := (fraction _ unit).2.symm
  have above : A.mapPoints (fstHom ..) Z = p z := (A.mapPoints_mapPoints ..).trans hQ.eq_of_nhds
  calc fderiv ℂ g.1 z v = (pointValue Z U s).snd v := congr(($jet).snd v)
    _ = _ := by simp [(A.tangentCoord_eq_iff hU mem above).1 moves s]

/-- If a map has a logarithmic derivative at `z` and `p z` lies in an open set, then so does `p w`
for `w` near `z`. -/
theorem eventually_pointMem : ∀ᶠ w in 𝓝 z, PointMem (p w) U := by
  -- The open set `U` is where the section `1` over `U` has a nonzero value.
  have mem_iff (w) : PointMem (p w) U ↔ pointValue (p w) U 1 ≠ 0 := by
    rw [← pointMem_basicOpen, Scheme.basicOpen_one]
  simpa only [mem_iff] using
    (hp.analyticAt_and_fderiv_eq mem 1).1.continuousAt.eventually_ne ((mem_iff z).1 mem)

end HasLogDerivAt

/-- Two maps that have the same constant logarithmic derivative `θ` near `z` differ by a constant
near `z`. -/
theorem eventually_sub_eq (hp : ∀ᶠ w in 𝓝 z, A.HasLogDerivAt p w θ)
    (hq : ∀ᶠ w in 𝓝 z, A.HasLogDerivAt q w θ) : ∀ᶠ w in 𝓝 z, (p - q) w = (p - q) z := by
  -- The difference `d` has logarithmic derivative zero.
  have rest : ∀ᶠ w in 𝓝 z, A.HasLogDerivAt (p - q) w 0 := by
    filter_upwards [hp, hq] with w ⟨P, hP, moves_P⟩ ⟨Q, hQ, moves_Q⟩
    exact ⟨P - Q, by simpa only [map_sub] using! hP.sub hQ, by ext; simp [moves_P, moves_Q]⟩
  set d := p - q
  -- On a ball about `z` that it maps into an affine open set, the sections have zero derivative.
  obtain ⟨U, hU, mem⟩ := (d z).exists_isAffineOpen_pointMem
  obtain ⟨r, r_pos, near⟩ :=
    eventually_nhds_iff_ball.1 (rest.and (rest.self_of_nhds.eventually_pointMem mem))
  choose rest inside using near
  filter_upwards [ball_mem_nhds z r_pos] with w hw
  refine points_ext hU (inside w hw) mem fun s ↦ ?_
  choose analytic derivative using fun x hx ↦ (rest x hx).analyticAt_and_fderiv_eq (inside x hx) s
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
    (fun x hx ↦ (analytic x hx).differentiableWithinAt)
    (fun x hx ↦ ContinuousLinearMap.ext (by simp [derivative x hx hU])) hw (mem_ball_self r_pos)

/-- **Uniqueness.** Two maps that have one and the same logarithmic derivative at every point, and
agree at the origin, are equal. -/
theorem eq_of_hasLogDerivAt (hp : ∀ w, A.HasLogDerivAt p w θ) (hq : ∀ w, A.HasLogDerivAt q w θ)
    (origin : p 0 = q 0) (w) : p w = q w := by
  have constant : IsLocallyConstant (p - q) := (IsLocallyConstant.iff_eventually_eq _).2 fun _ ↦
    eventually_sub_eq (.of_forall hp) (.of_forall hq)
  simpa [origin, sub_eq_zero] using constant.apply_eq_of_preconnectedSpace w 0

/-- **Germs with a constant logarithmic derivative give homomorphisms.** If some map has the
logarithmic derivative `θ` at all points near the origin, then some homomorphism has this
logarithmic derivative everywhere. -/
theorem exists_addMonoidHom_hasLogDerivAt (near : ∀ᶠ w in 𝓝 0, A.HasLogDerivAt p w θ) :
    ∃ G : E →+ A.points (algebraMap K ℂ), ∀ z, A.HasLogDerivAt G z θ := by
  -- The translate `r a` of the germ has the logarithmic derivative `θ` near `a`.
  let r (a) := p ∘ (· - a)
  have translate (a) : ∀ᶠ w in 𝓝 a, A.HasLogDerivAt (r a) w θ :=
    ((tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually near).mono
      fun w hw ↦ hw.comp (by rfl) ((hasFDerivAt_id w).sub_const a)
  -- Two translates differ locally by a constant, as they have the same logarithmic derivative. By
  -- the monodromy theorem they glue to a map `F` on the whole space.
  have agree (a) : ∀ᶠ x in 𝓝 a, ∃ P : A.points (algebraMap K ℂ), r a =ᶠ[𝓝 x] P +ᵥ r x :=
    (translate a).eventually_nhds.mono fun x near ↦
      ⟨_, (eventually_sub_eq near (translate x)).mono fun _ ↦ eq_add_of_sub_eq⟩
  obtain ⟨F, glued⟩ :=
    exists_forall_eventuallyEq_vadd (fun _ _ eq ↦ add_eq_right.1 eq.eq_of_nhds) agree
  let G := (-F 0 + F ·)
  have moves (z) : A.HasLogDerivAt G z θ :=
    (glued z).elim fun P eq ↦ (((translate z).self_of_nhds.const_add P).congr eq.symm).const_add _
  -- The map `G = F - F 0` is additive: `G (w + z)` and `G w + G z` have the same logarithmic
  -- derivative in `z`.
  have shifted (w z) : A.HasLogDerivAt (G ∘ (w + ·)) z θ :=
    (moves _).comp rfl ((hasFDerivAt_id z).const_add w)
  exact ⟨.mk' G fun w ↦
    eq_of_hasLogDerivAt (shifted w) (fun z ↦ (moves z).const_add (G w)) (by simp [G]), moves⟩

variable (A)

/-! ### One-parameter subgroups and the exponential map -/

/-- **One-parameter subgroups.** For each `l` there is a homomorphism `ℂ → A(ℂ)` whose logarithmic
derivative is the `l`-th unit vector. -/
theorem exists_oneParameterSubgroup (l : Fin A.dim) : ∃ σ : ℂ →+ A.points (algebraMap K ℂ),
    ∀ t, A.HasLogDerivAt σ t (.single ℂ (fun _ ↦ ℂ) l) := by
  -- It suffices to find a germ. Take the flow `Φ` of `Vₗ` from the origin, on the ring of an affine
  -- neighbourhood.
  obtain ⟨U, hU, origin⟩ := (0 : A.points (algebraMap K ℂ)).exists_isAffineOpen_pointMem
  have := finiteType_sections hU
  obtain ⟨Φ, -, flow⟩ := (A.invariantVectorFieldOn hU l).exists_integralCurve (valueAlgHom origin)
  let ξ := universalPoint hU
  refine exists_addMonoidHom_hasLogDerivAt (p := fun t ↦ A.mapPoints (Φ t) ξ) ?_
  -- It is given by a point `x` over the ring of analytic functions.
  filter_upwards [flow] with t solves
  let x := (AlgHom.pi Φ).codRestrict (analyticAtSubalgebra ℂ K t) fun s ↦ (solves s).1
  refine ⟨A.mapPoints x ξ, .of_forall fun _ ↦ A.mapPoints_mapPoints .., ?_⟩
  -- The derivative of a section `s` along its jet is `Vₗ s`.
  have derivative (s) : (firstJet (x s)).snd 1 = Φ t (A.invariantVectorFieldOn hU l s) :=
    (solves s).2.deriv
  have above : A.mapPoints (fstHom ..) (A.mapPoints (firstJet.comp x) ξ) = A.mapPoints (Φ t) ξ :=
    A.mapPoints_mapPoints ..
  rw [A.mapPoints_mapPoints,
    A.tangentCoord_eq_iff hU ((pointMem_universalPoint hU).pointsMap ..) above]
  intro s
  ext
  simp [ξ, derivative, Pi.single_apply]

/-- **The exponential map.** There is a homomorphism `ℂ^g → A(ℂ)` whose logarithmic derivative is
the identity at every point: it takes the constant vector fields to the invariant ones. -/
theorem exists_exp : ∃ exp : (Fin A.dim → ℂ) →+ A.points (algebraMap K ℂ),
    ∀ z, A.HasLogDerivAt exp z (.id ..) := by
  -- Add up the one-parameter subgroups, one for each coordinate.
  choose σ curve using A.exists_oneParameterSubgroup
  let π (l) : (Fin A.dim → ℂ) →L[ℂ] ℂ := .proj l
  have velocity : .id .. = ∑ l, .single ℂ (fun _ ↦ ℂ) l ∘L π l := by
    ext
    simp [π, Pi.single_apply]
  refine ⟨∑ l, (σ l).comp (π l), fun z ↦ ?_⟩
  rw [velocity, AddMonoidHom.coe_finsetSum]
  exact .sum fun l ↦ (curve l _).comp rfl (π l).hasFDerivAt ((π l).analyticAt z)

end AbelianVariety

end
