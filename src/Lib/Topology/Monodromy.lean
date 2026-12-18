import Mathlib

/-!
# Coverings from cocycles and the monodromy theorem

Let `G` be a group. A *cocycle* on a space `X` gives an element `κ a x` of `G` for nearby points `a`
and `x`, with `κ a x * κ x y = κ a y`. It defines a covering space of `X` with the fibre `G`
(`exists_isCoveringMap_of_mul_cocycle`). For the fundamental group this is the universal covering
(`Lib.Topology.UniversalCover`).

Let `G` act on a set `Y`, and let a germ of a map to `Y` be given at each point of `X`, such that
germs at nearby points differ by a constant of `G`. If only the identity fixes each germ, and `X` is
simply connected and locally path connected, one map on `X` differs from each germ by a constant
(`exists_forall_eventuallyEq_smul`): the constants are a cocycle, and its covering has a section.
This glues holomorphic maps with the same modulus (`Lib.Complex.Uniformization.Divisor`,
`Lib.Abelian.Theta.AppellHumbert`) and the local solutions that define the exponential map
(`Lib.Abelian.Analytic.Exponential`).

Reference: Hatcher, Algebraic Topology, 2002, §1.3, Prop. 1.33; Forster, Lectures on Riemann
Surfaces, 1981.
-/

open Filter Topology

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- **The covering space of a cocycle.** Let `κ a x * κ x y = κ a y` for `x` near `a` and `y` near
`x`. Then `X × G` is a covering space of `X`, for a topology in which the points near `(a, g)` are
of the form `(x, g * κ a x)`. -/
@[to_additive]
theorem exists_isCoveringMap_of_mul_cocycle {κ : X → X → G}
    (cocycle : ∀ a, ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, κ a x * κ x y = κ a y) :
    ∃ _ : TopologicalSpace (X × G), IsCoveringMap (Prod.fst : X × G → X) ∧
      ∀ e : X × G, ∀ᶠ e' in 𝓝 e, e'.2 = e.2 * κ e.1 e'.1 := by
  -- On small open sets `V a ∋ a` the functions `κ a / κ b` are locally constant. They are the
  -- transition functions of a bundle `Z` with the discrete fibre `G`.
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  choose V on_V isOpen mem using fun a ↦ eventually_nhds_iff.1 (cocycle a)
  have constant {a b x} (hx : x ∈ V a ∩ V b) (g) :
      ∀ᶠ y in 𝓝 x, g * κ a y / κ b y = g * κ a x / κ b x := by
    filter_upwards [on_V a x hx.1, on_V b x hx.2] with y via_a via_b
    rw [← via_a, ← via_b, ← mul_assoc, mul_div_mul_right_eq_div]
  let Z : FiberBundleCore X X G :=
    { baseSet := V, isOpen_baseSet := isOpen, indexAt := id, mem_baseSet_at := mem
      coordChange a b x g := g * κ a x / κ b x
      coordChange_self := by simp
      coordChange_comp := by simp
      continuousOn_coordChange a b := continuousOn_prod_of_discrete_right.2 fun g _ hx ↦
        (EventuallyEq.continuousAt (constant hx.1 g)).continuousWithinAt }
  let φ : X × G ≃ Z.TotalSpace := (Bundle.TotalSpace.toProd X G).symm
  let topology := TopologicalSpace.induced φ Z.toTopologicalSpace
  let h := φ.toHomeomorphOfIsInducing ⟨rfl⟩
  refine ⟨topology, (FiberBundle.isCoveringMap (E := Z.Fiber)).comp_homeomorph h, fun e ↦ ?_⟩
  -- The second coordinate of `e'` in the chart at `e` is `Z.coordChange e'.1 e.1 e'.1 e'.2`. It is
  -- continuous, hence constant near `e`.
  have self (a) : κ a a = 1 := mul_eq_left.1 (cocycle a).self_of_nhds.self_of_nhds
  have continuous : ContinuousAt (fun e' : X × G ↦ e'.2 * κ e'.1 e'.1 / κ e.1 e'.1) e :=
    ((FiberBundle.continuousAt_totalSpace (E := Z.Fiber) G h).1 h.continuous.continuousAt).2
  simpa [ContinuousAt, self, div_eq_iff_eq_mul] using continuous

/-- **Monodromy theorem.** Let a group `G` act on `Y`, and let `r a` be a map to `Y` for each point
`a` of a simply connected, locally path connected space. Suppose that only the identity fixes the
germ of `r a` at `a`, and that for all `x` near `a` the maps `r x` and `r a` differ near `x` by a
constant of `G`. Then some map differs from `r a` by a constant near `a`, for every `a`. This is an
abstract form: paths do not occur. -/
@[to_additive]
theorem exists_forall_eventuallyEq_smul [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {Y : Type*} [MulAction G Y] {r : X → X → Y}
    (free : ∀ a (g : G), g • r a =ᶠ[𝓝 a] r a → g = 1)
    (near : ∀ a, ∀ᶠ x in 𝓝 a, ∃ g : G, r a =ᶠ[𝓝 x] g • r x) :
    ∃ F : X → Y, ∀ a, ∃ g : G, F =ᶠ[𝓝 a] g • r a := by
  -- The constants `κ a x` with `r a = κ a x • r x` near `x` are a cocycle.
  choose κ eq using fun a ↦ (near a).choice
  have cocycle (a) : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, κ a x * κ x y = κ a y := by
    filter_upwards [eq a, (eq a).eventually_nhds] with x at_x around
    filter_upwards [at_x.eventuallyEq_nhds, eq x, around] with y a_x x_y a_y
    -- Both sides take the germ of `r y` to that of `r a`, so their quotient fixes it.
    suffices fixes : ((κ a y)⁻¹ * (κ a x * κ x y)) • r y =ᶠ[𝓝 y] r y from
      (inv_mul_eq_one.1 (free y _ fixes)).symm
    filter_upwards [a_x, x_y, a_y] with z (a_x : r a z = κ a x • r x z)
      (x_y : r x z = κ x y • r y z) (a_y : r a z = κ a y • r y z)
    simp [mul_smul, ← x_y, ← a_x, a_y]
  obtain ⟨_, covering, transport⟩ := exists_isCoveringMap_of_mul_cocycle cocycle
  -- The covering has a section `x ↦ ⟨x, k x⟩`. By continuity `k` changes as `κ` does.
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨σ, ⟨-, lifts⟩, -⟩ := covering.existsUnique_continuousMap_lifts (.id X) x₀ ⟨x₀, 1⟩ rfl
  have proj_eq (x : X) : (σ x).1 = x := congrFun lifts x
  let k (x) : G := (σ x).2
  have flat (a) : ∀ᶠ x in 𝓝 a, k x = k a * κ a x := by
    simpa [proj_eq] using (σ.continuousAt a).eventually (transport (σ a))
  refine ⟨fun x ↦ k x • r x x, fun a ↦ ⟨k a, ?_⟩⟩
  filter_upwards [flat a, eq a] with x flat eq
  simp [flat, mul_smul, eq.eq_of_nhds]
