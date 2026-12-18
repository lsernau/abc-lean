import Lib.Complex.LocalEmbedding
import Lib.Hermitian.BoundedDomain.Automorphy
import Lib.Hermitian.Adele.Level
import Lib.Height.Ratio
import Lib.Projective.Cone.Basic

/-!
# Quasi-projective models of arithmetic quotients and their conjugates

This file defines the two structures through which Shimura varieties enter as algebraic varieties.
The datum `D` is a Lie algebra `𝔤` over `ℤ`, of rank `n`, with a hermitian symmetric domain
`X ⊆ 𝔤 ⊗ ℝ = ℝⁿ` (`HermitianDatum`), and `Γ` is a subgroup of finite index in the group of integral
automorphisms, congruent to `1` modulo `3`.

A model (`Model`) embeds `Γ \ X` in projective space by holomorphic functions of polynomial growth,
properly over a Zariski open neighbourhood of the image, as the Baily–Borel embedding does. A
*congruence tower* (`CongruenceTower`), or tower for short, is a model over a number field `ℚ(ζ)`
with monomials that cut out its boundary, and with an action of `Aut (ℂ / ℚ(ζ))` on the points of
all its congruence covers, as for canonical models. If `σ` carries `y` to `y'` in the model, its
action on the points above `y` in the covers is recorded by an integral automorphism `u` of
`𝔤 ⊗ 𝔸_f`, called a marking. The other files of this folder develop the two notions, and the lower
bound for Galois orbits (`New.Period.Main`) is stated for models and proved by means of towers.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10; Milne, Introduction to Shimura varieties, 2017, Def. 12.10; Orr, Galois conjugates of
special points and special subvarieties, 2021, Thm 4.2.
-/

open Matrix MvPolynomial NumberField

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-! ### Models -/

/-- A quasi-projective model of the arithmetic quotient `Γ \ X`: an injective immersion into
projective space, given by holomorphic functions of polynomial growth, that is proper over a Zariski
open neighbourhood of its image. The image need not be closed; comments also say *projective model*.
The classical example is the Baily–Borel embedding by automorphic forms.
-/
structure Model where
  /-- The index set of the homogeneous coordinates. -/
  κ : Type
  [fintype : Fintype κ]
  /-- The homogeneous coordinates; only their values on the domain matter. -/
  θ : (Fin n → ℝ) → κ → ℂ
  /-- The arithmetic group. -/
  Γ : Subgroup D.aut
  /-- `Γ` consists of integral automorphisms that are `1` modulo `3`, so it acts freely. -/
  le_congruenceSubgroup : Γ ≤ D.congruenceSubgroup 3
  /-- `Γ` has finite index in the group of all integral automorphisms of the domain. -/
  finiteIndex : Γ.FiniteIndex
  /-- The coordinates are holomorphic and `O((1 + ‖y‖) ^ a)` for some `a`. -/
  exists_mem_growthLE : ∃ a, ∀ i, (θ · i) ∈ D.growthLE a
  /-- Two points have the same image if and only if they lie in one orbit of `Γ`. -/
  proportional_iff : ∀ y ∈ D.domain, ∀ y' ∈ D.domain,
    Proportional (θ y) (θ y') ↔ ∃ γ ∈ Γ, y' = γ • y
  /-- The coordinates are a holomorphic immersion of the domain in projective space. -/
  isLocalEmbedding : ChartedSet.IsLocalEmbedding D.domain D.harishChandraCoord θ
  /-- Properness: each point of the cone over the image lies off a hypersurface, off which the
  coordinates are semiproper. -/
  exists_isSemiproperAt_off_hypersurface : ∀ x ∈ coneOver θ D.domain,
    ∃ F, eval x F ≠ 0 ∧ ∀ v, eval v F ≠ 0 → IsSemiproperAt θ D.domain v

attribute [instance] Model.fintype Model.finiteIndex

namespace Model

variable {D} (P : D.Model)

theorem isHolomorphic (i : P.κ) : D.IsHolomorphic fun y => P.θ y i :=
  P.isLocalEmbedding.isHolomorphic i

theorem mem_moderateGrowth (i : P.κ) : (P.θ · i) ∈ D.moderateGrowth :=
  mem_moderateGrowth_iff_exists_growthLE.2 (P.exists_mem_growthLE.imp fun _ growth => growth i)

/-- The affine cone over the image of the domain, without its vertex. -/
abbrev cone : Set (P.κ → ℂ) := coneOver P.θ D.domain

theorem isSemiproperAt (x : P.κ → ℂ) (hx : x ∈ P.cone) : IsSemiproperAt P.θ D.domain x :=
  have ⟨_, ne, proper⟩ := P.exists_isSemiproperAt_off_hypersurface x hx
  proper x ne

/-- The coordinates of a model have no common zero on the domain. -/
theorem ne_zero (y : Fin n → ℝ) (hy : y ∈ D.domain) : P.θ y ≠ 0 :=
  P.isLocalEmbedding.ne_zero y hy

/-- A model has at least one coordinate, as the coordinates do not all vanish at the base point. -/
instance : Nonempty P.κ := (Function.ne_iff.1 (P.ne_zero _ base_mem_domain)).nonempty

end Model

/-! ### Congruence towers -/

/-- The datum is faithful: no nonzero rational element of `𝔤` commutes with all points of the
domain, that is, acts trivially on it. This excludes compact rational factors. -/
def IsFaithful : Prop :=
  ∀ x : Fin n → ℚ, (∀ y ∈ D.domain, ⁅y, (↑) ∘ x⁆ = 0) → x = 0

attribute [local irreducible] adelicCongruenceSubgroup in
/-- A *congruence tower*: a model `baseModel` of `Γ \ X`, called the lowest model, together with
equations for its boundary and an action of `Aut (ℂ / ℚ(ζ))` on its points and their level
structures, that is, on all its congruence covers. The action is given as a relation
`Marking σ y y' u`, where the marking `u` is an automorphism of `𝔤 ⊗ 𝔸_f` of level `M`. This
imitates the Galois action on the canonical models of a Shimura variety: for moduli of abelian
varieties, `u` comes from the map that `σ` induces from the torsion points at `y` to those at
`y'`. -/
structure CongruenceTower extends baseModel : D.Model where
  /-- The monomials that cut out the boundary, each given by the set of its variables. -/
  boundary : Set (Finset baseModel.κ)
  /-- The level of the tower: all markings are congruent to `1` modulo `M`. -/
  M : ℕ+
  /-- The weight of the coordinates of the lowest model, if they are automorphic forms. No axiom of
  a tower involves it. -/
  weight : ℕ := 0
  /-- An algebraic integer that generates the field of definition of the lowest model. -/
  ζ : ℂ
  /-- `Marking σ y y' u` says that the automorphism `σ` of `ℂ` carries the point `y` to the point
  `y'` and moves the level structures by `u`. -/
  Marking : (ℂ ≃+* ℂ) → (Fin n → ℝ) → (Fin n → ℝ) → D.adelicCongruenceSubgroup M → Prop
  /-- The image misses the boundary, and the lowest model is semiproper off it. -/
  isBoundary : IsBoundary baseModel.θ D.domain boundary
  /-- No nonzero rational element of `𝔤` acts trivially on the domain. -/
  isFaithful : D.IsFaithful
  /-- The level is divisible by `4`. -/
  four_dvd : 4 ∣ (M : ℕ)
  /-- The group of the lowest model is congruent to `1` modulo `M`. -/
  le_congruenceSubgroup_M : baseModel.Γ ≤ D.congruenceSubgroup M
  /-- `ζ` is an algebraic integer. -/
  isIntegral_ζ : IsIntegral ℤ ζ
  /-- Only points of the domain are related by markings. -/
  mem_of_marking : ∀ {σ y y' u}, Marking σ y y' u → y ∈ D.domain ∧ y' ∈ D.domain
  /-- Only automorphisms that fix `ζ` have markings. -/
  map_ζ_of_marking : ∀ {σ y y' u}, Marking σ y y' u → σ ζ = ζ
  /-- In the lowest model, the image of `y'` is the conjugate under `σ` of the image of `y`. -/
  proportional_of_marking : ∀ {σ y y' u}, Marking σ y y' u →
    Proportional (σ ∘ baseModel.θ y) (baseModel.θ y')
  /-- The identity of `ℂ` carries `y` to `γ y` with marking `γ`, for every `γ` in the arithmetic
  group. -/
  marking_refl : ∀ y ∈ D.domain, ∀ γ ∈ baseModel.Γ, ∀ u : D.adelicCongruenceSubgroup M,
    u.1.1 = γ.1.1.map (↑) → Marking 1 y (γ • y) u
  /-- The identity of `ℂ` carries a point to itself only with the marking `1`. -/
  eq_one_of_marking : ∀ {y u}, Marking 1 y y u → u = 1
  /-- Markings multiply when automorphisms are composed. -/
  marking_trans : ∀ {σ σ' y y' y'' u u'}, Marking σ y y' u → Marking σ' y' y'' u' →
    Marking (σ' * σ) y y'' (u' * u)
  /-- The conjugate of a congruence cover is again a model. For `σ` fixing `ζ` and `N ≥ 1` there are
  a model `Q` whose group lies in `Γ` and is `1` modulo `N`, holomorphic functions `f` and an
  element `a` of level `M` such that `σ` carries every point `x` to some `x'` with a marking
  congruent to `a` modulo `N`, and `σ (f x)` is proportional to the coordinates of `x'` in `Q`. -/
  exists_model : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ (N : ℕ) [NeZero N],
    ∃ (Q : D.Model) (f : (Fin n → ℝ) → Q.κ → ℂ) (a : D.adelicCongruenceSubgroup M),
      Q.Γ ≤ baseModel.Γ ⊓ D.congruenceSubgroup N ∧ (∀ i, D.IsHolomorphic (f · i)) ∧
        ∀ x ∈ D.domain, ∃ x' v,
        Marking σ x x' v ∧ (v / a).1 ∈ FiniteAdele.congruenceSubgroup _ N ∧
          Proportional (σ ∘ f x) (Q.θ x')

namespace CongruenceTower

variable {D} (T : D.CongruenceTower)

/-- The group in which markings take values: the automorphisms of `𝔤 ⊗ 𝔸_f` that are integral and
`1` modulo `M`. -/
abbrev K : Subgroup (GL (Fin n) FiniteAdele) := D.adelicCongruenceSubgroup T.M

/-- Effective properness with constant `b`. Let `Y ≥ 0`, and let `θ y` be far from the boundary: in
some boundary monomial every variable is nonzero at `θ y`, of absolute value at least
`exp (-Y) ‖θ y‖` (`IsFarFromZeroLocus`). Then some integral automorphism `γ`, not necessarily in
`Γ`, has `‖γ y‖ ≤ b (1 + Y) ^ b`. Both norms are sup norms of coordinates. -/
def IsEffectivelyProper (b : ℕ) : Prop :=
  ∀ y ∈ D.domain, ∀ Y : ℝ, 0 ≤ Y → IsFarFromZeroLocus T.boundary (T.θ y) Y →
    ∃ γ : D.aut, ‖γ • y‖ ≤ b * (1 + Y) ^ b

variable {T} in
/-- Effective properness persists when the constant is enlarged. -/
theorem IsEffectivelyProper.mono {b b'} (h : T.IsEffectivelyProper b) (le : b ≤ b') :
    T.IsEffectivelyProper b' :=
  fun y hy Y hY far => (h y hy Y hY far).imp fun _ bound => bound.trans <| by
    gcongr
    exact le_add_of_nonneg_right hY

/-- Markings are integral, so those congruent to `1` modulo `N` form a normal subgroup. -/
instance (N : ℕ) : (T.K.level N).Normal :=
  ⟨fun _ mem u ↦ FiniteAdele.conj_mem_congruenceSubgroup mem u.2.2⟩

/-- An automorphism of `ℂ` that fixes `ζ` carries every point of the domain to some point, with some
marking. -/
theorem exists_marking (σ : ℂ ≃+* ℂ) (fixes : σ T.ζ = T.ζ) (y : Fin n → ℝ) (hy : y ∈ D.domain) :
    ∃ y' u, T.Marking σ y y' u :=
  have ⟨_, _, _, _, _, marking⟩ := T.exists_model σ fixes 1
  (marking y hy).imp fun _ => .imp fun _ => And.left

/-- The point `y` is defined over the number field `k`: this field contains `ζ` and all affine
coordinates of `y` in the lowest model. -/
structure IsDefinedOver (k : IntermediateField ℚ ℂ) (y : Fin n → ℝ) : Prop where
  /-- `y` is a point of the domain. -/
  mem : y ∈ D.domain
  /-- `k` is a number field. -/
  finiteDimensional : FiniteDimensional ℚ k
  /-- `k` contains the generator `ζ` of the field of definition of the tower. -/
  ζ_mem : T.ζ ∈ k
  /-- `k` contains all ratios of the coordinates of `y` in the lowest model. -/
  hasRatiosIn : HasRatiosIn k (T.θ y)

end CongruenceTower

end HermitianDatum
