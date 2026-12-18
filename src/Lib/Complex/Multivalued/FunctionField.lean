import Lib.BDivisor.Arc
import Lib.Complex.Multivalued.Germ
import Lib.Complex.Multivalued.Model
import Lib.Complex.RiemannDomain.Meromorphic
import Lib.Field.LinearDisjointness.FibrePower

/-!
# Algebraic functions on the universal cover of an affine variety

This file embeds a function field `K / k`, `k ⊆ ℂ`, in a field of meromorphic functions. Let `M` be
an *étale model* of `K`: an affine variety with function field `K` that is finite and étale over the
complement of a hypersurface `Δ = 0` in affine space. Let `B` be the universal cover of its complex
points. The fundamental group acts on the field `B.p.Meromorphic` of meromorphic functions on `B`
and fixes the subfield `K`.

Let `φ` embed an algebraic extension `L` of `K` in this field. The elements that are integral over
the coordinate ring become holomorphic functions (`integralMap`) of *moderate growth*: they grow at
most polynomially in the coordinates and `1 / Δ`. Each element of `L` is one of them divided by a
regular function. So if `L` is normal over `K`, it pulls back along equivariant maps of covers with
Zariski dense image (`exists_algHom_comap`). An arc on `M` whose loop fixes `L` extends to `L`
(`exists_arc_of_smul_eq`). If `k` is algebraically closed, linear independence passes from `k` to
`ℂ` (`linearIndependent_comp`). Used in `New.Curves.SharpMordell.MilnorWood`.
-/

open Function FunctionField RiemannDomain.Meromorphic MvPolynomial Set

section Normal

variable {K L P : Type} [Field K] [Field L] [Field P] [Algebra K L] [Algebra K P] [Normal K L]
  (φ : L →ₐ[K] P) (H : Type) [Group H] [MulSemiringAction H P] [SMulCommClass H K P]

/-- Let `H` act on `P / K`, and let `φ` embed a normal extension `L` of `K` in `P`. Then the action
restricts to `L`. -/
theorem AlgHom.exists_monoidHom_apply_eq_smul :
    ∃ q : H →* Gal(L/K), ∀ h x, φ (q h x) = h • φ x :=
  let := φ.toAlgebra
  ⟨(AlgEquiv.restrictNormalHom L).comp (MulSemiringAction.toAlgAut H K P),
    fun _ ↦ AlgEquiv.restrictNormal_commutes _ _⟩

variable {H} in
/-- Let `H` act on `P / K`, and let `φ` embed a normal extension `L` of `K` in `P`. If the members
of `H` that fix the image of `L` form the kernel of `ρ`, then the image of `ρ` is a subgroup of the
Galois group of `L`. -/
theorem AlgHom.exists_injective_apply_eq_smul {G : Type} [Group G] {ρ : H →* G}
    (fixes_iff : ∀ h, (∀ x, h • φ x = φ x) ↔ ρ h = 1) : ∃ κ : ρ.range →* Gal(L/K),
      Injective κ ∧ ∀ h x, φ (κ (ρ.rangeRestrict h) x) = h • φ x := by
  -- The restriction `q` of the action to `L` has the same kernel as `ρ`.
  obtain ⟨q, restricts⟩ := φ.exists_monoidHom_apply_eq_smul H
  have ker_eq : ρ.rangeRestrict.ker = q.ker := by
    ext
    simp [← fixes_iff, ← restricts, (show Injective φ from φ.injective).eq_iff, AlgEquiv.ext_iff]
  let κ := ρ.rangeRestrict.liftOfSurjective ρ.rangeRestrict_surjective ⟨q, ker_eq.le⟩
  have κ_eq (h) : κ (ρ.rangeRestrict h) = q h := MonoidHom.liftOfRightInverse_comp_apply ..
  refine ⟨κ, (injective_iff_map_eq_one κ).2 ?_, by simp only [κ_eq, restricts, implies_true]⟩
  simpa only [ρ.rangeRestrict_surjective.forall, κ_eq] using! ker_eq.ge

end Normal

namespace ComplexPoint.Cover

variable {k K σ : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype σ]
  {ξ : σ → K} {M : EtaleModel k ξ} (B : M.Cover)

/-! ### Meromorphic functions -/

/-- A regular function on the model is determined by its pull-back to the cover, as a meromorphic
function. -/
theorem injective_pullback :
    Injective ((algebraMap _ B.p.Meromorphic).comp (algebraMap M.ring B.p.holomorphic)) := by
  refine (IsFractionRing.injective _ _).comp
    ((injective_iff_map_eq_zero (algebraMap M.ring B.p.holomorphic)).2 fun a zero ↦ ?_)
  exact IsAlgClosed.eq_zero_of_forall_algHom_eq_zero
    (B.surjective.forall.2 fun z ↦ congr(($zero).1 z))

/-- A rational function on the model is a meromorphic function on the cover. -/
noncomputable instance : Algebra K B.p.Meromorphic :=
  (IsFractionRing.lift B.injective_pullback).toAlgebra

/-- On regular functions the embedding of `K` in the meromorphic functions is the pull-back. -/
theorem algebraMap_coe (a : M.ring) :
    algebraMap K B.p.Meromorphic a = B.p.toMeromorphic (algebraMap M.ring _ a) :=
  IsFractionRing.lift_algebraMap B.injective_pullback a

instance : IsScalarTower M.ring B.p.holomorphic B.p.Meromorphic :=
  .of_algebraMap_eq B.algebraMap_coe

instance : IsScalarTower k M.ring B.p.holomorphic := .of_algebraMap_eq fun c ↦
  Subtype.ext (funext fun z ↦ (AlgHomClass.commutes (B z) c).symm)

/-- The embedding of `K` in the meromorphic functions on the cover is `k`-linear: it takes a
constant in `k` to the constant function. -/
instance isScalarTower_meromorphic : IsScalarTower k K B.p.Meromorphic :=
  .of_algebraMap_eq fun c ↦
    (congrArg B.p.toMeromorphic (IsScalarTower.algebraMap_apply k M.ring _ c)).trans
      (B.algebraMap_coe _).symm

noncomputable instance : MulSemiringAction B.group B.p.Meromorphic :=
  IsFractionRing.mulSemiringAction B.group B.p.holomorphic _

instance : SMulDistribClass B.group B.p.holomorphic B.p.Meromorphic :=
  IsFractionRing.smulDistribClass ..

/-- The fundamental group fixes the regular functions on the model. -/
instance : SMulCommClass B.group M.ring B.p.holomorphic := ⟨fun g a f ↦
  Subtype.ext (funext fun z ↦ congrArg (· a * f.1 (g⁻¹ • z)) (B.apply_smul g⁻¹ z))⟩

/-- The fundamental group fixes the rational functions on the model. -/
instance : SMulCommClass B.group K B.p.Meromorphic :=
  IsFractionRing.smulCommClass _ M.ring B.p.holomorphic ..

/-! ### Algebraic functions -/

variable {B} {L : Type} [Field L] [Algebra K L] (φ : L →ₐ[K] B.p.Meromorphic)
  {x x' : integralClosure M.ring L}

/-- A shortcut for instance search. -/
instance : @IsScalarTower M.ring (integralClosure M.ring L) L Algebra.toSMul _ _ :=
  IsScalarTower.subalgebra' ..

/-- The restriction of `φ` to the elements that are integral over the coordinate ring. Its values
are holomorphic functions on the cover, since the ring of these is integrally closed. -/
noncomputable def integralMap : integralClosure M.ring L →ₐ[M.ring] B.p.holomorphic :=
  let ι := IsScalarTower.toAlgHom M.ring B.p.holomorphic B.p.Meromorphic
  let φ' := (φ.restrictScalars M.ring).comp (integralClosure ..).val
  have mem (x) : φ' x ∈ ι.range :=
    IsIntegrallyClosed.isIntegral_iff.1 ((integralClosure.isIntegral x).map φ').tower_top
  (AlgEquiv.ofInjective ι (IsFractionRing.injective ..)).symm.toAlgHom.comp (φ'.codRestrict _ mem)

theorem toMeromorphic_integralMap : B.p.toMeromorphic (integralMap φ x) = φ x :=
  congrArg Subtype.val ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom M.ring _ B.p.Meromorphic)
    (IsFractionRing.injective ..)).apply_symm_apply _)

theorem integralMap_eq_smul {h : B.group} (eq : φ x' = h • φ x) :
    integralMap φ x' = h • integralMap φ x := IsFractionRing.injective _ B.p.Meromorphic <| by
  simpa only [algebraMap.smul', toMeromorphic_integralMap]

/-- If `h` takes `φ x` to `φ x'`, then the function of `x'` at `h y` is the function of `x` at
`y`. -/
theorem integralMap_apply_smul {h : B.group} (eq : φ x' = h • φ x) (y : B.Y) :
    (integralMap φ x').1 (h • y) = (integralMap φ x).1 y :=
  congr(($(integralMap_eq_smul φ eq)).1 _).trans (congrArg _ (inv_smul_smul h y))

/-- Integral elements have moderate growth, by Cauchy's bound for the roots of a polynomial. -/
theorem integralMap_mem_moderateGrowth : (integralMap φ x).1 ∈ B.p.moderateGrowth := by
  obtain ⟨n, c, cauchy⟩ := ((integralClosure.isIntegral x).map (integralMap φ)).exists_norm_le ℂ
  have le (y) : ‖(integralMap φ x).1 y‖ ≤ ∑ i ∈ .range n, ‖B y (c i)‖ :=
    cauchy (B.p.holomorphic.eval y).toRingHom
  exact ⟨(integralMap φ x).2,
    (IsPolyBounded.sum fun i _ ↦ (B.apply_mem_moderateGrowth _).2.norm).of_le (.of_forall le)⟩

/-- **Algebraic functions pull back.** Let `θ` map the holomorphic functions on the cover to a field
`P` over `K`, equivariantly for a map `π` to the fundamental group; think of the composition with a
map of covers whose image is Zariski dense. A normal extension `L` of `K` in the meromorphic
functions embeds in `P`, and `h` fixes it there if and only if `π h` fixes it. -/
theorem exists_algHom_comap [Normal K L] {P H : Type} [Field P] [Algebra K P] [Group H]
    [MulSemiringAction H P] {π : H → B.group}
    (θ : B.p.holomorphic →ₐ[M.ring] P) (smul_θ : ∀ h f, h • θ f = θ (π h • f)) :
    ∃ χ : L →ₐ[K] P, ∀ h, (∀ x, h • χ x = χ x) ↔ ∀ x, π h • φ x = φ x := by
  -- Extend `θ ∘ φ` from the integral elements. Let `π h` act on `L` by `s`.
  let χ := galLift K L P (θ.comp (integralMap φ))
  have extension (x : integralClosure M.ring L) : χ x = θ (integralMap φ x) :=
    galLift_algebraMap_apply K L P _ x
  refine ⟨χ, fun h ↦ forall_congr' fun x ↦ ?_⟩
  obtain ⟨q, φ_eq⟩ := φ.exists_monoidHom_apply_eq_smul B.group
  let s := (q (π h)).toAlgHom
  -- Then `h` acts by `s` too: on the integral elements, hence on their quotients.
  have integral (x : integralClosure M.ring L) :=
    calc χ (s x) = θ (integralMap φ ⟨s x, x.2.map (s.restrictScalars _)⟩) := extension ⟨_, _⟩
      _ = h • χ x := by rw [integralMap_eq_smul φ (φ_eq _ x), ← smul_θ, extension]
  have := IsIntegralClosure.isLocalization M.ring K L (integralClosure M.ring L)
  have same : (χ.comp s : L →+* P) = (MulSemiringAction.toRingHom H P h).comp χ :=
    this.ringHom_ext _ (RingHom.ext integral)
  have χ_eq : χ (q (π h) x) = h • χ x := congr($same x)
  rw [← φ_eq, ← χ_eq]
  exact χ.injective.eq_iff.trans φ.injective.eq_iff.symm

variable [Algebra.IsAlgebraic K L] [Algebra k L] [IsScalarTower k K L]

open Complex Filter meromorphicGerms Topology in
/-- **Arcs extend to unramified fields.** Let `τ` lift the arc `c` on the model in the coordinate
`ζ = log s`, and let a turn of `s` act by an `h` that fixes `L`. Then the values along `τ` of the
integral elements of `L` define an arc, with the same parameter, whose expansions extend those
along `c`. -/
theorem exists_arc_of_smul_eq {c : Arc M.ring} {h : B.group} {τ}
    (lift : IsArcLift B c.point h τ) (fixed : ∀ x, h • φ x = φ x) :
    ∃ c' : Arc ((integralClosure M.ring L).restrictScalars k),
      c'.germ.comp (IsScalarTower.toAlgHom k K L) = c.germ ∧
        ∀ ζ x, c'.point (exp ζ) x = (integralMap φ x).1 (τ ζ) := by
  -- The values `e y` of the integral elements are single valued and moderate along the lift. So
  -- they are meromorphic in `s`, and have germs `χ`.
  let A := integralClosure M.ring L
  let e (y : B.Y) : A →ₐ[k] ℂ :=
    ((B.p.holomorphic.eval y).restrictScalars k).comp ((integralMap φ).restrictScalars k)
  have invariant (y) : e (h • y) = e y :=
    AlgHom.ext fun x ↦ integralMap_apply_smul φ (fixed x).symm y
  have base : IsArcLift B.p (M.etale.domain ∘ c.point) h.1 τ :=
    lift.map continuous_id (funext B.branch.apply_eq).symm fun _ ↦ rfl
  have meromorphic (x : A) : MeromorphicAt (fun s ↦ e (τ (log s)) x) 0 :=
    base.meromorphicAt (f := (e · x)) (fun l ↦ (c.represents _).meromorphicAt)
      (integralMap_mem_moderateGrowth φ) fun y ↦ AlgHom.congr_fun (invariant y) x
  obtain ⟨χ, hχ : ∀ x, (χ x).val.HasSumNearZero fun s ↦ e (τ (log s)) x⟩ :=
    exists_algHom_represents meromorphic
  -- A regular function has the same values along `τ` and along `c`, hence the same germ.
  have values (a : M.ring) :
      (fun s ↦ e (τ (log s)) (algebraMap _ A a)) =ᶠ[𝓝[≠] 0] (c.point · a) := by
    simpa [e] using! lift.eventuallyEq_log.fun_comp (· a)
  have regular (a : M.ring) : χ (algebraMap _ A a) = c.germ a :=
    eq_of_eventuallyEq (hχ _) (c.represents a) (values a)
  -- So `χ` extends to a map `η` on `L` over `K`, where `K` acts on germs through `c`.
  let := c.germ.toAlgebra
  let η : L →ₐ[K] meromorphicGerms := galLift K L _ (AlgHom.mk χ.toRingHom regular)
  have extension (x : A) : η x = χ x := galLift_algebraMap_apply K L _ _ x
  let c' : Arc (A.restrictScalars k) :=
    { point := e ∘ τ ∘ log
      germ := η.restrictScalars k
      represents := by simpa only [← extension] using! hχ }
  have single_valued (ζ) : c'.point (exp ζ) = e (τ ζ) := congrFun (lift.comp_log_exp invariant) ζ
  exact ⟨c', AlgHom.ext η.commutes, fun ζ ↦ AlgHom.congr_fun (single_valued ζ)⟩

variable [IsAlgClosed k]

/-- **Extension of constants.** If `k` is algebraically closed, `φ` takes each family in `L` that is
linearly independent over `k` to a family that is linearly independent over `ℂ`. -/
theorem linearIndependent_comp {ι : Type} {a : ι → L} (ha : LinearIndependent k a) :
    LinearIndependent ℂ (φ ∘ a) := by
  -- The values of the coordinates fill an open set, so they satisfy no equation over `ℂ`.
  have coordinates : AlgebraicIndependent ℂ (algebraMap _ B.p.holomorphic ∘ M.coord) := by
    refine algebraicIndependent_iff.2 fun P zero ↦ by_contra fun ne ↦ ?_
    have vanishes (z) : P.eval (B.p z) = 0 := by
      simpa [MvPolynomial.comp_aeval_apply, ← B.branch.apply_eq] using!
        congr(B.p.holomorphic.eval z $zero)
    obtain ⟨z, off⟩ := ((P.dense_eval_ne_zero ne).preimage B.p.isOpenMap).nonempty
    exact off (vanishes z)
  -- Hence `L` and `ℂ` are linearly disjoint over `k`.
  let χ := φ.restrictScalars k
  have free : AlgebraicIndependent ℂ (χ ∘ algebraMap K L ∘ ξ) := by
    simpa [χ, comp_def, ← B.algebraMap_coe] using! coordinates.map'
      (f := IsScalarTower.toAlgHom ℂ _ B.p.Meromorphic) (IsFractionRing.injective ..)
  have disjoint : χ.fieldRange.LinearDisjoint ℂ :=
    linearDisjoint_of_algebraicIndependent M.isTranscendenceBasis.algebraMap_comp free
  simpa [comp_def, χ] using
    disjoint.linearIndependent_left (ha.map' _ χ.equivFieldRange.toLinearEquiv.ker)

end ComplexPoint.Cover
