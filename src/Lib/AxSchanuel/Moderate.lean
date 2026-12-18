import Lib.AxSchanuel.Orbit
import Lib.Complex.Multivalued.Growth
import Lib.Complex.Multivalued.Siegel
import Lib.Hermitian.HodgeSystem.CoverLift

/-!
# Quotients of functions of moderate growth on a covering space

This file supplies the ring of functions in which the Ax–Schanuel theorem is proved. Let `Y` be the
universal covering of the complement of a hypersurface `Δ = 0` in `ℂ^σ`, with projection `ξ` to
`ℂ^σ`, and `G` a group of finite index in the monodromy group (`deck p`). A holomorphic
function on `Y` has *moderate growth* if it is bounded by a power of the exhaustion
`2 + ‖ξ‖ + 1 / |Δ(ξ)|`.

By Cauchy's estimate the holomorphic quotients of functions of moderate growth (`moderateQuotients`)
form a differential ring, on which `G` acts. By Siegel's theorem more than `card σ` invariant
fractions are algebraically dependent (`not_algebraicIndependent_of_invariant`). Together with the
restriction to a patch (a holomorphic image of a domain) whose projection is Zariski dense, these
facts are the algebraic data of `Lib.AxSchanuel.Orbit` (`IsDensePatch.densePatch`). The file is read
by `Lib.AxSchanuel.Closure` and `Lib.AxSchanuel.Main`.

Reference: Siegel, Meromorphe Funktionen auf kompakten analytischen Mannigfaltigkeiten, 1955.
-/

open Filter MvPolynomial Set Topology

noncomputable section

/-! ### Taylor's theorem on Riemann domains -/

namespace RiemannDomain

variable {Y E ι : Type} [TopologicalSpace Y] [ConnectedSpace Y] [NormedAddCommGroup E]
  [NormedSpace ℂ E] (p : RiemannDomain Y E) (v : Module.Basis ι ℂ E)

/-- **Taylor's theorem** on a connected Riemann domain. Let `S` be a set of holomorphic functions
that vanish at `x`. If `S` is stable under the derivatives along a basis `v`, then all its members
are zero. -/
theorem isTaylorPoint (x : Y) :
    Derivation.IsTaylorPoint (fun i => p.derivation (v i)) (p.holomorphic.eval x) := by
  -- On the sheet through `x` the members of `S` give germs `g b` that vanish at `p x` and are
  -- stable under derivatives, so they are zero. The identity theorem concludes.
  intro S stable a ha
  let g (b : S) := b.1.1 ∘ p.sheet x
  have zero (b) : g b (p x) = 0 := by simpa [g] using (stable b b.2).1
  have derivative (b i) : ∃ b', (_root_.fderiv ℂ (g b) · (v i)) =ᶠ[𝓝 (p x)] g b' :=
    ⟨⟨_, (stable b b.2).2 i⟩, (p.eventually_fderiv_eq ℂ b.1.1 x).symm.fun_comp (· (v i))⟩
  have germ : g ⟨a, ha⟩ =ᶠ[𝓝 (p x)] 0 :=
    SeveralVariables.eventuallyEq_zero_of_stable_fderiv v (fun b ↦ b.1.2 x) zero derivative _
  have near : ∀ᶠ y in 𝓝 x, a.1 y = 0 := p.eventually_nhds_iff_eventually_sheet.2 germ
  exact Subtype.ext (funext (a.2.eq_of_eventually_eq near))

end RiemannDomain

namespace UniversalCover

variable {σ : Type} [Fintype σ] {p : UniversalCover σ} {G : Subgroup (deck p)} {f : p.Y → ℂ}

/-! ### Quotients of functions of moderate growth -/

variable (p) in
/-- The quotients of functions of moderate growth: the algebra of holomorphic functions `a` on the
cover such that `d` and `d * a` have moderate growth for some `d` that is not a zero divisor. They
are the analogue, for polynomial growth, of Nevanlinna's functions of bounded type. -/
def moderateQuotients : Subalgebra ℂ p.holomorphic :=
  let S := p.moderateGrowth.comap p.holomorphic.val
  S.saturation (S.toSubmonoid ⊓ nonZeroDivisors _) inf_le_left

/-- A function of moderate growth is a quotient of such functions. -/
theorem mem_moderateQuotients_of_mem (hf : f ∈ p.moderateGrowth) :
    ⟨f, hf.1⟩ ∈ p.moderateQuotients :=
  Subalgebra.le_saturation (H := inf_le_left) hf

/-- The quotients of functions of moderate growth are closed under differentiation in any direction
`v`. -/
theorem derivation_mem_moderateQuotients (v : σ → ℂ) :
    ∀ a ∈ p.moderateQuotients, p.derivation v a ∈ p.moderateQuotients :=
  (p.derivation v).apply_mem_saturation inf_le_left fun _ ha =>
    p.fderiv_mem_moderateGrowth ha v

/-- A holomorphic function `a` is a quotient of functions of moderate growth if and only if `d` and
`d * a` have moderate growth for some `d ≠ 0`. -/
theorem mem_moderateQuotients_iff {a : p.holomorphic} : a ∈ p.moderateQuotients ↔
    ∃ d ≠ (0 : p.holomorphic), d.1 ∈ p.moderateGrowth ∧ (d * a).1 ∈ p.moderateGrowth := by
  simp [moderateQuotients, and_assoc, and_left_comm, -Subtype.exists]

/-- The translate of a quotient of functions of moderate growth is again such a quotient. -/
instance : IsInvariantSubring (deck p) p.moderateQuotients.toSubring where
  smul_mem γ _ ha :=
    -- The translate of a denominator `d` is a denominator.
    have ⟨d, ne, hd, mem⟩ := mem_moderateQuotients_iff.1 ha
    mem_moderateQuotients_iff.2 ⟨γ • d, (smul_ne_zero_iff_ne γ).2 ne,
      p.comp_smul_mem_moderateGrowth hd γ⁻¹, p.comp_smul_mem_moderateGrowth mem γ⁻¹⟩

/-- The covering group acts on the quotients of functions of moderate growth by
`(γ • a) x = a (γ⁻¹ • x)`. -/
instance : MulSemiringAction (deck p) p.moderateQuotients :=
  IsInvariantSubring.toMulSemiringAction _ p.moderateQuotients.toSubring

instance : SMulCommClass (deck p) ℂ p.moderateQuotients := ⟨fun _ _ _ => rfl⟩

/-! ### Invariant quotients are algebraic -/

/-- Finitely many quotients `f i` of functions of moderate growth (`moderateQuotients`) have a
common denominator `δ ≠ 0`: the products `δ * f i` grow at most polynomially in the norm of the
projection `p` to `ℂ^σ`, so they have no poles along `Δ = 0`. -/
theorem exists_isPolyBounded_mul {ι : Type} [Fintype ι] (f : ι → p.moderateQuotients) :
    ∃ δ ≠ (0 : p.moderateQuotients), IsPolyBounded ⊤ (fun x i => (δ * f i).1.1 x) p := by
  -- Take `δ = e Δ ^ N`: the product `e` of the denominators gives functions of moderate growth, and
  -- a power of `Δ` clears their poles.
  classical
  choose d ne hd mem using fun i => mem_moderateQuotients_iff.1 (f i).2
  let e := ∏ i, d i
  have moderate (i) : (e * f i).1 ∈ p.moderateGrowth := by
    rw [show e = _ * d i from (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm, mul_assoc]
    exact mul_mem (by simpa using prod_mem fun j _ => hd j) (mem i)
  obtain ⟨N, growth⟩ :=
    p.discr.exists_isPolyBounded_mul_pow (IsPolyBounded.pi fun i => (moderate i).2)
  let δ := e * ⟨_, p.holomorphic_aeval p.discr⟩ ^ N
  have δ_mem : δ.1 ∈ p.moderateGrowth :=
    mul_mem (by simpa [e] using prod_mem fun i _ => hd i) (pow_mem (p.eval_mem_moderateGrowth _) N)
  have δ_ne : δ ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ne i) <|
    pow_ne_zero N <| by simp [Subtype.ext_iff, _root_.funext_iff, p.eval_discr_ne_zero]
  refine ⟨⟨δ, mem_moderateQuotients_of_mem δ_mem⟩, Subtype.coe_ne_coe.1 δ_ne,
    growth.of_le (.of_forall fun x => ?_)⟩
  rw [mul_comm ‖_‖, ← norm_pow, ← norm_smul]
  simp [δ, Pi.smul_def, mul_assoc, mul_left_comm]

/-- Finitely many fractions of `moderateQuotients` are the ratios `y (some i) / y none` of a tuple
`y` of functions of polynomial growth in the norm of the projection `p`. -/
theorem exists_isPolyBounded_mul_eq {ι : Type} [Fintype ι]
    (f : ι → FractionRing p.moderateQuotients) : ∃ y : Option ι → p.moderateQuotients,
      y none ≠ 0 ∧ IsPolyBounded ⊤ (fun x o => (y o).1.1 x) p ∧
        ∀ i, f i * algebraMap _ _ (y none) = algebraMap _ _ (y (some i)) := by
  -- Take a common denominator, `f i = a i / b`, and multiply the tuple `(b, a)` by some `δ`.
  obtain ⟨⟨b, hb⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors p.moderateQuotients) f
  choose a ha using integral
  obtain ⟨δ, δ_ne, slow⟩ := exists_isPolyBounded_mul fun o : Option ι => o.elim b a
  refine ⟨_, mul_ne_zero δ_ne (nonZeroDivisors.ne_zero hb), slow, fun i => ?_⟩
  simp only [Option.elim, map_mul, ha, Algebra.smul_def b, mul_comm, mul_left_comm]

open scoped Monodromy in
/-- **Siegel's theorem** for the field of fractions of `moderateQuotients` on the universal cover of
the complement of a hypersurface in `ℂ^σ`: if `G` has finite index in the monodromy group
(`deck p`), any `card σ + 1` fractions that are invariant under `G` are algebraically dependent over
`ℂ`. -/
theorem not_algebraicIndependent_of_invariant [G.FiniteIndex]
    (f : Fin (Fintype.card σ + 1) → FractionRing p.moderateQuotients)
    (invariant : ∀ i, f i ∈ FixedPoints.subfield G _) : ¬AlgebraicIndependent ℂ f := by
  -- Write `f i = y (some i) / y none`, where `y` has polynomial growth in `‖ξ‖`.
  let π := IsScalarTower.toAlgHom ℂ p.moderateQuotients (FractionRing p.moderateQuotients)
  obtain ⟨y, ne, slow, mul_eq⟩ := exists_isPolyBounded_mul_eq f
  have π_ne : π (y none) ≠ 0 := IsUnit.ne_zero <|
    IsLocalization.map_units _ (⟨_, mem_nonZeroDivisors_of_ne_zero ne⟩ : nonZeroDivisors _)
  obtain rfl : f = fun i => π (y (some i)) / π (y none) :=
    _root_.funext fun i => eq_div_of_mul_eq π_ne (mul_eq i)
  -- The ratios of the holomorphic functions `g` in this tuple are invariant.
  let g (o) : p.holomorphic := y o
  have ratios (γ : G) : ∀ i, γ.1 • g i * g none = g i * γ.1 • g none
    | none => mul_comm ..
    | some i => congrArg Subtype.val ((FractionRing.smul_div_eq_iff ne).1 (invariant i γ))
  -- So some nonzero form `Q` vanishes at `y`, and the ratios are dependent.
  obtain ⟨k, Q, Q_ne, hQ : Q.IsHomogeneous k, zero : aeval g Q = 0⟩ :=
    exists_isHomogeneous_aeval_eq_zero_of_isPolyBounded (H := G) (f := g)
      (Subtype.coe_ne_coe.2 ne) ratios slow (by simp)
  replace zero : aeval y Q = 0 :=
    Subtype.ext ((comp_aeval_apply y p.moderateQuotients.val Q).trans zero)
  have root : aeval (π <| y ·) Q = 0 := by rw [← comp_aeval_apply, zero, map_zero]
  exact fun free => Q_ne <| (algebraicIndependent_div_iff (y := (π <| y ·)) π_ne).1 free hQ root

/-! ### Patches with Zariski dense projection -/

variable {T E : Type} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {q : RiemannDomain T E} {β : C(T, p.Y)}

variable (p q β) in
/-- A dense patch: a holomorphic map `β` to the cover from a Riemann domain `q`, whose projection to
`ℂ^σ` is Zariski dense. An example is a transcendental curve, such as `t ↦ (t, exp t)` in `ℂ²`. -/
structure IsDensePatch : Prop where
  /-- The projection of the patch to `ℂ^σ` is holomorphic. -/
  holomorphic : q.Holomorphic (p ∘ β)
  /-- No nonzero polynomial vanishes on the projection of the patch. -/
  dense : vanishingIdeal ℂ (Set.range (p ∘ β)) = ⊥

/-- The **chain rule** on a patch. Along `β` the derivative in a direction `w` of `E` is a
combination of the partial derivatives on the cover, with holomorphic coefficients `c i`. -/
theorem IsDensePatch.exists_fderiv_comp_eq_sum (hβ : p.IsDensePatch q β) (w : E) :
    ∃ c : σ → q.holomorphic, ∀ (f : p.holomorphic) t,
      q.fderiv ℂ (f.1 ∘ β) t w = ∑ i, (c i).1 t * p.fderiv ℂ f.1 (β t) (Pi.basisFun ℂ σ i) := by
  -- The coefficients are the coordinates of the velocity `v` of `p ∘ β`.
  let v (t) := q.fderiv ℂ (p ∘ β) t w
  refine ⟨fun i => ⟨(v · i), (hβ.holomorphic.fderiv_apply w).map (.proj i)⟩, fun f t => ?_⟩
  have chain : q.fderiv ℂ (f.1 ∘ β) t w = p.fderiv ℂ f.1 (β t) (v t) := by
    simpa using! congr($(f.2.fderiv_comp
      ⟨β.continuous.continuousAt.comp (q.continuousAt_sheet t), hβ.holomorphic t⟩) w)
  rw [chain, ← (Pi.basisFun ℂ σ).sum_repr (v t), map_sum]
  simp

/-- The algebraic data (`DensePatch`) of a dense patch `β : T → p.Y`. Here `p` is the cover of an
open subset of `ℂ^σ`, `G` a subgroup of finite index in its monodromy group, and `q` makes the
connected space `T` a Riemann domain over the normed space `E`. The functions on the cover are the
quotients of functions of moderate growth (`moderateQuotients`), with the partial derivatives in
the coordinates of `ℂ^σ`. They are restricted to the patch by composition with `β`, and evaluated
at an arbitrary point of `T`. -/
def IsDensePatch.densePatch [ConnectedSpace T] [G.FiniteIndex] (hβ : p.IsDensePatch q β) :
    DensePatch G p.moderateQuotients q.holomorphic σ where
  ξ i := ⟨_, mem_moderateQuotients_of_mem (by simpa using p.eval_mem_moderateGrowth (X i))⟩
  partialDeriv i :=
    (p.derivation (Pi.basisFun ℂ _ i)).restrictSubalgebra _ (derivation_mem_moderateQuotients _)
  ev := .codRestrict (.pi fun t => (p.holomorphic.eval (β t)).comp p.moderateQuotients.val) _
    fun a => a.1.2.comp β.continuous hβ.holomorphic
  partialDeriv_comm i j a := Subtype.ext (Subtype.ext (funext fun _ => a.1.2.fderiv_fderiv_comm ..))
  smul_ξ γ i := Subtype.ext (Subtype.ext (funext fun x => congrFun (p.apply_smul γ.1⁻¹ x) i))
  smul_partialDeriv γ i a :=
    -- The translation by `γ⁻¹` is a map over the base, so it commutes with derivatives.
    let e : p.Branch p.toRiemannDomain := ⟨γ.1⁻¹.1, γ.1⁻¹.2⟩
    Subtype.ext (Subtype.ext (funext fun x => (e.fderiv_comp a.1.1 x _).symm))
  point := q.holomorphic.eval (Classical.arbitrary T)
  taylor := (p.isTaylorPoint _ (β _)).comp Subtype.val_injective fun _ _ => rfl
  taylor_ev S stable := by
    -- The derivatives along a basis `w` of `E` obey the chain rule, so `S` is stable under them.
    let w := Module.Free.chooseBasis ℂ E
    refine q.isTaylorPoint w _ S fun a ha => (stable a ha).imp_right fun derivative j => ?_
    obtain ⟨c, chain⟩ := hβ.exists_fderiv_comp_eq_sum (w j)
    exact derivative ⟨q.derivation (w j), c, fun f => Subtype.ext <| funext fun t => by
      simpa using! chain f t⟩
  algebraicIndependent := algebraicIndependent_iff.2 fun P zero =>
    hβ.dense.le <| Set.forall_mem_range.2 fun t => by
      simpa only [comp_aeval_apply] using! congrArg (q.holomorphic.eval t) zero
  siegel := by
    rw [Cardinal.mk_fintype]
    exact IntermediateField.trdeg_le_of_forall_not_algebraicIndependent
      not_algebraicIndependent_of_invariant

end UniversalCover
