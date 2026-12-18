import Lib.Complex.Holomorphic.Section
import Lib.Complex.Variety.Etale
import Lib.Elimination.Derivation.Tangent
import Lib.Elimination.Arithmetic.HeightBound
import Lib.Valuation.Place.Chevalley

/-!
# Spreading out with bounds

This file spreads a subset `C ⊆ ℂ^ι` out over `ℤ`, using only equations of bounded degree and
height. An integer polynomial has *size* `g` if its degree is at most `g` and its `ℓ¹`-norm at most
`2 ^ g` (`PolySizeLE`). The *spread* of `C` is the zero set of the integer polynomials of size `g`
that vanish on `C`. If some coordinates are constant on `C`, with values `a`, the spread is a family
of varieties over the space of these coordinates, and `C` lies in the fibre over `a`. Sizes are
terms `τ u` of a fast growing sequence (`GrowthScale`); bounds lose a fixed number of steps in `u`.

The file shows that spreads of cones are cones and that their finite projections stay finite on
nearby fibres (`exists_norm_le_mul_norm_comp`). The fibres of a coordinate projection of the spread
are fibres of one holomorphic map (`equationMap`), which is an immersion where the projection
is unramified (`UnramifiedOver`). Used in `Lib.Elimination.Specialization.Moved` and
`New.Shimura.SmallForms.Deformation`.

Reference: EGA IV §8 (no bounds).
-/

open Set Topology Filter MvPolynomial

namespace Size

variable {μ ι κ : Type} {τ : GrowthScale} {u g g' : ℕ} {C : Set (ι → ℂ)} {C' : Set (κ → ℂ)}
  {x z v : ι → ℂ} {d : ι → ℕ}

variable (g C) in
/-- The integer polynomials of size `g` (degree at most `g`, `ℓ¹`-norm at most `2 ^ g`) that vanish
on `C`: the part of bounded size of the ideal of `C` over `ℤ`. -/
def smallEquations : Set (MvPolynomial ι ℤ) := {P | PolySizeLE g P ∧ ∀ x ∈ C, aeval x P = 0}

variable (g C) in
/-- The *spread* of `C`: the common zeros of the integer polynomials of size `g` that vanish on `C`.
It is the Zariski closure over `ℤ` with only the equations of size `g`. For example, if `g ≥ 2`, the
line of the points `(π, t, π t)` spreads to the surface `x₂ = x₀ x₁`, the family of the lines of all
slopes through the origin of the plane. -/
def spread : Set (ι → ℂ) := {z | ∀ P ∈ smallEquations g C, aeval z P = 0}

theorem subset_spread : C ⊆ spread g C := fun x hx _ hP ↦ hP.2 x hx

/-- Let `x` and `z` satisfy the same integer equations of size `g`, and let `g' ≤ g`. Then `x` lies
on `spread g' C` if and only if `z` does. -/
theorem SameSmallRelations.mem_spread_iff (alike : SameSmallRelations g (pairs x z)) (le : g' ≤ g) :
    x ∈ spread g' C ↔ z ∈ spread g' C :=
  forall₂_congr fun P hP ↦ sameSmallRelations_pairs_iff_aeval_eq_zero.1 alike P (hP.1.mono le)

/-- A map from `C` to `C'` given by integer polynomials of size `τ u` sends `spread (τ (u + 2)) C`
to `spread (τ u) C'`. The two steps bound the size of a composite polynomial. -/
theorem aeval_comp_mem_spread (hz : z ∈ spread (τ (u + 2)) C)
    {φ : κ → MvPolynomial ι ℤ} (small : ∀ o, PolySizeLE (τ u) (φ o))
    (maps : ∀ x ∈ C, aeval x ∘ φ ∈ C') : aeval z ∘ φ ∈ spread (τ u) C' := by
  -- If `P` is a small equation of `C'`, then `P(φ)` is a small equation of `C`.
  intro P hP
  have value (x : ι → ℂ) : aeval x (bind₁ φ P) = aeval (aeval x ∘ φ) P := aeval_bind₁ ..
  have size : bind₁ φ P ∈ smallPolyValues (τ (u + 2)) (range X) :=
    mem_smallPolyValues_trans (hP.1.aeval_mem φ) (by small)
  have equation : bind₁ φ P ∈ smallEquations (τ (u + 2)) C :=
    ⟨mem_smallPolyValues_range_X.1 size, fun x hx ↦ (value x).trans (hP.2 _ (maps x hx))⟩
  rw [← value, hz _ equation]

/-- **Equations with coefficients in `ℤ[a]`.** Let the coordinates `e` have the values `a` on `C`.
Let `F` be a polynomial of size `g` over `ℤ[a]` in the coordinates that `m` selects, zero on `C`.
Then `F` vanishes at each solution `z` of the equations of size `g` of `C` that has `a` at the
coordinates `e`. The solution may lie in any `ℂ`-algebra; the dual numbers give tangent vectors. -/
theorem aeval_eq_zero_of_mem_smallPolysOver {R : Type} [CommRing R] [Algebra ℂ R] {z : ι → R}
    (solves : ∀ P ∈ smallEquations g C, aeval z P = 0) {e : μ → ι} {a} {m : κ → ι} {F}
    (small : F ∈ smallPolysOver g (range a) κ) (fixed : ∀ x ∈ C, x ∘ e = a)
    (zero : ∀ x ∈ C, aeval (x ∘ m) F = 0) (const : z ∘ e = algebraMap ℂ R ∘ a) :
    aeval (z ∘ m) F = 0 := by
  -- Write `F = P (·, a)` with an integer polynomial `P`. Then `Q = P (X_m, X_e)` vanishes on `C`.
  rw [smallPolysOver, union_comm, ← range_comp, ← Sum.elim_range] at small
  obtain ⟨P, hP, rfl⟩ := mem_smallPolyValues_range.1 small
  let Q := rename (Sum.elim m e) P
  have hQ : Q ∈ smallEquations g C := ⟨polySizeLE_rename hP _, fun x hx ↦ by
    rw [aeval_rename, Sum.comp_elim, fixed x hx]
    exact (aeval_sumElim P a _).trans (zero x hx)⟩
  calc _ = aeval (Sum.elim (z ∘ m) (algebraMap ℂ R ∘ a)) P := (aeval_sumElim ..).symm
    _ = aeval z Q := by rw [aeval_rename, Sum.comp_elim, const]
    _ = 0 := solves Q hQ

/-- The spread of a weighted cone is a weighted cone. -/
theorem weightedSMul_mem_spread (cone : ∀ c ≠ 0, MapsTo (weightedSMul d c) C C) :
    ∀ c ≠ 0, MapsTo (weightedSMul d c) (spread g C) (spread g C) := fun c hc z hz P hP ↦ by
  -- As `P` vanishes on the orbits of the points of `C`, its homogeneous components are equations
  -- too. So they vanish at `z`.
  have equation (l) : weightedHomogeneousComponent d l P ∈ smallEquations g C :=
    ⟨hP.1.weightedHomogeneousComponent l, fun x hx ↦
      aeval_weightedSMul_eq_zero_iff.1 (fun c hc ↦ hP.2 _ (cone c hc hx)) l⟩
  exact aeval_weightedSMul_eq_zero_iff.2 (fun l ↦ hz _ (equation l)) c hc

variable [Fintype ι] {m : κ → ι}

/-- Any union, finite or not, of spreads of one size `g` is closed. -/
theorem isClosed_iUnion_spread {β : Type} (C : β → Set (ι → ℂ)) :
    IsClosed (⋃ b, spread g (C b)) := by
  -- There are finitely many polynomials of size `g`, so finitely many different spreads.
  have few : (range fun b ↦ spread g (C b)).Finite :=
    (finite_setOf_polySizeLE.finite_subsets.image fun E ↦ {z | ∀ P ∈ E, aeval z P = 0}).subset
      (range_subset_iff.2 fun b ↦ ⟨smallEquations g (C b), fun _ ↦ And.left, rfl⟩)
  -- Each is an intersection of zero sets.
  have closed (b) : IsClosed (spread g (C b)) := by
    simp only [spread, ofPred_forall]
    exact isClosed_biInter fun P _ ↦ isClosed_eq (ComplexPoint.continuous_aeval P) continuous_const
  exact few.isClosed_sUnion (forall_mem_range.2 closed)

open Metric in
/-- **Finite projections of cones stay finite on nearby fibres, uniformly.** Let `C b` be a family
of cones, and `S b` the spread of size `g` of `{a} × C b`. Let `x = 0` be the only point with
`(a, x) ∈ S b` and `x ∘ m = 0`. Then there is one number `M > 0` such that, for all `a'` near `a`
and all `b`, every `(a', x) ∈ S b` has `‖x‖ ≤ M ‖x ∘ m‖`. -/
theorem exists_norm_le_mul_norm_comp [Fintype μ] [Fintype κ] {β : Type} {C : β → Set (ι → ℂ)}
    {a : μ → ℂ} (finite : ∀ b x, Sum.elim a x ∈ spread g (Sum.elim a '' C b) → x ∘ m = 0 → x = 0)
    (cone : ∀ b, ∀ c ≠ (0 : ℂ), ∀ x ∈ C b, c • x ∈ C b) :
    ∃ M > 0, ∀ᶠ a' in 𝓝 a, ∀ b x,
      Sum.elim a' x ∈ spread g (Sum.elim a '' C b) → ‖x‖ ≤ M * ‖x ∘ m‖ := by
  let S (b) := spread g (Sum.elim a '' C b)
  -- The set `K` of `(ε, a', x)` with `x` over `a'` and `‖x ∘ m‖ ≤ ε` is closed. It misses the unit
  -- sphere over `(0, a)`, which is compact, so over all `(ε, a')` near `(0, a)`.
  let K := {((ε, a'), x) : (ℝ × _) × _ | Sum.elim a' x ∈ ⋃ b, S b ∧ ‖x ∘ m‖ ≤ ε}
  have closed : IsClosed K :=
    ((isClosed_iUnion_spread _).preimage
      (Homeomorph.sumArrowHomeomorphProdArrow.symm.continuous.comp
        (continuous_snd.prodMap continuous_id))).and (isClosed_le (by fun_prop) (by fun_prop))
  have misses (x) (hx : x ∈ sphere 0 1) : ((0, a), x) ∉ K := fun ⟨mem, le⟩ ↦
    have ⟨b, mem⟩ := mem_iUnion.1 mem
    ne_of_mem_sphere hx one_ne_zero (finite b x mem (norm_le_zero_iff.1 le))
  have tube : ∀ᶠ q in 𝓝 (0, a), ∀ x ∈ sphere 0 1, (q, x) ∉ K :=
    (isCompact_sphere ..).eventually_forall_of_forall_eventually
      (closed.compl_mem_nhds <| misses · ·)
  obtain ⟨ε, pos, near⟩ := tube.curry_nhds.exists_gt
  -- The fibres are cones. Scale a counterexample to the sphere.
  have scale (c : ℂ) (a' : μ → ℂ) (x : ι → ℂ) :
      Sum.elim a' (c • x) = weightedSMul (Sum.elim 0 1) c (Sum.elim a' x) :=
    funext (by simp [weightedSMul])
  have smul_mem {c : ℂ} (ne : c ≠ 0) {b a' x} (mem : Sum.elim a' x ∈ S b) :
      Sum.elim a' (c • x) ∈ S b :=
    scale .. ▸ weightedSMul_mem_spread
      (fun c hc ↦ mapsTo_image_iff.2 fun y hy ↦ ⟨_, cone b c hc y hy, scale ..⟩) c ne mem
  refine ⟨ε⁻¹, inv_pos.2 pos, near.mono fun a' off b x mem ↦ ?_⟩
  refine (le_inv_mul_iff₀ pos).2 (le_of_not_gt fun lt ↦ ?_)
  have x_pos : 0 < ‖x‖ := norm_pos_iff.2 fun zero ↦ by simp [zero] at lt
  refine off ((‖x‖⁻¹ : ℂ) • x) (by simp [norm_smul, x_pos.ne'])
    ⟨mem_iUnion_of_mem b (smul_mem (by simp [x_pos.ne']) mem), ?_⟩
  simpa [Pi.smul_comp, norm_smul, field, mul_comm] using lt.le

noncomputable instance : Fintype (smallEquations g C) :=
  (finite_setOf_polySizeLE.subset fun _ ↦ And.left).fintype

variable (g C m) in
/-- The map that sends `z` to the values at `z` of all equations of size `g` of `C`, paired with the
coordinates of `z` that `m` selects. So `z` maps to `(0, q)` if and only if it lies on `spread g C`
and `z ∘ m = q` (`equationMap_eq`). It puts the projection of the spread into the form that the
implicit function theorem needs. -/
noncomputable def equationMap (z : ι → ℂ) : (smallEquations g C → ℂ) × (κ → ℂ) :=
  ((aeval z ·.1), z ∘ m)

omit [Fintype ι] in
@[simp] theorem equationMap_eq {q} : equationMap g C m z = (0, q) ↔ z ∈ spread g C ∧ z ∘ m = q := by
  simp [equationMap, spread, funext_iff (f := fun _ : smallEquations g C ↦ _)]

variable [Fintype κ]

theorem analyticAt_equationMap : AnalyticAt ℂ (equationMap g C m) z :=
  have coord := analyticAt_pi_iff.1 analyticAt_id
  .prod (.pi fun _ ↦ .aeval_mvPolynomial coord _) (.pi (coord <| m ·))

variable (g C m) in
/-- The vector `v` is *tangent at `z` to the fibre* of `spread g C` over the coordinates that `m`
selects: each equation of size `g` of `C` has derivative zero at `z` along `v`, and `v ∘ m = 0`. -/
def IsTangentToFibre (z v : ι → ℂ) : Prop :=
  (∀ P ∈ smallEquations g C, derivAlong z v P = 0) ∧ v ∘ m = 0

omit [Fintype κ] in
/-- **Tangent vectors and equations with coefficients in `ℤ[a]`.** Let the coordinates `m` have the
values `a` on `C`, and let `F` be a polynomial of size `g` over `ℤ[a]` that vanishes on `C`. Then
`F` has derivative zero at a point of `C` along each vector tangent to the fibre over `m`. -/
theorem IsTangentToFibre.derivAlong_eq_zero_of_mem_smallPolysOver
    (tangent : IsTangentToFibre g C m z v) (hz : z ∈ C) {a} {F : MvPolynomial ι ℂ}
    (small : F ∈ smallPolysOver g (range a) ι) (fixed : ∀ x ∈ C, x ∘ m = a)
    (zero : ∀ x ∈ C, aeval x F = 0) : derivAlong z v F = 0 := by
  -- The point `x = z + ε v` over the dual numbers solves the small equations of `C`, and it has `a`
  -- at the coordinates `m`. So `F` vanishes at `x`.
  let x (i) : DualNumber ℂ := (z i, v i)
  obtain ⟨tangent, fixes⟩ := tangent
  have solves (P) (hP : P ∈ smallEquations g C) : aeval x P = 0 :=
    aeval_dualNumber_eq_zero.2 ⟨hP.2 z hz, tangent P hP⟩
  have above : x ∘ m = algebraMap ℂ _ ∘ a :=
    funext fun j ↦ TrivSqZeroExt.ext (congrFun (fixed z hz) j) (congrFun fixes j)
  have root : aeval x F = 0 :=
    aeval_eq_zero_of_mem_smallPolysOver solves (m := id) small fixed zero above
  exact (aeval_dualNumber_eq_zero.1 root).2

/-- The differential of `equationMap g C m` at `z` kills exactly the vectors tangent to the
fibre. -/
theorem fderiv_equationMap_eq_zero :
    fderiv ℂ (equationMap g C m) z v = 0 ↔ IsTangentToFibre g C m z v := by
  -- Differentiate each component: `v` maps to the derivatives of the equations and to `v ∘ m`.
  have chain : HasFDerivAt (equationMap g C m) _ z :=
    (hasFDerivAt_pi.2 fun _ ↦ hasFDerivAt_aeval _ z).prodMk
      (hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_apply (m j) z)
  have value : fderiv ℂ (equationMap g C m) z v = ((derivAlong z v ·.1), v ∘ m) := by
    ext <;> simp [chain.fderiv]
  simp [value, IsTangentToFibre, funext_iff]

/-- If a differentiable map `p` stays in one fibre of `spread g C` over the coordinates `m`, then
its derivatives are tangent to the fibre. -/
theorem isTangentToFibre_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E → ι → ℂ}
    {t q} (hp : DifferentiableAt ℂ p t) (stays : ∀ᶠ x in 𝓝 t, p x ∈ spread g C ∧ p x ∘ m = q) (ξ) :
    IsTangentToFibre g C m (p t) (fderiv ℂ p t ξ) := by
  have constant : equationMap g C m ∘ p =ᶠ[𝓝 t] fun _ ↦ (0, q) :=
    stays.mono fun _ ↦ equationMap_eq.2
  have zero : fderiv ℂ (_ ∘ p) t = 0 := constant.fderiv_eq.trans (fderiv_const_apply _)
  rw [fderiv_comp _ analyticAt_equationMap.differentiableAt hp] at zero
  exact fderiv_equationMap_eq_zero.1 congr($zero ξ)

variable (g C m) in
/-- The projection of `spread g C` to the coordinates that `m` selects is *unramified* at `z`: only
the zero vector is tangent to the fibre. -/
def UnramifiedOver (z : ι → ℂ) : Prop := ∀ v, IsTangentToFibre g C m z v → v = 0

/-- Where the projection is unramified, `equationMap g C m` is an immersion. -/
theorem UnramifiedOver.injective_fderiv (unramified : UnramifiedOver g C m z) :
    Function.Injective (fderiv ℂ (equationMap g C m) z) :=
  (injective_iff_map_eq_zero _).2 fun v zero ↦ unramified v (fderiv_equationMap_eq_zero.1 zero)

/-- **An unramified projection is locally injective.** Near a point at which `spread g C` is
unramified over the coordinates `m`, its points are determined by these coordinates. -/
theorem UnramifiedOver.exists_injOn (unramified : UnramifiedOver g C m z) :
    ∃ N ∈ 𝓝 z, InjOn (· ∘ m) (N ∩ spread g C) := by
  obtain ⟨N, hN, injOn : InjOn (equationMap g C m) N⟩ :=
    analyticAt_equationMap.exists_injOn unramified.injective_fderiv
  exact ⟨N, hN, fun x hx y hy same ↦ injOn hx.1 hy.1
    ((equationMap_eq.2 ⟨hx.2, same⟩).trans (equationMap_eq.2 ⟨hy.2, rfl⟩).symm)⟩

omit [Fintype κ] in
/-- **Tangency is an algebraic condition.** Let the number of coordinates be at most `τ u`, and let
`y` and `w` satisfy the same equations of size `τ (u + 30)`. Then `y ∘ j'` is tangent at `y ∘ j` to
the fibre of `spread (τ u) C` over `m` if and only if `w ∘ j'` is tangent to it at `w ∘ j`. -/
theorem SameSmallRelations.isTangentToFibre_iff {y w : μ → ℂ}
    (alike : SameSmallRelations (τ (u + 30)) (pairs y w)) (card : Fintype.card ι ≤ τ u)
    (j j' : ι → μ) :
    IsTangentToFibre (τ u) C m (y ∘ j) (y ∘ j') ↔ IsTangentToFibre (τ u) C m (w ∘ j) (w ∘ j') := by
  -- Both conditions, to fix the coordinates `m` and to keep the equations, are small equations.
  have fixes : (y ∘ j') ∘ m = 0 ↔ (w ∘ j') ∘ m = 0 :=
    funext_iff.trans ((forall_congr' fun l ↦ alike.eq_zero_iff ⟨_, rfl⟩).trans funext_iff.symm)
  have solves (P) (hP : P ∈ smallEquations (τ u) C) :
      derivAlong (y ∘ j) (y ∘ j') P = 0 ↔ derivAlong (w ∘ j) (w ∘ j') P = 0 :=
    (alike.mono (by small) le_rfl).derivAlong_eq_zero_iff card hP.1 (⟨j ·, rfl⟩) (⟨j' ·, rfl⟩)
  exact and_congr (forall₂_congr solves) fixes

end Size
