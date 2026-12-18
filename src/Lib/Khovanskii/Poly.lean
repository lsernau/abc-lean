import Lib.Analysis.Normed.Auerbach
import Lib.Khovanskii.Basic

/-!
# Polynomials in a family of real functions

This file gives the rules of substitution and differentiation for polynomials in a family `𝒢` of
real functions on a real normed space `E`. Here `IsPoly 𝒢 d f` says that `f` is a polynomial of
degree at most `d`, with constant vector coefficients, in the members of `𝒢` and the linear forms on
`E`; `adjoin 𝒢 φ` is `𝒢` with the coordinates of a map `φ` added; `comap π 𝒢` is the pull-back along
`π`.

A polynomial in `𝒢` and `φ` is the restriction to the graph of `φ` of a polynomial in `𝒢` and new
variables (`IsPolyIn.exists_eq_comp_graph`). Maps with polynomial derivative obey the chain rule
(`HasPolyDeriv.comp`) and the quotient rule. If differentiation raises the degrees of the members of
`𝒢` by at most `α` (a Noetherian chain, such as `exp`, or `sin` and `cos`), and `E` has finite
dimension, it does so for all polynomials (`IsPolyIn.fderiv`). `Lib.Khovanskii.Curve` and
`Lib.Khovanskii.FewZeros` use these rules to count the solutions of systems of such polynomials.

Reference: Gabrielov, Vorobjov, Complexity of computations with Pfaffian and Noetherian functions,
2004, Lemma 2.5.
-/

open Set Function Module Khovanskii

variable {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {𝒢 𝒢' : FunctionFamily E} {ℋ : FunctionFamily F} {d e α : ℕ}

/-! ### Pull-backs and substitution -/

section Algebra

variable [AddCommGroup V] [Module ℝ V] {f : E → V}

namespace Khovanskii

/-- Pulling a family back along `π` and then along `ρ` is pulling it back along `π ∘ ρ`. -/
theorem comap_comap {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (ρ : G →L[ℝ] F)
    (π : F →L[ℝ] E) : comap ρ (comap π 𝒢) = comap (π ∘L ρ) 𝒢 :=
  image_image ..

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem subset_adjoin (φ : E → V) : 𝒢 ⊆ adjoin 𝒢 φ := subset_union_left

theorem isPoly_of_mem {g : ℕ × (E → ℝ)} (hg : g ∈ 𝒢) : IsPoly 𝒢 g.1 g.2 := .of_mem (.inl hg)

/-- A linear form is a polynomial of degree at most `1` in any family. -/
theorem isPoly_dual (l : Dual ℝ E) : IsPoly 𝒢 1 l := .of_mem (g := (1, l)) (.inr ⟨l, rfl⟩)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A map to a finite-dimensional space is a polynomial of degree at most `1` in any family to which
its coordinates have been adjoined. -/
theorem isPolyIn_adjoin [FiniteDimensional ℝ V] (φ : E → V) : IsPolyIn (adjoin 𝒢 φ) 1 φ :=
  let b := finBasis ℝ V
  .of_map b.equivFun.injective
    (isPolyIn_pi_iff.2 fun i => .of_mem (g := (1, _)) (.inr ⟨b.coord i, rfl⟩))

theorem isPoly_adjoin [FiniteDimensional ℝ V] (φ : E → V) : IsPoly (adjoin 𝒢 φ) 1 φ :=
  (isPolyIn_adjoin φ).mono_left (subset_adjoin id)

/-- A linear map on a finite-dimensional space is a polynomial of degree at most `1` in any
family. -/
theorem isPoly_linear [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] V) : IsPoly 𝒢 1 l :=
  (isPolyIn_adjoin id).map l

end Khovanskii

namespace IsPolyIn

/-- A polynomial in a family is a polynomial in any larger family, with the same bound for the
degree. -/
theorem of_subset (hf : IsPoly 𝒢 d f) (h𝒢 : 𝒢 ⊆ 𝒢') : IsPoly 𝒢' d f :=
  hf.mono_left (union_subset_union_left _ h𝒢)

/-- A polynomial in `𝒢` composed with a linear map is a polynomial in the pull-back of `𝒢`, with the
same bound for the degree. -/
theorem comap (hf : IsPoly 𝒢 d f) (π : F →L[ℝ] E) : IsPoly (comap π 𝒢) d fun x => f (π x) := by
  refine (hf.comp (e := 1) ?_).mono (by simp)
  rintro g (hg | ⟨l, rfl⟩)
  · simpa using! isPoly_of_mem (mem_image_of_mem _ hg)
  · exact isPoly_dual (l ∘ₗ π.toLinearMap)

/-- An ordinary polynomial of degree at most `d`, composed with a polynomial of degree at most `e`
in `ℋ`, is a polynomial of degree at most `e * d` in `ℋ`. -/
theorem comp_of_empty {ψ : F → E} (hf : IsPoly ∅ d f) (hψ : IsPoly ℋ e ψ) :
    IsPoly ℋ (e * d) fun y => f (ψ y) :=
  hf.comp (by simpa [adjoin] using hψ.map)

open MvPolynomial in
/-- A polynomial in the empty family on `ℝ ^ Λ` with real or complex values is given by a polynomial
in the coordinates. -/
theorem exists_mvPolynomial_eval_eq {Λ 𝕜 : Type} [Fintype Λ] [RCLike 𝕜] {f : (Λ → ℝ) → 𝕜}
    (hf : IsPoly ∅ d f) : ∃ F : MvPolynomial Λ 𝕜, ∀ v, F.eval ((↑) ∘ v) = f v := by
  classical
  induction hf with
  | const c => exact ⟨C c, by simp⟩
  | add _ _ hu hv =>
    obtain ⟨P, hP⟩ := hu
    obtain ⟨Q, hQ⟩ := hv
    exact ⟨P + Q, by simp [hP, hQ]⟩
  | mem_smul hg _ _ hu =>
    -- The members are the linear forms `l`; write them in the coordinates.
    obtain ⟨⟨⟩⟩ | ⟨l, rfl⟩ := hg
    obtain ⟨P, hP⟩ := hu
    let a (i) : ℝ := l (Pi.single i 1)
    have linear (v) : l v = ∑ i, v i * a i := by simpa using congrArg l (pi_eq_sum_univ' v)
    exact ⟨(∑ i, X i * C (a i : 𝕜)) * P, by simp [hP, linear, RCLike.real_smul_eq_coe_mul]⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A polynomial in the pull-backs of `𝒢` and `φ` along `π` is the restriction to the graph of
`φ ∘ π` of a polynomial in `𝒢` and new variables. -/
theorem exists_eq_comp_graph {π : F →L[ℝ] E} {φ : E → A} {f : F → V}
    (hf : IsPoly (Khovanskii.comap π (adjoin 𝒢 φ)) d f) : ∃ f' : F × A → V,
    IsPoly (Khovanskii.comap (π ∘L .fst ℝ F A) 𝒢) d f' ∧ f = fun x => f' (x, φ (π x)) := by
  induction hf with
  | const c => exact ⟨_, .const c, rfl⟩
  | add _ _ hu hv =>
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨v, hv, rfl⟩ := hv
    exact ⟨_, hu.add hv, rfl⟩
  | mem_smul hg _ le hu =>
    obtain ⟨u, hu, rfl⟩ := hu
    -- The factor is a member, a coordinate of `φ`, which becomes one of the new variable, or a
    -- coordinate of `x`.
    obtain ⟨g, hg | ⟨l, rfl⟩, rfl⟩ | ⟨l, rfl⟩ := hg
    · exact ⟨_, .mem_smul (.inl (mem_image_of_mem _ hg)) hu le, rfl⟩
    · exact ⟨_, .mem_smul (.inr ⟨l ∘ₗ .snd ℝ F A, rfl⟩) hu le, rfl⟩
    · exact ⟨_, .mem_smul (.inr ⟨l ∘ₗ .fst ℝ F A, rfl⟩) hu le, rfl⟩

end IsPolyIn

end Algebra

/-! ### Differentiation -/

namespace Khovanskii

section Calculus

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : E → V}

/-- A map has a polynomial derivative if a polynomial `f'` is its derivative at every point. -/
theorem HasPolyDeriv.of_hasFDerivAt {f' : E → E →L[ℝ] V} (deriv : ∀ x, HasFDerivAt f (f' x) x)
    (poly : IsPoly 𝒢 d f') : HasPolyDeriv 𝒢 d f :=
  ⟨fun x => (deriv x).differentiableAt, poly.congr fun x => (deriv x).fderiv.symm⟩

theorem hasPolyDeriv_id : HasPolyDeriv 𝒢 d id := .of_hasFDerivAt hasFDerivAt_id (.const _)

namespace HasPolyDeriv

variable (hf : HasPolyDeriv 𝒢 d f)
include hf

theorem mono (hde : d ≤ e) : HasPolyDeriv 𝒢 e f := ⟨hf.1, hf.2.mono hde⟩

theorem of_subset (subset : 𝒢 ⊆ 𝒢') : HasPolyDeriv 𝒢' d f := ⟨hf.1, hf.2.of_subset subset⟩

/-- The chain rule: if the derivatives of `f` at `x` and of `φ` at `f x` are polynomials in `𝒢`, so
is the derivative of `φ ∘ f`; the bounds for the degrees add. -/
theorem comp {φ : V → W} {φ' : E → V →L[ℝ] W} (deriv : ∀ x, HasFDerivAt φ (φ' x) (f x))
    (poly : IsPoly 𝒢 e φ') : HasPolyDeriv 𝒢 (e + d) fun x => φ (f x) :=
  of_hasFDerivAt (fun x => (deriv x).comp x (hf.1 x).hasFDerivAt) (poly.clm_comp hf.2)

theorem map (l : V →L[ℝ] W) : HasPolyDeriv 𝒢 d fun x => l (f x) := by
  simpa using hf.comp (fun _ => l.hasFDerivAt) (.const (d := 0) l)

theorem prodMk {g : E → W} (hg : HasPolyDeriv 𝒢 d g) : HasPolyDeriv 𝒢 d fun x => (f x, g x) :=
  ⟨hf.1.prodMk hg.1, ((hf.2.prodMk hg.2).map (ContinuousLinearMap.prodₗ ℝ).toLinearMap).congr
    fun x => ((hf.1 x).fderiv_prodMk (hg.1 x)).symm⟩

theorem comap (π : F →L[ℝ] E) : HasPolyDeriv (comap π 𝒢) d fun y => f (π y) :=
  ((hasPolyDeriv_id (d := 0)).map π).comp (fun _ => (hf.1 _).hasFDerivAt) (hf.2.comap π)

end HasPolyDeriv

open ContinuousLinearMap in
/-- The quotient rule. Let `φ = r⁻¹`, with values in a finite-dimensional algebra. If `dr` is a
polynomial of degree at most `d` in `adjoin 𝒢 φ`, that is in `𝒢` and the coordinates of `φ`, then
`dφ = -φ (dr) φ` is one of degree at most `2 + d`. -/
theorem HasPolyDeriv.inverse {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    {r φ : E → 𝔸} (hr : HasPolyDeriv (adjoin 𝒢 φ) d r) (inverse : ∀ x, r x * φ x = 1) :
    HasPolyDeriv (adjoin 𝒢 φ) (2 + d) φ := by
  -- Apply the chain rule to `φ = inverse ∘ r`; inversion has the derivative `v ↦ -φ v φ` at `r`.
  have := FiniteDimensional.completeSpace ℝ 𝔸
  have := IsArtinianRing.of_finite ℝ 𝔸
  let u (x) : 𝔸ˣ := .mkOfMulEqOne (r x) (φ x) (inverse x)
  have eq (x) : Ring.inverse (r x) = φ x := Ring.inverse_unit (u x)
  have deriv (x) : HasFDerivAt Ring.inverse (-mulLeftRight ℝ 𝔸 (φ x) (φ x)) (r x) :=
    hasFDerivAt_ringInverse (u x)
  have outer : IsPoly (adjoin 𝒢 φ) 2 fun x => mulLeftRight ℝ 𝔸 (φ x) (φ x) :=
    ((isPoly_adjoin φ).map (mulLeftRight ℝ 𝔸).toLinearMap).clm_apply (isPoly_adjoin φ)
  simpa only [eq] using hr.comp deriv outer.neg

theorem IsNoetherianChain.mono (h𝒢 : IsNoetherianChain 𝒢 d) (hde : d ≤ e) :
    IsNoetherianChain 𝒢 e :=
  fun g hg => (h𝒢 g hg).mono (by omega)

/-- The pull-back of a Noetherian chain along a linear map is a Noetherian chain of the same
degree. -/
theorem IsNoetherianChain.comap (h𝒢 : IsNoetherianChain 𝒢 α) (π : F →L[ℝ] E) :
    IsNoetherianChain (comap π 𝒢) α :=
  forall_mem_image.2 fun g hg => (h𝒢 g hg).comap π

/-- If the members of `𝒢` and a map `f` to a finite-dimensional space have derivatives that are
polynomial in `𝒢'`, so have the members of `𝒢` with `f` adjoined. -/
theorem forall_mem_adjoin [FiniteDimensional ℝ V]
    (members : ∀ g ∈ 𝒢, HasPolyDeriv 𝒢' (g.1 + α) g.2) (hf : HasPolyDeriv 𝒢' α f) :
    ∀ g ∈ adjoin 𝒢 f, HasPolyDeriv 𝒢' (g.1 + α) g.2 :=
  forall_mem_union.2
    ⟨members, forall_mem_range.2 fun l => (hf.map l.toContinuousLinearMap).mono le_add_self⟩

/-- A Noetherian chain of degree `α` remains one when a map `f` to a finite-dimensional space is
adjoined whose derivative is a polynomial of degree at most `α` in the chain and `f`. -/
theorem IsNoetherianChain.adjoin [FiniteDimensional ℝ V] (h𝒢 : IsNoetherianChain 𝒢 α)
    (hf : HasPolyDeriv (adjoin 𝒢 f) α f) : IsNoetherianChain (adjoin 𝒢 f) α :=
  forall_mem_adjoin (fun g hg => (h𝒢 g hg).of_subset (subset_adjoin f)) hf

variable [FiniteDimensional ℝ E]

/-- Let `E` have finite dimension, and let differentiation take the members of `𝒢` to polynomials in
`𝒢' ⊇ 𝒢` and raise their degrees by at most `α`. Then it does so for all polynomials in `𝒢`. -/
theorem _root_.IsPolyIn.hasPolyDeriv (hf : IsPoly 𝒢 d f)
    (members : ∀ g ∈ 𝒢, HasPolyDeriv 𝒢' (g.1 + α) g.2) (subset : 𝒢 ⊆ 𝒢' := by rfl) :
    HasPolyDeriv 𝒢' (d + α) f := by
  induction hf with
  | const c => exact .of_hasFDerivAt (hasFDerivAt_const c) (.const 0)
  | add _ _ du dv =>
    exact ⟨du.1.add dv.1, (du.2.add dv.2).congr fun x => (fderiv_add (du.1 x) (dv.1 x)).symm⟩
  | @mem_smul _ n g u hg hu le du =>
    -- The factor `g` is a member or a linear form. Apply the product rule.
    have dg : HasPolyDeriv 𝒢' (g.1 + α) g.2 := forall_mem_adjoin members hasPolyDeriv_id g hg
    have first : IsPoly 𝒢' (n + α) fun x => g.2 x • fderiv ℝ u x :=
      .mem_smul (union_subset_union_left _ subset hg) du.2 (by omega)
    have second : IsPoly 𝒢' (n + α) fun x => (fderiv ℝ g.2 x).smulRight (u x) :=
      ((dg.2.map (ContinuousLinearMap.smulRightL ℝ E V).toLinearMap).clm_apply
        (hu.of_subset subset)).mono (by omega)
    exact ⟨dg.1.smul du.1, (first.add second).congr fun x => (fderiv_smul (dg.1 x) (du.1 x)).symm⟩

/-- On a finite-dimensional space, a polynomial in a Noetherian chain is differentiable. -/
theorem IsNoetherianChain.differentiable (h𝒢 : IsNoetherianChain 𝒢 α) (hf : IsPoly 𝒢 d f) :
    Differentiable ℝ f :=
  (hf.hasPolyDeriv h𝒢).1

/-- In a Noetherian chain of degree `α` on a finite-dimensional space, differentiation raises the
degree of a polynomial by at most `α`. -/
theorem _root_.IsPolyIn.fderiv (hf : IsPoly 𝒢 d f) (h𝒢 : IsNoetherianChain 𝒢 α) :
    IsPoly 𝒢 (d + α) (fderiv ℝ f) :=
  (hf.hasPolyDeriv h𝒢).2

theorem HasPolyDeriv.contDiff (hf : HasPolyDeriv 𝒢 d f) (h𝒢 : IsNoetherianChain 𝒢 α) :
    ContDiff ℝ 1 f :=
  contDiff_one_iff_fderiv.2 ⟨hf.1, (h𝒢.differentiable hf.2).continuous⟩

/-- On a finite-dimensional space, a polynomial in a Noetherian chain is continuously
differentiable. -/
theorem IsNoetherianChain.contDiff (h𝒢 : IsNoetherianChain 𝒢 α) (hf : IsPoly 𝒢 d f) :
    ContDiff ℝ 1 f :=
  (hf.hasPolyDeriv h𝒢).contDiff h𝒢

/-- An ordinary polynomial map on a finite-dimensional space is continuous. -/
theorem _root_.IsPolyIn.continuous (hf : IsPoly ∅ d f) : Continuous f :=
  (IsNoetherianChain.differentiable (α := 0) (forall_mem_empty.2 trivial) hf).continuous

/-- On a finite-dimensional space there is a polynomial `q` of degree at most `2` with `q 0 = 0` and
`‖x‖ ^ 2 ≤ q x`; so for every linear form `c` the sublevel sets of `q - c` are compact. -/
theorem exists_isPoly_two_isCompact_sublevel (𝒢 : FunctionFamily E) :
    ∃ q : E → ℝ, IsPoly 𝒢 2 q ∧ (q 0 = 0 ∧ ∀ x, ‖x‖ ^ 2 ≤ q x) ∧
      ∀ (c : E →L[ℝ] ℝ) R, IsCompact {x | q x - c x ≤ R} := by
  -- Take a multiple of the quadratic form of an inner product `J`.
  obtain ⟨J, a, le : ∀ x, ‖x‖ ^ 2 ≤ a * J x x⟩ := exists_sq_norm_le_mul_apply E
  let q (x) := a * J x x
  have poly : IsPoly 𝒢 2 q :=
    ((isPoly_linear J.toLinearMap).clm_apply (isPoly_linear .id)).const_smul a
  refine ⟨q, poly, ⟨by simp [q], le⟩, fun c R => ?_⟩
  -- On a sublevel set, `‖x‖ ^ 2 ≤ R + ‖c‖ ‖x‖ ≤ R + (‖c‖ ^ 2 + ‖x‖ ^ 2) / 2`.
  have bound (x) (hx : q x - c x ≤ R) : ‖x‖ ^ 2 ≤ 2 * R + ‖c‖ ^ 2 := by
    have linear : c x ≤ ‖c‖ * ‖x‖ := (le_abs_self _).trans (c.le_opNorm x)
    linarith [le x, two_mul_le_add_sq ‖c‖ ‖x‖]
  exact (isCompact_closedBall 0 _).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
    fun x hx => mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le (bound x hx))

end Calculus

end Khovanskii
