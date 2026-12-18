import Lib.Analysis.PolyBounded
import Lib.Complex.ArcMonodromy
import Lib.Complex.Variety.Point
import Lib.Modular.Expansions.Holomorphic

/-!
# Meromorphic germs

This file constructs the field `meromorphicGerms` of germs at `0` of meromorphic functions of one
complex variable `s`, and interprets the points of a variety over this field as arcs. A germ is a
Laurent series that converges on some punctured disc; the sums of such series are the functions that
are meromorphic at `0`, that is, holomorphic on a punctured disc and bounded there by a power of
`1 / |s|`. A function *represents* a germ if it is the sum of its series near `0`
(`HasSumNearZero`), and `expand N` is the substitution `s ↦ s ^ N`.

Let `A` be a finitely generated algebra over a subfield `k` of `ℂ`. A `k`-homomorphism from `A` to
the germs is represented by a family of complex points of `A` that is continuous on a punctured disc
(`meromorphicGerms.exists_complexPoint_family_represents`), because the series of the generators
converge on a common disc. Conversely, a meromorphic family of points defines such a homomorphism
(`meromorphicGerms.exists_algHom_represents`). The field is used for Puiseux's theorem and for
valuations along arcs.
-/

open Asymptotics Filter LaurentSeries Metric MvPolynomial Set Topology

noncomputable section

/-! ### Meromorphic functions and polynomial growth -/

/-- A function that is meromorphic at `0` is bounded by a power of `1 / |s|` near `0`. -/
theorem MeromorphicAt.isPolyBounded {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    IsPolyBounded (𝓝[≠] 0) f (·⁻¹) := by
  -- It is `(1 / s) ^ n` times the bounded function `s ^ n f`.
  obtain ⟨n, analytic⟩ := hf
  have bounded : IsPolyBounded (𝓝[≠] 0) (fun s ↦ s ^ n * f s) (·⁻¹) :=
    ⟨0, by simpa using! (analytic.continuousAt.isBigO_one ℝ).mono nhdsWithin_le_nhds⟩
  exact ((isPolyBounded_self.pow n).mul bounded).congr
    (eventually_mem_nhdsWithin.mono fun s (ne : s ≠ 0) ↦ by simp [ne])

/-- **Riemann's theorem on singularities.** A holomorphic function on a punctured disc that is
bounded by a power of `1 / |s|` is meromorphic at `0`. -/
theorem IsPolyBounded.meromorphicAt {f : ℂ → ℂ} (growth : IsPolyBounded (𝓝[≠] 0) f (·⁻¹))
    (analytic : ∀ᶠ s in 𝓝[≠] 0, AnalyticAt ℂ f s) : MeromorphicAt f 0 := by
  -- Multiply the bound `(1 + 1 / |s|) ^ n` for `f` by `|s| ^ (n + 1)`. The product tends to zero.
  obtain ⟨n, growth⟩ := growth
  have small : Tendsto (fun s : ℂ ↦ ‖s‖ * (‖s‖ + 1) ^ n) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun s ↦ s ^ (n + 1) * f s) (𝓝[≠] 0) (𝓝 0) := IsBigO.trans_tendsto
    (calc (fun s ↦ s ^ (n + 1) * f s)
      _ =O[𝓝[≠] 0] fun s ↦ ‖s‖ ^ (n + 1) * (1 + ‖s⁻¹‖) ^ n :=
          ((isBigO_refl ..).norm_right.pow _).mul growth
      _ =ᶠ[𝓝[≠] 0] _ := eventually_mem_nhdsWithin.mono fun s (ne : s ≠ 0) ↦ by
          simp [pow_succ', mul_assoc, ← mul_pow, mul_add, ne]) small
  -- So the singularity of `s ^ (n + 1) f` is removable.
  exact ⟨n + 1, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (analytic.mono fun s _ ↦ by fun_prop) (continuousAt_iff_punctured_nhds.2 (by simpa using lim))⟩

/-! ### The field of germs -/

/-- If `f` is the sum of `φ` near `0`, then `f (s ^ N)` is the sum of `φ (X ^ N)`. -/
theorem LaurentSeries.HasSumNearZero.substXPow {f : ℂ → ℂ} {φ : ℂ⸨X⸩} (h : φ.HasSumNearZero f)
    (N : ℕ) [NeZero N] : (substXPow N φ).HasSumNearZero fun s ↦ f (s ^ N) :=
  mem_of_superset ((Complex.map_pow_nhdsNE_zero N).le h) fun _ ↦ hasSum_substXPow_iff.2

/-- The field of germs at `0` of meromorphic functions: the Laurent series that converge on a
punctured neighbourhood of `0`. -/
def meromorphicGerms : IntermediateField ℂ ℂ⸨X⸩ where
  carrier := {φ | ∃ f, φ.HasSumNearZero f}
  add_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.add hg⟩
  mul_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.mul hg⟩
  algebraMap_mem' c := ⟨_, hasSumNearZero_const c⟩
  inv_mem' := fun _ ⟨_, hf⟩ ↦ ⟨_, hf.inv⟩

namespace meromorphicGerms

variable {f g : ℂ → ℂ} {φ ψ : meromorphicGerms}

/-- A germ is represented by the sum of its series. -/
theorem hasSumNearZero_val (φ : meromorphicGerms) : φ.val.HasSumNearZero φ.val.eval :=
  φ.2.elim fun _ h ↦ h.congr h.eval_eq.symm

/-- Two germs are equal if their sums agree on a punctured disc. -/
theorem eq_of_eventuallyEq (hf : φ.val.HasSumNearZero f) (hg : ψ.val.HasSumNearZero g)
    (eq : f =ᶠ[𝓝[≠] 0] g) : φ = ψ :=
  Subtype.ext ((hf.eq_iff hg).2 eq)

/-- A polynomial in germs is represented by the same polynomial in their sums. -/
theorem hasSumNearZero_aeval {ι k : Type*} [CommRing k] [Algebra k ℂ] {f : ℂ → ι → ℂ}
    {φ : ι → meromorphicGerms} (h : ∀ i, (φ i).val.HasSumNearZero (f · i)) (P : MvPolynomial ι k) :
    (aeval φ P).val.HasSumNearZero fun s ↦ aeval (f s) P := by
  induction P using induction_on with
  | C c => simpa [IsScalarTower.algebraMap_apply k ℂ meromorphicGerms] using
      hasSumNearZero_const (algebraMap k ℂ c)
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P i hP => simpa using hP.mul (h i)

/-! ### The parameter and its powers -/

/-- The germ of the parameter `s`. -/
def param : meromorphicGerms := ⟨_, _, hasSumNearZero_single 1 1⟩

@[simp] theorem val_param : param.val = .single 1 1 := rfl

/-- The parameter is transcendental over `ℂ`, as its series `X` is. -/
theorem transcendental_param : Transcendental ℂ param :=
  mt (·.algHom meromorphicGerms.val) ((startsWith_single 1 1).transcendental one_ne_zero)

/-- The power `s ^ n` represents the `n`-th power of the parameter. -/
theorem hasSumNearZero_param_zpow (n : ℤ) : (param ^ n).val.HasSumNearZero (· ^ n) := by
  have power : (param ^ n).val = param.val ^ n := map_zpow₀ meromorphicGerms.val param n
  simpa [power, ← RatFunc.single_zpow] using hasSumNearZero_single n 1

/-- The substitution `s ↦ s ^ N`: the endomorphism of the field of germs that sends the germ of `f`
to that of `s ↦ f (s ^ N)`. -/
def expand (N : ℕ+) : meromorphicGerms →ₐ[ℂ] meromorphicGerms :=
  ((substXPow N).comp meromorphicGerms.val).codRestrict meromorphicGerms.toSubalgebra fun φ ↦
    φ.2.elim fun _ h ↦ ⟨_, h.substXPow N⟩

@[simp] theorem val_expand (N : ℕ+) : (expand N φ).val = substXPow N φ.val := rfl

/-! ### Arcs -/

/-- **Points over the germs are arcs.** Let `A` be a finitely generated algebra over a subfield `k`
of `ℂ`, and `φ` a `k`-homomorphism from `A` to the germs. Then there is a family `z` of complex
points of `A`, continuous on a punctured disc, such that `s ↦ z s a` represents `φ a` for every
`a`. -/
theorem exists_complexPoint_family_represents {k A : Type} [Field k] [Algebra k ℂ] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (φ : A →ₐ[k] meromorphicGerms) :
    ∃ z : ℂ → ComplexPoint k A,
      (∀ a, (φ a).val.HasSumNearZero (z · a)) ∧ ∀ᶠ s in 𝓝[≠] 0, ContinuousAt z s := by
  -- The series of the generators, hence all series, converge on a punctured disc `D` of some radius
  -- `r`.
  obtain ⟨S, generates⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨r, pos, disc⟩ :=
    mem_nhdsWithin_iff.1 (S.eventually_all.2 fun a _ ↦ hasSumNearZero_val (φ a))
  let χ : A →ₐ[k] ℂ⸨X⸩ := (meromorphicGerms.val.restrictScalars k).comp φ
  let C := (convergent r).restrictScalars k
  have converges (a) : χ a ∈ C :=
    Algebra.adjoin_le (S := C.comap χ) (fun a ha s hs ↦ (disc hs a ha).summable)
      (generates.ge trivial)
  have near : ball 0 r \ {0} ∈ 𝓝[≠] (0 : ℂ) := sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 pos) _
  -- Their sums at a point of `D` are the values at a complex point.
  have points : ∀ᶠ s in 𝓝[≠] 0, ∃ x : ComplexPoint k A, ∀ a, (χ a).eval s = x a :=
    eventually_of_mem near
    fun s hs ↦ ⟨((evalHom hs).restrictScalars k).comp (χ.codRestrict C converges),
      fun _ ↦ rfl⟩
  obtain ⟨z, hz⟩ := points.choice
  refine ⟨z, fun a ↦ (hasSumNearZero_val (φ a)).congr (hz.mono fun _ eq ↦ eq a), ?_⟩
  filter_upwards [near, eventually_nhdsNE_eventually_nhds_iff.2 hz] with s mem sums
  exact ComplexPoint.tendsto_iff.2 fun a ↦
    (analyticOnNhd_eval (converges a) s mem).continuousAt.congr (sums.mono fun _ eq ↦ eq a)

/-- **Arcs are points over the germs.** Let `z s : A → ℂ` be `k`-algebra homomorphisms such that
each function `s ↦ z s a` is meromorphic at `0`. Then sending `a` to the germ of this function is a
`k`-algebra homomorphism. -/
theorem exists_algHom_represents {k A : Type*} [CommRing k] [Algebra k ℂ] [CommRing A] [Algebra k A]
    {z : ℂ → A →ₐ[k] ℂ} (meromorphic : ∀ a, MeromorphicAt (z · a) 0) :
    ∃ χ : A →ₐ[k] meromorphicGerms, ∀ a, (χ a).val.HasSumNearZero (z · a) := by
  choose φ hχ using fun a ↦ (meromorphic a).exists_hasSumNearZero
  let χ (a) : meromorphicGerms := ⟨φ a, _, hχ a⟩
  have const (r : k) : χ (algebraMap k A r) = algebraMap ℂ _ (algebraMap k ℂ r) :=
    eq_of_eventuallyEq (hχ _) (hasSumNearZero_const _) (by simp)
  exact ⟨{ toFun := χ
           map_one' := by simpa using const 1
           map_mul' a b := eq_of_eventuallyEq (hχ _) ((hχ a).mul (hχ b)) (by simp)
           map_zero' := by simpa using const 0
           map_add' a b := eq_of_eventuallyEq (hχ _) ((hχ a).add (hχ b)) (by simp)
           commutes' r := by rw [const, ← IsScalarTower.algebraMap_apply] }, hχ⟩

end meromorphicGerms
