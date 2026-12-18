import Lib.Analysis.SumBounds
import Lib.Polynomial.Norm.Growth

/-!
# Polynomially bounded functions

This file defines polynomial growth in a form that covers growth at infinity and growth towards a
boundary alike. Let `l` be a filter on a set and `w` a real or vector function on it, the *gauge*. A
function `f` with values in a normed space is *polynomially bounded* by `w` along `l`
(`IsPolyBounded l f w`) if `f = O((1 + ‖w‖) ^ N)` along `l`, for some `N`. Such functions are closed
under sums, products and composition (`IsPolyBounded.comp_tendsto`), and `fun_prop` applies the
rules for sums and products. The notion is used for holomorphic functions of moderate growth on
finite covers (`Lib.Complex.Multivalued.Basic`) and on bounded symmetric domains
(`Lib.Hermitian.BoundedDomain.Growth`).
-/

open Asymptotics Filter

variable {α β E V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W] {l : Filter α}
  {w : α → W}

/-- The function `f` is polynomially bounded by the gauge `w` along the filter `l`: it is
`O((1 + ‖w‖) ^ N)` for some `N`. For `w = id` on a normed space this is polynomial growth; for
`l = ⊤` the bound holds everywhere. -/
@[fun_prop]
def IsPolyBounded [Norm E] (l : Filter α) (f : α → E) (w : α → W) : Prop :=
  ∃ N : ℕ, f =O[l] fun x => (1 + ‖w x‖) ^ N

/-- The gauge is polynomially bounded by itself. -/
theorem isPolyBounded_self : IsPolyBounded l w w := ⟨1, .of_norm_le (by simp)⟩

@[fun_prop]
theorem isPolyBounded_const [Norm E] (c : E) : IsPolyBounded l (fun _ => c) w :=
  ⟨0, .of_bound ‖c‖ (by simp)⟩

/-- A function `f` is polynomially bounded on a set `S` if and only if
`‖f x‖ ≤ C (1 + ‖w x‖) ^ k` on `S` for some `C` and `k`. -/
theorem isPolyBounded_principal [Norm E] {f : α → E} {S : Set α} :
    IsPolyBounded (𝓟 S) f w ↔ ∃ (C : ℝ) (k : ℕ), ∀ x ∈ S, ‖f x‖ ≤ C * (1 + ‖w x‖) ^ k := by
  rw [exists_comm]
  simp [IsPolyBounded, isBigO_principal, abs_of_nonneg, add_nonneg]

/-- A function `f` is polynomially bounded everywhere if and only if
`‖f x‖ ≤ C (1 + ‖w x‖) ^ k` for some `C` and `k`. -/
theorem isPolyBounded_top [Norm E] {f : α → E} :
    IsPolyBounded ⊤ f w ↔ ∃ (C : ℝ) (k : ℕ), ∀ x, ‖f x‖ ≤ C * (1 + ‖w x‖) ^ k := by
  simpa using isPolyBounded_principal (S := .univ)

namespace IsPolyBounded

/-- A polynomial bound holds with every sufficiently large exponent. -/
theorem eventually_atTop [Norm E] {f : α → E} (hf : IsPolyBounded l f w) :
    ∀ᶠ N : ℕ in atTop, f =O[l] fun x => (1 + ‖w x‖) ^ N := by
  obtain ⟨M, growth⟩ := hf
  filter_upwards [eventually_ge_atTop M] with N hN
  exact growth.trans (.pow_of_le_right (.of_forall (by simp)) hN)

/-- If `f` is polynomially bounded by `w` everywhere, there is an `N` such that `‖f x‖ ≤ T ^ N`
whenever `T ≥ 2` and `‖w x‖ ≤ T`. -/
theorem exists_le_pow [Norm E] {f : α → E} (hf : IsPolyBounded ⊤ f w) :
    ∃ N : ℕ, ∀ x T, 2 ≤ T → ‖w x‖ ≤ T → ‖f x‖ ≤ T ^ N := by
  obtain ⟨C, N, le⟩ := isPolyBounded_top.1 hf
  obtain ⟨M, lt⟩ := pow_unbounded_of_one_lt C one_lt_two
  refine ⟨M + 2 * N, fun x T two_le w_le => ?_⟩
  have C_le : C ≤ T ^ M := by grw [lt, two_le]
  have base_le : 1 + ‖w x‖ ≤ T ^ 2 := by nlinarith [two_le, w_le]
  grw [le x, C_le, base_le, pow_add, pow_mul]

theorem congr [Norm E] {f g : α → E} (hf : IsPolyBounded l f w) (eq : f =ᶠ[l] g) :
    IsPolyBounded l g w :=
  hf.imp fun _ => eq.symm.trans_isBigO

/-- A function that is `O` of a polynomially bounded function is polynomially bounded. -/
theorem of_isBigO [Norm E] {f : α → E} {g : α → V} (hg : IsPolyBounded l g w) (le : f =O[l] g) :
    IsPolyBounded l f w :=
  hg.imp fun _ => le.trans

/-- A function whose norm is eventually at most a polynomially bounded function is polynomially
bounded. -/
theorem of_le [Norm E] {f : α → E} {g : α → ℝ} (hg : IsPolyBounded l g w)
    (le : ∀ᶠ x in l, ‖f x‖ ≤ g x) : IsPolyBounded l f w :=
  hg.of_isBigO (.of_norm_eventuallyLE le)

/-! ### Sums and products -/

@[fun_prop]
protected theorem norm [SeminormedAddCommGroup E] {f : α → E} (hf : IsPolyBounded l f w) :
    IsPolyBounded l (fun x => ‖f x‖) w :=
  hf.of_isBigO (isBigO_refl f l).norm_left

@[fun_prop]
theorem add [SeminormedAddCommGroup E] {f g : α → E} (hf : IsPolyBounded l f w)
    (hg : IsPolyBounded l g w) : IsPolyBounded l (fun x => f x + g x) w := by
  obtain ⟨N, hf, hg⟩ := (hf.eventually_atTop.and hg.eventually_atTop).exists
  exact ⟨N, hf.add hg⟩

@[fun_prop]
theorem mul [SeminormedRing E] {f g : α → E} (hf : IsPolyBounded l f w)
    (hg : IsPolyBounded l g w) : IsPolyBounded l (fun x => f x * g x) w := by
  obtain ⟨M, hf⟩ := hf
  obtain ⟨N, hg⟩ := hg
  exact ⟨M + N, by simpa only [pow_add] using hf.mul hg⟩

theorem const_mul [SeminormedRing E] {f : α → E} (hf : IsPolyBounded l f w) (c : E) :
    IsPolyBounded l (fun x => c * f x) w :=
  (isPolyBounded_const c).mul hf

@[fun_prop]
theorem pow [SeminormedRing E] {f : α → E} (hf : IsPolyBounded l f w) (N : ℕ) :
    IsPolyBounded l (fun x => f x ^ N) w := by
  obtain ⟨M, hf⟩ := hf
  exact ⟨M * N, by simpa only [pow_mul] using hf.pow N⟩

@[fun_prop]
theorem sum {ι : Type*} [SeminormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, IsPolyBounded l (f i) w) : IsPolyBounded l (fun x => ∑ i ∈ s, f i x) w := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction f (IsPolyBounded l · w) (fun _ _ => add) (isPolyBounded_const 0) hf

/-! ### Composition and coordinates -/

/-- Let `f` be polynomially bounded by `v` along `l'`, and let `g` tend to `l'` along `l`. If
`v ∘ g` is polynomially bounded by `w` along `l`, then so is `f ∘ g`. -/
theorem comp_tendsto [Norm E] {l' : Filter β} {v : β → V} {f : β → E} (hf : IsPolyBounded l' f v)
    {g : α → β} (tendsto : Tendsto g l l') (hg : IsPolyBounded l (fun x => v (g x)) w) :
    IsPolyBounded l (fun x => f (g x)) w :=
  have ⟨N, growth⟩ := hf
  (((isPolyBounded_const 1).add hg.norm).pow N).of_isBigO (growth.comp_tendsto tendsto)

/-- Let `f` be polynomially bounded by `v` everywhere. If `v ∘ g` is polynomially bounded by `w`
along `l`, then so is `f ∘ g`. -/
theorem comp [Norm E] {v : β → V} {f : β → E} (hf : IsPolyBounded ⊤ f v) {g : α → β}
    (hg : IsPolyBounded l (fun x => v (g x)) w) : IsPolyBounded l (fun x => f (g x)) w :=
  hf.comp_tendsto tendsto_top hg

/-- Each coordinate of a polynomially bounded vector function is polynomially bounded. -/
theorem apply {ι : Type*} [Fintype ι] [SeminormedAddCommGroup E] {f : α → ι → E}
    (hf : IsPolyBounded l f w) (i : ι) : IsPolyBounded l (fun x => f x i) w :=
  hf.imp fun _ growth => isBigO_pi.1 growth i

/-- A function with finitely many coordinates, each polynomially bounded, is polynomially
bounded. -/
theorem pi {ι : Type*} [Fintype ι] [SeminormedAddCommGroup E] {f : α → ι → E}
    (hf : ∀ i, IsPolyBounded l (f · i) w) : IsPolyBounded l f w := by
  obtain ⟨N, growth⟩ := (eventually_all.2 fun i => (hf i).eventually_atTop).exists
  exact ⟨N, isBigO_pi.2 growth⟩

/-- A polynomial in finitely many polynomially bounded complex functions is polynomially
bounded. -/
theorem aeval_mvPolynomial {k σ : Type*} [CommRing k] [Algebra k ℂ] [Fintype σ] {f : α → σ → ℂ}
    (hf : IsPolyBounded l f w) (P : MvPolynomial σ k) :
    IsPolyBounded l (fun x => P.aeval (f x)) w := by
  simp only [← MvPolynomial.aeval_map_algebraMap ℂ _ P]
  exact .comp ⟨_, MvPolynomial.isBigO_eval le_rfl id⟩ hf

end IsPolyBounded

/-! ### Linear maps and difference quotients -/

/-- A linear map on a finite-dimensional real normed space has polynomial growth. -/
theorem LinearMap.isPolyBounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] (L : F →ₗ[ℝ] E)
    {l : Filter F} : IsPolyBounded l L fun x => x :=
  isPolyBounded_self.of_isBigO (L.toContinuousLinearMap.isBigO_id l)

/-- Let `t` be differentiable at `a`, and let `k u = (t u - t a) / (u - a)` be its difference
quotient, with `k a = t' a`. Then `|k u| (1 + |u|)` is at most a fixed power of `2 + |t u|`, for
all `u`. -/
theorem isPolyBounded_dslope {t : ℂ → ℂ} {a : ℂ} (ht : DifferentiableAt ℂ t a) :
    IsPolyBounded ⊤ (fun u ↦ ‖dslope t a u‖ * (1 + ‖u‖)) t := by
  -- It is bounded on a disc of some radius `ε`, and at most `|t u - t a| / ε` outside.
  set k := dslope t a
  obtain ⟨ε, pos, bounded⟩ := Metric.continuousAt_iff.1 (continuousAt_dslope_same.2 ht) 1 one_pos
  have mul_le (u) : ‖k u‖ * ‖u - a‖ ≤ ‖t u‖ + ‖t a‖ := by
    simpa [← sub_smul_dslope t a u, mul_comm] using norm_sub_le (t u) (t a)
  have k_le (u) : ‖k u‖ ≤ ‖k a‖ + 1 + ε⁻¹ * (‖t u‖ + ‖t a‖) := by
    obtain small | large := lt_or_ge (dist u a) ε
    · exact le_add_of_le_of_nonneg (norm_lt_of_mem_ball (bounded small)).le (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ((le_inv_mul_iff₀ pos).2 ?_)
      grw [large, ← mul_le, dist_eq_norm, mul_comm]
  have gauge : IsPolyBounded ⊤ t t := isPolyBounded_self
  have slope : IsPolyBounded ⊤ k t := .of_le (by fun_prop) (.of_forall k_le)
  -- Use `|u| ≤ |a| + |u - a|`.
  refine .of_le (g := fun u ↦ ‖k u‖ * (1 + ‖a‖) + (‖t u‖ + ‖t a‖)) (by fun_prop)
    (.of_forall fun u ↦ ?_)
  grw [Real.norm_of_nonneg (by positivity), ← mul_le, norm_le_insert' u a, ← mul_add, add_assoc]
