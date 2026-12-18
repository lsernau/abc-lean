import Lib.Analysis.Fourier.Torus
import Lib.Complex.Holomorphic.Extension
import Lib.LaurentSeries.Pole
import Lib.CommAlg.IntegralExtension.Basic
import Lib.PowerSeries.Adic

/-!
# Convergent Laurent series

This file passes from formal Laurent series over `ℂ` to holomorphic functions. The series that
converge on the punctured disc `0 < |s| < r` form a `ℂ`-algebra `convergent r`, and the sum
`f.eval s` at a point of this disc is a homomorphism in `f` (`evalHom`). The convergence is locally
uniform (`summableLocallyUniformlyOn_ball`), so by Weierstrass's theorem the sum is holomorphic in
`s` and can be differentiated term by term (`hasDerivAt_eval`). By Cauchy's inequality the sum on a
circle bounds the terms (`norm_coeff_mul_le`).

The last part is local: `HasSumNearZero φ f` says that `f` is the sum of `φ` on some punctured disc.
The first term of `φ` describes `f` near `0` (`HasSumNearZero.tendsto_zpow_mul`), so `f` determines
`φ`, and the sums are the functions that are meromorphic at `0`.

`Lib.Complex.Uniformization.Parametrization` uses the file for expansions of functions at a point
of a curve, `Lib.Modular.Expansions.Holomorphic` for `q`-expansions, `Lib.Complex.Germ.Basic` for
the field of meromorphic germs, and `Lib.Ramification.Arc` for the Cauchy product over `ℂ_p`.
-/

open Metric Set Filter Topology
open scoped LaurentSeries

noncomputable section

namespace LaurentSeries

variable {r : ℝ} {f g : ℂ⸨X⸩} {s : ℂ}

/-! ### The ring of convergent series -/

theorem hasSum_coeff_single_mul_zpow (k : ℤ) (c s : ℂ) :
    HasSum (fun n : ℤ ↦ (HahnSeries.single k c).coeff n * s ^ n) (c * s ^ k) := by
  convert hasSum_single k _ <;> simp +contextual

/-- For a series of order at least `m`, the sum over all `n : ℤ` is the same as the sum over the
exponents `m + n` with `n : ℕ`. -/
theorem hasSum_coeff_mul_zpow_iff_nat {m : ℤ} (hf : m ≤ f.orderTop) {a : ℂ} :
    HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) a ↔
      HasSum (fun n : ℕ ↦ f.coeff (m + n) * s ^ (m + n)) a := by
  refine (Function.Injective.hasSum_iff (fun _ _ ↦ by simp) fun n hn ↦ ?_).symm
  rw [le_orderTop_iff.1 hf n (not_le.mp fun le ↦ hn ⟨(n - m).toNat, by grind⟩), zero_mul]

/-- **The Cauchy product** over a complete normed field. If two Laurent series converge absolutely
at `s ≠ 0`, their product converges there to the product of the sums. -/
theorem hasSum_coeff_mul_mul_zpow_of_summable_norm {K : Type*} [NormedField K] [CompleteSpace K]
    {f g : K⸨X⸩} {s : K} (hs : s ≠ 0) (hf : Summable fun n : ℤ ↦ ‖f.coeff n * s ^ n‖)
    (hg : Summable fun n : ℤ ↦ ‖g.coeff n * s ^ n‖) :
    HasSum (fun n : ℤ ↦ (f * g).coeff n * s ^ n)
      ((∑' n : ℤ, f.coeff n * s ^ n) * ∑' n : ℤ, g.coeff n * s ^ n) := by
  -- The double series converges absolutely; list its terms as `(k, n - k)` and sum over `k` first.
  have double := hf.of_norm.hasSum.mul hg.of_norm.hasSum (summable_mul_of_summable_norm hf hg)
  let degrees : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.prodComm ..).trans (.prodShear (.refl _) .subRight)
  refine (degrees.hasSum_iff.2 double).prod_fiberwise fun n ↦
    ((hasSum_coeff_mul f g n).mul_right _).congr_fun fun k ↦ ?_
  simp [degrees, zpow_sub₀ hs, field]

/-- If two Laurent series over `ℂ` converge absolutely at `s ≠ 0` to `a` and `b`, their product
converges there to `a * b`. -/
theorem hasSum_coeff_mul_mul_zpow {a b : ℂ} (hs : s ≠ 0)
    (hf : HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) a)
    (hg : HasSum (fun n : ℤ ↦ g.coeff n * s ^ n) b) :
    HasSum (fun n : ℤ ↦ (f * g).coeff n * s ^ n) (a * b) := by
  simpa only [hf.tsum_eq, hg.tsum_eq] using
    hasSum_coeff_mul_mul_zpow_of_summable_norm hs hf.summable.norm hg.summable.norm

/-- The `ℂ`-algebra of the formal Laurent series that converge at every `s` with `0 < |s| < r`
(all series if `r ≤ 0`). -/
def convergent (r : ℝ) : Subalgebra ℂ ℂ⸨X⸩ where
  carrier := {f | ∀ s ∈ ball (0 : ℂ) r \ {0}, Summable fun n : ℤ ↦ f.coeff n * s ^ n}
  mul_mem' hf hg s hs := (hasSum_coeff_mul_mul_zpow hs.2 (hf s hs).hasSum (hg s hs).hasSum).summable
  add_mem' hf hg s hs := by simpa [add_mul] using (hf s hs).add (hg s hs)
  algebraMap_mem' c s _ := by
    rw [algebraMap_apply]
    exact (hasSum_coeff_single_mul_zpow 0 c s).summable

/-- The sum `∑ f.coeff n * s ^ n` of a Laurent series at `s`. It is zero where the series diverges,
and at `s = 0` it is the constant coefficient. -/
def eval (f : ℂ⸨X⸩) (s : ℂ) : ℂ := ∑' n : ℤ, f.coeff n * s ^ n

theorem hasSum_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) (f.eval s) :=
  (hf s hs).hasSum

@[simp]
theorem eval_single (k : ℤ) (c s : ℂ) : eval (HahnSeries.single k c) s = c * s ^ k :=
  (hasSum_coeff_single_mul_zpow k c s).tsum_eq

@[simp]
theorem eval_zero_right (f : ℂ⸨X⸩) : f.eval 0 = f.coeff 0 := by
  simp [eval, zero_zpow_eq]

theorem eval_mul (hf : f ∈ convergent r) (hg : g ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    (f * g).eval s = f.eval s * g.eval s :=
  (hasSum_coeff_mul_mul_zpow hs.2 (hasSum_eval hf hs) (hasSum_eval hg hs)).tsum_eq

/-- Evaluation at a point `s` with `0 < |s| < r`, as a homomorphism of `ℂ`-algebras. -/
def evalHom (hs : s ∈ ball 0 r \ {0}) : convergent r →ₐ[ℂ] ℂ where
  toFun f := f.1.eval s
  map_one' := by simpa using eval_single 0 1 s
  map_mul' f g := eval_mul f.2 g.2 hs
  map_zero' := by simp [eval]
  map_add' f g := by simpa [eval, add_mul] using (f.2 s hs).tsum_add (g.2 s hs)
  commutes' c := by simp [algebraMap_apply]

open scoped FourierTransform in
/-- **Cauchy's inequality.** If on the circle through `s` the series has sums of modulus at most
`M`, then its terms at `s` have modulus at most `M`. -/
theorem norm_coeff_mul_le {M : ℝ} (le : ∀ w ∈ sphere (0 : ℂ) ‖s‖,
    ∃ a, HasSum (fun n : ℤ ↦ f.coeff n * w ^ n) a ∧ ‖a‖ ≤ M) (n : ℤ) : ‖f.coeff n * s ^ n‖ ≤ M := by
  -- At `s exp (2 π i t)` this is a Fourier series in `t` whose coefficients are the terms at `s`.
  refine TorusFourier.norm_le_of_hasSum (e := fun n (_ : Unit) ↦ n)
    (c := fun n : ℤ ↦ f.coeff n * s ^ n) (fun _ _ eq ↦ congrFun eq ()) (fun t ↦ ?_) n
  simpa [mul_zpow, mul_assoc, Real.fourierChar_apply, ← Complex.exp_int_mul, mul_left_comm] using
    le (s * 𝐞 (t ())) (by simp)

/-! ### The sum is holomorphic -/

/-- A series in `convergent r` converges locally uniformly on the disc `|s| < r`. The centre is
included, as the negative powers of zero are zero. -/
theorem summableLocallyUniformlyOn_ball (hf : f ∈ convergent r) :
    SummableLocallyUniformlyOn (fun (n : ℤ) s ↦ f.coeff n * s ^ n) (ball 0 r) := by
  -- On a smaller disc all terms but finitely many are bounded by those at its radius `ρ`.
  refine summableLocallyUniformlyOn_of_of_forall_exists_nhds fun s hs ↦ ?_
  obtain ⟨ρ, above, below⟩ := exists_between (mem_ball_zero_iff.1 hs)
  have pos : 0 < ρ := (norm_nonneg s).trans_lt above
  have majorant : Summable fun n : ℤ ↦ ‖f.coeff n‖ * ρ ^ n := by
    simpa [abs_of_pos pos] using (hf ρ (by simpa [abs_of_pos pos, pos.ne'])).norm
  refine ⟨ball 0 ρ, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (by simpa)),
    (HasSumUniformlyOn.of_norm_le_summable_eventually majorant ?_).summableUniformlyOn⟩
  filter_upwards [(finite_Ico f.order 0).eventually_cofinite_notMem] with n hn t ht
  obtain low | nonneg : n < f.order ∨ 0 ≤ n := by grind
  · simp [HahnSeries.coeff_eq_zero_of_lt_order low]
  · grw [norm_mul, norm_zpow, zpow_le_zpow_left₀ nonneg (norm_nonneg t) (mem_ball_zero_iff.1 ht).le]

/-- The sum of a convergent series is holomorphic on the punctured disc. -/
theorem analyticOnNhd_eval (hf : f ∈ convergent r) : AnalyticOnNhd ℂ f.eval (ball 0 r \ {0}) := by
  have isOpen : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine DifferentiableOn.analyticOnNhd ?_ isOpen
  exact ((summableLocallyUniformlyOn_ball hf).mono sdiff_subset).differentiableOn isOpen
    fun _ _ hs ↦ (differentiableAt_zpow.2 (.inl hs.2)).const_mul _

/-- The sum of a convergent series without terms of negative degree is holomorphic on the whole
disc. -/
theorem differentiableOn_eval_of_zero_le_orderTop (hf : f ∈ convergent r)
    (regular : 0 ≤ f.orderTop) : DifferentiableOn ℂ f.eval (ball 0 r) := by
  refine (summableLocallyUniformlyOn_ball hf).differentiableOn isOpen_ball fun n s _ ↦ ?_
  obtain neg | nonneg := lt_or_ge n 0
  · simp [le_orderTop_iff.1 regular n neg]
  · exact (differentiableAt_zpow.2 (.inr nonneg)).const_mul _

/-- On the punctured disc the formal derivative of a convergent series converges to the derivative
of the sum. -/
theorem hasSum_deriv_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasSum (fun n : ℤ ↦ (derivative ℂ f).coeff n * s ^ n) (deriv f.eval s) := by
  -- By Weierstrass's theorem the derivatives of the partial sums converge too.
  have partialSums (S : Finset ℤ) :
      DifferentiableOn ℂ (fun t ↦ ∑ n ∈ S, f.coeff n * t ^ n) (ball 0 r \ {0}) :=
    .fun_sum fun n _ ↦ (differentiableOn_zpow n _ (by simp)).const_mul _
  have termwise : HasSum (fun n : ℤ ↦ deriv (fun t ↦ f.coeff n * t ^ n) s) (deriv f.eval s) :=
    ((TendstoLocallyUniformlyOn.deriv
      ((summableLocallyUniformlyOn_ball hf).mono sdiff_subset).hasSumLocallyUniformlyOn
      (.of_forall partialSums) (isOpen_ball.sdiff isClosed_singleton)).tendsto_at hs).congr
      fun _ ↦ deriv_fun_sum fun _ _ ↦ (differentiableAt_zpow.2 (.inl hs.2)).const_mul _
  refine ((Equiv.addRight 1).hasSum_iff.mpr termwise).congr_fun fun n ↦ ?_
  simp [deriv_zpow, mul_assoc, mul_left_comm]

theorem derivative_mem_convergent (hf : f ∈ convergent r) : derivative ℂ f ∈ convergent r :=
  fun _ hs ↦ (hasSum_deriv_eval hf hs).summable

theorem hasDerivAt_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasDerivAt f.eval ((derivative ℂ f).eval s) s :=
  (analyticOnNhd_eval hf s hs).differentiableAt.hasDerivAt.congr_deriv
    (hasSum_deriv_eval hf hs).tsum_eq.symm

/-! ### Sums of series near the origin -/

section NearZero

variable {f g : ℂ → ℂ} {φ ψ : ℂ⸨X⸩}

/-- On a punctured neighbourhood of `0` the function `f` is the sum of the series `φ`. -/
def HasSumNearZero (φ : ℂ⸨X⸩) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ s in 𝓝[≠] 0, HasSum (fun n : ℤ ↦ φ.coeff n * s ^ n) (f s)

/-- A monomial is the sum of its series. -/
theorem hasSumNearZero_single (n : ℤ) (c : ℂ) : HasSumNearZero (.single n c) (c * · ^ n) :=
  .of_forall (hasSum_coeff_single_mul_zpow n c)

theorem hasSumNearZero_const (c : ℂ) : (algebraMap ℂ ℂ⸨X⸩ c).HasSumNearZero fun _ ↦ c := by
  simpa [algebraMap_eq_hahnSeriesC] using hasSumNearZero_single 0 c

/-- A series that converges on the punctured unit disc has the sum `φ.eval` near zero. -/
theorem hasSumNearZero_eval (mem : φ ∈ convergent 1) : φ.HasSumNearZero φ.eval :=
  eventually_of_mem (sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 one_pos) _) fun _ ↦ hasSum_eval mem

namespace HasSumNearZero

variable (h : φ.HasSumNearZero f)
include h

theorem congr (eq : f =ᶠ[𝓝[≠] 0] g) : φ.HasSumNearZero g := (h.and eq).mono fun _ h ↦ h.2 ▸ h.1

theorem add (hg : ψ.HasSumNearZero g) : (φ + ψ).HasSumNearZero fun s ↦ f s + g s :=
  (h.and hg).mono fun s h ↦ by simpa [add_mul] using h.1.add h.2

theorem sub (hg : ψ.HasSumNearZero g) : (φ - ψ).HasSumNearZero fun s ↦ f s - g s :=
  (h.and hg).mono fun s h ↦ by simpa [sub_mul] using h.1.sub h.2

theorem mul (hg : ψ.HasSumNearZero g) : (φ * ψ).HasSumNearZero fun s ↦ f s * g s := by
  filter_upwards [h, hg, self_mem_nhdsWithin] with s hf hg ne
  exact hasSum_coeff_mul_mul_zpow ne hf hg

theorem pow (n : ℕ) : (φ ^ n).HasSumNearZero fun s ↦ f s ^ n := by
  induction n with
  | zero => simpa using hasSumNearZero_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem zpow_mul (n : ℤ) : HasSumNearZero (.single n 1 * φ) fun s ↦ s ^ n * f s := by
  simpa only [one_mul] using (hasSumNearZero_single n 1).mul h

theorem eval_eq : φ.eval =ᶠ[𝓝[≠] 0] f := h.mono fun _ ↦ HasSum.tsum_eq

/-- The sum of a series that converges near `0` and has no negative powers is analytic at `0`. -/
theorem analyticAt_eval (regular : 0 ≤ φ.orderTop) : AnalyticAt ℂ φ.eval 0 := by
  obtain ⟨r, pos, disc⟩ := mem_nhdsWithin_iff.1 h
  exact (differentiableOn_eval_of_zero_le_orderTop (fun s hs ↦ (disc hs).summable)
    regular).analyticAt (ball_mem_nhds 0 pos)

/-- The sum of a series that converges near `0` and has no negative powers tends to the constant
term at `0`. -/
theorem tendsto_coeff_zero (regular : 0 ≤ φ.orderTop) : Tendsto f (𝓝[≠] 0) (𝓝 (φ.coeff 0)) :=
  eval_zero_right φ ▸ (h.analyticAt_eval regular).continuousAt.continuousWithinAt.congr' h.eval_eq

/-- If `f` is the sum near `0` of a series `c Xⁿ + ⋯`, then `f s / s ^ n` tends to `c`. -/
theorem tendsto_zpow_mul {n : ℤ} {c : ℂ} (start : StartsWith φ n c) :
    Tendsto (fun s ↦ s ^ (-n) * f s) (𝓝[≠] 0) (𝓝 c) := by
  have shifted : StartsWith (.single (-n) 1 * φ) 0 c := by
    simpa using (startsWith_single (-n) 1).mul start
  exact shifted.coeff_eq ▸ (h.zpow_mul _).tendsto_coeff_zero shifted.le

theorem eventually_ne_zero (ne : φ ≠ 0) : ∀ᶠ s in 𝓝[≠] 0, f s ≠ 0 :=
  ((h.tendsto_zpow_mul (startsWith_order φ)).eventually_ne (by simpa)).mono
    fun _ ↦ right_ne_zero_of_mul

/-- A series that converges near `0` is zero if and only if its sum vanishes near `0`. -/
theorem eq_zero_iff : φ = 0 ↔ ∀ᶠ s in 𝓝[≠] 0, f s = 0 :=
  ⟨fun zero ↦ h.mono fun s sum ↦ sum.unique (by simp [zero]),
    fun zero ↦ by_contra fun ne ↦ zero.frequently (h.eventually_ne_zero ne)⟩

/-- Two series that converge near `0` are equal if and only if their sums agree on a punctured
disc. -/
theorem eq_iff (hg : ψ.HasSumNearZero g) : φ = ψ ↔ f =ᶠ[𝓝[≠] 0] g := by
  simpa only [sub_eq_zero] using! (h.sub hg).eq_zero_iff

/-- If `f` is the sum of a Laurent series `φ` on a punctured neighbourhood of `0`, then `f` is
meromorphic at `0`. -/
theorem meromorphicAt : MeromorphicAt f 0 := by
  -- Division by `s ^ n`, where `n` is the order of `φ`, clears the pole: `f s = s ^ n * ψ s`.
  let ψ : ℂ⸨X⸩ := .single (-φ.order) 1 * φ
  have regular : 0 ≤ ψ.orderTop :=
    ((startsWith_single (-φ.order) 1).mul (startsWith_order φ)).le_orderTop
  refine MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.2
    ⟨φ.order, ψ.eval, (h.zpow_mul _).analyticAt_eval regular, ?_⟩
  filter_upwards [(h.zpow_mul (-φ.order)).eval_eq, self_mem_nhdsWithin] with s eq (ne : s ≠ 0)
  simp [ψ, eq, zpow_ne_zero _ ne]

omit h in
/-- A function that is meromorphic at `0` is the sum of a Laurent series near `0`. -/
theorem _root_.MeromorphicAt.exists_hasSumNearZero (hf : MeromorphicAt f 0) :
    ∃ φ, HasSumNearZero φ f := by
  -- Write `f = s ^ n g` with `g` analytic, and take the Taylor series of `g`.
  obtain ⟨n, g, ⟨p, taylor⟩, eq⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.1 hf
  have sum : HasSumNearZero (PowerSeries.mk p.coeff) g := by
    filter_upwards [nhdsWithin_le_nhds (hasFPowerSeriesAt_iff.1 taylor)] with s sum
    simpa [hasSum_coeff_mul_zpow_iff_nat (zero_le_orderTop_coe _), mul_comm (s ^ _)] using sum
  exact ⟨_, (sum.zpow_mul n).congr (eq.mono fun s eq ↦ by simp [eq])⟩

/-- If `f` is the sum of `φ` near `0`, then `1 / f` is the sum of `1 / φ`. For `φ = 0` both
vanish. -/
theorem inv : φ⁻¹.HasSumNearZero f⁻¹ := by
  obtain rfl | ne := eq_or_ne φ 0
  · exact (h.eq_zero_iff.1 rfl).mono fun s zero ↦ by simp [zero]
  obtain ⟨ψ, hψ⟩ := h.meromorphicAt.inv.exists_hasSumNearZero
  have one : φ * ψ = 1 := ((h.mul hψ).eq_iff (hasSumNearZero_single 0 1)).2
    ((h.eventually_ne_zero ne).mono (by simp +contextual))
  rwa [inv_eq_of_mul_eq_one_right one]

end HasSumNearZero

end NearZero

end LaurentSeries
