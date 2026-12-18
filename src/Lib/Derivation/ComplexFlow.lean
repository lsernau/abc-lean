import Lib.Analysis.PolyBounded
import Lib.Complex.Holomorphic.Montel
import Lib.Derivation.Taylor
import Lib.PowerSeries.Majorant

/-!
# The complex flow of a derivation

This file constructs the integral curves of an algebraic vector field, with a lower bound for their
time of existence. Let `D` be a derivation of a `k`-algebra `A`, where `k` maps to `ℂ`, and let
`φ : A → ℂ` be a complex point. After the time `t` the flow of `D` moves `φ` to the point whose
value at `a` is the *Lie series* `∑ φ (Dⁿ a) tⁿ / n!`, the sum at `t` (`PowerSeries.sumAt`) of the
Taylor series of `a` along `D`.

If `D` preserves `k[a₁, …, aₙ]`, the Lie series of all members of this ring converge on a disc whose
radius is the inverse of a polynomial in `max |φ aᵢ|` (`exists_sizeLE_taylorSeries`). So on a
finitely generated algebra the flow exists for small times and is analytic in the time and in the
parameter `y` of an entire family of starting points `φ y` (`eventually_flow`). The proof is
Cauchy's method of majorants: the partial sums of the absolute values of the terms
(`PowerSeries.majorant`) are ring seminorms, and Picard's iteration bounds them on the generators.
`New.GeneralType.Hyperbolic.LogVectorField.Flow`, `Lib.Derivation.Bernstein` and
`Lib.Complex.Curvature.Volume` use these flows.

Reference: Cauchy's existence theorem by majorants; Gröbner, Die Lie-Reihen und ihre Anwendungen,
1960, ch. 1.
-/

open Finset Metric PowerSeries
open scoped NNReal

/-! ### Sums of power series -/

namespace PowerSeries

variable {k : Type*} [CommRing k] [Algebra k ℂ] {r : ℝ≥0} {f : ℂ⟦X⟧} {t : ℂ}

/-- The sum `∑ fₙ tⁿ` of a complex power series at `t`. It is `0` where the series is not
summable. -/
noncomputable def sumAt (f : ℂ⟦X⟧) (t : ℂ) : ℂ := ∑' n : ℕ, coeff n f * t ^ n

@[simp]
theorem sumAt_zero : f.sumAt 0 = constantCoeff f := by
  rw [sumAt, tsum_eq_single 0 (by simp +contextual)]
  simp

@[simp]
theorem sumAt_C (c : ℂ) : (C c).sumAt t = c := by simp [sumAt, coeff_C]

/-- The size of a series at the radius `r` bounds all finite sums of the absolute values of its
terms at a point `‖t‖ < r`. -/
theorem SizeLE.sum_norm_le {B : ℝ} (hf : SizeLE r f B) (ht : t ∈ ball 0 r) (S : Finset ℕ) :
    ∑ n ∈ S, ‖coeff n f * t ^ n‖ ≤ B := by
  obtain ⟨N, subset⟩ := S.exists_nat_subset_range
  grw [subset, ← hf N, majorant_apply, norm_mul_le, norm_pow_le, mem_ball_zero_iff.1 ht]

/-- The majorant of `f` with `n + 1` terms is at most `|f 0|` plus `r` times that of `f'` with `n`
terms, as `f` is `f 0` plus the integral of `f'`. -/
theorem majorant_succ_le (n : ℕ) :
    majorant r (n + 1) f ≤ ‖f.constantCoeff‖ + r * majorant r n f.derivative := by
  rw [majorant_apply, sum_range_succ', add_comm, majorant_apply, mul_sum]
  refine add_le_add (by simp) (sum_le_sum fun j _ ↦ ?_)
  have one_le : 1 ≤ ‖(j + 1 : ℂ)‖ := by norm_cast; simp
  grw [coeff_derivative, norm_mul, ← one_le]
  exact le_of_eq (by ring)

/-- If all values of `T : B → ℂ⟦X⟧` converge absolutely at the radius `r`, then their sums at a
point `‖t‖ < r` form a complex point of `B`, by Cauchy's product formula. -/
theorem exists_algHom_eq_sumAt {B : Type*} [CommRing B] [Algebra k B] (T : B →ₐ[k] ℂ⟦X⟧)
    (h : ∀ b, T b ∈ convergentAt r) (ht : t ∈ ball 0 r) :
    ∃ ψ : B →ₐ[k] ℂ, ∀ b, ψ b = (T b).sumAt t := by
  have summable (b : B) : Summable fun n : ℕ ↦ ‖(T b).coeff n * t ^ n‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) ((h b).choose_spec.sum_norm_le ht)
  refine ⟨
    { toFun b := (T b).sumAt t
      map_one' := by simpa using sumAt_C 1
      map_zero' := by simp [sumAt]
      commutes' := by simp [algebraMap_apply]
      map_add' a b := by
        simpa [sumAt, add_mul] using (summable a).of_norm.tsum_add (summable b).of_norm
      map_mul' a b := ?_ }, fun _ ↦ rfl⟩
  simp only [sumAt]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable a) (summable b)]
  -- The terms are the coefficients of `rescale t`, which is a ring homomorphism.
  simp only [mul_comm _ (t ^ _), ← coeff_rescale]
  simp only [map_mul, coeff_mul]

/-- A power series is differentiated term by term inside its disc of convergence. -/
theorem hasDerivAt_sumAt {B : ℝ} (hf : SizeLE r f B) (ht : t ∈ ball 0 r) :
    HasDerivAt f.sumAt (f.derivative.sumAt t) t := by
  obtain ⟨analytic, termwise⟩ := SeveralVariables.analyticAt_tsum
    (f := fun (n : ℕ) w ↦ coeff n f * w ^ n) (isOpen_ball.mem_nhds ht) (by fun_prop)
    continuousOn_const fun _ ↦ hf.sum_norm_le
  have shifted : HasSum (fun n : ℕ ↦ coeff n f.derivative * t ^ n) (deriv f.sumAt t) := by
    simpa [coeff_derivative, mul_assoc] using! (hasSum_nat_add_iff' 1).2 (termwise 1)
  exact analytic.differentiableAt.hasDerivAt.congr_deriv shifted.tsum_eq.symm

end PowerSeries

namespace Derivation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [Algebra k ℂ]
  {D : Derivation k A A} {φ : A →ₐ[k] ℂ} {r : ℝ≥0}

variable {n : ℕ} {a b : A} {t : ℂ}

/-! ### Majorants -/

/-- For a homomorphism `ψ : A → ℂ⟦X⟧` over `k`, a radius `r` and a number of terms `n`, let `ν a` be
the sum `∑_{j < n} |fⱼ| rʲ` for the series `f = ψ a` (`majorant`). If `b` lies in `k[S]`, then
`ν b ≤ C (1 + max_{a ∈ S} ν a) ^ N` (`IsPolyBounded`), where `C` and `N` do not depend on the triple
`p = (ψ, r, n)`. -/
theorem _root_.PowerSeries.isPolyBounded_majorant {S : Finset A}
    (hb : b ∈ Algebra.adjoin k (S : Set A)) :
    letI ν (p : (A →ₐ[k] ℂ⟦X⟧) × ℝ≥0 × ℕ) (a : A) := majorant p.2.1 p.2.2 (p.1 a)
    IsPolyBounded ⊤ (ν · b) (ν · ∘ ((↑) : S → A)) := by
  -- The elements with such a bound form a subalgebra, as majorants are ring seminorms.
  induction hb using Algebra.adjoin_induction with
  | mem b hb => exact isPolyBounded_self.apply (⟨b, hb⟩ : S)
  | algebraMap c =>
    exact (isPolyBounded_const ‖algebraMap k ℂ c‖).of_le (.of_forall fun p ↦ by
      simpa [PowerSeries.algebraMap_apply] using sizeLE_C _ _)
  | add a b _ _ ha hb => exact (ha.add hb).of_le (.of_forall (by simp [map_add_le_add]))
  | mul a b _ _ ha hb => exact (ha.mul hb).of_le (.of_forall (by simp [map_mul_le_mul]))

/-- The Lie series of an eigenvector of `D` converges at every radius: it is an exponential
series. -/
theorem taylorSeries_mem_convergentAt_of_apply_eq_smul {c : k} (eigen : D a = c • a) :
    D.taylorSeries φ a ∈ convergentAt r := by
  have iterate (n : ℕ) : D^[n] a = c ^ n • a := by
    induction n <;> simp [Function.iterate_succ_apply', smul_smul, pow_succ, *]
  have exponential := (Real.summable_pow_div_factorial (‖algebraMap k ℂ c‖ * r)).mul_left ‖φ a‖
  refine mem_convergentAt_of_summable (exponential.congr fun j ↦ ?_)
  simp [coeff_taylorSeries, iterate, Algebra.smul_def (A := ℂ), field, mul_pow]

/-! ### The flow -/

variable (D φ t) in
open Classical in
/-- The complex point reached from `φ` by flowing along `D` for the time `t`: its values are the
sums of the Lie series. Where these sums do not form a point, it is `φ`. A series that is not
summable counts as `0`. -/
noncomputable def flow : A →ₐ[k] ℂ :=
  if h : ∃ ψ : A →ₐ[k] ℂ, ∀ a, ψ a = (D.taylorSeries φ a).sumAt t then h.choose else φ

/-- If the Lie series of `a` has the sum `φ a`, then the flow does not change the value of `a`. -/
theorem flow_apply_eq_self (eq : (D.taylorSeries φ a).sumAt t = φ a) : D.flow φ t a = φ a := by
  rw [flow]
  split_ifs with point
  · rw [point.choose_spec, eq]
  · rfl

@[simp]
theorem flow_zero : D.flow φ 0 = φ := AlgHom.ext fun _ ↦ flow_apply_eq_self (by simp)

/-- If `D a = 0`, then `a` is constant along the flow. -/
theorem flow_of_apply_eq_zero (constant : D a = 0) : D.flow φ t a = φ a :=
  have series : D.taylorSeries φ a = C (φ a) :=
    D.isCommuting_const.taylor_eq_C φ fun _ ↦ constant
  flow_apply_eq_self (by simp [series])

section

variable (converges : ∀ b, D.taylorSeries φ b ∈ convergentAt r) (ht : t ∈ ball 0 r)
include converges ht

/-- If all Lie series at `φ` converge absolutely at the radius `r`, their sums at a time `‖t‖ < r`
are the values at the point reached. -/
theorem flow_apply : D.flow φ t a = (D.taylorSeries φ a).sumAt t := by
  have point := exists_algHom_eq_sumAt _ converges ht
  simpa only [flow, dite_eq_left point] using point.choose_spec a

/-- If all Lie series at `φ` converge absolutely at the radius `r`, the flow from `φ` solves its
differential equation for `‖t‖ < r`. -/
theorem hasDerivAt_flow : HasDerivAt (D.flow φ · a) (D.flow φ t (D a)) t := by
  rw [flow_apply converges ht, ← derivative_taylorSeries]
  exact (hasDerivAt_sumAt (converges a).choose_spec ht).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem ht).mono fun _ ↦ flow_apply converges)

end

/-! ### Flows for a polynomial time -/

/-- **Cauchy's majorant theorem.** If `D` preserves `k[S]`, for a finite set `S`, there is an
exponent `e` such that, for each `R` and each `b` in `k[S]`, the majorants of the Lie series of `b`
at the radius `(2 + R) ^ (-e)` have one bound at all points where `|a| ≤ R` for all `a` in `S`. -/
theorem exists_sizeLE_taylorSeries {S : Finset A}
    (stable : ∀ a ∈ S, D a ∈ Algebra.adjoin k (S : Set A)) :
    ∃ e : ℕ, ∀ R : ℝ≥0, ∀ b ∈ Algebra.adjoin k (S : Set A), ∃ B, ∀ φ : A →ₐ[k] ℂ,
      (∀ a ∈ S, ‖φ a‖ ≤ R) → SizeLE ((2 + R) ^ e)⁻¹ (D.taylorSeries φ b) B := by
  -- Picard's iteration: while the point stays below `T = 2 + R`, its speed is at most `T ^ e`.
  obtain ⟨e, speed⟩ :=
    (IsPolyBounded.pi fun a : S ↦ isPolyBounded_majorant (stable a a.2)).exists_le_pow
  refine ⟨e, fun R b hb ↦ ?_⟩
  set T := 2 + R
  have hT : (2 : ℝ) ≤ T := by simp [T]
  have picard (φ : A →ₐ[k] ℂ) (small : ∀ a ∈ S, ‖φ a‖ ≤ R) (n : ℕ) :
      ‖fun a : S ↦ majorant (T ^ e)⁻¹ n (D.taylorSeries φ a)‖ ≤ T := by
    induction n with
    | zero => simp [majorant_apply, ← Pi.zero_def]
    | succ n ih =>
      refine (pi_norm_le_iff_of_nonneg T.2).2 fun a ↦ ?_
      have step : majorant (T ^ e)⁻¹ n (D.taylorSeries φ (D a)) ≤ T ^ e := by
        simpa using (norm_le_pi_norm _ a).trans <|
          speed (D.taylorSeries φ, (T ^ e)⁻¹, n) T hT ih
      rw [Real.norm_of_nonneg (apply_nonneg ..)]
      calc _ ≤ ‖φ a‖ + (T ^ e : ℝ)⁻¹ * majorant (T ^ e)⁻¹ n (D.taylorSeries φ (D a)) := by
            simpa [derivative_taylorSeries] using
              majorant_succ_le (r := (T ^ e)⁻¹) (f := D.taylorSeries φ a) n
        _ ≤ R + (T ^ e : ℝ)⁻¹ * T ^ e := by grw [small a a.2, step]
        _ ≤ T := by grw [inv_mul_le_one, one_le_two, add_comm, NNReal.coe_add, NNReal.coe_two]
  -- While the majorants of the generators are at most `T`, those of `b` are at most `T ^ d`.
  obtain ⟨d, le⟩ := (isPolyBounded_majorant hb).exists_le_pow
  refine ⟨T ^ d, fun φ small n ↦ (le_abs_self _).trans ?_⟩
  exact le (D.taylorSeries φ, _, n) T hT (picard φ small n)

/-- **The flow exists for a uniform time.** Let `A` be finitely generated, and let each element be
bounded on a set `K` of complex points. Then at all small radii `r` the Lie series of each element
has one bound for its weighted `ℓ¹` norm (`SizeLE`) at the points of `K`. -/
theorem exists_forall_sizeLE [finiteType : Algebra.FiniteType k A] (D : Derivation k A A)
    {K : Set (A →ₐ[k] ℂ)} (bounded : ∀ a, ∃ C, ∀ φ ∈ K, ‖φ a‖ ≤ C) :
    ∃ B : A → ℝ, ∀ᶠ r in nhds 0, ∀ φ ∈ K, ∀ a, SizeLE r (D.taylorSeries φ a) (B a) := by
  -- Take generators `S` and a bound `R` for them on `K`.
  obtain ⟨S, generates⟩ := finiteType.out
  have top (a) : a ∈ Algebra.adjoin k (S : Set A) := by simp [generates]
  choose C le using bounded
  let R := S.sup (‖C ·‖₊)
  have small (φ) (mem : φ ∈ K) (a) (ha : a ∈ S) : ‖φ a‖ ≤ R := by
    grw [le a φ mem, Real.le_norm_self (C a), ← coe_nnNorm, le_sup (f := (‖C ·‖₊)) ha]
  -- The majorant theorem gives the radius `(2 + R) ^ (-e)`, and so all smaller ones.
  obtain ⟨e, picard⟩ := D.exists_sizeLE_taylorSeries fun _ _ ↦ top _
  choose B size using fun a ↦ picard R a (top a)
  use B
  filter_upwards [eventually_le_nhds (show 0 < ((2 + R) ^ e)⁻¹ by positivity)] with r hr φ mem a n
  grw [← size a φ (small φ mem) n, majorant_apply, majorant_apply, hr]

/-- **Existence of the flow.** Let `A` be finitely generated and let the complex point `φ y` depend
analytically on `y`. For all small times, uniformly for `y` in a compact set, the flow of a
derivation from `φ y` is jointly analytic in the time and in `y`, and it solves its differential
equation. -/
theorem eventually_flow [Algebra.FiniteType k A] (D : Derivation k A A)
    {φ : E → A →ₐ[k] ℂ} (hφ : ∀ y a, AnalyticAt ℂ (φ · a) y)
    {Q : Set E} (hQ : IsCompact Q) :
    ∀ᶠ t in nhds 0, ∀ y ∈ Q, ∀ a, AnalyticAt ℂ (fun q : ℂ × E ↦ D.flow (φ q.2) q.1 a) (t, y) ∧
      HasDerivAt (D.flow (φ y) · a) (D.flow (φ y) t (D a)) t := by
  -- On a compact neighbourhood `K` of `Q` each Lie series has a bounded size at one radius `r`.
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, hK, subset⟩ := exists_compact_superset hQ
  obtain ⟨B, sizes⟩ := D.exists_forall_sizeLE (K := φ '' K) fun a ↦ by
    simpa using hK.exists_bound_of_continuousOn fun y _ ↦ (hφ y a).continuousAt.continuousWithinAt
  obtain ⟨r, r_pos, size⟩ := sizes.exists_gt
  rw [Set.forall_mem_image] at size
  filter_upwards [ball_mem_nhds 0 r_pos] with t ht y hy a
  refine ⟨?_, hasDerivAt_flow (⟨_, size (interior_subset <| subset hy) ·⟩) ht⟩
  -- Near `(t, y)` the values are sums of entire terms, whose absolute values have bounded sums.
  have near : ball 0 r ×ˢ K ∈ nhds (t, y) :=
    prod_mem_nhds (isOpen_ball.mem_nhds ht) (mem_interior_iff_mem_nhds.1 (subset hy))
  let term (n : ℕ) (q : ℂ × E) := (D.taylorSeries (φ q.2) a).coeff n * q.1 ^ n
  have entire (n) : Differentiable ℂ (term n) := by
    have iterate : Differentiable ℂ (φ · (D^[n] a)) := fun y ↦ (hφ y _).differentiableAt
    simp only [term, coeff_taylorSeries, div_eq_mul_inv]
    fun_prop
  have sum : AnalyticAt ℂ (∑' n, term n ·) (t, y) :=
    (SeveralVariables.analyticAt_tsum near (entire · |>.differentiableOn) continuousOn_const
      fun q hq ↦ (size hq.2 a).sum_norm_le hq.1).1
  exact sum.congr <| Filter.eventually_of_mem near fun q hq ↦
    (flow_apply (⟨_, size hq.2 ·⟩) hq.1).symm

/-- A derivation of a finitely generated algebra has an analytic integral curve `Φ` through each
complex point: near `t = 0` the derivative of `Φ t a` is `Φ t (D a)`. -/
theorem exists_integralCurve [Algebra.FiniteType k A] (D : Derivation k A A) (φ : A →ₐ[k] ℂ) :
    ∃ Φ : ℂ → A →ₐ[k] ℂ, Φ 0 = φ ∧
      ∀ᶠ t in nhds 0, ∀ a, AnalyticAt ℂ (Φ · a) t ∧ HasDerivAt (Φ · a) (Φ t (D a)) t := by
  -- Take the flow of the constant family `y ↦ φ`, and fix the parameter `y = 0`.
  refine ⟨D.flow φ, flow_zero, ?_⟩
  filter_upwards [D.eventually_flow (φ := fun _ : ℂ ↦ φ) (fun _ _ ↦ analyticAt_const)
    (isCompact_singleton (x := 0))] with t flows a
  obtain ⟨joint : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ D.flow φ q.1 a) (t, 0), solves⟩ := flows 0 rfl a
  exact ⟨joint.curry_left, solves⟩

end Derivation
