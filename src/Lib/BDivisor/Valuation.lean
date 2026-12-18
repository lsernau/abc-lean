import Lib.Valuation.AbsoluteValue.ValuativeCriteria
import Lib.Valuation.AbsoluteValue.Real
import Lib.BDivisor.Cone
import Lib.Birational.Dimension
import Lib.Birational.Growth
import Lib.Valuation.Divisorial.Krull
import Lib.Valuation.Discrete.Order

/-!
# Sections of b-divisors and valuation rings

This file relates b-divisors to valuation rings and descends their sections along algebraic
extensions. Let `K / k` be a field extension. A b-divisor `D` is a `ℚ`-divisor on all models of `K`
at once, given by its coefficients `D v` at the real valuations `v : K → ℝ≥0` trivial on `k`; its
sections are the `f` with `v f ≤ exp (D v)`. A valuation ring is over `k` if it contains `k`.

* The coefficient of a b-divisor along a discrete valuation ring over `k` is its value at the real
  valuation `exp (-ord)` of the ring (`ValuationSubring.realValuation`). Under pull-back it is
  multiplied by the ramification index (`CartierBDivisor.pullback_realValuation`).
* If `v f ≤ max v (xᵢ)` holds at all real valuations, it holds at all valuation rings over `k`
  (`isValuativelyDominated_of_mem_sections`), because finitely many inequalities may be tested at
  valuations that are discrete on the elements in them.
* Conjugates of a section of a pull-back of `D` are sections, so its trace from a finite
  separable extension is a section of `D` (`trace_mem_sections`).

These facts are used for pencils, volumes and projective models, in `Lib.BDivisor`.

Reference: Zariski, Samuel, Commutative Algebra II, 1960, App. 4, Thm 1; cf. Rees, Valuations
associated with ideals (II), 1956.
-/

open Finset Module
open scoped NNReal

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {α : Type*} [Fintype α] {x : α → K} {f : K}

/-! ### Coefficients along discrete valuation rings -/

open Classical WithZero WithZeroMulInt in
variable (k) in
/-- The real valuation `exp (-ord_O)` of a discrete valuation ring over `k`: the normalised
valuation, with values in `ℤᵐ⁰`, followed by `n ↦ eⁿ`. The value of a b-divisor at it is the
coefficient along `O`: for the divisor of `f` it is the order of vanishing of `f`. For any other
valuation ring it is the trivial valuation. -/
noncomputable def _root_.ValuationSubring.realValuation (O : ValuationSubring K) :
    RealValuation k K :=
  have one_lt : 1 < (Real.exp 1).toNNReal := by simp
  let exp : ℤᵐ⁰ →*₀o ℝ≥0 := ⟨toNNReal one_lt.ne_bot, (toNNReal_strictMono one_lt).monotone⟩
  ⟨if O.IsOver k then O.discreteValuation.map exp else 1, .of_le_one _ fun a ↦ by
    split_ifs with hO
    · exact (toNNReal_le_one_iff one_lt).2 (discreteValuation_le_one (hO a))
    · exact Valuation.one_apply_le_one _⟩

variable {O : ValuationSubring K} (hO : O.IsOver k)
include hO

/-- The logarithm of the real valuation of `O` is minus the order of vanishing along `O`. -/
theorem log_realValuation (f : K) : Real.log ((O.realValuation k).1 f) = -ord O f := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  · simp [ValuationSubring.realValuation, eq_true hO, WithZeroMulInt.toNNReal_neg_apply, ne,
      ord, Valuation.ord, Real.exp_nonneg]

/-- The ring of the real valuation of a discrete valuation ring `O` over `k` is `O`. -/
theorem valuationSubring_realValuation [IsDiscreteValuationRing O] :
    (O.realValuation k).1.valuationSubring = O := by
  ext f
  simp [← NNReal.coe_le_one, ← Real.log_nonpos_iff, log_realValuation hO, ord_nonneg_iff]

/-- The coefficient along `O` of the hyperplane divisor `v ↦ log max v (xᵢ)` is minus the order of a
coordinate `x a` that is largest at `O`. -/
theorem CartierBDivisor.hyperplaneDivisor_realValuation {a : α}
    (largest : ∀ b, (O.realValuation k).1 (x b) ≤ (O.realValuation k).1 (x a)) :
    hyperplaneDivisor k x (O.realValuation k) = -ord O (x a) := by
  rw [hyperplaneDivisor_apply_of_forall_le largest, log_realValuation hO]

/-- The real valuation of `f` is at most `exp c` if and only if the pole of `f` along `O` has order
at most `c`. So a nonzero section of `D` has a pole of order at most the coefficient of `D`. -/
theorem realValuation_le_exp_iff {c : ℝ} :
    (O.realValuation k).1 f ≤ Real.exp c ↔ (f ≠ 0 → -ord O f ≤ c) := by
  obtain rfl | ne := eq_or_ne f 0
  · simp [Real.exp_nonneg]
  · simp [← Real.log_le_iff_le_exp, log_realValuation hO, pos_iff_ne_zero, ne]

omit hO

variable {k' E : Type*} [Field k'] [Field E] [Algebra k k'] [Algebra k' E] [Algebra K E]
  [Algebra k E] [IsScalarTower k K E] [IsScalarTower k k' E]

/-- Let `O` be a valuation ring of `E` over `k'` and `P` one of `K` over `k`, such that the orders
of the elements of `K` along `O` are `e` times those along `P`. Then the coefficient at `O` of
the pull-back of a b-divisor `X` is `e` times the coefficient of `X` at `P`. -/
theorem CartierBDivisor.pullback_realValuation {O : ValuationSubring E} (hO : O.IsOver k')
    {P : ValuationSubring K} (hP : P.IsOver k) {e : ℕ}
    (ord_eq : ∀ f, ord O (algebraMap K E f) = e * ord P f) (X : CartierBDivisor k K) :
    pullback k' E X (O.realValuation k') = e * X (P.realValuation k) :=
  apply_eq_mul_of_log_eq
    (by simp [RealValuation.comap, log_realValuation hO, log_realValuation hP, ord_eq]) X

/-! ### Real valuations suffice -/

/-- A real valuation of `K / k` extends to a real valuation of `E / k'`, for any extension `E` of
`K` and any field of constants `k' ⊆ E` algebraic over `k`. -/
theorem RealValuation.exists_comap_eq [Algebra.IsAlgebraic k k'] (v : RealValuation k K) :
    ∃ w : RealValuation k' E, w.comap (IsScalarTower.toAlgHom k K E) = v := by
  obtain ⟨w, hw⟩ := exists_valuation_comap_eq E v.1
  -- The ring of an extension `w` contains `k`, hence the elements algebraic over `k`.
  have constants : w.valuationSubring.IsOver k := fun a ↦ show w _ ≤ 1 by
    rw [IsScalarTower.algebraMap_apply k K E, ← Valuation.comap_apply, hw]
    exact v.isOver_valuationSubring a
  exact ⟨⟨w, .of_le_one _ (constants.of_isIntegral k')⟩, Subtype.ext hw⟩

namespace CartierBDivisor

/-- A section of the hyperplane divisor of `x ≠ 0` is valuatively dominated by `x`: at every
valuation ring over `k`, of any rank, it is at most as large as some coordinate `x a`. -/
theorem isValuativelyDominated_of_mem_sections (hx : x ≠ 0)
    (hf : f ∈ (hyperplaneDivisor k x).sections) :
    IsValuativelyDominated k f x := .of_real_valuation fun w constants ↦ by
  -- At a real valuation a largest `x a` bounds `f`.
  let w' : RealValuation k K := ⟨w, .of_le_one _ constants⟩
  obtain ⟨a, -, largest⟩ := exists_ne_zero_forall_map_le w'.1 hx
  refine ⟨a, ?_⟩
  simpa [exp_hyperplaneDivisor_apply hx, maxValue_eq_of_forall_le largest] using! hf w'

/-- Let `f` be a section of the hyperplane divisor of `x ≠ 0`. A valuation ring over `k` that
contains all the `γ * x a` contains `γ * f`. -/
theorem mul_mem_of_mem_sections (hx : x ≠ 0) (hf : f ∈ (hyperplaneDivisor k x).sections)
    {O : ValuationSubring K} (hO : O.IsOver k) {γ : K} (cancels : ∀ a, γ * x a ∈ O) :
    γ * f ∈ O := by
  obtain ⟨a, c, rfl⟩ := isValuativelyDominated_of_mem_sections hx hf O hO
  exact mul_smul_comm c γ (x a) ▸ O.mul_mem _ _ c.2 (cancels a)

/-- A section of `m` times the divisor of poles of `x` has, at every valuation ring over `k`, a pole
that is at most `m` times the largest pole of the `x a`. -/
theorem sections_le_polesLE {m : ℕ} :
    (m • poleDivisor k x).sections ≤ polesLE k x m := fun f hf O hO γ hγ cancels ↦ by
  rw [poleDivisor, ← hyperplaneDivisor_pow] at hf
  refine mul_mem_of_mem_sections (Function.ne_iff.2 ⟨none, by simp⟩) hf hO fun o ↦ ?_
  cases o <;> simp [← mul_pow, pow_mem, hγ, cancels]

/-! ### Conjugates and traces -/

variable {D : CartierBDivisor k K} {g : E}

/-- A `K`-embedding `E → Ω` maps the sections of the pull-back of `D` to `E` to sections of its
pull-back to `Ω`. -/
theorem map_mem_sections_pullback {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω]
    (σ : E →ₐ[K] Ω) (hg : g ∈ (pullback k E D).sections) : σ g ∈ (pullback k Ω D).sections := by
  let := σ.toAlgebra
  have : IsScalarTower k E Ω := .to₁₃₄ k K E Ω
  simpa only [pullback_pullback] using! algebraMap_mem_sections_pullback (k' := k) (E := Ω) hg

/-- Let the field of constants `k' ⊆ E` be algebraic over `k`. An element of `K` that is a section
of the pull-back of `D` to `E / k'` is a section of `D`. -/
theorem mem_sections_of_pullback [Algebra.IsAlgebraic k k']
    (hf : algebraMap K E f ∈ (pullback k' E D).sections) : f ∈ D.sections := fun v ↦ by
  obtain ⟨w, rfl⟩ := v.exists_comap_eq (k' := k') (E := E)
  exact hf w

/-- The trace of a section of the pull-back of `D` to a finite separable extension is a section of
`D`. -/
theorem trace_mem_sections [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hg : g ∈ (pullback k E D).sections) : Algebra.trace K E g ∈ D.sections := by
  apply mem_sections_of_pullback (k' := k) (E := AlgebraicClosure K)
  rw [trace_eq_sum_embeddings]
  exact sum_mem fun σ _ ↦ map_mem_sections_pullback σ hg

end CartierBDivisor

end FunctionField

