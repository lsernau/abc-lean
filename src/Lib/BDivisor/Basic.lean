import Lib.Projective.Cone.Segre
import Lib.Valuation.ZariskiRiemann.Chart
import Lib.Valuation.Ball
import Lib.Valuation.Extension.Finite
import Lib.Valuation.LinearAlgebra.MaxValue

/-!
# Cartier b-divisors

This file defines Cartier b-divisors, the divisors on all models of a function field `K / k` at
once, as functions on valuations. A *real valuation* is a multiplicative valuation `v : K → ℝ≥0`
that is trivial on `k`, such as `exp (-ord)` at a prime divisor. A finite family `x` in `K` has the
*hyperplane divisor* `v ↦ log max v(xᵢ)` and the *divisor of poles* `v ↦ log max (1, v(xᵢ))`. A
*Cartier b-divisor* (`CartierBDivisor`), or *b-divisor* for short, is a rational linear combination
of hyperplane divisors, that is, the pull-back of a `ℚ`-Cartier divisor on some projective model.
Its *sections* are the `f` with `log v(f) ≤ D v` for all `v`. Pull-backs are defined in these terms.

The basic tool is `mem_sections_sub_hyperplaneDivisor`: for `x ≠ 0`, a function `f` is a section of
`D` minus the hyperplane divisor of `x` if and only if all `f * xᵢ` are sections of `D`. At `f = 1`
it says that the hyperplane divisor is the least b-divisor of which all `xᵢ` are sections
(`hyperplaneDivisor_le_iff`). This turns statements on sections into inequalities between functions.
`Lib.BDivisor.Cone`, and through it the theory of volumes, builds on this file.

Reference: Boucksom, de Fernex, Favre, *The volume of an isolated singularity*, 2010, Lemmas 1.1,
1.5, Def 1.7; Shokurov 2003.
-/

open Finset Module
open scoped NNReal Real

noncomputable section

namespace FunctionField

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- A real valuation of `K / k`: a multiplicative valuation of `K` with values in the nonnegative
reals that is trivial on the constants `k`. The basic example is `exp (-ord)` at a prime divisor. -/
def RealValuation := {v : Valuation K ℝ≥0 // v.IsTrivialOn k}

instance (v : RealValuation k K) : v.1.IsTrivialOn k := v.2

variable {k K} in
/-- The ring of a real valuation of `K / k` contains `k`. -/
theorem RealValuation.isOver_valuationSubring (v : RealValuation k K) :
    v.1.valuationSubring.IsOver k :=
  v.2.valuation_algebraMap_le_one

/-- The Cartier b-divisors, as a space of real functions on the real valuations: the span over `ℚ`
of the functions `v ↦ log max v(xᵢ)` for finite families `x`. -/
def cartierBDivisors : Submodule ℚ (RealValuation k K → ℝ) :=
  .span ℚ (.range fun (x : Σ l, Fin l → K) v ↦ Real.log (maxValue v.1 x.2 : ℝ≥0))

/-- A *Cartier b-divisor* of `K / k`: a `ℚ`-Cartier divisor on some projective model, up to
pull-back to higher models, given by its coefficient `D v` at each real valuation `v`. For a Cartier
divisor this is `-log v(f)`, where `f` is a local equation at the centre of `v`. -/
def CartierBDivisor : Type _ := cartierBDivisors k K

variable {k K} {k' E : Type*} [Field k'] [Field E] [Algebra k' E] [Algebra K E] [Algebra k k']
  [Algebra k E] [IsScalarTower k K E] [IsScalarTower k k' E]

/-- The restriction of a valuation of `E / k'` to `K / k` along a `k`-embedding of `K` in `E`. -/
def RealValuation.comap (w : RealValuation k' E) (φ : K →ₐ[k] E) : RealValuation k K :=
  ⟨w.1.comap φ, ⟨fun a ha ↦ by
    simpa [IsScalarTower.algebraMap_apply k k' E] using w.2.eq_one _ ((map_ne_zero _).mpr ha)⟩⟩

namespace CartierBDivisor

instance :
    AddCommGroup (CartierBDivisor k K) := inferInstanceAs (AddCommGroup (cartierBDivisors k K))

instance : Module ℚ (CartierBDivisor k K) := inferInstanceAs (Module ℚ (cartierBDivisors k K))

instance : FunLike (CartierBDivisor k K) (RealValuation k K) ℝ where
  coe D := D.1
  coe_injective _ _ h := Subtype.ext h

/-- The order is pointwise: `D ≤ D'` if `D v ≤ D' v` at every real valuation `v` (`le_def`). So
`0 ≤ D` says that `D` is effective. -/
instance : PartialOrder (CartierBDivisor k K) := .lift _ DFunLike.coe_injective

variable {D D' : CartierBDivisor k K} {v : RealValuation k K} {f g : K}
  {α β : Type*} [Fintype α] [Fintype β] {x : α → K} {z : β → K}

@[ext] theorem ext (h : ∀ v, D v = D' v) : D = D' := DFunLike.ext _ _ h

@[simp] theorem zero_apply : (0 : CartierBDivisor k K) v = 0 := rfl

@[simp] theorem add_apply : (D + D') v = D v + D' v := rfl

@[simp] theorem neg_apply : (-D) v = -D v := rfl

@[simp] theorem sub_apply : (D - D') v = D v - D' v := rfl

@[simp] theorem smul_apply (c : ℚ) : (c • D) v = c * D v := Rat.smul_def c (D v)

@[simp] theorem nsmul_apply (m : ℕ) : (m • D) v = m * D v := nsmul_eq_mul m (D v)

omit [Fintype α] in
@[simp] theorem sum_apply {s : Finset α} {X : α → CartierBDivisor k K} :
    (∑ a ∈ s, X a) v = ∑ a ∈ s, X a v :=
  map_sum (.proj v ∘ₗ (cartierBDivisors k K).subtype) X s

theorem le_def : D ≤ D' ↔ ∀ v, D v ≤ D' v := .rfl

/-- A b-divisor can be divided by each integer `m > 0`. -/
theorem exists_nsmul_eq {m : ℕ} (hm : 0 < m) (D : CartierBDivisor k K) :
    ∃ P : CartierBDivisor k K, m • P = D :=
  ⟨(m : ℚ)⁻¹ • D, ext fun v ↦ by simp [hm.ne']⟩

instance : IsOrderedAddMonoid (CartierBDivisor k K) where
  add_le_add_left _ _ h _ v := add_le_add_left (h v) _

variable (k) in
/-- The hyperplane divisor `v ↦ log max v(x a)`: up to a principal divisor, the pull-back of a
hyperplane under the rational map with homogeneous coordinates `x`. It is the least b-divisor of
which all `x a` are sections, except that it is zero if `x = 0`. -/
def hyperplaneDivisor (x : α → K) : CartierBDivisor k K :=
  ⟨fun v ↦ Real.log (maxValue v.1 x : ℝ≥0), Submodule.subset_span
    ⟨⟨_, x ∘ (Fintype.equivFin α).symm⟩, by
      simp only [maxValue, ← univ_map_equiv_to_embedding (Fintype.equivFin α).symm, sup_map]
      rfl⟩⟩

variable (k) in
/-- The divisor of poles `v ↦ log⁺ max v(x a)` of a finite family of functions: the hyperplane
divisor of `(1 : x)`, and the least effective b-divisor of which all `x a` are sections. -/
def poleDivisor (x : α → K) : CartierBDivisor k K :=
  hyperplaneDivisor k fun a : Option α ↦ a.elim 1 x

variable (k) in
/-- The principal divisor `div f`, which is `v ↦ -log v(f)`; it is zero if `f = 0`. -/
def principal (f : K) : CartierBDivisor k K := -hyperplaneDivisor k ![f]

/-- The space `H⁰(D)` of sections of `D`: the functions `f` with `v(f) ≤ exp (D v)` at every real
valuation, that is, `f = 0` or `div f + D ≥ 0`. -/
def sections (D : CartierBDivisor k K) : Submodule k K :=
  .copy (⨅ v : RealValuation k K, v.1.ball k (D v))
    {f | ∀ v : RealValuation k K, v.1 f ≤ Real.exp (D v)}
    (by ext; simp [Valuation.mem_ball])

/-- The dimension `ℓ(D) = h⁰(D)` over `k` of the space of sections of `D`. -/
def ell (D : CartierBDivisor k K) : ℕ := finrank k D.sections

variable (k' E) in
/-- The pull-back of b-divisors from `K / k` to an extension `E / k'`: its coefficient at a
valuation of `E` is the coefficient at the restriction of that valuation to `K`. -/
def pullback : CartierBDivisor k K →ₗ[ℚ] CartierBDivisor k' E :=
  let φ := LinearMap.funLeft ℚ ℝ fun w : RealValuation k' E ↦
    w.comap (IsScalarTower.toAlgHom k K E)
  have le : cartierBDivisors k K ≤ (cartierBDivisors k' E).comap φ :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun x ↦
      Submodule.subset_span ⟨⟨_, algebraMap K E ∘ x.2⟩, rfl⟩
  φ.restrict le

/-! ### Hyperplane divisors -/

theorem hyperplaneDivisor_apply : hyperplaneDivisor k x v = Real.log (maxValue v.1 x : ℝ≥0) := rfl

/-- The divisor of poles of `x` is the positive part of the hyperplane divisor of `x`. -/
theorem poleDivisor_apply : poleDivisor k x v = log⁺ (maxValue v.1 x : ℝ≥0) := by
  rw [Real.posLog_eq_log_max_one NNReal.zero_le_coe]
  simp [poleDivisor, hyperplaneDivisor_apply, maxValue, univ_option, insertNone, Function.comp_def]

theorem poleDivisor_single_apply (v : RealValuation k K) : poleDivisor k ![f] v = log⁺ (v.1 f) := by
  simp [poleDivisor_apply, maxValue]

theorem principal_apply : principal k f v = -Real.log (v.1 f) := by
  simp [principal, hyperplaneDivisor_apply, maxValue]

/-- The divisor of a power: `div (f ^ j) = j div f`. -/
theorem principal_pow (j : ℕ) : principal k (f ^ j) = j • principal k f :=
  ext fun v ↦ by simp [principal_apply]

@[simp] theorem hyperplaneDivisor_zero : hyperplaneDivisor k (0 : α → K) = 0 := by
  ext v
  simp [hyperplaneDivisor_apply, maxValue_eq_zero_iff.2]

/-- For `x ≠ 0`, the exponential of the hyperplane divisor at `v` is the largest of the `v(x a)`. -/
theorem exp_hyperplaneDivisor_apply (hx : x ≠ 0) :
    Real.exp (hyperplaneDivisor k x v) = (maxValue v.1 x : ℝ≥0) := by
  rw [hyperplaneDivisor_apply, Real.exp_log (mod_cast maxValue_pos v.1 hx)]

/-- For `x ≠ 0`, the hyperplane divisor at `v` is at most `c` if and only if all
`v(x a) ≤ exp c`. -/
theorem hyperplaneDivisor_apply_le_iff (hx : x ≠ 0) {c : ℝ} :
    hyperplaneDivisor k x v ≤ c ↔ ∀ a, v.1 (x a) ≤ Real.exp c := by
  rw [← Real.exp_le_exp, exp_hyperplaneDivisor_apply hx]
  exact maxValue_le_iff (γ := NNReal.mk _ (Real.exp_nonneg _))

/-- The divisor of poles at `v` is at most `c` if and only if `c ≥ 0` and all `v(x a) ≤ exp c`. -/
theorem poleDivisor_apply_le_iff {c : ℝ} :
    poleDivisor k x v ≤ c ↔ 0 ≤ c ∧ ∀ a, v.1 (x a) ≤ Real.exp c := by
  simp [poleDivisor, hyperplaneDivisor_apply_le_iff, funext_iff, Option.forall]

/-- The coefficient of a hyperplane divisor at `v` is `log v(x a)`, for any coordinate `x a` of
largest value. -/
theorem hyperplaneDivisor_apply_of_forall_le {a : α} (largest : ∀ b, v.1 (x b) ≤ v.1 (x a)) :
    hyperplaneDivisor k x v = Real.log (v.1 (x a)) := by
  rw [hyperplaneDivisor_apply, maxValue_eq_of_forall_le largest]

/-- The hyperplane divisor depends only on the set of coordinates. -/
theorem hyperplaneDivisor_congr (h : Set.range x = Set.range z) :
    hyperplaneDivisor k x = hyperplaneDivisor k z := by
  ext v
  simp only [hyperplaneDivisor_apply, maxValue, sup_univ_eq_ciSup, iSup, Set.range_comp' v.1, h]

/-- Raising the coordinates to the `m`-th power multiplies the hyperplane divisor by `m`. -/
theorem hyperplaneDivisor_pow (x : α → K) (m : ℕ) :
    hyperplaneDivisor k (x ^ m) = m • hyperplaneDivisor k x := by
  -- The largest of the `v(x a) ^ m` is the `m`-th power of the largest `v(x a)`.
  ext v
  obtain _ | _ := isEmpty_or_nonempty α
  · simp [hyperplaneDivisor_apply, maxValue]
  · simp [hyperplaneDivisor_apply, maxValue, sup_univ_eq_ciSup, ← NNReal.iSup_pow]

/-- A multiple of a divisor of poles is a divisor of poles: take powers of the functions. -/
theorem poleDivisor_pow (x : α → K) (m : ℕ) : poleDivisor k (x ^ m) = m • poleDivisor k x := by
  rw [poleDivisor, poleDivisor, ← hyperplaneDivisor_pow]
  congr with (_ | _) <;> simp

/-! ### Combinations of hyperplane divisors -/

variable (D) in
theorem mem_span_hyperplaneDivisor :
    D ∈ Submodule.span ℚ (.range fun x : Σ l, Fin l → K ↦ hyperplaneDivisor k x.2) :=
  (Submodule.apply_mem_span_image_iff_mem_span (cartierBDivisors k K).injective_subtype).1
    (Submodule.span_mono (Set.range_comp ..).le D.2)

/-- If the valuation `v` is the `e`-th power of `w`, then `D v = e * D w` for every b-divisor
`D`. -/
theorem apply_eq_mul_of_log_eq {w : RealValuation k K} {e : ℕ}
    (log_eq : ∀ f ≠ 0, Real.log (v.1 f) = e * Real.log (w.1 f)) (D : CartierBDivisor k K) :
    D v = e * D w := by
  -- Both sides are linear in `D`. For a hyperplane divisor, compare a coordinate `x a` that is
  -- largest at `v` with a coordinate `x b` that is largest at `w`.
  refine LinearMap.eqOn_span' (f := .proj v) (g := (e : ℝ) • .proj w) ?_ D.2
  rintro _ ⟨⟨_, x⟩, rfl⟩
  change hyperplaneDivisor k x v = e * hyperplaneDivisor k x w
  obtain rfl | ne := eq_or_ne x 0
  · simp
  obtain ⟨a, ha, at_v⟩ := exists_ne_zero_forall_map_le v.1 ne
  obtain ⟨b, hb, at_w⟩ := exists_ne_zero_forall_map_le w.1 ne
  rw [hyperplaneDivisor_apply_of_forall_le at_v, hyperplaneDivisor_apply_of_forall_le at_w]
  apply le_antisymm
  · grw [log_eq _ ha, at_w a]
    exact w.1.pos_iff.2 ha
  · grw [← log_eq _ hb, at_v b]
    exact v.1.pos_iff.2 hb

/-! ### Sections -/

theorem mem_sections : f ∈ D.sections ↔ ∀ v : RealValuation k K, v.1 f ≤ Real.exp (D v) := .rfl

/-- The function `1` is a section of `D` if and only if `D` is effective. -/
theorem one_mem_sections : 1 ∈ D.sections ↔ 0 ≤ D := by simp [mem_sections, le_def]

theorem sections_mono (h : D ≤ D') : D.sections ≤ D'.sections :=
  fun _ hf v ↦ (hf v).trans (Real.exp_le_exp.2 (h v))

/-- Multiplying sections adds their divisors. -/
instance : SetLike.GradedMonoid (sections (k := k) (K := K)) where
  one_mem := one_mem_sections.2 le_rfl
  mul_mem _ _ _ _ hf hg v := v.1.mul_mem_ball (K := k) (hf v) (hg v)

/-- The product of a section of `D` and a section of `D'` is a section of `D + D'`. -/
theorem mul_mem_sections (hf : f ∈ D.sections) (hg : g ∈ D'.sections) : f * g ∈ (D + D').sections :=
  SetLike.mul_mem_graded hf hg

/-- The `m`-th power of a section of `D` is a section of `m • D`. -/
theorem pow_mem_sections (hf : f ∈ D.sections) (m : ℕ) : f ^ m ∈ (m • D).sections :=
  SetLike.pow_mem_graded m hf

/-! ### The least b-divisor with given sections -/

/-- For `x ≠ 0`, a function `f` is a section of `D` minus the hyperplane divisor of `x` if and only
if all `f * x a` are sections of `D`. -/
theorem mem_sections_sub_hyperplaneDivisor (hx : x ≠ 0) :
    f ∈ (D - hyperplaneDivisor k x).sections ↔ ∀ a, f * x a ∈ D.sections := by
  -- At each `v`, both sides say that `v(f) * max v(x a) ≤ exp (D v)`.
  have local_iff (v : RealValuation k K) :
      v.1 f ≤ Real.exp (D v - hyperplaneDivisor k x v) ↔ ∀ a, v.1 (f * x a) ≤ Real.exp (D v) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), exp_hyperplaneDivisor_apply hx,
      ← NNReal.coe_mul, ← maxValue_smul]
    exact maxValue_le_iff (γ := NNReal.mk _ (Real.exp_nonneg _))
  exact (forall_congr' local_iff).trans forall_comm

/-- For `x ≠ 0`, the hyperplane divisor of `x` is at most `D` if and only if all `x a` are sections
of `D`. -/
theorem hyperplaneDivisor_le_iff (hx : x ≠ 0) :
    hyperplaneDivisor k x ≤ D ↔ ∀ a, x a ∈ D.sections := by
  rw [← sub_nonneg, ← one_mem_sections, mem_sections_sub_hyperplaneDivisor hx]
  simp

/-- Each coordinate is a section of the hyperplane divisor. -/
theorem mem_sections_hyperplaneDivisor (a : α) : x a ∈ (hyperplaneDivisor k x).sections :=
  fun _ ↦ (NNReal.coe_mono (le_maxValue _ x a)).trans (Real.le_exp_log _)

/-- The hyperplane divisor of the Segre product of two nonzero families is the sum of their
hyperplane divisors. -/
theorem hyperplaneDivisor_segreProduct (hx : x ≠ 0) (hz : z ≠ 0) :
    hyperplaneDivisor k (segreProduct x z) = hyperplaneDivisor k x + hyperplaneDivisor k z := by
  -- Either side is at most `D` if and only if all products `x a * z b` are sections of `D`.
  refine eq_of_forall_ge_iff fun D ↦ ?_
  rw [hyperplaneDivisor_le_iff (segreProduct_ne_zero.2 ⟨hx, hz⟩), ← le_sub_iff_add_le,
    hyperplaneDivisor_le_iff hx]
  simp [mem_sections_sub_hyperplaneDivisor hz, segreProduct]

/-- A nonzero function `f` is a section of `D` if and only if `D + div f ≥ 0`. -/
theorem mem_sections_iff_nonneg (hf : f ≠ 0) : f ∈ D.sections ↔ 0 ≤ D + principal k f := by
  simp [principal, hyperplaneDivisor_le_iff, hf]

/-- Adding a principal divisor `div f` does not change `ℓ`: multiply the sections by `f`. -/
theorem ell_add_principal (hf : f ≠ 0) : (D + principal k f).ell = D.ell := by
  let μ := (LinearEquiv.smulOfNeZero K K f hf).restrictScalars k
  have eq : (D + principal k f).sections = D.sections.comap μ.toLinearMap := by
    ext g
    simp [μ, principal, ← sub_eq_add_neg, mem_sections_sub_hyperplaneDivisor, hf, mul_comm]
  rw [ell, eq, (μ.ofSubmodule' _).finrank_eq, ell]

/-- A function `f` is a section of `D` minus the divisor of poles of `x` if and only if `f` and all
`f * x a` are sections of `D`. -/
theorem mem_sections_sub_poleDivisor :
    f ∈ (D - poleDivisor k x).sections ↔ f ∈ D.sections ∧ ∀ a, f * x a ∈ D.sections := by
  rw [poleDivisor, mem_sections_sub_hyperplaneDivisor (Function.ne_iff.2 ⟨none, one_ne_zero⟩),
    Option.forall]
  simp

/-- The divisor of poles of `x` is at most `D` if and only if `D` is effective and all `x a` are
sections of `D`. -/
theorem poleDivisor_le_iff : poleDivisor k x ≤ D ↔ 0 ≤ D ∧ ∀ a, x a ∈ D.sections := by
  rw [← sub_nonneg, ← one_mem_sections, mem_sections_sub_poleDivisor, one_mem_sections]
  simp

theorem poleDivisor_nonneg : 0 ≤ poleDivisor k x := (poleDivisor_le_iff.1 le_rfl).1

/-- The divisor of poles of `x` misses `v` if and only if all `x a` lie in the ring of `v`. -/
theorem poleDivisor_apply_eq_zero_iff :
    poleDivisor k x v = 0 ↔ Set.range x ⊆ v.1.valuationSubring := by
  have nonneg : 0 ≤ poleDivisor k x v := poleDivisor_nonneg v
  simp [← nonneg.ge_iff_eq', poleDivisor_apply_le_iff, Set.range_subset_iff]

/-- Each member of a family is a section of its divisor of poles. -/
theorem mem_sections_poleDivisor (a : α) : x a ∈ (poleDivisor k x).sections :=
  (poleDivisor_le_iff.1 le_rfl).2 a

/-- A family of functions that are algebraic over `k` has divisor of poles zero. -/
theorem poleDivisor_eq_zero_of_isAlgebraic (hx : ∀ a, IsAlgebraic k (x a)) :
    poleDivisor k x = 0 :=
  ext fun v ↦ poleDivisor_apply_eq_zero_iff.2 <| Set.range_subset_iff.2 fun a ↦
    v.isOver_valuationSubring.mem_of_isIntegral (hx a).isIntegral

/-! ### Pull-back -/

@[simp] theorem pullback_apply (w : RealValuation k' E) :
    pullback k' E D w = D (w.comap (IsScalarTower.toAlgHom k K E)) := rfl

theorem pullback_mono (h : D ≤ D') : pullback k' E D ≤ pullback k' E D' := fun _ ↦ h _

@[simp] theorem pullback_hyperplaneDivisor :
    pullback k' E (hyperplaneDivisor k x) = hyperplaneDivisor k' (algebraMap K E ∘ x) := rfl

omit [Algebra K E] [IsScalarTower k K E] in
/-- The poles of `x` at the restriction of `w` along `φ` are the poles of `φ ∘ x` at `w`. -/
theorem poleDivisor_apply_comap (φ : K →ₐ[k] E) (w : RealValuation k' E) :
    poleDivisor k x (w.comap φ) = poleDivisor k' (φ ∘ x) w := by
  rw [poleDivisor_apply, poleDivisor_apply]
  rfl

@[simp] theorem pullback_poleDivisor :
    pullback k' E (poleDivisor k x) = poleDivisor k' (algebraMap K E ∘ x) :=
  ext (poleDivisor_apply_comap _)

/-- Pulling back along two successive extensions is pulling back along their composite. -/
theorem pullback_pullback {k'' E' : Type*} [Field k''] [Field E'] [Algebra k'' E'] [Algebra E E']
    [Algebra k' k''] [Algebra k' E'] [IsScalarTower k' E E'] [IsScalarTower k' k'' E']
    [Algebra K E'] [Algebra k k''] [Algebra k E'] [IsScalarTower k K E'] [IsScalarTower k k'' E']
    [IsScalarTower K E E'] : pullback k'' E' (pullback k' E D) = pullback k'' E' D := by
  -- Both sides are the coefficient of `D` at the restriction of `w` to `K`.
  ext w
  exact congrArg D <| Subtype.ext <| Valuation.ext fun f ↦
    congrArg w.1 (IsScalarTower.algebraMap_apply K E E' f).symm

/-- A section of `D` is also a section of the pull-back of `D`. -/
theorem algebraMap_mem_sections_pullback (hf : f ∈ D.sections) :
    algebraMap K E f ∈ (pullback k' E D).sections := fun _ ↦ hf _

end CartierBDivisor

end FunctionField
