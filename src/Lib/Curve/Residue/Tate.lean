import Lib.Curve.Differential.Basic
import Lib.LinearAlgebra.TateResidue

/-!
# Residues and the residue theorem

This file defines the residues of a differential on a curve as traces, following Tate. Let `K` be a
separably generated function field of one variable over a field `k`.
A repartition (an adele) is a family of functions
`α_P`, regular at `P` for almost all places `P`. Those with poles bounded by a divisor `D` form
`A(D)`, and those in `A(D) + K` are called approximable. A Mittag-Leffler operator `π` takes each
approximable `α` to a function congruent to it modulo `A(D)`. Its commutator with a function `g` has
finite rank, and `-tr (⁅π, g⁆ α)` depends only on `α` and `dg`. This defines the sum of the residues
of `α dg` (`residueSum`) and the residue at a place (`Place.res`). One can choose `π` to be the
identity on `K`, and then `⁅π, g⁆` vanishes on `K`: so the residues of `f dg` add up to zero
(`finsum_res_eq_zero`). For a uniformiser `u` and regular `c`, the residue of `c du / u` is the
trace of `c(P)`, which gives local duality if `k` is perfect
(`Place.forall_res_smul_eq_zero_iff_le_ordForm`). Serre duality and the Riemann–Roch theorem
(`Lib.Curve.Divisor.RiemannRoch`) rest on this file.

Reference: Tate, Residues of differentials on curves, Ann. ENS 1968, Thms 1 and 3,
Corollary to Thm 3.
-/

open Module WithZero LinearMap FiniteRangeSetoid

noncomputable section

namespace Curve

open Repartition

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] {D D' : Divisor k K}
  {π π' : repartitions k K →ₗ[k] K} {α : repartitions k K} {S : Set (Place k K)} {f g x : K}

/-! ### Mittag-Leffler operators -/

namespace Divisor

variable (D π) in
/-- A Mittag-Leffler operator for `D` is a `k`-linear map `π` from repartitions to functions that
solves the Mittag-Leffler problem whenever it has a solution: if `α` lies in `A(D) + K`, then
`π α - α` lies in `A(D)`. On the projective line with `D = 0`, the sum of the polar parts is an
example. It takes the place of the projections in Tate's definition of the residue. -/
def IsMittagLefflerOperator : Prop :=
  ∀ α ∈ D.approximable, principal (π α) - α ∈ D.boundedRepartitions

variable (D) in
/-- Every divisor `D` has a Mittag-Leffler operator, a linear choice of functions with given polar
parts, that vanishes on the space `A(D)` of the repartitions with poles bounded by `D`. -/
theorem exists_isMittagLefflerOperator :
    ∃ π, D.IsMittagLefflerOperator π ∧ ∀ α ∈ D.boundedRepartitions, π α = 0 := by
  -- Let `s : A / A(D) → K` be a section of the natural map `j` on its image, which consists of the
  -- classes of the approximable `α`. Apply `s` to the class.
  let j := D.polarPart
  obtain ⟨s, lifts⟩ : ∃ s : (_ ⧸ D.boundedRepartitions) →ₗ[k] K, ∀ y ∈ range j, j (s y) = y := by
    obtain ⟨s₀, inverse⟩ := j.rangeRestrict.exists_rightInverse_of_surjective j.range_rangeRestrict
    obtain ⟨s, rfl⟩ := s₀.exists_extend
    exact ⟨s, fun y hy ↦ congr(($inverse ⟨y, hy⟩).1)⟩
  let q := D.boundedRepartitions.mkQ
  refine ⟨s ∘ₗ q, fun α hα ↦ ?_, fun α hα ↦ by simp [q, (Submodule.Quotient.mk_eq_zero _).2 hα]⟩
  have same_class : q (principal (s (q α))) = q α :=
    lifts _ (D.range_polarPart.ge (Submodule.mem_map_of_mem hα))
  exact (Submodule.Quotient.eq _).1 same_class

variable (D) in
/-- Every divisor has a Mittag-Leffler operator that takes the repartition of each function back to
that function. -/
theorem exists_isMittagLefflerOperator_apply_principal :
    ∃ π, D.IsMittagLefflerOperator π ∧ ∀ φ, π (principal φ) = φ := by
  -- Correct a Mittag-Leffler operator `σ` by `φ - σ φ ∈ L(D)`, where `φ` is the component of the
  -- repartition at one fixed place.
  obtain ⟨σ, hσ, -⟩ := D.exists_isMittagLefflerOperator
  let c : repartitions k K →ₗ[k] K :=
    (proj (Classical.arbitrary _) ∘ₗ (repartitions k K).subtype).restrictScalars k
  refine ⟨σ - (σ ∘ₗ principal.restrictScalars k ∘ₗ c - c), fun α hα ↦ ?_, by simp [c]⟩
  have correction : principal (σ (principal (c α))) - principal (c α) ∈ D.boundedRepartitions :=
    hσ _ (Submodule.mem_sup_right ⟨c α, rfl⟩)
  simpa [sub_right_comm _ α] using sub_mem (hσ α hα) correction

/-- A linear map that takes `A(D) + K` into a Riemann–Roch space `L(D')` has finite rank, which is
written `T ≈ 0`. -/
theorem equiv_zero {T : repartitions k K →ₗ[k] K} (mem : ∀ α ∈ D.approximable, T α ∈ D'.sections) :
    T ≈ 0 := by
  obtain ⟨V, compl⟩ := D'.sections.exists_isCompl
  have eqOn : D.approximable ≤ eqLocus T (D'.sections.projection V compl ∘ₗ T) :=
    fun α hα ↦ (D'.sections.projection_apply_of_mem_left compl (mem α hα)).symm
  grw [equiv_of_eqOn_of_isNoetherian D.approximable eqOn, projection_equiv_zero, zero_comp]

/-- If `f` and `g` have the polar parts of one repartition `α`, modulo `D` and `D'`, then `f - g`
lies in `L(D ⊔ D')`. -/
theorem sub_mem_sections (hf : principal f - α ∈ D.boundedRepartitions)
    (hg : principal g - α ∈ D'.boundedRepartitions) : f - g ∈ (D ⊔ D').sections := by
  simpa [← map_sub] using
    sub_mem (boundedRepartitions_mono le_sup_left hf) (boundedRepartitions_mono le_sup_right hg)

namespace IsMittagLefflerOperator

variable (hπ : D.IsMittagLefflerOperator π)
include hπ

/-- Two Mittag-Leffler operators, for any two divisors, differ by a map of finite rank. -/
theorem sub_equiv_zero (hπ' : D'.IsMittagLefflerOperator π') : π - π' ≈ 0 :=
  equiv_zero fun α hα ↦ sub_mem_sections (hπ α (approximable_mono inf_le_left hα))
    (hπ' α (approximable_mono inf_le_right hα))

/-- If `α` and `x α` lie in `A(D) + K`, then `⁅π, x⁆ α` lies in `L((x)_∞ + D)`, where `(x)_∞` is the
divisor of poles of `x`. -/
theorem commutator_mem (hα : α ∈ D.approximable) (hxα : x • α ∈ D.approximable) :
    π.commutator x α ∈ (poles k x + D).sections := by
  simpa [smul_sub, ← map_smul, ← map_sub] using sub_mem
    (boundedRepartitions_mono (le_add_of_nonneg_left (poles_nonneg x)) (hπ (x • α) hxα))
    (smul_mem_boundedRepartitions (mem_sections_poles x) (hπ α hα))

/-- A Mittag-Leffler operator commutes with multiplication by a function up to a map of finite
rank. -/
theorem commutator_equiv_zero (x : K) : π.commutator x ≈ 0 :=
  equiv_zero (D := D - poles k x) fun α hα ↦ hπ.commutator_mem
    (approximable_mono (sub_le_self D (poles_nonneg x)) hα)
    (by simpa using smul_mem_approximable (mem_sections_poles x) hα)

/-- A vanishing criterion, used to show that regular differentials have no residue. Let the
Mittag-Leffler operator `π` vanish on `A(D)`, and let `T` be a linear map from functions to
repartitions. If `T` and `x T` take all functions into `A(D) + K`, and `L((x)_∞ + D)` into `A(D)`,
then `⁅π, x⁆ T` has trace zero. -/
theorem finiteRankTrace_commutator_eq_zero (kills : ∀ α ∈ D.boundedRepartitions, π α = 0)
    {T : K →ₗ[k] repartitions k K}
    (approximable : ∀ φ, T φ ∈ D.approximable ∧ x • T φ ∈ D.approximable)
    (bounded : ∀ φ ∈ (poles k x + D).sections,
      T φ ∈ D.boundedRepartitions ∧ x • T φ ∈ D.boundedRepartitions) :
    finiteRankTrace (π.commutator x ∘ₗ T) = 0 := by
  -- The map `⁅π, x⁆ T` has its values in `L((x)_∞ + D)`, and vanishes there.
  have mem (φ) : (π.commutator x ∘ₗ T) φ ∈ (poles k x + D).sections :=
    hπ.commutator_mem (approximable φ).1 (approximable φ).2
  have zero : (π.commutator x ∘ₗ T).restrict (fun φ _ ↦ mem φ) = (0 : End k _) := by
    ext ⟨φ, hφ⟩
    simp [kills, bounded φ hφ]
  rw [finiteRankTrace_eq_trace_restrict mem, zero, map_zero]

end IsMittagLefflerOperator

end Divisor

/-! ### Residues -/

/-- A function `f` acts on a linear form `φ` on repartitions by `(f • φ) α = φ (f • α)`. -/
instance : Module K (Dual k (repartitions k K)) :=
  .compHom (R := Kᵈᵐᵃ) _ (RingEquiv.toOpposite K).toRingHom

@[simp] theorem Repartition.smul_dual_apply (φ : Dual k (repartitions k K)) :
    (f • φ) α = φ (f • α) := rfl

instance : IsScalarTower k K (Dual k (repartitions k K)) := ⟨by simp [LinearMap.ext_iff]⟩

variable (k K) in
/-- Tate's trace depends only on the differential `dg`, and so can define the sum of the residues of
`α dg`. Precisely, there is a `K`-linear map `ρ` from differentials to linear forms on repartitions
such that `ρ (dg) α = -tr (φ ↦ ⁅π, g⁆ (φ α))` for every Mittag-Leffler operator `π`, for any
divisor. -/
theorem exists_residueSum : ∃ ρ : Ω[K⁄k] →ₗ[K] Dual k (repartitions k K), ∀ {D : Divisor k K} {π},
    D.IsMittagLefflerOperator π → ∀ g α,
      ρ (diff k g) α = -finiteRankTrace (π.commutator g ∘ₗ smulRight .id α) := by
  -- The trace `τ` obeys Leibniz' rule in `g`.
  obtain ⟨π, hπ, -⟩ := (0 : Divisor k K).exists_isMittagLefflerOperator
  let τ : K →ₗ[k] Dual k (repartitions k K) :=
    ((llcomp k K _ K).compr₂ finiteRankTrace ∘ₗ π.commutator).compl₂
      (Algebra.lsmul k k _ (A := K)).toLinearMap.flip
  have τ_eq (g α) : τ g α = finiteRankTrace (π.commutator g ∘ₗ smulRight .id α) := rfl
  have leibniz (f g) : τ (f * g) = f • τ g + g • τ f := ext fun α ↦
    finiteRankTrace_commutator_mul g (hπ.commutator_equiv_zero g) f α
  refine ⟨-(Derivation.mk' τ leibniz).liftKaehlerDifferential, fun {_ π'} hπ' g α ↦ ?_⟩
  -- Another Mittag-Leffler operator differs by a map of finite rank, which has no residues.
  have same : finiteRankTrace ((π - π').commutator g ∘ₗ smulRight .id α) = 0 :=
    finiteRankTrace_commutator_smulRight g (hπ.sub_equiv_zero hπ') α
  simpa [τ_eq, sub_comp, sub_eq_zero] using same

/-- The linear form `α ↦ ∑ res_P (α_P ω)` on repartitions given by a differential `ω`. It is defined
by the trace of `exists_residueSum`; the formula as a sum is `residueSum_apply`. -/
def residueSum : Ω[K⁄k] →ₗ[K] Dual k (repartitions k K) := (exists_residueSum k K).choose

/-- The sum of the residues of `α dg` is `-tr (⁅π, g⁆ α)`, for any Mittag-Leffler operator `π`. -/
theorem Divisor.IsMittagLefflerOperator.residueSum_diff (hπ : D.IsMittagLefflerOperator π) (g : K)
    (α : repartitions k K) :
    residueSum (diff k g) α = -finiteRankTrace (π.commutator g ∘ₗ smulRight .id α) :=
  (exists_residueSum k K).choose_spec hπ g α

/-- The sum of the residues of `α dg` is zero if both `α_P` and `g` are regular at every place `P`
where `α_P ≠ 0`. -/
theorem residueSum_diff_eq_zero (regular : ∀ P, α.1 P = 0 ∨ P.1 (α.1 P) ≤ 1 ∧ P.1 g ≤ 1) :
    residueSum (diff k g) α = 0 := by
  -- Compute with a divisor `E` without `H¹`. Multiplication by a regular `α_P` creates no poles.
  obtain ⟨E, top⟩ := (Divisor.eventually_approximable_eq_top (k := k) (K := K)).exists
  obtain ⟨σ, hσ, kills⟩ := E.exists_isMittagLefflerOperator
  rw [hσ.residueSum_diff, neg_eq_zero]
  refine hσ.finiteRankTrace_commutator_eq_zero kills (by simp [top])
    fun φ hφ ↦ forall_and.1 fun P ↦ ?_
  obtain zero | ⟨α_le, g_le⟩ := regular P
  · simp [zero]
  -- The function `φ`, and so `φ α_P` and `g φ α_P`, have their poles at `P` bounded by `E`.
  have φ_le : P.1 φ ≤ exp (E P) := by simpa [exp_poles, g_le] using hφ P
  simpa using ⟨mul_le_of_le_of_le_one φ_le α_le, by grw [α_le, g_le, φ_le, mul_one, one_mul]⟩

/-- The residue of a differential at the place `P`, with values in `k`. At a place of higher degree
it includes the trace from the residue field to `k`. -/
def Place.res (P : Place k K) : Ω[K⁄k] →ₗ[k] k :=
  (residueSum.restrictScalars k).flip (oneOn {P})

/-- If `f` and `g` are regular at `P`, then `f dg` has no residue there. -/
theorem Place.res_smul_diff_eq_zero_of_le_one {P : Place k K} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.res (f • diff k g) = 0 := by
  -- The residue is the residue sum of `dg` on the repartition that is `f` at `P`, zero elsewhere.
  suffices residueSum (diff k g) (f • oneOn {P}) = 0 by simpa [res]
  refine residueSum_diff_eq_zero fun Q ↦ ?_
  obtain rfl | ne := eq_or_ne Q P
  · exact .inr ⟨by simpa, hg⟩
  · exact .inl (by simp [ne])

/-- Over a perfect field, a differential without a pole at `P` has residue zero at `P`. -/
theorem Place.res_eq_zero_of_ordForm_nonneg [PerfectField k] {P : Place k K} {ω : Ω[K⁄k]}
    (hω : 0 ≤ P.ordForm ω) : P.res ω = 0 := by
  rw [← formRatio_smul_cancel P.diff_uniformizer_ne_zero ω]
  exact res_smul_diff_eq_zero_of_le_one (P.valuation_le_one_iff.mpr hω) P.uniformizer_mem_ring

/-- The linear form of `ω` sends a repartition `α` to the sum over all places `P` of the residues of
`α_P ω` at `P`. -/
theorem residueSum_apply (ω : Ω[K⁄k]) (α : repartitions k K) :
    residueSum ω α = ∑ᶠ P : Place k K, P.res (α.1 P • ω) := by
  -- Write `α ω = β dg`, and split off the components at the poles of `β` and `g`.
  classical
  obtain ⟨f, g, rfl⟩ := exists_smul_diff_eq ω
  suffices ∀ β, residueSum (diff k g) β = ∑ᶠ P : Place k K, P.res (β.1 P • diff k g) by
    simpa [smul_smul, mul_comm] using this (f • α)
  intro β
  obtain ⟨T, hT⟩ := (Filter.eventually_cofinite.1
    (.and β.2 (eventually_valuation_le_one k g))).exists_finset
  have regular (P) (hP : P ∉ T) : P.1 (β.1 P) ≤ 1 ∧ P.1 g ≤ 1 := by simpa [hT] using hP
  have rest : residueSum (diff k g) (β - ∑ P ∈ T, β.1 P • oneOn {P}) = 0 :=
    residueSum_diff_eq_zero fun P ↦ by by_cases hP : P ∈ T <;> simp [hP, regular]
  calc _ = ∑ P ∈ T, P.res (β.1 P • diff k g) := by
        simpa [sub_eq_zero, Place.res] using rest
    _ = _ := .symm <| finsum_eq_sum_of_support_subset _ <| Function.support_subset_iff'.mpr
        fun P hP ↦ Place.res_smul_diff_eq_zero_of_le_one (regular P hP).1 (regular P hP).2

/-- The repartition that is `f` on `S` and zero elsewhere gives the sum of the residues of `f ω` at
the places of `S`. -/
theorem residueSum_smul_oneOn (S : Set (Place k K)) (ω : Ω[K⁄k]) (f : K) :
    residueSum ω (f • oneOn S) = ∑ᶠ P ∈ S, P.res (f • ω) :=
  (residueSum_apply ω _).trans <| finsum_congr fun P ↦ by by_cases hP : P ∈ S <;> simp [hP]

/-- **The residue theorem.** The residues of a form add up to zero. -/
theorem finsum_res_eq_zero (ω : Ω[K⁄k]) : ∑ᶠ P : Place k K, P.res ω = 0 := by
  obtain ⟨f, g, rfl⟩ := exists_smul_diff_eq ω
  obtain ⟨π, hπ, fixes⟩ := (0 : Divisor k K).exists_isMittagLefflerOperator_apply_principal
  have kills : π.commutator g ∘ₗ smulRight .id (principal f) = (0 : End k K) :=
    ext (by simp [← map_smul, fixes])
  calc _ = residueSum (diff k g) (principal f) := (residueSum_apply _ (principal f)).symm
    _ = 0 := by simp [hπ.residueSum_diff, kills]

/-! ### Computing residues -/

namespace Place

variable {P : Place k K}

variable (P) in
/-- **Tate's formula for the residue.** Each function `f` has a Toeplitz operator `T f` on the local
ring `O_P`: multiply by `f` and project back to `O_P`. It sends `y` to `f y` whenever `f y` is
regular, `T` is multiplicative up to finite rank, and `res_P (f dg) = tr ⁅T f, T g⁆`. -/
theorem exists_res_eq_finiteRankTrace_lie :
    ∃ T : K → End k P.ring, (∀ (f : K) (y z : P.ring), f * y = z → T f y = z) ∧
      (∀ f g, T f * T g ≈ T (f * g)) ∧
      ∀ f g, P.res (f • diff k g) = finiteRankTrace ⁅T f, T g⁆ := by
  -- Take a divisor `D` with `H¹(D) = 0` that is supported at another place.
  obtain ⟨D, top, zero⟩ : ∃ D : Divisor k K, D.approximable = ⊤ ∧ D P = 0 := by
    obtain ⟨Q, ne⟩ := exists_ne P
    obtain ⟨m, top⟩ := Divisor.exists_approximable_add_single_eq_top 0 Q
    exact ⟨_, top, by simp [ne]⟩
  -- Take a Mittag-Leffler operator that is zero on `A(D)`.
  obtain ⟨π, hπ, kills⟩ := D.exists_isMittagLefflerOperator
  -- On the repartitions `c f` that are zero off `P` it gives the polar part of `f`. Subtract it.
  let c : K →ₗ[k] repartitions k K := smulRight .id (oneOn {P})
  let p : End k K := 1 - π ∘ₗ c
  have bounded (α) : principal (π α) - α ∈ D.boundedRepartitions := hπ α (top.ge trivial)
  have regular (f) : P.1 (p f) ≤ 1 := by
    simpa [p, c, zero, P.1.map_sub_swap f] using bounded (c f) P
  have fixes (f) (hf : P.1 f ≤ 1) : p f = f :=
    sub_eq_self.2 (kills _ (Divisor.smul_oneOn_mem_boundedRepartitions.2 (by simpa [zero])))
  -- The map `c` commutes with functions, so `⁅p, g⁆` has finite rank and gives the residues.
  have commutator_eq (g : K) : p.commutator g = π.commutator g ∘ₗ (-c) :=
    ext (by simp [p, c, mul_smul])
  have finite (g : K) : p.commutator g ≈ 0 := by
    grw [commutator_eq, hπ.commutator_equiv_zero, zero_comp]
  have res_eq (f g : K) :
      P.res (f • diff k g) = finiteRankTrace (p.commutator g ∘ₗ mulLeft k f) := by
    have mul_eq : c ∘ₗ mulLeft k f = smulRight .id (f • oneOn {P}) :=
      ext fun φ ↦ by simp [c, smul_smul, mul_comm φ]
    simp [res, hπ.residueSum_diff, commutator_eq, comp_assoc, mul_eq]
  -- Write `p = ι ϖ` through `O_P`, and put `T f = ϖ f ι`.
  let ι := (IsScalarTower.toAlgHom k P.ring K).toLinearMap
  let ϖ : K →ₗ[k] P.ring :=
    { toFun f := ⟨p f, regular f⟩
      map_add' _ _ := Subtype.ext (map_add p ..)
      map_smul' _ _ := Subtype.ext (map_smul p ..) }
  let T (f : K) : End k P.ring := ϖ ∘ₗ mulLeft k f ∘ₗ ι
  have T_apply (f : K) (y : P.ring) : T f y = p (f * y) := rfl
  refine ⟨T, fun f y z eq ↦ Subtype.ext ?_, fun f g ↦ ?_, fun f g ↦ ?_⟩
  · rw [T_apply, eq, fixes z z.2]
  · calc T f * T g = T (f * g) - ϖ ∘ₗ p.commutator f ∘ₗ mulLeft k g ∘ₗ ι := by
          ext
          simp [T_apply, ϖ, ι, fixes, regular, mul_assoc]
      _ ≈ T (f * g) := by grw [finite, zero_comp, comp_zero, sub_zero]
  · -- The commutator `C = ⁅p, g⁆` equals `p C + C p`. Rotate the trace of each half of `C f`.
    let C := p.commutator g
    have split : C ∘ₗ mulLeft k f = p ∘ₗ C ∘ₗ mulLeft k f + C ∘ₗ p ∘ₗ mulLeft k f := by
      ext
      simp [C, fixes, regular]
    have lie_eq : ⁅T f, T g⁆ = ϖ ∘ₗ C ∘ₗ mulLeft k f ∘ₗ ι + (ϖ ∘ₗ mulLeft k f) ∘ₗ C ∘ₗ ι := by
      ext y
      simp [Ring.lie_def, T_apply, C, ϖ, ι, fixes, regular, fixes y y.2, mul_sub, mul_left_comm f g]
    calc P.res (f • diff k g)
      _ = finiteRankTrace (C ∘ₗ mulLeft k f ∘ₗ p) + finiteRankTrace (C ∘ₗ p ∘ₗ mulLeft k f) := by
        rw [res_eq, split, map_add, finiteRankTrace_cycle (finite g)]
      _ = finiteRankTrace ⁅T f, T g⁆ := by
        -- Rotate `C` to the front of both terms, and use `ι ϖ = p`.
        rw [lie_eq, map_add, finiteRankTrace_cycle (finite g), finiteRankTrace_cycle (finite g)]
        rfl

/-- For `n ≥ 0` the differential `fⁿ df` has residue zero, in every characteristic. -/
theorem res_pow_smul_diff (f : K) (n : ℕ) : P.res (f ^ n • diff k f) = 0 := by
  obtain ⟨T, T_apply, T_mul, res_eq⟩ := P.exists_res_eq_finiteRankTrace_lie
  have T_pow : T f ^ n ≈ T (f ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, show T 1 = 1 from ext fun y ↦ T_apply 1 y y (one_mul _)]
    | succ n ih => grw [pow_succ, pow_succ, ih, T_mul]
  calc _ = finiteRankTrace ⁅T (f ^ n), T f⁆ := res_eq _ _
    _ = finiteRankTrace ⁅T f ^ n, T f⁆ := (finiteRankTrace_lie_congr T_pow).symm
    _ = 0 := by rw [(Commute.pow_self _ n).lie_eq, map_zero]

open IsLocalRing in
/-- For a uniformiser `u` and a function `c` regular at `P`, the residue of `c du / u` is the trace
of the value `c(P)` from the residue field to `k`. -/
theorem res_div_smul_diff {u : K} (hu : P.ord u = 1) (c : P.ring) :
    P.res ((c / u) • diff k u) = Algebra.trace k P.ResidueField (residue _ c) := by
  -- The commutator `⁅T (c / u), T u⁆` is zero on the maximal ideal `(u)`, and induces
  -- multiplication by `c(P)` modulo `(u)`.
  obtain ⟨T, T_apply, -, res_eq⟩ := P.exists_res_eq_finiteRankTrace_lie
  have u_ne : u ≠ 0 := by rintro rfl; simp at hu
  lift u to P.ring using P.mem_ring_of_ord_eq_one hu
  have T_u (y : P.ring) : T u y = u * y := T_apply _ _ _ rfl
  have T_div (y : P.ring) : T (c / u) (u * y) = c * y :=
    T_apply _ _ _ (by simp [← mul_assoc, u_ne])
  have lie_apply (y : P.ring) : ⁅T (c / u), T u⁆ y = c * y - u * T (c / u) y := by
    simp [Ring.lie_def, T_u, T_div]
  have residue_eq_zero (y : P.ring) : residue _ y = 0 ↔ u ∣ y := by
    rw [IsLocalRing.residue_eq_zero_iff, P.maximalIdeal_eq_span hu, Ideal.mem_span_singleton]
  have ker_le (y : P.ring) (zero : residue _ y = 0) : ⁅T (c / u), T u⁆ y = 0 := by
    obtain ⟨z, rfl⟩ := (residue_eq_zero y).1 zero
    rw [lie_apply, T_div, mul_left_comm, sub_self]
  have induced (y : P.ring) : residue _ (⁅T (c / u), T u⁆ y) = residue _ c * residue _ y := by
    simp [lie_apply, (residue_eq_zero u).2 dvd_rfl]
  rw [res_eq]
  exact finiteRankTrace_eq_trace
    (r := (IsScalarTower.toAlgHom k P.ring P.ResidueField).toLinearMap)
    (S := mul k _ (residue _ c)) residue_surjective ker_le induced

variable (P) in
/-- **Local duality.** Let `k` be perfect and `ω ≠ 0`. The residue of `g ω` at `P` is zero for
every `g` with a pole of order at most `n` if and only if `ω` vanishes to order at least `n` at
`P`. -/
theorem forall_res_smul_eq_zero_iff_le_ordForm [PerfectField k] {ω : Ω[K⁄k]} (hω : ω ≠ 0)
    {n : ℤ} : (∀ g, P.1 g ≤ exp n → P.res (g • ω) = 0) ↔ n ≤ P.ordForm ω := by
  refine ⟨fun res_eq ↦ le_of_not_gt fun lt ↦ ?_, fun le g hg ↦ res_eq_zero_of_ordForm_nonneg ?_⟩
  · -- Otherwise write `du = r ω` for a uniformiser `u`. Then every `c du / u = (c r / u) ω` with
    -- `c` regular is such a form, but the trace of the residue field is not zero.
    let u := P.uniformizer
    obtain ⟨r, du⟩ := exists_smul_eq_of_ne_zero hω (diff k u)
    have r_le : P.1 r ≤ exp (P.ordForm ω) := by
      rw [← P.ordForm_smul_nonneg_iff hω, du, P.ordForm_diff_of_ord_eq_one P.ord_uniformizer]
    have pole_le : P.1 (r / u) ≤ exp n := by
      grw [map_div₀, r_le, P.valuation_uniformizer, ← exp_sub, exp_le_exp]
      omega
    refine Algebra.trace_ne_zero k P.ResidueField (LinearMap.ext fun x ↦ ?_)
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
    calc _ = P.res ((c / u) • diff k u) := (res_div_smul_diff P.ord_uniformizer c).symm
      _ = P.res ((c * (r / u)) • ω) := by rw [← du, smul_smul, div_mul_eq_mul_div, mul_div_assoc]
      _ = 0 := res_eq _ ((map_mul ..).trans_le (mul_le_of_le_one_of_le c.2 pole_le))
  · exact (P.ordForm_smul_nonneg_iff hω).2 (hg.trans (exp_le_exp.2 le))

end Place

end Curve
