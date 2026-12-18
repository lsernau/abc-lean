import Lib.BDivisor.Valuation
import Lib.Complex.Variety.EtaleModelExistence
import Lib.Complex.Variety.Domination
import Lib.Complex.Variety.Generic

/-!
# Weights on b-divisors

This file defines the potentials of singular metrics on a divisor. Let `k` be a subfield of `ℂ`, and
let `M` be an étale model of a function field `K / k`: an affine model that is finite and étale over
the complement of a hypersurface in affine space. Let `D` be a b-divisor, a `ℚ`-divisor on all
models of `K` at once. A function `w` on the complex points of `M` is a weight on `D` (`IsWeightOn`)
if `w ≤ log ‖S‖ - log ‖T‖ + C` for tuples `S`, `T` of regular functions with `[S] - [T] = D`. Here
`[S]` is the hyperplane divisor `v ↦ log max |Sᵢ|ᵥ`.

Weights add up and pass to minima. The file also defines the generic complex points of `M`, and cuts
out a point over `k` by regular functions. Plurisubharmonic weights are studied in
`Lib.BDivisor.MaximumPrinciple` and `Lib.BDivisor.Mass`.

Reference: Demailly, Singular hermitian metrics on positive line bundles, 1992.
-/

open Asymptotics FunctionField CartierBDivisor ComplexPoint Filter Topology Set

theorem pi_enorm_eq_iSup {ι : Type*} [Fintype ι] (z : ι → ℂ) : ‖z‖ₑ = ⨆ i, ‖z i‖ₑ := by
  simp [eNorm_eq_nnNorm, Pi.nnNorm_def, ENNReal.coe_finset_sup, Finset.sup_univ_eq_iSup]

/-- If `f = O(g)` everywhere, then `log ‖f‖ ≤ log ‖g‖ + C` for a constant `C`. -/
theorem Asymptotics.IsBigO.exists_log_enorm_le {α E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : α → E} {g : α → F} (h : f =O[⊤] g) :
    ∃ C : ℝ, ∀ x, ENNReal.log ‖f x‖ₑ ≤ ENNReal.log ‖g x‖ₑ + C := by
  obtain ⟨C, pos, le⟩ := h.exists_pos
  refine ⟨C.log, fun x ↦ EReal.exp_le_exp_iff.1 ?_⟩
  simpa [EReal.exp_add, Real.exp_log pos, ENNReal.ofReal_mul pos.le, mul_comm] using
    ENNReal.ofReal_le_ofReal (isBigOWith_top.1 le x)

/-- Let the topology of `α` be induced by a map `e` to a normed group. A map that is
`O(‖e - e x‖ ^ t)` near `x` and `O((1 + ‖e‖) ^ t)` everywhere is `O(‖e - e x‖ ^ t)` everywhere. -/
theorem Topology.IsInducing.isBigO_top {α V W : Type} [TopologicalSpace α] [Norm V]
    [SeminormedAddCommGroup W] {e : α → W} (he : IsInducing e) {f : α → V} {x : α} {t : ℕ}
    (near : f =O[𝓝 x] (‖e · - e x‖ ^ t))
    (far : f =O[⊤] fun z ↦ (1 + ‖e z‖) ^ t) :
    f =O[⊤] (‖e · - e x‖ ^ t) := by
  -- The first bound holds on a set `U` given by `‖e - e x‖ < ε`. Off `U` a constant is
  -- `O(‖e - e x‖)`, and hence so is `1 + ‖e‖`.
  obtain ⟨C, -, ε, pos, inside⟩ := near.exists_mem_basis (he.basis_nhds Metric.nhds_basis_ball)
  let U := e ⁻¹' Metric.ball (e x) ε
  have const : (fun _ ↦ 1 + ‖e x‖) =O[𝓟 Uᶜ] (‖e · - e x‖) :=
    (isBigO_const_left_iff_pos_le_norm (by positivity)).2 ⟨ε, pos, by simp [U, dist_eq_norm]⟩
  have triangle (z) : ‖1 + ‖e z‖‖ ≤ 1 + ‖e x‖ + ‖e z - e x‖ := by
    grw [Real.norm_of_nonneg (by positivity), norm_le_insert' _ (e x), add_assoc]
  have linear : (1 + ‖e ·‖) =O[𝓟 Uᶜ] (‖e · - e x‖) :=
    .trans (.of_norm_le triangle) (const.add (isBigO_refl ..))
  rw [← principal_univ, ← union_compl_self U, ← sup_principal]
  exact .sup (.of_bound C inside) ((far.mono le_top).trans (linear.pow t))

namespace EtaleModel

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]
  {ξ : σ → K} {M : EtaleModel k ξ} {u v w w' : M.Point → EReal}
  {A B D D' : CartierBDivisor k K}

/-! ### Potentials of families -/

variable (M) in
/-- `M.IsPotential u A` says that, for some nonzero finite family `S` of regular functions, `u` is
the function `log ‖S‖ = log max |Sᵢ|` on the complex points and `A` is the hyperplane divisor of
`S`. So `u` is the potential of a metric on `A`, like the pull-back of the Fubini–Study metric. -/
inductive IsPotential : (M.Point → EReal) → CartierBDivisor k K → Prop
  | intro {α : Type} [Fintype α] (S : α → M.ring) (ne : (S · : α → K) ≠ 0) :
    IsPotential (ENNReal.log ‖· ∘ S‖ₑ) (hyperplaneDivisor k (S · : α → K))

namespace IsPotential

variable (hu : M.IsPotential u A) (hv : M.IsPotential v B)
include hu

/-- If `u` is the potential of a family with the divisor `A`, then `m u` is that of the family of
`m`-th powers, with the divisor `m A`. -/
theorem nsmul (m : ℕ) : M.IsPotential (m * u ·) (m • A) := by
  obtain ⟨S, ne⟩ := hu
  have := (Function.ne_iff.1 ne).nonempty
  convert intro (S ^ m) (pow_ne_zero m ne) using 1
  · simp [pi_enorm_eq_iSup, ← ENNReal.log_pow, ENNReal.iSup_pow]
  · exact (hyperplaneDivisor_pow ..).symm

include hv

/-- The sum of the potentials of two families is that of the family of products, with the sum of
the divisors. -/
theorem add : M.IsPotential (u + v) (A + B) := by
  obtain ⟨S, ne⟩ := hu
  obtain ⟨T, ne'⟩ := hv
  convert intro (segreProduct S T) (segreProduct_ne_zero.2 ⟨ne, ne'⟩) using 1
  · simp [funext_iff, pi_enorm_eq_iSup, iSup_prod, segreProduct, ← ENNReal.mul_iSup,
      ← ENNReal.iSup_mul, ENNReal.log_mul_add]
  · exact (hyperplaneDivisor_segreProduct ne ne').symm

/-- If `u`, `v` are the potentials of two families with the hyperplane divisors `A`, `B`, then
`u ⊔ v` is that of their union, whose hyperplane divisor is the pointwise maximum `A ⊔ B`. -/
theorem sup : M.IsPotential (u ⊔ v) (A ⊔ B) := by
  obtain ⟨S, ne⟩ := hu
  obtain ⟨T, ne'⟩ := hv
  let U := Sum.elim S T
  have union_ne : (U · : _ → K) ≠ 0 := fun zero ↦ ne (congrArg (· ∘ Sum.inl) zero)
  convert intro U union_ne using 1
  · simp [U, funext_iff, pi_enorm_eq_iSup, iSup_sum, ENNReal.log_monotone.map_sup]
  · -- Either divisor is at most `D` if and only if all members of `S`, `T` are sections of `D`.
    exact eq_of_forall_ge_iff (by simp [hyperplaneDivisor_le_iff, ne, ne', union_ne, U])

/-- Let `u`, `v` be the potentials of two families of regular functions with the hyperplane divisors
`A`, `B`. If the regular function `s` is a section of `B - A`, then `log |s| + u ≤ v + c` for a
constant `c`: a global section has bounded length in the metric with potential `v - u`. -/
theorem exists_add_le_of_mem_sections {s : M.ring} (hs : ↑s ∈ (B - A).sections) :
    ∃ c : ℝ, ∀ x : M.Point, ENNReal.log ‖x s‖ₑ + u x ≤ v x + c := by
  -- Let `u = log ‖S‖` and `v = log ‖T‖`. The family `T` dominates each `s Sᵢ` at all valuations,
  -- and so up to a constant at all complex points.
  obtain ⟨S, S_ne⟩ := hu
  obtain ⟨T, T_ne⟩ := hv
  have dominated (i) : IsValuativelyDominated k (s * S i : K) (T · : _ → K) :=
    isValuativelyDominated_of_mem_sections T_ne ((mem_sections_sub_hyperplaneDivisor S_ne).1 hs i)
  have small : (fun x : M.Point ↦ x s • x ∘ S) =O[⊤] (· ∘ T) := isBigO_pi.2 fun i ↦ by
    simpa using! isBigO_of_isValuativelyDominated (a := s * S i) (b := T) (dominated i)
  simpa [eNorm_smul, ENNReal.log_mul_add] using small.exists_log_enorm_le

end IsPotential

/-! ### Weights -/

variable (M w) in
/-- The function `w` on the complex points is a weight on `A - B` if `w + v ≤ u + C` for a constant
`C` and the potentials `u`, `v` of two families with the hyperplane divisors `A`, `B`. So, up to a
constant, `w` lies below the potential `u - v` of a metric on `A - B`. The simplest example is
`log |s|` for a regular function `s` in a family with hyperplane divisor `A`. -/
inductive IsWeightOn : CartierBDivisor k K → Prop
  | intro {u v : _} {A B : _} (hu : M.IsPotential u A) (hv : M.IsPotential v B) (C : ℝ)
    (bound : ∀ x, w x + v x ≤ u x + C) : IsWeightOn (A - B)

/-- If `V = O(‖S‖ ^ t)` for a nonzero family `S` of regular functions, then `log |V|` is a weight on
`t` times the hyperplane divisor of `S`. -/
theorem isWeightOn_log_of_isBigO {α : Type} [Fintype α] {S : α → M.ring} (ne : (S · : α → K) ≠ 0)
    {V : M.Point → ℝ} {t : ℕ} (isBigO : V =O[⊤] (‖· ∘ S‖ ^ t)) :
    M.IsWeightOn (ENNReal.log ‖V ·‖ₑ) (t • hyperplaneDivisor k (S · : α → K)) := by
  obtain ⟨C, bound⟩ := isBigO.exists_log_enorm_le
  have potential := IsPotential.intro S ne
  simpa using IsWeightOn.intro (w := (ENNReal.log ‖V ·‖ₑ)) (potential.nsmul t) (potential.nsmul 0) C
    (by simpa [ENNReal.log_pow] using bound)

namespace IsWeightOn

/-- If `w` is a weight on `D`, then so is each function `w' ≤ w + c`. -/
theorem mono (h : M.IsWeightOn w D) {c : ℝ} (le : ∀ x, w' x ≤ w x + c) : M.IsWeightOn w' D := by
  obtain ⟨hu, hv, C, bound⟩ := h
  refine .intro hu hv (C + c) fun x ↦ ?_
  grw [le, add_right_comm, bound, add_assoc, EReal.coe_add]

theorem add (h : M.IsWeightOn w D) (h' : M.IsWeightOn w' D') :
    M.IsWeightOn (fun x ↦ w x + w' x) (D + D') := by
  obtain ⟨hu, hv, C, bound⟩ := h
  obtain ⟨hu', hv', C', bound'⟩ := h'
  rw [← add_sub_add_comm]
  refine .intro (hu.add hu') (hv.add hv') (C + C') fun x ↦ ?_
  simpa [add_add_add_comm] using add_le_add (bound x) (bound' x)

theorem nsmul (h : M.IsWeightOn w D) (m : ℕ) : M.IsWeightOn (m * w ·) (m • D) := by
  obtain ⟨hu, hv, C, bound⟩ := h
  rw [smul_sub]
  refine .intro (hu.nsmul m) (hv.nsmul m) (m * C) fun x ↦ ?_
  simpa [nsmul_add, EReal.nsmul_eq_mul] using nsmul_le_nsmul_right (bound x) m

/-- If `w` is a weight on `D` and on `D'`, then it is a weight on their pointwise minimum. -/
theorem inf (h : M.IsWeightOn w D) (h' : M.IsWeightOn w D') : M.IsWeightOn w (D ⊓ D') := by
  -- The minimum of `u - v` and `u' - v'` is `u + u'` minus the maximum of `v + u'` and `u + v'`.
  obtain @⟨u, v, A, B, hu, hv, C, bound⟩ := h
  obtain @⟨u', v', A', B', hu', hv', C', bound'⟩ := h'
  have eq : A + A' - (B + A') ⊔ (A + B') = (A - B) ⊓ (A' - B') := by
    rw [sub_sup, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  refine eq ▸ .intro (hu.add hu') ((hv.add hu').sup (hu.add hv')) (max C C') fun x ↦ ?_
  have left : w x + (v x + u' x) ≤ u x + u' x + C := by
    grw [← add_assoc, bound, add_right_comm]
  have right : w x + (u x + v' x) ≤ u x + u' x + C' := by
    grw [add_left_comm, bound', add_assoc]
  simpa only [Pi.sup_apply, Pi.add_apply, EReal.coe_strictMono.monotone.map_max, add_max] using
    max_le_max left right

/-- A weight on finitely many b-divisors is a weight on a common lower bound. -/
theorem exists_forall_le {J : Type*} [Fintype J] [Nonempty J] {A : J → CartierBDivisor k K}
    (h : ∀ j, M.IsWeightOn w (A j)) : ∃ D, M.IsWeightOn w D ∧ ∀ j, D ≤ A j :=
  ⟨_, Finset.inf'_induction Finset.univ_nonempty A (fun _ h _ ↦ h.inf) fun j _ ↦ h j,
    fun j ↦ Finset.inf'_le A (Finset.mem_univ j)⟩

end IsWeightOn

/-! ### Rational points -/

/-- **The exceptional divisor of a point.** Let `x` be the complex point of a point `χ` over `k`.
There is a nonzero finite family `g` of regular functions that vanish at `χ` and whose norm measures
the distance from `x`. That is, let `π = M.etale.domain` be the projection of the model to `ℂ^σ`,
and write `z ∘ g` for the tuple of the values of `g` at `z`. A function `f` with a zero of order `t`
at `x` (it is `O(‖π z - π x‖ ^ t)` near `x`) and growth of degree at most `t` (it is
`O((1 + ‖π z‖) ^ t)` everywhere) is `O(‖z ∘ g‖ ^ t)` everywhere. Think of minus the hyperplane
divisor of `g` as the exceptional divisor of the blow-up of `x`. -/
theorem exists_family_vanishing_only_at [Fintype σ] [Nonempty σ] {x : M.Point}
    {χ : M.ring →ₐ[k] k} (hχ : (Algebra.ofId k ℂ).comp χ = x) :
    ∃ (α : Type) (_ : Fintype α) (g : α → M.ring), (g · : α → K) ≠ 0 ∧ (∀ a, χ (g a) = 0) ∧
      ∀ {t : ℕ} {f : M.Point → ℝ},
        f =O[𝓝 x] (‖M.etale.domain · - M.etale.domain x‖ ^ t) →
        f =O[⊤] (fun z ↦ (1 + ‖M.etale.domain z‖) ^ t) →
        f =O[⊤] (‖· ∘ g‖ ^ t) := by
  -- Take `g = y - χ(y)`, for generators `y` of the ring that contain the coordinates.
  obtain ⟨Y, generates⟩ := Algebra.FiniteType.out (R := k) (A := M.ring)
  let y := Sum.elim ((↑) : Y → M.ring) M.coord
  let g (j) := y j - algebraMap k _ (χ (y j))
  have value (z : M.Point) : z ∘ g = z ∘ y - x ∘ y := by
    ext j
    simp [g, ← hχ]
  -- The family `g` is not zero, since a coordinate is not a constant.
  obtain ⟨i⟩ := ‹Nonempty σ›
  have nonconstant : ξ i ≠ algebraMap k K (χ (y (.inr i))) := fun eq ↦
    M.isTranscendenceBasis.1.transcendental i (eq ▸ isAlgebraic_algebraMap _)
  have g_ne : (g · : _ → K) ≠ 0 := Function.ne_iff.2 ⟨.inr i, sub_ne_zero.2 nonconstant⟩
  refine ⟨Y ⊕ σ, inferInstance, g, g_ne, by simp [g], fun {t f} near far ↦ ?_⟩
  -- The values of the generators embed the space of points, and the coordinates are among them.
  have adjoin_eq : Algebra.adjoin k (range y) = ⊤ :=
    eq_top_mono (Algebra.adjoin_mono (by simp [y])) generates
  have dist_le : (‖M.etale.domain · - M.etale.domain x‖) =O[𝓝 x] (‖· ∘ y - x ∘ y‖) :=
    .norm_left (.of_norm_le fun z ↦ pi_norm_comp_le (z ∘ y - x ∘ y) .inr)
  have size_le : (1 + ‖M.etale.domain ·‖) =O[⊤] (1 + ‖· ∘ y‖) := .of_norm_le fun z ↦ by
    grw [Real.norm_of_nonneg (by positivity), ← pi_norm_comp_le (z ∘ y) .inr]
    rfl
  simpa only [value] using! (isClosedEmbedding_generators adjoin_eq).isInducing.isBigO_top
    (near.trans (dist_le.pow t)) (far.trans (size_le.pow t))

/-! ### Generic points -/

variable (M) in
/-- The complex point of the model given by an embedding `φ` of `K` into `ℂ` over `k`. It is generic
over `k`: no nonzero regular function vanishes there. -/
def genericPoint (φ : K →ₐ[k] ℂ) : M.Point := φ.comp M.ring.val

section Generic

/-- A complex point at which no nonzero regular function vanishes is generic. -/
theorem mem_range_genericPoint {x : M.Point} (hx : Function.Injective x) :
    x ∈ range M.genericPoint :=
  ⟨IsFractionRing.liftAlgHom hx, AlgHom.ext (IsFractionRing.lift_algebraMap (K := K) hx)⟩

variable [Fintype σ]

/-- If `ℂ` has infinite transcendence degree over `k`, the generic points are dense. -/
theorem denseRange_genericPoint [Fact (Cardinal.aleph0 ≤ Algebra.trdeg k ℂ)] :
    DenseRange M.genericPoint :=
  -- A point is generic if its coordinates are algebraically independent.
  have basis := M.etale.isTranscendenceBasis
  ((dense_setOf_algebraicIndependent k σ).preimage M.etale.domain.isOpenMap).mono
    fun _ independent ↦
      mem_range_genericPoint (basis.injective_of_algebraicIndependent_comp independent)

end Generic

/-! ### Extension of the field and of the constants -/

section Extension

variable {k' K' τ : Type} [Field k'] [Field K'] [Algebra k' K'] [Algebra k' ℂ]
    [Algebra k k'] [Algebra K K']
  [Algebra k K'] [IsScalarTower k k' ℂ] [IsScalarTower k k' K'] [IsScalarTower k K K']
  {ξ' : τ → K'} {N : EtaleModel k' ξ'}

/-- Let `N` be a model of an extension `K' / k'` whose ring contains that of `M`. The potential of a
family with the hyperplane divisor `A` pulls back to that of one with the pull-back of `A`. -/
theorem IsPotential.comp_restrict (hu : M.IsPotential u A)
    (le : MapsTo (algebraMap K K') M.ring N.ring) :
    N.IsPotential (u ∘ restrict le) (pullback k' K' A) := by
  -- Take the images `T` of the functions `S` in the ring of `N`.
  obtain ⟨S, ne⟩ := hu
  let T (a) : N.ring := ⟨algebraMap K K' (S a), le (S a).2⟩
  have potential : N.IsPotential (ENNReal.log ‖· ∘ T‖ₑ) (hyperplaneDivisor k' (T · : _ → K')) :=
    .intro T (by simpa [T, funext_iff] using ne)
  simpa [T] using! potential

variable (k' K') in
/-- Let `u` be the potential of a family of regular functions on `M`, and let `K' / k'` extend
`K / k`. There is `a ≠ 0` in `K'`, the inverse of a member of the family, such that `u ≥ -log |a|`
at the complex points of each ring `R` that contains `a` and the ring of `M`. In particular
`u ≠ -∞` there. -/
theorem IsPotential.exists_nonneg_add (hu : M.IsPotential u A) :
    ∃ a : K', a ≠ 0 ∧ ∀ {R : Subalgebra k' K'}
      (le : MapsTo (algebraMap K K') M.ring R) (mem : a ∈ R)
      (x : ComplexPoint k' R), 0 ≤ u (restrict le x) + ENNReal.log ‖x ⟨a, mem⟩‖ₑ := by
  obtain ⟨S, ne⟩ := hu
  obtain ⟨i, hi : (S i : K) ≠ 0⟩ := Function.ne_iff.1 ne
  refine ⟨(algebraMap K K' (S i))⁻¹, by simpa using hi, fun {R} le mem x ↦ ?_⟩
  have inverse : ⟨_, le (S i).2⟩ * ⟨_, mem⟩ = (1 : R) :=
    Subtype.ext (mul_inv_cancel₀ (by simpa using hi))
  rw [← ENNReal.log_mul_add, ENNReal.zero_le_log_iff]
  calc 1 = ‖x ⟨_, le (S i).2⟩‖ₑ * ‖x ⟨_, mem⟩‖ₑ := by
        rw [← eNorm_mul, ← map_mul, inverse, map_one, eNorm_one]
    _ ≤ _ := mul_le_mul_left
        (eNorm_le_iff_norm_le.2 (norm_le_pi_norm (ComplexPoint.restrict le x ∘ S) i)) _

end Extension

end EtaleModel
