import Lib.Chevalley.Group.Unipotent
import Lib.Group.IndexBound
import Lib.Hermitian.SymmetricSpace.Cartan
import Lib.Padic.Exponential.Matrix
import Lib.Valuation.LinearAlgebra.CongruenceSubgroup

/-!
# The Lie algebra of a group of `l`-adic matrices

This file attaches a Lie algebra to a group `G` of invertible matrices over `ℚ_l`, read along a
linear map `f` such as `ad`: the span `G.padicLie f` of the `a` such that `f a` is the logarithm
of some `g ∈ G`. Here `A` is the logarithm of `g` (`HasPadicLog`) if `(g ^ k! - 1) / k!` tends to
`A`. Each element of the continuous image of a compact group has a logarithm, as its powers return
to `1` (`IsCompact.exists_pos_pow_mem`).

The main result is that `exp (f a)` lies in the closure of `G` for all small `a` in
`G.padicLie f` (`Padic.eventually_exp_mem_closure`). The proof applies the inverse function
theorem to a product of one-parameter subgroups. Also, if an automorphism of a semisimple Lie
algebra with integer structure constants has a logarithm, this is an inner derivation
(`IsKilling.exists_hasPadicLog_ad`). These facts are used for strong approximation and for the Lie
algebra of a Galois image (`New.Period.GaloisImage`).

Reference: Serre, Lie Algebras and Lie Groups, 1965 (closed subgroups of p-adic Lie groups); Lazard,
Groupes analytiques p-adiques, 1965.
-/

open Filter Matrix NormedSpace Topology Padic
open scoped Matrix.Norms.Elementwise

noncomputable section

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {K : Subgroup Γ} {γ : Γ}

/-- Each neighbourhood of `1` holds a positive power of each element of a compact subgroup. -/
theorem IsCompact.exists_pos_pow_mem (compact : IsCompact (K : Set Γ)) (mem : γ ∈ K) {V : Set Γ}
    (hV : V ∈ 𝓝 1) : ∃ m > 0, γ ^ m ∈ V := by
  have := isCompact_iff_compactSpace.1 compact
  have returns : ∃ᶠ m in atTop, γ ^ m ∈ V :=
    (mapClusterPt_one_atTop_pow (⟨γ, mem⟩ : K)).frequently (continuous_subtype_val.tendsto 1 hV)
  exact ((eventually_gt_atTop 0).and_frequently returns).exists

/-- Let `γ` lie in a compact subgroup and let `U` be an open subgroup. Then `U` contains the
conjugate by `δ` of some positive power of `γ`. -/
theorem IsCompact.exists_conj_pow_mem (compact : IsCompact (K : Set Γ)) (mem : γ ∈ K)
    {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) (δ) : ∃ m > 0, δ⁻¹ * γ ^ m * δ ∈ U :=
  compact.exists_pos_pow_mem mem (V := {x | δ⁻¹ * x * δ ∈ U})
    ((hU.preimage (by fun_prop)).mem_nhds (by simp))

/-! ### Closed monoids -/

namespace Padic

variable {l : ℕ} [Fact l.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[l] A]
  [IsUltrametricDist A] [CompleteSpace A] {G : Submonoid A} (closed : IsClosed (G : Set A))
include closed

/-- If `‖x‖ < 1 / l`, so that the exponential series converges at `x`, and `exp x` lies in a closed
monoid `G`, then so does `exp (t x)` for every `l`-adic integer `t`. -/
theorem exp_smul_mem {x : A} (small : ‖x‖ < 1 / l) (mem : exp x ∈ G) (t : ℤ_[l]) :
    exp ((t : ℚ_[l]) • x) ∈ G := by
  have continuous : Continuous fun c : ℤ_[l] ↦ exp ((c : ℚ_[l]) • x) :=
    continuousOn_exp.comp_continuous (continuous_subtype_val.smul continuous_const) fun c ↦
      mem_eball_expSeries (by grw [norm_smul, PadicInt.norm_coe, c.norm_le_one, one_mul, small])
  refine PadicInt.denseRange_natCast.induction_on t (closed.preimage continuous) fun j ↦ ?_
  rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul, exp_nsmul small]
  exact pow_mem mem j

/-- **A closed monoid is a Lie group near one.** Let `G` be a closed submonoid of a
finite-dimensional ultrametric normed `ℚ_l`-algebra. The `x` with `‖x‖ < 1 / l` and
`exp x ∈ G` form a neighbourhood of zero in their span. -/
theorem eventually_exp_mem [FiniteDimensional ℚ_[l] A] :
    ∀ᶠ a in 𝓝[Submodule.span ℚ_[l] {x | ‖x‖ < 1 / l ∧ exp x ∈ G}] 0,
      ‖a‖ < 1 / l ∧ exp a ∈ G := by
  -- Let the `x i ∈ L` span `V`. The product `f t` of the `exp (t i • x i)` has the derivative
  -- `t ↦ ∑ i, t i • x i` at zero.
  set L := {x : A | ‖x‖ < 1 / l ∧ exp x ∈ G}
  set V := Submodule.span ℚ_[l] L
  obtain ⟨x, hx, spans : _ = V, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ_[l] L
  let f (t : _ → ℚ_[l]) := ((List.finRange _).map fun i ↦ exp (t i • x i)).prod
  let term (i) := (ContinuousLinearMap.proj i : (Fin _ → ℚ_[l]) →L[ℚ_[l]] ℚ_[l]).smulRight (x i)
  have factor (i) : HasStrictFDerivAt (fun t ↦ exp (t i • x i)) (term i) 0 :=
    HasStrictFDerivAt.comp (g' := .id ℚ_[l] A) 0 (by simpa using! hasStrictFDerivAt_exp_zero l A)
      (term i).hasStrictFDerivAt
  have derivative : HasStrictFDerivAt f (∑ i, term i) 0 :=
    (HasStrictFDerivAt.list_prod' fun i _ ↦ factor i).congr_fderiv <| by
      simpa using Fin.sum_congr' term List.length_finRange
  -- So `f t = exp (y t)` for small `t`, where `y` has the same derivative.
  obtain ⟨y, y_zero, y_deriv, exp_y⟩ := exists_hasStrictFDerivAt_exp_eq derivative (by simp [f])
  have close : ∀ᶠ t in 𝓝 0, ‖y t‖ < 1 / l :=
    y_deriv.continuousAt.norm.eventually_lt_const (by simpa [y_zero] using NeZero.pos l)
  -- For small `t` the product lies in `G`. So `y t ∈ L`, and a projection `P` onto `V` fixes this.
  obtain ⟨P, project⟩ : V.ClosedComplemented :=
    .of_finiteDimensional_quotient V.isClosed_of_finiteDimensional
  have y_mem : ∀ᶠ t in 𝓝 0, (P (y t)).1 ∈ L := by
    filter_upwards [close, exp_y, Metric.closedBall_mem_nhds 0 one_pos] with t near exp_eq small
    have mem : f t ∈ G := G.list_prod_mem <| List.forall_mem_map.2 fun i _ ↦ exp_smul_mem closed
      (hx i).1 (hx i).2 ⟨t i, (norm_le_pi_norm t i).trans (mem_closedBall_zero_iff.1 small)⟩
    have log_mem : y t ∈ L := ⟨near, by rwa [exp_eq]⟩
    rwa [project ⟨_, Submodule.subset_span log_mem⟩]
  -- By the inverse function theorem the `y t` cover a neighbourhood of zero in `V`.
  have covers : map (fun t ↦ P (y t)) (𝓝 0) = 𝓝 (P (y 0)) := by
    have := FiniteDimensional.completeSpace ℚ_[l] V
    refine (P.hasStrictFDerivAt.comp 0 y_deriv).map_nhds_eq_of_surj ?_
    refine LinearMap.range_eq_top.2 fun v ↦ ?_
    obtain ⟨t, eq : ∑ i, t i • x i = v⟩ :=
      (Submodule.mem_span_range_iff_exists_fun _).1 (spans.ge v.2)
    exact ⟨t, by simp [term, eq, project]⟩
  rw [y_zero, map_zero] at covers
  rw [nhdsWithin_eq_map_subtype_coe V.zero_mem]
  exact covers.ge y_mem

end Padic

/-! ### The Lie algebra -/

section LieAlgebra

variable {l : ℕ} [Fact l.Prime] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[l] V] (G : Subgroup 𝔸ˣ)
  (f : V →ₗ[ℚ_[l]] 𝔸) {g : 𝔸ˣ} {a : V}

/-- The `l`-adic Lie algebra of the group `G`, as a subspace of `V`: the span of the `a` such that
`f a` is the `l`-adic logarithm of some `g ∈ G`. For a group of automorphisms of a Lie algebra `V`,
the map `f` is the adjoint representation. -/
def Subgroup.padicLie : Submodule ℚ_[l] V :=
  .span ℚ_[l] {a | ∃ g ∈ G, HasPadicLog l g.1 (f a)}

variable {G f}

/-- If `f a` is the logarithm of `g ∈ G`, then `a` lies in the Lie algebra of `G`. -/
theorem Subgroup.mem_padicLie (hg : g ∈ G) (ha : HasPadicLog l g.1 (f a)) : a ∈ G.padicLie f :=
  Submodule.subset_span ⟨g, hg, ha⟩

/-- A larger group has a larger Lie algebra. -/
theorem Subgroup.padicLie_mono {G' : Subgroup 𝔸ˣ} (le : G ≤ G') : G.padicLie f ≤ G'.padicLie f :=
  Submodule.span_mono fun _ ⟨g, hg, ha⟩ ↦ ⟨g, le hg, ha⟩

/-- Let `T` be conjugation by `P`, read along `f`. If `P` conjugates a positive power of each
element of `G` into `G`, then `T` keeps the Lie algebra of `G`. -/
theorem Subgroup.map_mem_padicLie {P : 𝔸ˣ} (T : V →ₗ[ℚ_[l]] V)
    (conj : ∀ a, f (T a) = P * f a * P⁻¹.1) (hP : ∀ g ∈ G, ∃ m > 0, P * g ^ m * P⁻¹ ∈ G)
    (ha : a ∈ G.padicLie f) : T a ∈ G.padicLie f := by
  refine Submodule.span_le (p := (G.padicLie f).comap T).2 ?_ ha
  rintro b ⟨g, hg, hb⟩
  obtain ⟨m, pos, mem⟩ := hP g hg
  have log : HasPadicLog l (P * g ^ m * P⁻¹).1 (f ((m : ℚ_[l]) • T b)) := by
    simpa [conj, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul] using (hb.pow m).conj P
  exact ((G.padicLie f).smul_mem_iff (mod_cast pos.ne')).1 (mem_padicLie mem log)

variable [IsUltrametricDist 𝔸] [CompleteSpace 𝔸]

/-- If `γ` lies in a compact subgroup, then `ρ γ` has an `l`-adic logarithm for each continuous
representation `ρ`. -/
theorem IsCompact.exists_hasPadicLog (compact : IsCompact (K : Set Γ)) (mem : γ ∈ K)
    {ρ : Γ →* 𝔸ˣ} (continuous : Continuous fun γ ↦ (ρ γ).1) : ∃ A, HasPadicLog l (ρ γ).1 A := by
  -- A power of `ρ γ` lies in the disc on which the logarithm converges.
  have near : ∀ᶠ δ in 𝓝 1, ‖(ρ δ).1 - 1‖ < 1 / l :=
    (continuous.tendsto' 1 1 (by simp)).eventually (eventually_norm_sub_lt 1 one_div_prime_pos)
  obtain ⟨m, pos, small : ‖(ρ (γ ^ m)).1 - 1‖ < 1 / l⟩ := compact.exists_pos_pow_mem mem near
  exact exists_hasPadicLog_of_pow pos (by simpa using small)

variable [FiniteDimensional ℚ_[l] 𝔸] [FiniteDimensional ℚ_[l] V]

variable (G f) in
/-- For all sufficiently small `a` in the Lie algebra of `G`, the element `f a` has norm less
than `1 / l`, and `exp (f a)` lies in the closure of `G`. -/
theorem Padic.eventually_exp_mem_closure :
    ∀ᶠ a in 𝓝 0, a ∈ G.padicLie f → ‖f a‖ < 1 / l ∧ exp (f a) ∈ closure (Units.val '' G) := by
  -- The set `S` of such values is a neighbourhood of zero in its span, which holds all logarithms.
  let S := {X : 𝔸 | ‖X‖ < 1 / l ∧ exp X ∈ closure (Units.val '' G)}
  have near : ∀ᶠ X in 𝓝 0, X ∈ Submodule.span ℚ_[l] S → X ∈ S :=
    eventually_nhdsWithin_iff.1 <| eventually_exp_mem
      (G := (G.toSubmonoid.map (Units.coeHom 𝔸)).topologicalClosure) isClosed_closure
  have le : G.padicLie f ≤ (Submodule.span ℚ_[l] S).comap f := by
    -- A positive multiple of the logarithm of `g ∈ G` lies in `S`.
    refine Submodule.span_le.2 fun a ⟨g, hg, (ha : HasPadicLog l g.1 (f a))⟩ ↦ ?_
    obtain ⟨m, pos, small, exp_eq : exp (m • f a) = g.1 ^ m⟩ := ha.exists_exp_nsmul_eq
    have mem : m • f a ∈ S := ⟨small, subset_closure ⟨g ^ m, pow_mem hg m, exp_eq.symm⟩⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l]] at mem
    simpa [Submodule.smul_mem_iff, pos.ne'] using Submodule.mem_span_of_mem (R := ℚ_[l]) mem
  filter_upwards [(f.continuous_of_finiteDimensional.tendsto' 0 0 f.map_zero).eventually near]
    with a mem ha using mem (le ha)

/-- For every `a` in the Lie algebra of `G`, some nonzero multiple of `f a` has norm less
than `1 / l` and has its exponential in the closure of `G`. -/
theorem Padic.exists_exp_smul_mem_closure (ha : a ∈ G.padicLie f) :
    ∃ t : ℚ_[l], t ≠ 0 ∧ ‖t • f a‖ < 1 / l ∧ exp (t • f a) ∈ closure (Units.val '' G) := by
  -- The last theorem applies to `t a` for small `t ≠ 0`.
  have absorbent := absorbent_nhds_zero (𝕜 := ℚ_[l]) (eventually_exp_mem_closure G f)
  obtain ⟨t, ne, near : t • a ∈ G.padicLie f → _⟩ :=
    (eventually_mem_nhdsWithin.and (absorbent.eventually_nhdsNE_zero a)).exists
  exact ⟨t, ne, by simpa using near (Submodule.smul_mem _ t ha)⟩

end LieAlgebra

/-! ### Automorphisms of a Lie algebra -/

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime]

/-- Let the Killing form be nondegenerate. If an automorphism of the Lie algebra has an `l`-adic
logarithm, then this is an inner derivation `ad a`. -/
theorem IsKilling.exists_hasPadicLog_ad (hL : L.IsKilling) {g} (hg : g ∈ L.autGroup ℚ_[l])
    (log : ∃ A, HasPadicLog l g.1 A) : ∃ a, HasPadicLog l g.1 (L.ad ℚ_[l] a) := by
  -- It is enough that the logarithm `A` is a derivation.
  obtain ⟨A, hA⟩ := log
  refine (exists_ad_eq (δ := A) (hL.isUnit_killing _) Submodule.span_univ fun x _ y _ ↦ ?_).imp
    fun a eq ↦ by rwa [eq]
  -- The powers `u` of `g` are automorphisms, so their difference quotients satisfy a closed
  -- identity.
  have quotients (c : ℚ_[l]) {u} (hu : L.IsEndomorphism u) : (c • (u - 1)) *ᵥ ⁅x, y⁆ =
      ⁅(c • (u - 1)) *ᵥ x, u *ᵥ y⁆ + ⁅x, (c • (u - 1)) *ᵥ y⁆ := by
    simp [smul_mulVec, sub_mulVec, hu.mulVec_lie, ← smul_add]
  have closed : IsClosed {p : Matrix _ _ ℚ_[l] × Matrix _ _ ℚ_[l] |
      p.1 *ᵥ ⁅x, y⁆ = ⁅p.1 *ᵥ x, p.2 *ᵥ y⁆ + ⁅x, p.1 *ᵥ y⁆} := by
    simp only [← ad_mulVec]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  -- The quotients tend to `A` and the powers `g ^ k !` tend to `1`.
  simpa using! closed.mem_of_tendsto (hA.prodMk_nhds hA.tendsto_pow_factorial_nhds_one)
    (.of_forall fun k ↦ quotients _ (pow_mem hg _))

variable {G : Subgroup (GL (Fin n) ℚ_[l])}

/-- The Lie algebra normalises each subspace that the group keeps, since the logarithm of a matrix
is a polynomial in it. -/
theorem padicLie_le_normalizer {W : Submodule ℚ_[l] (Fin n → ℚ_[l])}
    (stable : ∀ g ∈ G, ∀ b ∈ W, g.1 *ᵥ b ∈ W) : G.padicLie (L.ad _) ≤ W.normalizer :=
  Submodule.span_le.2 fun _ ⟨g, hg, log⟩ ↦
    mulVec_mem_of_mem_adjoin_singleton log.mem_adjoin (stable g hg)

variable (aut : G ≤ L.autGroup ℚ_[l])
include aut

/-- A group of automorphisms keeps its Lie algebra, as `ad (g a) = g (ad a) g⁻¹`. -/
theorem mulVec_mem_padicLie :
    ∀ g ∈ G, ∀ a ∈ G.padicLie (L.ad _), g.1 *ᵥ a ∈ G.padicLie (L.ad _) :=
  fun g hg _ ↦ G.map_mem_padicLie g.1.mulVecLin
    (fun b ↦ (aut hg).ad_mulVec_eq_conj b g.mul_inv)
    fun δ hδ ↦ ⟨1, one_pos, by simpa using mul_mem (mul_mem hg hδ) (inv_mem hg)⟩

/-- The Lie algebra of a group of automorphisms is closed under the bracket. -/
theorem isSubalgebra_padicLie : (G.padicLie (L.ad _)).IsSubalgebra :=
  padicLie_le_normalizer (mulVec_mem_padicLie aut)

end LieLattice
