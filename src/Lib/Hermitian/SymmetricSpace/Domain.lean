import Lib.Hermitian.Slice.Subalgebra
import Lib.Hermitian.SymmetricSpace.Cartan

/-!
# First properties of a hermitian domain

This file draws the first consequences of the connectedness of a hermitian symmetric domain. The
domain of the datum `D` is a connected component of the period points of a real Lie algebra
`𝔤 = ℝⁿ`: the `y` with `(ad y)³ = -ad y` for which `θ_y = 1 + 2 (ad y)²` is a Cartan involution. We
write `𝔨_y` for the centraliser of `y`, `𝔭_y = [y, 𝔤]` for the tangent space, `B` for the Killing
form, and `|v|²_y = -B(v, θ_y v)` for the squared Hodge norm. The *slice* through `y` of a rational
subalgebra `U` normalised by `y` is the intersection of the domain with `y + U ⊗ ℝ`.

The domain is closed (`isClosed_domain`), and the inner automorphisms `exp (ad Z)` keep it
(`isRealAut_innerAut`). So a differentiable function with compact sublevel sets has a critical
point on the domain and on each slice
(`exists_fderiv_lie_eq_zero`), and each period point commutes with a point of the domain
(`exists_lie_eq_zero`). Any two points `x`, `y` of the domain turn a tangent vector `b ≠ 0` at `y`
in the same sense, so that `[x + y, b]` fixes no point
(`eq_zero_of_lie_add_lie_eq_zero`).
-/

open Matrix Topology

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {x y b : Fin n → ℝ} {U V : Submodule ℚ (Fin n → ℚ)}

/-- Moving the base point within the domain does not change the domain. -/
@[simp] theorem domain_recenter (hy : y ∈ D.domain) : (D.recenter y hy).domain = D.domain :=
  (connectedComponentIn_eq hy).symm

/-- The domain is closed in `𝔤_ℝ`. -/
theorem isClosed_domain : IsClosed D.domain := by
  -- The period points form a closed set: it is enough that the Hodge form `-B θ` is semidefinite,
  -- since it is invertible by `θ² = 1`.
  have semidefinite : D.periodPoints =
      {y | D.ad ℝ y ^ 3 = -D.ad ℝ y ∧ (D.hodgeForm y).PosSemidef} :=
    Set.ext fun y ↦ and_congr_right fun cube ↦ ⟨PosDef.posSemidef, fun nonneg ↦
      nonneg.posDef_iff_isUnit.2 ((D.isKilling.isUnit_killing ℝ).mul
        (.of_mul_eq_one _ (D.cartanInvolution_mul_self_of_cube cube))).neg⟩
  have closed : IsClosed D.periodPoints := semidefinite ▸
    (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_setOfPred_posSemidef.preimage D.continuous_hodgeForm)
  rw [domain, connectedComponentIn_eq_image D.base_mem]
  exact closed.isClosedMap_subtype_val _ isClosed_connectedComponent

/-- The points of the domain of norm at most `b` form a compact set. -/
theorem isCompact_domainNormLE (b : ℝ) : IsCompact (D.domainNormLE b) := by
  simpa [domainNormLE, Metric.closedBall, Set.inter_def] using
    (isCompact_closedBall 0 b).inter_left (isClosed_domain (D := D))

/-! ### The Hodge norm -/

/-- The squared Hodge norm is homogeneous of degree two. -/
theorem hodgeNormSq_smul_eq (c : ℝ) (v : Fin n → ℝ) :
    D.hodgeNormSq y (c • v) = c ^ 2 * D.hodgeNormSq y v := by
  simp only [LieLattice.hodgeNormSq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem hodgeNormSq_nonneg (hy : y ∈ D.domain) (v : Fin n → ℝ) : 0 ≤ D.hodgeNormSq y v :=
  (posDef_hodgeForm hy).posSemidef.dotProduct_mulVec_nonneg v

/-- At a point of the domain, only the zero vector has Hodge norm zero. -/
theorem eq_zero_of_hodgeNormSq_eq_zero (hy : y ∈ D.domain) {v : Fin n → ℝ}
    (zero : D.hodgeNormSq y v = 0) : v = 0 :=
  (posDef_hodgeForm hy).eq_zero_of_dotProduct_mulVec_self_eq_zero zero

/-- At every point `y` of the domain, `|B(v, v)| ≤ |v|²_y`. -/
theorem abs_killing_le (hy : y ∈ D.domain) (v) : |v ⬝ᵥ D.killing ℝ *ᵥ v| ≤ D.hodgeNormSq y v :=
  abs_le_of_sq_le_sq
    ((D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints hy) v v).trans_eq
    (sq _).symm) (hodgeNormSq_nonneg hy v)

/-! ### Inner automorphisms -/

/-- For real `Z`, the inner automorphism `exp (ad Z)` maps the domain into itself. -/
theorem isRealAut_innerAut (Z : Fin n → ℝ) : D.IsRealAut (D.innerAut ℝ Z) where
  toIsAutomorphism := D.isAutomorphism_innerAut Z
  mapsTo y hy := by
    -- The points `exp (ad Z) y` form a connected set of period points that contains `y`.
    have connected : IsPreconnected (Set.range fun Z => D.innerAut ℝ Z *ᵥ y) :=
      isPreconnected_range (by fun_prop)
    rw [domain, connectedComponentIn_eq hy]
    refine connected.subset_connectedComponentIn ⟨0, by simp [D.innerAut_zero]⟩ ?_ ⟨Z, rfl⟩
    rintro _ ⟨W, rfl⟩
    have aut := D.isAutomorphism_innerAut W
    exact aut.isHom.mulVec_mem_periodPoints (mem_periodPoints hy) aut.isUnit

open scoped Matrix.Norms.Operator in
/-- The curve `r ↦ exp (r ad a) z` is an integral curve of `ad a`. -/
theorem hasDerivAt_innerAut_smul_mulVec (a z : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ D.innerAut ℝ (r • a) *ᵥ z) ⁅a, D.innerAut ℝ (t • a) *ᵥ z⁆ t := by
  simpa only [LieLattice.innerAut, map_smul, ← ad_mulVec, mulVec_mulVec] using!
    ((mulVecBilin ℝ ℝ).flip z).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (D.ad ℝ a) t)

/-! ### Slices -/

/-- A point of the domain lies on every slice through it. -/
theorem self_mem_slice (hy : y ∈ D.domain) : y ∈ D.slice U y :=
  ⟨hy, by simp⟩

/-- The slice of the whole Lie algebra is the whole domain. -/
theorem slice_top (y : Fin n → ℝ) : D.slice ⊤ y = D.domain := by
  simp [slice]

/-- The slice of the zero subalgebra through `y` is the point `y`. -/
theorem slice_bot (hy : y ∈ D.domain) : D.slice ⊥ y = {y} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨self_mem_slice hy, fun x ⟨_, sub_mem⟩ => ?_⟩
  simpa [sub_eq_zero] using sub_mem

/-- A slice is closed in the real Lie algebra. -/
theorem isClosed_slice : IsClosed (D.slice U y) :=
  isClosed_domain.inter (U.realSpan.isClosed_of_finiteDimensional.preimage (continuous_sub_right y))

/-- A larger subspace has a larger slice through the same point. -/
theorem slice_mono (le : U ≤ V) : D.slice U y ⊆ D.slice V y :=
  fun _ hx => ⟨hx.1, Submodule.piBaseChange_mono le hx.2⟩

theorem slice_eq_of_sub_mem (mem : x - y ∈ U.realSpan) : D.slice U x = D.slice U y := by
  ext z
  refine and_congr_right fun _ => ?_
  rw [← sub_add_sub_cancel z x y, U.realSpan.add_mem_iff_left mem]

/-- The slice of `U` through any point of a slice of `U` is that slice. -/
theorem slice_eq_of_mem (hx : x ∈ D.slice U y) : D.slice U x = D.slice U y :=
  slice_eq_of_sub_mem hx.2

/-- A rational subalgebra `U` that is normalised by `y` is normalised by every point of the slice of
`U` through `y`. -/
theorem IsNormalisedSubalgebra.of_mem_slice (hU : D.IsNormalisedSubalgebra U y)
    (hx : x ∈ D.slice U y) : D.IsNormalisedSubalgebra U x where
  mem := hx.1
  isSubalgebra := hU.isSubalgebra
  ad_mem z hz := by
    have difference : ⁅x - y, z⁆ ∈ U.realSpan := hU.isSubalgebra.piBaseChange ℝ _ hx.2 z hz
    simpa [sub_lie] using add_mem difference (hU.ad_mem z hz)

/-- If `y` normalises the rational subalgebra `U` and `b ∈ U ⊗ ℝ`, then `exp (ad b) y` lies in the
slice of `U` through `y`. -/
theorem IsNormalisedSubalgebra.innerAut_mulVec_mem_slice (hU : D.IsNormalisedSubalgebra U y)
    (hb : b ∈ U.realSpan) :
    D.innerAut ℝ b *ᵥ y ∈ D.slice U y := by
  have bracket_mem : ⁅b, y⁆ ∈ U.realSpan := Submodule.lie_mem_comm.1 (hU.ad_mem b hb)
  exact ⟨(isRealAut_innerAut b).mapsTo hU.mem, LieLattice.innerAut_mulVec_sub_mem
    (hU.isSubalgebra.piBaseChange ℝ b hb) bracket_mem⟩

/-- **Critical points.** Let `f` be differentiable, and let the points of a closed set `S ∋ y` with
`f ≤ f y` lie in a compact set. At some point `m` of `S` with `f m ≤ f y` the derivative of `f`
vanishes at `[b, m]` for each `b` whose flow `exp (t ad b) m` stays in `S`. -/
theorem exists_fderiv_lie_eq_zero {S} (closed : IsClosed S) (hy : y ∈ S)
    {f : (Fin n → ℝ) → ℝ} {f' : _ → _ →L[ℝ] ℝ} (hf : ∀ z, HasFDerivAt f (f' z) z) {K}
    (compact : IsCompact K) (mem : ∀ z ∈ S, f z ≤ f y → z ∈ K) :
    ∃ m ∈ S, f m ≤ f y ∧ ∀ b, (∀ t : ℝ, D.innerAut ℝ (t • b) *ᵥ m ∈ S) → f' m ⁅b, m⁆ = 0 := by
  -- A minimum on `K ∩ S` is a minimum on `S`. Differentiate along the flow.
  obtain ⟨m, ⟨-, hm⟩, least⟩ := (compact.inter_right closed).exists_isMinOn ⟨y, mem y hy le_rfl, hy⟩
    fun z _ ↦ (hf z).continuousAt.continuousWithinAt
  have min {z} (hz : z ∈ S) : f m ≤ f z := by grind [isMinOn_iff]
  refine ⟨m, hm, min hy, fun b curve => ?_⟩
  have localMin : IsLocalMin (fun t : ℝ => f (D.innerAut ℝ (t • b) *ᵥ m)) 0 :=
    .of_forall fun t => by simpa [D.innerAut_zero] using min (curve t)
  simpa [D.innerAut_zero] using localMin.hasDerivAt_eq_zero
    ((hf _).comp_hasDerivAt 0 (hasDerivAt_innerAut_smul_mulVec b m 0))

/-- For a positive definite form `Q` there is a point `m` of the domain with `Q([b, m], m) = 0` for
all `b`. The proof takes a minimum of `Q`. -/
theorem exists_lie_dotProduct_eq_zero {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ m ∈ D.domain, ∀ b, ⁅b, m⁆ ⬝ᵥ Q *ᵥ m = 0 := by
  let q := Q.toBilin'.toContinuousBilinearMap
  obtain ⟨m, hm, -, critical⟩ := D.exists_fderiv_lie_eq_zero isClosed_domain base_mem_domain
    (fun z ↦ q.hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z))
    (hQ.isCompact_setOf_dotProduct_le (q D.base D.base)) (by simp [q, toBilin'_apply'])
  -- The derivative of `Q(z, z)` at `m` is `2 Q(·, m)`.
  refine ⟨m, hm, fun b ↦ ?_⟩
  simpa [q, toBilin'_apply', hQ.isHermitian.isSymm.dotProduct_mulVec_comm (x := m)] using
    critical b fun _ ↦ (isRealAut_innerAut _).mapsTo hm

/-- Each period point, in whatever component, commutes with a point of the domain. -/
theorem exists_lie_eq_zero (hy : y ∈ D.periodPoints) : ∃ m ∈ D.domain, ⁅y, m⁆ = 0 := by
  -- Let `|m|_y` be least. Then `m` commutes with `θ_y m`, so with its part `-[y, [y, m]]` in `𝔭_y`.
  obtain ⟨m, hm, critical⟩ := D.exists_lie_dotProduct_eq_zero hy.2
  have commute : ⁅m, ⁅y, ⁅y, m⁆⁆⁆ = 0 :=
    D.eq_of_forall_killing_eq (D.isKilling.isUnit_killing ℝ) fun b ↦ by
      simpa [D.dotProduct_hodgeForm_mulVec, D.killing_assoc, mulVec_smul] using critical b
  -- This part lies in `𝔨_m ∩ 𝔭_y = 0`.
  have zero : ⁅y, ⁅y, m⁆⁆ = 0 :=
    D.eq_zero_of_lie_eq_zero_of_mem_tangent (mem_periodPoints hm) hy commute lie_mem_tangent
  exact ⟨m, hm, D.eq_zero_of_lie_eq_zero_of_mem_tangent hy hy zero lie_mem_tangent⟩

/-! ### Consequences of connectedness -/

/-- **Points of the domain turn tangent vectors in the same sense.** Let `x`, `y`, `m` be points of
the domain and `b` a tangent vector at `y`. If `[x + y, b]` commutes with `m`, then `b = 0`. -/
theorem eq_zero_of_lie_add_lie_eq_zero {m} (hx : x ∈ D.domain) (hy : y ∈ D.domain)
    (hm : m ∈ D.domain) (hb : b ∈ D.tangent y) (commute : ⁅m, ⁅x + y, b⁆⁆ = 0) : b = 0 := by
  -- The forms `B([y, u], [z, v])` on `𝔭_y` are symmetric, and nondegenerate for `z` in the domain.
  -- The domain is connected, and for `z = y` the form is the Killing form, which is positive.
  by_contra ne
  let A (z) := (D.ad ℝ y)ᵀ * D.killing ℝ * D.ad ℝ z
  have value (z u v) : u ⬝ᵥ A z *ᵥ v = ⁅y, u⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅z, v⁆ :=
    dotProduct_transpose_mul_mul_mulVec ..
  have symm (z) : ∀ u ∈ D.tangent y, ∀ v ∈ D.tangent y, u ⬝ᵥ A z *ᵥ v = v ⬝ᵥ A z *ᵥ u := by
    intro u hu v hv
    have jacobi : ⁅⁅y, u⁆, v⁆ = ⁅⁅y, v⁆, u⁆ := by
      rw [lie_lie, D.lie_lie_eq_zero_of_mem_tangent (mem_periodPoints hy) hu hv, zero_sub,
        lie_skew]
    simp only [value, ← lie_skew z, mulVec_neg, dotProduct_neg, ← D.killing_assoc _ _ z, jacobi]
  -- As `𝔨_z ∩ 𝔭_p = 0`, a nonzero `v ∈ 𝔭_p` gives a nonzero vector `[z, v]` of `𝔭_z`.
  have square {p z} (hp : p ∈ D.domain) (hz : z ∈ D.domain) (v)
      (hv : v ∈ D.tangent p) (ne : v ≠ 0) :
      0 < ⁅z, v⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅z, v⁆ :=
    D.killing_pos_of_mem_tangent (mem_periodPoints hz) lie_mem_tangent fun zero ↦ ne <|
      D.eq_zero_of_lie_eq_zero_of_mem_tangent (mem_periodPoints hz) (mem_periodPoints hp) zero hv
  have regular (z) (hz : z ∈ D.domain) (v) (hv : v ∈ D.tangent y)
      (perp : ∀ u ∈ D.tangent y, u ⬝ᵥ A z *ᵥ v = 0) : v = 0 := by_contra fun ne ↦ by
    -- Test against `u = [y, [z, v]]`.
    have moves : ⁅z, v⁆ ≠ 0 := fun zero ↦ by simpa [zero] using square hy hz v hv ne
    refine (square hz hy _ lie_mem_tangent moves).ne' ?_
    rw [← neg_eq_zero, ← D.lie_dotProduct_killing, ← value, perp _ lie_mem_tangent]
  have pos : 0 < b ⬝ᵥ A x *ᵥ b := pos_of_isPreconnected isPreconnected_connectedComponentIn
    (by fun_prop) (fun z _ => symm z) regular hy hx
    (by simpa only [value] using square hy hy) b hb ne
  -- So the Killing form is positive at the sum of the tangent vectors `[x, b]` and `[y, b]`. But it
  -- is negative on `𝔨_m`.
  have positive : 0 < ⁅x + y, b⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅x + y, b⁆ := by
    simp only [add_lie, mulVec_add, dotProduct_add, add_dotProduct, D.killing_comm ⁅x, b⁆ ⁅y, b⁆]
    linarith [value x b b, square hy hx b hb ne, square hy hy b hb ne]
  simp [D.eq_zero_of_killing_nonneg (mem_periodPoints hm) commute positive.le] at positive

/-- For `y` in the domain, `-B(y, y)` is the rank of `ad y`, that is, the real dimension of
`𝔭_y`. -/
theorem killing_self (hy : y ∈ D.domain) : -(y ⬝ᵥ D.killing ℝ *ᵥ y) = (D.ad ℝ y).rank := by
  -- It is the trace of the projection `-(ad y)²` onto `𝔭_y`.
  have projection : LinearMap.IsProj (D.tangent y) (-(D.ad ℝ y * D.ad ℝ y)).toLin' := by
    constructor <;> simp only [toLin'_apply, neg_mulVec, ← mulVec_mulVec]
    · exact fun v => neg_mem lie_mem_tangent
    · intro v hv
      rw [ad_mulVec, ad_mulVec, (D.mem_tangent_iff_ad_ad_eq_neg (mem_periodPoints hy)).1 hv,
        neg_neg]
  rw [D.dotProduct_killing_mulVec_eq_trace, ← trace_neg, ← trace_toLin'_eq, projection.trace]
  rfl

/-- For `y` in the domain, `-B(y, y)` is at most the dimension `n` of the Lie algebra. -/
theorem neg_killing_self_le (hy : y ∈ D.domain) : -(y ⬝ᵥ D.killing ℝ *ᵥ y) ≤ n :=
  (killing_self hy).trans_le (mod_cast rank_le_width _)

/-- For `y` in the domain, `|y|²_y` is at most the dimension `n` of the Lie algebra. -/
theorem hodgeNormSq_self_le_rank (hy : y ∈ D.domain) : D.hodgeNormSq y y ≤ n := by
  rw [D.hodgeNormSq_eq_neg_killing_cartanInvolution, D.cartanInvolution_mulVec_self]
  exact neg_killing_self_le hy

end HermitianDatum
