import Lib.Complex.Holomorphic.Osgood
import Lib.Theta.LineBundle.TorsionTranslation

/-!
# The dimension and generators of the space of theta functions

This file determines spaces of theta functions. Those of type `E` (`thetaFunctions`, with the
semicharacter `1`) are, for even `E`, the sections of a line bundle with Chern class `E` on a
complex torus, written as functions of the real coordinates. If `E` is a Riemann form, they make up
a space of dimension at most `√|det E|`
(`IsRiemannForm.rank_thetaFunctions_le`): the products of `f(x)` and the conjugate of
`g(x')` are theta functions on the product of the torus with its conjugate, and `|det E|` Fourier
coefficients on the diagonal determine such a function.

Now let the torus be that of a point `τ` of the Siegel space of genus `g = card ι`, and `E` the
standard symplectic form, with matrix `-J ι ℤ`. For the type `k E`, `k > 0`, the bound is `k^g`
(`finrank_thetaSpace_le`). If this space is not zero, the `k^{2g}` twisted translations by
`k`-torsion points are orthogonal for the trace form, so they are a basis of all operators on it.
This gives Schur's orthogonality relations (`smul_eq_sum_twistedTranslation`), from which Riemann's
relations are derived. In particular the translations act irreducibly
(`thetaSpace_le_span_torsionTranslation`). For even `M` they permute, up to roots of unity, the
`M^{2g}` functions of `thetaBasis`, which have characteristics in `M⁻¹ ℤ^{2g}` and argument `M x`;
so these span the space of type `M² E` (`span_thetaBasis`). Up to a factor each is the only theta
function with its eigenvalues under the translations by `M⁻¹ ℤ^{2g}` (`exists_eq_smul_thetaBasis`).
This gives the transformation law of `θ` and the reciprocity law for its values at torsion points.

Reference: Mumford, Tata Lectures on Theta I, 1983, ch. II, Prop. 1.3; Birkenhake, Lange, Complex
Abelian Varieties, 2004; Pazuki, Theta height and Faltings height, 2012.
-/

open Complex Matrix Module Heisenberg TorusFourier
open scoped FourierTransform Kronecker Real

noncomputable section

/-! ### The dimension -/

@[fun_prop] theorem continuous_elim_self {κ : Type} : Continuous fun t : κ → ℝ => t ⊕ᵥ t :=
  continuous_pi fun s => by cases s <;> exact continuous_apply _

namespace IsRiemannForm

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}
  (hE : IsRiemannForm j E) {h : (κ ⊕ κ → ℝ) → ℂ}
include hE

/-- The complex structure of the product of the torus with its conjugate. -/
local notation "j₂" => fromBlocks j 0 0 (-j)

/-- The form `E(x, y) - E(x', y')` on the product. It vanishes on the diagonal. -/
local notation "E₂" => fromBlocks E 0 0 (-E)

/-- On the product of a torus that has a Riemann form with its conjugate, a section that vanishes on
the diagonal is zero, since the diagonal spans the universal cover over `ℂ`. -/
theorem eq_zero_of_forall_diagonal {F} (hh : IsHolomorphicSection j₂ F h)
    (zero : ∀ t : κ → ℝ, h (t ⊕ᵥ t) = 0) : h = 0 := funext fun x => by
  let m := (2⁻¹ : ℝ) • (x ∘ .inl + x ∘ .inr)
  let w := (2⁻¹ : ℝ) • j *ᵥ (x ∘ .inr - x ∘ .inl)
  have point : x = m ⊕ᵥ m + j₂ *ᵥ (w ⊕ᵥ w) := by
    ext (i | i) <;> simp [m, w, fromBlocks_mulVec, neg_mulVec, mulVec_smul, hE.mul_self] <;> ring
  have line (s : ℝ) : m ⊕ᵥ m + s • (w ⊕ᵥ w) = (m + s • w) ⊕ᵥ (m + s • w) := by
    ext (i | i) <;> rfl
  rw [point]
  exact hh.apply_add_mulVec_eq_zero fun s => (congrArg h (line s)).trans (zero _)

/-- Let `h` be a theta function of type `E(x, y) - E(x', y')` on the product of the torus with its
conjugate. It is zero if the periodic function `t ↦ h(t, t)` has a vanishing Fourier coefficient at
the chosen representative `r.out` of each class `r` modulo the image of `E`. -/
theorem eq_zero_of_coeff_diagonal (hh : h ∈ thetaFunctions j₂ E₂)
    (coeff_eq_zero : ∀ r : (κ → ℤ) ⧸ E.mulVecLin.range, coeff (fun t => h (t ⊕ᵥ t)) r.out = 0) :
    h = 0 := by
  -- The translations by the points `v t = (t, t)` are an action of the torus `ℝ^κ / ℤ^κ`. The
  -- component `c n` of `h` on which it acts by the character of index `n` is again a section.
  let v (t : κ → ℝ) := t ⊕ᵥ t
  let T (y) := twistedTranslation E₂ y h
  let c (n x) := coeff (fun t => T (v t) x) n
  have continuous := hh.1.continuous
  have component (n) : IsHolomorphicSection j₂ E₂ (c n) := by
    refine .setIntegral isCompact_Icc ?_ fun t => (hh.1.twistedTranslation _).smul _
    simp only [Function.uncurry_def, T, twistedTranslation_apply, bilinForm_apply]
    fun_prop
  -- At the points `v s` it is a multiple of the coefficient of index `n` of `F t = h (v t)`.
  let F (t) := h (v t)
  have along (t s) : T (v t) (v s) = F (t + s) := by
    simp [T, twistedTranslation_apply, bilinForm_apply, F, v, fromBlocks_map, fromBlocks_mulVec,
      Matrix.map_neg, neg_mulVec, ← Sum.elim_add_add, add_comm]
  have periodic : IsPeriodic F := fun m t => by
    rw [add_comm, ← along]
    simpa [T, F, v, Sum.comp_elim] using congrFun (hh.2 (m ⊕ᵥ m)) (v t)
  have vanishes (n) (zero : coeff F n = 0) : c n = 0 :=
    hE.eq_zero_of_forall_diagonal (component n) fun s =>
      calc c n (v s) = coeff (fun t => F (t + s)) n := by simp only [c, along]
        _ = 0 := by rw [periodic.coeff_comp_add, zero, mul_zero]
  -- At the period `(m, 0)` it is the coefficient of index `n - E m`.
  have across (m : κ → ℤ) (t) : T (v t) ((↑) ∘ (m ⊕ᵥ 0)) = 𝐞 (∑ i, (E *ᵥ m) i * t i) * F t := by
    have skew : E₂ᵀ = -E₂ := (hE.fromBlocks hE.neg).transpose_eq
    have form : bilinForm E₂ (v t) ((↑) ∘ (m ⊕ᵥ 0)) = ∑ i, (E *ᵥ m) i * t i := by
      simp [bilinForm_apply, ← intCast_comp_mulVec, v, fromBlocks_mulVec, dotProduct, mul_comm]
    simp only [T, twistedTranslation_swap skew (v t), hh.2, form]
    simp [F, Real.fourierChar_apply, mul_comm, mul_assoc]
  have period (n m) : c n ((↑) ∘ (m ⊕ᵥ 0)) = coeff F (n - E *ᵥ m) := by
    simp [c, coeff, across, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_mul,
      Finset.sum_sub_distrib, neg_add_eq_sub]
  -- So all coefficients of `F` vanish.
  have all (n) : coeff F n = 0 := by
    let r := E.mulVecLin.range.mkQ n
    obtain ⟨m, eq : E *ᵥ m = r.out - n⟩ := (Submodule.Quotient.eq _).1 r.out_eq
    rw [← sub_sub_cancel r.out n, ← eq, ← period, vanishes _ (coeff_eq_zero r), Pi.zero_apply]
  exact hE.eq_zero_of_forall_diagonal hh.1 fun t =>
    (periodic.eq_coeff_zero (by fun_prop) (fun n _ => all n) t).trans (all 0)

/-- If `E` is a Riemann form and `n` theta functions of type `E` are linearly independent, then
`n² ≤ |det E|`. For an infinite family `Nat.card` is zero and nothing is claimed. -/
theorem card_sq_le_natAbs_det {α : Type} {f : α → thetaFunctions j E}
    (independent : LinearIndependent ℂ f) : Nat.card α ^ 2 ≤ E.det.natAbs := by
  -- Let the family be finite.
  cases fintypeOrInfinite α
  case inr => simp
  -- The Fourier coefficients on the diagonal embed the theta functions on the product in a space of
  -- dimension `|det E|`.
  let Q := (κ → ℤ) ⧸ E.mulVecLin.range
  have index : Nat.card Q = E.det.natAbs := natCard_quotient_range_mulVecLin hE.det_ne_zero
  have := Nat.finite_of_card_ne_zero (index.trans_ne (Int.natAbs_ne_zero.2 hE.det_ne_zero))
  have := Fintype.ofFinite Q
  let L : thetaFunctions j₂ E₂ →ₗ[ℂ] Q → ℂ :=
    { toFun h r := coeff (fun t => h.1 (t ⊕ᵥ t)) r.out
      map_add' h h' := funext fun r => coeff_add (h.2.1.continuous.comp continuous_elim_self)
        (h'.2.1.continuous.comp continuous_elim_self) _
      map_smul' a h := funext fun r => coeff_smul a _ _ }
  have injective : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun h zero =>
    Subtype.ext (hE.eq_zero_of_coeff_diagonal h.2 (congrFun zero))
  -- The products `P (a, b)` of `f a (x)` and the conjugate of `f b (x')` are such functions.
  let P (a : α × α) : thetaFunctions j₂ E₂ :=
    ⟨_, mul_mem_thetaFunctions_fromBlocks (f a.1).2 (star_mem_thetaFunctions (f a.2).2)⟩
  -- They are independent. If the values `A` of the `f a` at points `x b` have a nonzero
  -- determinant, so have the values `A ⊗ Ā` of the products at the pairs of these points.
  classical
  let A (x : α → κ → ℝ) := of fun a b => (f a).1 (x b)
  obtain ⟨x, det_ne : (A x).det ≠ 0⟩ := linearIndependent_iff_exists_det_ne_zero.1
    (independent.map' _ (Submodule.ker_subtype _))
  have kronecker : (A x ⊗ₖ (A x)ᴴᵀ).det ≠ 0 := by simp [det_kronecker, det_ne]
  have products : LinearIndependent ℂ P := .of_comp (Submodule.subtype _)
    (linearIndependent_iff_exists_det_ne_zero.2 ⟨fun b => x b.1 ⊕ᵥ x b.2, kronecker⟩)
  simpa [sq, ← index] using (products.map' L injective).fintype_card_le_finrank

/-- **Dimension bound** (Frobenius). The theta functions whose type is a Riemann form `E`, with the
semicharacter `1`, make up a space of dimension at most `√|det E|`. -/
theorem rank_thetaFunctions_le {n : ℕ} (le : E.det.natAbs ≤ n ^ 2) :
    Module.rank ℂ (thetaFunctions j E) ≤ n :=
  rank_le fun s independent => (Nat.pow_le_pow_iff_left two_ne_zero).1 <|
    le_trans (by simpa using hE.card_sq_le_natAbs_det independent) le

end IsRiemannForm

variable {ι : Type} [Fintype ι]

namespace SiegelSpace

variable (τ : SiegelSpace ι) {M k : ℕ} {f : (ι ⊕ ι → ℝ) → ℂ}

/-! ### The function `θ` -/

/-- A bound for all theta constants of `τ` is at least `1`, the constant Fourier coefficient of the
theta constant with characteristic `(0, t)` as a function of `t`. -/
theorem one_le_of_norm_theta_le {B : ℝ} (le : ∀ x, ‖τ.theta x 0‖ ≤ B) : 1 ≤ B := by
  -- The Fourier series of `t ↦ θ (0, t)` has the coefficients `c n`, with `c 0 = 1`.
  let c : (ι → ℤ) → ℂ := τ.thetaTerm 0 0
  have series (t : ι → ℝ) : HasSum (fun n ↦ c n * 𝐞 (∑ i, n i * t i)) (τ.theta (0 ⊕ᵥ t) 0) := by
    simpa [theta_elim_eq_mul_tsum]
      using (Summable.of_norm (by simpa using (τ.summable_thetaTerm ..).norm)).hasSum
  have coeff_le : ‖c 0‖ ≤ B :=
    norm_le_of_hasSum Function.injective_id (fun t ↦ ⟨_, series t, le _⟩) 0
  simpa [c, thetaTerm] using coeff_le

variable [DecidableEq ι]

/-- For every real characteristic, the unitary theta function is not identically zero. -/
theorem unitaryTheta_ne_zero (c : ι ⊕ ι → ℝ) : τ.unitaryTheta c ≠ 0 := by
  -- Otherwise all theta constants of `τ` vanish.
  rw [unitaryTheta_eq_twistedTranslation, ne_eq, twistedTranslation_eq_zero_iff]
  exact fun null ↦ (τ.one_le_of_norm_theta_le (by simp [congrFun null])).not_gt one_pos

/-- No member of the theta basis vanishes identically. -/
theorem thetaBasis_ne_zero [NeZero M] (c) : (τ.thetaBasis M · c) ≠ 0 := fun zero =>
  τ.unitaryTheta_ne_zero c.toReal <| funext <| (nsmul_surjective M).forall.2 (congrFun zero)

open MeasureTheory SeveralVariables in
/-- For characteristics `c`, `d` and a point `x` there is an `a` at which neither `Θ_c(a + x)` nor
`Θ_d(a - x)` vanishes. -/
theorem exists_unitaryTheta_add_ne_zero (c d x : ι ⊕ ι → ℝ) :
    ∃ a, τ.unitaryTheta c (a + x) ≠ 0 ∧ τ.unitaryTheta d (a - x) ≠ 0 := by
  -- The zeros of a nonzero real analytic function, and of its translates, have measure zero.
  have nonzero (c x) : ∀ᵐ a, τ.unitaryTheta c (a + x) ≠ 0 :=
    (measurePreserving_add_right volume x).quasiMeasurePreserving.ae <|
      (ae_eq_zero_of_apply_eq_zero (τ.analyticAt_unitaryTheta c)).mono
        fun _ zero => mt zero (τ.unitaryTheta_ne_zero c)
  simpa only [sub_eq_add_neg] using ((nonzero c x).and (nonzero d (-x))).exists

/-! ### The theta basis -/

/-- For `k > 0` the theta functions of type `k E` form a space of dimension at most `k^g`. -/
theorem rank_thetaSpace_le [NeZero k] :
    Module.rank ℂ (τ.thetaSpace k) ≤ (k ^ Fintype.card ι : ℕ) := by
  refine (τ.isRiemannForm_neg_J.nsmul (NeZero.ne k)).rank_thetaFunctions_le ?_
  rw [natAbs_det_nsmul]
  simp [det_neg, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 (isUnit_det_J ι ℤ), pow_add, sq]

instance [NeZero k] : FiniteDimensional ℂ (τ.thetaSpace k) :=
  rank_lt_aleph0_iff.1 (τ.rank_thetaSpace_le.trans_lt Cardinal.natCast_lt_aleph0)

/-- The bound `rank_thetaSpace_le` for the dimension as a natural number. -/
theorem finrank_thetaSpace_le [NeZero k] :
    Module.finrank ℂ (τ.thetaSpace k) ≤ k ^ Fintype.card ι :=
  finrank_le_of_rank_le τ.rank_thetaSpace_le

/-- **Expansion in an orthogonal family of operators.** Let `n²` operators `T a` on a space of
dimension at most `n` have the inverses `S a`, and let `tr (S a T b) = 0` for `a ≠ b`. Then each
operator `A` has the expansion `n A = ∑ tr (S a A) T a`. -/
theorem _root_.Module.End.smul_eq_sum_trace_smul {α V : Type*} [Fintype α] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (le : finrank ℂ V ≤ n)
    (card : Fintype.card α = n * n) {S T : α → End ℂ V} (inverse : ∀ a, S a * T a = 1)
    (orthogonal : Pairwise fun a b => (S a * T b).trace ℂ V = 0) (A : End ℂ V) :
    (n : ℂ) • A = ∑ a, (S a * A).trace ℂ V • T a := by
  -- Let the space be nonzero. Traces give the coefficients of a combination of the `T b`, which are
  -- therefore independent.
  nontriviality V
  have coefficient (c : α → ℂ) (a) : (S a * ∑ b, c b • T b).trace ℂ V = finrank ℂ V * c a := by
    rw [Finset.mul_sum, map_sum, Fintype.sum_eq_single a fun b ne => by simp [orthogonal ne.symm]]
    simp [inverse, mul_comm]
  have independent : LinearIndependent ℂ T := Fintype.linearIndependent_iff.2 fun c zero a => by
    simpa [zero, finrank_pos.ne'] using coefficient c a
  -- There are `n²` of them, and the operators form a space of dimension `(dim V)²`.
  have dim : finrank ℂ V = n := le.antisymm <| Nat.mul_self_le_mul_self_iff.1 <| by
    simpa [card, finrank_linearMap] using independent.fintype_card_le_finrank
  obtain ⟨c, rfl⟩ : ∃ c : α → ℂ, ∑ b, c b • T b = A :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((independent.span_eq_top_of_card_eq_finrank'
      (by simp [finrank_linearMap, dim, card])).ge trivial)
  simp [coefficient, dim, Finset.smul_sum, mul_smul]

variable {τ}

/-- **Exchange formula.** Let `f` and `h` be theta functions of type `k E`, and `T_c` the twisted
translations by the `k`-torsion points `c`. For every point `y` we have
`k^g f(y) h = ∑_c (T_{-c} h)(y) T_c f`. -/
theorem smul_eq_sum_twistedTranslation [NeZero k] (hf : f ∈ τ.thetaSpace k) {h}
    (hh : h ∈ τ.thetaSpace k) (y) : (k ^ Fintype.card ι * f y) • h = ∑ c : ThetaChar ι k,
      twistedTranslation (k • -J ι ℤ) (-c.toReal) h y •
        twistedTranslation (k • -J ι ℤ) c.toReal f := by
  -- The points `p l = l / k` act on the space `V` by operators `T l`, with the inverses `T (-l)`.
  set V := τ.thetaSpace k
  set R := twistedTranslation (k • -J ι ℤ)
  have skew := (τ.isRiemannForm_neg_J.nsmul (NeZero.ne k)).transpose_eq
  let p : (ι ⊕ ι → ℤ) →+ (ι ⊕ ι → ℝ) := .mk' (fun l s => l s / k) (by simp [funext_iff, add_div])
  let T (l) : End ℂ V := (R (p l)).restrict fun _ hg => torsionTranslation_mem l hg (by simp)
  have inverse (l) : T (-l) * T l = 1 := LinearMap.ext fun _ => Subtype.ext <| by
    simpa only [← map_neg p] using! twistedTranslation_neg_twistedTranslation skew (p l)
  -- Conjugation by the operator of the row `t` of `-J` multiplies `T l` by `exp(2πi l_t / k)` and
  -- keeps its trace. So the trace is zero unless `k ∣ l`.
  have traceless (l t) (ne : (l t : ZMod k) ≠ 0) : (T l).trace ℂ V = 0 := by
    let r := -J ι ℤ t
    have form : bilinForm (k • -J ι ℤ) (p l) (p r) = l t / k := (bilinForm_div ..).trans <| by
      rw [← bilinForm_neg_J_row l t, bilinForm_apply, mul_div_mul_left _ _ (NeZero.ne _)]
      rfl
    have comm : T r * T l = ZMod.stdAddChar (l t : ZMod k) • (T l * T r) := by
      refine LinearMap.ext fun _ => Subtype.ext ((twistedTranslation_comm skew ..).trans ?_)
      rw [form, ZMod.stdAddChar_coe, mul_div_assoc, mul_comm]
      norm_cast
    have same : (T l).trace ℂ V = ZMod.stdAddChar (l t : ZMod k) * (T l).trace ℂ V := by
      simpa [← mul_assoc, inverse r, LinearMap.trace_mul_cycle ℂ _ (T l),
        mul_eq_one_comm.1 (inverse r)] using congr((T (-r) * $comm).trace ℂ V)
    exact eq_zero_of_mul_eq_self_left (by simpa using ZMod.injective_stdAddChar.ne ne) same.symm
  -- As `T (-c) T d` is a multiple of `T (d - c)`, the operators are orthogonal.
  let l (c : ThetaChar ι k) (s) : ℤ := (c s).val
  have orthogonal : Pairwise fun c d => (T (-l c) * T (l d)).trace ℂ V = 0 := fun c d ne => by
    obtain ⟨t, ne⟩ := Function.ne_iff.1 ne
    obtain ⟨κ, law⟩ : ∃ κ : ℂ, T (-l c) * T (l d) = κ • T (-l c + l d) :=
      ⟨_, LinearMap.ext fun _ => Subtype.ext <| by
        simpa only [← map_add p] using! twistedTranslation_twistedTranslation (p (-l c)) (p (l d))⟩
    rw [law, map_smul, traceless _ t (by simpa [l, neg_add_eq_zero]), smul_zero]
  -- Expand the operator `A g = g(y) h` of rank one, and apply it to `f`.
  let φ : V →ₗ[ℂ] ℂ := .proj y ∘ₗ V.subtype
  let A : End ℂ V := φ.smulRight ⟨h, hh⟩
  have trace (l) : (T l * A).trace ℂ V = R (p l) h y :=
    (LinearMap.trace_mul_comm ..).trans ((φ ∘ₗ T l).trace_smulRight _)
  have expansion : (k ^ Fintype.card ι : ℂ) • A = ∑ c, R (-p (l c)) h y • T (l c) := by
    simpa only [← map_neg p, ← trace, Nat.cast_pow] using End.smul_eq_sum_trace_smul
      τ.finrank_thetaSpace_le (by simp [pow_add]) (inverse <| l ·) orthogonal A
  simpa [A, mul_smul] using! congr(($expansion ⟨f, hf⟩).1)

/-- **The finite Heisenberg group acts irreducibly.** The twisted translates of one nonzero theta
function of type `k E` by the points `b / k` span a space that contains all of them. -/
theorem thetaSpace_le_span_torsionTranslation [NeZero k] (hf : f ∈ τ.thetaSpace k) (ne : f ≠ 0) :
    τ.thetaSpace k ≤ .span ℂ (.range (torsionTranslation k · (-J ι ℤ) f)) := fun h hh => by
  obtain ⟨y, value_ne : f y ≠ 0⟩ := Function.ne_iff.1 ne
  have factor_ne : (k : ℂ) ^ Fintype.card ι * f y ≠ 0 := by simp [value_ne, NeZero.ne]
  rw [← Submodule.smul_mem_iff _ factor_ne, smul_eq_sum_twistedTranslation hf hh]
  exact Submodule.sum_smul_mem _ _ fun c _ => Submodule.subset_span ⟨fun s => (c s).val, rfl⟩

variable [NeZero M] (even : Even M)
include even

/-- The theta functions of type `M² E`. -/
local notation "V" => τ.thetaSpace (M ^ 2)

/-- The twisted translation of type `M² E` by `b / M²`. -/
local notation "T(" b ")" => torsionTranslation (M ^ 2) b (-J ι ℤ)

/-- **The theta basis spans.** If `M > 0` is even, the unitary theta functions of level `M`,
evaluated at `M x`, span the theta functions of type `M² E`. -/
theorem span_thetaBasis : Submodule.span ℂ (Set.range fun c => (τ.thetaBasis M · c)) = V := by
  -- The translates of the member `0` span, and they are multiples of members.
  have mem := τ.thetaBasis_mem_thetaFunctions even
  refine (Submodule.span_le.2 (Set.range_subset_iff.2 mem)).antisymm <|
    (thetaSpace_le_span_torsionTranslation (mem 0) (τ.thetaBasis_ne_zero 0)).trans <|
      Submodule.span_le.2 <| Set.range_subset_iff.2 fun b => ?_
  obtain ⟨k, translate⟩ := τ.exists_torsionTranslation_thetaBasis_eq (M := M) b 0
  rw [translate]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- If `M > 0` is even, every theta function of type `M² E` is a linear combination of the theta
basis. -/
theorem exists_eq_sum_thetaBasis (hf : f ∈ V) :
    ∃ α : ThetaChar ι M → ℂ, ∀ x, f x = α ⬝ᵥ τ.thetaBasis M x := by
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((span_thetaBasis even).ge hf)
  exact ⟨α, by simp [dotProduct]⟩

/-- **A member of the theta basis is determined by its eigenvalues.** Let `M` be even. If the
twisted translations by `l / M`, for the rows `l` of `-J`, multiply a theta function `f` of type
`M² E` by the same factors as the member `c` of the theta basis, then `f` is a multiple of that
member. -/
theorem exists_eq_smul_thetaBasis (hf : f ∈ V) {c : ThetaChar ι M}
    (eigen : ∀ t, T(M • -J ι ℤ t) f = ZMod.stdAddChar (c t) • f) :
    ∃ κ : ℂ, f = κ • (τ.thetaBasis M · c) := by
  -- Each member `b` lies in its own joint eigenspace `W b`, and these are independent.
  let S (t) (a : ZMod M) := T(M • -J ι ℤ t).eigenspace (ZMod.stdAddChar a)
  let W (b : ThetaChar ι M) := ⨅ t, S t (b t)
  have independent : iSupIndep W :=
    .iInf S fun _ => (End.eigenspaces_iSupIndep _).comp ZMod.injective_stdAddChar
  have mem_iff {g b} : g ∈ W b ↔ ∀ t, T(M • -J ι ℤ t) g = ZMod.stdAddChar (b t) • g := by
    simp only [W, S, Submodule.mem_iInf, End.mem_eigenspace_iff]
  -- The lines of the members span `V`, so by the modular law `V ⊓ W c` is the line of `c`.
  have le (b) : ℂ ∙ (τ.thetaBasis M · b) ≤ W b :=
    (Submodule.span_singleton_le_iff_mem ..).2 (mem_iff.2 (τ.torsionTranslation_row_thetaBasis · b))
  have line : V ⊓ W c = ℂ ∙ (τ.thetaBasis M · c) := by
    rw [← span_thetaBasis even, Submodule.span_range_eq_iSup, iSup_split_single _ c,
      sup_inf_assoc_of_le _ (le c),
      ((independent c).mono_right (iSup₂_mono fun b _ => le b)).symm.eq_bot, sup_bot_eq]
  exact (Submodule.mem_span_singleton.1 (line.le ⟨hf, mem_iff.2 eigen⟩)).imp fun _ => .symm

end SiegelSpace

end




