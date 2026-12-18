import Lib.BDivisor.MaximumPrinciple
import Lib.BDivisor.Seshadri
import Lib.Complex.Plurisubharmonic.Semiconvex
import Lib.Analysis.Integral.Vitali
import Lib.Elimination.Variety.Noether
import Lib.Field.Automorphism.Complex

/-!
# A lower bound for the volume of a b-divisor by the curvature of a weight

This file bounds from below the volume of `D` plus a fixed divisor, by the curvature of a singular
metric on the divisor `D`. Let `k ⊆ ℂ` be countable and algebraically closed, and let `M` be an
étale model of a function field `K / k`: a finite étale cover of the complement of a hypersurface in
`n`-space, whose coordinates `ξ` have the divisor of poles `(ξ)`. A b-divisor `D` is a `ℚ`-divisor
on all models at once, and a weight on `D` is a function on the complex points of `M` that lies
below the potential of a metric on `D` (`IsWeightOn`).

Let a plurisubharmonic weight on `D` agree, on an open set with the image `B` in `ℂⁿ`, with a
function of the coordinates that is semiconvex on all of `ℂⁿ`. If it is a subsolution of
`det (∂∂̄ w) = c` on `B`, then `c |B| ≤ C vol (D + (ξ))`, where `C` depends only on `n`
(`IsWeightOn.measure_le_volume_div`). Indeed small ellipsoids of the Levi form have room for a
logarithmic pole, of an order `t` such that `C tⁿ / c` bounds their measure. If `D - t (ξ)` is big,
such a pole lowers the volume of `D` by at least `tⁿ` at a dense set of points (in the proof these
are *rational*, that is, points over `k`). By Vitali's theorem disjoint such sets cover almost all
of `B`. `Lib.BDivisor.CurvatureCriterion` derives a criterion for bigness.

Reference: a weak form of Boucksom, On the volume of a line bundle, 2002, Thm 1.2(i); for nef
classes compare Demailly, Păun, Numerical characterization of the Kähler cone of a compact Kähler
manifold, 2004, Thm 0.4.
-/

open MvPolynomial FunctionField CartierBDivisor ComplexPoint Filter Topology Set Metric
  MeasureTheory Module SeveralVariables Asymptotics
open scoped NNReal Real Pointwise

namespace EtaleModel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {D : CartierBDivisor k K}

theorem hasDimension {ξ : Fin n → K} (M : EtaleModel k ξ) : HasDimension k K n :=
  M.isTranscendenceBasis.hasDimension M.fg_field

variable [Algebra k ℂ] {ξ : Fin n → K} {M : EtaleModel k ξ} {x : M.Point}

/-! ### Poles at rational points -/

/-- A logarithmic pole `log |β|` at the complex point `x` of a point `χ` over `k` grows no faster
than the potential of a metric (`IsWeightOn`) on `E = min (0, [g])`, where `[g]` is the hyperplane
divisor of a nonzero family `g` of regular functions that vanish at `χ`. Think of `-E` as the
exceptional divisor of the blow-up of `x`. -/
theorem exists_isWeightOn_of_isLogPole [NeZero n] {β} (pole : M.etale.domain.IsLogPole β x)
    {χ : M.ring →ₐ[k] k} (hχ : (Algebra.ofId k ℂ).comp χ = x) :
    ∃ (α : Type) (_ : Fintype α) (g : α → M.ring), (g · : α → K) ≠ 0 ∧ (∀ b, χ (g b) = 0) ∧
      M.IsWeightOn (ENNReal.log ‖β ·‖ₑ) (0 ⊓ hyperplaneDivisor k (g · : α → K)) := by
  -- As `β` is bounded and has a zero at `x`, it is `O(‖g‖)` for a family `g` that vanishes only at
  -- `x`.
  obtain ⟨α, _, g, ne, vanishes, global⟩ := exists_family_vanishing_only_at hχ
  have small : β =O[⊤] (‖· ∘ g‖ ^ 1) :=
    global (by simpa using pole.isBigO) (pole.bounded.trans (.of_norm_le (by simp)))
  -- Thus `log |β|` is a weight on `0` and on the divisor of `g`, hence on their minimum.
  refine ⟨α, ‹_›, g, ne, vanishes, ?_⟩
  simpa using
    (isWeightOn_log_of_isBigO ne (t := 0) pole.bounded).inf (isWeightOn_log_of_isBigO ne small)

variable [IsAlgClosed k]

/-- If `k` is algebraically closed, a complex point `x` whose coordinates `M.etale.domain x` lie in
`k` is a point over `k`: all regular functions of the model `M` have values in `k` there. -/
theorem exists_ofId_comp_eq (hx : ∀ i, M.etale.domain x i ∈ range (algebraMap k ℂ)) :
    ∃ χ : M.ring →ₐ[k] k, (Algebra.ofId k ℂ).comp χ = x := by
  -- A derivation of `ℂ` over `k` kills the values of the coordinates, hence all values, as the
  -- coordinates are étale. So the values lie in `k`.
  algebraize [x.toRingHom]
  have killed (d : Derivation k ℂ ℂ) : d.compAlgebraMap M.ring = 0 :=
    M.etale.derivation_ext fun i ↦ by
      obtain ⟨c, hc⟩ := hx i
      exact (congrArg d hc).symm.trans (d.map_algebraMap c)
  have rational (a) : x a ∈ (⊥ : Subalgebra k ℂ) :=
    Derivation.mem_range_of_forall_apply_eq_zero fun d ↦ congr($(killed d) a)
  exact ⟨(Algebra.botEquiv k ℂ).toAlgHom.comp (x.codRestrict ⊥ rational),
    AlgHom.ext fun _ ↦ congrArg Subtype.val ((Algebra.botEquiv k ℂ).symm_apply_apply _)⟩

variable (M) in
/-- If `k` is algebraically closed, the points over `k` are dense among the complex points. -/
theorem denseRange_ofId_comp :
    DenseRange fun χ : M.ring →ₐ[k] k ↦ ((Algebra.ofId k ℂ).comp χ : M.Point) := by
  -- The points with coordinates in `k` are dense, as the coordinates define an open map.
  have coordinates :
      Dense {x : M.Point | M.etale.domain x ∈ univ.pi fun _ ↦ range (algebraMap k ℂ)} :=
    (dense_pi univ fun _ _ ↦ Complex.denseRange_algebraMap k).preimage M.etale.domain.isOpenMap
  exact coordinates.mono fun x hx ↦ exists_ofId_comp_eq (mem_univ_pi.1 hx)

/-! ### Volume and mass -/

variable [Countable k] [NeZero n] [HasDimension k K n] {w : M.Point → EReal}

variable (M) in
/-- **At a dense set of points a pole of order `t` lowers the volume by at least `tⁿ`**, where
`n > 0` is the dimension. Let `D - t (ξ)` be big, where `(ξ)` is the divisor of poles of the
coordinates of `M`. For a dense set of points `x`, each logarithmic pole at `x` (`IsLogPole`) grows
no faster than the potential of a metric on some `E` (`IsWeightOn`), and adding `t E` lowers the
volume of `D` by at least `tⁿ`. Think of `-E` as the exceptional divisor of the blow-up of `x`. -/
theorem dense_setOf_volume_add_pow_le {t : ℕ} (ht : 0 < t)
    (big : (D - t • poleDivisor k ξ).IsBig) :
    Dense {x : M.Point | ∀ β, M.etale.domain.IsLogPole β x → ∃ E,
      M.IsWeightOn (ENNReal.log ‖β ·‖ₑ) E ∧ (D + t • E).volume + t ^ n ≤ D.volume} := by
  -- The `t`-th powers of the coordinates cut out each point to order `t`. So a zero of order `t` at
  -- a point over `k` lowers the volume of `D` by `tⁿ` if certain functions `S` are regular there
  -- (`general`). Take the points over `k` of a model `N` above `M` on which they are regular.
  set H := poleDivisor k ξ
  have nonneg : 0 ≤ H := poleDivisor_nonneg
  obtain ⟨S, general⟩ := exists_finset_volume_add_pow_le big ht D
  obtain ⟨N, regular, ring_le⟩ := M.ring.exists_etaleModel M.isTranscendenceBasis S
  -- These points have a dense image in `M`.
  let ρ := restrict ring_le
  have dense : DenseRange ρ :=
    M.denseRange_genericPoint.mono (range_subset_iff.2 fun φ ↦ ⟨N.genericPoint φ, rfl⟩)
  refine (dense.comp N.denseRange_ofId_comp ρ.continuous).mono ?_
  -- Let `σ` be the Taylor expansion at such a point `χ`.
  rintro _ ⟨χ, rfl⟩ β pole
  obtain ⟨σ, coordinate, constant : ∀ a, (σ a).constantCoeff = χ a⟩ :=
    (RingHom.FormallyEtale.formallySmooth N.etale.formallyEtale).exists_taylor_expansion χ
  have X_mem {Γ} (le : H ≤ Γ) (j) : .X j ∈ σ.sectionGerms Γ := σ.X_mem_sectionGerms
    (nonneg.trans le) (sections_mono le (mem_sections_poleDivisor j)) (coordinate j)
  have X_pow_mem (j) : .X j ^ t ∈ σ.sectionGerms (t • H) :=
    σ.sectionGerms_pow_le H t (Submodule.pow_mem_pow _ (X_mem le_rfl j) t)
  have isolated : MvPowerSeries.IsIsolatedOrigin (σ.sectionGerms (t • H)) t :=
    ⟨σ.one_mem_sectionGerms (nsmul_nonneg nonneg t), X_mem (le_self_nsmul nonneg ht.ne'),
      fun j ↦ ⟨t, Ideal.subset_span ⟨X_pow_mem j, Ideal.pow_mem_pow (by simp) t⟩⟩⟩
  -- The pole is a weight on `min (0, G)`, for the divisor `G` of a family `g` that vanishes at `χ`.
  let ι : M.ring →ₐ[k] N.ring := Subalgebra.inclusion fun _ mem ↦ ring_le mem
  obtain ⟨α, _, g, ne, vanishes : ∀ b, χ (ι (g b)) = 0, weight⟩ :=
    exists_isWeightOn_of_isLogPole pole (χ := χ.comp ι) rfl
  set G := hyperplaneDivisor k (g · : α → K)
  -- The class `D + t min (0, G)` lies below both `D` and `D + t G`, so `general` applies.
  have below : D + t • (0 ⊓ G) ≤ D := add_le_of_nonpos_right (nsmul_nonpos inf_le_left t)
  have zero : D + t • (0 ⊓ G) ≤ D + t • G := by grw [inf_le_right]
  exact ⟨0 ⊓ G, weight,
    general σ regular isolated (ι ∘ g) ne (fun b ↦ (constant _).trans (vanishes b)) _ below zero⟩

/-- **Poles in disjoint sets add up.** Let `w` be a plurisubharmonic weight on `D`. In finitely many
disjoint sets `U i` let `w` have room for a pole of order `t i` (`HasRoomForPole`), where
`0 < t i < l`. Then `∑ (t i)ⁿ` is at most the volume of `D + l (ξ)`, where `(ξ)` is the divisor of
poles of the coordinates. -/
theorem IsWeightOn.sum_pow_le_volume (h : M.IsWeightOn w D) (hw : M.etale.domain.Plurisubharmonic w)
    {ι : Type*} {I : Finset ι} {U : ι → Set M.Point} (disjoint : (I : Set ι).PairwiseDisjoint U)
    {l : ℕ} {t : ι → ℕ}
    (room : ∀ i ∈ I, t i ∈ Ioo 0 l ∧ M.etale.domain.HasRoomForPole w (t i) (U i)) :
    ∑ i ∈ I, (t i : ℝ) ^ n ≤ (D + l • poleDivisor k ξ).volume := by
  set H := poleDivisor k ξ
  have H_big : H.IsBig := isBig_poleDivisor M.isTranscendenceBasis.isAlgebraic
  induction I using Finset.cons_induction generalizing w D with
  | empty => simpa using volume_nonneg _
  | cons i I new ih =>
    rw [Finset.forall_mem_cons] at room
    obtain ⟨⟨⟨pos, lt⟩, x₀, -, near⟩, others⟩ := room
    -- The weight is finite at a generic point, so `D` is nonnegative on curves, and
    -- `D + l H - t i H = D + (l - t i) H` is big.
    obtain ⟨φ, finite : w (M.genericPoint φ) ≠ ⊥, -⟩ := M.denseRange_genericPoint.mem_nhds near
    have big : (D + l • H - t i • H).IsBig := by
      rw [sub_eq_add_neg, add_assoc, ← sub_nsmul _ lt.le]
      exact (h.isNonnegOnMovableCurves hw finite).add_isBig (H_big.nsmul (Nat.sub_pos_of_lt lt))
    -- Add a pole `log |β|`, with support in `U i`, at a general point near `x₀`. It is a weight on
    -- some `E`, and adding `t i E` lowers the volume.
    obtain ⟨x, general, -, β, pole, support : mulTSupport β ⊆ U i, psh⟩ :=
      (M.dense_setOf_volume_add_pow_le pos big).inter_nhds_nonempty near
    obtain ⟨E, weight, drop⟩ : ∃ E, M.IsWeightOn (ENNReal.log ‖β ·‖ₑ) E ∧
        (D + l • H + t i • E).volume + t i ^ n ≤ (D + l • H).volume := general β pole
    -- Go on with `w' = w + t i log |β|`, which is `w` near the other sets.
    set w' := fun z ↦ w z + t i * ENNReal.log ‖β z‖ₑ
    obtain ⟨apart, off⟩ := (pairwiseDisjoint_insert_of_notMem new).1 (by simpa using disjoint)
    have same (j) (hj : j ∈ I) (z) (hz : z ∈ U j) : w =ᶠ[𝓝 z] w' :=
      RiemannDomain.eventuallyEq_add_log (notMem_subset support ((off j hj).notMem_of_mem_right hz))
    have rest : ∑ j ∈ I, (t j : ℝ) ^ n ≤ (D + t i • E + l • H).volume :=
      ih (h.add (weight.nsmul _)) psh apart fun j hj ↦
        ⟨(others j hj).1, (others j hj).2.congr psh (same j hj)⟩
    grw [I.sum_cons, rest, add_comm, add_right_comm D, drop]

/-- **Poles of fractional order.** Let `w` be a plurisubharmonic weight on `D` (`IsWeightOn`). In
finitely many disjoint sets `U i` let `m i * w` have room for a pole of order `1`
(`HasRoomForPole`), so that `w` takes poles of the orders `1 / m i < 1`. Then `∑ (1 / m i)ⁿ` is at
most the volume of `D + (ξ)`, where `(ξ)` is the divisor of poles of the coordinates. -/
theorem IsWeightOn.sum_inv_pow_le_volume (h : M.IsWeightOn w D)
    (hw : M.etale.domain.Plurisubharmonic w)
    {ι : Type*} {I : Finset ι} {U : ι → Set M.Point} (disjoint : (I : Set ι).PairwiseDisjoint U)
    {m : ι → ℕ} (room : ∀ i ∈ I, 1 < m i ∧ M.etale.domain.HasRoomForPole (m i * w ·) 1 (U i)) :
    ∑ i ∈ I, (m i : ℝ)⁻¹ ^ n ≤ (D + poleDivisor k ξ).volume := by
  -- Let `l = t i * m i` be a common multiple. Then `l w` has room for poles of orders `t i`.
  choose lt room using room
  let l := ∏ i ∈ I, m i
  have hl : 0 < l := I.prod_pos fun i hi ↦ one_pos.trans (lt i hi)
  choose! t (l_eq : ∀ i ∈ I, l = t i * m i) using
    fun i (hi : i ∈ I) ↦ exists_eq_mul_left_of_dvd (I.dvd_prod_of_mem m hi)
  have ht (i) (hi : i ∈ I) : 0 < t i := Nat.pos_of_mul_pos_right (hl.trans_eq (l_eq i hi))
  have orders (i) (hi : i ∈ I) :
      t i ∈ Ioo 0 l ∧ M.etale.domain.HasRoomForPole (l * w ·) (t i) (U i) := by
    rw [l_eq i hi]
    exact ⟨⟨ht i hi, lt_mul_of_one_lt_right (ht i hi) (lt i hi)⟩,
      by simpa [mul_assoc] using (room i hi).nsmul (t i)⟩
  have poles := (h.nsmul l).sum_pow_le_volume (hw.const_mul l.cast_nonneg) disjoint orders
  -- The volume is homogeneous.
  rw [← smul_add, volume_nsmul, ← div_le_iff₀' (by positivity), Finset.sum_div] at poles
  convert poles using 2 with i hi
  simp [l_eq i hi, ← div_pow, div_mul_cancel_left₀, (ht i hi).ne']

/-- **The volume of `D + (ξ)` bounds `c |B|` if `det (∂∂̄ w) ≥ c` on `B`, up to a constant.** Let
the plurisubharmonic function `w` grow no faster than the potential of a metric on `D`. On an open
set `O` with the image `B ⊆ ℂⁿ` let `w` agree with a function `V` of the coordinates that is
semiconvex on all of `ℂⁿ` and a subsolution of `det (∂∂̄ V) = c` on `B`
(`IsSemiconvexSubsolutionOn`). Then `c |B|`, a lower bound for the Monge–Ampère mass of
`w`, is at most the volume of `D + (ξ)`, up to a factor that depends on `n` only. Here `(ξ)` is the
divisor of poles of the coordinates. -/
theorem IsWeightOn.measure_le_volume_div (h : M.IsWeightOn w D)
    (hw : M.etale.domain.Plurisubharmonic w) {O} (hO : IsOpen O) {c : ℝ} (hc : 0 < c)
    (subsolution : M.etale.domain.IsSemiconvexSubsolutionOn w c O) :
    volume (M.etale.domain '' O) ≤ volume (closedBall (0 : Fin n → ℂ) 4) *
      .ofReal ((D + poleDivisor k ξ).volume / c) := by
  -- At almost every `z` the multiples `j² w` have room for a pole over `z + F z / j`, for a compact
  -- neighbourhood `F z` of `0` of measure at most `C / c` and all large `j`.
  set B := M.etale.domain '' O
  set C := volume (closedBall (0 : Fin n → ℂ) 4)
  let Room (z : Fin n → ℂ) (F : Set (Fin n → ℂ)) (j : ℕ) := M.etale.domain.HasRoomForPole
    ((j ^ 2 : ℕ) * w ·) 1 (M.etale.domain ⁻¹' (z +ᵥ (j : ℝ)⁻¹ • F))
  obtain ⟨S, hS, exists_F⟩ : ∃ S ∈ ae MeasureTheory.volume, ∀ z ∈ S, z ∈ B →
      ∃ F ∈ 𝓝 0, IsCompact F ∧
      MeasureTheory.volume F ≤ C * .ofReal c⁻¹ ∧ ∀ᶠ j in atTop, Room z F j :=
    (hw.ae_exists_hasRoomForPole hO hc subsolution).exists_mem
  choose! F near compact small large using fun z (hz : z ∈ S ∩ B) ↦ exists_F z hz.1 hz.2
  -- By Vitali's theorem it suffices to bound the measure of finitely many disjoint such sets, with
  -- `j > 1`. They are indexed by the pairs `i = (z, j)` in `I`.
  rw [← Measure.measure_inter_eq_of_ae hS]
  refine Vitali.measure_le_of_forall_sum_le volume compact near
    (fun z hz ↦ (eventually_gt_atTop 1).and (large z hz)) fun I hI disjoint ↦ ?_
  choose mem lt room using hI
  -- The poles over them have the orders `t i = 1 / j²`, and the measures are at most
  -- `C (t i)ⁿ / c`.
  let t (i : (Fin n → ℂ) × ℕ) := ((i.2 ^ 2 : ℕ) : ℝ)⁻¹
  have poles : ∑ i ∈ I, t i ^ n ≤ (D + poleDivisor k ξ).volume :=
    h.sum_inv_pow_le_volume hw (fun _ hi _ hj ne ↦ (disjoint hi hj ne).preimage _)
      fun i hi ↦ ⟨Nat.one_lt_pow two_ne_zero (lt i hi), room i hi⟩
  calc ∑ i ∈ I, .ofReal ((i.2 : ℝ)⁻¹ ^ finrank ℝ (Fin n → ℂ)) * volume (F i.1)
    _ ≤ ∑ i ∈ I, C * .ofReal (t i ^ n / c) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        grw [small _ (mem i hi), mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
        simp [t, finrank_pi_fintype, pow_mul', div_eq_mul_inv]
    _ = C * .ofReal ((∑ i ∈ I, t i ^ n) / c) := by
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Finset.mul_sum]
    _ ≤ _ := by grw [poles]

end EtaleModel

