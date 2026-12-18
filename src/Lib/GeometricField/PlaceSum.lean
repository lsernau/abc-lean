import Lib.Analysis.TensorPowerTrick
import Lib.CommAlg.SubringNhds
import Lib.Valuation.AbsoluteValue.Degree
import Lib.Valuation.LinearAlgebra.MaxValue
import Lib.Curve.Divisor.RiemannRoch
import Lib.GeometricField.Place

/-!
# Degrees over the algebraic closure of `k(t)`

This file computes degrees of functions of the places of `Ω`, the algebraic closure of `k(t)`, for
an algebraically closed field `k`. The places `v` are absolute values of `Ω` (`Place`), the divisor
at infinity is `log⁺ |t|` (`places`), and a function `φ` has degree at most `a` if for each `b > a`
some `c ≠ 0` has `φ ≤ log |c| + b log⁺ |t|` (`PlaceSystem.DegreeLE`). The product formula holds,
since a principal divisor has degree zero. Each positive power of a place is a place (`Place.rpow`).

A *level* is a finite extension `N` of `k(t)` in `Ω`. By Riemann's inequality the local height
(`Place.localHeight`) of a real divisor `D` on `N` has the degree `deg D / [N : k(t)]`
(`Level.hasDegree`). By compactness of the space of valuation rings, a function that is Zariski
locally of the form `log |c|` is such a local height, and so has a degree
(`exists_hasDegree_log_of_near`). Degrees of adelic vector spaces (`Lib.GeometricField.Degree`)
and the canonical class inequality (`New.Curves.CanonicalClass`) are expressed in these terms.
-/

open IntermediateField Module Filter Real

noncomputable section

/-! ### Real divisors on a curve -/

/-- An additive map of the coefficients commutes with taking the degree. -/
theorem Finsupp.degree_mapRange {σ M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N)
    (D : σ →₀ M) : (D.mapRange f f.map_zero).degree = f D.degree :=
  (sum_mapRange_index (h := fun _ x ↦ x) fun _ ↦ rfl).trans (map_sum ..).symm

theorem Finsupp.degree_smul {σ : Type*} (c : ℝ) (D : σ →₀ ℝ) : (c • D).degree = c * D.degree :=
  D.degree_mapRange (.mulLeft c)

/-- A divisor has the same degree when it is read as a real divisor. -/
theorem Curve.Divisor.degree_mapRange_intCast {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [IsFunctionField k K] (D : Divisor k K) :
    (D.mapRange (↑) Int.cast_zero : _ →₀ ℝ).degree = D.deg :=
  D.deg_eq_degree ▸ D.degree_mapRange (Int.castAddHom ℝ)

/-- Let the real divisors `B j` have a sum of positive degree. Then for large `m` there are divisors
`D j ≤ m B j` whose degrees have a sum above any given bound `C`. -/
theorem Curve.eventually_exists_divisor_le_mul {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [IsFunctionField k K] [Fintype ι] {B : ι → Place k K →₀ ℝ}
    (pos : 0 < ∑ j, (B j).degree) (C : ℤ) : ∀ᶠ m : ℕ in atTop,
      ∃ D : ι → Divisor k K, C < ∑ j, (D j).deg ∧ ∀ j P, D j P ≤ m * B j P := by
  -- Round down. This lowers the degree of `m B j` by at most the number of points of `B j`.
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_gt_atTop
    (C + ∑ j, (B j).support.card)] with m large
  let D (j) : Divisor k K := (B j).mapRange (fun r : ℝ ↦ ⌊m * r⌋) (by simp)
  refine ⟨D, ?_, fun j P ↦ Int.floor_le _⟩
  have deg_eq (j) : (D j).deg = ∑ P ∈ (B j).support, ⌊m * B j P⌋ :=
    (D j).deg_eq_degree.trans (Finsupp.sum_mapRange_index (h := fun _ n ↦ n) fun _ ↦ rfl)
  rify [deg_eq]
  calc (C : ℝ) < ∑ j, ∑ P ∈ (B j).support, (m * B j P - 1) := by
        simpa [Finsupp.degree_apply, Finset.mul_sum, lt_sub_iff_add_lt] using large
    _ ≤ ∑ j, ∑ P ∈ (B j).support, (⌊m * B j P⌋ : ℝ) := by grw [Int.sub_one_lt_floor]

/-! ### The system of places -/

namespace GeometricField

variable {k : Type} [Field k]

variable (k) in
/-- The places of `Ω / k`, with the poles of `t` as the divisor at infinity. Its size at `v` is the
local height `log⁺ |t|_v`, which is positive only at the poles of `t`. -/
abbrev places : PlaceSystem (Ω k) (Place k) where
  IsPlace _ := True
  abs := Place.abs
  infinity v := log⁺ (v.abs (gen k))
  infinity_nonneg _ := posLog_nonneg

/-- The `c`-th power of a place, for `c > 0`. It has the same valuation ring. -/
def Place.rpow (v : Place k) {c : ℝ} (hc : 0 < c) : Place k where
  valuation := v.valuation.rpow hc
  isTrivialOn := (v.valuation.isEquiv_rpow hc).isTrivialOn v.isTrivialOn
  nontrivial := Valuation.isNontrivial_of_isEquiv (v.valuation.isEquiv_rpow hc) v.nontrivial

theorem Place.log_abs_rpow (v : Place k) {c : ℝ} (hc : 0 < c) (a : Ω k) :
    log ((v.rpow hc).abs a) = c * log (v.abs a) := by
  change log (v.abs a ^ c) = _
  by_cases ha : a = 0 <;> simp [ha, hc.ne', log_rpow]

/-- If a function `ψ` of the places has degree at least `q` (`PlaceSystem.DegreeGE`), then so has
some `φ` with `c * φ v ≤ ψ (v ^ c)` for all places `v` and all `c > 0`. This turns a bound for `ψ`
at any power of `v` into a bound for `φ` at `v`. -/
theorem exists_degreeGE_mul_le {ψ : Place k → ℝ} {q : ℝ} (hψ : (places k).DegreeGE ψ q) :
    ∃ φ, (places k).DegreeGE φ q ∧ ∀ v {c} (hc : 0 < c), c * φ v ≤ ψ (v.rpow hc) := by
  -- Take the infimum of the `ψ (v ^ c) / c`. A function `-log |a| - b log⁺ |t|` below `ψ` lies
  -- below it, being homogeneous.
  let f (v : Place k) (c : Set.Ioi (0 : ℝ)) := ψ (v.rpow c.2) / c
  have lower {b} (lt : -q < b) :
      ∃ a ≠ 0, ∀ v c, -(log (v.abs a) + b * (places k).infinity v) ≤ f v c := by
    obtain ⟨a, ne, le : ∀ w, _ → -ψ w ≤ log (w.abs a) + b * (places k).infinity w⟩ := hψ b lt
    refine ⟨a, ne, fun v ⟨c, (pos : 0 < c)⟩ ↦ (le_div_iff₀' pos).2 ?_⟩
    have infinity : (places k).infinity (v.rpow pos) = c * (places k).infinity v := by
      simp [posLog_def, v.log_abs_rpow, mul_max_of_nonneg, pos.le]
    linear_combination le (v.rpow pos) trivial + v.log_abs_rpow pos a + b * infinity
  refine ⟨fun v ↦ ⨅ c, f v c, fun b lt ↦ ?_, fun v c pos ↦ ?_⟩
  · obtain ⟨a, ne, le⟩ := lower lt
    exact ⟨a, ne, fun v _ ↦ neg_le.1 (le_ciInf (le v))⟩
  · obtain ⟨a, -, le⟩ := lower (lt_add_one _)
    exact (le_div_iff₀' pos).1 (ciInf_le ⟨_, Set.forall_mem_range.2 (le v)⟩ ⟨c, pos⟩)

variable [IsAlgClosed k]

/-! ### Divisors on a level -/

open Set in
/-- A finite subset `S` of `Ω` lies in a finite extension `N` of `k(t)`, and has finitely many zeros
and poles `Z` on the curve of `N`. At the places that are not above `Z` its nonzero members have
absolute value one. -/
theorem exists_level_forall_log_abs_eq_zero {S : Set (Ω k)} (hS : S.Finite) :
    ∃ (N : Level k) (Z : Finset (Curve.Place k N.1)), (∀ a ∈ S, a ∈ N.1) ∧
      ∀ v : Place k, v.under N ∉ Z → ∀ a ∈ S, log (v.abs a) = 0 := by
  obtain ⟨N, subset : ∀ a ∈ S, a ∈ N.1⟩ := exists_level_forall_mem hS
  lift S to Set N.1 using subset
  have finite := (hS.of_finite_image injOn_subtype_val).biUnion fun a _ ↦
    Curve.finite_support_ord k a
  refine ⟨N, finite.toFinset, forall_mem_image.2 fun a _ ↦ a.2,
    fun v off ↦ forall_mem_image.2 fun a ha ↦ ?_⟩
  have units : ∀ a ∈ S, (v.under N).ord a = 0 := by simpa using off
  simp [v.log_abs_eq_neg_ord_mul_valueGroupGenerator, units a ha]

/-- The *local height* at a place `v` of a real divisor `D` on the curve of a level `N`: the
coefficient of `D` at the point below `v`, times `-log` of the size of a uniformiser there. For the
divisor of a function `a` it is `-log |a|_v`. -/
def Place.localHeight (v : Place k) (N : Level k) : (Curve.Place k N.1 →₀ ℝ) →ₗ[ℝ] ℝ :=
  .mulRight ℝ (v.valueGroupGenerator N) ∘ₗ Finsupp.lapply (v.under N)

/-- If `a` has a pole of order at most `n ≤ D P` at the point `P` below `v`, then `log |a|_v` is at
most the local height of `D`. -/
theorem Place.abs_le_exp_localHeight (v : Place k) {N : Level k} {a : N.1} {n : ℤ}
    (pole : (v.under N).1 a ≤ .exp n) (D : Curve.Place k N.1 →₀ ℝ) (le : n ≤ D (v.under N)) :
    v.abs a ≤ exp (v.localHeight N D) := by
  obtain rfl | ne := eq_or_ne a 0
  · simp [exp_nonneg]
  have pos := v.valueGroupGenerator_pos N
  refine le_exp_of_log_le (show _ ≤ D (v.under N) * v.valueGroupGenerator N from ?_)
  grw [v.log_abs_eq_neg_ord_mul_valueGroupGenerator, ← le,
    ← ((v.under N).valuation_le_exp_iff ne).1 pole]
  simp

/-- For `a` in a level, `log⁺ |a|_v` is the local height of the divisor of poles of `a`. -/
theorem Place.localHeight_poles (v : Place k) (N : Level k) (a : N.1) :
    v.localHeight N ((Curve.poles k a).mapRange (↑) Int.cast_zero) = log⁺ (v.abs a) := by
  simp [localHeight, posLog_def, log_abs_eq_neg_ord_mul_valueGroupGenerator, Curve.poles_apply,
    max_mul_of_nonneg _ _ (v.valueGroupGenerator_pos N).le, max_comm]

/-- The divisor of poles of `t` on the curve of a level `N`, as a real divisor. Its degree is
`[N : k(t)]` (`Curve.deg_poles_eq_finrank`). -/
def Level.infinity (N : Level k) : Curve.Place k N.1 →₀ ℝ :=
  (Curve.poles k (gen k N.1)).mapRange (↑) Int.cast_zero

theorem Place.localHeight_infinity (v : Place k) (N : Level k) :
    v.localHeight N N.infinity = (places k).infinity v :=
  v.localHeight_poles N _

theorem Level.degree_infinity_pos (N : Level k) : 0 < N.infinity.degree := by
  rw [infinity, Curve.Divisor.degree_mapRange_intCast]
  exact mod_cast Curve.deg_poles_pos transcendental_gen

/-- The **product formula**, for `k` algebraically closed: if `0 ≤ log |c| + b log⁺ |t|` at all
places, then `b ≥ 0`. -/
instance : (places k).HasProductFormula where
  nonneg {a} zero := le_of_forall_gt_imp_ge_of_dense fun b lt ↦ by
    -- On a level `N` the divisor `C` of `c` has degree zero, and `D = b (t)_∞ - C` is effective.
    obtain ⟨c, -, le⟩ := zero b lt
    obtain ⟨N, c, rfl⟩ := exists_level_coe_eq c
    let C : _ →₀ ℝ := (Curve.div k c).mapRange (↑) Int.cast_zero
    have principal : C.degree = 0 := by
      simp [C, Curve.Divisor.degree_mapRange_intCast, Curve.deg_div]
    let D := b • N.infinity - C
    have height (v : Place k) : 0 ≤ v.localHeight N D := by
      rw [map_sub, map_smul, v.localHeight_infinity]
      simpa [C, Place.localHeight, v.log_abs_eq_neg_ord_mul_valueGroupGenerator] using le v trivial
    have effective : ∀ P, 0 ≤ D P := (Place.under_surjective N).forall.2 fun v ↦
      nonneg_of_mul_nonneg_left (height v) (v.valueGroupGenerator_pos N)
    have degree : 0 ≤ D.degree := Finset.sum_nonneg fun P _ ↦ effective P
    simpa [D, Finsupp.degree_smul, principal, N.degree_infinity_pos] using degree

/-- For `k` algebraically closed, the local height of a real divisor `D` on the curve of a finite
extension `N` of `k(t)` has the degree `deg D / [N : k(t)]`. -/
theorem Level.hasDegree (N : Level k) (D : Curve.Place k N.1 →₀ ℝ) :
    (places k).HasDegree (·.localHeight N D) (D.degree / N.infinity.degree) := by
  -- It suffices to prove the upper bound, for `D` and `-D`. If `b` exceeds it, then
  -- `B = b (t)_∞ - D` has positive degree.
  suffices upper : ∀ D, (places k).DegreeLE (·.localHeight N D) (D.degree / N.infinity.degree) from
    ⟨upper D, by simpa [neg_div] using upper (-D)⟩
  refine fun D ↦ .of_forall_exists_log_le_mul fun b lt ↦ ?_
  let B := b • N.infinity - D
  have pos : 0 < B.degree := by
    simpa [B, Finsupp.degree_smul, div_lt_iff₀ N.degree_infinity_pos] using lt
  -- A large multiple `n B` lies above a divisor `E ()` whose degree exceeds the genus. By Riemann's
  -- inequality it has a section `f`.
  have large := Curve.eventually_exists_divisor_le_mul (B := fun _ : Unit ↦ B) (by simpa)
    (Curve.genus k N.1)
  obtain ⟨n, n_pos, E, genus_lt, E_le⟩ := ((eventually_gt_atTop 0).and large).exists
  obtain ⟨f, mem, ne⟩ := (E ()).exists_mem_sections_ne_zero (by simpa using genus_lt.le)
  refine ⟨n, n_pos, f, fun v _ ↦ (log_le_iff_le_exp (v.abs.pos (by simpa))).2 ?_⟩
  simpa [B, v.localHeight_infinity] using v.abs_le_exp_localHeight (mem _) ((n : ℝ) • B) (E_le () _)

/-- Let a function `f (c P)` on a level be chosen for each point `P`, from a finite set. The orders
of the poles of these functions at their points form a divisor, with the local height
`log |f (c P)|`. -/
theorem Level.exists_localHeight_eq_log (N : Level k) {α : Type*} {c : Curve.Place k N.1 → α}
    (finite : (Set.range c).Finite) (f : α → N.1) :
    ∃ D, ∀ v : Place k, v.localHeight N D = log (v.abs (f (c (v.under N)))) := by
  -- These orders vanish off the zeros and poles of the finitely many functions.
  let d (P : Curve.Place k N.1) : ℝ := -P.ord (f (c P))
  have support : d.support ⊆ ⋃ a ∈ Set.range c, Function.support (·.ord (f a)) :=
    fun P ne ↦ Set.mem_biUnion ⟨P, rfl⟩ (by simpa [d] using ne)
  have finite_support : d.support.Finite :=
    (finite.biUnion fun a _ ↦ Curve.finite_support_ord k (f a)).subset support
  refine ⟨.ofSupportFinite d finite_support, fun v ↦ ?_⟩
  rw [v.log_abs_eq_neg_ord_mul_valueGroupGenerator, ← neg_mul]
  rfl

/-- The height of `a ∈ Ω`: the degree of `log⁺ |a|`, that is, the number of poles of `a` on a level
`N`, counted with multiplicity, divided by `[N : k(t)]`. -/
def height (a : Ω k) : ℝ := (places k).degree fun v ↦ log⁺ (v.abs a)

theorem hasDegree_height (a : Ω k) :
    (places k).HasDegree (fun v ↦ log⁺ (v.abs a)) (height a) := by
  obtain ⟨N, a, rfl⟩ := exists_level_coe_eq a
  have poles := N.hasDegree ((Curve.poles k a).mapRange (↑) Int.cast_zero)
  simp only [Place.localHeight_poles] at poles
  rwa [height, poles.degree_eq]

/-! ### Local properties -/

/-- The filter of Zariski neighbourhoods of `v`. A property holds *near* `v` if, for some finitely
many elements of the valuation ring of `v`, it holds at all places at which these are integral. -/
def Place.near (v : Place k) : Filter (Place k) :=
  v.ring.toSubring.zariskiNhds.comap (·.ring.toSubring)

omit [IsAlgClosed k] in
/-- An inequality `|a| ≤ |b|` that holds at `v` holds near `v`. -/
theorem Place.eventually_abs_le {v : Place k} {a b : Ω k} (le : v.abs a ≤ v.abs b) :
    ∀ᶠ w in v.near, w.abs a ≤ w.abs b := by
  obtain ⟨c, hc : c ∈ v.ring.toSubring, eq⟩ := v.valuation.le_iff_exists_mul_eq.1 le
  exact ((Subring.eventually_mem hc).comap _).mono
    fun w hw ↦ w.valuation.le_iff_exists_mul_eq.2 ⟨c, hw, eq⟩

omit [IsAlgClosed k] in
/-- A property that holds near `v` holds at `v`. -/
theorem Place.of_near {v : Place k} {q : Place k → Prop} (h : ∀ᶠ w in v.near, q w) : q v :=
  Subring.of_eventually_zariskiNhds (eventually_comap.1 h) v rfl

/-- **Compactness.** Let `k` be algebraically closed. For each place `v` let some vector `z` satisfy
`q z w` at all places `w` of a Zariski neighbourhood of `v`. Then there are a finite extension `N`
of `k(t)` and, for each point `P` of its curve, a vector `c P` over `N` that satisfies `q` at all
places above `P`. The `c P` take only finitely many values. -/
theorem exists_forall_under_of_eventually_near {I : Type*} [Finite I]
    {q : (I → Ω k) → Place k → Prop}
    (h : ∀ v : Place k, ∃ z, ∀ᶠ w in v.near, q z w) :
    ∃ (N : Level k) (c : Curve.Place k N.1 → I → N.1), (Set.range c).Finite ∧
      ∀ v : Place k, q (c (v.under N) ·) v := by
  -- Let `q (z v)` hold wherever the finite set `R v` is integral. Finitely many of these
  -- neighbourhoods, with `v ∈ J`, cover all places.
  choose z near using h
  choose R subset serves using
    fun v ↦ Subring.exists_finset_of_eventually_zariskiNhds (eventually_comap.1 (near v))
  obtain ⟨J, cover⟩ : ∃ J : Finset (Place k), ∀ O : ValuationSubring (Ω k),
      O.IsOver k → ∃ v ∈ J, ↑(R v) ⊆ (O : Set (Ω k)) :=
    ValuationSubring.exists_finite_subcover_of_forall_subset
      (ValuationSubring.isClosed_setOf_forall_mem _) (by simp)
      fun O constants ↦ (Place.exists_ring_le constants).imp fun v ↦ (subset v).trans
  -- If `N` contains these `R v`, then the point below a place tells which of them are integral.
  obtain ⟨N, inside, entries⟩ :
      ∃ N : Level k, (∀ v ∈ J, ∀ y ∈ R v, y ∈ N.1) ∧ ∀ v ∈ J, ∀ a, z v a ∈ N.1 :=
    (exists_level_forall_mem (J.finite_toSet.biUnion fun v _ ↦
      (R v).finite_toSet.union (Set.finite_range (z v)))).imp fun N mem ↦ by aesop
  have above (P) : ∃ v : J, ∀ w : Place k, w.under N = P → q (z v) w := by
    obtain ⟨u, rfl⟩ := Place.under_surjective N P
    obtain ⟨v, hv, integral⟩ := cover u.ring u.abs_algebraMap_le_one
    refine ⟨⟨v, hv⟩, fun w same ↦ serves v w.ring.toSubring (fun y hy ↦ ?_) w rfl⟩
    lift y to N.1 using inside v hv y hy
    show w.abs y ≤ 1
    rw [w.abs_le_one_iff, same, ← u.abs_le_one_iff]
    exact integral hy
  choose centre above using above
  let c (v : J) (a) : N.1 := ⟨z v a, entries v v.2 a⟩
  exact ⟨N, c ∘ centre, (Set.finite_range c).subset (Set.range_comp_subset_range ..),
    fun w ↦ above _ w rfl⟩

/-- If near each place `f` has the form `w ↦ |c|_w` for some `c ∈ Ω`, then `log f` has a degree. -/
theorem exists_hasDegree_log_of_near {f : Place k → ℝ}
    (h : ∀ v : Place k, ∃ c, ∀ᶠ w in v.near, f w = w.abs c) :
    ∃ a, (places k).HasDegree (fun v ↦ log (f v)) a := by
  have near (v : Place k) : ∃ z : Unit → Ω k, ∀ᶠ w in v.near, f w = w.abs (z ()) :=
    (h v).elim fun c eq ↦ ⟨fun _ ↦ c, eq⟩
  obtain ⟨N, c, finite, eq⟩ := exists_forall_under_of_eventually_near near
  obtain ⟨D, height⟩ := N.exists_localHeight_eq_log finite (· ())
  exact ⟨_, by simpa only [eq, height] using N.hasDegree D⟩

end GeometricField
