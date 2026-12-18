import Lib.Scheme.ProjectiveClosure
import Lib.Scheme.SmoothProper.TopForm

/-!
# The projective line as a smooth proper variety

This file works out the notions of `Definitions.Variety.SmoothProper` (variety, point, divisor) for
the projective line over a field `k` of characteristic zero. It is a `SmoothProperVariety`
covered by two affine charts with the rings `k[t]` and `k[1/t]` (`LineCharts`, `exists_lineCharts`).
The divisor `-2 ∞` is canonical, `0 + 1 + ∞` has normal crossings, and `∞` is big. The points off
`0 + 1 + ∞` with values in a field correspond to its elements other than `0` and `1`
(`LineCharts.bijOn_value`). The results are used in `Theorems.Sanity`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing Module Polynomial
open SmoothProperVariety hiding X
open FunctionField (partials topWedge)
open scoped IntermediateField

noncomputable section

namespace Theorems.Bridge

/-! ### Normal crossings in local coordinates -/

/-- In a Noetherian local ring, an element outside the square of the maximal ideal has normal
crossings: it is a unit or a single parameter. -/
theorem hasNormalCrossings_of_notMem_sq {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {h : A} (notMem : h ∉ maximalIdeal A ^ 2) : HasNormalCrossings h := by
  refine ⟨A, _, ‹_›, ‹_›, .id A, inferInstance, inferInstance, Ideal.map_id _, ?_⟩
  let B := AdicCompletion (maximalIdeal A) A
  by_cases unit : IsUnit h
  · exact ⟨0, ![], by simp [IsPartOfParameters],
      by simpa using associated_one_iff_isUnit.2 (unit.map (algebraMap A B))⟩
  refine ⟨1, ![algebraMap A B h], ⟨fun _ ↦ ?_, fun c mem i ↦ ?_⟩, by simp [B]⟩
  · simpa [AdicCompletion.maximalIdeal_eq_map] using
      Ideal.mem_map_of_mem (algebraMap A B) ((mem_maximalIdeal h).2 unit)
  -- The completion is faithfully flat, so `h` stays outside the square of the maximal ideal.
  have : FaithfullyFlat A B := .of_flat_of_isLocalHom
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine fun c_unit ↦ notMem ?_
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (maximalIdeal A ^ 2), Ideal.map_pow,
    ← AdicCompletion.maximalIdeal_eq_map]
  simpa [Ideal.unit_mul_mem_iff_mem _ c_unit] using mem

variable {k : Type} [Field k] {V : SmoothProperVariety k} {x : V.X} {f t : V.K}

/-- For an étale coordinate `z i` at `x`, the function `± z i (1 - z i)` has normal crossings. -/
theorem exists_hasNormalCrossings_mul_one_sub [CharZero k] {z : Fin V.dim → V.K}
    (hz : FunctionField.IsLocalCoordinates (localRing x) z) (i : Fin V.dim) (ε : ℤˣ) :
    ∃ h : V.X.presheaf.stalk x,
      algebraMap _ V.K h = (ε : ℤ) * (z i * (1 - z i)) ∧ HasNormalCrossings h := by
  -- Compute in the image of the stalk in the function field. The sign is a unit.
  let a : localRing x := ⟨z i, hz.mem i⟩
  let ι : _ ≃+* localRing x := stalkEquivLocalRing x
  let h := a * (1 - a)
  suffices HasNormalCrossings h from
    ⟨ι.symm ((ε : ℤ) * h), congrArg Subtype.val (ι.apply_symm_apply _),
      this.map ι.symm (associated_unit_mul_left h _ (ε.isUnit.map (Int.castRingHom _)))⟩
  have := isNoetherianRing_of_ringEquiv _ ι
  refine hasNormalCrossings_of_notMem_sq fun mem_sq ↦ ?_
  -- The derivative of an element of the square of the maximal ideal vanishes at `x`.
  let 𝔪 := maximalIdeal (localRing x)
  let δ := (partials k z i).restrictSubalgebra (localRing x) fun _ ↦ hz.partials_mem i
  have one : δ a = 1 := Subtype.ext ((hz.basis.1.partials_apply i i).trans (ite_eq_left rfl))
  have derivative : δ h = 1 - 2 * a := by
    simp [h, one]
    ring
  have vanishes : 1 - 2 * a ∈ 𝔪 := by
    simpa only [derivative, pow_one] using δ.apply_mem_pow 𝔪 1 mem_sq
  -- But `h` and its derivative `c = 1 - 2 a` satisfy `c ^ 2 + 4 h = 1`.
  have one_eq : 1 = (1 - 2 * a) * (1 - 2 * a) + 4 * h := by ring
  exact 𝔪.one_notMem <| one_eq ▸
    add_mem (𝔪.mul_mem_right _ vanishes) (𝔪.mul_mem_left _ (Ideal.pow_le_self two_ne_zero mem_sq))

/-- A generator of the ring of an affine chart is an étale coordinate at each point of it. -/
theorem isLocalCoordinates_localRing_const {U : V.X.affineOpens} (ht : IsCoordinates U ![t])
    (hx : x ∈ U.1) : FunctionField.IsLocalCoordinates (localRing x) fun _ : Fin V.dim ↦ t := by
  obtain ⟨I, coordinates⟩ := ht.exists_isLocalCoordinates_localRing hx
  simpa [Function.comp_def] using coordinates

/-! ### The projective line -/

variable (V) in
/-- The two standard charts `Spec k[t]` and `Spec k[1/t]` of the projective line. A variety with
such charts is the projective line with the coordinate `t`. -/
structure LineCharts where
  dim_eq : V.dim = 1
  /-- The coordinate of the line. -/
  t : V.K
  transcendental : Transcendental k t
  adjoin_eq_top : k⟮t⟯ = ⊤
  /-- The complement of the point `∞`. -/
  U : V.X.affineOpens
  /-- The complement of the point `0`. -/
  U' : V.X.affineOpens
  coordinates : IsCoordinates U ![t]
  coordinates' : IsCoordinates U' ![t⁻¹]
  mem_iff {x : V.X} : x ∈ U.1 ↔ t ∈ localRing x
  mem_iff' {x : V.X} : x ∈ U'.1 ↔ t⁻¹ ∈ localRing x
  covers {x : V.X} : x ∉ U.1 → x ∈ U'.1

/-- The field `k(X)` has a smooth proper model of dimension one covered by two charts with the rings
`k[X]` and `k[1/X]`. The proof takes the closure of the point `(1 : X)` of the projective line. -/
theorem exists_isModel_ratFunc (k : Type) [Field k] :
    ∃ (Y : Scheme.{0}) (s : Y ⟶ Spec (.of k)) (η : Spec (.of (RatFunc k)) ⟶ Y) (h : IsModel s η)
      (U : Fin 2 → Y.Opens), IsProper s ∧ SmoothOfRelativeDimension 1 s ∧ (∀ y, ∃ j, y ∈ U j) ∧
        ∀ j, h.IsAffineChart (U j) (Algebra.adjoin k {![RatFunc.X, RatFunc.X⁻¹] j}) := by
  obtain ⟨Y, s, η, h, U, proper, isChart⟩ :=
    exists_isModel_isAffineChart_adjoin k ![1, (RatFunc.X : RatFunc k)] (by simp)
  have chart (j) : h.IsAffineChart (U j) (Algebra.adjoin k {![RatFunc.X, RatFunc.X⁻¹] j}) := by
    convert isChart j (by fin_cases j <;> simp [RatFunc.X_ne_zero]) using 1
    fin_cases j <;> simp [FunctionField.chart, Fin.range_fin_succ, Fin.tail, RatFunc.X_ne_zero,
      Set.range_unique, Set.pair_comm _ (1 : RatFunc k)]
  have covers (y : Y) : ∃ j, y ∈ U j := by
    obtain ⟨W, centre⟩ := h.exists_isCentre y
    obtain ⟨j, mem⟩ : ∃ j, ![RatFunc.X, RatFunc.X⁻¹] j ∈ W := by simpa using W.mem_or_inv_mem _
    exact ⟨j, (chart j).mem_of_subset centre (Set.singleton_subset_iff.2 mem)⟩
  refine ⟨Y, s, η, h, U, proper, Curve.smoothOfRelativeDimension_one fun y ↦ ?_, covers, chart⟩
  -- The ring of each chart is a polynomial ring.
  obtain ⟨j, hy⟩ := covers y
  have transcendental : Transcendental k (![RatFunc.X, RatFunc.X⁻¹] j : RatFunc k) := by
    fin_cases j <;>
      simpa [Transcendental, IsAlgebraic.inv_iff] using RatFunc.transcendental_X (K := k)
  let e := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).trans
    (algEquivOfTranscendental k _ transcendental)
  refine ⟨(chart j).toAffineChart, e ∘ .X, (chart j).range_fromSpec.ge hy, ?_⟩
  have etale : e.toAlgHom.toRingHom.Etale := .of_bijective e.bijective
  rwa [MvPolynomial.aeval_unique e.toAlgHom] at etale

/-- **The projective line** over a field is a variety with the two standard charts. -/
theorem exists_lineCharts (k : Type) [Field k] :
    ∃ V : SmoothProperVariety k, Nonempty (LineCharts V) := by
  obtain ⟨Y, s, η, h, U, proper, smooth, covers, chart⟩ := exists_isModel_ratFunc k
  have := h.isIntegral
  let V : SmoothProperVariety k :=
    { X := Y
      toBase := s
      dim := 1
      algebra := (Scheme.constants s).toAlgebra
      algebraMap_eq := rfl }
  -- The function field embeds in `k(X)`, and `X` is the image of a function `t`.
  let := V.algebra
  let i : V.K →ₐ[k] RatFunc k := ⟨h.stalkMap (genericPoint Y), h.stalkMap_constants⟩
  have injective : Function.Injective i := i.injective
  have regular_iff (y : Y) (f : V.K) : i f ∈ h.stalk y ↔ f ∈ localRing (V := V) y :=
    h.stalkMap_mem_stalk_iff
  obtain ⟨t, ht⟩ : ∃ t : V.K, i t = RatFunc.X :=
    (chart 0).le_stalk (chart 0).genericPoint_mem (Algebra.self_mem_adjoin_singleton k _)
  have image (j) : i (![t, t⁻¹] j) = ![RatFunc.X, RatFunc.X⁻¹] j := by fin_cases j <;> simp [ht]
  have coordinates (j) : IsCoordinates (V := V) ⟨U j, (chart j).isAffineOpen⟩ ![![t, t⁻¹] j] :=
    fun f ↦ calc
      _ ↔ ∀ y ∈ U j, i f ∈ h.stalk y := forall₂_congr fun y _ ↦ (regular_iff y f).symm
      _ ↔ i f ∈ (Algebra.adjoin k {![t, t⁻¹] j}).map i := by
        rw [← (chart j).mem_iff_forall_mem_stalk, AlgHom.map_adjoin_singleton, image]
      _ ↔ _ := by simp [-AlgHom.map_adjoin_singleton, injective.eq_iff]
  have mem_iff (j) (y : Y) : y ∈ U j ↔ ![t, t⁻¹] j ∈ localRing (V := V) y := by
    rw [(chart j).mem_iff_le_stalk, ← regular_iff, image, Algebra.adjoin_le_iff]
    exact Set.singleton_subset_iff
  exact ⟨V, ⟨{
    dim_eq := rfl
    t
    transcendental := fun algebraic ↦ RatFunc.transcendental_X (ht ▸ algebraic.algHom i)
    adjoin_eq_top := top_unique fun f _ ↦ by
      have mem : i f ∈ k⟮t⟯.map i := by simp [IntermediateField.adjoin_map, ht, RatFunc.adjoin_X]
      obtain ⟨g, hg, eq⟩ := mem
      exact injective eq ▸ hg
    U := ⟨U 0, (chart 0).isAffineOpen⟩
    U' := ⟨U 1, (chart 1).isAffineOpen⟩
    coordinates := coordinates 0
    coordinates' := coordinates 1
    mem_iff := mem_iff 0 _
    mem_iff' := mem_iff 1 _
    covers := fun {y} ↦ (Fin.exists_fin_two.1 (covers y)).resolve_left }⟩⟩

namespace LineCharts

variable (L : LineCharts V)

theorem t_ne_zero : L.t ≠ 0 := L.transcendental.ne_zero

theorem one_sub_t_ne_zero : 1 - L.t ≠ 0 :=
  sub_ne_zero.2 fun eq ↦ L.transcendental (eq ▸ isAlgebraic_one)

theorem genericPoint_mem : genericPoint V.X ∈ L.U.1 :=
  L.mem_iff.2 (localRing_genericPoint.ge trivial)

/-- The powers of `t` are units on the intersection of the two charts. -/
theorem isUnitIn_zpow (hx : x ∈ L.U.1) (hx' : x ∈ L.U'.1) (n : ℤ) :
    IsUnitIn (localRing x) (L.t ^ n) :=
  .zpow ⟨L.t_ne_zero, L.mem_iff.1 hx, L.mem_iff'.1 hx'⟩ n

/-! ### Divisors -/

open Classical in
/-- The divisor of degree `n` with the equation `f` on the affine line. Its equation at infinity is
`f / t ^ n`, so it is `div f + n ∞`. -/
def divisor (f : V.K) (hf : f ≠ 0) (n : ℤ) : V.Divisor where
  eqn x := if x ∈ L.U.1 then f else f / L.t ^ n
  locally x := by
    by_cases hx : x ∈ L.U.1
    · exact ⟨L.U, hx, fun y hy ↦ show IsUnitIn (localRing y) _ by simp [hx, hy, hf]⟩
    refine ⟨L.U', L.covers hx, fun y hy' ↦ show IsUnitIn (localRing y) _ from ?_⟩
    by_cases hy : y ∈ L.U.1
    · simpa [hx, hy, div_div_cancel_left₀ hf] using (L.isUnitIn_zpow hy hy' n).inv
    · simp [hx, hy, hf, zpow_ne_zero n L.t_ne_zero]

variable {hf : f ≠ 0} {n : ℤ}

theorem eqn_of_mem (hx : x ∈ L.U.1) : (L.divisor f hf n).eqn x = f := ite_eq_left hx

theorem eqn_of_notMem (hx : x ∉ L.U.1) : (L.divisor f hf n).eqn x = f / L.t ^ n := ite_eq_right hx

theorem isEquationOn : (L.divisor f hf n).IsEquationOn L.U f := fun x hx ↦
  show IsUnitIn (localRing x) _ by simp [L.eqn_of_mem hx, hf]

theorem isEquationOn' : (L.divisor f hf n).IsEquationOn L.U' (f / L.t ^ n) := fun x hx' ↦ by
  change IsUnitIn (localRing x) _
  by_cases hx : x ∈ L.U.1
  · simpa [L.eqn_of_mem hx, div_div_cancel_left₀ hf] using (L.isUnitIn_zpow hx hx' n).inv
  · simp [L.eqn_of_notMem hx, hf, zpow_ne_zero n L.t_ne_zero]

/-- The divisor `n ∞`. -/
abbrev infinity (n : ℤ) : V.Divisor := L.divisor 1 one_ne_zero n

/-- The divisor `0 + 1 + ∞`. -/
abbrev threePoints : V.Divisor :=
  L.divisor (L.t * (1 - L.t)) (mul_ne_zero L.t_ne_zero L.one_sub_t_ne_zero) 3

/-- At infinity the equation of `0 + 1 + ∞` is `-s (1 - s)`, where `s = 1 / t`. -/
theorem threePoints_eqn_of_notMem (hx : x ∉ L.U.1) :
    L.threePoints.eqn x = -(L.t⁻¹ * (1 - L.t⁻¹)) := by
  rw [L.eqn_of_notMem hx]
  field [L.t_ne_zero]

/-- The support of `n ∞`, for `n ≠ 0`, is the complement of the affine line. -/
theorem notMem_support_infinity_iff (hn : n ≠ 0) : x ∉ (L.infinity n).support ↔ x ∈ L.U.1 := by
  refine not_not.trans ⟨fun unit ↦ by_contra fun hx ↦ hx (L.mem_iff.2 ?_), fun hx ↦ ?_⟩
  · -- A positive power of `1 / t` is a unit, hence so is `1 / t`.
    replace unit : IsUnitIn (localRing x) (1 / L.t ^ n) := L.eqn_of_notMem hx ▸ unit
    have power : IsUnitIn (localRing x) (L.t⁻¹ ^ n.natAbs) := by
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · simpa using unit
      · simpa using unit.inv
    let s : localRing x := ⟨_, L.mem_iff'.1 (L.covers hx)⟩
    have : IsUnit s := (isUnit_pow_iff (Int.natAbs_ne_zero.2 hn)).1 (isUnitIn_iff_isUnit.1 power)
    simpa [s] using this.isUnitIn.inv_mem
  · exact L.eqn_of_mem hx ▸ IsUnitIn.one (A := localRing x)

theorem support_infinity (hn : n ≠ 0) : (L.infinity n).support = {x | L.t ∉ localRing x} :=
  Set.ext fun _ ↦ (not_iff_comm.1 ((L.notMem_support_infinity_iff hn).trans L.mem_iff)).symm

/-- A point lies off `0 + 1 + ∞` iff `t` and `1 - t` are units at it. -/
theorem notMem_support_threePoints_iff :
    x ∉ L.threePoints.support ↔
      IsUnitIn (localRing x) L.t ∧ IsUnitIn (localRing x) (1 - L.t) := by
  refine not_not.trans ?_
  by_cases hx : x ∈ L.U.1
  · rw [L.eqn_of_mem hx]
    exact IsUnitIn.mul_iff (L.mem_iff.1 hx) (sub_mem (one_mem _) (L.mem_iff.1 hx))
  -- At infinity `t` is not regular, and the equation is a regular multiple of `1 / t`.
  have regular := L.mem_iff'.1 (L.covers hx)
  have cofactor : -(1 - L.t⁻¹) ∈ localRing x := neg_mem (sub_mem (one_mem _) regular)
  rw [L.threePoints_eqn_of_notMem hx, ← mul_neg]
  rw [L.mem_iff] at hx
  refine iff_of_false (fun unit ↦ hx ?_) fun ⟨unit, _⟩ ↦ hx unit.mem
  obtain ⟨unit_inv, -⟩ := (IsUnitIn.mul_iff regular cofactor).1 unit
  simpa using unit_inv.inv_mem

theorem support_threePoints :
    L.threePoints.support = {x | ¬Scheme.IsUnitAt x L.t ∨ ¬Scheme.IsUnitAt x (1 - L.t)} :=
  Set.ext fun _ ↦ (not_iff_comm.1 L.notMem_support_threePoints_iff).symm.trans not_and_or

/-- The divisor of the form `dt` is `-2 ∞`. -/
theorem isDivisorOf_wedge [CharZero k] :
    (L.infinity (-2)).IsDivisorOf (topWedge k fun _ ↦ L.t) := by
  refine ⟨?_, fun x f ↦ ?_⟩
  · exact (isLocalCoordinates_localRing_const L.coordinates
      L.genericPoint_mem).basis.topWedge_ne_zero
  by_cases hx : x ∈ L.U.1
  · rw [L.eqn_of_mem hx, mul_one]
    exact isRegularFormAt_smul_wedge_iff (isLocalCoordinates_localRing_const L.coordinates hx)
  -- At infinity `1 / t` is a coordinate, and `dt = -t ^ 2 d(1 / t)`.
  have derivative : KaehlerDifferential.D k V.K L.t = -L.t ^ 2 • .D k V.K L.t⁻¹ := by
    simpa using (KaehlerDifferential.D k V.K).leibniz_inv L.t⁻¹
  have wedge_eq : (topWedge k fun _ ↦ L.t) = -L.t ^ 2 • topWedge k fun _ : Fin V.dim ↦ L.t⁻¹ := by
    rw [topWedge, derivative, AlternatingMap.map_smul_univ, Fin.prod_const]
    exact congrArg (· • _) (by rw [L.dim_eq, pow_one])
  rw [wedge_eq, smul_smul, L.eqn_of_notMem hx,
    isRegularFormAt_smul_wedge_iff
      (isLocalCoordinates_localRing_const L.coordinates' (L.covers hx))]
  change _ ↔ _ ∈ localRing x
  simp [zpow_ofNat]

/-- The divisor `0 + 1 + ∞` has normal crossings. -/
theorem isNormalCrossings_threePoints [CharZero k] : L.threePoints.IsNormalCrossings := by
  intro x _
  let i : Fin V.dim := ⟨0, L.dim_eq ▸ one_pos⟩
  by_cases hx : x ∈ L.U.1
  · simpa [L.eqn_of_mem hx] using exists_hasNormalCrossings_mul_one_sub
      (isLocalCoordinates_localRing_const L.coordinates hx) i 1
  · simpa [L.threePoints_eqn_of_notMem hx] using exists_hasNormalCrossings_mul_one_sub
      (isLocalCoordinates_localRing_const L.coordinates' (L.covers hx)) i (-1)

/-- A section of `m ∞` is a polynomial in `t` of degree at most `m`. -/
theorem exists_aeval_eq_of_isSection {m : ℕ} (hf : (L.infinity 1).IsSection m f) :
    ∃ p : k[X], p.natDegree ≤ m ∧ aeval L.t p = f := by
  obtain ⟨p, rfl⟩ : ∃ p : k[X], aeval L.t p = f := by
    simpa [Algebra.adjoin_singleton_eq_range_aeval] using
      (L.coordinates _).1 fun x hx ↦ hf.mul_pow_mem_localRing L.isEquationOn hx
  obtain ⟨q, hq⟩ : ∃ q : k[X], aeval L.t⁻¹ q = aeval L.t p * (L.t ^ m)⁻¹ := by
    simpa [Algebra.adjoin_singleton_eq_range_aeval] using
      (L.coordinates' _).1 fun x hx ↦ hf.mul_pow_mem_localRing L.isEquationOn' hx
  -- Clear the denominators in `q (1 / t) = p (t) / t ^ m`, and compare degrees.
  have ne := L.t_ne_zero
  have reversed : aeval L.t q.reverse * (L.t ^ q.natDegree)⁻¹ = aeval L.t⁻¹ q := by
    let := invertibleOfNonzero (inv_ne_zero ne)
    simpa [aeval_def] using eval₂_reverse_mul_pow (algebraMap k V.K) L.t⁻¹ q
  have eq : p * X ^ q.natDegree = q.reverse * X ^ m :=
    transcendental_iff_injective.1 L.transcendental <| by
      rw [hq] at reversed
      field_simp at reversed
      simpa [mul_comm] using reversed.symm
  refine ⟨p, ?_, rfl⟩
  obtain rfl | hp := eq_or_ne p 0
  · simp
  have degree_le : (q.reverse * X ^ m).natDegree ≤ q.natDegree + m :=
    natDegree_mul_le_of_le q.reverse_natDegree_le (natDegree_X_pow_le m)
  rw [← eq, natDegree_mul_X_pow _ hp] at degree_le
  omega

/-- The sections of `m ∞` form a space of dimension `m + 1`. -/
theorem finrank_sections (m : ℕ) :
    finrank k (Submodule.span k {f | (L.infinity 1).IsSection m f}) = m + 1 := by
  classical
  have span_eq : Submodule.span k {f | (L.infinity 1).IsSection m f} =
      (degreeLT k (m + 1)).map (aeval L.t).toLinearMap := by
    refine le_antisymm (Submodule.span_le.2 fun f hf ↦ ?_) ?_
    · obtain ⟨p, degree_le, eq⟩ := L.exists_aeval_eq_of_isSection hf
      exact ⟨p, by simpa [degreeLT_succ_eq_degreeLE, mem_degreeLE] using
        degree_le_of_natDegree_le degree_le, eq⟩
    rw [degreeLT_eq_span_X_pow, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, mem, rfl⟩ x
    obtain ⟨j, le, rfl⟩ : ∃ j ≤ m, (X : k[X]) ^ j = _ := by simpa [Nat.lt_succ_iff] using mem
    change _ ∈ localRing x
    by_cases hx : x ∈ L.U.1
    · simpa [L.eqn_of_mem hx] using pow_mem (L.mem_iff.1 hx) j
    · simpa [L.eqn_of_notMem hx, pow_sub₀ _ L.t_ne_zero le] using
        pow_mem (L.mem_iff'.1 (L.covers hx)) (m - j)
  rw [span_eq, ← (Submodule.equivMapOfInjective _
    (transcendental_iff_injective.1 L.transcendental) _).finrank_eq, (degreeLTEquiv k _).finrank_eq,
    finrank_fin_fun]

/-- The divisor `∞` is big. -/
theorem isBig_infinity : (L.infinity 1).IsBig :=
  ⟨1, one_pos, .of_forall fun m ↦ by simp [L.finrank_sections, L.dim_eq]⟩

end LineCharts

/-! ### Points -/

variable {F : Type} [Field F] [Algebra k F]

theorem value_algebraMap (P : V.Point F) (a : V.X.presheaf.stalk P.pt) :
    P.value (algebraMap _ V.K a) = P.eval a :=
  (IsFractionRing.injective _ V.K).extend_apply _ _ a

/-- Evaluation at a point is a homomorphism of `k`-algebras on its local ring. -/
theorem isAlgHomOn_value (P : V.Point F) : IsAlgHomOn k P.value (localRing P.pt) := by
  refine ⟨⟨P.specialization.map_one, P.specialization.map_add, P.specialization.map_mul⟩,
    Subalgebra.algebraMap_mem _, fun c ↦ ?_⟩
  obtain ⟨a, ha⟩ := (localRing P.pt).algebraMap_mem c
  rw [← P.eval_const c a ha, ← value_algebraMap, ha]

theorem value_aeval {P : V.Point F} (hf : f ∈ localRing P.pt) (g : k[X]) :
    P.value (aeval f g) = aeval (P.value f) g := by
  rw [← coe_aeval_mk_apply f hf]
  exact (aeval_algHom_apply ((isAlgHomOn_value P).toAlgHom subset_rfl) ⟨f, hf⟩ g).symm

/-- A function that is regular at a point is a unit there iff its value is not zero. -/
theorem isUnitIn_iff_value_ne_zero {P : V.Point F} (hf : f ∈ localRing P.pt) :
    IsUnitIn (localRing P.pt) f ↔ P.value f ≠ 0 := by
  obtain ⟨a, rfl⟩ := hf
  have := P.isLocalHom
  rw [value_algebraMap, ← isUnit_iff_ne_zero, isUnit_map_iff]
  exact isUnitIn_algebraMap_iff

namespace LineCharts

variable (L : LineCharts V)

/-- Every element of a field over `k` is the coordinate of a point of the affine line. -/
theorem exists_value_eq (a : F) : ∃ P : V.Point F, P.pt ∈ L.U.1 ∧ P.value L.t = a := by
  have generic := L.genericPoint_mem
  have chart : V.isModel.IsAffineChart L.U (Algebra.adjoin k {L.t}) := by
    simpa using L.coordinates.isAffineChart generic
  -- The point is given by the homomorphism `φ : k[t] → F` that takes `t` to `a`.
  let φ := (aeval a).comp (algEquivOfTranscendental k L.t L.transcendental).symm.toAlgHom
  let p := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chart.fromSpec
  have over_base : p ≫ V.toBase = Spec.algebraMap k F :=
    chart.toAffineChart.point_comp φ
  have mem : p (closedPoint F) ∈ L.U.1 := chart.range_fromSpec.le ⟨_, rfl⟩
  refine ⟨⟨p (closedPoint F), (Scheme.stalkClosedPointTo p).hom, inferInstance, fun c b eq ↦ ?_⟩,
    mem, ?_⟩
  · rw [← evalAt_algebraMap, eq, V.algebraMap_eq]
    exact evalAt_constants over_base c
  obtain ⟨s, hs⟩ := chart.equiv.surjective ⟨L.t, Algebra.self_mem_adjoin_singleton k _⟩
  have germ : L.t = V.X.presheaf.germ L.U _ generic s :=
    congr($hs.1).symm.trans (sectionValue_fromSpecStalk _ s)
  change evalAt p L.t = a
  rw [germ, evalAt_germ mem, chart.sectionValue_comp_fromSpec, hs]
  simp [φ]

/-- A point of the affine line is determined by its coordinate. -/
theorem eq_of_value_eq {P Q : V.Point F} (hP : P.pt ∈ L.U.1) (hQ : Q.pt ∈ L.U.1)
    (eq : P.value L.t = Q.value L.t) : P = Q := by
  -- The two morphisms `Spec F ⟶ V` agree on the polynomials in `t`, so they are equal.
  obtain ⟨p, p_pt, p_value : _ = P.value⟩ := P.exists_evalAt_eq
  obtain ⟨q, q_pt, q_value : _ = Q.value⟩ := Q.exists_evalAt_eq
  have generic := L.genericPoint_mem
  obtain rfl : p = q := by
    refine eq_of_sectionValue_eq L.U.2 (le_preimage_iff_closedPoint_mem.2 (p_pt ▸ hP))
      (le_preimage_iff_closedPoint_mem.2 (q_pt ▸ hQ)) fun s ↦ ?_
    obtain ⟨g, hg⟩ : ∃ g : k[X], aeval L.t g = V.X.presheaf.germ L.U _ generic s := by
      simpa [Algebra.adjoin_singleton_eq_range_aeval] using
        (L.coordinates (V.X.presheaf.germ L.U _ generic s)).1 fun x hx ↦ germ_mem_localRing hx s
    rw [← evalAt_germ (p_pt ▸ hP), ← evalAt_germ (q_pt ▸ hQ), p_value, q_value,
      ← hg, value_aeval (L.mem_iff.1 hP), value_aeval (L.mem_iff.1 hQ), eq]
  have eval_P := value_algebraMap P
  have eval_Q := value_algebraMap Q
  rw [← p_value, q_value] at eval_P
  obtain ⟨x, φ, _, _⟩ := P
  obtain ⟨y, ψ, _, _⟩ := Q
  obtain rfl : x = y := p_pt.symm.trans q_pt
  obtain rfl : φ = ψ := RingHom.ext fun a ↦ (eval_P a).symm.trans (eval_Q a)
  rfl

theorem value_one_sub {P : V.Point F} (hP : P.pt ∈ L.U.1) :
    P.value (1 - L.t) = 1 - P.value L.t := by
  rw [(isAlgHomOn_value P).map_sub (one_mem _) (L.mem_iff.1 hP), (isAlgHomOn_value P).map_one]

/-- The points off `0 + 1 + ∞` are those of the affine line with a coordinate `≠ 0, 1`. -/
theorem pt_notMem_support_iff {P : V.Point F} :
    P.pt ∉ L.threePoints.support ↔ P.pt ∈ L.U.1 ∧ P.value L.t ≠ 0 ∧ P.value L.t ≠ 1 := by
  rw [L.notMem_support_threePoints_iff]
  by_cases hP : P.pt ∈ L.U.1
  · have regular := L.mem_iff.1 hP
    rw [isUnitIn_iff_value_ne_zero regular,
      isUnitIn_iff_value_ne_zero (sub_mem (one_mem _) regular), L.value_one_sub hP, sub_ne_zero,
      ne_comm (a := 1), and_iff_right hP]
  · exact iff_of_false (fun ⟨unit, _⟩ ↦ hP (L.mem_iff.2 unit.mem)) fun mem ↦ hP mem.1

/-- The coordinate is a bijection from the points off `0 + 1 + ∞` with values in `F` to the elements
of `F` other than `0` and `1`. -/
theorem bijOn_value :
    Set.BijOn (fun P : V.Point F ↦ P.value L.t) {P | P.pt ∉ L.threePoints.support} {0, 1}ᶜ := by
  simp only [L.pt_notMem_support_iff]
  refine ⟨fun P hP ↦ by simpa using hP.2, fun P hP Q hQ ↦ L.eq_of_value_eq hP.1 hQ.1, fun a ha ↦ ?_⟩
  obtain ⟨P, mem, rfl⟩ := L.exists_value_eq a
  exact ⟨P, ⟨mem, by simpa using ha⟩, rfl⟩

end LineCharts

end Theorems.Bridge
