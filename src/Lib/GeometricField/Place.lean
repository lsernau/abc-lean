import Lib.Curve.Extension.Centre
import Lib.Valuation.AbsoluteValue.Real

/-!
# Places of the algebraic closure of `k(t)`

This file defines the places of `Ω k`, the algebraic closure of `k(t)` for an algebraically closed
field `k`, and relates them to points of curves over `k`. Without an argument `k` is `ℂ`; comments
write `Ω` for `Ω k`. A *place* (`Place`) is a nontrivial real valuation of `Ω` that is trivial on
`k`, written as an absolute value `|·|_v`; its positive powers count as different places. A *level*
(`Level`) is a finite extension `N` of `k(t)` in `Ω`, that is, the function field of a finite cover
of the line.

A place `v` lies above a point `P = v.under N` of this cover, and `log |a|_v = -ord_P(a) * s` on `N`
for a constant `s > 0` (`Place.log_abs_eq_neg_ord_mul_valueGroupGenerator`). Every point `P` occurs
(`Place.under_surjective`): its local ring extends to a proper valuation ring of `Ω`, and such a
ring belongs to a place. `Lib.GeometricField.PlaceSum` computes degrees on this basis.
-/

open IntermediateField Module Filter Real

noncomputable section

namespace GeometricField

/-- The *geometric field*: the algebraic closure of `k(t)`. It is the analogue for function fields
of the field of algebraic numbers. The default is `k = ℂ`. -/
def Ω (k : Type := ℂ) [Field k] : Type := AlgebraicClosure (RatFunc k)
deriving Field, Algebra k, Algebra (RatFunc k), IsScalarTower k (RatFunc k), IsAlgClosed

variable {k : Type} [Field k]

instance : Algebra.IsAlgebraic (RatFunc k) (Ω k) := AlgebraicClosure.isAlgebraic _

instance : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective

instance (p : ℕ) [CharP k p] : CharP (Ω k) p := charP_of_injective_algebraMap' k p

/-- The generator `t` of `k(t)`, as an element of a field `K` above `k(t)`. The defaults are
`k = ℂ` and `K = Ω k`. -/
def gen (k : Type := ℂ) [Field k] (K : Type := Ω k) [Field K] [Algebra (RatFunc k) K] : K :=
  algebraMap (RatFunc k) K .X

theorem transcendental_gen {K : Type} [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] : Transcendental k (gen k K) :=
  (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X

/-- The element `t` is a transcendence basis over `k` of every algebraic extension `K` of `k(t)`.
The default is `K = Ω k`. -/
theorem isTranscendenceBasis_gen (K : Type := Ω k) [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [Algebra.IsAlgebraic (RatFunc k) K] :
    IsTranscendenceBasis k fun _ : Unit ↦ gen k K :=
  (Curve.isSeparating_X k).isTranscendenceBasis.algebraMap_comp

/-- A place of `Ω / k`: a nontrivial real valuation that is trivial on `k`. Equivalent valuations
are not identified, so the positive powers of a place are different places. -/
structure Place (k : Type := ℂ) [Field k] where
  /-- The valuation. -/
  valuation : Valuation (Ω k) NNReal
  [isTrivialOn : valuation.IsTrivialOn k]
  [nontrivial : valuation.IsNontrivial]

attribute [instance] Place.isTrivialOn Place.nontrivial

/-- A *level*: a finite extension of `k(t)` inside `Ω`, that is, the function field of a
finite cover of the line. The level `⊥` is `k(t)` itself. -/
abbrev Level (k : Type := ℂ) [Field k] :=
  {N : IntermediateField (RatFunc k) (Ω k) // FiniteDimensional (RatFunc k) N}

instance (N : Level k) : FiniteDimensional (RatFunc k) N.1 := N.2

instance : Bot (Level k) := ⟨⊥, inferInstance⟩

/-! ### Places -/

namespace Place

/-- The nonarchimedean absolute value `|·|_v` of a place `v`. -/
def abs (v : Place k) : AbsoluteValue (Ω k) ℝ := v.valuation.toAbsoluteValue

theorem isNonarchimedean (v : Place k) : IsNonarchimedean v.abs := v.valuation.map_add

theorem isNontrivial (v : Place k) : v.abs.IsNontrivial :=
  v.nontrivial.exists_val_nontrivial.imp fun _ ⟨ne_zero, ne_one⟩ ↦
    ⟨v.valuation.ne_zero_iff.1 ne_zero, fun eq ↦ ne_one (NNReal.eq eq)⟩

/-- The valuation ring `{a | |a|_v ≤ 1}` of a place `v`. -/
abbrev ring (v : Place k) : ValuationSubring (Ω k) := v.abs.valuationSubring v.isNonarchimedean

theorem ring_ne_top (v : Place k) : v.ring ≠ ⊤ :=
  v.valuation.valuationSubring_eq_top_iff.not_left.2 v.nontrivial

theorem abs_algebraMap_le_one (v : Place k) (c : k) : v.abs (algebraMap k (Ω k) c) ≤ 1 :=
  Valuation.IsTrivialOn.valuation_algebraMap_le_one v.valuation c

/-- An integer prime to the characteristic has absolute value one at every place. -/
theorem abs_natCast (v : Place k) {m : ℕ} (hm : (m : Ω k) ≠ 0) : v.abs m = 1 := by
  have unit : v.valuation m = 1 := by
    simpa using v.isTrivialOn.eq_one m (ne_zero_of_map (f := algebraMap k (Ω k)) (by simpa))
  exact congrArg NNReal.toReal unit

end Place

/-! ### Levels -/

@[simp] theorem Level.coe_gen (N : Level k) : (gen k N.1 : Ω k) = gen k := rfl

instance [IsAlgClosed k] (N : Level k) : Curve.IsFunctionField k N.1 :=
  have : Algebra.EssFiniteType k N.1 := .comp k (RatFunc k) N.1
  .of_trdeg_eq_one <| by simpa using (isTranscendenceBasis_gen N.1).cardinalMk_eq_trdeg.symm

/-- Every finite subset of `Ω` lies in a level. -/
theorem exists_level_forall_mem {S : Set (Ω k)} (hS : S.Finite) : ∃ N : Level k, ∀ a ∈ S, a ∈ N.1 :=
  have := hS.to_subtype
  ⟨⟨_, finiteDimensional_adjoin fun a _ ↦ Algebra.IsIntegral.isIntegral a⟩, subset_adjoin _ S⟩

/-- Every element of `Ω` is a rational function on the curve of some level. -/
theorem exists_level_coe_eq (a : Ω k) : ∃ (N : Level k) (b : N.1), b = a :=
  (exists_level_forall_mem (Set.finite_singleton a)).imp fun _ mem ↦ ⟨⟨a, mem a rfl⟩, rfl⟩

/-! ### The place of a level below a place of `Ω` -/

variable [IsAlgClosed k]

/-- A proper valuation ring of `Ω` that contains `k` meets a level in the local ring of a point of
its curve. -/
theorem Level.exists_ring_eq_comap (N : Level k) {O : ValuationSubring (Ω k)} (ne_top : O ≠ ⊤)
    (constants : O.IsOver k) : ∃ P : Curve.Place k N.1, P.ring = O.comap (algebraMap N.1 (Ω k)) :=
  (Curve.eq_top_or_exists_ring_eq (K := N.1) _ constants).resolve_left
    (O.comap_ne_top_of_isAlgebraic ne_top)

namespace Place

variable (v : Place k) (N : Level k)

/-- The point of the curve of `N` below `v`: the place of the function field `N / k` whose ring is
the intersection of `N` with the valuation ring of `v`. -/
def under : Curve.Place k N.1 :=
  (N.exists_ring_eq_comap v.ring_ne_top v.abs_algebraMap_le_one).choose

/-- The number `-log |u|_v` for a uniformiser `u` of `N` at the point below `v`. It is the positive
generator of the group of the `log |a|_v` with `a ∈ N` nonzero. -/
def valueGroupGenerator : ℝ := -log (v.abs (v.under N).uniformizer)

/-- On a level, the absolute value `v` is equivalent to the valuation at the point below `v`. -/
theorem isEquiv_under :
    (v.under N).1.IsEquiv (v.valuation.comap (algebraMap N.1 (Ω k))) :=
  (Valuation.isEquiv_iff_valuationSubring ..).2
    (N.exists_ring_eq_comap v.ring_ne_top v.abs_algebraMap_le_one).choose_spec

/-- An element of a level is integral at `v` if and only if it is regular at the point below `v`. -/
theorem abs_le_one_iff (a : N.1) : v.abs a ≤ 1 ↔ (v.under N).1 a ≤ 1 :=
  (v.isEquiv_under N).le_one_iff_le_one.symm

theorem abs_le_abs_iff (a b : N.1) : v.abs a ≤ v.abs b ↔ (v.under N).1 a ≤ (v.under N).1 b :=
  (v.isEquiv_under N a b).symm

theorem abs_lt_one_iff (a : N.1) : v.abs a < 1 ↔ (v.under N).1 a < 1 :=
  (v.isEquiv_under N).lt_one_iff_lt_one.symm

theorem valueGroupGenerator_pos : 0 < v.valueGroupGenerator N := by
  have ne_zero : ((v.under N).uniformizer : Ω k) ≠ 0 := by
    simpa using (v.under N).uniformizer_ne_zero
  exact neg_pos.2 (log_neg (v.abs.pos ne_zero) (by simp [abs_lt_one_iff, ← WithZero.exp_zero]))

/-- A nonzero element `a` of a level has `|a|_v = |u|_v ^ ord_P(a)`, where `P` is the point below
`v` and `u` is the uniformiser at `P`. -/
theorem abs_eq_zpow {a : N.1} (ha : (a : Ω k) ≠ 0) :
    v.abs a = v.abs (v.under N).uniformizer ^ (v.under N).ord a :=
  congrArg NNReal.toReal
    ((v.isEquiv_under N).eq_zpow_ord (v.under N).ord_uniformizer (x := a) (by simpa using ha))

/-- For `a` in a level, `log |a|_v` is `-ord_P(a)` times the generator of the value group, where `P`
is the point below `v`. For `a = 0` both sides are zero by convention. -/
theorem log_abs_eq_neg_ord_mul_valueGroupGenerator (a : N.1) :
    log (v.abs a) = -((v.under N).ord a * v.valueGroupGenerator N) := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  rw [v.abs_eq_zpow N (by simpa), log_zpow, valueGroupGenerator, mul_neg, neg_neg]

/-- A proper valuation ring of `Ω` that contains `k` is the valuation ring of a place. -/
theorem exists_ring_eq {O : ValuationSubring (Ω k)} (constants : O.IsOver k) (ne_top : O ≠ ⊤) :
    ∃ v : Place k, v.ring = O := by
  -- On `k(t)` it is the ring of a point `P`, which is the ring of a real valuation `w`.
  obtain ⟨P, ring_eq⟩ := (⊥ : Level k).exists_ring_eq_comap ne_top constants
  obtain ⟨w, equiv : w.IsEquiv P.1⟩ := P.1.exists_isEquiv_real
  have below : O.LiesOver w.valuationSubring :=
    ring_eq.symm.trans ((Valuation.isEquiv_iff_valuationSubring ..).1 equiv.symm)
  -- Extend `w` along `O` by taking roots. The extension is nontrivial as its ring is proper.
  obtain ⟨V, -, rfl⟩ := FunctionField.exists_valuation_comap_eq_and_valuationSubring_eq w O
    (O.exists_valuation_pow_eq <| Algebra.IsAlgebraic.isAlgebraic ·) below
  have : V.IsTrivialOn k := .of_le_one _ constants
  have : V.IsNontrivial := V.valuationSubring_eq_top_iff.not_left.1 ne_top
  exact ⟨{ valuation := V }, rfl⟩

/-- Every point of the curve of a level lies below a place of `Ω`. -/
theorem under_surjective : Function.Surjective fun v : Place k ↦ v.under N := by
  intro P
  obtain ⟨O, above⟩ := P.ring.exists_liesOver (L := (Ω k))
  obtain ⟨v, rfl⟩ := exists_ring_eq (O := O)
    (fun c ↦ above.ge (P.algebraMap_mem_ring c))
    (by rintro rfl; exact P.ring_ne_top above.symm)
  exact ⟨v, Curve.Place.eq_of_ring_le fun a ha ↦ above.le ((v.abs_le_one_iff N a).2 ha)⟩

end Place

instance : Nonempty (Place k) := (Place.under_surjective ⊥).nonempty

/-- A valuation ring of `Ω` that contains `k` contains the valuation ring of a place. -/
theorem Place.exists_ring_le {O : ValuationSubring (Ω k)} (constants : O.IsOver k) :
    ∃ v : Place k, v.ring ≤ O := by
  obtain rfl | ne_top := eq_or_ne O ⊤
  · exact ⟨Classical.arbitrary _, le_top⟩
  · exact (exists_ring_eq constants ne_top).imp fun _ ↦ Eq.le

end GeometricField
