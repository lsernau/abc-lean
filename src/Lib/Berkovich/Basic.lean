import Lib.Padic.TwoAdicCongruence
import Lib.Polynomial.Norm.RootBound

/-!
# Points of a function field over a nonarchimedean field

This file gives an elementary form of the Berkovich space of a function field. Let `L` be an
extension of a nontrivially normed field `K`, and `Ω` a large ultrametric extension of `K`. A point
is a `K`-embedding `v : L → Ω` (`Point`); it gives the absolute value `g ↦ ‖v g‖` on `L`.

The sets of points that are built from finitely many inequalities `‖v g‖ ≤ ‖v h‖` by unions and
intersections are the finite unions of affinoids (`IsUnionOfAffinoids`). For a set `A` of points,
the functions bounded on `A`, and those of norm at most one on `A`, form rings that are integrally
closed in `L` (`boundedRing`, `integralRing`). A map from points to `Ω` is analytic on `A` if it is
a uniform limit on `A` of bounded functions (`analyticOn`). This serves `Lib.Berkovich.Curve` and
`New.Corollaries.FourTerm.FermatSeptic`.

Reference: Berkovich, Spectral Theory and Analytic Geometry over Non-Archimedean Fields, 1990, ch.
1; Huber, Continuous valuations, 1993.
-/

open Filter IsUltrametricDist
open NormedField (unitBall)

noncomputable section

namespace Berkovich

variable (K Ω L : Type*) [NontriviallyNormedField K] [NormedField Ω] [NormedAlgebra K Ω]
  [Field L] [Algebra K L]

/-- A point of the Berkovich space of `L / K`, represented by a `K`-embedding `v` of `L` into the
large normed field `Ω`. The value of a function `g` at the point is `v g`. -/
abbrev Point : Type _ := L →ₐ[K] Ω

variable {K Ω L}

/-! ### Finite unions of affinoids -/

/-- The finite unions of affinoids: the sets of points that are built from the sets
`‖v g‖ ≤ ‖v h‖` for functions `g`, `h` by finite intersections and unions. -/
def IsUnionOfAffinoids (A : Set (Point K Ω L)) : Prop :=
  A ∈ latticeClosure {B | ∃ g h : L, B = {v | ‖v g‖ ≤ ‖v h‖}}

variable {A B : Set (Point K Ω L)} {g : L}

namespace IsUnionOfAffinoids

theorem norm_le (g h : L) : IsUnionOfAffinoids {v : Point K Ω L | ‖v g‖ ≤ ‖v h‖} :=
  subset_latticeClosure ⟨g, h, rfl⟩

/-- The whole space is `‖v 0‖ ≤ ‖v 0‖`, and the empty set is `‖v 1‖ ≤ ‖v 0‖`. -/
theorem const (p : Prop) : IsUnionOfAffinoids {_v : Point K Ω L | p} := by
  by_cases hp : p
  · exact subset_latticeClosure ⟨0, 0, by simp [hp]⟩
  · exact subset_latticeClosure ⟨1, 0, by simp [hp, zero_lt_one.not_ge]⟩

theorem inter (hA : IsUnionOfAffinoids A) (hB : IsUnionOfAffinoids B) :
    IsUnionOfAffinoids (A ∩ B) :=
  isSublattice_latticeClosure.infClosed hA hB

theorem union (hA : IsUnionOfAffinoids A) (hB : IsUnionOfAffinoids B) :
    IsUnionOfAffinoids (A ∪ B) :=
  isSublattice_latticeClosure.supClosed hA hB

variable {ι : Type*} [Finite ι] {p : ι → Point K Ω L → Prop}
  (hp : ∀ i, IsUnionOfAffinoids {v | p i v})
include hp

theorem ofPred_forall : IsUnionOfAffinoids {v | ∀ i, p i v} :=
  Set.ofPred_forall p ▸ isSublattice_latticeClosure.infClosed.iInf_mem (const True) hp

theorem ofPred_exists : IsUnionOfAffinoids {v | ∃ i, p i v} :=
  Set.ofPred_exists p ▸ isSublattice_latticeClosure.supClosed.iSup_mem (const False) hp

omit hp [Finite ι] in
/-- A finite union of affinoids `A` is defined by finitely many functions. For every large enough
finite set `S` of functions (one that contains their quotients), if the point `w` lies in `A`, so
does each point `v` at which the members of `S` that are integral at `w` are integral. -/
theorem eventually_imp (hA : IsUnionOfAffinoids A) :
    ∀ᶠ S : Finset L in atTop, ∀ w v, (∀ g ∈ S, ‖w g‖ ≤ 1 → ‖v g‖ ≤ 1) → w ∈ A → v ∈ A := by
  induction hA using latticeClosure_sup_inf_induction with
  | mem _ affinoid =>
    obtain ⟨g, h, rfl⟩ := affinoid
    obtain rfl | ne := eq_or_ne h 0
    · simp
    filter_upwards [eventually_finset_mem_atTop (g / h)] with S mem w v near
    simpa [div_le_one, ne] using near _ mem
  | sup _ _ _ _ hA hB | inf _ _ _ _ hA hB =>
    filter_upwards [hA, hB] with S hA hB w v near using .imp (hA w v near) (hB w v near)

end IsUnionOfAffinoids

/-! ### Bounded functions -/

/-- A function `g ∈ L` gives the map `v ↦ v g` from points to `Ω`. -/
instance : Algebra L (Point K Ω L → Ω) := (RingHom.pi fun v : Point K Ω L ↦ (v : L →+* Ω)).toAlgebra

@[simp] theorem smul_apply (ω : Point K Ω L → Ω) (v) : (g • ω) v = v g * ω v := rfl

variable (A) in
/-- The ring of the functions `g ∈ L` whose norms `‖v g‖` are bounded on the set of points `A`. -/
def boundedRing : Subalgebra K L :=
  (boundedFilterSubalgebra K (𝓟 A)).comap (AlgHom.pi fun v ↦ v)

theorem mem_boundedRing : g ∈ boundedRing A ↔ ∃ C, ∀ v ∈ A, ‖v g‖ ≤ C :=
  Asymptotics.isBigO_iff.trans (by simp)

/-- A root of a monic polynomial with bounded coefficients is bounded. -/
instance : IsIntegrallyClosedIn (boundedRing A) L := by
  refine Subring.isIntegrallyClosedIn_iff.2 fun g integral ↦ ?_
  obtain ⟨n, c, le⟩ := RingHom.IsIntegralElem.exists_norm_le Ω integral
  choose C bound using fun i ↦ mem_boundedRing.1 (c i).2
  exact mem_boundedRing.2 ⟨_, fun v hv ↦ (le v).trans (Finset.sum_le_sum fun i _ ↦ bound i v hv)⟩

/-! ### Integral functions -/

variable [IsUltrametricDist Ω]

variable (A) in
/-- The ring of the functions `g ∈ L` that are integral on the set of points `A`, that is, satisfy
`‖v g‖ ≤ 1` on `A`. -/
def integralRing : Subring L := ⨅ v ∈ A, (unitBall Ω).toSubring.comap (v : L →+* Ω)

theorem mem_integralRing : g ∈ integralRing A ↔ ∀ v ∈ A, ‖v g‖ ≤ 1 := by
  simp [integralRing, Subring.mem_iInf, ← NNReal.coe_le_one]

instance : IsIntegrallyClosedIn (integralRing A) L :=
  Subring.isIntegrallyClosedIn_iff.2 fun _ integral ↦ mem_integralRing.2 fun v hv ↦
    (unitBall Ω).map_mem_of_isIntegral (v : L →+* Ω) (mem_integralRing.1 ·.2 v hv) integral

/-- A bounded function is an integral one times a large constant. -/
theorem exists_smul_eq_of_bounded (hg : g ∈ boundedRing A) :
    ∃ a : K, 1 < ‖a‖ ∧ ∃ y ∈ integralRing A, a • y = g := by
  obtain ⟨C, bound⟩ := mem_boundedRing.1 hg
  obtain ⟨a, large⟩ := NormedField.exists_lt_norm K (max C 1)
  obtain ⟨C_lt, one_lt⟩ := max_lt_iff.1 large
  have pos := one_pos.trans one_lt
  refine ⟨a, one_lt, a⁻¹ • g, mem_integralRing.2 fun v hv ↦ ?_, by simp [norm_pos_iff.1 pos]⟩
  simpa [norm_smul, inv_mul_le_one₀ pos] using (bound v hv).trans C_lt.le

open scoped NNReal in
variable (A) in
/-- The maps from points to `Ω` that differ on `A` by at most `r` from a function that is integral
on `A`. They form a module over these functions. For `r = 1` they are the maps of norm at most one
on `A`. -/
def nearIntegralRing (r : ℝ≥0) : Submodule (integralRing A) (Point K Ω L → Ω) where
  carrier := {ω | ∃ g : integralRing A, ∀ v ∈ A, ‖v g - ω v‖ ≤ r}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨g, near⟩ ⟨g', near'⟩ ↦ ⟨g + g', fun v hv ↦ by
    simpa [add_sub_add_comm] using norm_add_le_of_both_le (near v hv) (near' v hv)⟩
  smul_mem' a _ := fun ⟨g, near⟩ ↦ ⟨a * g, fun v hv ↦ by
    simpa only [mul_sub, ← map_mul] using!
      norm_mul_le_of_norm_le_one (mem_integralRing.1 a.2 v hv) (near v hv)⟩

/-! ### Analytic maps -/

variable {ω : Point K Ω L → Ω}

variable (A) in
/-- The maps from points to `Ω` that are *analytic* on the set `A`: the uniform limits on `A` of
bounded functions. They form an algebra over the bounded functions. -/
def analyticOn : Subalgebra (boundedRing A) (Point K Ω L → Ω) where
  carrier := {ω | ∀ r > 0, ∃ g ∈ boundedRing A, ∀ v ∈ A, ‖v g - ω v‖ < r}
  algebraMap_mem' g r pos := ⟨g, g.2, fun v _ ↦ show ‖v g - v g‖ < r by simpa⟩
  add_mem' h h' r pos := by
    obtain ⟨⟨g, hg, near⟩, g', hg', near'⟩ := And.intro (h r pos) (h' r pos)
    refine ⟨g + g', add_mem hg hg', fun v hv ↦ ?_⟩
    simpa [add_sub_add_comm] using norm_add_lt_of_both_lt (near v hv) (near' v hv)
  mul_mem' {ω ω'} h h' r pos := by
    -- Let `max C 1` bound `ω` and `C'` bound `g'` in `g g' - ω ω' = (g - ω) g' + ω (g' - ω')`.
    obtain ⟨g₁, hg₁, near₁⟩ := h 1 one_pos
    obtain ⟨C, le⟩ := mem_boundedRing.1 hg₁
    obtain ⟨g', hg', near'⟩ := h' (r / max C 1) (by positivity)
    obtain ⟨C', le'⟩ := mem_boundedRing.1 hg'
    obtain ⟨g, hg, near⟩ := h (r / max C' 1) (by positivity)
    refine ⟨g * g', mul_mem hg hg', fun v hv ↦ ?_⟩
    have fst : ‖(v g - ω v) * v g'‖ < r := by
      grw [norm_mul, le' v hv, le_max_left C' 1, near v hv, div_mul_cancel₀ _ (by positivity)]
    have bound : ‖ω v‖ ≤ max C 1 := by
      simpa using norm_sub_le_of_both_le (le_max_of_le_left (le v hv))
        (le_max_of_le_right (near₁ v hv).le)
    have snd : ‖ω v * (v g' - ω' v)‖ < r := by
      grw [norm_mul, bound, near' v hv, mul_div_cancel₀ _ (by positivity)]
    simpa [sub_mul, mul_sub] using norm_add_lt_of_both_lt fst snd

theorem mem_analyticOn :
    ω ∈ analyticOn A ↔ ∀ r > 0, ∃ g ∈ boundedRing A, ∀ v ∈ A, ‖v g - ω v‖ < r := .rfl

/-- The values of a function `g ∈ L` that is bounded on `A` form an analytic map on `A`. -/
theorem apply_mem_analyticOn (bounded : g ∈ boundedRing A) : (fun v ↦ v g) ∈ analyticOn A :=
  algebraMap_mem _ (⟨g, bounded⟩ : boundedRing A)

end Berkovich
