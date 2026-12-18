import Lib.Berkovich.Basic
import Lib.Berkovich.Universal
import Lib.Field.Embedding
import Lib.StableReduction.Models.Connected
import Lib.Valuation.AbsoluteValue.NormedAlgClosed
import Lib.Valuation.Place.Conjugate

/-!
# Bounded functions on a Berkovich curve

This file proves two maximum principles for functions given piecewise on a nonarchimedean curve. Let
`K` be an algebraically closed, nontrivially normed ultrametric field of characteristic zero and `L`
an extension of transcendence degree one, not necessarily finitely generated. Points are
`K`-embeddings of `L` into an algebraically closed ultrametric field `Ω` with the same norms as `K`
and an element at which polynomials take their Gauss norm. Let finitely many maps from points to `Ω`
be given, each analytic (`analyticOn`: a uniform limit of bounded elements of `L`) on a set cut out
by weak inequalities between norms of functions (`IsUnionOfAffinoids`).

* Among their values one has the largest norm (`exists_max_of_mem_analyticOn`).
* If the sets cover the points and the maps are congruent at scale `r` on the overlaps (norms at
  most `r`, difference less than `r`), they are congruent to one constant
  (`exists_congr_const_of_mem_analyticOn`).

Both are first proved for elements of `L` (`exists_max_of_mem_boundedRing`, `exists_congr_const`),
which serve for any given precision. Finitely many of them are morphisms to the projective line from
one normal model, over the valuation ring of `K`, of a subfield of `L`. Hartogs' lemma on this model
gives the first result, and the connectedness of its special fibre the second. Both are used in
`New.Corollaries.FourTerm.FermatSeptic`.

Reference: Bosch, Güntzer, Remmert, Non-Archimedean Analysis, 1984; Berkovich 1990, Prop 2.4.4;
Zariski's connectedness theorem; cf. Baker, Payne, Rabinoff 2013, Thm 5.15.
-/

open Curve Filter FunctionField IntermediateField IsUltrametricDist TwoAdic
open NormedField (unitBall)

noncomputable section

namespace Berkovich

variable {K Ω L : Type*} (F : Type*) [NontriviallyNormedField K] [NormedField Ω] [NormedAlgebra K Ω]
  [Field L] [Algebra K L] [IsUltrametricDist K] [IsUltrametricDist Ω] [Field F] [Algebra K F]
  [Algebra F L] [IsScalarTower K F L]

/-! ### Points and constant reductions -/

/-- The ring of the point `v` in a subfield `F` of `L`: the valuation ring of the functions of `F`
that have norm at most one at `v`. -/
def Point.ring (v : Point K Ω L) : ValuationSubring F :=
  (unitBall Ω).comap ((v : L →+* Ω).comp (algebraMap F L))

variable {F} {v : Point K Ω L} {x : F}

omit [IsUltrametricDist K] [Algebra K F] [IsScalarTower K F L] in
/-- The maximal ideal of the ring of `v` consists of the functions of norm less than one at `v`. -/
theorem Point.valuation_lt_one_iff : (v.ring F).valuation x < 1 ↔ ‖v (algebraMap F L x)‖ < 1 :=
  (ValuationSubring.valuation_comap_lt_one_iff ..).trans
    NormedField.valuation.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.symm

/-- The ring of a point meets `K` in its closed unit ball. -/
theorem Point.liesOver (v : Point K Ω L) : (v.ring F).LiesOver (unitBall K) :=
  SetLike.ext fun a ↦ show ‖v (algebraMap F L _)‖ ≤ 1 ↔ ‖a‖ ≤ 1 by
    simp [← IsScalarTower.algebraMap_apply]

variable [IsAlgClosed Ω] [HasGaussPoint K Ω] [trdeg : Fact (Algebra.trdeg K L = 1)]

/-- Every constant reduction of a field `F ⊆ L` is the ring of a point (`Point.ring`). A
constant reduction is a valuation ring of `F` over that of `K` whose residue field is transcendental
over that of `K`. -/
theorem exists_ring_eq [CharZero K] (V : ConstantReduction (unitBall K) F) :
    ∃ v : Point K Ω L, v.ring F = V.ring := by
  -- `V` is a Gauss point of some `z`. Embed `F` by sending `z` to the Gauss point of `Ω`, and
  -- extend the embedding to `L`, which is algebraic over `F`.
  obtain ⟨z, gauss⟩ := V.exists_isGaussFamily
  obtain ⟨w, generic⟩ := HasGaussPoint.exists_isGaussFamily (K := K) (Ω := Ω)
  have basis : IsTranscendenceBasis K fun _ : Unit ↦ algebraMap F L z :=
    ((transcendental_algebraMap_iff (algebraMap F L).injective).2
      (gauss.algebraicIndependent.transcendental ())).isTranscendenceBasis Unit trdeg.out
  obtain ⟨χ, -, eq : (unitBall Ω).comap (χ : F →+* Ω) = V.ring.valuation.valuationSubring⟩ :=
    gauss.exists_algHom_comp_eq_and_comap_eq (.of_comp_algebraMap (A' := L) basis) generic
      (by simp [V.ring.valuation_le_one_iff, V.algebraMap_mem_iff, ← NNReal.coe_le_one])
  have : Algebra.IsAlgebraic F L := basis.isAlgebraic_iff.2 fun _ ↦ isAlgebraic_algebraMap z
  obtain ⟨v, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L) χ
  exact ⟨v, eq.trans V.ring.valuationSubring_valuation⟩

/-! ### Functions given piecewise -/

variable [IsAlgClosed K] {ι : Type*} [Finite ι] {A : ι → Set (Point K Ω L)}
  (affinoid : ∀ i, IsUnionOfAffinoids (A i))
include affinoid

omit [IsAlgClosed Ω] [HasGaussPoint K Ω] in
/-- **Finitely many functions and affinoids come from one model.** Let the function `g i` be
integral on the finite union of affinoids `A i`. The `g i` lie in a function field `F ⊆ L` that has
a model `M` (a normal curve over the unit ball of `K`) with this property. If `w` lies in `A i`,
then `g i` lies in the local ring of `M` at the centre of `w`, and each point `v` at which that
local ring is integral lies in `A i`. -/
theorem exists_model_mem_localRing {g : ι → L} (integral : ∀ i, g i ∈ integralRing (A i)) :
    ∃ (F : IntermediateField K L) (_ : IsFunctionField K F) (M : Model (unitBall K) F) (y : ι → F),
      (↑) ∘ y = g ∧ ∀ i, ∀ w ∈ A i, y i ∈ M.localRing (w.ring F) ∧
        ∀ v : Point K Ω L, (M.localRing (w.ring F) : Set F) ⊆ v.ring F → v ∈ A i := by
  -- Let the finite set `S` define the `A i` and hold the `g i` and a nonconstant function `s`.
  obtain ⟨s, hs⟩ := (trdeg_ne_zero_iff.1 (trdeg.out.trans_ne one_ne_zero)).transcendental
  obtain ⟨S, s_mem, g_mem, defines⟩ := ((eventually_finset_mem_atTop s).and <|
    (eventually_all.2 fun i ↦ eventually_finset_mem_atTop (g i)).and
      (eventually_all.2 fun i ↦ (affinoid i).eventually_imp)).exists
  let F := adjoin K (S : Set L)
  let x (f : S) : F := ⟨f, subset_adjoin K _ f.2⟩
  have basis : IsTranscendenceBasis K fun _ : Unit ↦ x ⟨s, s_mem⟩ :=
    .of_comp_algebraMap (A' := L) (hs.isTranscendenceBasis Unit trdeg.out)
  have : IsFunctionField K F :=
    .of_trdeg_eq_one (by simpa using basis.lift_cardinalMk_eq_trdeg.symm)
  -- On the model of all members of `S` each is regular where it is integral.
  let M := Model.ofFamily (unitBall K) x ⟨_, basis.1.transcendental ()⟩
  have regular (f : S) (w : Point K Ω L) (le : ‖w f‖ ≤ 1) : x f ∈ M.localRing (w.ring F) :=
    Model.mem_localRing_ofFamily f le
  refine ⟨F, ‹_›, M, fun i ↦ x ⟨_, g_mem i⟩, rfl, fun i w hw ↦ ⟨?_, fun v near ↦ ?_⟩⟩
  · exact regular _ w (mem_integralRing.1 (integral i) w hw)
  · exact defines i w v (fun f hf le ↦ near (regular ⟨f, hf⟩ w le)) hw

variable [CharZero K]

/-- **Maximum modulus principle.** Let finitely many functions `g i` be bounded on finite unions of
affinoids `A i`, and let one of their values there not be zero. Then one has the largest norm. -/
theorem exists_max_of_mem_boundedRing {g : ι → L} (bounded : ∀ i, g i ∈ boundedRing (A i)) {i₁ v₁}
    (mem : v₁ ∈ A i₁) (pos : 0 < ‖v₁ (g i₁)‖) :
    ∃ i, ∃ v ∈ A i, ∀ j, ∀ w ∈ A j, ‖w (g j)‖ ≤ ‖v (g i)‖ := by
  -- Write `g i = β i • y i`, where `y i` is integral, and take a model for the `y i` and `A i`.
  choose β _ y integral (eq : ∀ i, β i • y i = g i) using
    fun i ↦ exists_smul_eq_of_bounded (bounded i)
  obtain rfl := funext eq
  obtain ⟨F, _, M, y, rfl, model⟩ := exists_model_mem_localRing affinoid integral
  choose (regular : ∀ i, ∀ w ∈ A i, y i ∈ M.localRing (w.ring F)) inside using model
  -- Let `‖a‖` be the largest norm at `v₁` and at points `v V` with the rings of the components.
  choose v (hv : ∀ V, (v V).ring F = V.ring) using
    exists_ring_eq (K := K) (Ω := Ω) (L := L) (F := F)
  let S := {p ∈ Set.univ ×ˢ insert v₁ (v '' M.components) | p.2 ∈ A p.1}
  obtain ⟨⟨i, v₀⟩, hv₀, largest⟩ := S.exists_max_image (fun p ↦ ‖p.2 (β p.1 • y p.1)‖)
    (.sep (Set.toFinite _) _) ⟨(i₁, v₁), by simp [S, mem]⟩
  obtain ⟨a, eq⟩ : ∃ a : K, ‖a‖ = ‖v₀ (β i • y i)‖ := HasGaussPoint.exists_norm_eq _
  replace pos : 0 < ‖a‖ := eq ▸ pos.trans_le (largest (i₁, v₁) (by simp [S, mem]))
  -- The function `g j / a` has no pole through the centre of `w`, so it is regular there by
  -- Hartogs' lemma.
  refine ⟨i, v₀, hv₀.2, fun j w hw ↦ ?_⟩
  have mem_ring {x : Point K Ω L} : a⁻¹ • β j • y j ∈ x.ring F ↔ ‖x (β j • y j)‖ ≤ ‖a‖ :=
    show ‖x (a⁻¹ • β j • y j)‖ ≤ 1 ↔ _ by simp [norm_smul, inv_mul_le_one₀ pos]
  suffices a⁻¹ • β j • y j ∈ M.localRing (w.ring F) from
    (mem_ring.1 (Model.localRing_subset w.liesOver this)).trans_eq eq
  refine Model.mem_localRing_of_no_poles w.liesOver (fun V hV near ↦ ?_) fun Q near ↦ ?_
  · -- It is integral on each component `V` through the centre, by the choice of `a`.
    have mem_A : v V ∈ A j := inside j w hw _ (by rwa [hv])
    rw [← hv, mem_ring, eq]
    exact largest (j, v V) ⟨⟨trivial, .inr ⟨V, hV, rfl⟩⟩, mem_A⟩
  · -- It is regular at each place `Q` of `F / K` through the centre, as `y j` is.
    have no_pole : y j ∈ Q.ring := near (regular j w hw)
    grw [Q.mem_ring_iff, Q.valuation_smul_le, Q.valuation_smul_le, Q.mem_ring_iff.1 no_pole]

/-- **Liouville's theorem on the reduction.** Let finitely many finite unions of affinoids `A i`
cover the points. Let the functions `g i` be integral on `A i` and have the same residue on the
overlaps (they are congruent at scale `1`). Then they have the residue of one constant. -/
theorem exists_congr_const (cover : ∀ v, ∃ i, v ∈ A i) {g : ι → L}
    (agree : ∀ i j v, v ∈ A i → v ∈ A j → CongruentAtScale 1 (v (g i)) (v (g j))) :
    ∃ a : K, ∀ i, ∀ v ∈ A i, CongruentAtScale 1 (algebraMap K Ω a) (v (g i)) := by
  -- On some model `g i = y i` is regular at the centres of the points of `A i`. Let the point `v V`
  -- have the ring of `V` and lie in `A (k V)`.
  have integral (i) : g i ∈ integralRing (A i) :=
    mem_integralRing.2 fun v hv ↦ (agree i i v hv hv).norm_le
  obtain ⟨F, _, M, y, rfl, model⟩ := exists_model_mem_localRing affinoid integral
  choose regular inside using model
  choose v hv using exists_ring_eq (K := K) (Ω := Ω) (L := L) (F := F)
  choose k hk using fun V ↦ cover (v V)
  -- If `V` passes through the centre of a point of `A i`, then `y i` and `y (k V)` agree on `V`.
  have same {i w} (hw : w ∈ A i) (V : ConstantReduction (unitBall K) F)
      (through : (M.localRing (w.ring F) : Set F) ⊆ V.ring) : V.red (y i) = V.red (y (k V)) := by
    have mem : y (k V) ∈ V.ring := (hv V).le (agree _ _ _ (hk V) (hk V)).norm_le
    rw [V.red_eq_red_iff (through (regular i w hw)) mem, V.norm_lt_one_iff]
    rw [← hv] at through ⊢
    simpa [Point.valuation_lt_one_iff] using
      (agree i _ _ (inside i w hw _ through) (hk V)).norm_sub_lt
  have ne_top : unitBall K ≠ ⊤ :=
    fun top ↦ (NormedField.exists_one_lt_norm K).elim fun _ large ↦ large.not_ge (top.ge trivial)
  -- Each closed point is the centre of some `v U`, so near it these reductions lift to `y (k U)`.
  -- Hence they are one constant `a`.
  have lifts (b : Branch (unitBall K) F) :
      ∃ s ∈ M.point b, ∀ c ∈ M.branchesAt (M.point b), c.1.red s = c.1.red (y (k c.1)) := by
    obtain ⟨U, centre⟩ := M.exists_localRing_eq_point b ne_top
    rw [← hv] at centre
    exact ⟨y (k U), centre.le (regular _ _ (hk U)), fun c hc ↦
      same (hk U) c.1 fun _ mem ↦ M.mem_ring_of_mem_point hc (centre.le mem)⟩
  obtain ⟨a, constant⟩ := M.exists_eq_const_of_locally_lifts (x := fun V ↦ V.red (y (k V))) lifts
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  -- The centre of `w` lies on a component `V`. There `a - y i` vanishes, so it vanishes at `w`.
  refine ⟨a, fun i w hw ↦ ⟨(agree i i w hw hw).norm_le, ?_⟩⟩
  obtain ⟨V, hV, through⟩ := M.exists_localRing_subset w.liesOver
  have mem : algebraMap _ F a - y i ∈ M.localRing (w.ring F) :=
    sub_mem (algebraMap_mem ..) (regular i w hw)
  have on_component : V.ring.valuation (algebraMap _ F a - y i) < 1 := by
    rw [← V.norm_lt_one_iff,
      ← V.red_eq_red_iff (through (algebraMap_mem ..)) (through (regular i w hw)),
      same hw V through, constant V hV, V.red_algebraMap]
  rw [← w.commutes, ← map_sub]
  exact Point.valuation_lt_one_iff.1
    ((Model.dominates_localRing w.liesOver).valuation_lt_one_of_subset through mem on_component)

/-! ### Limits of functions -/

variable {ω : ι → Point K Ω L → Ω} (analytic : ∀ i, ω i ∈ analyticOn (A i))
include analytic

/-- **Maximum principle.** Let finitely many maps `ω i` be analytic on finite unions of affinoids
`A i`, not all empty. Then among all values of the `ω i` on the `A i` one has the largest norm. -/
theorem exists_max_of_mem_analyticOn (nonempty : ∃ i v, v ∈ A i) :
    ∃ i, ∃ v ∈ A i, ∀ j, ∀ w ∈ A j, ‖ω j w‖ ≤ ‖ω i v‖ := by
  by_cases! zero : ∀ i, ∀ v ∈ A i, ‖ω i v‖ ≤ 0
  · exact nonempty.imp fun _ ↦ .imp fun _ mem ↦
      ⟨mem, fun j w hw ↦ (zero j w hw).trans (norm_nonneg _)⟩
  -- Let `ω i₁ v₁ ≠ 0`, and let each `ω j` be within less than its norm of a function `g j`.
  obtain ⟨i₁, v₁, mem, pos⟩ := zero
  choose g bounded close using fun j ↦ mem_analyticOn.1 (analytic j) _ pos
  have same : ‖v₁ (g i₁)‖ = ‖ω i₁ v₁‖ := norm_eq_of_norm_sub_lt (close i₁ v₁ mem)
  obtain ⟨i, v, hv, largest⟩ := exists_max_of_mem_boundedRing affinoid bounded mem (by rwa [same])
  -- At the scale of the largest value of the `g j` they are congruent to the `ω j`.
  have congr {j w} (hw : w ∈ A j) : CongruentAtScale ‖v (g i)‖ (ω j w) (w (g j)) :=
    ⟨largest j w hw, by grw [norm_sub_rev, close j w hw, ← same, largest i₁ v₁ mem]⟩
  refine ⟨i, v, hv, fun j w hw ↦ ?_⟩
  rw [(congr hv).norm_eq rfl]
  exact (congr hw).symm.norm_le

/-- **Liouville's theorem modulo smaller terms.** Let finitely many finite unions of affinoids `A i`
cover the points, and let `ω i` be analytic on `A i`. Suppose that the `ω i` have norm at
most `r` and differ by less than `r` on the overlaps (`CongruentAtScale`). Then one constant `c ∈ K`
satisfies `‖c - ω i v‖ < r` for all `v` in `A i`. -/
theorem exists_congr_const_of_mem_analyticOn (cover : ∀ v, ∃ i, v ∈ A i) {r : ℝ}
    (agree : ∀ i j v, v ∈ A i → v ∈ A j → CongruentAtScale r (ω i v) (ω j v)) :
    ∃ c : K, ∀ i, ∀ v ∈ A i, CongruentAtScale r (algebraMap K Ω c) (ω i v) := by
  -- If all values are smaller than `r`, take zero. Otherwise `r` is the norm of a constant `β`.
  by_cases! small : ∀ i, ∀ v ∈ A i, ‖ω i v‖ < r
  · exact ⟨0, fun i v hv ↦ ⟨(small i v hv).le, by simpa using small i v hv⟩⟩
  obtain ⟨i, u, hu, large⟩ := small
  obtain ⟨β, rfl⟩ : ∃ β : K, ‖β‖ = r :=
    (agree i i u hu hu).norm_le.antisymm large ▸ HasGaussPoint.exists_norm_eq (ω i u)
  have pos : 0 < ‖β‖ := (agree i i u hu hu).pos
  -- Let `ω i` be congruent to a function `β y i`. Dividing by `β`, the `y i` are congruent at scale
  -- `1` on the overlaps.
  choose g _ near using fun i ↦ mem_analyticOn.1 (analytic i) _ pos
  obtain ⟨y, rfl⟩ : ∃ y, β • y = g := ⟨_, smul_inv_smul₀ (norm_pos_iff.1 pos) g⟩
  have close {i v} (hv : v ∈ A i) : CongruentAtScale ‖β‖ (v (β • y i)) (ω i v) :=
    ⟨(agree i i v hv hv).norm_le, near i v hv⟩
  have overlap (i j v) (hi : v ∈ A i) (hj : v ∈ A j) :
      CongruentAtScale 1 (v (y i)) (v (y j)) := by
    have scaled := ((close hi).trans (agree i j v hi hj)).trans (close hj).symm
    simpa [Algebra.smul_def, norm_pos_iff.1 pos] using
      scaled.const_mul (z := algebraMap K Ω β⁻¹) one_pos (by simp [inv_mul_le_one])
  -- So they are congruent to a constant `a`, and the `ω i` to `β a`.
  obtain ⟨a, constant⟩ := exists_congr_const affinoid cover overlap
  refine ⟨β * a, fun i v hv ↦ .trans ?_ (close hv)⟩
  simpa [Algebra.smul_def] using (constant i v hv).const_mul (z := algebraMap K Ω β) pos (by simp)

end Berkovich
