import Lib.Optimal.FormModel.Quotient
import New.Shimura.CanonicalTower.Graph
import New.Shimura.ZilberPink.Main
import New.Shimura.ZilberPink.Quotient.BasePoint

/-!
# Zilber–Pink for every arithmetic quotient, with weights

Let `Γ \ X` be a pure Shimura variety (`Definitions.Shimura.Pure`). If a closed set `V` is cut out
by automorphic forms of weight at most `δ`, and `s` bounds the Lie algebra and the index of `Γ`,
then `V` has at most `ack 13 (δ + s + 1)` optimal subvarieties, each cut out in at most that weight
(`IsArithmetic.encard_isOptimal_le`, which is `Theorems.zilber_pink_effective`). The input is
`Model.SizeLE.familySizeLE_isOptimal`, which bounds their number and degrees by the degree of `V` in
a *model*, a projective embedding of `Λ \ X` by forms, where `Λ` consists of the elements of `Γ`
congruent to `1` modulo `3`. This file passes to `Γ \ X`, and from degrees to weights. Bounds are
terms `σ s` of an increasing sequence (`GrowthScale`); offsets such as `20000` and `10 ^ 5` are
generous sums of the steps that the lemmas add.
-/

open Set

namespace HermitianDatum

variable {n s : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {V : Set (Fin n → ℝ)}

/-- The case of a special base point. Let `σ` grow fast enough (`hσ` implies
`ack 11 (σ t) ≤ σ (t + 1)`). Let `σ s` bound `D`, its special base point and the index of `Γ`, and
let `C δ ≥ σ (δ + s + 10 ^ 5)`. Then a closed set is cut out by automorphic forms of weight at most
some `δ`; for each such `δ` it has at most `C δ` optimal subvarieties, each cut out in weight at
most `C δ`. -/
theorem IsSmallWithSpecialBasePoint.encard_isOptimal_le {Γ : Subgroup D.aut} [Γ.FiniteIndex]
    {C : ℕ → ℕ} (pointed : D.IsSmallWithSpecialBasePoint (σ s)) (hσ : σ.Absorbs (ack 11))
    (hΓ : Γ.index ≤ σ s) (le_C : ∀ δ, σ (δ + s + 10 ^ 5) ≤ C δ)
    (hV : D.IsZariskiClosed (Γ.map D.aut.subtype) V) :
    (∃ δ, D.IsCutOutInWeight (Γ.map D.aut.subtype) δ V) ∧
      ∀ δ, D.IsCutOutInWeight (Γ.map D.aut.subtype) δ V →
        {W | D.IsOptimal (Γ.map D.aut.subtype) V W}.encard ≤ C δ ∧
          ∀ W, D.IsOptimal (Γ.map D.aut.subtype) V W →
            D.IsCutOutInWeight (Γ.map D.aut.subtype) (C δ) W := by
  -- `Γ \ X` is a quotient of a small model `P`, where the theorem holds with degrees in
  -- place of weights. Each lemma adds a fixed number of steps; `10 ^ 5` exceeds their sum.
  have hid : σ.Absorbs id := hσ.id_of_ack
  -- The group `Λ` has small index, so `Λ \ X` has a small model by forms `φ` of some weight `k`.
  let Λ := Γ ⊓ D.congruenceSubgroup 3
  have dim_le : n ≤ σ.dim (s + 1) := by small [pointed.sizeLE.dim_le]
  have hΛ : Λ.index ≤ σ (s + 1 + 3) :=
    index_inf_congruenceSubgroup_le dim_le ⟨three_pos, by small⟩ (by small [hΓ])
  obtain ⟨k, r, φ, model, small⟩ : ∃ (k r : ℕ) (φ : _ → Fin r → ℂ)
      (model : D.GeneratesFormsLocally Λ k φ), model.toModel.IsSmall k σ (s + 4 + 6510) := by
    obtain ⟨k, -, models⟩ := pointed.exists_model_isSmall (hσ.of_ack_le (by norm_num))
    exact ⟨k, models (s + 4) le_self_add inf_le_right hΛ⟩
  let P := model.toModel
  let Q := P.toQuasiProjectiveModel
  let Γ' := Γ.map D.aut.subtype
  have quotient : Zariski.IsOpenQuotient D.domain Q.IsClosed (D.IsSpecialSubvariety Λ)
      (D.IsZariskiClosed Γ') (D.IsSpecial Γ') (Zariski.orbit Γ {·}) 0 :=
    model.isOpenQuotient inf_le_left
  -- A closed set is a union of orbits, so its degree in the model bounds its weight.
  have weight {W d ω} (hW : D.IsZariskiClosed Γ' W) (cut : Q.IsCutOut univ d W)
      (hω : k * d * P.Γ.relIndex Γ ≤ ω) : D.IsCutOutInWeight Γ' ω W := by
    rw [← quotient.setOf_eq hW]
    exact model.cutOutInWeight_setOf cut hω
  refine ⟨?_, fun δ cut => ?_⟩
  · -- `V` has some weight: it is closed in the model, so it has a degree.
    obtain ⟨d, degree⟩ := (quotient.isClosed_of_quotient hV).exists_isCutOut
    exact ⟨_, weight hV degree le_rfl⟩
  -- Let `V` have weight `δ`. The term `σ t` bounds both the model and the degree of `V` in it.
  let t := δ + (s + 20000)
  have size : P.SizeLE (σ t) := (small.sizeLE_model hid).of_le (by omega)
  have image : Q.SizeLE (σ t) := (small.sizeLE_toQuasiProjectiveModel hid).mono (σ.mono (by omega))
  have degree : Q.IsCutOut univ (σ t) V := by
    have cut_V : Q.IsCutOut univ (2 * δ + 1) V :=
      small.isCutOut_of_cutOutInWeight (P := P) inf_le_left cut
    have δ_le : δ ≤ σ δ := σ.strictMono.le_apply
    have degree_le : 2 * δ + 1 ≤ σ (δ + 10) := by small
    exact cut_V.mono subset_rfl (σ.le_size_of_level_le degree_le (by omega))
  -- By Zilber–Pink in the model, its optimal subvarieties there are few and of small degree.
  have upstairs : Q.FamilySizeLE (σ (t + 21)) {W | Q.IsOptimal (D.IsSpecialSubvariety P.Γ) V W}
      univ := size.familySizeLE_isOptimal hσ image degree
  -- So are those in the quotient, which are unions of the former.
  have few : Q.FamilySizeLE (σ (t + 21 + 23)) {W | D.IsOptimal Γ' V W} univ :=
    upstairs.of_isOpenQuotient hid (image.card_le.trans (by small)) quotient hV
  have bound_le : σ (t + 21 + 23) ≤ C δ := (σ.mono (by omega)).trans (le_C δ)
  refine ⟨few.encard_le.trans (mod_cast bound_le), fun W hW => ?_⟩
  -- An optimal `W` has small degree and is closed. So its weight is a product of small numbers.
  have cut_W : Q.IsCutOut univ (σ (t + 21 + 23)) W :=
    (few.small W hW).mono (subset_univ _) le_rfl
  have k_le : k ≤ σ t := σ.le_size_of_level_le small.weight_le (by omega)
  have relIndex_le : P.Γ.relIndex Γ ≤ σ t := Subgroup.relIndex_le_index.trans size.index_le
  have weight_le := calc k * σ (t + 21 + 23) * P.Γ.relIndex Γ
    _ ≤ σ (t + 200) := by small
    _ ≤ C δ := (σ.mono (by omega)).trans (le_C δ)
  exact weight hW.isSubvariety.isClosed cut_W weight_le

namespace IsArithmetic

variable {Γ : Subgroup (GL (Fin n) ℤ)} (arithmetic : D.IsArithmetic Γ)
include arithmetic

/-- **Effective Zilber–Pink** for pure Shimura varieties. Let the rank and the structure constants
of the Lie algebra and the index of `Γ` be at most `s`. A closed set is cut out by forms of weight
at most some `δ`. For each such `δ` it has at most `ack 13 (δ + s + 1)` optimal subvarieties, each
cut out in at most that weight. -/
theorem encard_isOptimal_le (size : D.toLieLattice.SizeLE s) (index_le : Γ.relIndex D.aut ≤ s)
    (hV : D.IsZariskiClosed Γ V) :
    (∃ δ, D.IsCutOutInWeight Γ δ V) ∧ ∀ δ, D.IsCutOutInWeight Γ δ V →
      {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (δ + s + 1) ∧
        ∀ W, D.IsOptimal Γ V W → D.IsCutOutInWeight Γ (ack 13 (δ + s + 1)) W := by
  -- Move the base point to a small special point.
  obtain ⟨σ, hσ, le_ack⟩ := GrowthScale.exists_absorbs_le_ack 11 13
  obtain ⟨D', same, pointed⟩ := exists_hasSameDomain_isSmallWithSpecialBasePoint hσ.id_of_ack size
  simp only [HermitianDatum.IsOptimal, same.aut_eq, same.isZariskiClosed_eq, same.isSpecial_eq,
    same.isCutOutInWeight_eq] at index_le hV ⊢
  obtain ⟨Γ₀, rfl, _, index_eq⟩ := (same.isArithmetic arithmetic).exists_eq_map
  have small : Γ₀.index ≤ σ (s + 200) :=
    (index_eq.trans_le index_le).trans (le_self_add.trans σ.strictMono.le_apply)
  -- The step `δ + s + 200 + 10 ^ 5` is below `10 ^ 19 * (δ + s + 1)`, so `σ` is below `ack 13`.
  exact pointed.encard_isOptimal_le hσ small (fun δ => le_ack (by omega)) hV

/-- **The Zilber–Pink conjecture** for pure Shimura varieties: a closed set has finitely many
optimal subvarieties. -/
theorem finite_isOptimal (hV : D.IsZariskiClosed Γ V) : {W | D.IsOptimal Γ V W}.Finite := by
  obtain ⟨g, size⟩ := D.toLieLattice.exists_sizeLE
  obtain ⟨⟨δ, cut⟩, few⟩ := arithmetic.encard_isOptimal_le (size.mono le_self_add) le_add_self hV
  exact finite_of_encard_le_coe (few δ cut).1

end IsArithmetic

end HermitianDatum
