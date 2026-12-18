import Lib.Field.Ultraproduct
import Lib.Valuation.Extension.Basic

/-!
# Valuation rings of an ultraproduct

This file constructs valuation rings of an ultraproduct of fields. If the fields carry balls that
behave like the discs `|x| ≤ n`, the bounded families form a valuation ring
(`Ultrafilter.subringOfBalls`), as the finite hyperreal numbers do. Examples are the ultraproduct of
valuation rings and, for normed fields, the finite numbers (`finiteNumbers`). Such rings
turn statements about all valuation rings into bounds that hold uniformly at all places: a sequence
of worse and worse places would give a valuation ring at which the statement fails. Inequalities
between valuations pass to the ultraproduct and back (`valuation_classOf_le_iff`). The file is used
in `Lib.NumberField.Place.Limit`, `Lib.GeometricField.Reduction` and
`Lib.Complex.Germ.Ultrapower`.
-/

open Filter Ultrafilter.Ultraproduct

noncomputable section

/-- If each ultrafilter on `I` contains one of the sets `s a`, then finitely many of these sets
cover `I`. -/
theorem Ultrafilter.exists_finset_cover {I α : Type*} {s : α → Set I}
    (mem : ∀ U : Ultrafilter I, ∃ a, s a ∈ U) : ∃ S : Finset α, ∀ i, ∃ a ∈ S, i ∈ s a := by
  obtain ⟨S, cover⟩ := isCompact_univ.elim_finite_subcover (fun a ↦ {U : Ultrafilter I | s a ∈ U})
    (fun a ↦ ultrafilter_isOpen_basic (s a)) fun U _ ↦ Set.mem_iUnion.2 (mem U)
  exact ⟨S, fun i ↦ by simpa using cover (Set.mem_univ (pure i))⟩

variable {ι κ : Type*} {K : ι → Type*} [∀ i, Field (K i)]

namespace Ultrafilter

variable (U : Ultrafilter ι) {a : ∀ i, K i}

/-- The valuation ring of the ultraproduct formed by the classes of the families `a` for which there
is one radius `n` with `a i ∈ B n i` for `U`-almost all `i`. The sets `B n i` behave like balls of
radius `n`: for some radius each element or its inverse lies in the ball (`total`), and the products
and differences of the elements of two balls lie in a third (`closed`), with radii that do not
depend on `i`. The model is `B C i = {a | ‖a‖ ≤ C}` for normed fields and real `C`. -/
def subringOfBalls (B : κ → ∀ i, Set (K i)) (total : ∃ n, ∀ i a, a ∈ B n i ∨ a⁻¹ ∈ B n i)
    (closed : ∀ m n, ∃ r, ∀ i, ∀ a ∈ B m i, ∀ b ∈ B n i, a * b ∈ B r i ∧ a - b ∈ B r i) :
    ValuationSubring (U.Product K) :=
  -- The bounded families form a subring `A` of the product. Take its image.
  let S : Set (∀ i, K i) := {a | ∃ n, ∀ᶠ i in U, a i ∈ B n i}
  have mem_or_inv_mem (a) : a ∈ S ∨ a⁻¹ ∈ S := total.elim fun n hn ↦
    (eventually_or.1 (.of_forall fun i ↦ hn i (a i))).imp (⟨n, ·⟩) (⟨n, ·⟩)
  have mul_sub_mem {a b} : a ∈ S → b ∈ S → a * b ∈ S ∧ a - b ∈ S := fun ⟨m, ha⟩ ⟨n, hb⟩ ↦ by
    obtain ⟨r, hr⟩ := closed m n
    exact (eventually_and.1 ((ha.and hb).mono fun i hi ↦ hr i _ hi.1 _ hi.2)).imp (⟨r, ·⟩) (⟨r, ·⟩)
  have one_mem : 1 ∈ S := by simpa using mem_or_inv_mem 1
  let A : Subring (∀ i, K i) :=
    { AddSubgroup.ofSub S ⟨1, one_mem⟩
        fun a ha b hb ↦ sub_eq_add_neg a b ▸ (mul_sub_mem ha hb).2 with
      one_mem' := one_mem
      mul_mem' ha hb := (mul_sub_mem ha hb).1 }
  .ofSubring (A.map U.classOf) <| (classOf_surjective U).forall.2 fun a ↦
    (mem_or_inv_mem a).imp (⟨a, ·, rfl⟩) (⟨a⁻¹, ·, rfl⟩)

variable {U} in
/-- The class of a family lies in `subringOfBalls` if and only if almost all its terms lie in balls
of one radius. -/
theorem classOf_mem_subringOfBalls {B : κ → ∀ i, Set (K i)} {total closed} :
    U.classOf a ∈ U.subringOfBalls B total closed ↔ ∃ n, ∀ᶠ i in U, a i ∈ B n i := by
  refine ⟨fun ⟨b, ⟨n, mem⟩, class_eq⟩ ↦ ⟨n, ?_⟩, (⟨a, ·, rfl⟩)⟩
  filter_upwards [classOf_eq_iff.1 class_eq, mem] with i eq mem
  rwa [← eq]

/-! ### The ultraproduct of valuation rings -/

/-- The ultraproduct of the valuation rings `V i`, as a valuation ring of the ultraproduct of the
fields: the classes of the families with `a i ∈ V i` for `U`-almost all `i`. -/
def ultraproductSubring (V : ∀ i, ValuationSubring (K i)) : ValuationSubring (U.Product K) :=
  U.subringOfBalls (fun (_ : Unit) i ↦ V i)
    (total := ⟨(), fun i ↦ (V i).mem_or_inv_mem⟩)
    (closed := fun _ _ ↦ ⟨(), fun _ _ ha _ hb ↦ ⟨mul_mem ha hb, sub_mem ha hb⟩⟩)

variable {U} in
/-- The class of a family lies in the ultraproduct of the `V i` if and only if almost all its terms
`a i` lie in `V i`. -/
theorem classOf_mem_ultraproductSubring {V : ∀ i, ValuationSubring (K i)} :
    U.classOf a ∈ U.ultraproductSubring V ↔ ∀ᶠ i in U, a i ∈ V i := by
  simp [ultraproductSubring, classOf_mem_subringOfBalls]

variable {U} in
/-- **Łoś's theorem for valuations**: two classes compare under the ultraproduct of the valuations
`v i` as almost all their terms do. -/
theorem valuation_classOf_le_iff {Γ : ι → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    (v : ∀ i, Valuation (K i) (Γ i)) {b : ∀ i, K i} :
    letI O := U.ultraproductSubring fun i ↦ (v i).valuationSubring
    O.valuation (U.classOf a) ≤ O.valuation (U.classOf b) ↔
      ∀ᶠ i in U, v i (a i) ≤ v i (b i) := by
  -- Both sides say that `a i = z i * b i` with `z i` integral, for some `z` and almost all `i`.
  let V (i) := (v i).valuationSubring
  calc _ ↔ ∃ z ∈ U.ultraproductSubring V, z * U.classOf b = U.classOf a := by
        simp [ValuationSubring.valuation_le_iff, V]
    _ ↔ ∃ z : ∀ i, K i, ∀ᶠ i in U, z i ∈ V i ∧ z i * b i = a i := by
      simp [(classOf_surjective U).exists, classOf_mem_ultraproductSubring, ← map_mul,
        classOf_eq_iff]
    _ ↔ ∀ᶠ i in U, ∃ z ∈ V i, z * b i = a i := by simp only [skolem]
    _ ↔ _ := eventually_congr <| .of_forall fun i ↦ (v i).le_iff_exists_mul_eq.symm

/-! ### Finite numbers -/

variable {K : ι → Type*} [∀ i, NormedField (K i)] {a : ∀ i, K i}

/-- The finite numbers in an ultraproduct of normed fields: the valuation ring formed by the classes
of the families that are bounded along `U`. It is the analogue of the ring of finite hyperreal
numbers. -/
def finiteNumbers : ValuationSubring (U.Product K) :=
  U.subringOfBalls (fun (C : ℝ) i ↦ {a | ‖a‖ ≤ C})
    (total := ⟨1, fun i a ↦ (le_total ‖a‖ 1).imp_right fun one_le ↦ by
      simpa using inv_le_one_of_one_le₀ one_le⟩)
    (closed := fun C D ↦ ⟨max (C * D) (C + D), fun i a ha b hb ↦
      ⟨(norm_mul_le_of_le ha hb).trans (le_max_left ..),
        (norm_sub_le_of_le ha hb).trans (le_max_right ..)⟩⟩)

variable {U} in
/-- A class is finite if and only if one constant bounds the norms of almost all its terms. -/
theorem classOf_mem_finiteNumbers_iff_norm_le :
    U.classOf a ∈ U.finiteNumbers ↔ ∃ C, ∀ᶠ i in U, ‖a i‖ ≤ C :=
  classOf_mem_subringOfBalls

end Ultrafilter
