import Lib.Optimal.ClosedSets.Zariski

/-!
# Defect, optimal and atypical subvarieties

This file derives the Zilber–Pink and André–Oort statements from the finiteness of optimal
subvarieties. The setting is abstract: `C` is the family of closed sets of a noetherian space `X` of
finite dimension, a subvariety is an irreducible closed set, and `Special` is a family of
subvarieties, such as the special subvarieties of a Shimura variety. The *defect* of `W` is its
codimension in its *special closure*, the least special set that contains it. A subvariety of `V` is
*optimal* if every larger subvariety of `V` has larger defect. Both statements assume that every
subvariety has a special closure (`HasSpecialClosures`).

If `V` has finitely many optimal subvarieties, then finitely many atypical subvarieties of `V`
contain all the others (`zilberPink_of_finite_isOptimal`), since each lies in one that is both
optimal and atypical. Also `V` then has finitely many maximal special subvarieties
(`HasSpecialClosures.andre_oort_of_finite_optimal`), since these are optimal. The rest of
`Lib.Optimal` uses these notions for projective models and for their quotients.

Reference: Habegger, Pila, O-minimality and certain atypical intersections, 2016, Def. 2.5, Lemma
2.7; Daw, Ren, Applications of the hyperbolic Ax-Schanuel conjecture, 2018, Def. 3.1-3.2, Rem. 3.3,
remark after Conj. 3.4.
-/

open Set

namespace Zariski

variable {A : Type} (C Special : Set A → Prop)

/-- Special sets are subvarieties, and every subvariety has a special closure. -/
structure HasSpecialClosures : Prop where
  /-- Every special set is closed and irreducible. -/
  isSubvariety : ∀ S, Special S → IsSubvariety C S
  /-- Every subvariety lies in a least special set. -/
  exists_isSpecialClosure : ∀ W, IsSubvariety C W → ∃ S, IsSpecialClosure Special W S

variable {C Special} {X V W Y S T Q : Set A}

theorem IsOptimal.isSubvariety (hW : IsOptimal C Special V W) : IsSubvariety C W := hW.1

theorem IsOptimal.subset (hW : IsOptimal C Special V W) : W ⊆ V := hW.2.1

/-- An optimal subvariety of `V` is optimal in each subset of `V` that contains it. -/
theorem IsOptimal.of_subset (hW : IsOptimal C Special V W) (hWX : W ⊆ X) (hXV : X ⊆ V) :
    IsOptimal C Special X W :=
  have ⟨subvariety, _, optimal⟩ := hW
  ⟨subvariety, hWX, fun Y hY lt le => optimal Y hY lt (le.trans hXV)⟩

/-- The defect of `W` is at most its codimension in any special set that contains it. -/
theorem defect_le (hT : Special T) (hWT : W ⊆ T) : defect C Special W ≤ dim C T - dim C W := by
  rw [defect]
  gcongr
  exact Nat.sInf_le ⟨T, hT, hWT, rfl⟩

/-- The defect of an optimal subvariety of `V` is less than the codimension of a larger subvariety
`Y` of `V` in any special set `T` that contains it. -/
theorem IsOptimal.defect_lt_codim (hW : IsOptimal C Special V W) (hY : IsSubvariety C Y)
    (lt : W ⊂ Y) (hT : Special T) (inside : Y ⊆ V ∩ T) :
    defect C Special W < dim C T - dim C Y :=
  have ⟨hYV, hYT⟩ := subset_inter_iff.1 inside
  (hW.2.2 Y hY lt hYV).trans_le (defect_le hT hYT)

variable (h : IsNoetherian C X)
include h

/-! ### Optimal subvarieties -/

/-- The defect is the codimension in the special closure. -/
theorem IsSpecialClosure.defect_eq (hS : IsSpecialClosure Special W S) :
    defect C Special W = dim C S - dim C W := by
  have least : IsLeast {m | ∃ T, Special T ∧ W ⊆ T ∧ dim C T = m} (dim C S) := by
    simpa [image, and_assoc] using Monotone.map_isLeast (fun _ _ => h.dim_mono) hS
  rw [defect, least.csInf_eq]

/-- A subvariety of `V` lies in an optimal subvariety of `V` of no larger defect. -/
theorem IsSubvariety.exists_isOptimal (hW : IsSubvariety C W) (hWV : W ⊆ V) :
    ∃ Y, IsOptimal C Special V Y ∧ W ⊆ Y ∧ defect C Special Y ≤ defect C Special W := by
  -- Take a largest subvariety of `V` above `W` of no larger defect.
  obtain ⟨Y, hWY, maximal⟩ := h.exists_maximal
    (p := fun Y => IsSubvariety C Y ∧ Y ⊆ V ∧ defect C Special Y ≤ defect C Special W)
    (fun _ => And.left) ⟨hW, hWV, le_rfl⟩
  obtain ⟨hY, hYV, le⟩ := maximal.prop
  refine ⟨Y, ⟨hY, hYV, fun Z hZ hYZ hZV => ?_⟩, hWY, le⟩
  by_contra! not_larger
  exact maximal.not_prop_of_gt hYZ ⟨hZ, hZV, not_larger.trans le⟩

/-- An optimal subvariety is a component of the intersection of `V` with its special closure. -/
theorem IsOptimal.isComponent (hW : IsOptimal C Special V W) (hS : IsSpecialClosure Special W S) :
    IsComponent C W (V ∩ S) := by
  have ⟨special, subset⟩ := hS.1
  refine maximal_iff_forall_gt.2
    ⟨⟨hW.isSubvariety, subset_inter hW.subset subset⟩, fun Y lt ⟨hY, inside⟩ => ?_⟩
  linarith [hW.defect_lt_codim hY lt special inside, hS.defect_eq h, h.dim_mono lt.le]

/-- **Zilber–Pink from optimal subvarieties.** If a subvariety `V` of a special set `S` has finitely
many optimal subvarieties, then there are finitely many atypical subvarieties of `V` in `S` such
that every atypical subvariety lies in one of them (Habegger–Pila, Lemma 2.7). -/
theorem zilberPink_of_finite_isOptimal (closures : HasSpecialClosures C Special) (hS : Special S)
    (hVS : V ⊆ S) (finite : {W | IsOptimal C Special V W}.Finite) :
    ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, IsAtypical C Special S V Q) ∧
      ∀ W, IsAtypical C Special S V W → ∃ Q ∈ 𝒬, W ⊆ Q := by
  -- An optimal `Y ⊇ W` of no larger defect is atypical for its special closure `U`.
  refine ⟨{Y | IsOptimal C Special V Y ∧ IsAtypical C Special S V Y},
    finite.subset fun _ => And.left, fun _ => And.right, ?_⟩
  rintro W ⟨T, hT, -, component, atypical : dim C V + dim C T < dim C W + dim C S⟩
  obtain ⟨hWV, hWT⟩ : W ⊆ V ∧ W ⊆ T := subset_inter_iff.mp component.subset
  obtain ⟨Y, optimal, hWY, le : defect C Special Y ≤ defect C Special W⟩ :=
    component.isSubvariety.exists_isOptimal h hWV
  obtain ⟨U, closure⟩ := closures.exists_isSpecialClosure Y optimal.isSubvariety
  have ⟨⟨hU, _⟩, least⟩ := closure
  have hUS : U ⊆ S := least ⟨hS, optimal.subset.trans hVS⟩
  have excess : dim C V + dim C U < dim C Y + dim C S := by
    linarith [closure.defect_eq h, defect_le (C := C) hT hWT]
  exact ⟨Y, ⟨optimal, U, hU, hUS, optimal.isComponent h closure, excess⟩, hWY⟩

/-! ### Maximal special subvarieties -/

/-- A maximal special subvariety of `V` is optimal. -/
theorem HasSpecialClosures.isOptimal_of_maximal (closures : HasSpecialClosures C Special)
    (hQ : IsMaximalSpecial Special V Q) : IsOptimal C Special V Q := by
  -- The defect of `Q` is zero. A larger `W` of defect zero equals its special closure `T`.
  obtain ⟨special, hQV⟩ := hQ.prop
  refine ⟨closures.isSubvariety Q special, hQV, fun W hW lt hWV => ?_⟩
  obtain ⟨T, closure⟩ := closures.exists_isSpecialClosure W hW
  have ⟨hT, hWT⟩ := closure.1
  by_contra! le
  obtain rfl : W = T := h.eq_of_dim_le hW (closures.isSubvariety T hT) hWT
    (by linarith [closure.defect_eq h, defect_le (C := C) special subset_rfl])
  exact hQ.not_prop_of_gt lt ⟨hT, hWV⟩

/-- **André–Oort from optimal subvarieties.** If `V` has finitely many optimal subvarieties, then it
has finitely many maximal special subvarieties, and every special subvariety of `V` lies in one of
them. -/
theorem HasSpecialClosures.andre_oort_of_finite_optimal (closures : HasSpecialClosures C Special)
    (finite : {W | IsOptimal C Special V W}.Finite) :
    {Q | IsMaximalSpecial Special V Q}.Finite ∧
      ∀ S, Special S → S ⊆ V → ∃ Q, IsMaximalSpecial Special V Q ∧ S ⊆ Q := by
  refine ⟨finite.subset fun _ => closures.isOptimal_of_maximal h, fun S hS hSV => ?_⟩
  obtain ⟨Q, hSQ, hQ⟩ := h.exists_maximal (p := fun S => Special S ∧ S ⊆ V)
    (fun T hT => closures.isSubvariety T hT.1) ⟨hS, hSV⟩
  exact ⟨Q, hQ, hSQ⟩

end Zariski
