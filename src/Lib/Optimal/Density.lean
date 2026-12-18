import Lib.Optimal.Defect

/-!
# The density forms of the Zilber–Pink and André–Oort conjectures

In a noetherian space with special closures, the finiteness of optimal subvarieties gives Pink's
form of the Zilber–Pink conjecture and the usual form of the André–Oort conjecture. Used in
`Theorems.ZilberPink`.

Reference: Habegger, Pila, O-minimality and certain atypical intersections, 2016, §2.
-/

namespace Zariski

variable {A : Type} {C Special : Set A → Prop} {X V S : Set A}

/-- **Pink's form.** Let `S` be the special closure of a subvariety `V` with finitely many optimal
subvarieties. The intersections of `V` with the special `T ⊆ S` of codimension greater than `dim V`
lie in a proper closed subset of `V`, the union of the maximal atypical subvarieties. -/
theorem not_dense_of_finite_isOptimal (h : IsNoetherian C X)
    (closures : HasSpecialClosures C Special) (hV : IsSubvariety C V)
    (generic : IsSpecialClosure Special V S) (finite : {W | IsOptimal C Special V W}.Finite) :
    ∃ Z, C Z ∧ Z ⊂ V ∧ ∀ T, Special T → T ⊆ S → dim C V + dim C T < dim C S → V ∩ T ⊆ Z := by
  obtain ⟨𝒬, fin, atyp, cover⟩ :=
    zilberPink_of_finite_isOptimal h closures generic.1.1 generic.1.2 finite
  have closed : ∀ Q ∈ 𝒬, C Q := fun Q hQ ↦
    have ⟨_, _, _, comp, _⟩ := atyp Q hQ
    comp.isSubvariety.isClosed
  refine ⟨⋃₀ 𝒬, h.sUnion fin closed, ⟨fun p ⟨Q, hQ, hp⟩ ↦ ?_, fun sub ↦ ?_⟩,
    fun T hT le lt p hp ↦ ?_⟩
  · obtain ⟨_, _, _, comp, _⟩ := atyp Q hQ
    exact (comp.1.2 hp).1
  · obtain ⟨Q, hQ, le⟩ := h.exists_subset_of_subset_sUnion hV fin closed sub
    obtain ⟨T, hT, -, comp, lt⟩ := atyp Q hQ
    have := h.dim_mono (generic.2 ⟨hT, fun p hp ↦ (comp.1.2 (le hp)).2⟩)
    have := h.dim_mono (fun p hp ↦ (comp.1.2 hp).1 : Q ⊆ V)
    omega
  · obtain ⟨Y, comp, hY⟩ :=
      h.exists_isComponent_mem (h.inter _ _ hV.1 (closures.isSubvariety T hT).1) hp
    obtain ⟨Q, hQ, sub⟩ := cover Y ⟨T, hT, le, comp, by omega⟩
    exact ⟨Q, hQ, sub hY⟩

/-- **André–Oort.** A subvariety with finitely many optimal subvarieties, in which the special
points are dense, is special: it lies in the union of its maximal special subvarieties. -/
theorem special_of_dense (h : IsNoetherian C X) (closures : HasSpecialClosures C Special)
    (hV : IsSubvariety C V) (finite : {W | IsOptimal C Special V W}.Finite)
    (dense : ∀ Z, C Z → (∀ P, Special P → dim C P = 0 → P ⊆ V → P ⊆ Z) → V ⊆ Z) : Special V := by
  obtain ⟨fin, cover⟩ := closures.andre_oort_of_finite_optimal h finite
  have closed : ∀ Q ∈ {Q | IsMaximalSpecial Special V Q}, C Q :=
    fun Q hQ ↦ (closures.isSubvariety Q hQ.1.1).1
  obtain ⟨Q, hQ, le⟩ := h.exists_subset_of_subset_sUnion hV fin closed <|
    dense _ (h.sUnion fin closed) fun P hP _ sub p hp ↦
      have ⟨Q, hQ, le⟩ := cover P hP sub
      ⟨Q, hQ, le hp⟩
  exact le.antisymm hQ.1.2 ▸ hQ.1.1

end Zariski
