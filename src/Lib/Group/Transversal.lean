import Lib.Combinatorics.CardBound

/-!
# Right transversals

This file provides coset representatives in the form needed for sums and products over cosets. A set
`T` represents the right cosets `H t` of a subgroup `H` if it is a complement of `H`
(`IsComplement H T`). Right multiplication by an element of the group permutes the cosets, and hence
the members of `T` (`IsComplement.exists_perm`). Let `Γ` and `Λ` be subgroups of a group
such that `Λ ∩ Γ` has finite index in `Γ`. Then the right cosets of `Λ ∩ Γ` in `Γ` have a finite set
of representatives that contains `1` (`exists_transversal`). An orbit of a group is a union of at
most `[G : Λ]` orbits of `Λ` (`exists_finset_smul_eq`). The results are used for automorphic forms,
Hecke correspondences and reduction theory.
-/

namespace Subgroup

variable {G : Type*} [Group G] {Γ Λ : Subgroup G}

/-- Two representatives of the same right coset are equal. -/
theorem IsComplement.eq_of_mul_inv_mem {T : Set G} (hT : IsComplement (Λ : Set G) T) {t t' : G}
    (ht : t ∈ T) (ht' : t' ∈ T) (same : t * t'⁻¹ ∈ Λ) : t = t' :=
  congrArg Subtype.val <| (isComplement_iff_existsUnique_mul_inv_mem.1 hT t).unique
    (y₁ := ⟨t, ht⟩) (y₂ := ⟨t', ht'⟩) (by simp) same

/-- Let `T` represent the right cosets of `Λ`. For each `γ` there is a permutation `τ` of `T` with
`Λ t γ = Λ (τ t)`. -/
theorem IsComplement.exists_perm {T : Set G} (hT : IsComplement (Λ : Set G) T) (γ : G) :
    ∃ τ : Equiv.Perm T, ∀ t : T, t * γ * (τ t : G)⁻¹ ∈ Λ := by
  -- Right multiplication by `γ` permutes the cosets, and `T` is in bijection with them.
  let σ : Equiv.Perm (Quotient (QuotientGroup.rightRel Λ)) :=
    Quotient.congr (.mulRight γ) <| by simp [QuotientGroup.rightRel_apply, mul_assoc]
  exact ⟨hT.rightQuotientEquiv.permCongr σ, fun t => hT.mul_inv_toRightFun_mem (t * γ)⟩

/-- If `Λ ∩ Γ` has finite index in `Γ`, its right cosets have a finite set `T ∋ 1` of
representatives. The group `Λ` need not lie in `Γ`. -/
theorem exists_transversal (Λ Γ : Subgroup G) [Λ.IsFiniteRelIndex Γ] : ∃ T : Finset Γ,
    IsComplement (Λ.subgroupOf Γ : Set Γ) T ∧ 1 ∈ T ∧ T.card = Λ.relIndex Γ := by
  obtain ⟨T, complement, one_mem⟩ := (Λ.subgroupOf Γ).exists_isComplement_right 1
  lift T to Finset Γ using complement.finite_right
  exact ⟨T, complement, one_mem, by simpa using! complement.ncard_right⟩

/-- If `Λ ∩ Γ` has finite index in `Γ`, a function that is constant on the right cosets of `Λ` has
finitely many values on `Γ`. -/
theorem finite_image_of_mul_eq [Λ.IsFiniteRelIndex Γ] {β : Type*} {φ : G → β}
    (eq : ∀ δ ∈ Λ, ∀ γ, φ (δ * γ) = φ γ) : (φ '' Γ).Finite := by
  obtain ⟨T, hT, -⟩ := Λ.exists_transversal Γ
  refine (T.finite_toSet.image fun t : Γ => φ t).subset ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨⟨δ, t⟩, same⟩ := hT.2 ⟨γ, hγ⟩
  exact ⟨t, t.2, (eq _ δ.2 t).symm.trans congr(φ $same.1)⟩

/-- **An orbit of `G` consists of at most `[G : Λ]` orbits of `Λ`.** Let `Λ` have index at most `c`.
Let the points `x a`, for `a ∈ A`, have types in a finite set `T`, such that points of the same type
lie in one orbit of `G`. Then there are at most `#T c` indices `b ∈ A` such that each `a ∈ A` has
the type of one of them with `x b = γ (x a)` for some `γ ∈ Λ`. -/
theorem exists_finset_smul_eq {X α Ω : Type*} [MulAction G X] {c : ℕ}
    (index : Λ.index ∈ Set.Icc 1 c) {A : Set α} (x : α → X) {type : α → Ω} {T : Finset Ω}
    (maps : A.MapsTo type T)
    (orbit : ∀ a ∈ A, ∀ b ∈ A, type b = type a → ∃ g : G, g • x a = x b) :
    ∃ S : Finset α, ↑S ⊆ A ∧ S.card ≤ T.card * c ∧
      ∀ a ∈ A, ∃ b ∈ S, type b = type a ∧ ∃ γ ∈ Λ, γ • x a = x b := by
  -- Fix an index `r ω` of each type `ω`, and let `g a` carry `x a` to `x (r (type a))`. Take one
  -- index for each value of the type and the coset `(g a) Λ`.
  choose r hr type_r using fun ω (occurs : ω ∈ type '' A) => occurs
  choose! g hg using fun a ha => orbit a ha _ (hr _ ⟨a, ha, rfl⟩) (type_r _ ⟨a, ha, rfl⟩)
  have : Fintype (G ⧸ Λ) := fintypeOfIndexNeZero (Nat.ne_zero_of_lt index.1)
  have records : A.MapsTo (fun a => (type a, (g a : G ⧸ Λ)))
      ↑(T ×ˢ (.univ : Finset (G ⧸ Λ))) := fun a ha => by simpa using maps ha
  obtain ⟨S, subset, card_le, represents⟩ := records.exists_finset_representatives
  refine ⟨S, subset, ?_, fun a ha => ?_⟩
  · grw [card_le, ← index.2, Finset.card_product, Λ.index_eq_card, Nat.card_eq_fintype_card,
      Finset.card_univ]
  obtain ⟨b, hb, same⟩ := represents a ha
  obtain ⟨type_eq, coset⟩ := Prod.mk.inj same
  refine ⟨b, hb, type_eq, (g b)⁻¹ * g a, QuotientGroup.eq.1 coset, ?_⟩
  simp [mul_smul, inv_smul_eq_iff, hg a ha, hg b (subset hb), type_eq]

end Subgroup
