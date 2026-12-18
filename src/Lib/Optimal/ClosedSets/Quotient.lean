import Lib.Group.Transversal
import Lib.Optimal.Defect

/-!
# Subvarieties of an open quotient

This file compares the subvarieties of a noetherian space `X` with those of a quotient, such as
`Γ \ X` for a model of `Γ₀ \ X` with `Γ₀ ≤ Γ` of finite index, or a further quotient by a torus.
Everything is a subset of `X`. The space is divided into *fibres* `F p`, whose components have
dimension `r`, and the closed sets `C'` of the quotient are the unions of fibres in the family `C`
of closed sets. We assume that the quotient map is open, and that unions of fibres for which Krull's
theorem holds cut out the closed sets of the quotient (`IsOpenQuotient`). We also assume that the
special sets of the quotient have special components and are saturations of special sets by fibres,
and that a special set that contains a component of a fibre has a special saturation, of no larger
dimension.

Let `Z` be a subvariety of the quotient and `W` a component of `Z` in the space. Then `W` dominates
`Z` (`subset_of_isComponent`), and its codimension in a larger subvariety is at most that of `Z`
(`dim_add_dim_le`). So dimensions drop by `r` in the quotient (`dim_add`), and the defect of `W`,
the codimension in the least special set, is at most that of `Z`. Hence `W` is optimal if `Z` is,
that is, of smaller defect than all larger subvarieties of a given closed set
(`isOptimal_of_isComponent`). This changes the group in Zilber–Pink statements.

Reference: Mumford, The red book of varieties and schemes, I §8 (dimension of fibres); Barroero,
Dill, Distinguished categories and the Zilber-Pink conjecture, 2021, Lemmas 10.5, 10.6.
-/

open Set Pointwise

namespace Zariski

variable {A : Type} {X V W Y Z S T : Set A} {C Special C' Special' : Set A → Prop} {p : A}

/-- Let the closed sets `C` form a Noetherian topology on `X`. Let `Λ ≤ Γ` have finite index, and
let the sets `Λ γ S`, `γ ∈ Γ`, be subvarieties with a property `P`. Then their union `Γ S` is
closed, and each of its components has the property. -/
theorem IsNoetherian.isUnionOf_orbit {G : Type} [Group G] [MulAction G A]
    {Γ Λ : Subgroup G} [Λ.IsFiniteRelIndex Γ] (h : IsNoetherian C X) (le : Λ ≤ Γ) {P : Set A → Prop}
    (piece : ∀ γ ∈ Γ, IsSubvariety C (orbit Λ (γ • S)) ∧ P (orbit Λ (γ • S))) :
    IsUnionOf C P (orbit Γ S) := by
  -- The set `Λ γ S` depends only on the coset `Λ γ`. So there are finitely many, and each component
  -- is one of them.
  let 𝒞 := (fun γ : G ↦ orbit Λ (γ • S)) '' Γ
  have finite : 𝒞.Finite := Subgroup.finite_image_of_mul_eq fun δ hδ γ => by
    simpa [mul_smul] using orbit_image hδ (W := γ • S)
  have union : orbit Γ S = ⋃₀ 𝒞 :=
    calc orbit Γ S = orbit Λ (orbit Γ S) :=
          (orbit_eq_self_iff.2 fun _ hγ => mapsTo_orbit (le hγ)).symm
      _ = ⋃₀ 𝒞 := by simp only [𝒞, sUnion_image, ← smul_iUnion₂, iUnion_smul_set]
  have closed : ∀ Y ∈ 𝒞, C Y := forall_mem_image.2 fun γ hγ => (piece γ hγ).1.isClosed
  rw [union]
  refine ⟨h.sUnion finite closed, fun Y hY => ?_⟩
  obtain ⟨_, ⟨γ, hγ, rfl⟩, subset⟩ :=
    h.exists_subset_of_subset_sUnion hY.isSubvariety finite closed hY.subset
  obtain ⟨subvariety, property⟩ := piece γ hγ
  rwa [hY.eq_of_le ⟨subvariety, subset_sUnion_of_mem ⟨γ, hγ, rfl⟩⟩ subset]

variable (X C Special C' Special') in
/-- The closed sets `C'` and special sets `Special'` describe a quotient of the noetherian space `X`
with closed sets `C` and special sets `Special`. The quotient map is open, respects special sets,
and its fibre `F p` through `p` has pure dimension `r`. For a map `Γ₀ \ X → Γ \ X` of arithmetic
quotients, with the closed sets of both pulled back to `X`, the fibres are the orbits of `Γ` and
`r = 0`. -/
structure IsOpenQuotient (F : A → Set A) (r : ℕ) : Prop extends IsNoetherian C X,
    HasSpecialClosures C Special where
  /-- A point lies in its fibre. -/
  self_mem : ∀ p, p ∈ F p
  /-- To lie in the fibre of another point is a symmetric relation. -/
  mem_symm : ∀ {p q}, q ∈ F p → p ∈ F q
  /-- The fibres are closed, and their components have dimension `r`. -/
  isUnionOf_fibre : ∀ p ∈ X, IsUnionOf C (dim C · = r) (F p)
  /-- The quotient map is open: the fibres in a closed set form a closed set of the quotient. -/
  isClosed_setOf : ∀ Y, C Y → C' {p | F p ⊆ Y}
  /-- Hypersurfaces that are unions of fibres cut out the closed sets of the quotient. -/
  exists_isHypersurface : ∀ {W}, C' W → W ⊆ X ∧ ∀ q ∈ X, q ∉ W →
    ∃ H, IsHypersurface C H ∧ (∀ p ∈ H, F p ⊆ H) ∧ W ⊆ H ∧ q ∉ H
  /-- A special set of the quotient is closed with special components, and is the union of the
  fibres through a special set. -/
  of_special : ∀ T, Special' T → IsUnionOf C Special T ∧ ∃ S, Special S ∧ T = ⋃ p ∈ S, F p
  /-- If a special set contains a component of a fibre, the fibres through it form a special set of
  the quotient, of no larger dimension. -/
  special_biUnion : ∀ S, Special S → ∀ p ∈ X, ∀ Y, IsComponent C Y (F p) → Y ⊆ S →
    Special' (⋃ p ∈ S, F p) ∧ dim C (⋃ p ∈ S, F p) ≤ dim C S

namespace IsOpenQuotient

variable {F : A → Set A} {r : ℕ} (h : IsOpenQuotient X C Special C' Special' F r)
include h

/-! ### Closed sets -/

theorem setOf_subset : {p | F p ⊆ Y} ⊆ Y := fun p hp => hp (h.self_mem p)

/-- The closed sets of the quotient are the closed unions of fibres. -/
theorem isClosed_iff (W) : C' W ↔ C W ∧ ∀ p ∈ W, F p ⊆ W := by
  constructor
  · -- An intersection of closed unions of fibres is one too.
    intro hW
    obtain ⟨subset, separates⟩ := h.exists_isHypersurface hW
    refine ⟨h.isClosed_of_forall_exists subset (by grind [IsHypersurface.isClosed]),
      fun p hp q hq => ?_⟩
    by_contra notMem
    obtain ⟨H, -, stable, hWH, off⟩ :=
      separates q (h.subset _ (h.isUnionOf_fibre p (subset hp)).isClosed hq) notMem
    exact off (stable p (hWH hp) hq)
  · rintro ⟨closed, stable⟩
    rw [← show {p | F p ⊆ W} = W from h.setOf_subset.antisymm stable]
    exact h.isClosed_setOf W closed

theorem isClosed_of_quotient (hW : C' W) : C W := ((h.isClosed_iff W).1 hW).1

theorem fibre_subset (hW : C' W) (hp : p ∈ W) : F p ⊆ W := ((h.isClosed_iff W).1 hW).2 p hp

/-- A closed set of the quotient is the union of the fibres in it. -/
theorem setOf_eq (hW : C' W) : {p | F p ⊆ W} = W :=
  h.setOf_subset.antisymm fun _ => h.fibre_subset hW

theorem subset_biUnion : Y ⊆ ⋃ p ∈ Y, F p := fun p hp => mem_biUnion hp (h.self_mem p)

theorem biUnion_subset (hW : C' W) (subset : Y ⊆ W) : ⋃ p ∈ Y, F p ⊆ W :=
  iUnion₂_subset fun _ hp => h.fibre_subset hW (subset hp)

/-- If the fibres through an irreducible set form a closed set, it is a subvariety of the
quotient. -/
theorem isSubvariety_biUnion (closed : C (⋃ p ∈ Y, F p)) (nonempty : Y.Nonempty)
    (irreducible : ∀ S T, C S → C T → Y ⊆ S ∪ T → Y ⊆ S ∨ Y ⊆ T) :
    IsSubvariety C' (⋃ p ∈ Y, F p) := by
  refine ⟨?_, nonempty.mono h.subset_biUnion, fun S T hS hT cover => ?_⟩
  · -- The fibres in it form a closed set of the quotient, which contains `Y` and so the union.
    exact (h.isClosed_iff _).2
      ⟨closed, h.biUnion_subset (h.isClosed_setOf _ closed) fun _ => subset_biUnion_of_mem⟩
  · exact (irreducible S T (h.isClosed_of_quotient hS) (h.isClosed_of_quotient hT)
      (h.subset_biUnion.trans cover)).imp (h.biUnion_subset hS) (h.biUnion_subset hT)

/-- The fibres are the points of the quotient. -/
theorem isSubvariety_fibre (hp : p ∈ X) : IsSubvariety C' (F p) := by
  simpa [(h.isUnionOf_fibre p hp).isClosed] using h.isSubvariety_biUnion (Y := {p})

/-- The special sets of the quotient are subvarieties. -/
theorem isSubvariety_of_special (hT : Special' T) : IsSubvariety C' T := by
  obtain ⟨⟨closed, -⟩, S, hS, rfl⟩ := h.of_special T hT
  exact (h.isSubvariety S hS).2.elim (h.isSubvariety_biUnion closed)

/-! ### Components -/

section Component

variable (hZ : IsSubvariety C' Z) (hW : IsComponent C W Z)
include hZ hW

/-- **A component dominates.** A closed set of the quotient that contains a component of a
subvariety `Z` of the quotient contains `Z`. -/
theorem subset_of_isComponent (hT : C' T) (subset : W ⊆ T) : Z ⊆ T := by
  -- Let `B` hold the other components. The fibre of a point off `T` misses `T`, so lies in `B`.
  obtain ⟨B, hB, cover, proper⟩ := h.exists_subset_union (h.isClosed_of_quotient hZ.isClosed) hW
  have either : Z ⊆ T ∪ {p | F p ⊆ B} := fun p hp => or_iff_not_imp_left.2 fun off q hq =>
    (cover (h.fibre_subset hZ.isClosed hp hq)).resolve_left
      fun mem => off (h.fibre_subset hT (subset mem) (h.mem_symm hq))
  -- The fibres in `B` form a closed set of the quotient, which does not contain `W`.
  exact (hZ.subset_or_subset T _ hT (h.isClosed_setOf B hB) either).resolve_right
    fun le => proper (hW.subset.trans (le.trans h.setOf_subset))

/-- Let `Z` be a subvariety of the quotient, and `W` one of its components in the space. Then `W`
contains a component of some fibre. -/
theorem exists_isComponent_fibre : ∃ p ∈ X, ∃ Y ⊆ W, IsComponent C Y (F p) := by
  -- Let `B` hold the other components. Take a point `p` of `W` off `B`, and a component `Y` of its
  -- fibre that passes through it.
  obtain ⟨B, hB, cover, proper⟩ := h.exists_subset_union (h.isClosed_of_quotient hZ.isClosed) hW
  obtain ⟨p, hp, off⟩ := not_subset.1 proper
  have mem : p ∈ X := h.subset W hW.isSubvariety.isClosed hp
  obtain ⟨Y, hY, through⟩ :=
    h.exists_isComponent_mem (h.isUnionOf_fibre p mem).isClosed (h.self_mem p)
  have either : Y ⊆ W ∨ Y ⊆ B := hY.isSubvariety.subset_or_subset W B hW.isSubvariety.isClosed hB
    (hY.subset.trans ((h.fibre_subset hZ.isClosed (hW.subset hp)).trans cover))
  exact ⟨p, mem, Y, either.resolve_right (off <| · through), hY⟩

end Component

/-! ### Dimension -/

/-- A subvariety of the quotient has a component of its dimension in the space. -/
theorem exists_isComponent_of_quotient (hZ : IsSubvariety C' Z) :
    ∃ W, IsComponent C W Z ∧ dim C Z ≤ dim C W :=
  h.exists_isComponent_dim_le (h.isClosed_of_quotient hZ.isClosed) hZ.nonempty

/-- The dimension in the space is strictly increasing on the subvarieties of the quotient. -/
theorem strictMonoOn_dim : StrictMonoOn (dim C) {Z | IsSubvariety C' Z} := by
  -- For `T ⊂ Z`, a largest component `Y` of `T` lies in a component `W` of `Z`. It is not `W`,
  -- which dominates `Z`.
  intro T (hT : IsSubvariety C' T) Z hZ (lt : T ⊂ Z)
  obtain ⟨Y, hY, largest⟩ := h.exists_isComponent_of_quotient hT
  obtain ⟨W, hW, hYW⟩ := h.exists_isComponent hY.isSubvariety (hY.subset.trans lt.subset)
  have proper : Y ⊂ W := ⟨hYW,
    fun le => lt.not_subset (h.subset_of_isComponent hZ hW hT.isClosed (le.trans hY.subset))⟩
  calc dim C T ≤ dim C Y := largest
    _ < dim C W := h.dim_lt_dim hY.isSubvariety hW.isSubvariety proper
    _ ≤ dim C Z := h.dim_mono hW.subset

/-- The quotient is a noetherian space of finite dimension. -/
theorem isNoetherian : IsNoetherian C' X where
  subset W hW := h.subset W (h.isClosed_of_quotient hW)
  univ := (h.isClosed_iff X).2 ⟨h.univ, fun p hp => h.subset _ (h.isUnionOf_fibre p hp).isClosed⟩
  empty := (h.isClosed_iff ∅).2 ⟨h.empty, nofun⟩
  union Y Z := by grind [h.isClosed_iff, h.union Y Z]
  inter Y Z := by grind [h.isClosed_iff, h.inter Y Z]
  isWF := h.isWF.mono fun _ => h.isClosed_of_quotient
  bddAbove Z :=
    ⟨dim C Z, mem_upperBounds_chainLengths h.strictMonoOn_dim fun _ le _ => h.dim_mono le⟩

/-- Between a subvariety of the space and a larger closed set of the quotient lies a subvariety of
the quotient. -/
theorem exists_isSubvariety_between (hY : IsSubvariety C Y) (hZ : C' Z) (subset : Y ⊆ Z) :
    ∃ T, IsSubvariety C' T ∧ Y ⊆ T ∧ T ⊆ Z :=
  have prime (S T) (hS : C' S) (hT : C' T) : Y ⊆ S ∪ T → Y ⊆ S ∨ Y ⊆ T :=
    hY.subset_or_subset S T (h.isClosed_of_quotient hS) (h.isClosed_of_quotient hT)
  have ⟨T, le, hT, hYT, _⟩ :=
    h.isNoetherian.exists_isSubvariety_of_prime _ hY.nonempty.not_subset_empty prime hZ subset
  ⟨T, hT, hYT, le⟩

variable (hZ : IsSubvariety C' Z)
include hZ

/-- **Codimension does not drop in the quotient.** Let `W` be a component in the space of the
subvariety `Z` of the quotient. Let `W ⊆ Y ⊆ T`, where `Y` is a subvariety of the space and `T` one
of the quotient. Then the codimension of `W` in `Y` is at most that of `Z` in `T`. -/
theorem dim_add_dim_le (hW : IsComponent C W Z) (hY : IsSubvariety C Y) (hT : IsSubvariety C' T)
    (hWY : W ⊆ Y) (hYT : Y ⊆ T) : dim C Y + dim C' Z ≤ dim C W + dim C' T := by
  -- Induct on the dimension of `T`. If `Y ⊆ Z`, then `Y = W`, and `T` contains `Z`.
  induction dim_eq : dim C' T using Nat.strong_induction_on generalizing Y T with | _ n ih
  subst dim_eq
  by_cases inside : Y ⊆ Z
  · have larger : Z ⊆ T := h.subset_of_isComponent hZ hW hT.isClosed (hWY.trans hYT)
    grw [hW.eq_of_le ⟨hY, inside⟩ hWY, h.isNoetherian.dim_mono larger]
  -- Otherwise cut by a hypersurface `H ⊇ Z` that misses a point `q` of `Y`. A component `Y'` of
  -- `Y ∩ H` contains `W`, and lies in a subvariety `T'` of the quotient inside `T ∩ H`.
  obtain ⟨q, hq, off⟩ := not_subset.1 inside
  obtain ⟨H, hH, stable, through, misses⟩ :=
    (h.exists_isHypersurface hZ.isClosed).2 q (h.subset Y hY.isClosed hq) off
  obtain ⟨Y', hY', hWY'⟩ :=
    h.exists_isComponent hW.isSubvariety (subset_inter hWY (hW.subset.trans through))
  obtain ⟨T', hT', hYT', le : T' ⊆ T ∩ H⟩ := h.exists_isSubvariety_between hY'.isSubvariety
    (h.isNoetherian.inter T H hT.isClosed ((h.isClosed_iff H).2 ⟨hH.isClosed, stable⟩))
    (hY'.subset.trans (inter_subset_inter_left H hYT))
  -- The dimension drops by at most one in the space, and by at least one in the quotient.
  have krull : dim C Y ≤ dim C Y' + 1 := hH.dim_le hY hY'
  have smaller : dim C' T' < dim C' T := h.isNoetherian.dim_lt_dim hT' hT
    (le.trans_ssubset (inter_ssubset_left_iff.2 (misses <| · (hYT hq))))
  linarith [ih _ smaller hY'.isSubvariety hT' hWY' hYT' rfl]

/-- The dimension of a subvariety of the quotient is its dimension in the space less the dimension
`r` of the fibres. -/
theorem dim_add : dim C' Z + r = dim C Z := by
  -- A largest component `W` of a subvariety `T` contains a component `Y` of a fibre, of dimension
  -- `r`. The codimension of `Y` in `W` is at most that of the fibre in `T`.
  have bounds (T) (hT : IsSubvariety C' T) : r ≤ dim C T ∧ dim C T ≤ dim C' T + r := by
    obtain ⟨W, hW, largest : dim C T ≤ dim C W⟩ := h.exists_isComponent_of_quotient hT
    obtain ⟨p, hp, Y, hYW, hY⟩ := h.exists_isComponent_fibre hT hW
    have dim_Y : dim C Y = r := (h.isUnionOf_fibre p hp).of_isComponent Y hY
    have codim : dim C W + dim C' (F p) ≤ dim C Y + dim C' T :=
      h.dim_add_dim_le (h.isSubvariety_fibre hp) hY hW.isSubvariety hT hYW hW.subset
    exact ⟨dim_Y.ge.trans (h.dim_mono (hYW.trans hW.subset)), by omega⟩
  -- The dimension in the space is also strictly increasing.
  exact (dim_add_le_of_strictMonoOn (fun T hT => (bounds T hT).1) h.strictMonoOn_dim hZ).antisymm
    (bounds Z hZ).2

omit hZ in
/-- If the space is irreducible, the longest chains in the quotient are shorter by `r`. -/
theorem isGreatest_chainLengths_sub (hX : IsSubvariety C X) :
    IsGreatest (chainLengths C' X) (dim C X - r) := by
  obtain ⟨T, hT, ge, le⟩ := h.exists_isSubvariety_between hX h.isNoetherian.univ subset_rfl
  obtain rfl : T = X := le.antisymm ge
  simpa [← h.dim_add hT] using h.isNoetherian.isGreatest_chainLengths hT subset_rfl

variable (hW : IsComponent C W Z)
include hW

/-! ### Special closures -/

/-- If a special set `S` contains a component `W` of a subvariety of the quotient, the fibres
through `S` form a special set of the quotient, and its dimension in the space is at most that of
`S`. -/
theorem special_biUnion_of_subset (hS : Special S) (subset : W ⊆ S) :
    Special' (⋃ p ∈ S, F p) ∧ dim C (⋃ p ∈ S, F p) ≤ dim C S := by
  -- The set `S` contains a component of a fibre.
  obtain ⟨p, hp, Y, hYW, hY⟩ := h.exists_isComponent_fibre hZ hW
  exact h.special_biUnion S hS p hp Y hY (hYW.trans subset)

/-- Let `S` be the least special set that contains a component `W` of the subvariety `Z` of the
quotient. The fibres through `S` form the least special set of the quotient that contains `Z`. -/
theorem isSpecialClosure_biUnion (hS : IsSpecialClosure Special W S) :
    IsSpecialClosure Special' Z (⋃ p ∈ S, F p) := by
  obtain ⟨⟨hS, subset⟩, least⟩ := hS
  obtain ⟨special, -⟩ := h.special_biUnion_of_subset hZ hW hS subset
  refine ⟨⟨special, h.subset_of_isComponent hZ hW (h.isSubvariety_of_special special).isClosed
    (subset.trans h.subset_biUnion)⟩, fun T ⟨hT, hZT⟩ => ?_⟩
  -- If a special set `T` contains `Z`, a component `U` of it contains `W`, hence `S`.
  obtain ⟨U, hU, hWU⟩ := h.exists_isComponent hW.isSubvariety (hW.subset.trans hZT)
  obtain ⟨⟨-, components⟩, -⟩ := h.of_special T hT
  have hSU : S ⊆ U := least ⟨components U hU, hWU⟩
  exact h.biUnion_subset (h.isSubvariety_of_special hT).isClosed (hSU.trans hU.subset)

/-- The defect of a component is at most the defect of the subvariety of the quotient. -/
theorem defect_le_defect : defect C Special W ≤ defect C' Special' Z := by
  -- These are the codimensions in the special closure `S` of `W` and in the fibres through `S`.
  obtain ⟨S, hS⟩ := h.exists_isSpecialClosure W hW.isSubvariety
  obtain ⟨special, subset⟩ := hS.1
  obtain ⟨special', -⟩ := h.special_biUnion_of_subset hZ hW special subset
  have codim : dim C S + dim C' Z ≤ dim C W + dim C' (⋃ p ∈ S, F p) := h.dim_add_dim_le hZ hW
    (h.isSubvariety S special) (h.isSubvariety_of_special special') subset h.subset_biUnion
  rw [(h.isSpecialClosure_biUnion hZ hW hS).defect_eq h.isNoetherian, hS.defect_eq h.toIsNoetherian]
  linarith

omit hZ hW

/-- In the quotient, special sets are subvarieties and subvarieties have special closures. -/
theorem hasSpecialClosures : HasSpecialClosures C' Special' := by
  refine ⟨fun _ => h.isSubvariety_of_special, fun Z hZ => ?_⟩
  obtain ⟨W, hW, -⟩ := h.exists_isComponent_of_quotient hZ
  exact (h.exists_isSpecialClosure W hW.isSubvariety).imp' _
    fun _ => h.isSpecialClosure_biUnion hZ hW

/-! ### Optimal subvarieties -/

variable (hV : C' V)
include hV

/-- **The components of an optimal subvariety of the quotient are optimal.** -/
theorem isOptimal_of_isComponent (optimal : IsOptimal C' Special' V Z) (hW : IsComponent C W Z) :
    IsOptimal C Special V W := by
  have hZ := optimal.isSubvariety
  refine ⟨hW.isSubvariety, hW.subset.trans optimal.subset, fun Y hY lt hYV => ?_⟩
  -- The fibres through the special closure `S` of a larger `Y` form a special set `U`. Enlarge `Y`
  -- inside `V ∩ U` to a subvariety `T` of the quotient. It is larger than `Z`.
  obtain ⟨S, closure⟩ := h.exists_isSpecialClosure Y hY
  have ⟨hS, hYS⟩ := closure.1
  obtain ⟨hU, dim_U⟩ := h.special_biUnion_of_subset hZ hW hS (lt.subset.trans hYS)
  set U := ⋃ p ∈ S, F p
  have subvariety : IsSubvariety C' U := h.isSubvariety_of_special hU
  obtain ⟨T, hT, hYT, le : T ⊆ V ∩ U⟩ := h.exists_isSubvariety_between hY
    (h.isNoetherian.inter V U hV subvariety.isClosed)
    (subset_inter hYV (hYS.trans h.subset_biUnion))
  have larger : Z ⊂ T := ⟨h.subset_of_isComponent hZ hW hT.isClosed (lt.subset.trans hYT),
    fun hTZ => hW.not_prop_of_gt lt ⟨hY, hYT.trans hTZ⟩⟩
  calc defect C Special W ≤ defect C' Special' Z := h.defect_le_defect hZ hW
    _ < dim C' U - dim C' T := optimal.defect_lt_codim hT larger hU le
    _ = dim C U - dim C T := by linarith [h.dim_add subvariety, h.dim_add hT]
    _ ≤ dim C S - dim C Y := by linarith [h.dim_mono hYT]
    _ = defect C Special Y := (closure.defect_eq h.toIsNoetherian).symm

/-- Let `Z` be optimal in the quotient, of dimension `d` in the space. Then it is a component of
each set of dimension at most `d` that contains the optimal subvarieties in the space of dimension
at most `d`. -/
theorem isComponent_of_forall_isOptimal (hZ : IsOptimal C' Special' V Z) (le : dim C T ≤ dim C Z)
    (contains : ∀ W, IsOptimal C Special V W → dim C W ≤ dim C Z → W ⊆ T) : IsComponent C' Z T := by
  -- The set `T` contains the components of `Z`. A larger subvariety would have larger dimension.
  have subset : Z ⊆ T := by
    rw [← h.sUnion_isComponent (h.isClosed_of_quotient hZ.isSubvariety.isClosed)]
    exact sUnion_subset fun W hW =>
      contains W (h.isOptimal_of_isComponent hV hZ hW) (h.dim_mono hW.subset)
  exact MaximalFor.maximal_of_strictMonoOn (h.strictMonoOn_dim.mono fun _ => And.left)
    ⟨⟨hZ.isSubvariety, subset⟩, fun Y hY _ => (h.dim_mono hY.2).trans le⟩

/-- A closed set `V` of the quotient has no more optimal subvarieties in the quotient than in the
space. -/
theorem encard_isOptimal_le :
    {Z | IsOptimal C' Special' V Z}.encard ≤ {W | IsOptimal C Special V W}.encard := by
  -- A subvariety of the quotient is determined by one of its components.
  choose! W hW _ using fun Z => h.exists_isComponent_of_quotient (Z := Z)
  have le {Y Z} (hY : IsSubvariety C' Y) (hZ : IsSubvariety C' Z) (eq : W Y = W Z) : Y ⊆ Z :=
    h.subset_of_isComponent hY (hW Y hY) hZ.isClosed (eq.trans_subset (hW Z hZ).subset)
  exact encard_le_encard_of_injOn (fun Z hZ => h.isOptimal_of_isComponent hV hZ (hW Z hZ.1))
    fun _ hY _ hZ eq => (le hY.1 hZ.1 eq).antisymm (le hZ.1 hY.1 eq.symm)

end IsOpenQuotient

end Zariski
