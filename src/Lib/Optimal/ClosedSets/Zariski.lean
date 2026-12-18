import Definitions.Shimura.OptimalSubvariety

/-!
# Noetherian families of closed sets

This file develops irreducible components and Krull dimension for a family `C` of subsets of a set
`X`, called closed. It is a Zariski topology given as a predicate, so that one set can carry
several; in the Zilber–Pink statements `X` is a Hermitian domain and `C` consists of the zero sets
of automorphic forms for a group. A *subvariety* is an irreducible closed set (`IsSubvariety`).

If the family is noetherian of finite dimension (`IsNoetherian`), a minimal closed set with a
property that fails for `∅` and passes from a union of two closed sets to one of them is a
subvariety (`IsNoetherian.exists_isSubvariety_of_prime`), and each subvariety lies in a component of
any larger set (`IsNoetherian.exists_isComponent`). A strictly increasing function on subvarieties
bounds the dimension (`dim_add_le_of_strictMonoOn`). The last section treats the *orbit* of a set
under a group, the union of its translates. `Lib.Optimal.Defect` builds the defect and optimal
subvarieties on these notions.

Reference: Hartshorne, Algebraic Geometry, 1977.
-/

open Set

/-! ### Sets given by equations -/

/-- Call `F` an equation if `p F`, and let `holds F x` say that `x` solves it. A set `V` is the
solution set in `X` of a system of equations if and only if `V ⊆ X` and, for every other point of
`X`, some equation holds on `V` and fails at that point. -/
theorem Set.exists_equations_iff_forall_separating {A ι : Type*} {X V : Set A} {p : ι → Prop}
    {holds : ι → A → Prop} :
    (∃ 𝓕 : Set ι, (∀ F ∈ 𝓕, p F) ∧ V = {x ∈ X | ∀ F ∈ 𝓕, holds F x}) ↔
      V ⊆ X ∧ ∀ x ∈ X, x ∉ V → ∃ F, p F ∧ (∀ y ∈ V, holds F y) ∧ ¬holds F x := by
  constructor
  · rintro ⟨𝓕, mem, rfl⟩
    refine ⟨sep_subset _ _, fun x hx notMem => ?_⟩
    obtain ⟨F, hF, fails⟩ : ∃ F ∈ 𝓕, ¬holds F x := by simpa [hx] using notMem
    exact ⟨F, mem F hF, fun _ hy => hy.2 F hF, fails⟩
  · -- Take all such equations that hold on `V`.
    rintro ⟨subset, separate⟩
    exact ⟨{F | p F ∧ ∀ y ∈ V, holds F y}, fun _ => And.left, by grind⟩

/-! ### Subvarieties, components and dimension -/

namespace Zariski

variable {A : Type} (C : Set A → Prop)

/-- `H` is a closed set for which Krull's principal ideal theorem holds. The example is the zero set
of one equation. -/
structure IsHypersurface (H : Set A) : Prop where
  isClosed : C H
  /-- Each component of the intersection with a subvariety `W` has codimension at most one. -/
  dim_le : ∀ {W Y}, IsSubvariety C W → IsComponent C Y (W ∩ H) → dim C W ≤ dim C Y + 1

/-- `Z` is a closed set whose components have the property `p`. In a noetherian space these are the
finite unions of subvarieties with this property. -/
structure IsUnionOf (p : Set A → Prop) (Z : Set A) : Prop where
  isClosed : C Z
  /-- Each component has the property. -/
  of_isComponent : ∀ Y, IsComponent C Y Z → p Y

/-- The sets that satisfy `C` are the closed sets of a noetherian space `X` of finite dimension. -/
structure IsNoetherian (X : Set A) : Prop where
  /-- Every closed set lies in `X`. -/
  subset : ∀ W, C W → W ⊆ X
  /-- The whole space is closed. -/
  univ : C X
  /-- The empty set is closed. -/
  empty : C ∅
  /-- The union of two closed sets is closed. -/
  union : ∀ Y Z, C Y → C Z → C (Y ∪ Z)
  /-- The intersection of two closed sets is closed. -/
  inter : ∀ Y Z, C Y → C Z → C (Y ∩ Z)
  /-- Every descending chain of closed sets is stationary. -/
  isWF : {W | C W}.IsWF
  /-- The chains of subvarieties in any set have bounded length: `X` has finite dimension. -/
  bddAbove : ∀ W, BddAbove (chainLengths C W)

variable {C} {X V W Y Z : Set A} {d : Set A → ℕ}

theorem IsSubvariety.isClosed (hW : IsSubvariety C W) : C W := hW.1

theorem IsSubvariety.nonempty (hW : IsSubvariety C W) : W.Nonempty := hW.2.1

theorem IsSubvariety.subset_or_subset (hW : IsSubvariety C W) :
    ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z := hW.2.2

theorem IsComponent.isSubvariety (hW : IsComponent C W Z) : IsSubvariety C W := hW.prop.1

theorem IsComponent.subset (hW : IsComponent C W Z) : W ⊆ Z := hW.prop.2

theorem IsUnionOf.mono {p q : Set A → Prop} (hZ : IsUnionOf C p Z) (imp : ∀ Y, p Y → q Y) :
    IsUnionOf C q Z :=
  ⟨hZ.isClosed, fun Y hY => imp Y (hZ.of_isComponent Y hY)⟩

/-- A component of a closed set `Z` that does not lie in the closed set `Y` is a component of their
union. -/
theorem IsComponent.union (hW : IsComponent C W Z) (hZ : C Z) (hY : C Y) (off : ¬W ⊆ Y) :
    IsComponent C W (Z ∪ Y) := by
  refine ⟨⟨hW.isSubvariety, hW.subset.trans subset_union_left⟩, fun V ⟨hV, cover⟩ hWV => ?_⟩
  have hVZ : V ⊆ Z := (hV.subset_or_subset Z Y hZ hY cover).resolve_right (mt hWV.trans off)
  exact hW.2 ⟨hV, hVZ⟩ hWV

theorem IsSubvariety.isComponent_self (hW : IsSubvariety C W) : IsComponent C W W :=
  ⟨⟨hW, subset_rfl⟩, fun _ hY _ => hY.2⟩

/-- Let a function `d` to `ℕ` be strictly increasing on subvarieties, and at most `N` on those in
`Z`. Then all chains of subvarieties in `Z` have length at most `N`. -/
theorem mem_upperBounds_chainLengths {N : ℕ} (rank : StrictMonoOn d {W | IsSubvariety C W})
    (le : ∀ W ⊆ Z, IsSubvariety C W → d W ≤ N) : N ∈ upperBounds (chainLengths C Z) := by
  rintro m ⟨c, mono, hc⟩
  have increasing : StrictMono (d ∘ c) := fun i j lt => rank (hc i).1 (hc j).1 (mono lt)
  have grows : d (c 0) + m ≤ d (c (.last m)) := (LTSeries.mk m _ increasing).head_add_length_le_nat
  linarith [le _ (hc (.last m)).2 (hc _).1]

/-- Let a function `d` to `ℕ` be strictly increasing on subvarieties, and at least `r` on them. Then
`dim W + r ≤ d W` for every subvariety `W`. -/
theorem dim_add_le_of_strictMonoOn {r : ℕ} (le : ∀ W, IsSubvariety C W → r ≤ d W)
    (rank : StrictMonoOn d {W | IsSubvariety C W}) (hW : IsSubvariety C W) : dim C W + r ≤ d W := by
  -- The function `d - r` bounds the chains.
  have bound : d W - r ∈ upperBounds (chainLengths C W) :=
    mem_upperBounds_chainLengths (d := (d · - r)) (by grind [StrictMonoOn])
      fun V hVW hV => Nat.sub_le_sub_right (rank.monotoneOn hV hW hVW) r
  exact Nat.add_le_of_le_sub (le W hW) (csSup_le' bound)

namespace IsNoetherian

variable (h : IsNoetherian C X)
include h

/-! ### Finite unions -/

/-- A finite union of closed sets is closed. -/
theorem sUnion {𝒞 : Set (Set A)} (finite : 𝒞.Finite) (closed : ∀ Y ∈ 𝒞, C Y) : C (⋃₀ 𝒞) :=
  SupClosed.sSup_mem (s := {Y | C Y}) (fun Y hY Z hZ => h.union Y Z hY hZ) finite h.empty closed

/-- A subvariety covered by finitely many closed sets lies in one of them. -/
theorem exists_subset_of_subset_sUnion (hW : IsSubvariety C W) {𝒞 : Set (Set A)}
    (finite : 𝒞.Finite) (closed : ∀ Y ∈ 𝒞, C Y) (cover : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  have supClosed : SupClosed {Y | C Y ∧ ¬W ⊆ Y} := fun Y hY Z hZ =>
    ⟨h.union Y Z hY.1 hZ.1, fun cover => (hW.subset_or_subset Y Z hY.1 hZ.1 cover).elim hY.2 hZ.2⟩
  by_contra! not_subset
  exact (supClosed.sSup_mem finite ⟨h.empty, hW.nonempty.not_subset_empty⟩
    fun Y hY => ⟨closed Y hY, not_subset Y hY⟩).2 cover

/-! ### Minimal closed sets -/

/-- If some closed set has a property, then there is a minimal closed set with that property. -/
theorem exists_minimal {p : Set A → Prop} (hW : C W ∧ p W) : ∃ V, Minimal (fun V => C V ∧ p V) V :=
  (h.isWF.mono (s := {V | C V ∧ p V}) fun _ => And.left).exists_minimal ⟨W, hW⟩

/-- A subset of `X` is closed if closed sets separate it from all other points of `X`. -/
theorem isClosed_of_forall_exists (subset : W ⊆ X)
    (separates : ∀ q ∈ X, q ∉ W → ∃ H, C H ∧ W ⊆ H ∧ q ∉ H) : C W := by
  -- A minimal closed set `Z` above `W` lies in all these sets.
  obtain ⟨Z, ⟨hZ, le⟩, minimal⟩ := h.exists_minimal (p := (W ⊆ ·)) ⟨h.univ, subset⟩
  suffices Z ⊆ W by rwa [le.antisymm this]
  refine fun q hq => by_contra fun notMem => ?_
  obtain ⟨H, hH, hWH, off⟩ := separates q (h.subset Z hZ hq) notMem
  exact off (minimal ⟨h.inter Z H hZ hH, subset_inter le hWH⟩ inter_subset_left hq).2

/-- Let the property `p` be *prime*: it fails for the empty set, and if it holds for a union of two
closed sets, it holds for one of them. Then a closed set `V` with this property contains a
subvariety `W` with this property, and such that no proper closed subset of `W` has it. -/
theorem exists_isSubvariety_of_prime (p : Set A → Prop) (empty : ¬p ∅)
    (prime : ∀ Y Z, C Y → C Z → p (Y ∪ Z) → p Y ∨ p Z) (hV : C V) (holds : p V) :
    ∃ W ⊆ V, IsSubvariety C W ∧ p W ∧ ∀ Y, C Y → p (W ∩ Y) → W ⊆ Y := by
  -- Take a minimal closed subset with the property.
  obtain ⟨W, ⟨hW, subset, holds⟩, minimal⟩ :=
    h.exists_minimal (p := fun W => W ⊆ V ∧ p W) ⟨hV, subset_rfl, holds⟩
  have least (Y) (hY : C Y) (part : p (W ∩ Y)) : W ⊆ Y :=
    (minimal ⟨h.inter W Y hW hY, inter_subset_left.trans subset, part⟩ inter_subset_left).trans
      inter_subset_right
  have nonempty : W.Nonempty := nonempty_iff_ne_empty.2 fun eq => empty (by rwa [← eq])
  refine ⟨W, subset, ⟨hW, nonempty, fun Y Z hY hZ cover => ?_⟩, holds, least⟩
  have parts : p (W ∩ Y ∪ W ∩ Z) := by rwa [← inter_union_distrib_left, inter_eq_left.2 cover]
  exact (prime _ _ (h.inter W Y hW hY) (h.inter W Z hW hZ) parts).imp (least Y hY) (least Z hZ)

/-! ### Dimension -/

/-- If `Z` contains a subvariety, its dimension is the length of a longest chain in it. -/
theorem isGreatest_chainLengths (hW : IsSubvariety C W) (hWZ : W ⊆ Z) :
    IsGreatest (chainLengths C Z) (dim C Z) :=
  have point : 0 ∈ chainLengths C Z := ⟨![W], strictMono_vecEmpty, by simp [hW, hWZ]⟩
  ⟨Nat.sSup_mem ⟨0, point⟩ (h.bddAbove Z), fun _ => le_csSup (h.bddAbove Z)⟩

/-- A subset has at most the dimension of the whole set. -/
theorem dim_mono (hVW : V ⊆ W) : dim C V ≤ dim C W :=
  csSup_le_csSup' (h.bddAbove W)
    fun _ ⟨c, mono, hc⟩ => ⟨c, mono, fun i => ⟨(hc i).1, (hc i).2.trans hVW⟩⟩

/-- A subvariety properly contained in another has smaller dimension. -/
theorem dim_lt_dim (hV : IsSubvariety C V) (hW : IsSubvariety C W) (hVW : V ⊂ W) :
    dim C V < dim C W := by
  -- Append `W` to a longest chain in `V`.
  obtain ⟨c, mono, hc⟩ := (h.isGreatest_chainLengths hV subset_rfl).1
  refine le_csSup (h.bddAbove W)
    ⟨_, Fin.strictMono_insertNth_last mono W ((hc _).2.trans_ssubset hVW), fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => simpa
  | cast i => simpa using ⟨(hc i).1, (hc i).2.trans hVW.subset⟩

/-- If a subvariety `V` lies in a subvariety `W` with `dim W ≤ dim V`, then `V = W`. -/
theorem eq_of_dim_le (hV : IsSubvariety C V) (hW : IsSubvariety C W) (hVW : V ⊆ W)
    (le : dim C W ≤ dim C V) : V = W :=
  eq_of_le_of_not_lt hVW fun lt => (h.dim_lt_dim hV hW lt).not_ge le

/-! ### Components -/

/-- A nonempty family of sets has a member of largest dimension. -/
theorem exists_maximalFor_dim {p : Set A → Prop} (hW : p W) : ∃ Y, MaximalFor p (dim C) Y :=
  have finite : (dim C '' {Y | p Y}).Finite := (finite_le_nat (dim C .univ)).subset <|
    image_subset_iff.2 fun Y _ => h.dim_mono (subset_univ Y)
  finite.exists_maximalFor' _ _ ⟨W, hW⟩

/-- Every member of a family of subvarieties lies in a maximal member. -/
theorem exists_maximal {p : Set A → Prop} (sub : ∀ W, p W → IsSubvariety C W) (hW : p W) :
    ∃ Y, W ⊆ Y ∧ Maximal p Y := by
  -- Take a member above `W` of largest dimension.
  obtain ⟨Y, ⟨hY, hWY⟩, largest⟩ :=
    h.exists_maximalFor_dim (p := fun Y => p Y ∧ W ⊆ Y) ⟨hW, subset_rfl⟩
  refine ⟨Y, hWY, hY, fun Z hZ hYZ => ?_⟩
  have dim_le : dim C Z ≤ dim C Y := largest ⟨hZ, hWY.trans hYZ⟩ (h.dim_mono hYZ)
  exact (h.eq_of_dim_le (sub Y hY) (sub Z hZ) hYZ dim_le).ge

/-- A subvariety in any set `Z` lies in a component of `Z`. -/
theorem exists_isComponent (hW : IsSubvariety C W) (hWZ : W ⊆ Z) :
    ∃ Y, IsComponent C Y Z ∧ W ⊆ Y := by
  obtain ⟨Y, hWY, maximal⟩ :=
    h.exists_maximal (p := fun Y => IsSubvariety C Y ∧ Y ⊆ Z) (fun _ hY => hY.1) ⟨hW, hWZ⟩
  exact ⟨Y, maximal, hWY⟩

/-- If all components of `Z` have dimension at most `m`, then so has `Z`. -/
theorem dim_le_of_forall {m : ℕ} (le : ∀ Y, IsComponent C Y Z → dim C Y ≤ m) : dim C Z ≤ m := by
  -- Each subvariety `W` of `Z` lies in a component.
  refine csSup_le' (mem_upperBounds_chainLengths (fun _ hV _ => h.dim_lt_dim hV) fun W hWZ hW => ?_)
  obtain ⟨Y, hY, hWY⟩ := h.exists_isComponent hW hWZ
  exact (h.dim_mono hWY).trans (le Y hY)

/-- Finitely many irreducible components cover a closed set. -/
theorem exists_finite_subset_sUnion (hZ : C Z) :
    ∃ 𝒞 ⊆ {Y | IsComponent C Y Z}, 𝒞.Finite ∧ Z ⊆ ⋃₀ 𝒞 := by
  -- The empty set is covered in this way, and so is a union of two sets that are.
  let Covered (W) := ∃ 𝒞 ⊆ {Y | IsComponent C Y Z}, 𝒞.Finite ∧ W ⊆ ⋃₀ 𝒞
  have union {V W} : Covered V → Covered W → Covered (V ∪ W) :=
    fun ⟨𝒞, _, finite, _⟩ ⟨𝒟, _, finite', _⟩ => ⟨𝒞 ∪ 𝒟, by grind, finite.union finite', by grind⟩
  -- So if `Z` is not, then some subvariety `W` of `Z` is not. But `W` lies in one component.
  by_contra fails
  obtain ⟨W, subset, hW, uncovered : ¬Covered W, -⟩ :=
    h.exists_isSubvariety_of_prime (¬Covered ·) (not_not.2 ⟨∅, by simp⟩)
      (fun _ _ _ _ => not_and_or.1 ∘ mt (And.elim union)) hZ fails
  obtain ⟨Y, hY, hWY⟩ := h.exists_isComponent hW subset
  exact uncovered ⟨{Y}, by simpa, by simpa⟩

/-- Every point of a closed set lies on one of its irreducible components. -/
theorem exists_isComponent_mem (hZ : C Z) {p} (hp : p ∈ Z) : ∃ Y, IsComponent C Y Z ∧ p ∈ Y :=
  have ⟨_, components, _, cover⟩ := h.exists_finite_subset_sUnion hZ
  (cover hp).imp fun _ => .imp_left (components ·)

/-- A closed set is the union of its irreducible components. -/
theorem sUnion_isComponent (hZ : C Z) : ⋃₀ {Y | IsComponent C Y Z} = Z :=
  (sUnion_subset fun _ => IsComponent.subset).antisymm fun _ => h.exists_isComponent_mem hZ

/-- A nonempty closed set has a component of at least its dimension, hence (`dim_mono`) of the same
dimension. -/
theorem exists_isComponent_dim_le (hZ : C Z) (nonempty : Z.Nonempty) :
    ∃ Y, IsComponent C Y Z ∧ dim C Z ≤ dim C Y := by
  -- Take a component of largest dimension.
  obtain ⟨V, hV, -⟩ := h.exists_isComponent_mem hZ nonempty.some_mem
  obtain ⟨Y, largest⟩ := h.exists_maximalFor_dim (p := (IsComponent C · Z)) hV
  exact ⟨Y, largest.prop, h.dim_le_of_forall fun _ => largest.le⟩

/-- A closed set is covered by a given component and a closed set that does not contain this
component. -/
theorem exists_subset_union (hZ : C Z) (hW : IsComponent C W Z) :
    ∃ B, C B ∧ Z ⊆ W ∪ B ∧ ¬W ⊆ B := by
  -- Cover `Z` by finitely many components, and take the union of those other than `W`.
  obtain ⟨𝒞, components, finite, cover⟩ := h.exists_finite_subset_sUnion hZ
  have closed (Y) (hY : Y ∈ 𝒞 \ {W}) : C Y := (components hY.1).isSubvariety.isClosed
  refine ⟨⋃₀ (𝒞 \ {W}), h.sUnion finite.sdiff closed, by grind, fun subset => ?_⟩
  -- If it contains `W`, so does one of them, which is then equal to `W`.
  obtain ⟨Y, ⟨hY, ne⟩, hWY⟩ :=
    h.exists_subset_of_subset_sUnion hW.isSubvariety finite.sdiff closed subset
  exact ne (hW.eq_of_le (components hY).1 hWY).symm

end IsNoetherian

/-! ### Orbits -/

open Pointwise

variable {G : Type} [Group G] [MulAction G A] {Γ Λ : Subgroup G} {γ : G}

/-- The orbit of the set `W` under `Γ`: the pointwise product, the union of the translates `γ • W`
for `γ ∈ Γ`. -/
abbrev orbit (Γ : Subgroup G) (W : Set A) : Set A := (Γ : Set G) • W

/-- For a subgroup `Γ` of a subgroup `H` of `G`, the orbit of `W` consists of the points `γ • p`
with `p ∈ W` and `γ` in the image of `Γ` in `G`. -/
theorem orbit_eq_setOf {H : Subgroup G} (Γ : Subgroup H) :
    orbit Γ W = {q | ∃ γ ∈ Γ.map H.subtype, ∃ p ∈ W, q = γ • p} := by
  simp [Set.ext_iff, mem_smul, eq_comm, Subgroup.smul_def]

/-- The orbit of a set is the union of the orbits of its points. -/
theorem biUnion_orbit_singleton : ⋃ p ∈ W, orbit Γ {p} = orbit Γ W := by
  rw [← smul_iUnion₂, biUnion_of_singleton]

/-- A set lies in its orbit. -/
theorem subset_orbit : W ⊆ orbit Γ W := by
  simpa using smul_set_subset_smul (t := W) Γ.one_mem

/-- A set equals its orbit if and only if every element of `Γ` maps it into itself. -/
theorem orbit_eq_self_iff : orbit Γ W = W ↔ ∀ γ ∈ Γ, MapsTo (γ • ·) W W :=
  subset_orbit.ge_iff_eq'.symm.trans smul_subset_iff

/-- For `Λ ≤ Γ`, the `Γ`-orbit of the `Λ`-orbit of a set is its `Γ`-orbit. -/
theorem orbit_orbit (le : Λ ≤ Γ) : orbit Γ (orbit Λ W) = orbit Γ W := by
  have mul : (Γ : Set G) * Λ = Γ :=
    ((mul_subset_mul_left le).trans_eq (coe_mul_coe Γ)).antisymm (subset_mul_left _ Λ.one_mem)
  rw [orbit, ← mul_smul, mul]

/-- Every element of `Γ` maps an orbit of `Γ` into itself. -/
theorem mapsTo_orbit (hγ : γ ∈ Γ) : MapsTo (γ • ·) (orbit Γ W) (orbit Γ W) :=
  orbit_eq_self_iff.1 (orbit_orbit le_rfl) γ hγ

/-- A point with a translate in `W` lies in the orbit of `W`. -/
theorem mem_orbit_of_smul_mem {p} (hγ : γ ∈ Γ) (mem : γ • p ∈ W) : p ∈ orbit Γ W :=
  ⟨γ⁻¹, inv_mem hγ, _, mem, inv_smul_smul ..⟩

/-- A set and its translates have the same orbit. -/
theorem orbit_image (hγ : γ ∈ Γ) : orbit Γ (γ • W) = orbit Γ W := by
  rw [orbit, ← singleton_smul, ← mul_smul, Subgroup.subgroup_mul_singleton hγ]

end Zariski
