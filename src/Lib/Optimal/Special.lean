import Lib.Elimination.Variety.Bezout
import Lib.Optimal.ClosedSets.Quotient
import Lib.Optimal.Projective.Degree

/-!
# Special and optimal subvarieties of a quasi-projective model

This file defines the notions of the Zilber–Pink conjecture. `P` is a *model*
(`QuasiProjectiveModel`): a set with homogeneous coordinates whose image is locally closed in
complex projective space. A `SpecialStructure` is a countable family of special subvarieties, as on
a Shimura variety, with a least one through each point (its *hull*). Each subvariety `W` then has a
generic point whose hull is the least special subvariety that contains `W`, its *special closure*
(`exists_isGenericPoint_isSpecialClosure`). The *defect* of a subvariety is its least codimension in
a special one. A subvariety of `V` is *optimal* if all larger subvarieties of `V` have larger
defect.

Reference: Daw and Ren, *Applications of the hyperbolic Ax–Schanuel conjecture*, 2018, Def. 3.2,
Conj. 8.2 and 10.3; Barroero and Dill, *Distinguished categories and the Zilber–Pink conjecture*,
2021.
-/

open MvPolynomial Set

noncomputable section

namespace QuasiProjectiveModel

variable {A : Type} (P : QuasiProjectiveModel A)

/-- `P.IsOptimal Special V W` says that `W` is an optimal subvariety of `V`: every strictly larger
subvariety of `V` has larger defect, that is, larger least codimension in a special set. -/
abbrev IsOptimal (Special : Set A → Prop) : Set A → Set A → Prop :=
  Zariski.IsOptimal P.IsClosed Special

/-! ### Special structures and optimal points -/

/-- A family of special subvarieties of the model, with the properties that those of a Shimura
variety have: they are countably many, and there is a least one through each point (its hull). -/
structure SpecialStructure where
  /-- The special subvarieties. -/
  Special : Set A → Prop
  /-- The least special subvariety through a point. -/
  hull : A → Set A
  /-- Special sets are closed and irreducible. -/
  isSubvariety : ∀ S, Special S → P.IsSubvariety S
  /-- The hull of `p` is special, contains `p`, and lies in every special subvariety through `p`. -/
  isLeast_hull : ∀ p ∈ P.carrier, IsLeast {S | Special S ∧ p ∈ S} (hull p)
  countable_special : {S | Special S}.Countable

namespace SpecialStructure

variable {P} (G : P.SpecialStructure) {S W : Set A} {p q : A}

/-- The dimension of the hull of `p`, the least special subvariety through it. It is zero at special
points. -/
abbrev hullDim (p : A) : ℕ := P.dim (G.hull p)

theorem special_hull (hp : p ∈ P.carrier) : G.Special (G.hull p) := (G.isLeast_hull p hp).1.1

theorem mem_hull (hp : p ∈ P.carrier) : p ∈ G.hull p := (G.isLeast_hull p hp).1.2

theorem isClosed_of_special (hS : G.Special S) : P.IsClosed S := (G.isSubvariety S hS).isClosed

/-- A special subvariety contains the hull of each of its points. -/
theorem hull_subset (hS : G.Special S) (hp : p ∈ S) : G.hull p ⊆ S :=
  (G.isLeast_hull p ((G.isClosed_of_special hS).subset hp)).2 ⟨hS, hp⟩

theorem hullDim_le (hS : G.Special S) (hp : p ∈ S) : G.hullDim p ≤ P.dim S :=
  P.isNoetherian.dim_mono (G.hull_subset hS hp)

/-- A special set through `p` whose dimension is at most that of the hull of `p` is this hull. -/
theorem eq_hull_of_dim_le (hS : G.Special S) (hp : p ∈ S)
    (le : P.dim S ≤ G.hullDim p) : S = G.hull p :=
  have special := G.special_hull ((G.isClosed_of_special hS).subset hp)
  (P.isNoetherian.eq_of_dim_le (G.isSubvariety _ special) (G.isSubvariety S hS)
    (G.hull_subset hS hp) le).symm

/-- Points with the same image in projective space have the same hull. -/
theorem hull_eq_of_proportional (hp : p ∈ P.carrier) (hq : q ∈ P.carrier)
    (h : Proportional (P.coords p) (P.coords q)) :
    G.hull p = G.hull q := by
  have subset {p q} (hp : p ∈ P.carrier) (hq : q ∈ P.carrier)
      (h : Proportional (P.coords p) (P.coords q)) :
      G.hull q ⊆ G.hull p := G.hull_subset (G.special_hull hp) <|
    (G.isClosed_of_special (G.special_hull hp)).mem_of_proportional (G.mem_hull hp) hq h
  exact (subset hq hp h.symm).antisymm (subset hp hq h)

/-- Over each countable field a subvariety `W` has a generic point whose hull is its special
closure, off each member of a given countable family of closed sets that does not contain `W`. -/
theorem exists_isGenericPoint_isSpecialClosure (hW : P.IsSubvariety W) (K : Subfield ℂ)
    [Countable K] {𝒮 : Set (Set A)} (countable : 𝒮.Countable) (closed : ∀ S ∈ 𝒮, P.IsClosed S) :
    ∃ p x, P.IsGenericPoint K W p x ∧ Zariski.IsSpecialClosure G.Special W (G.hull p) ∧
      ∀ S ∈ 𝒮, p ∈ S → W ⊆ S := by
  -- Add the special sets to the family.
  obtain ⟨p, x, generic, general⟩ := hW.exists_isGenericPoint_forall_subset K
    (countable.union G.countable_special) fun S hS => hS.elim (closed S) G.isClosed_of_special
  have mem := generic.mem_carrier
  have subset : W ⊆ G.hull p := general _ (.inr (G.special_hull mem)) (G.mem_hull mem)
  have least (S) (hS : G.Special S ∧ W ⊆ S) : G.hull p ⊆ S := G.hull_subset hS.1 (hS.2 generic.mem)
  exact ⟨p, x, generic, ⟨⟨G.special_hull mem, subset⟩, least⟩, fun S hS => general S (.inl hS)⟩

/-- Every subvariety has a point whose hull is its special closure. -/
theorem exists_isSpecialClosure_hull (hW : P.IsSubvariety W) :
    ∃ p ∈ W, Zariski.IsSpecialClosure G.Special W (G.hull p) :=
  have ⟨p, _, generic, closure, _⟩ := G.exists_isGenericPoint_isSpecialClosure hW
    (algebraicClosure ℚ ℂ).toSubfield countable_empty nofun
  ⟨p, generic.mem, closure⟩

/-- A special set is the hull of one of its points. -/
theorem exists_eq_hull (hS : G.Special S) : ∃ p ∈ S, S = G.hull p :=
  have ⟨p, hp, ⟨_, subset⟩, _⟩ := G.exists_isSpecialClosure_hull (G.isSubvariety S hS)
  ⟨p, hp, subset.antisymm (G.hull_subset hS hp)⟩

/-- Special sets are subvarieties, and every subvariety has a special closure. -/
theorem hasSpecialClosures : Zariski.HasSpecialClosures P.IsClosed G.Special :=
  ⟨G.isSubvariety, fun _ hW => (G.exists_isSpecialClosure_hull hW).imp' G.hull fun _ => And.right⟩

/-- The model and its special subvarieties are *defined over* the field `K`: under each automorphism
of `ℂ` over `K`, every point has a conjugate whose hull has no larger dimension. It follows that
these automorphisms permute the special subvarieties (`IsDefinedOver.special_conjugate`). -/
def IsDefinedOver (K : Subfield ℂ) : Prop :=
  ∀ τ : Gal(ℂ/K), ∀ p ∈ P.carrier, ∃ p', P.IsConjugate τ p p' ∧ G.hullDim p' ≤ G.hullDim p

/-- The point `p` is an optimal point of `V`: every subvariety of `V` of positive dimension through
`p` has, in any special subvariety that contains it, codimension larger than the dimension of the
hull of `p`. -/
structure IsOptimalPoint (V : Set A) (p : A) : Prop where
  mem : p ∈ V
  /-- A subvariety `Y` of `V` through `p` has dimension zero if its codimension in some special
  subvariety `S` is at most the dimension of the hull of `p`. -/
  dim_eq_zero : ∀ S Y, G.Special S → P.IsSubvariety Y → Y ⊆ V ∩ S → p ∈ Y →
    P.dim S ≤ G.hullDim p + P.dim Y → P.dim Y = 0

variable {G} in
/-- A point with the same image in projective space as an optimal point of a closed set is optimal:
the two points lie in the same closed sets and have the same hull. -/
theorem IsOptimalPoint.of_proportional {V : Set A} (h : G.IsOptimalPoint V p) (hV : P.IsClosed V)
    (hq : q ∈ P.carrier) (same : Proportional (P.coords p) (P.coords q)) :
    G.IsOptimalPoint V q where
  mem := hV.mem_of_proportional h.mem hq same
  dim_eq_zero S Y hS hY subset mem le := by
    have hp := hV.subset h.mem
    rw [hullDim, ← G.hull_eq_of_proportional hp hq same] at le
    exact h.dim_eq_zero S Y hS hY subset (hY.isClosed.mem_of_proportional mem hp same.symm) le

end SpecialStructure

end QuasiProjectiveModel
