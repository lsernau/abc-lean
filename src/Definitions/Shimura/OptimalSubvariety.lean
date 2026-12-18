import Mathlib

/-!
# Subvarieties, defect, optimal and atypical subvarieties

The notions of the Zilber–Pink conjecture that depend only on a Zariski topology and on a family of
special subvarieties. The topology is given by a predicate `C` on subsets of a type, whose members
are called closed, and the family by a predicate `Special`. For a Shimura variety `Γ \ X` these are
subsets of the domain `X`: the preimages of the Zariski closed sets and of the special subvarieties
(`Definitions.Shimura.Pure`, `Definitions.Shimura.Mixed`). The definitions assume nothing of `C` or
`Special`. A predicate is used in place of Mathlib's `TopologicalSpace` because the closed sets lie
in `X`, depend on `Γ`, and differ from those of the usual topology of the type.

Reference: Habegger, Pila, O-minimality and certain atypical intersections, 2016, §2.
-/

namespace Zariski

variable {A : Type} (C : Set A → Prop)

/-- `W` is a subvariety, that is, an irreducible closed set: it is closed and nonempty, and if two
closed sets cover it, then one of them contains it. -/
def IsSubvariety (W : Set A) : Prop :=
  C W ∧ W.Nonempty ∧ ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z

/-- The lengths `m` of the strictly increasing chains `W₀ ⊂ ⋯ ⊂ Wₘ` of subvarieties contained in
`W`. -/
def chainLengths (W : Set A) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, IsSubvariety C (c i) ∧ c i ⊆ W}

/-- The Krull dimension of a closed set `W`: the greatest length of a chain of subvarieties in `W`.
By convention it is `0` if there is no such chain (as for `W = ∅`) or the lengths are unbounded. -/
noncomputable def dim (W : Set A) : ℕ := sSup (chainLengths C W)

/-- `W` is an irreducible component of the closed set `Z`: it is maximal among the subvarieties
contained in `Z`. -/
def IsComponent (W Z : Set A) : Prop := Maximal (fun Y => IsSubvariety C Y ∧ Y ⊆ Z) W

variable (Special : Set A → Prop)

/-- The defect of `W`: the least dimension of a special set containing `W`, minus the dimension of
`W`. In finite dimension the first term is the dimension of the special closure of `W`, when there
is one; it is `0` if no special set contains `W`. -/
noncomputable def defect (W : Set A) : ℤ :=
  (sInf {m | ∃ S, Special S ∧ W ⊆ S ∧ dim C S = m} : ℕ) - (dim C W : ℤ)

/-- `W` is an optimal subvariety of `V`: a subvariety contained in `V` such that every subvariety of
`V` that strictly contains `W` has strictly larger defect. -/
def IsOptimal (V W : Set A) : Prop :=
  IsSubvariety C W ∧ W ⊆ V ∧
    ∀ W', IsSubvariety C W' → W ⊂ W' → W' ⊆ V → defect C Special W < defect C Special W'

/-- `W` is an atypical subvariety of `V` in `S`: a component of `V ∩ T`, for a special `T ⊆ S`,
whose dimension exceeds the expected value `dim V + dim T - dim S`. Here `S` is the ambient variety,
meant to be a special subvariety that contains `V`. -/
def IsAtypical (S V W : Set A) : Prop :=
  ∃ T, Special T ∧ T ⊆ S ∧ IsComponent C W (V ∩ T) ∧ dim C V + dim C T < dim C W + dim C S

/-- `Q` is a maximal special subvariety of `V`: it is maximal among the special sets contained in
`V`. -/
def IsMaximalSpecial (V Q : Set A) : Prop := Maximal (fun S => Special S ∧ S ⊆ V) Q

/-- `S` is the special closure of `W`: the least special set containing `W`. -/
def IsSpecialClosure (W S : Set A) : Prop := IsLeast {S | Special S ∧ W ⊆ S} S

end Zariski
