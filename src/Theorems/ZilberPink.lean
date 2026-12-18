import Lib.Optimal.Density
import New.Mixed.Quotient.Main
import New.Shimura.ZilberPink.Quotient.Heights

/-!
# The Zilber–Pink and André–Oort conjectures for Shimura varieties

A subvariety of a pure or mixed Shimura variety has finitely many optimal subvarieties, and so
finitely many maximal atypical and maximal special subvarieties. The effective forms bound their
number, degrees and heights by row `13` of the Ackermann function `ack`. Mathlib has no Shimura
varieties. Those of `Definitions.Shimura.Pure` and `Definitions.Shimura.Mixed` are connected and are
given by a Lie algebra with an integral basis, a domain `X` inside it and an arithmetic group `Γ`;
subvarieties are irreducible, defined over `ℂ`, and given by their preimages in `X`. The comparison
with the Shimura data of Deligne and Pink is not formalised. The last section checks what the
conjecture presupposes of these definitions, and `Theorems.Sanity` has examples.
-/

open Zariski

namespace Theorems

/-! ### Pure Shimura varieties -/

/-- **The Zilber–Pink conjecture for pure Shimura varieties** (a case of Pink, 2005), in the form of
Habegger and Pila, and of Daw and Ren. The defect of `W` is the dimension of the smallest special
subvariety containing `W` less the dimension of `W`, and `W ⊆ V` is optimal if every larger
subvariety of `V` has a larger defect. A subvariety `V` of `Γ \ X` has finitely many optimal
subvarieties. -/
theorem zilber_pink {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℝ)} (subvariety : D.IsSubvariety Γ V) :
    {W | D.IsOptimal Γ V W}.Finite :=
  arithmetic.finite_isOptimal subvariety.isClosed

/-- **The Zilber–Pink conjecture for pure Shimura varieties, atypical form** (after Zilber and
Bombieri, Masser, Zannier). Let `V` be a subvariety of a special subvariety `S`. A component of
`V ∩ T`, for a special `T ⊆ S`, is atypical if its dimension exceeds `dim V + dim T - dim S`.
Finitely many atypical subvarieties contain all the others. If `V` lies in a smaller special
subvariety, `V` itself is atypical and this says nothing. -/
theorem zilber_pink_atypical {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {S V : Set (Fin n → ℝ)} (special : D.IsSpecial Γ S)
    (subvariety : D.IsSubvariety Γ V) (subset : V ⊆ S) :
    ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, D.IsAtypical Γ S V Q) ∧
      ∀ W, D.IsAtypical Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q :=
  zilberPink_of_finite_isOptimal arithmetic.isNoetherian arithmetic.hasSpecialClosures special
    subset (zilber_pink arithmetic subvariety)

/-- **The Zilber–Pink conjecture for pure Shimura varieties, Pink's form** (2005). Let `S` be the
least special subvariety that contains the subvariety `V` (it exists by `shimura_subvarieties`).
The intersections of `V` with the special `T ⊆ S` of codimension in `S` greater than `dim V` all lie
in one proper closed subset of `V`. -/
theorem zilber_pink_not_dense {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {S V : Set (Fin n → ℝ)} (subvariety : D.IsSubvariety Γ V)
    (generic : IsSpecialClosure (D.IsSpecial Γ) V S) :
    ∃ Z, D.IsZariskiClosed Γ Z ∧ Z ⊂ V ∧ ∀ T, D.IsSpecial Γ T → T ⊆ S →
      dim (D.IsZariskiClosed Γ) V + dim (D.IsZariskiClosed Γ) T < dim (D.IsZariskiClosed Γ) S →
        V ∩ T ⊆ Z :=
  not_dense_of_finite_isOptimal arithmetic.isNoetherian arithmetic.hasSpecialClosures subvariety
    generic (zilber_pink arithmetic subvariety)

/-- **The André–Oort conjecture for pure Shimura varieties** (a theorem of Pila, Shankar and
Tsimerman). A subvariety `V` in which the special points are Zariski dense is special. Special
points are the special subvarieties of dimension `0`, and dense means that every closed set that
contains those in `V` contains `V`. -/
theorem andre_oort {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℝ)} (subvariety : D.IsSubvariety Γ V)
    (dense : ∀ Z, D.IsZariskiClosed Γ Z → (∀ P, D.IsSpecial Γ P →
      dim (D.IsZariskiClosed Γ) P = 0 → P ⊆ V → P ⊆ Z) → V ⊆ Z) : D.IsSpecial Γ V :=
  special_of_dense arithmetic.isNoetherian arithmetic.hasSpecialClosures subvariety
    (zilber_pink arithmetic subvariety) dense

/-- **The André–Oort conjecture for pure Shimura varieties, finiteness form.** A subvariety `V` has
finitely many maximal special subvarieties, and every special subvariety contained in `V` lies in
one of them. -/
theorem andre_oort_maximal {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℝ)} (subvariety : D.IsSubvariety Γ V) :
    {Q | IsMaximalSpecial (D.IsSpecial Γ) V Q}.Finite ∧
      ∀ S, D.IsSpecial Γ S → S ⊆ V → ∃ Q, IsMaximalSpecial (D.IsSpecial Γ) V Q ∧ S ⊆ Q :=
  arithmetic.hasSpecialClosures.andre_oort_of_finite_optimal arithmetic.isNoetherian
    (zilber_pink arithmetic subvariety)

/-- **Effective Zilber–Pink for pure Shimura varieties.** Let `s` bound the rank and the structure
constants of the Lie algebra and the index of `Γ`. Every closed set `V` is cut out by automorphic
forms of weight at most some `δ`. For each such `δ` it has at most `ack 13 (δ + s + 1)` optimal
subvarieties, and each is cut out by forms of at most that weight. The bound does not depend on a
field of definition of `V`. -/
theorem zilber_pink_effective {n s : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) (size : D.toLieLattice.SizeLE s)
    (index_le : Γ.relIndex D.aut ≤ s) {V : Set (Fin n → ℝ)} (closed : D.IsZariskiClosed Γ V) :
    (∃ δ, D.IsCutOutInWeight Γ δ V) ∧ ∀ δ, D.IsCutOutInWeight Γ δ V →
      {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (δ + s + 1) ∧
        ∀ W, D.IsOptimal Γ V W → D.IsCutOutInWeight Γ (ack 13 (δ + s + 1)) W :=
  arithmetic.encard_isOptimal_le size index_le closed

/-- **Small quasi-projective models** (an effective form of theorems of Baily and Borel and of
Faltings). Let `Λ` be an arithmetic group whose elements are congruent to `1` modulo `3`, so that it
acts freely (Minkowski); such groups exist by `shimura_congruence_subgroup`. Let `s` bound its index
and the rank and the structure constants of the Lie algebra. Then cusp forms embed `Λ \ X` in
projective space, with equations over a number field, all of size at most `ack 13 (s + 1)`. So the
next two theorems apply, with this number in place of `s`. Nothing is claimed about canonical models
or the compactification. -/
theorem shimura_exists_model {n s : ℕ} {D : HermitianDatum n} {Λ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Λ) (level : ∀ γ ∈ Λ, ∀ i j, 3 ∣ (γ.1 - 1) i j)
    (size : D.toLieLattice.SizeLE s) (index_le : Λ.relIndex D.aut ≤ s) :
    ∃ (r : ℕ) (θ : Fin r → D.FrameMatrix → ℂ) (ζ : ℂ),
      D.IsModel Λ θ (ack 13 (s + 1)) ζ :=
  arithmetic.exists_isModel level size index_le

/-- **Zilber–Pink with heights.** Let `Λ ≤ Γ` be arithmetic groups, with `Λ` trivial modulo `3`, and
let `s` bound the Lie algebra, the index of `Λ` and the size of a projective model `θ` of `Λ \ X`.
Let the preimage of a closed `V ⊆ Γ \ X` have equations of size `b`: this bounds their degrees and
heights and the degree of their number field. Then `V` has at most `ack 13 (b + s + 1)` optimal
subvarieties, each has equations of that size, and the affine coordinates of the points above an
optimal point are algebraic numbers of that size (for `x j = 0` the quotient is `0`). -/
theorem zilber_pink_heights {n r s b : ℕ} {D : HermitianDatum n} {Λ Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Λ) (level : ∀ γ ∈ Λ, ∀ i j, 3 ∣ (γ.1 - 1) i j)
    (le : Λ ≤ Γ) (le_aut : Γ ≤ D.aut) (size : D.toLieLattice.SizeLE s)
    (index_le : Λ.relIndex D.aut ≤ s) {θ : Fin r → D.FrameMatrix → ℂ} {ζ : ℂ}
    (model : D.IsModel Λ θ s ζ) {V : Set (Fin n → ℝ)} (closed : D.IsZariskiClosed Γ V)
    (equations : D.IsCutOutOfSize θ b V) :
    {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (b + s + 1) ∧ ∀ W, D.IsOptimal Γ V W →
      D.IsCutOutOfSize θ (ack 13 (b + s + 1)) W ∧
        (dim (D.IsZariskiClosed Γ) W = 0 →
          ∀ x ∈ D.cone θ W, ∀ i j, AlgebraicOfSize (ack 13 (b + s + 1)) (x i / x j)) :=
  model.encard_isOptimal_le_of_isCutOutOfSize arithmetic level le le_aut size index_le closed
    equations

/-- **Zilber–Pink with polynomial bounds.** Let `Λ`, `Γ`, `θ` and `s` be as in the last theorem,
and put `κ = ack 13 (s + 1)`. The model is defined over `ℤ[ξ]` for an algebraic number `ξ` of size
`κ` with the following property. The preimage of every closed `V ⊆ Γ \ X` is cut out in some degree
`δ` over a field `K ∋ ξ` of degree at most some `d` over a purely transcendental field
`ℚ(t₁, …, tₘ)`. For all such `δ`, `K` and `d`, `V` has at most `(δ + log₂ d + 2) ^ κ` optimal
subvarieties. Each is maximal among the subvarieties of `Γ \ X` whose preimage lies in a set `Z` cut
out over `K` in at most that degree (for `Γ = Λ`, a component of `Z`), and its special closure has
complexity at most `(δ + d + 2) ^ κ`. -/
theorem zilber_pink_polynomial {n r s : ℕ} {D : HermitianDatum n} {Λ Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Λ) (level : ∀ γ ∈ Λ, ∀ i j, 3 ∣ (γ.1 - 1) i j)
    (le : Λ ≤ Γ) (le_aut : Γ ≤ D.aut) (size : D.toLieLattice.SizeLE s)
    (index_le : Λ.relIndex D.aut ≤ s) {θ : Fin r → D.FrameMatrix → ℂ} {ζ : ℂ}
    (model : D.IsModel Λ θ s ζ) :
    ∃ ξ, D.IsModel Λ θ (ack 13 (s + 1)) ξ ∧ ∀ V, D.IsZariskiClosed Γ V →
      (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ),
        K.FinitelyGeneratedOfDegree d ∧ ξ ∈ K ∧ D.IsCutOutOverField θ K δ V) ∧
      ∀ (δ d : ℕ) (K : IntermediateField ℚ ℂ),
        K.FinitelyGeneratedOfDegree d → ξ ∈ K → D.IsCutOutOverField θ K δ V →
          {W | D.IsOptimal Γ V W}.encard ≤ ((δ + Nat.log 2 d + 2) ^ ack 13 (s + 1) : ℕ) ∧
          ∀ W, D.IsOptimal Γ V W →
            (∃ Z, D.IsCutOutOverField θ K ((δ + Nat.log 2 d + 2) ^ ack 13 (s + 1)) Z ∧
              IsComponent (D.IsZariskiClosed Γ) W Z) ∧
            ∃ S, IsSpecialClosure (D.IsSpecial Γ) W S ∧
              D.ComplexityAtMost Γ ((δ + d + 2) ^ ack 13 (s + 1)) S :=
  model.exists_encard_isOptimal_le_pow arithmetic level le le_aut size index_le

/-! ### Mixed Shimura varieties -/

/-- **The Zilber–Pink conjecture for mixed Shimura varieties** (Pink, 2005), in the form of Habegger
and Pila: a subvariety `V` of `Γ \ X / u_ℂ` has finitely many optimal subvarieties. -/
theorem zilber_pink_mixed {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℂ)} (subvariety : D.IsSubvariety Γ V) :
    {W | D.IsOptimal Γ V W}.Finite :=
  arithmetic.finite_isOptimal subvariety.isClosed

/-- **The Zilber–Pink conjecture for mixed Shimura varieties, atypical form.** Let `V` be a
subvariety of a special subvariety `S`. Finitely many atypical subvarieties of `V` in `S` contain
all the others. -/
theorem zilber_pink_mixed_atypical {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {S V : Set (Fin n → ℂ)} (special : D.IsSpecial Γ S)
    (subvariety : D.IsSubvariety Γ V) (subset : V ⊆ S) :
    ∃ 𝒬 : Set (Set (Fin n → ℂ)), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, D.IsAtypical Γ S V Q) ∧
      ∀ W, D.IsAtypical Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q :=
  zilberPink_of_finite_isOptimal arithmetic.isNoetherian arithmetic.hasSpecialClosures special
    subset (zilber_pink_mixed arithmetic subvariety)

/-- **The Zilber–Pink conjecture for mixed Shimura varieties, Pink's form** (2005). Let `S` be the
least special subvariety that contains the subvariety `V` (it exists by
`mixed_shimura_subvarieties`). The intersections of `V` with the special `T ⊆ S` of codimension in
`S` greater than `dim V` all lie in one proper closed subset of `V`. -/
theorem zilber_pink_mixed_not_dense {n : ℕ} {D : MixedShimuraDatum n}
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {S V : Set (Fin n → ℂ)} (subvariety : D.IsSubvariety Γ V)
    (generic : IsSpecialClosure (D.IsSpecial Γ) V S) :
    ∃ Z, D.IsZariskiClosed Γ Z ∧ Z ⊂ V ∧ ∀ T, D.IsSpecial Γ T → T ⊆ S →
      dim (D.IsZariskiClosed Γ) V + dim (D.IsZariskiClosed Γ) T < dim (D.IsZariskiClosed Γ) S →
        V ∩ T ⊆ Z :=
  not_dense_of_finite_isOptimal arithmetic.isNoetherian arithmetic.hasSpecialClosures subvariety
    generic (zilber_pink_mixed arithmetic subvariety)

/-- **The André–Oort conjecture for mixed Shimura varieties** (a theorem of Pila, Shankar and
Tsimerman, by Gao's reduction to a bound on Galois orbits in the pure case). A subvariety in which
the special points are Zariski dense is special. -/
theorem andre_oort_mixed {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℂ)} (subvariety : D.IsSubvariety Γ V)
    (dense : ∀ Z, D.IsZariskiClosed Γ Z → (∀ P, D.IsSpecial Γ P →
      dim (D.IsZariskiClosed Γ) P = 0 → P ⊆ V → P ⊆ Z) → V ⊆ Z) : D.IsSpecial Γ V :=
  special_of_dense arithmetic.isNoetherian arithmetic.hasSpecialClosures subvariety
    (zilber_pink_mixed arithmetic subvariety) dense

/-- **The André–Oort conjecture for mixed Shimura varieties, finiteness form.** A subvariety `V` has
finitely many maximal special subvarieties, and every special subvariety contained in `V` lies in
one of them. -/
theorem andre_oort_mixed_maximal {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) {V : Set (Fin n → ℂ)} (subvariety : D.IsSubvariety Γ V) :
    {Q | IsMaximalSpecial (D.IsSpecial Γ) V Q}.Finite ∧
      ∀ S, D.IsSpecial Γ S → S ⊆ V → ∃ Q, IsMaximalSpecial (D.IsSpecial Γ) V Q ∧ S ⊆ Q :=
  arithmetic.hasSpecialClosures.andre_oort_of_finite_optimal arithmetic.isNoetherian
    (zilber_pink_mixed arithmetic subvariety)

/-- **Effective Zilber–Pink for mixed Shimura varieties.** Let `s` bound the size of the datum and
the index of `Γ`. Every closed set `V` is cut out by sums of automorphic forms whose weight, and
the numerators and denominators of whose indices, are at most some `δ`. For each such `δ` it has at
most `ack 13 (δ + s + 1)` optimal subvarieties, and each is cut out by such sums with that bound
in place of `δ`. -/
theorem zilber_pink_mixed_effective {n s : ℕ} {D : MixedShimuraDatum n}
    {Γ : Subgroup (GL (Fin n) ℤ)} (arithmetic : D.IsArithmetic Γ) (size : D.SizeLE s)
    (index_le : Γ.relIndex D.aut ≤ s) {V : Set (Fin n → ℂ)} (closed : D.IsZariskiClosed Γ V) :
    (∃ δ, D.IsCutOutInWeight Γ δ V) ∧ ∀ δ, D.IsCutOutInWeight Γ δ V →
      {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (δ + s + 1) ∧
        ∀ W, D.IsOptimal Γ V W → D.IsCutOutInWeight Γ (ack 13 (δ + s + 1)) W :=
  arithmetic.encard_isOptimal_le size index_le closed

/-- **Zilber–Pink with heights for mixed Shimura varieties.** For a datum of size at most `s` and
`0 < N ≤ s` there are an arithmetic group `Λ`, trivial modulo `N`, and a projective model `θ` of
`Λ \ X`, of index and size at most `ack 13 (s + 1)`, with two properties.
* If a rational subalgebra `U` is spanned by vectors of height at most `ω`, then `Λ (X ∩ U_ℂ)` has
  equations of size `ack 13 (ω + s + 1)`.
* Let `Γ ≥ Λ` be arithmetic, and let the preimage of a closed `V ⊆ Γ \ X / u_ℂ` have equations of
  size `b`. Then `V` has at most `ack 13 (b + s + 1)` optimal subvarieties, and each has equations
  of that size.

The claim is for this model, not for every model, and for the groups that contain `Λ`, such as the
congruence subgroups of level `N`. -/
theorem zilber_pink_mixed_heights {n s N : ℕ} {D : MixedShimuraDatum n} (size : D.SizeLE s)
    (N_pos : 0 < N) (N_le : N ≤ s) :
    ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ),
      D.IsArithmetic Λ ∧ Λ.relIndex D.aut ≤ ack 13 (s + 1) ∧
      (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ D.IsModel Λ θ (ack 13 (s + 1)) ∧
      (∀ ω U, D.IsRationalSubalgebra U → U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost ω x} →
        D.IsCutOutOfSize θ (ack 13 (ω + s + 1)) (Λ.translates (D.subdomain U))) ∧
      ∀ Γ, Λ ≤ Γ → D.IsArithmetic Γ → ∀ V b, D.IsZariskiClosed Γ V →
        D.IsCutOutOfSize θ b V →
          {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (b + s + 1) ∧
            ∀ W, D.IsOptimal Γ V W → D.IsCutOutOfSize θ (ack 13 (b + s + 1)) W :=
  size.exists_isModel_heights N_pos N_le

/-! ### What the conjecture presupposes -/

/-- In a pure Shimura variety `Γ \ X`, points and special subvarieties are subvarieties, the Krull
dimension is the complex dimension of `X` (so chains of subvarieties have bounded length), and
every subvariety lies in a least special subvariety. -/
theorem shimura_subvarieties {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) :
    (∀ y ∈ D.domain, D.IsSubvariety Γ (Γ.translates {y})) ∧
      (∀ S, D.IsSpecial Γ S → D.IsSubvariety Γ S) ∧
      IsGreatest (chainLengths (D.IsZariskiClosed Γ) D.domain) D.dim ∧
      ∀ W, D.IsSubvariety Γ W → ∃ S, IsSpecialClosure (D.IsSpecial Γ) W S :=
  ⟨fun _ ↦ arithmetic.isSubvariety_translates, arithmetic.hasSpecialClosures.isSubvariety,
    arithmetic.isGreatest_chainLengths, arithmetic.hasSpecialClosures.exists_isSpecialClosure⟩

/-- The elements of an arithmetic group `Γ` that are congruent to `1` modulo `M ≥ 1` form an
arithmetic group, of index at most `M ^ n²` times that of `Γ`. With `3 ∣ M` this gives, for every
`Γ`, groups `Λ` as in `shimura_exists_model` and the two theorems after it. -/
theorem shimura_congruence_subgroup {n M : ℕ} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) (M_pos : 0 < M) :
    ∃ Λ : Subgroup (GL (Fin n) ℤ), (∀ γ, γ ∈ Λ ↔ γ ∈ Γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) ∧
      D.IsArithmetic Λ ∧ Λ.relIndex D.aut ≤ Γ.relIndex D.aut * M ^ n ^ 2 :=
  arithmetic.exists_congruent M_pos

/-- In a mixed Shimura variety `Γ \ X / u_ℂ`, points are subvarieties, closed subsets of `X` are
preimages of subsets of the quotient, special subvarieties are subvarieties, the Krull dimension is
`dim X - dim u`, and every subvariety lies in a least special subvariety. -/
theorem mixed_shimura_subvarieties {n : ℕ} {D : MixedShimuraDatum n} {Γ : Subgroup (GL (Fin n) ℤ)}
    (arithmetic : D.IsArithmetic Γ) :
    (∀ μ ∈ D.domain, D.IsSubvariety Γ (D.saturation Γ {μ})) ∧
      (∀ W, D.IsZariskiClosed Γ W → D.saturation Γ W = W) ∧
      (∀ S, D.IsSpecial Γ S → D.IsSubvariety Γ S) ∧
      IsGreatest (chainLengths (D.IsZariskiClosed Γ) D.domain) (D.dim - Module.finrank ℚ D.u) ∧
      ∀ W, D.IsSubvariety Γ W → ∃ S, IsSpecialClosure (D.IsSpecial Γ) W S :=
  ⟨fun _ ↦ arithmetic.isSubvariety_saturation, fun _ ↦ arithmetic.saturation_eq,
    arithmetic.hasSpecialClosures.isSubvariety, arithmetic.isGreatest_chainLengths,
    arithmetic.hasSpecialClosures.exists_isSpecialClosure⟩

end Theorems
