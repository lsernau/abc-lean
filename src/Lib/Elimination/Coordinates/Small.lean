import Lib.Elimination.Derivation.Jacobian

/-!
# Functions of bounded size on a function field

This file defines the functions of bounded degree and height on a function field `K / k` with an
*affine model* `X`: generators, among them a transcendence basis (`AffineModel`). An integer
polynomial has *size* `g` if its degree is at most `g` and its `ℓ¹`-norm at most `2 ^ g`. A *scale*
`σ` is a pair of fast growing sequences, `σ s` for sizes and `σ.dim s` for numbers of variables. A
function is *small*, of *level* `s`, if it is a root of a nonzero polynomial of size `σ s` over the
transcendence basis and finitely many chosen constants `𝔠` (`AffineModel.smallFunctions`).

Let the generators be few and small, the constants few (`IsSmallModel`), and `σ s ≤ σ.dim (s + 1)`
for all `s` (`σ.Absorbs id`). Then there are boundedly many functions of a given level
(`IsSmallModel.ncard_le`), so they form a small family (`IsSmallModel.isSmallFamily`), to which the
bounds for equations of `Lib.Elimination.Ideal.Relation` apply. In characteristic zero, Jacobians of
small functions are small (`IsSmallModel.jacobian_mem_smallFunctions`). If the roots of small
polynomials (*small roots*) over a transcendence basis generate the field, they are themselves such
generators (`ofSmallRoots`). `Lib.Elimination.Coordinates.GenericAtLevel` evaluates them at points.

Reference: Seidenberg, Constructions in algebra, 1974; cf. van den Dries, Schmidt, Bounds in the
theory of polynomial rings over fields. A nonstandard approach, 1984.
-/

namespace FunctionField

open Set Size

variable {k K : Type} [Field k] {𝔠 : Finset k} [Field K] [Algebra k K] {ν : Type} [Finite ν]

/-- A finite set has finitely many small roots over it. -/
instance {g : ℕ} {B : Set K} [Finite B] : Finite (smallPolyRoots g B) :=
  (finite_smallPolyRoots (toFinite B)).to_subtype

namespace AffineModel

variable (X : AffineModel k K ν 𝔠) (σ : GrowthScale) (s : ℕ)

/-- The small functions of level `s`: the roots in `K` of the nonzero polynomials of size `σ s` over
the transcendence basis of `X` and the constants `𝔠`. For `K = ℚ(t)` and the basis `t` they are
rational functions of bounded degree and height. -/
abbrev smallFunctions : Set K :=
  smallPolyRoots (σ s) (algebraMap k K '' 𝔠 ∪ range X.parameters)

/-- The coordinates `X` have level `s`: their number is bounded and each is a small function of
level `s`. So they define an affine variety of bounded dimension, degree and height. -/
structure IsSmallModel : Prop where
  /-- The coordinates and the constants `𝔠` number at most `σ.dim s` together. -/
  dim_le : Nat.card ν + 𝔠.card ≤ σ.dim s
  /-- Each coordinate is a small function of level `s`. -/
  x_mem : ∀ b, X.x b ∈ X.smallFunctions σ s

variable {X σ s} {t : ℕ} {a : K} {u : Fin X.n → K} {κ : Type}

variable (X) in
/-- There are finitely many functions of level `s`. -/
theorem finite_smallFunctions : (X.smallFunctions σ s).Finite := finite_smallPolyRoots (toFinite _)

/-- A function of level `s` has every higher level. -/
theorem smallFunctions_mono (le : s ≤ t) :
    X.smallFunctions σ s ⊆ X.smallFunctions σ t := fun _ ha => mem_smallPolyRoots_of_le ha le

/-- Functions of level `s`, together with the constants `𝔠`, all have level `s`. -/
theorem union_range_subset_smallFunctions {v : κ → K} (hv : ∀ j, v j ∈ X.smallFunctions σ s) :
    algebraMap k K '' 𝔠 ∪ range v ⊆ X.smallFunctions σ s :=
  union_subset (fun _ ha ↦ mem_smallPolyRoots_of_mem (.inl ha)) (range_subset_iff.2 hv)

/-- Coordinates of level `s` have every higher level. -/
theorem IsSmallModel.mono (h : X.IsSmallModel σ s) (le : s ≤ t) : X.IsSmallModel σ t :=
  ⟨GrowthScale.le_dim_of_level_le h.dim_le le, fun b => smallFunctions_mono le (h.x_mem b)⟩

/-- **A variety of bounded degree has a small model.** Let `σ` grow so fast that
`σ i ≤ σ.dim (i + 1)` (`hσ`). Let at most `σ s` functions `x` generate `K / k`, and let them be
roots of polynomials of size `σ s` over a set `S` of constants and few algebraically independent
parameters (`IsSmallFamily`). Then they are coordinates of level `s + 70` (`IsSmallModel`) over
finitely many constants: the parameters can be chosen among the `x`. -/
theorem _root_.Size.IsSmallFamily.exists_isSmallModel [Fintype ν] {x : ν → K}
    {S : Set k} (h : IsSmallFamily σ s S (range x)) (hσ : σ.Absorbs id)
    (top : IntermediateField.adjoin k (range x) = ⊤) (card : Fintype.card ν ≤ σ s) :
    ∃ (𝔠 : Finset k) (X : AffineModel k K ν 𝔠), X.x = x ∧ X.IsSmallModel σ (s + 70) := by
  -- The equations of the family involve only few constants `A`.
  obtain ⟨A, -, A_le, family⟩ := h.exists_finset_constants_card_le hσ
  obtain ⟨X, rfl⟩ := exists_x_eq top A
  have few : Nat.card ν + A.card ≤ σ.dim (s + 70) := by
    rw [Nat.card_eq_fintype_card]
    small
  -- They can be rewritten over the transcendence basis among the coordinates.
  have root (b) : X.x b ∈ X.smallFunctions σ (s + 70) :=
    family.mem_smallPolyRoots_of_isAlgebraic (range_comp_subset_range ..) (mem_range_self b)
      (X.basis.isAlgebraic_field.isAlgebraic _)
  exact ⟨A, X, rfl, few, root⟩

section OfSmallRoots

variable {n : ℕ} {z : Fin n → K} (hz : IsTranscendenceBasis k z)
  (top : IntermediateField.adjoin k (smallPolyRoots (σ s) (algebraMap k K '' 𝔠 ∪ range z)) = ⊤)

/-- Suppose that `K / k` is generated by the roots of size `σ s` over a transcendence basis `z` and
the constants `𝔠`. Then all these roots are the coordinates of an affine model, with the
parameters `z`. -/
def ofSmallRoots : AffineModel k K (smallPolyRoots (σ s) (algebraMap k K '' 𝔠 ∪ range z)) 𝔠 where
  n := n
  x := (↑)
  basisIndex i := ⟨z i, mem_smallPolyRoots_of_mem (.inr ⟨i, rfl⟩)⟩
  adjoin_x := by rwa [Subtype.range_coe]
  basis := hz

/-- **Small roots that generate are a small model.** If the parameters `z` and the constants number
at most `σ.dim s` together, and `σ.Absorbs id`, then the roots of size `σ s` over them are few. So
the coordinates `ofSmallRoots` have level `s + 10`. -/
theorem isSmallModel_ofSmallRoots (hσ : σ.Absorbs id) (few : 𝔠.card + n ≤ σ.dim s) :
    (ofSmallRoots hz top).IsSmallModel σ (s + 10) where
  dim_le := by
    have count : (smallPolyRoots (σ s) (algebraMap k K '' 𝔠 ∪ range z)).ncard ≤ σ.dim (s + 7) :=
      (isSmallFamily_smallPolyRoots hσ hz.1 (by simpa using few)).ncard_le
    rw [Nat.card_coe_set_eq]
    small [le_of_add_le_left few]
  x_mem a := mem_smallPolyRoots_of_le a.2 le_self_add

end OfSmallRoots

/-- Coordinates of level `s` on the scale `σ` have level `t ≥ σ s` on any scale `τ`. -/
theorem IsSmallModel.of_size_le {τ : GrowthScale} (h : X.IsSmallModel σ s) (le : σ s ≤ t) :
    X.IsSmallModel τ t where
  dim_le := τ.le_dim_of_le_add_two (by grw [h.dim_le, σ.dim_le_size, le, ← le_self_add])
  x_mem b := smallPolyRoots_mono (le.trans τ.strictMono.le_apply) Subset.rfl (h.x_mem b)

/-- Coordinates of level `s` number at most `σ.dim s`. -/
theorem IsSmallModel.card_le [Fintype ν] (h : X.IsSmallModel σ s) : Fintype.card ν ≤ σ.dim s := by
  simpa using le_of_add_le_left h.dim_le

/-- For coordinates of level `s`, the transcendence degree is at most `σ.dim s`. -/
theorem IsSmallModel.card_fin_le (h : X.IsSmallModel σ s) : Fintype.card (Fin X.n) ≤ σ.dim s := by
  grw [Fintype.card_fin, X.n_le_card, ← h.dim_le, ← le_self_add]

/-- For coordinates of level `s`, the transcendence degree is at most `σ s`. -/
theorem IsSmallModel.n_le (h : X.IsSmallModel σ s) : X.n ≤ σ s := by
  simpa using h.card_fin_le.trans (σ.dim_le_size s)

/-- For coordinates of level `s`, an algebraically independent family has at most `σ s` members. -/
theorem IsSmallModel.card_le_of_algebraicIndependent [Fintype κ] (h : X.IsSmallModel σ s)
    {τ : κ → K} (hτ : AlgebraicIndependent k τ) : Fintype.card κ ≤ σ s :=
  le_trans (by simpa [X.basis.trdeg_eq_fintypeCard] using hτ.cardinalMk_le_trdeg) h.n_le

/-- For coordinates of level `s`, a function of level `s` that is algebraic over finitely many
functions `u` of level `s` is a root of a nonzero polynomial of size `σ (s + 10)` over `u` and the
constants `𝔠`. -/
theorem IsSmallModel.mem_smallPolyRoots_of_isAlgebraic (h : X.IsSmallModel σ s)
    (ha : a ∈ X.smallFunctions σ s) [Finite κ] {u : κ → K} (hu : ∀ j, u j ∈ X.smallFunctions σ s)
    (algebraic : IsAlgebraic (IntermediateField.adjoin k (range u)) a) :
    a ∈ smallPolyRoots (σ (s + 10)) (algebraMap k K '' 𝔠 ∪ range u) :=
  mem_smallPolyRoots_of_isAlgebraic_adjoin X.basis.1 h.card_fin_le hu ha algebraic

/-- **A transcendence basis in a set of small functions.** Let there be at most `σ.dim s`
coordinates and no chosen constants. Let the coordinates and the members of `S` have integer
equations of degree and logarithmic height at most `σ s` over the transcendence basis. Then `S`
contains algebraically independent functions `τ` such that all members of `S` have equations over
`τ` with the bound `σ (s + 10)`. -/
theorem IsSmallModel.exists_algebraicIndependent_subset {X : AffineModel k K ν}
    (h : X.IsSmallModel σ s) {S : Set K} (hS : S ⊆ X.smallFunctions σ s) :
    ∃ (p : ℕ) (τ : Fin p → K), AlgebraicIndependent k τ ∧ range τ ⊆ S ∧
      S ⊆ smallPolyRoots (σ (s + 10)) (range τ) := by
  -- Take a maximal independent family `τ` in `S`. The algebraic equations over it can be taken
  -- small.
  obtain ⟨p, τ, free, subset, algebraic⟩ := X.fg.exists_algebraicIndependent_subset S
  have small (i) : τ i ∈ X.smallFunctions σ s := hS (subset ⟨i, rfl⟩)
  refine ⟨p, τ, free, subset, fun a ha ↦ ?_⟩
  simpa using h.mem_smallPolyRoots_of_isAlgebraic (hS ha) small (algebraic a ha)

/-- If `σ.Absorbs id` and the coordinates have level `s`, a set of functions of level `t ≥ s` has at
most `σ (t + 6)` elements. -/
theorem IsSmallModel.ncard_le (hσ : σ.Absorbs id) (h : X.IsSmallModel σ s) {Y : Set K}
    (hY : Y ⊆ X.smallFunctions σ t) (le : s ≤ t := by omega) : Y.ncard ≤ σ (t + 6) := by
  have few : (algebraMap k K '' 𝔠 ∪ range X.parameters).ncard ≤ σ.dim t := by
    grw [ncard_union_le, ncard_image_le, ncard_coe_finset, ncard_range_le_card, Fintype.card_fin,
      X.n_le_card, add_comm, (h.mono le).dim_le]
  exact (ncard_le_of_subset_smallPolyRoots hσ (toFinite _) few hY).2

/-- If `σ.Absorbs id` and the coordinates have level `s`, a set of functions of level `t ≥ s` is a
small family of level `t + 7` over the constants `𝔠`: its members are few, and are small roots over
algebraically independent parameters. -/
theorem IsSmallModel.isSmallFamily (hσ : σ.Absorbs id) (h : X.IsSmallModel σ s) {Y : Set K}
    (hY : Y ⊆ X.smallFunctions σ t) (le : s ≤ t := by omega) :
    IsSmallFamily σ (t + 7) (𝔠 : Set k) Y :=
  .of_algebraicIndependent X.basis.1 (by small [h.card_fin_le]) (X.finite_smallFunctions.subset hY)
    (by small [h.ncard_le hσ hY]) (by small)

/-- If `σ.Absorbs id`, in characteristic zero and for coordinates of level `s`, the Jacobian
`det (D j (u i))` of functions `u` of level `s` has level `s + 43`. -/
theorem IsSmallModel.jacobian_mem_smallFunctions [CharZero k] (hσ : σ.Absorbs id)
    (hX : X.IsSmallModel σ s) (hu : ∀ i, u i ∈ X.smallFunctions σ s) :
    jacobian X.D u ∈ X.smallFunctions σ (s + 43) :=
  det_mem_smallPolyRoots (s := s + 30) (by simpa using by small [hX.n_le]) fun i j ↦
    X.basis.apply_mem_smallPolyRoots (hu i) j

/-- Let `V` contain all functions of level `t` that lie in `O`. For functions `a` and `b` of level
`s`, where `s + 10 ≤ t`, the inequality `|a| ≤ |b|` at `O` implies the same inequality at `V`. -/
theorem valuation_le_of_inter_subset {O V : ValuationSubring K}
    (subset : X.smallFunctions σ t ∩ O ⊆ V)
    {b : K} (ha : a ∈ X.smallFunctions σ s) (hb : b ∈ X.smallFunctions σ s)
    (le : O.valuation a ≤ O.valuation b)
    (hs : s + 10 ≤ t := by omega) : V.valuation a ≤ V.valuation b := by
  obtain rfl | ne := eq_or_ne b 0
  · simpa using le
  rw [ValuationSubring.valuation_le_iff_div_mem _ ne] at le ⊢
  exact subset ⟨smallFunctions_mono hs (div_mem_smallPolyRoots ha hb), le⟩

end AffineModel

end FunctionField


