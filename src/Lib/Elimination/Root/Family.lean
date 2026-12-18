import Lib.Polynomial.Derivative.Bivariate
import Lib.Elimination.Ideal.Cramer
import Lib.Elimination.Polynomial.Factor
import Lib.Polynomial.Derivative.Directional
import Lib.Polynomial.Homogeneous.Direction

/-!
# Finite families of algebraic functions of bounded size

This file describes finite sets of algebraic functions of bounded complexity in a field extension
`K / k`. The *roots of size* `g` over a set `S` of *constants* (`smallPolyRoots g S`) are the roots
of the nonzero one-variable polynomials that arise, by substituting constants, from integer
polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. *Small* means of size `σ s` and
*few* means at most `σ.dim s`, for two increasing sequences of bounds (`GrowthScale`); each result
raises `s` by an absolute constant. A *small family* over `S ⊆ k` (`IsSmallFamily`) is a set of few
small roots over `S` and few parameters that are algebraically independent over `k`.

By Perron's theorem the choice of parameters does not matter: a member that is algebraic over other
members is a small root over `S` and them (`IsSmallFamily.mem_smallPolyRoots_of_isAlgebraic`). Few
small roots over the family may be added to it (`IsSmallFamily.union_smallPolyRoots`). Small
families are the form in which function fields of bounded complexity are given to later files.

Reference: D'Andrea, Krick, Sombra, Heights of varieties in multiprojective spaces and arithmetic
Nullstellensätze, 2013, Thm 0.4 in arXiv 1103.4561 (Perron's theorem).
-/

open MvPolynomial Set

namespace Size

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s g g' : ℕ}

/-! ### Definition and first properties -/

/-- `W` is a *small family* of level `s` over the constants `S`: it has at most `σ.dim s` elements,
and they are roots of size `σ s` over `S` and at most `σ.dim s` *parameters*, algebraically
independent over `k`. It models the coordinates of the generic point of a variety of bounded degree
and height, such as `x` and `√(x ^ 3 + 1)` with the parameter `x`. -/
structure IsSmallFamily (σ : GrowthScale) (s : ℕ) (S : Set k) (W : Set K) : Prop where
  finite : W.Finite
  ncard_le : W.ncard ≤ σ.dim s
  /-- The members are small roots over few parameters `u`. -/
  exists_parameters : ∃ (n : ℕ) (u : Fin n → K), AlgebraicIndependent k u ∧ n ≤ σ.dim s ∧
    W ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range u)

variable {S S' : Set k} {W Y : Set K} {a : K}

/-- A subset of a small family is one over any larger set of constants, at any level `t` of a scale
`τ` that has larger bounds. -/
theorem IsSmallFamily.of_le {τ : GrowthScale} {t : ℕ} (h : IsSmallFamily σ s S W)
    (dim_le : σ.dim s ≤ τ.dim t) (size_le : σ s ≤ τ t) (hS : S ⊆ S') (hY : Y ⊆ W) :
    IsSmallFamily τ t S' Y where
  finite := h.finite.subset hY
  ncard_le := ((ncard_le_ncard hY h.finite).trans h.ncard_le).trans dim_le
  exists_parameters :=
    have ⟨n, u, free, few, root⟩ := h.exists_parameters
    ⟨n, u, free, few.trans dim_le, (hY.trans root).trans (smallPolyRoots_mono size_le (by gcongr))⟩

theorem IsSmallFamily.mono {t : ℕ} (h : IsSmallFamily σ s S W) (hst : s ≤ t) (hS : S ⊆ S')
    (hY : Y ⊆ W) : IsSmallFamily σ t S' Y :=
  h.of_le (σ.dim_mono hst) (σ.mono hst) hS hY

/-- A family that is small for the bounds `(m + 2) ^ σ s` is small in each scale `τ` in which `m` is
a size and `σ s` an exponent. -/
theorem IsSmallFamily.of_pow {τ : GrowthScale} {m t : ℕ} (h : IsSmallFamily (σ.exp (m + 2)) s S W)
    (exponent : σ s ≤ τ.dim t) (m_le : m ≤ τ t) : IsSmallFamily τ (t + 2) S W :=
  have power : (m + 2) ^ σ s ≤ τ (t + 2) := by small [exponent, m_le]
  h.of_le (exponent.trans (by small)) power le_rfl le_rfl

/-- At most `σ.dim s` roots of size `σ s` over `S` and an algebraically independent family of at
most `σ.dim s` parameters, with any index set, form a small family of level `s`. -/
theorem IsSmallFamily.of_algebraicIndependent {κ : Type*} [Fintype κ] {u : κ → K}
    (free : AlgebraicIndependent k u) (few : Fintype.card κ ≤ σ.dim s) (finite : W.Finite)
    (card : W.ncard ≤ σ.dim s) (small : W ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range u)) :
    IsSmallFamily σ s S W :=
  let e := (Fintype.equivFin κ).symm
  ⟨finite, card, _, u ∘ e, free.comp e e.injective, few, by rwa [e.surjective.range_comp]⟩

/-- At most `σ.dim s` roots of size `σ s` over `S` and one transcendental parameter form a small
family of level `s`, as the coordinates of a curve do. -/
theorem IsSmallFamily.of_transcendental (free : Transcendental k a) (finite : W.Finite)
    (card : W.ncard ≤ σ.dim s) (small : W ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ {a})) :
    IsSmallFamily σ s S W :=
  ⟨finite, card, 1, ![a], algebraicIndependent_iff_transcendental.2 free, by small,
    by rwa [Matrix.range_cons_empty]⟩

/-- A set of at most `σ.dim s` elements is a small family of level `s` if each tuple of members that
is algebraically dependent over `k` is a zero of a nonzero polynomial of size `σ s` over `S`. A
maximal tuple without such a relation serves as parameters. -/
theorem IsSmallFamily.of_hasSmallRelation (finite : W.Finite) (card : W.ncard ≤ σ.dim s)
    (related : ∀ d ≤ W.ncard, ∀ x : Fin d → K, range x ⊆ W → ¬ AlgebraicIndependent k x →
      HasSmallRelation (σ s) (algebraMap k K '' S) x) :
    IsSmallFamily σ s S W := by
  have := finite.to_subtype
  obtain ⟨d, T, free, root⟩ :=
    exists_not_hasSmallRelation_forall_mem_smallPolyRoots σ s (algebraMap k K '' S) ((↑) : W → K)
  have few : d ≤ W.ncard := by simpa using Nat.card_le_card_of_injective T T.injective
  exact ⟨finite, card, d, _, not_imp_comm.1 (related d few _ (by simp [range_subset_iff])) free,
    few.trans card, fun a ha ↦ root ⟨a, ha⟩⟩

/-- Members of a small family of level `s` over `S` that are algebraically dependent over `k` are a
zero of a nonzero polynomial of size `σ (s + 10)` over `S`, by Perron's theorem. -/
theorem IsSmallFamily.hasSmallRelation (h : IsSmallFamily σ s S W) {ι : Type*} [Finite ι]
    {x : ι → K} (mem : range x ⊆ W) (dependent : ¬ AlgebraicIndependent k x) :
    HasSmallRelation (σ (s + 10)) (algebraMap k K '' S) x :=
  have ⟨_, _, free, few, root⟩ := h.exists_parameters
  hasSmallRelation_of_mem_smallPolyRoots free (by simpa) (fun i ↦ root (mem ⟨i, rfl⟩)) dependent

/-- A part of a set with at most `N` elements is listed by a tuple of length at most `N`. -/
theorem _root_.Set.Finite.exists_le_range_eq {α : Type*} {W Y : Set α} {N : ℕ} (finite : W.Finite)
    (few : W.ncard ≤ N) (subset : Y ⊆ W) : ∃ n ≤ N, ∃ y : Fin n → α, range y = Y := by
  obtain ⟨n, y, injective, rfl⟩ := (finite.subset subset).fin_param
  exact ⟨n, by simpa [ncard_range_of_injective injective] using
    (ncard_le_ncard subset finite).trans few, y, rfl⟩

/-- If `σ` grows fast (`σ.Absorbs id`), a small family of level `s` over `S` is one of the same
level over a subset of at most `σ (s + 5)` constants. -/
theorem IsSmallFamily.exists_finset_constants_card_le (hσ : σ.Absorbs id)
    (h : IsSmallFamily σ s S W) :
    ∃ C : Finset k, ↑C ⊆ S ∧ C.card ≤ σ (s + 5) ∧ IsSmallFamily σ s (C : Set k) W := by
  -- Each of the few members is a root over few constants. Collect these, and keep the parameters.
  have : Finite W := h.finite.to_subtype
  have few : Nat.card W ≤ _ := h.ncard_le
  obtain ⟨n, u, free, few_u, small⟩ := h.exists_parameters
  obtain ⟨C, subset, card_le, over_C⟩ :=
    exists_finset_forall_mem_smallPolyRoots fun a : W ↦ small a.2
  exact ⟨C, subset, card_le.trans (by small), h.finite, h.ncard_le, n, u, free, few_u,
    fun a ha ↦ over_C ⟨a, ha⟩⟩

/-! ### Changing the parameters and adding members -/

/-- **Change of transcendence basis.** Let `Y` be a subset of a small family of level `s` over `S`.
A member that is algebraic over `k(Y)` is a root of size `σ t` over `S` and `Y`, if `t ≥ s + 10`. -/
theorem IsSmallFamily.mem_smallPolyRoots_of_isAlgebraic {t : ℕ} (h : IsSmallFamily σ s S W)
    (hY : Y ⊆ W) (ha : a ∈ W) (alg : IsAlgebraic (IntermediateField.adjoin k Y) a)
    (le : s + 10 ≤ t := by omega) : a ∈ smallPolyRoots (σ t) (algebraMap k K '' S ∪ Y) := by
  have := (h.finite.subset hY).to_subtype
  obtain ⟨n, u, free, few, small⟩ := h.exists_parameters
  rw [← Subtype.range_coe (s := Y)] at alg ⊢
  exact mem_smallPolyRoots_of_le
    (mem_smallPolyRoots_of_isAlgebraic_adjoin free
      (by simpa) (fun i ↦ small (hY i.2)) (small ha) alg)
    le

/-- **Small families descend from an extension field.** Let the image of `W` in an extension field
consist of at most `σ.dim s` roots of polynomials of size (degree and logarithmic height) `σ s` over
`S` and at most `σ.dim s` independent parameters of that field. Then `W` is such a family with
parameters in `K` at level `s + 10`, as `σ (s + 10)` is the size of the relations between dependent
members. -/
theorem IsSmallFamily.of_image {L : Type*} [Field L] [Algebra k L] (φ : K →ₐ[k] L)
    (h : IsSmallFamily σ s S (φ '' W)) : IsSmallFamily σ (s + 10) S W := by
  have card : W.ncard ≤ σ.dim s := (ncard_image_of_injective W φ.injective).ge.trans h.ncard_le
  refine .of_hasSmallRelation (h.finite.of_finite_image φ.injective.injOn) (by small)
    fun d _ x mem dependent ↦ ?_
  -- Dependent members have dependent images, and these have a small relation.
  have related : HasSmallRelation (σ (s + 10)) (φ '' (algebraMap k K '' S)) (φ ∘ x) := by
    simpa [image_image] using! h.hasSmallRelation ((range_comp ..).le.trans (image_mono mem))
      (mt (.of_comp φ) dependent)
  -- The relation comes from `K`, since `φ` is injective.
  exact (hasSmallRelation_map_iff φ.toRingHom.injective).1 related

/-- Adding at most `σ.dim s` roots of size `σ s` over `S` and `W` to a small family `W` of level `s`
gives a small family of level `s + 10`. -/
theorem IsSmallFamily.union_smallPolyRoots (h : IsSmallFamily σ s S W) (hY : Y.Finite)
    (card : Y.ncard ≤ σ.dim s) (small : Y ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ W)) :
    IsSmallFamily σ (s + 10) S (W ∪ Y) where
  finite := h.finite.union hY
  ncard_le := by small [h.ncard_le]
  exists_parameters := by
    obtain ⟨n, u, free, few, root⟩ := h.exists_parameters
    exact ⟨n, u, free, by small, union_subset (by small) fun y hy ↦
      mem_smallPolyRoots_trans h.finite h.ncard_le (small hy) root⟩

end Size
