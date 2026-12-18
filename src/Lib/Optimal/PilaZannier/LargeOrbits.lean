import Lib.Optimal.Complexity.Small
import Lib.Optimal.PilaZannier.Conjugates

/-!
# Zilber–Pink from large Galois orbits

This file deduces effective Zilber–Pink bounds from large Galois orbits and a point count. Here `P`
is a quasi-projective variety over `ℂ` with a family `G` of special subvarieties, and `cx` measures
their *complexity*, so that finitely many lie below each bound. The *special closure* of a
subvariety, or *hull* of a point, is the least special subvariety containing it. A subvariety of `V`
is *optimal* if every larger one in `V` has larger codimension in its special closure.

There are two hypotheses. The hull of a point of degree `d` over `K` has complexity at most
`(D d + 2) ^ c` (`HasLargeGaloisOrbits`). A bound `N d` passes to extensions of degree `D` as
`N (D d)`, and unchanged to fields of rational functions over `K` if `K` is countable and
`G` is defined over its algebraic closure. In a set cut out in degree `δ`, the number of optimal
points whose hull has complexity at most `N` is polynomial in `δ` and `log N`
(`HasFewOptimalPoints`).

Let `V` be cut out in degree `δ` over a countable field `K` of definition of `G`. Then the number of
its optimal subvarieties is polynomial in `δ` and `log D`, and those of dimension at most `m` lie in
a set of dimension at most `m` cut out in such a degree (`encard_isOptimal_le_and_exists_isCutOut`).
The complexity of their special closures is polynomial in `δ` and `D` (`complexityLE_of_isOptimal`).
An optimal point of degree `d` has `d` optimal conjugates, whose hulls have complexity polynomial in
`d`. So `d` is at most a power of `log d`, hence bounded. Linear sections reduce subvarieties to
points. The bounds are used in `New.Shimura.ZilberPink`.

Reference: Habegger, Pila, O-minimality and certain atypical intersections, 2016, Def. 8.1, Thms
9.8, 10.1; Daw, Ren, Applications of the hyperbolic Ax-Schanuel conjecture, 2018, Conj. 11.1, Thms
8.3, 14.2, 14.3; Barroero, Dill, Distinguished categories and the Zilber-Pink conjecture, 2021, Thm
11.1.
-/

open MvPolynomial Set Size IntermediateField Module

/-! ### Few optimal points and large Galois orbits -/

namespace QuasiProjectiveModel.SpecialStructure

variable {A : Type} {P : QuasiProjectiveModel A} {G : P.SpecialStructure} {c δ D d ω : ℕ}
  {N : ℕ → ℕ} {V W S : Set A} {p : A}
variable {k τ : Type} [Field k] [Algebra k ℂ] {t : τ → ℂ}

variable (G) in
/-- A measure of the complexity of special subvarieties, with finitely many below each bound. The
example is the denominator of the projection onto a defining Lie algebra. -/
structure Complexity where
  /-- `AtMost S N` says that the special subvariety `S` has complexity at most `N`. -/
  AtMost : Set A → ℕ → Prop
  mono : ∀ S, Monotone (AtMost S)
  finite : ∀ N, {S | G.Special S ∧ AtMost S N}.Finite

variable {cx : G.Complexity}

variable (cx) in
/-- A set that is cut out in degree `δ` has at most `(δ + 2) ^ a` optimal points whose hull has
complexity at most `2 ^ δ`. Points are counted by their images in projective space. -/
def Complexity.HasFewOptimalPoints (a : ℕ) : Prop :=
  ∀ (δ : ℕ) V, P.IsCutOut univ δ V →
    P.imageCount {p | G.IsOptimalPoint V p ∧ cx.AtMost (G.hull p) (2 ^ δ)} ≤ ((δ + 2) ^ a :)

variable (cx k) in
/-- *Large Galois orbits* over the field `k`: the hull of a point (the least special subvariety
through it) of degree at most `d` over `k` has complexity at most `N d`. In the applications `N` is
a polynomial. -/
def Complexity.HasLargeGaloisOrbits (N : ℕ → ℕ) : Prop :=
  ∀ d, ∀ p ∈ P.carrier, P.PointDegreeLE k d p → cx.AtMost (G.hull p) (N d)

/-- If Galois orbits are large over `k` with the bound `N d`, they are large with the bound
`N (D d)` over each extension of degree at most `D`, as degrees multiply. -/
theorem Complexity.HasLargeGaloisOrbits.of_finrank_le (orbits : cx.HasLargeGaloisOrbits k N)
    {K : IntermediateField k ℂ} [FiniteDimensional k K] (hK : finrank k K ≤ D) :
    cx.HasLargeGaloisOrbits K fun d => N (D * d) :=
  fun _ p hp degree => orbits _ p hp (degree.restrictScalars hK)

local notation "k̄" => algebraicClosure k ℂ

variable [Countable k]

/-- **General specialisations.** Let `k` be countable, let the model and its special subvarieties be
defined over its algebraic closure `k̄`, and let `x` be a coordinate vector of `p`. Off some
hypersurface over `k̄` that misses `x`, each specialisation of `x` with entries in `k̄` is a
coordinate vector of a point `q` of the hull of `p`, and the members through `q` of a given finite
family `𝒮` of closed sets pass through `p`. -/
theorem IsDefinedOver.exists_forall_specializesOver (defined : G.IsDefinedOver (k̄).toSubfield)
    (hp : p ∈ P.carrier) {x} (above : Proportional (P.coords p) x) {𝒮 : Set (Set A)}
    (finite : 𝒮.Finite) (closed : ∀ T ∈ 𝒮, P.IsClosed T) :
    ∃ F : MvPolynomial P.κ k̄, aeval x F ≠ 0 ∧
      ∀ y : P.κ → k̄, SpecializesOver k̄ x y → aeval y F ≠ 0 →
        ∃ q ∈ P.carrier ∩ G.hull p, Proportional (P.coords q) (y ·) ∧ ∀ T ∈ 𝒮, q ∈ T → p ∈ T := by
  -- The point lies on a subvariety `Y` over `k̄` inside its hull.
  obtain ⟨Y, _, -, cut, mem, subset⟩ := defined.exists_locus_subset (δ := 0) isCutOut_carrier hp
  have hx : x ∈ P.cone Y := ⟨p, mem, above⟩
  -- The vector `x` violates an equation `F` of the union of the members that miss `p`, and
  -- lies off a hypersurface `h` outside which the cone over `Y` is closed. Descend `F h` to `k̄`.
  let X := ⋃₀ {T ∈ 𝒮 | p ∉ T}
  have hX : P.IsClosed X := P.isNoetherian.sUnion (finite.sep _) fun T hT => closed T hT.1
  have outside : x ∉ zeroLocus ℂ (P.ideal X) :=
    mt (hX.mem_of_proportional_of_mem_zeroLocus hp above) (by simp [X])
  obtain ⟨F, equation, F_ne : eval x F ≠ 0⟩ := not_forall₂.1 outside
  obtain ⟨h, h_ne : eval x h ≠ 0, mem_cone⟩ := cut.isClosed.isZariskiOpenIn_cone x hx
  have ne : eval x (F * h) ≠ 0 := by simp [h_ne, F_ne]
  obtain ⟨H, -, H_ne, descends : ∀ y, eval (algebraMap k̄ ℂ ∘ y) (F * h) = 0 → aeval y H = 0⟩ :=
    exists_aeval_ne_zero_forall_eval_imp k̄ ne
  refine ⟨H, H_ne, fun y to_y off => ?_⟩
  -- Read `y` as a complex vector `z`. It lies over a point `q` of `Y`, as the equations of `Y` hold
  -- at the conjugates of `x`.
  let z := algebraMap k̄ ℂ ∘ y
  have to_z : SpecializesOver k̄ x z := to_y.trans (.algHom_comp y (Algebra.ofId ..))
  obtain ⟨off_F, off_h⟩ : eval z F ≠ 0 ∧ eval z h ≠ 0 := by simpa using mt (descends y) off
  have zero : z ∈ zeroLocus ℂ (P.ideal Y) := fun E hE =>
    to_z.aeval_eq_zero_of_forall_conjugate fun τ => hE _ (defined.comp_mem_cone cut τ hx)
  obtain ⟨q, hq, below⟩ : z ∈ P.cone Y := mem_cone z zero off_h
  have notMem : q ∉ X := fun mem => off_F (equation z ⟨q, mem, below⟩)
  exact ⟨q, subset hq, below,
    fun T hT on_T => by_contra fun misses => notMem ⟨T, ⟨hT, misses⟩, on_T⟩⟩

/-- **Galois orbits stay large over fields of rational functions.** Let `k` be countable, let `G` be
defined over its algebraic closure, and let `t` be algebraically independent over `k`. If the hull
of each point of degree `d` over `k` has complexity at most `N d`, the same holds for the points of
degree `d` over `k(t)`. -/
theorem Complexity.HasLargeGaloisOrbits.adjoin (free : AlgebraicIndependent k t)
    (defined : G.IsDefinedOver (k̄).toSubfield) (orbits : cx.HasLargeGaloisOrbits k N) :
    cx.HasLargeGaloisOrbits (adjoin k (range t)) N := by
  -- Specialise `p` to a point `q` of its hull, of no larger degree over `k` and off the special
  -- sets of complexity at most `N d` that miss `p`.
  rintro d p hp ⟨L, _, degree, mem⟩
  obtain ⟨i, chart⟩ := exists_coords_ne_zero hp
  obtain ⟨F, ne, general⟩ := defined.exists_forall_specializesOver hp
    (.div chart) (cx.finite (N d)) fun _ hT => G.isClosed_of_special hT.1
  obtain ⟨y, to_y, off, small⟩ := free.exists_specializesOver_aeval_ne_zero (mem · i) ne
  obtain ⟨q, ⟨q_mem, hq : q ∈ G.hull p⟩, below, through⟩ := general y to_y off
  have degree_q : P.PointDegreeLE k d q :=
    (pointDegreeLE_finrank_adjoin below fun i => (y i).2).mono (small.trans degree)
  -- The hull of `q` has complexity at most `N d`, so contains `p`. The two hulls are equal.
  have simple : cx.AtMost (G.hull q) (N d) := orbits _ q q_mem degree_q
  have p_mem : p ∈ G.hull q := through _ ⟨G.special_hull q_mem, simple⟩ (G.mem_hull q_mem)
  rwa [(G.hull_subset (G.special_hull q_mem) p_mem).antisymm (G.hull_subset (G.special_hull hp) hq)]

/-! ### Optimal subvarieties

Here `G` is defined and `V` is cut out over a countable field `K`, so that subvarieties have generic
points. -/

namespace IsDefinedOver

variable {K : Subfield ℂ} [Countable K] (hG : G.IsDefinedOver K) (hV : P.IsCutOut K δ V)
include hG hV

/-- Let `K` be algebraically closed. Fix numbers `t i`, one for each coordinate, that are
algebraically independent over `K`. For each optimal subvariety `W` of `V` there is a set `J` of
coordinates such that some generic point of `W` over `K` is an optimal point of the section of `V`
where `(x j)` is a multiple of `(t j)`, `j ∈ J`. -/
theorem exists_isGenericPoint_isOptimalPoint [IsAlgClosed K] (hW : P.IsOptimal G.Special V W)
    {t : P.κ → ℂ} (ht : AlgebraicIndependent K t) :
    ∃ (J : Finset P.κ) (p : A) (x : P.κ → ℂ), P.IsGenericPoint K W p x ∧
      G.IsOptimalPoint (P.linearSection ((↑) : J → _) (t ∘ (↑)) ∩ V) p := by
  -- An automorphism `τ` over `K` carries a transcendence basis among the coordinates of a generic
  -- point `p` to `t`. As `W` is cut out over `K`, the conjugate `p'` is generic too.
  obtain ⟨p, x, generic⟩ := IsSubvariety.exists_isGenericPoint hW.isSubvariety K
  obtain ⟨J, card_eq, basis : AlgebraicIndependent K fun j : J => x j, -⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
  have free : AlgebraicIndependent K (t ∘ ((↑) : J → _)) := ht.comp _ Subtype.val_injective
  obtain ⟨τ, image⟩ : ∃ τ : Gal(ℂ/K), (τ ∘ x) ∘ (↑) = t ∘ ((↑) : J → _) :=
    basis.exists_algEquiv_comp_eq free
  obtain ⟨δ, cut⟩ := hG.exists_isCutOut_of_isOptimal hV hW
  obtain ⟨p', mem, above⟩ := hG.comp_mem_cone cut τ ⟨p, generic.mem, generic.above⟩
  have back : SpecializesOver K (τ ∘ x) x := .of_injective x τ.toAlgHom τ.injective
  have generic' : P.IsGenericPoint K W p' (τ ∘ x) :=
    ⟨hW.isSubvariety, mem, above, fun y hy => back.trans (generic.specializes y hy)⟩
  have many : P.dim W < Fintype.card J := by simpa [card_eq] using generic.dim_lt_pointDim
  refine ⟨J, p', _, generic', ?_⟩
  rw [← image] at free ⊢
  exact hG.isOptimalPoint_linearSection hV hW generic' free many

variable (few : ∀ (ι : Type) [Fintype ι] (j : ι → P.κ) (t : ι → ℂ), AlgebraicIndependent K t →
  P.imageCount {p | G.IsOptimalPoint (P.linearSection j t ∩ V) p} ≤ ω)
include few

/-- If every linear section of `V` by numbers algebraically independent over `K` has at most `ω`
optimal points, then `V` has at most `2 ^ n * ω` optimal subvarieties. Here `n` is the number of
coordinates, and `2 ^ n` counts the sets of coordinates. -/
theorem encard_isOptimal_le :
    {W | P.IsOptimal G.Special V W}.encard ≤ (2 ^ Fintype.card P.κ * ω :) := by
  -- One vector `t` serves for all optimal subvarieties. For a set `J` of coordinates let `R J` be
  -- the set of the optimal points of the section by `t`.
  obtain ⟨t, free : AlgebraicIndependent K t⟩ := (dense_setOf_algebraicIndependent K P.κ).nonempty
  let R (J : Finset P.κ) := {p | G.IsOptimalPoint (P.linearSection ((↑) : J → _) (t ∘ (↑)) ∩ V) p}
  -- Pass to the algebraic closure. An optimal subvariety `W` is the least one through its generic
  -- point `p W` in some `R J`.
  replace hG := hG.extendScalars (algebraicClosure K ℂ)
  replace hV := hV.extendScalars (algebraicClosure K ℂ)
  set 𝒪 := {W | P.IsOptimal G.Special V W}
  choose J p x generic still using fun W : 𝒪 =>
    hG.exists_isGenericPoint_isOptimalPoint hV W.2 free.algebraicClosure
  have least {W Y : 𝒪} (same : ℂ ∙ P.coords (p Y) = ℂ ∙ P.coords (p W)) : W ≤ Y := by
    obtain ⟨_, cut⟩ := hG.exists_isCutOut_of_isOptimal hV Y.2
    have mem : p W ∈ Y.1 := cut.isClosed.mem_of_proportional (generic Y).mem (generic W).mem_carrier
      (proportional_iff_span_eq.2 same)
    exact (generic W).subset_of_isCutOut_of_mem cut mem
  have injective : ((ℂ ∙ P.coords ·) ∘ p).Injective :=
    fun _ _ same => (least same.symm).antisymm (least same)
  have subset : range p ⊆ ⋃ J, R J := range_subset_iff.2 fun W => mem_iUnion_of_mem (J W) (still W)
  calc 𝒪.encard = P.imageCount (range p) := by
        rw [imageCount, ← range_comp, injective.encard_range, encard]
    _ ≤ P.imageCount (⋃ J, R J) := imageCount_mono subset
    _ ≤ ∑ J, P.imageCount (R J) := by
        rw [imageCount, image_iUnion]
        exact encard_iUnion_le_of_fintype _
    _ ≤ ∑ J : Finset P.κ, (ω : ℕ∞) :=
        Finset.sum_le_sum fun J _ => few J _ _ (free.comp _ Subtype.val_injective)
    _ = (2 ^ Fintype.card P.κ * ω :) := by simp

/-- Let every linear section of `V` by numbers algebraically independent over `K` have at most `ω`
optimal points. Then an optimal subvariety `W` has a generic point of degree at most `ω` over
`K(t)`, for any `dim W + 1` independent coordinates `t` of it, since it is optimal in the section by
`t`. -/
theorem exists_isGenericPoint_pointDegreeLE (hW : P.IsOptimal G.Special V W) :
    ∃ p x, P.IsGenericPoint K W p x ∧ ∀ j : Fin (P.dim W + 1) → P.κ,
      AlgebraicIndependent K (x ∘ j) → P.PointDegreeLE (adjoin K (range (x ∘ j))) ω p := by
  obtain ⟨p, x, generic⟩ :=
    IsSubvariety.exists_isGenericPoint hW.isSubvariety (algebraicClosure K ℂ).toSubfield
  refine ⟨p, x, generic.restrictScalars, fun j free => ?_⟩
  have still : G.IsOptimalPoint (P.linearSection j (x ∘ j) ∩ V) p :=
    (hG.extendScalars _).isOptimalPoint_linearSection (hV.extendScalars _) hW generic
      free.algebraicClosure (by simp)
  exact (hG.extendScalars _).pointDegreeLE_of_isOptimalPoint (hV.linearSection_inter j _)
    (few _ j _ free) still

/-- Let every linear section of `V` by numbers algebraically independent over `K` have at most
`ω ≤ σ s` optimal points, where `σ` is a growth scale, and let `σ.dim s`, its bound for numbers of
variables, bound the number of coordinates. Then an optimal subvariety `W` of dimension at most `m`
has a generic point any `m + 2` coordinates of which are a zero of a nonzero polynomial over `K` of
size, so of degree, at most `σ (s + 14)` (`HasSmallRelation`). The `14` counts levels lost in
elimination. -/
theorem exists_isGenericPoint_hasSmallRelation {σ : GrowthScale} {s m : ℕ} (hω : ω ≤ σ s)
    (card : Fintype.card P.κ ≤ σ.dim s) (hW : P.IsOptimal G.Special V W) (dim_le : P.dim W ≤ m) :
    ∃ p x, P.IsGenericPoint K W p x ∧
      ∀ c : Fin (m + 2) → P.κ, HasSmallRelation (σ (s + 14)) (K : Set ℂ) (x ∘ c) := by
  -- A generic point has small degree over each basis of coordinates. So its coordinates are small
  -- roots over one basis `j`, which has `dim W + 1 < m + 2` members. Apply Perron's theorem.
  obtain ⟨p, x, generic, degree⟩ := hG.exists_isGenericPoint_pointDegreeLE hV few hW
  obtain ⟨j, free⟩ := generic.exists_algebraicIndependent
  have dim_lt : P.dim W < σ.dim s := generic.isSubvariety.dim_lt_card.trans_le card
  have roots (i) : x i ∈ smallPolyRoots (σ (s + 4)) (K ∪ range (x ∘ j)) := by
    simpa [Subfield.algebraMap_ofSubfield] using
      mem_smallPolyRoots_of_pointDegreeLE generic.above dim_lt
        (fun j h => (degree j h).mono hω) free i
  exact ⟨p, x, generic, fun c => hasSmallRelation_of_card_lt
    (by simpa using dim_lt.trans_le (σ.dim_mono le_self_add)) (by simpa) fun l => roots (c l)⟩

end IsDefinedOver

/-! ### The bounds

From here on `V` is cut out in degree `δ` over a countable field `K` of definition of `G`, optimal
points are few and Galois orbits are large. Points are counted by their images in projective space.
-/

variable {σ : GrowthScale} {s : ℕ} {K : Subfield ℂ} (hG : G.IsDefinedOver K)
  (hV : P.IsCutOut K δ V)
include hV

/-- The number of optimal points of degree at most `d` over `K`, counted by their images in
projective space, is polynomial in `δ + log D` and `log d`. Indeed their hulls have complexity at
most `(D d + 2) ^ c` (`orbits`), and the count is polynomial in its logarithm (`count`). -/
theorem imageCount_pointDegreeLE_le (count : cx.HasFewOptimalPoints c)
    (orbits : cx.HasLargeGaloisOrbits K fun d => (D * d + 2) ^ c) (d : ℕ) :
    P.imageCount {p | G.IsOptimalPoint V p ∧ P.PointDegreeLE K d p} ≤
      (((δ + Nat.log 2 D + 3) * (c + 1) * (Nat.log 2 d + 1)) ^ c :) := by
  -- The number `δ + m c` bounds the degree of `V` and the logarithm of the complexity.
  let m := Nat.log 2 D + Nat.log 2 d + 3
  have product_le : D * d + 2 ≤ 2 ^ m := by
    grw [Nat.lt_pow_succ_log_self one_lt_two D, Nat.lt_pow_succ_log_self one_lt_two d, ← pow_add]
    grind -- adding `2` at most doubles the power
  have complexity_le : (D * d + 2) ^ c ≤ 2 ^ (δ + m * c) := by
    grw [product_le, ← pow_mul, ← le_add_self]
  calc P.imageCount {p | G.IsOptimalPoint V p ∧ P.PointDegreeLE K d p}
    _ ≤ P.imageCount {p | G.IsOptimalPoint V p ∧ cx.AtMost (G.hull p) (2 ^ (δ + m * c))} :=
        imageCount_mono fun p ⟨still, degree⟩ =>
          ⟨still, cx.mono _ complexity_le (orbits d p (hV.isClosed.subset still.mem) degree)⟩
    _ ≤ ((δ + m * c + 2) ^ c :) := count _ V (hV.mono (subset_univ _) le_self_add)
    _ ≤ _ := by
        gcongr
        lia -- each term occurs in the expanded product

variable [Countable K]
include hG

/-- **Pila–Zannier for optimal points.** Let optimal points of bounded complexity be few, with the
exponent `c` (`count`), and let Galois orbits be large with the bound `(D d + 2) ^ c` (`orbits`).
Then the number of optimal points of `V` is polynomial in the degree `δ` of its equations and in
`log D`. This is stated for two sequences of bounds such that `σ s ^ σ.dim s` is at most
`σ (s + 1)` (`GrowthScale`): if `δ + log D ≤ σ s` and `c = σ.dim s`, the number is at most
`σ (s + 12)`. -/
theorem imageCount_isOptimalPoint_le (count : cx.HasFewOptimalPoints (σ.dim s))
    (orbits : cx.HasLargeGaloisOrbits K fun d => (D * d + 2) ^ σ.dim s)
    (le : δ + Nat.log 2 D ≤ σ s) :
    P.imageCount {p | G.IsOptimalPoint V p} ≤ σ (s + 12) := by
  -- There are at most `b d` optimal points of degree at most `d`.
  set X := δ + Nat.log 2 D
  let b (d) := ((X + 3) * (σ.dim s + 1) * (Nat.log 2 d + 1)) ^ σ.dim s
  have few (d) : P.imageCount {p | G.IsOptimalPoint V p ∧ P.PointDegreeLE K d p} ≤ b d :=
    imageCount_pointDegreeLE_le hV count orbits d
  -- The conjugates of an optimal point of degree `N` are optimal points of degree at most `N`. So
  -- `N ≤ b N`, hence `N` is polynomial in `X`.
  have degree_le (p) (still : G.IsOptimalPoint V p) : P.PointDegreeLE K (σ (s + 6)) p := by
    obtain ⟨N, degree : P.PointDegreeLE K N p, least⟩ := hG.exists_isLeast_pointDegreeLE hV still
    have fewer : P.PointDegreeLE K (b N) p :=
      hG.pointDegreeLE_of_imageCount_conjugates_le (hV.isClosed.subset still.mem) (few N)
        fun _ _ h => ⟨hG.isOptimalPoint_of_isConjugate hV h still, h.pointDegreeLE degree⟩
    exact degree.mono
      ((Nat.le_of_le_mul_log_pow (least fewer)).trans (by small [σ.two_mul_dim_le s]))
  -- Count once more.
  have b_le : b (σ (s + 6)) ≤ σ (s + 12) := by
    unfold b
    small [Nat.log_le_self 2 (σ (s + 6))]
  exact ((few _).trans (Nat.cast_le.2 b_le)).trans'
    (imageCount_mono fun p still => ⟨still, degree_le p still⟩)

variable (count : cx.HasFewOptimalPoints (σ s))
  (orbits : cx.HasLargeGaloisOrbits K fun d => (D * d + 2) ^ σ s)
include count orbits

/-- The bound for optimal points holds in each linear section of `V` by numbers `t` that are
algebraically independent over `K`, as it is cut out over `K(t)`. It is `(X + 2) ^ σ (s + 12)` if
`X` bounds `δ + log D`. -/
theorem imageCount_linearSection_le {X : ℕ} (le : δ + Nat.log 2 D ≤ X) (ι : Type) [Fintype ι]
    (j : ι → P.κ) (t : ι → ℂ) (free : AlgebraicIndependent K t) :
    P.imageCount {p | G.IsOptimalPoint (P.linearSection j t ∩ V) p} ≤ σ.exp (X + 2) (s + 12) :=
  imageCount_isOptimalPoint_le (hG.extendScalars _) (hV.linearSection_inter j t) count
    (orbits.adjoin free (hG.extendScalars _)) ((σ.add_two_le_pow ..).trans' (by omega))

/-- **Zilber–Pink from large Galois orbits.** Let `V` be cut out in degree `δ` over a countable
field `K` of definition of `G`. Assume `HasFewOptimalPoints` with the exponent `σ s` and
`HasLargeGaloisOrbits` with the bound `(D d + 2) ^ σ s`, and let `σ s` bound the number of
coordinates. Put `ω = (δ + ⌊log₂ D⌋ + 2) ^ σ (s + 27)`. Then `V` has at most `ω` optimal
subvarieties. Those of dimension at most `m` lie in a set of dimension at most `m` that is cut out
in degree `ω` over `K`. -/
theorem encard_isOptimal_le_and_exists_isCutOut (card : Fintype.card P.κ ≤ σ s) :
    let ω := σ.exp (δ + Nat.log 2 D + 2) (s + 27)
    {W | P.IsOptimal G.Special V W}.encard ≤ ω ∧ ∀ m, ∃ Z, P.IsCutOut K ω Z ∧ P.dim Z ≤ m ∧
      ∀ W, P.IsOptimal G.Special V W → P.dim W ≤ m → W ⊆ Z := by
  -- In the scale `τ` of powers of `δ + log D + 2`, all linear sections have at most `τ (s + 12)`
  -- optimal points. There is one section for each of the `2 ^ n` sets of coordinates.
  set τ := σ.exp (δ + Nat.log 2 D + 2)
  have few := imageCount_linearSection_le hG hV count orbits le_rfl
  replace card : Fintype.card P.κ ≤ τ.dim (s + 12) := card.trans (σ.mono le_self_add)
  have number : {W | P.IsOptimal G.Special V W}.encard ≤ τ (s + 26) :=
    (hG.encard_isOptimal_le hV few).trans (Nat.cast_le.2 (by small))
  refine ⟨number.trans (Nat.cast_le.2 (by small)), fun m => ?_⟩
  -- The optimal `W` of dimension at most `m` are few, and any `m + 2` coordinates of a generic
  -- point have a small relation. The products of these relations cut out `Z`, one level higher.
  let 𝒲 := {W | P.IsOptimal G.Special V W ∧ P.dim W ≤ m}
  have related (W) (hW : W ∈ 𝒲) : ∃ p x, P.IsGenericPoint K W p x ∧
      ∀ c : Fin (m + 2) → P.κ, HasSmallRelation (τ (s + 26)) (K : Set ℂ) (x ∘ c) :=
    hG.exists_isGenericPoint_hasSmallRelation hV few (s := s + 12) le_rfl card hW.1 hW.2
  obtain ⟨Z, cut : P.IsCutOut K (τ (s + 27)) Z, dim_le, contains⟩ :=
    exists_isCutOut_dim_le ((encard_le_encard fun _ => And.left).trans number) related
  exact ⟨Z, cut, dim_le, fun W hW le => contains W ⟨hW, le⟩⟩

/-- **The special closures of optimal subvarieties lie in a finite list.** Let `V` be cut out in
degree `δ` over a countable field `K` of definition of `G`. Assume `HasFewOptimalPoints` with the
exponent `σ s` and `HasLargeGaloisOrbits` with the bound `(D d + 2) ^ σ s`. Then the least special
subvariety `S` containing an optimal subvariety `W` of `V` has complexity at most
`(δ + D + 2) ^ σ (s + 26)`. There are finitely many special subvarieties below each bound. -/
theorem complexityLE_of_isOptimal (hW : P.IsOptimal G.Special V W)
    (hS : Zariski.IsSpecialClosure G.Special W S) : cx.AtMost S (σ.exp (δ + D + 2) (s + 26)) := by
  -- Sections have at most `τ (s + 12)` optimal points. This bounds the degree of a generic point
  -- `p` of `W`, whose hull is `S`, over the field `L` of a transcendence basis `j` of coordinates.
  set τ := σ.exp (δ + D + 2)
  obtain ⟨p, x, generic, degree⟩ := hG.exists_isGenericPoint_pointDegreeLE hV
    (imageCount_linearSection_le hG hV count orbits (by grw [Nat.log_le_self])) hW
  obtain rfl : S = G.hull p := hS.unique (hG.isSpecialClosure_hull generic)
  obtain ⟨j, free⟩ := generic.exists_algebraicIndependent
  let L := adjoin K (range (x ∘ j))
  replace degree : P.PointDegreeLE L (τ (s + 12)) p := degree j free
  -- Galois orbits over `L` are large too, so the complexity is polynomial in this degree and `D`.
  have orbits_L : cx.HasLargeGaloisOrbits L fun d => (D * d + 2) ^ τ.dim s :=
    orbits.adjoin free (hG.extendScalars _)
  have polynomial : (D * τ (s + 12) + 2) ^ τ.dim s ≤ τ (s + 26) := by
    small [le_add_self.trans (σ.le_pow s (δ + D))]
  exact cx.mono _ polynomial (orbits_L _ p generic.mem_carrier degree)

end QuasiProjectiveModel.SpecialStructure
