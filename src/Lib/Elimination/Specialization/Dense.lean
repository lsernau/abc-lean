import Lib.Elimination.Polynomial.Factor
import Lib.Elimination.Variety.Component
import Lib.Elimination.Coordinates.Small
import Lib.Field.PointSpecialization
import Lib.Polynomial.Homogeneous.Homogenize

/-!
# Zariski density up to a bounded degree

This file develops a quantitative form of Zariski density. A variety over a field `k` is given by a
generic point `x`, and its rational points are the specializations of `x` in `k` (`rationalPoints`).
A set of points is dense at `x` up to degree `b` (`IsDenseUpToDegree`) if `x` lies on every
hypersurface of degree at most `b` that contains the set. A variety is small at level `s`
(`IsSmallFamily`) if it has boundedly many coordinates, with equations of size `σ s` over boundedly
many independent parameters, where size bounds degree and logarithmic height and `σ` is a rapidly
increasing sequence.

Points and smallness persist under algebraic base change, and density under any base change. The
density of the rational points passes, up to a lower degree, to images under rational maps
(`IsDenseUpToDegree.image`). A rational point lies on every conjugate of a geometric component, so
in characteristic zero a small variety with dense rational points is geometrically irreducible
(`IsDenseUpToDegree.isIntegrallyClosedIn`). Density also gives families of points with no relation
of a given size (`IsDenseUpToDegree.exists_not_hasSmallRelation`). In characteristic zero, any set
of points with boundedly many coordinates is the union of few parts that are dense on varieties of
bounded degree (`hasDenseCover`): its equations of bounded degree define a set with few components,
by Bézout's theorem; where it is not dense on a component, its part there has further equations, and
the dimension drops. These results are used in `New.GeneralType.UniformBounds`.

Reference: Breuillard, Green, Tao, Approximate subgroups of linear groups, 2011, Def. 3.6 and Lemma
A.4 in arXiv 1005.1881 (without explicit bounds).
-/

namespace Uniform

open MvPolynomial IntermediateField Set Size Function FunctionField

variable {k K L ν μ I : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {σ : GrowthScale} {s t b d e : ℕ} {x : ν → K} {T : μ → ν} {A : Set (ν → k)} {S : Set k}

variable (k x) in
/-- The rational points of the variety with generic point `x`: the specializations of `x` in `k`. -/
abbrev rationalPoints : Set (ν → k) := {y | SpecializesOver k x y}

/-- **Pigeonhole for density.** If the union of at most `b` sets is dense at `x` up to degree
`b * d`, then one of them is dense at `x` up to degree `d`. -/
theorem IsDenseUpToDegree.exists_mem_of_sUnion {𝒵 : Set (Set (ν → k))}
    (h : IsDenseUpToDegree k (b * d) x (⋃₀ 𝒵)) (few : 𝒵.encard ≤ b) :
    ∃ Z ∈ 𝒵, IsDenseUpToDegree k d x Z := by
  -- Otherwise each set `Z` has an equation `P Z` that fails at `x`. Multiply these equations.
  by_contra! sparse
  simp only [IsDenseUpToDegree, not_forall] at sparse
  choose! P vanishes degree ne using sparse
  obtain ⟨𝒵, rfl⟩ := (finite_of_encard_le_coe few).exists_finset_coe
  have product_le : (∏ Z ∈ 𝒵, P Z).totalDegree ≤ b * d := by
    grw [totalDegree_finsetProd, Finset.sum_le_card_nsmul _ _ _ degree, smul_eq_mul]
    exact Nat.mul_le_mul_right d (by simpa using few)
  have product_ne : aeval x (∏ Z ∈ 𝒵, P Z) ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using ne
  refine product_ne (h _ (fun y ⟨Z, hZ, mem⟩ ↦ ?_) product_le)
  rw [map_prod, Finset.prod_eq_zero hZ (vanishes Z hZ y mem)]

/-- **A small variety contains the closure in bounded degree of a set of its rational points.** Let
the coordinates of the generic point `ξ` be a small family of level `s`, in characteristic zero, and
let `A` lie on the variety. A point `x` on all hypersurfaces of degree at most `σ (s + 70)` through
`A` lies on it. -/
theorem IsDenseUpToDegree.specializesOver [CharZero k] [Fintype ν]
    (dense : IsDenseUpToDegree k (σ (s + 70)) x A) {ξ : ν → L} (points : A ⊆ rationalPoints k ξ)
    (small : IsSmallFamily σ s S (range ξ)) : SpecializesOver k ξ x :=
  small.specializesOver_of_totalDegree_le Submodule.subset_span
    fun Q root ↦ dense Q fun _ hy ↦ points hy Q (root ξ rfl)

section BaseChange

variable {F : Type} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L]

/-- **A rational point lies on every component of the base change.** Let `F / k` be algebraic, and
let `j` embed `K` in a field `L ⊇ F`. A rational point `v` of the variety over `k` with generic
point `x` lies on the variety over `F` with generic point `j ∘ x`: polynomials over `F` that vanish
at `j ∘ x` vanish at `v`. As `j` varies, these are the components of the base change. -/
theorem _root_.SpecializesOver.baseChange [Algebra.IsAlgebraic k F] {v : ν → k}
    (point : SpecializesOver k x v) (j : K →ₐ[k] L) :
    SpecializesOver F (j ∘ x) (algebraMap k F ∘ v) := by
  -- The specialization of `j ∘ x` to `v` is one over `F` for some embedding of `F` in an algebraic
  -- closure `Ω` of `k`. Any embedding fixes the coordinates of `v`.
  let Ω := AlgebraicClosure k
  have over_k : SpecializesOver k (j ∘ x) (Algebra.ofId k Ω ∘ v) :=
    ((SpecializesOver.of_injective x j j.injective).trans point).trans (.algHom_comp v _)
  obtain ⟨_, _, over_F⟩ := over_k.exists_algebra_values F
  have fixed : Algebra.ofId k Ω ∘ v = Algebra.ofId F Ω ∘ algebraMap k F ∘ v :=
    funext fun i ↦ IsScalarTower.algebraMap_apply k F Ω (v i)
  rw [fixed] at over_F
  exact over_F.trans (.of_injective _ _ (RingHom.injective _))

/-- Bounded equations persist under an algebraic extension `F / k` of the ground field. Let the
coordinates of `x` be a small family of level `s` over `k`: there are at most `σ.dim s` of them and
of some algebraically independent parameters, and each is a root of a polynomial of size `σ s` over
`k` and the parameters. Then their images in a field `L ⊇ F` are a small family of level `s` over
`F`. -/
theorem _root_.Size.IsSmallFamily.image [Algebra.IsAlgebraic k F]
    (h : IsSmallFamily σ s (univ : Set k) (range x)) (j : K →ₐ[k] L) :
    IsSmallFamily σ s (univ : Set F) (range (j ∘ x)) := by
  -- The images of the parameters `u` stay independent over `F`, and serve as parameters.
  obtain ⟨n, u, free, few, small⟩ := h.exists_parameters
  rw [range_comp]
  have subset : j '' (algebraMap k K '' univ ∪ range u) ⊆
      algebraMap F L '' univ ∪ range (j ∘ u) := by
    simp [image_union, ← range_comp, range_subset_iff, IsScalarTower.algebraMap_apply k F L]
  have roots : j '' range x ⊆ smallPolyRoots (σ s) (algebraMap F L '' univ ∪ range (j ∘ u)) :=
    image_subset_iff.2 fun a ha ↦ map_mem_smallPolyRoots j.injective subset (small ha)
  exact ⟨h.finite.image j, (ncard_image_le h.finite).trans h.ncard_le, n, j ∘ u,
    (free.map' j.injective).extendScalars F, few, roots⟩

/-- **Density persists under base change.** Let `A` be dense up to degree `b` on the variety with
generic point `x`, and let `j` embed its function field in a field `L ⊇ F`. A polynomial over `F` of
degree at most `b` that vanishes on `A` vanishes at `j ∘ x`. -/
theorem IsDenseUpToDegree.baseChange (h : IsDenseUpToDegree k b x A) (j : K →ₐ[k] L) :
    IsDenseUpToDegree F b (j ∘ x) ((algebraMap k F ∘ ·) '' A) := fun P vanishes degree ↦ by
  -- Otherwise some `Q` over `k` fails at `j ∘ x` and vanishes at the rational zeros of `P`.
  by_contra ne
  obtain ⟨Q, support, Q_ne, descends⟩ := exists_aeval_ne_zero_forall_eval_imp k ne
  have on_A : Q ∈ vanishingIdeal k A := fun y mem ↦ descends y (vanishes _ ⟨y, mem, rfl⟩)
  have at_x : aeval x Q = 0 := h Q on_A ((Finset.sup_mono support).trans degree)
  exact Q_ne (SpecializesOver.algHom_comp x j Q at_x)

end BaseChange

/-- **A variety with enough rational points is geometrically irreducible.** Let `k` have
characteristic zero, and let the generic point `x` have at most `σ.dim s` distinct coordinates, with
equations of size `σ s` over `k` and at most `σ.dim s` independent parameters (`IsSmallFamily`).
If the rational points are dense up to degree `σ (s + 70)`, in which the geometric components are
cut out, then `k` is algebraically closed in `K = k(x)`. -/
theorem IsDenseUpToDegree.isIntegrallyClosedIn [CharZero k] [Fintype ν]
    (dense : IsDenseUpToDegree k (σ (s + 70)) x (rationalPoints k x)) (top : adjoin k (range x) = ⊤)
    (small : IsSmallFamily σ s (univ : Set k) (range x)) : IsIntegrallyClosedIn k K := by
  -- The geometric component of `x` is defined over the algebraic closure `C` of `k` in `K`. It
  -- contains the rational points, which are dense at each conjugate `g ∘ x`.
  let C := algebraicClosure k K
  have points : (algebraMap k C ∘ ·) '' rationalPoints k x ⊆ rationalPoints C x :=
    forall_mem_image.2 fun _ point ↦ point.baseChange (.id k K)
  exact .of_forall_specializesOver_conjugate C (.id k K) top fun g ↦
    (dense.baseChange g).specializesOver points (small.image (.id k K))

/-- **Density passes to images under rational maps of bounded degree.** Let the functions `w` of a
subfield of `K` be quotients `uₐ(x) / u₀(x)` of polynomials of degree at most `d`, with one
denominator. If the rational points of the variety `x` are dense up to degree `(1 + e) d`, those of
the variety `w` are dense up to degree `e`. -/
theorem IsDenseUpToDegree.image (h : IsDenseUpToDegree k b x (rationalPoints k x)) (j : L →ₐ[k] K)
    {w : μ → L} {u : Option μ → MvPolynomial ν k} (degree_u : ∀ o, (u o).totalDegree ≤ d)
    (ne : aeval x (u none) ≠ 0) (eq : j ∘ w = fun a ↦ aeval x (u (some a)) / aeval x (u none))
    (le : (1 + e) * d ≤ b) : IsDenseUpToDegree k e w (rationalPoints k w) :=
      fun R vanishes degree ↦ by
  -- In the homogeneous coordinates `u`, the form `H` cuts out the hyperplane at infinity and the
  -- hypersurface `R = 0`.
  obtain ⟨H, form, zero_iff⟩ := exists_isHomogeneous_aeval_eq_zero_iff none some degree
  -- A rational point `y` of `x` goes to infinity or to a rational point of `w`.
  have on_points (y) (point : SpecializesOver k x y) : aeval (fun o ↦ eval y (u o)) H = 0 := by
    rw [zero_iff, or_iff_not_imp_left]
    intro off
    have value : SpecializesOver k (j ∘ w) fun a ↦ eval y (u (some a)) / eval y (u none) :=
      eq ▸ point.aeval_div (u ∘ some) (fun _ ↦ u none) fun _ ↦ off
    exact vanishes _ ((SpecializesOver.algHom_comp w j).trans value)
  -- By density `H` vanishes at `u(x)`, which is not at infinity.
  have root : aeval (aeval x <| u ·) H = 0 :=
    h.polynomialImage degree_u le H (forall_mem_image.2 on_points) form.totalDegree_le
  rw [zero_iff] at root
  apply SpecializesOver.of_injective w j j.injective R
  rw [eq]
  exact root.resolve_left ne

/-- If a family of tuples has a relation of size `b` over `S`, then the tuples other than `p none`
have one, or `p none` has one over `S` and their entries. -/
theorem _root_.Size.HasSmallRelation.uncurry_option {p : Option I → μ → k}
    (h : HasSmallRelation b S (uncurry p)) :
    HasSmallRelation b S (uncurry (p ∘ some)) ∨ HasSmallRelation b (S ∪ range (uncurry (p ∘ some)))
    (p none) := by
  have reindexed := h.comp_surjective (e := Sum.elim (Prod.map some id) (Prod.mk none))
    (by simp [Surjective, Option.forall])
  rw [Sum.comp_elim] at reindexed
  exact hasSmallRelation_sumElim_iff.1 reindexed

/-- **General points.** Let `σ` grow fast (`hσ`), let the coordinates `x ∘ T` be algebraically
independent, and let `A` be dense at `x` up to degree `σ (t + 10)`. Then `A` has points `y i` whose
coordinates `T`, taken together, satisfy no nonzero polynomial of size `σ t` over `S`, provided that
these coordinates and the members of `S` number at most `σ t`. -/
theorem IsDenseUpToDegree.exists_not_hasSmallRelation [Finite I] [Fintype μ]
    (h : IsDenseUpToDegree k (σ (t + 10)) x A)
    (hσ : σ.Absorbs id) (independent : AlgebraicIndependent k (x ∘ T)) (finite : S.Finite)
    (card : S.ncard + Nat.card I * Fintype.card μ ≤ σ t) :
    ∃ y : I → ν → k, (∀ i, y i ∈ A) ∧ ¬ HasSmallRelation (σ t) S (uncurry (y · ∘ T)) := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨y, points, free⟩ := ih (by rwa [Nat.card_congr e])
    exact ⟨y ∘ e.symm, fun _ ↦ points _, fun dependent ↦ free <|
      .of_comp (e := Prod.map e.symm id) dependent (e.symm.injective.prodMap injective_id)⟩
  | h_empty => exact ⟨PEmpty.elim, (·.elim), not_hasSmallRelation_of_isEmpty _⟩
  | h_option ih =>
    -- Add a point `a` off the hypersurface `Q` of the points with a small relation over the others.
    rw [Finite.card_option, add_one_mul, ← add_assoc] at card
    obtain ⟨y, points, free⟩ := ih (le_of_add_le_left card)
    let S' := S ∪ range (uncurry (y · ∘ T))
    have few : S'.ncard + Fintype.card μ ≤ σ t := by
      grw [ncard_union_le, ncard_range_le_card, ← card]
      simp
    obtain ⟨Q, ne, degree, vanishes⟩ :=
      exists_forall_hasSmallRelation_eval_eq_zero hσ (finite.union (finite_range _)) few
    have off : aeval x (rename T Q) ≠ 0 := by rwa [aeval_rename, map_ne_zero_iff _ independent]
    obtain ⟨a, mem, misses⟩ : ∃ a ∈ A, eval (a ∘ T) Q ≠ 0 := by
      simpa [eval_rename] using mt (h _ · ((totalDegree_rename_le T Q).trans degree)) off
    have general : ¬ HasSmallRelation (σ t) S' (a ∘ T) := mt (vanishes _) misses
    exact ⟨(·.elim a y), Option.rec mem points, (·.uncurry_option.elim free general)⟩

/-! ### Covers by varieties on which a set is dense -/

variable (σ s A) in
/-- The set `A` is the union of at most `σ u` parts `B`, each dense on a variety of bounded degree
that contains it. The coordinates `ξ` of the generic point of this variety have equations of degree
at most `σ t` over independent parameters (`IsSmallFamily`), for some `t` with `s ≤ t ≤ u - 2000`,
and `B` is dense up to the larger degree `σ (t + 2000)`. Applications need density far above the
degree of the variety, and `2000` steps are enough for them. -/
def HasDenseCover (u : ℕ) : Prop :=
  ∃ 𝒬 : Set (Set (ν → k)), 𝒬.encard ≤ σ u ∧ ⋃₀ 𝒬 = A ∧ ∀ B ∈ 𝒬, ∃ t ≥ s, t + 2000 ≤ u ∧
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (ξ : ν → K), adjoin k (range ξ) = ⊤ ∧
      IsSmallFamily σ t (univ : Set k) (range ξ) ∧ B ⊆ rationalPoints k ξ ∧
      IsDenseUpToDegree k (σ (t + 2000)) ξ B

variable [CharZero k] [Fintype ν] (card : Fintype.card ν ≤ σ.dim s)
include card

/-- The induction on the dimension behind `hasDenseCover`. Let `A` be a set of points over a field
`k` of characteristic zero. Degrees are bounded by terms `σ t` of a rapidly increasing sequence, and
the number of coordinates by `σ.dim s`, with `s ≤ t`. Let the polynomials of degree at most `σ t`
that vanish on `A` define a set of dimension less than `d` (`dim`). Then, for `u ≥ t + 2020 d`, `A`
is the union of at most `σ u` parts, each lying on a variety of bounded degree and on no
hypersurface section of it of somewhat larger degree (`HasDenseCover`). Each drop in dimension
raises `t` by less than `2020`. -/
theorem hasDenseCover_of_pointDim_lt {d u : ℕ} (level : s ≤ t) (le : t + 2020 * d ≤ u)
    (dim : ∀ (K : Type) [Field K] [Algebra k K] (x : ν → K),
      IsDenseUpToDegree k (σ t) x A → pointDim k x < d) : HasDenseCover σ s A u := by
  induction d generalizing t u A with
  | zero =>
    -- A point of `A` satisfies its equations, so it would have negative dimension.
    obtain rfl : A = ∅ := eq_empty_of_forall_notMem fun y hy ↦
      Nat.not_lt_zero _ (dim k y fun _ vanishes _ ↦ vanishes y hy)
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ d ih =>
  -- Cover the part of `A` on each component `q` of the zero set of these equations `E`. Its generic
  -- point `ξ` is small.
  obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by lia⟩
  let E := {P ∈ vanishingIdeal k A | P.totalDegree ≤ σ t}
  have component (q) (hq : q ∈ (Ideal.span E).minimalPrimes) :
      HasDenseCover σ s (A ∩ zeroLocus k q) u := by
    have := hq.isPrime
    obtain ⟨L, _, _, ξ, top, rfl⟩ := q.exists_ker_aeval_eq
    have size : E ⊆ smallPolysOver (σ (t + 2)) univ ν :=
      fun P hP ↦ mem_smallPolysOver_univ (by small) hP.2
    have small : IsSmallFamily σ (t + 12) (univ : Set k) (range ξ) :=
      isSmallFamily_of_mem_minimalPrimes (by small) size hq
    -- If the part is dense on the component, it serves itself.
    by_cases dense : IsDenseUpToDegree k (σ (t + 2012)) ξ (A ∩ rationalPoints k ξ)
    · exact ⟨{_}, by simpa using σ.one_le u, sUnion_singleton _,
        forall_eq.2 ⟨t + 12, by lia, by lia, L, _, _, ξ, top, small, inter_subset_right, dense⟩⟩
    -- Otherwise its equations of that degree cut out the component, and one of them fails at `ξ`.
    -- So their zeros `x` have smaller dimension.
    refine ih (t := t + 2012) (by lia) (by lia) fun K _ _ x zero ↦ ?_
    have inside : SpecializesOver k ξ x :=
      (zero.mono (σ.mono (by lia)) subset_rfl).specializesOver inter_subset_right small
    have proper : ¬ SpecializesOver k x ξ :=
      fun back ↦ dense fun P vanishes degree ↦ back P (zero P vanishes degree)
    calc pointDim k x < pointDim k ξ := not_le.1 (mt inside.symm_of_pointDim_le proper)
      _ ≤ d := Nat.le_of_lt_succ (dim L ξ fun P hP degree ↦ hq.le (Ideal.subset_span ⟨hP, degree⟩))
  -- There are few components, by Bézout's inequality. Put their covers together.
  choose! 𝒬 few cover pieces using component
  have bezout : (Ideal.span E).minimalPrimes.encard ≤ σ (t + 12) :=
    encard_minimalPrimes_le_of_totalDegree_le (by small) fun _ ↦ And.right
  have covers (y) (hy : y ∈ A) : y ∈ ⋃₀ ⋃ q ∈ (Ideal.span E).minimalPrimes, 𝒬 q := by
    obtain ⟨x, hq, le⟩ :=
      exists_ker_mem_minimalPrimes (Ideal.span_le.2 fun P (hP : P ∈ E) ↦ hP.1 y hy)
    exact sUnion_mono (subset_biUnion_of_mem hq) ((cover _ hq).ge ⟨hy, le⟩)
  refine ⟨_, σ.encard_biUnion_le bezout few (by lia),
    Subset.antisymm (by simp +contextual [sUnion_iUnion, cover]) covers, fun B hB ↦ ?_⟩
  obtain ⟨q, hq, mem⟩ := mem_iUnion₂.1 hB
  obtain ⟨r, r_ge, r_le, variety⟩ := pieces q hq B mem
  exact ⟨r, r_ge, by lia, variety⟩

variable (A) in
/-- **A set is the union of few parts that are dense on varieties of bounded degree.** Let `k` have
characteristic zero. Let `A` be a set of points with `n ≤ σ.dim s` coordinates,
and let `u ≥ s + 2020 (n + 1)`. Then `A` is the union of at most `σ u` parts. Each lies on a variety
with equations of some degree `σ t`, where `s ≤ t ≤ u - 2000`, and is dense on it up to the degree
`σ (t + 2000)` (`HasDenseCover`). -/
theorem hasDenseCover {u : ℕ} (le : s + 2020 * (Fintype.card ν + 1) ≤ u) : HasDenseCover σ s A u :=
  hasDenseCover_of_pointDim_lt card le_rfl le
    fun _ _ _ x _ ↦ Nat.lt_succ_of_le (pointDim_le_fintypeCard x)

end Uniform

