import Lib.Pluricanonical.FibrePower.Invariants

/-!
# The moduli of a variety of general type

This file constructs moduli of a variety of general type: elements of its ground field that
determine it projectively up to finitely many choices, with bounds for degrees and heights.

Let `R / K` be its function field, a regular extension (`K` is algebraically closed in `R`) of
characteristic zero, and `ξ` the generic point of a birational pluricanonical image. *General
points* are independent generic points of that image; their *invariants* are their cross ratios,
quotients of products of two determinants formed from the same points (`crossRatio`). Fix a fast
increasing sequence `σ`. An element is *small over* a set, at *level* `s`, if it has an equation
over the set of degree and logarithmic height at most `σ s` (`smallPolyRoots`).

Suppose that `ξ` is small over elements `b` of `K` and a transcendence basis of `R / K`, and that
`σ s` bounds the pluricanonical degree, the dimension and the numbers of the `b` and of the
coordinates of `ξ` (`IsSmallPluricanonicalPoint`). Then there are few `τ` in `K`, the moduli, and a
transcendence basis `z` of `R / K` with two properties
(`IsSmallPluricanonicalPoint.exists_hasModuli`). The invariants of general points are small over `τ`
and the values of `z` at these points. Conversely, if the points are many, `τ` and these values are
small over the invariants. The idea is that the field of definition of functions of a block of a few
points is small over their values at many disjoint blocks, by Cramer's rule
(`exists_constants_small_over_values`). Over the field of one point this gives `z`. They are
*covariants* (`covariants`): functions whose value at any of many points is small over their
invariants. Over `K` it then gives `τ`. This is used in `FibrePower.Basic`, `Moduli.Model` and, for
curves, in `Lib.Curve.Determined.Moduli`.

Reference: Viehweg, Weak positivity and the additivity of the Kodaira dimension for certain fibre
spaces, 1983; Matsumura, On algebraic groups of birational transformations, 1963.
-/

open Set Function Matrix FunctionField IntermediateField Uniform Size

namespace Shafarevich

variable {K R : Type} [Field K] [Field R] [Algebra K R] {σ : GrowthScale}
  {s m n r : ℕ} {b : Finset K} {ξ : Fin r → R} {τ : Set K} {t z : Fin n → R}

variable (σ s m b ξ τ z) in
/-- The members of the set `τ ⊆ K` are moduli of the `m`-canonical image of `R / K`, with generic
point `ξ`: they stand for coordinates of its point in a moduli space. Call `a` *small over* a set if
it has an equation over the set of degree and logarithmic height at most `σ s`. The main conditions
are that the cross ratios of independent generic points are small over `τ` and the values at these
points of the transcendence basis `z` of `R / K`, and, for at least `σ s` points, that `τ` and these
values are small over the cross ratios. The cross ratios know the variety with the points up to a
projective map, so they determine `τ` and the points together; `z` records the points, and must not
depend on coordinates (`covariants`). For `y² = f(x)` of genus two the model for `τ` is Igusa's
three absolute invariants, and for general `f` the function `x` cannot serve as `z`, since
`x ↦ x + c` keeps all cross ratios. -/
structure HasModuli : Prop extends IsSmallPluricanonicalPoint σ s m b ξ z where
  /-- The moduli are small over `b`. -/
  small : τ ⊆ smallPolyRoots (σ s) b
  /-- The invariants of general points are small over `τ` and the values of `z` at these points. -/
  crossRatio_subset {I L : Type} [Field L] [Algebra K L] {ι : I → R →ₐ[K] L} :
    IsFreeFamily K ι →
      range (crossRatio (ι · ∘ ξ)) ⊆ smallPolyRoots (σ s) (fibrePowerParameters τ z ι)
  /-- For at least `σ s` points, `τ` and the values of `z` are small over their invariants. -/
  parameters_subset {I L : Type} [Fintype I] [Field L] [Algebra K L] {ι : I → R →ₐ[K] L} :
    IsFreeFamily K ι → σ s ≤ Fintype.card I →
      fibrePowerParameters τ z ι ⊆ smallPolyRoots (σ s) (range (crossRatio (ι · ∘ ξ)))

/-- The moduli are few, at most `σ (s + 7)`, since they are small over the few constants `b`. -/
theorem HasModuli.finite_and_ncard_le (h : HasModuli σ s m b ξ τ z) (hσ : σ.Absorbs id) :
    τ.Finite ∧ τ.ncard ≤ σ (s + 7) :=
  ncard_le_of_subset_smallPolyRoots (s := s + 1) hσ b.finite_toSet (by small [h.card_le])
    (by small [h.small])

/-- A list of moduli without repetition has at most `σ (s + 7)` entries. -/
theorem HasModuli.le_of_injective {p : ℕ} {τ : Fin p → K} (h : HasModuli σ s m b ξ (range τ) z)
    (hσ : σ.Absorbs id) (injective : Injective τ) : p ≤ σ (s + 7) := by
  simpa [ncard_range_of_injective injective] using (h.finite_and_ncard_le hσ).2

/-- **Moduli may be thinned out.** Let `τ` be moduli with the bound `σ s` for degrees and
logarithmic heights. Let `υ ⊆ τ` be a subset over which every member of `τ` has an equation with the
bound `σ u`, `u ≥ s`. Then `υ` is a set of moduli with the bound `σ (u + 20)`, by transitivity. -/
theorem HasModuli.of_subset (h : HasModuli σ s m b ξ τ z) (hσ : σ.Absorbs id) {u : ℕ} {υ : Set K}
    (subset : υ ⊆ τ) (le : s ≤ u) (root : τ ⊆ smallPolyRoots (σ u) υ) :
    HasModuli σ (u + 20) m b ξ υ z where
  __ := h.toIsSmallPluricanonicalPoint.mono (by omega)
  small := subset_smallPolyRoots_of_le (subset.trans h.small) (by omega)
  crossRatio_subset {_ _ _ _ ι} free _ ha :=
    -- A cross ratio is small over `τ` and the values of `z`, and these are small over `υ` and them.
    have parameters :
        fibrePowerParameters τ z ι ⊆ smallPolyRoots (σ u) (fibrePowerParameters υ z ι) :=
      image_union_subset_smallPolyRoots root
    mem_smallPolyRoots_of_subset_smallPolyRoots hσ (h.crossRatio_subset free ha) parameters
  parameters_subset {_ _ _ _ _ ι} free many :=
    have fewer : fibrePowerParameters υ z ι ⊆ fibrePowerParameters τ z ι :=
      union_subset_union_left _ (image_mono subset)
    -- There are at least `σ (u + 20) ≥ σ s` points.
    have enough : σ s ≤ _ := (σ.mono (by omega)).trans many
    subset_smallPolyRoots_of_le (fewer.trans (h.parameters_subset free enough)) (by omega)

/-! ### Constants of definition from values at many points -/

/-- **The field of definition of functions `W` can be computed from their values at many generic
points.** Let `L / P` be regular, of characteristic zero, and let the sequence `σ` increase fast
(`hσ`). Call `a` *small over* a set, at level `s`, if it has an equation over the set of degree and
logarithmic height at most `σ s`. Let `W ⊆ L` be a small family over constants `S ⊆ P`: at most
`σ.dim s` functions that are small over `S` and at most `σ.dim s` independent parameters. Then there
are constants `C ⊆ P` with the following properties, all at the level `s + 86` of the constants of
definition.
* Each member of `C` is small over `S`.
* The set `W` is a small family over `C`.
* Each member of `C` is small over any set `Y` that contains the values of `W` at `σ (s + 86)`
  independent generic points `γ` of `L / P`. -/
theorem exists_constants_small_over_values {P L : Type} [Field P] [CharZero P] [Field L]
    [Algebra P L] [IsIntegrallyClosedIn P L] (hσ : σ.Absorbs id) {S : Set P} {W : Set L}
    (family : IsSmallFamily σ s S W) :
    ∃ C ⊆ smallPolyRoots (σ (s + 86)) S, IsSmallFamily σ (s + 86) C W ∧
      ∀ {M : Type} [Field M] [Algebra P M] {γ : Fin (σ (s + 86)) → L →ₐ[P] M} {Y : Set M},
        IsFreeFamily P γ → (∀ l, MapsTo (γ l) W Y) →
        ∀ c ∈ C, algebraMap P M c ∈ smallPolyRoots (σ (s + 86)) Y := by
  -- Take the constants of definition of `W`: the coefficients of linear relations between small
  -- polynomials in `W`, of size `g`. Only the last claim is left.
  let g := σ (s + 25)
  refine ⟨definingConstants P g (smallPolyValues g W),
    family.definingConstants_subset hσ le_self_add (by small),
    family.over_definingConstants.mono (by omega) subset_rfl subset_rfl, ?_⟩
  rintro M _ _ γ Y free values _ ⟨l, l_le : l ≤ σ (s + 25), v, c, hv, independent, hc, i, rfl⟩
  have polynomials (j) (a) (ha : a ∈ smallPolyValues g W) : γ j a ∈ smallPolyValues g Y :=
    map_mem_smallPolyValues (γ j) (values j) ha
  -- Let `c` express a polynomial by `l` independent ones `v`. At `l` of the points this relation
  -- gives linear equations for `c` with an invertible matrix `A`. Solve them by Cramer's rule.
  let e : Fin l ↪ Fin (σ (s + 86)) := Fin.castLEEmb (by small)
  let A : Matrix (Fin l) (Fin l) M := of fun j a ↦ γ (e j) (v a)
  have invertible : A.det ≠ 0 := free.inGeneralPosition independent e e.injective
  have root : (algebraMap P M ∘ c) i ∈ smallPolyRoots (σ (s + 30)) Y :=
    mem_smallPolyRoots_of_linearIndependent
      (by simpa) (linearIndependent_cols_of_det_ne_zero invertible)
      (fun a _ ↦ polynomials _ _ (hv a))
      (fun j ↦ by simpa [Algebra.smul_def] using! polynomials (e j) _ hc) i
  exact mem_smallPolyRoots_of_le root (by omega)

/-- Let `K ⊆ R ⊆ L`, and let the members of `W ⊆ L` have bounded equations over constants `C ⊆ R`
and some parameters that are independent over `R` (`IsSmallFamily`). An element of `R` that is
algebraic over `K(W)` is algebraic over `K(C)`. -/
theorem isAlgebraic_adjoin_of_isSmallFamily {L : Type} [Field L] [Algebra K L] [Algebra R L]
    [IsScalarTower K R L] {C : Set R} {W : Set L} (family : IsSmallFamily σ s C W) {a : R}
    (ha : IsAlgebraic (adjoin K W) (algebraMap R L a)) : IsAlgebraic (adjoin K C) a := by
  -- The `W`, hence `a`, are algebraic over `K(C)` and the parameters `B`; these drop out.
  obtain ⟨_, B, independent : AlgebraicIndependent R B, -, root⟩ := family.exists_parameters
  let F := Algebra.adjoin (adjoin K C) (range B)
  have constants : algebraMap R L '' C ⊆ F :=
    image_subset_iff.2 fun c hc ↦ F.algebraMap_mem ⟨c, subset_adjoin K C hc⟩
  have algebraic (w) (hw : w ∈ W) : IsAlgebraic F w :=
    isAlgebraic_of_mem_smallPolyRoots (union_subset constants Algebra.subset_adjoin) (root hw)
  exact independent.isAlgebraic_of_isAlgebraic_adjoin_range
    (ha.of_intermediateField_adjoin algebraic)

/-! ### Coordinates and moduli -/

variable (K ξ) in
/-- The *covariants* of size `g`: the functions on the variety whose value at any one of `g` or more
independent generic points has an equation of degree and logarithmic height at most `g` over the
cross ratios of these points. They stand for the classical absolute covariants, such as
`H³ / (I₂ f⁴)` on the curve `y² = f(x)`, where `H` is the Hessian of the sextic `f` and `I₂` its
invariant of degree two. -/
def covariants (g : ℕ) : Set R :=
  {a | ∀ {I L : Type} [Fintype I] [Field L] [Algebra K L] {ι : I → R →ₐ[K] L},
    IsFreeFamily K ι → g ≤ Fintype.card I →
      ∀ i, ι i a ∈ smallPolyRoots g (range (crossRatio (ι · ∘ ξ)))}

/-- **The cross ratios of several points are defined over covariants of one of them.** Let `R / K`
be regular and finitely generated, of characteristic zero. Take `N + 1` independent generic points
`ε`, `N ≤ σ s`, and view their field `L` over `R` by the point `ε o`, so that it is a fibre power of
the other points. Let the cross ratios, at most `σ.dim s` in number, have equations of degree and
logarithmic height at most `σ s` over constants `S ⊆ R` and at most `σ.dim s` parameters independent
over `R` (`IsSmallFamily`). Then `S` can be replaced by a set `C ⊆ R` of `covariants` with equations
over `S`. The bounds grow to `σ (s + 86)`, and to `σ (s + 96)` for the covariants. -/
theorem exists_isSmallFamily_subset_covariants [CharZero K] [IsIntegrallyClosedIn K R] {L : Type}
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower K R L] {N : ℕ} (few : N ≤ σ s)
    {ε : Fin (N + 1) → R →ₐ[K] L} {o : Fin (N + 1)} (inclusion : ∀ a, ε o a = algebraMap R L a)
    (block : IsFibrePower R (ε ∘ o.succAbove)) (fg : Algebra.EssFiniteType K R)
    (hσ : σ.Absorbs id) {S : Set R} (family : IsSmallFamily σ s S (range (crossRatio (ε · ∘ ξ)))) :
    ∃ C ⊆ smallPolyRoots (σ (s + 86)) S, IsSmallFamily σ (s + 86) C (range (crossRatio (ε · ∘ ξ))) ∧
      C ⊆ covariants K ξ (σ (s + 96)) := by
  -- Take the constants of definition `C` over `R`. They are small over any set that contains the
  -- values of the cross ratios at many independent points of `L / R` (`over_values`).
  have : CharZero R := Algebra.charZero_of_charZero K R
  have : IsIntegrallyClosedIn R L := block.isIntegrallyClosedIn
  obtain ⟨C, small, defined, over_values⟩ := exists_constants_small_over_values hσ family
  refine ⟨C, small, defined, fun c hc I M _ _ _ ι free many i ↦ ?_⟩
  show ι i c ∈ smallPolyRoots (σ (s + 96)) (range (crossRatio (ι · ∘ ξ)))
  -- Take many points `ι` and view `M` over `R` by `ι i`. The other points are free over `R`.
  classical
  algebraize [(ι i).toRingHom]
  have others : IsFreeFamily R fun j : {j // j ≠ i} ↦ ι j :=
    free.over_copy (fun _ ↦ rfl) Subtype.val_injective (by simp)
  have room : σ (s + 86) * N + 1 ≤ Fintype.card I := many.trans' (by small)
  -- Disjoint blocks of them give independent points `γ l` of `L / R`.
  obtain ⟨γ, copies : IsFreeFamily R γ, blocks⟩ := block.exists_isFreeFamily fg others
    (g := σ (s + 86)) (by simpa using Nat.le_sub_one_of_lt room)
  -- The map `γ l` sends the block of the `ε` to other points `ι (e j)`. It sends `ε o` to `ι i`, so
  -- all `ε j` to distinct points `ι (d j)`, and cross ratios to cross ratios.
  have values (l) :
      MapsTo (γ l) (range (crossRatio (ε · ∘ ξ))) (range (crossRatio (ι · ∘ ξ))) := by
    obtain ⟨e, moves : ∀ j a, γ l (ε (o.succAbove j) a) = ι (e j) a⟩ := blocks l
    obtain ⟨d, at_o, at_block⟩ :
        ∃ d : Fin (N + 1) ↪ I, d o = i ∧ ∀ j, d (o.succAbove j) = e j :=
      ⟨(finSuccEquiv' o).toEmbedding.trans
        ((e.trans (.subtype _)).optionElim i (by simp [(e _).2])), by simp⟩
    have points (j a) : γ l (ε j (ξ a)) = ι (d j) (ξ a) := by
      obtain rfl | ⟨j, rfl⟩ := o.eq_self_or_eq_succAbove j
      · rw [inclusion, at_o]
        exact (γ l).commutes _
      · rw [moves, at_block]
    rintro _ ⟨v, rfl⟩
    exact ⟨v.map d, (map_crossRatio (γ l) d points v).symm⟩
  have root : ι i c ∈ smallPolyRoots (σ (s + 86)) (range (crossRatio (ι · ∘ ξ))) :=
    over_values copies values c hc
  exact mem_smallPolyRoots_of_le root (by omega)

namespace IsSmallPluricanonicalPoint

variable [CharZero K] [IsIntegrallyClosedIn K R] (h : IsSmallPluricanonicalPoint σ s m b ξ t)
  (hσ : σ.Absorbs id)
include h hσ

/-- **Coordinates that are determined by projective invariants**, the first half of the construction
of moduli. Let `R / K` be regular, of characteristic zero. Let `σ` be a fast increasing sequence,
and let the coordinates of the pluricanonical point `ξ` be roots of polynomials of degree and
logarithmic height at most `σ s` over constants `b` and a transcendence basis `t` of `R / K`. Let
`σ s` also bound `m` and the numbers of the `b`, the `t` and the coordinates
(`IsSmallPluricanonicalPoint`). Then some transcendence basis `z` consists of such roots, with the
bound `σ (s + 136)`, and of *covariants*: their values at any of `σ (s + 146)` or more independent
generic points are roots, with that bound, over the cross ratios of the points. The numerals add up
the shifts in the lemmas used. -/
theorem exists_isTranscendenceBasis_mem_covariants : ∃ z : Fin n → R, IsTranscendenceBasis K z ∧
    range z ⊆ smallPolyRoots (σ (s + 136)) (algebraMap K R '' b ∪ range t) ∧
    range z ⊆ covariants K ξ (σ (s + 146)) := by
  -- Take `N + 1` points `ε`, enough for rigidity: one of them, `ε o`, is algebraic over the
  -- invariants `w`. The `z` will be among the constants of definition of `w` over its field `R`.
  have n_le := h.n_le
  have r_le := h.r_le
  let N := (n + 1) * (2 * r)
  have few : N ≤ σ (s + 10) := by small
  obtain ⟨L, _, _, ε, hε : IsFibrePower K ε⟩ := exists_isFibrePower (Fin (N + 1)) h.fg
  let w := crossRatio (ε · ∘ ξ)
  obtain ⟨o, rigid : ∀ a, IsAlgebraic (adjoin K (range w)) (ε o (ξ a))⟩ :=
    h.exists_isAlgebraic_invariantField hε h.fibre (by simp [N])
  -- View `L` over `R` by `ε o`. It is a fibre power of the block of the `N` other points.
  algebraize [(ε o).toRingHom]
  have block : IsFibrePower R (ε ∘ o.succAbove) :=
    hε.tower_top (g := fun _ : Unit ↦ o)
      (by simpa [iUnion_const] using! (adjoin_self K (ε o).fieldRange).symm)
      (by simp [Bijective, Injective, ← range_eq_univ])
  -- The `w` are small over the few constants `S ⊆ R` and parameters `u` of the block.
  set S := algebraMap K R '' b ∪ range t
  let u := uncurry ((ε ∘ o.succAbove) · ∘ t)
  have split : fibrePowerParameters b t ε ⊆ ε o '' S ∪ range u := by
    simp [range_subset_iff, o.forall_iff_succAbove, S, u, image_union, image_image, union_assoc]
  have root (v) : w v ∈ smallPolyRoots (σ (s + 40)) (ε o '' S ∪ range u) :=
    smallPolyRoots_mono (by small) split
      (crossRatio_mem_smallPolyRoots hσ h.r_le (h.copy_mem_smallPolyRoots ε) v)
  have count : S.ncard + Fintype.card (Fin N × Fin n) ≤ σ.dim (s + 40) := by
    simpa [S] using by small [h.card_le]
  have family : IsSmallFamily σ (s + 50) S (range w) :=
    (isSmallFamily_smallPolyRoots hσ (block.isFreeFamily h.fibre) count).mono (by omega) subset_rfl
      (range_subset_iff.2 root)
  -- So they are defined over a set `C ⊆ R` of covariants that are small over `S`.
  obtain ⟨C, C_small : C ⊆ smallPolyRoots (σ (s + 136)) S,
      defined : IsSmallFamily σ (s + 136) C (range w),
      covariant : C ⊆ covariants K ξ (σ (s + 146))⟩ :=
    exists_isSmallFamily_subset_covariants (few := by small) (fun _ ↦ rfl) block h.fg hσ family
  -- By rigidity the generators `ξ` of `R` are algebraic over `K(C)`, so `C` contains coordinates.
  have point_algebraic (a) : IsAlgebraic (adjoin K C) (ξ a) :=
    isAlgebraic_adjoin_of_isSmallFamily defined (rigid a)
  have : Algebra.IsAlgebraic (adjoin K C) R :=
    (adjoin K C).toSubalgebra.isAlgebraic_of_adjoin_eq_top h.adjoin_eq_top
      (forall_mem_range.2 point_algebraic)
  obtain ⟨z, hz : IsTranscendenceBasis K z, mem : ∀ j, z j ∈ C⟩ := h.fibre.exists_forall_mem C
  exact ⟨z, hz, (range_subset_iff.2 mem).trans C_small, (range_subset_iff.2 mem).trans covariant⟩

/-- **Moduli for coordinates that are covariants**, the second half of the construction of moduli.
Let `R / K` be regular, of characteristic zero. Let the generic point `ξ` of a birational
`m`-canonical image, `m ≤ σ s`, have equations of degree and logarithmic height at most `σ s` over
`b` in `K` and a transcendence basis `t` of `R / K` that consists of covariants. Let `σ s` also
bound the numbers of the `b`, the `t` and the coordinates of `ξ` (`IsSmallPluricanonicalPoint`).
Then there are `τ` in `K`, the moduli, such that the cross ratios of independent generic points are
algebraic over `τ` and the values of `t` at these points, and conversely if the points are many. All
equations have the crude bound `σ (s + 354)`. -/
theorem exists_hasModuli_of_subset_covariants
    (covariant : range t ⊆ covariants K ξ (σ s)) : ∃ τ, HasModuli σ (s + 354) m b ξ τ t := by
  -- The cross ratios `w` of `2 r` points and the values `u` of `t` at them are defined over a set
  -- `τ ⊆ K`, which is small over `b` and over the values of `w` and `u` at many blocks of points.
  have n_le := h.n_le
  have r_le := h.r_le
  obtain ⟨L, _, _, ε, hε : IsFibrePower K ε⟩ := exists_isFibrePower (Fin 2 × Fin r) h.fg
  let w := crossRatio (ε · ∘ ξ)
  let u := uncurry (ε · ∘ t)
  have root : range w ∪ range u ⊆ smallPolyRoots (σ (s + 40)) (algebraMap K L '' b ∪ range u) := by
    rintro _ (⟨v, rfl⟩ | value)
    · exact crossRatio_mem_smallPolyRoots hσ r_le (h.copy_mem_smallPolyRoots ε) v
    · exact mem_smallPolyRoots_of_mem (.inr value)
  have family : IsSmallFamily σ (s + 50) b (range w ∪ range u) :=
    (isSmallFamily_smallPolyRoots hσ (hε.isFreeFamily h.fibre)
      (card := by simpa using by small [h.card_le])).mono (by omega) subset_rfl root
  have : IsIntegrallyClosedIn K L := hε.isIntegrallyClosedIn
  obtain ⟨τ, τ_small : τ ⊆ smallPolyRoots (σ (s + 136)) b,
      defined : IsSmallFamily σ (s + 136) τ (range w ∪ range u), over_values⟩ :=
    exists_constants_small_over_values hσ family
  -- As `u` is a transcendence basis of `L / K`, the `w` are small over `τ` and `u`.
  have invariants (v) : w v ∈ smallPolyRoots (σ (s + 354)) (algebraMap K L '' τ ∪ range u) :=
    defined.mem_smallPolyRoots_of_isAlgebraic subset_union_right (.inl ⟨v, rfl⟩)
      ((hε.isTranscendenceBasis h.fibre).isAlgebraic_field.isAlgebraic _)
  refine ⟨τ, { h.mono (by omega) with
    small := by small
    crossRatio_subset := ?crossRatio_subset
    parameters_subset := ?parameters_subset }⟩
  case crossRatio_subset =>
    -- A cross ratio of any points `ι` involves only `2 r` of them, listed by `e`. An embedding `α`
    -- sends the points `ε` to these.
    rintro I M _ _ ι free _ ⟨⟨e, π⟩, rfl⟩
    show crossRatio (ι · ∘ ξ) (e, π) ∈ smallPolyRoots (σ (s + 354)) (fibrePowerParameters τ t ι)
    obtain ⟨α, moves : ∀ j a, α (ε j a) = ι (e j) a⟩ := hε.exists_algHom (free.comp e.injective)
    have value : α (w (.refl _, π)) = crossRatio (ι · ∘ ξ) (e, π) :=
      map_crossRatio α e (fun _ _ ↦ moves ..) _
    have parameters : α '' (algebraMap K L '' τ ∪ range u) ⊆ fibrePowerParameters τ t ι := by
      simp [image_union, image_image, range_subset_iff, moves, u]
    exact value ▸ map_mem_smallPolyRoots α.injective parameters (invariants _)
  case parameters_subset =>
    -- Conversely take many points `ι`, with the cross ratios `Y`. The values of the covariants `t`
    -- are small over `Y`. So are the values of `w` and `u` at blocks of points, and hence `τ`.
    intro I M _ _ _ ι free many
    set Y := range (crossRatio (ι · ∘ ξ))
    have coordinate (i c) : ι i (t c) ∈ smallPolyRoots (σ s) Y :=
      covariant ⟨c, rfl⟩ free (many.trans' (by small)) i
    -- Disjoint blocks `e` of the `ι` give independent points `γ l` of `L / K`.
    obtain ⟨γ, copies : IsFreeFamily K γ, blocks⟩ := hε.exists_isFreeFamily h.fg free
      (g := σ (s + 136)) (many.trans' (by simpa using by small))
    have values (l) : MapsTo (γ l) (range w ∪ range u) (smallPolyRoots (σ s) Y) := by
      obtain ⟨e, moves : ∀ j a, γ l (ε j a) = ι (e j) a⟩ := blocks l
      rintro _ (⟨v, rfl⟩ | ⟨⟨j, c⟩, rfl⟩)
      · exact mem_smallPolyRoots_of_mem
          ⟨v.map e, (map_crossRatio (γ l) e (fun j _ ↦ moves j _) v).symm⟩
      · exact (moves j (t c)).symm ▸ coordinate (e j) c
    have constant (c) (hc : c ∈ τ) :
        algebraMap K M c ∈ smallPolyRoots (σ (s + 136)) (smallPolyRoots (σ s) Y) :=
      over_values copies values c hc
    show fibrePowerParameters τ t ι ⊆ smallPolyRoots (σ (s + 354)) Y
    rintro _ (⟨c, hc, rfl⟩ | ⟨⟨i, c⟩, rfl⟩)
    · exact mem_smallPolyRoots_of_subset_smallPolyRoots hσ (constant c hc) subset_rfl
    · exact mem_smallPolyRoots_of_le (coordinate i c) (by omega)

/-- **Moduli of bounded degree and height.** Let `R / K` be regular, of characteristic zero. Let the
generic point `ξ` of a birational `m`-canonical image, `m ≤ σ s`, have equations of degree and
logarithmic height at most `σ s` over `b` in `K` and a transcendence basis `t` of `R / K`. Let the
fast increasing sequence `σ` also bound, at `s`, the numbers of the `b`, the `t` and the coordinates
of `ξ` (`IsSmallPluricanonicalPoint`). Then there are `τ` in `K`, the moduli, and a transcendence
basis `z` such that the cross ratios of independent generic points are algebraic over `τ` and the
values of `z` at these points, and conversely if the points are many. The `z` are algebraic over `b`
and `t`. All equations have the bound `σ (s + 500)`, a crude count of steps. -/
theorem exists_hasModuli : ∃ (τ : Set K) (z : Fin n → R),
    HasModuli σ (s + 500) m b ξ τ z ∧
      range z ⊆ smallPolyRoots (σ (s + 500)) (algebraMap K R '' b ∪ range t) := by
  -- Take coordinates `z` among the covariants. The point is algebraic, so small, over them.
  obtain ⟨z, hz, z_small, covariant : range z ⊆ covariants K ξ (σ (s + 146))⟩ :=
    h.exists_isTranscendenceBasis_mem_covariants hσ
  have root (a) (ha : a ∈ range ξ) :
      a ∈ smallPolyRoots (σ (s + 146)) (algebraMap K R '' b ∪ range z) :=
    mem_smallPolyRoots_of_isAlgebraic_adjoin h.fibre.1
      (card := by small [h.n_le]) (hy := range_subset_iff.1 z_small)
      (ha := by small [h.subset_smallPolyRoots ha]) (alg := hz.isAlgebraic_field.isAlgebraic a)
  have over_z : IsSmallPluricanonicalPoint σ (s + 146) m b ξ z :=
    { h.mono le_self_add with fibre := hz, subset_smallPolyRoots := root }
  obtain ⟨τ, moduli : HasModuli σ (s + 500) m b ξ τ z⟩ :=
    over_z.exists_hasModuli_of_subset_covariants hσ covariant
  exact ⟨τ, z, moduli, by small⟩

end IsSmallPluricanonicalPoint

end Shafarevich
