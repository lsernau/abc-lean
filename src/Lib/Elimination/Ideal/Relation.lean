import Lib.Elimination.Root.PrimitiveElement
import Lib.Valuation.Basic
import Lib.Valuation.Place.SpecializationExtension

/-!
# Equations of bounded degree and height in a function field

This file finds equations of bounded degree and height between algebraic functions in an extension
`K / k`. An element has *size* `g` over a set (`smallPolyValues`) if it is the value there of an
integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. The bounds are terms `σ s`
(for sizes) and `σ.dim s` (for counts) of fast growing sequences, at a *level* `s` plus a constant;
*small* means so bounded. A *small family* (`IsSmallFamily`) is a set of boundedly many roots of
small polynomials in constants and algebraically independent parameters.

A point lies in the closure of a set up to a degree (`Uniform.IsDenseUpToDegree`) if it satisfies
the equations of the set of at most that degree. Let `k` have characteristic zero. Equations of
bounded degree cut out the locus of a tuple of members, and if `σ.Absorbs id` so do the small
equations whose coefficients are small roots over the constants
(`IsSmallFamily.specializesOver`). A member `a` that is integral over `k[Y]`, for a set `Y` of
members with `a⁻¹ ∈ Y`, is a polynomial of bounded degree in `Y`
(`IsSmallFamily.mem_smallPolyValues_of_isIntegral`, used in `Lib.Elimination.Integral`), even with
such coefficients if `σ.Absorbs id`; clearing the powers of `a⁻¹` gives a monic equation.
In both cases the equation
over a Noether normalisation divides a relation of small degree.

Reference: Heintz, Definability and fast quantifier elimination in algebraically closed fields,
1983; Seidenberg, Constructions in algebra, 1974; Krick, Pardo, Sombra, 2001, arXiv math/9911094,
Lemmas 2.13, 2.14, Prop. 4.5.
-/

open MvPolynomial Set

/-! ### Closure up to a degree -/

namespace Uniform

variable {k K L ν μ : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {b d e : ℕ} {x : ν → K} {A : Set (ν → L)}

variable (k b x A) in
/-- The point `x` lies in the Zariski closure of `A` up to degree `b`: every hypersurface over `k`
of degree at most `b` that contains `A` contains `x`. If `A` lies on the variety with generic point
`x`, then Zariski density in it is this property for all `b`; on the affine line and for `L = k` it
says that `A` has more than `b` points. For `A = {w}` it says that `x` satisfies the equations of
`w` of degree at most `b`. -/
def IsDenseUpToDegree : Prop := ∀ Q ∈ vanishingIdeal k A, Q.totalDegree ≤ b → aeval x Q = 0

/-- Density persists for a smaller degree and a larger set. -/
theorem IsDenseUpToDegree.mono {b' : ℕ} {A' : Set (ν → L)} (h : IsDenseUpToDegree k b x A)
    (le : b' ≤ b) (subset : A ⊆ A') : IsDenseUpToDegree k b' x A' :=
  fun Q vanishes degree ↦ h Q (vanishingIdeal_anti_mono subset vanishes) (degree.trans le)

/-- Density up to degree `e * d` passes to density up to degree `e` of the image under a polynomial
map `u` of degree `d`. -/
theorem IsDenseUpToDegree.polynomialImage (h : IsDenseUpToDegree k b x A)
    {u : μ → MvPolynomial ν k} (degree_u : ∀ m, (u m).totalDegree ≤ d) (le : e * d ≤ b) :
    IsDenseUpToDegree k e (aeval x <| u ·) ((fun y m ↦ aeval y (u m)) '' A) :=
      fun Q vanishes degree ↦ by
  have degree_le : (bind₁ u Q).totalDegree ≤ b :=
    (totalDegree_aeval_le_mul degree_u Q).trans (by grw [degree, le])
  rw [← aeval_bind₁]
  exact h _ (fun y hy ↦ (aeval_bind₁ ..).trans (vanishes _ ⟨y, hy, rfl⟩)) degree_le

/-- If `x` satisfies the equations of `w` of degree at most `d`, the same holds for their images
under a linear map `c`, as substituting linear forms does not raise the degree. -/
theorem IsDenseUpToDegree.linearImage [Fintype ν] {w : ν → L} (h : IsDenseUpToDegree k d x {w})
    (c : μ → ν → k) : IsDenseUpToDegree k d (∑ i, c · i • x i) {(∑ i, c · i • w i)} := by
  have linear (m) : (∑ i, c m i • X i : MvPolynomial ν k).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_smul_le _ _).trans (totalDegree_X i).le
  simpa using h.polynomialImage linear (mul_one d).le

end Uniform

namespace Size

open Uniform

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s g : ℕ}
variable {S : Set k} {W Y : Set K} {a : K}

/-! ### Preliminaries -/

/-- A nonzero root `a` of a monic polynomial of degree `d` is a polynomial in `a⁻¹`: divide the
equation by `a ^ (d - 1)`. -/
theorem _root_.Polynomial.Monic.eq_neg_sum_coeff_mul_inv_pow {p : Polynomial K} (monic : p.Monic)
    (root : p.IsRoot a) (ne : a ≠ 0) :
    a = -∑ i ∈ .range p.natDegree, p.coeff i * a⁻¹ ^ (p.natDegree - (i + 1)) := by
  set d := p.natDegree
  have equation : ∑ i ∈ .range d, p.coeff i * a ^ i = -a ^ d := by
    rw [monic.as_sum] at root
    simpa [Polynomial.eval_finsetSum, add_eq_zero_iff_eq_neg'] using root
  have power (i) (hi : i ∈ Finset.range d) : a ^ i * (a / a ^ d) = a⁻¹ ^ (d - (i + 1)) := by
    rw [inv_pow_sub₀ ne (by simpa using hi)]
    field
  calc a = -(-a ^ d * (a / a ^ d)) := by field
    _ = _ := by simp +contextual only [← equation, Finset.sum_mul, mul_assoc, power]

/-- Let `W` be at most `σ.dim s` algebraic functions with equations of size (degree and logarithmic
height) `σ s`. Algebraically dependent `k`-linear combinations of them satisfy a nonzero relation
over `k` of degree at most `σ (s + 23)`, whatever their coefficients are. The shift is a crude
constant. -/
theorem IsSmallFamily.exists_relation_of_not_algebraicIndependent (h : IsSmallFamily σ s S W)
    {ι : Type*} [Finite ι] {l : ι → K} (linear : ∀ i, l i ∈ Submodule.span k W)
    (dependent : ¬ AlgebraicIndependent k l) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ P.totalDegree ≤ σ (s + 23) ∧ aeval l P = 0 := by
  -- The combinations are small polynomials in `W` and arbitrary constants.
  have small (i) : l i ∈ smallPolyValues (σ (s + 2)) (algebraMap k K '' univ ∪ W) := by
    have card := h.ncard_le
    lift W to Finset K using h.finite
    obtain ⟨c, -, eq⟩ := Submodule.mem_span_finset.1 (linear i)
    simp only [← eq, Algebra.smul_def, ncard_coe_finset] at card ⊢
    small
  -- So they are small roots over the parameters `u` of the family, and Perron's theorem applies.
  have family : IsSmallFamily σ (s + 3) univ W := h.mono le_self_add (subset_univ S) subset_rfl
  obtain ⟨n, u, free, few, root⟩ := family.exists_parameters
  have roots (i) : l i ∈ smallPolyRoots (σ (s + 13)) (algebraMap k K '' univ ∪ range u) :=
    mem_smallPolyRoots_trans h.finite family.ncard_le
      (mem_smallPolyRoots_of_mem_smallPolyValues (small i)) root
  exact (hasSmallRelation_of_mem_smallPolyRoots free
    (by small) roots dependent).exists_totalDegree_le

/-! ### Equations of the locus -/

variable [Infinite k]

/-- A degree bound for the equations of the locus of a finite tuple `w` over an infinite field `k`.
Suppose that linear combinations of `w` satisfy a nonzero relation of degree at most `d` whenever
their number exceeds the dimension of `w`. Then a point `p` over an algebraically closed field that
satisfies the equations of `w` of degree at most `d` satisfies all equations of `w`. -/
theorem _root_.specializesOver_of_relations {ι F : Type*} [Fintype ι] [Field F] [IsAlgClosed F]
    [Algebra k F] {w : ι → K} {p : ι → F} {d : ℕ}
    (related : ∀ (ν : Type) [Fintype ν] (y : ν → K), (∀ o, y o ∈ Submodule.span k (range w)) →
      pointDim k w < Fintype.card ν → ∃ P : MvPolynomial ν k, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        aeval y P = 0)
    (hp : IsDenseUpToDegree k d p {w}) : SpecializesOver k w p := by
  -- Take a Noether normalisation by linear forms `c`. The relations between them and a further form
  -- `u` are the multiples of a monic equation `Q u`. These are `n + 1` forms and `n` is at least
  -- the dimension of `w`, so `Q u` has degree at most `d`. Let `x u` list their values at `w`, and
  -- `ξ u z` those at a point `z` over `F`.
  classical
  obtain ⟨n, c, free, integral⟩ := exists_linear_noetherNormalization k w
  let forms (u : ι → k) (o : Option (Fin n)) := o.elim u c
  let x (u o) := ∑ i, forms u o i • w i
  let ξ (u) (z : ι → F) (o) := ∑ i, forms u o i • z i
  have equation (u) : ∃ Q, (optionEquivLeft k _ Q).Monic ∧ ∀ P, aeval (x u) P = 0 ↔ Q ∣ P := by
    have values : x u = (·.elim (∑ i, u i • w i) (∑ i, c · i • w i)) :=
      funext (Option.rec rfl fun _ ↦ rfl)
    exact values ▸ exists_monic_forall_aeval_eq_zero_iff_dvd free <|
      IsIntegral.sum _ fun i _ ↦ (integral i).smul (u i)
  choose Q monic relation using equation
  have dim : pointDim k w ≤ pointDim k (∑ i, c · i • w i) := pointDim_le_of_isAlgebraic fun i ↦
    IntermediateField.isAlgebraic_adjoin_iff.2 (integral i).isAlgebraic
  have low (u) : (Q u).totalDegree ≤ d := by
    have many : pointDim k w < Fintype.card (Option (Fin n)) :=
      dim.trans_lt (by simp [free.pointDim_eq_card])
    obtain ⟨P, ne, degree, root⟩ := related _ (x u)
      (fun _ ↦ (Submodule.mem_span_range_iff_exists_fun k).2 ⟨_, rfl⟩) many
    exact (totalDegree_le_of_dvd_of_isDomain ((relation u P).1 root) ne).trans degree
  -- So the `Q u` hold at the solutions `z` of the equations of `w` of degree at most `d`.
  have holds (u) {z} (hz : IsDenseUpToDegree k d z {w}) : aeval (ξ u z) (Q u) = 0 :=
    hz.linearImage (forms u) (Q u) (by simpa using (relation u _).2 dvd_rfl) (low u)
  -- Those of the coordinates show that the set `Z` of solutions in the fibre of `p` is finite.
  let η := (∑ i, c · i • p i)
  let Z := {z : ι → F | (∑ i, c · i • z i) = η ∧ IsDenseUpToDegree k d z {w}}
  have finite : Z.Finite := by
    -- The coordinate `z i` is a root of the monic polynomial `f i = Q eᵢ (X, η)`.
    let f (i) := (optionEquivLeft k _ (Q (Pi.single i 1))).map (aeval η).toRingHom
    have root (z) (hz : z ∈ Z) (i) : (f i).IsRoot (z i) := by
      have values : ξ (Pi.single i 1) z = (·.elim (z i) η) := by
        ext (_ | _) <;> simp [ξ, forms, ← hz.1, Pi.single_apply]
      have zero := holds (Pi.single i 1) hz.2
      rwa [values, aeval_optionElim] at zero
    exact (Finite.pi' fun i ↦ (f i).finite_setOfPred_isRoot ((monic _).map _).ne_zero).subset root
  -- Let a form `u` separate the points of `Z`. The values of `u` and `c` at `w` specialize to their
  -- values at `p`. A place that induces this is finite at `w`, which is integral over the `c`. The
  -- value `z` of `w` lies in `Z`, so can only be `p`.
  obtain ⟨u, separates⟩ := finite.exists_injOn_sum_smul k
  have projection : SpecializesOver k (x u) (ξ u p) := by
    intro P root
    obtain ⟨V, rfl⟩ := (relation u P).1 root
    rw [map_mul, holds u hp, zero_mul]
  obtain ⟨π, hπ : ∀ o, x u o ∈ π.ring ∧ π.toSpecialization (x u o) = ξ u p o⟩ :=
    projection.exists_placeOver
  have regular (i) : w i ∈ π.ring :=
    isIntegral_adjoin_iff_forall_valuationSubring.1 (integral i) _ π.algebraMap_mem
      (range_subset_iff.2 fun j ↦ (hπ (some j)).1)
  let z (i) := π.toSpecialization (w i)
  have special : SpecializesOver k w z := π.specializesOver regular
  have same (o) : ξ u z o = ξ u p o :=
    (π.isAlgHomOn.map_sum_smul _ fun i _ ↦ regular i).symm.trans (hπ o).2
  have z_mem : z ∈ Z := ⟨funext (same <| some ·), fun Q root _ ↦ special Q (root w rfl)⟩
  exact separates z_mem ⟨rfl, hp⟩ (same none) ▸ special

/-- Let `w` be finitely many linear combinations of the members of a small family of level `s`, over
an infinite field `k`: at most `σ.dim s` algebraic functions with equations of size `σ s`. A point
`p` that satisfies the equations of `w` over `k` of degree at most `σ (s + 70)` satisfies all
equations of `w`. The shift is a crude constant. -/
theorem IsSmallFamily.specializesOver_of_totalDegree_le (h : IsSmallFamily σ s S W) {ι F : Type*}
    [Fintype ι] [Field F] [Algebra k F] {w : ι → K} (hw : range w ⊆ Submodule.span k W) {p : ι → F}
    (hp : IsDenseUpToDegree k (σ (s + 70)) p {w}) : SpecializesOver k w p := by
  -- Read the point in the algebraic closure, where it keeps its equations.
  let φ := IsScalarTower.toAlgHom k F (AlgebraicClosure F)
  suffices SpecializesOver k w (φ ∘ p) from this.trans (.of_injective p φ φ.injective)
  refine specializesOver_of_relations (d := σ (s + 23)) (fun _ _ y linear many ↦ ?_)
    fun P root degree ↦ SpecializesOver.algHom_comp p φ P (hp P root (degree.trans (by small)))
  -- More linear forms than the dimension are dependent, so have a small relation.
  have dim : pointDim k y ≤ pointDim k w := pointDim_le_of_mem_adjoin fun j ↦
    IntermediateField.algebra_adjoin_le_adjoin k _ (Algebra.span_le_adjoin k _ (linear j))
  exact h.exists_relation_of_not_algebraicIndependent (Submodule.span_le.2 hw <| linear ·)
    fun free ↦ (dim.trans_lt many).ne free.pointDim_eq_card

/-! ### Small equations -/

omit [Infinite k]

variable [CharZero k]

/-- **Equations of bounded degree and height cut out the locus of a tuple `w`.** *Size* `g` means
degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Let `k` have characteristic zero, and let `σ` grow
fast (`σ.Absorbs id`). Let `W` be at most `σ.dim s` algebraic functions with equations of size `σ s`
over `S`, and let `w` list at most `σ.dim (s + 70)` of them. Let a point `p` satisfy the equations
of `w` of size `σ (s + 110)` over the constants that are roots of size `σ (s + 122)` over `S`. Then
it satisfies all equations of `w` over `k`. -/
theorem IsSmallFamily.specializesOver (h : IsSmallFamily σ s S W) (hσ : σ.Absorbs id)
    {ι F : Type*} [Fintype ι] (card : Fintype.card ι ≤ σ.dim (s + 70)) [Field F] [Algebra k F]
    {w : ι → K} (hw : range w ⊆ W) {p : ι → F}
    (hp : ∀ P ∈ smallPolysOver (σ (s + 110)) (smallPolyRoots (σ (s + 122)) S) ι,
      aeval w P = 0 → aeval p P = 0) :
    SpecializesOver k w p := by
  -- If an equation `R` of bounded degree failed at `p`, so would a small one.
  set U := smallPolyRoots (σ (s + 122)) S
  have rel : HasSmallLinearRelations (σ (s + 72)) (smallPolyValues (σ (s + 108)) U)
      (smallPolyValues (σ (s + 72)) W) :=
    (h.hasSmallLinearRelations hσ le_self_add).mono (fun _ ↦ mem_smallPolyValues_of_mem) subset_rfl
  refine h.specializesOver_of_totalDegree_le (hw.trans Submodule.subset_span) fun R root deg ↦ ?_
  by_contra ne
  obtain ⟨Q, small, Q_ne, zero⟩ := rel.exists_aeval_eq_zero (smallPolyValues_mono (by small) hw)
    card deg (root w rfl) (aeval p).toLinearMap ne
  exact Q_ne (hp Q small zero)

/-- **An integral element is a polynomial of bounded degree in the generators and its inverse.** Let
`k` have characteristic zero. Let `a` and the members of `Y` be at most `σ.dim s` algebraic
functions with equations of size `σ s` (`IsSmallFamily`). Let `a` be integral over `k[Y]`, and let
`a⁻¹ ∈ Y`. Then `a` is a polynomial over `k` of degree at most `σ (s + 40)` in `Y`; the shift is a
crude constant. Clearing the powers of `a⁻¹` gives a monic equation. -/
theorem IsSmallFamily.mem_smallPolyValues_of_isIntegral (h : IsSmallFamily σ s S (insert a Y))
    (inverse : a⁻¹ ∈ Y) (ha : IsIntegral (Algebra.adjoin k Y) a) :
    a ∈ smallPolyValues (σ (s + 40)) (algebraMap k K '' univ ∪ Y) := by
  -- Over a Noether normalisation `y` by linear forms, `a` has a monic equation `Q`. It divides a
  -- relation of small degree.
  obtain ⟨m, card : m ≤ σ.dim s, w, rfl⟩ :=
    h.finite.exists_le_range_eq h.ncard_le (subset_insert ..)
  obtain ⟨n, c, free, integral⟩ := exists_linear_noetherNormalization k w
  set y := fun j ↦ ∑ l, c j l • w l
  let x (o : Option (Fin n)) := o.elim a y
  obtain ⟨Q, monic, relation : ∀ R, aeval x R = 0 ↔ Q ∣ R⟩ :=
    exists_monic_forall_aeval_eq_zero_iff_dvd free
      (ha.of_adjoin_of_forall_isIntegral (forall_mem_range.2 integral))
  have root : aeval x Q = 0 := (relation Q).2 dvd_rfl
  have linear : ∀ o, x o ∈ Submodule.span k (insert a (range w))
    | none => Submodule.subset_span (mem_insert ..)
    | some _ => Submodule.sum_smul_mem _ _ fun l _ ↦ Submodule.subset_span (.inr ⟨l, rfl⟩)
  obtain ⟨R, ne, degree, zero⟩ := h.exists_relation_of_not_algebraicIndependent linear
    fun independent ↦ monic.ne_zero (by simp [independent.eq_zero_of_aeval_eq_zero Q root])
  have low : Q.totalDegree ≤ σ (s + 23) :=
    (totalDegree_le_of_dvd_of_isDomain ((relation R).1 zero) ne).trans degree
  -- So `a` is a root of `p = Q (X, y)`, which has small degree. Its coefficients are polynomials of
  -- small degree in `Y`: substituting the linear forms does not raise the degree.
  set P := optionEquivLeft k (Fin n) Q
  let p := P.map (aeval y).toRingHom
  have degree_le : p.natDegree ≤ σ (s + 23) := by
    grw [Polynomial.natDegree_map_le, natDegree_optionEquivLeft, degreeOf_le_totalDegree, low]
  let U := algebraMap k K '' univ ∪ range w
  have coeff (i) : p.coeff i ∈ smallPolyValues (σ (s + 25)) U := by
    let T := bind₁ (Matrix.of c).toMvPolynomial (P.coeff i)
    have degree : T.totalDegree ≤ σ (s + 23) := by
      refine (totalDegree_aeval_le_mul (Matrix.toMvPolynomial_totalDegree_le _) _).trans ?_
      grw [mul_one, totalDegree_coeff_optionEquivLeft_le, low]
    refine mem_smallPolyValues_iff_exists_aeval.2
      ⟨T, mem_smallPolysOver_univ (by small) degree, ?_⟩
    simp [T, p, y, aeval_bind₁, Matrix.toMvPolynomial, aeval_monomial, Algebra.smul_def]
  -- Solving the equation for `a` gives a small polynomial in these coefficients and `a⁻¹ ∈ Y`.
  obtain rfl | ne := eq_or_ne a 0
  · exact zero_mem_smallPolyValues
  have solved : a = -∑ i ∈ .range p.natDegree, p.coeff i * a⁻¹ ^ (p.natDegree - (i + 1)) :=
    (monic.map _).eq_neg_sum_coeff_mul_inv_pow ((aeval_optionElim ..).symm.trans root) ne
  rw [solved]
  small [show a⁻¹ ∈ U from .inr inverse]

/-- **An integral element has an integral equation of bounded size.** Let `k` have characteristic
zero and let `σ` grow fast. Let `a` and `Y` form a small family of level `s` over `S`, let `a` be
integral over `k[Y]`, and let `a⁻¹ ∈ Y`. Then `a` is an integer polynomial of size (degree and
logarithmic height) `σ (s + 44)` in `Y` and the roots of size `σ r` over `S`, for `r ≥ s + 70`. -/
theorem IsSmallFamily.mem_smallPolyValues_smallPolyRoots_of_isIntegral
    (h : IsSmallFamily σ s S (insert a Y)) (hσ : σ.Absorbs id) (inverse : a⁻¹ ∈ Y)
    (ha : IsIntegral (Algebra.adjoin k Y) a) {r : ℕ} (le : s + 70 ≤ r := by omega) :
    a ∈ smallPolyValues (σ (s + 44)) (algebraMap k K '' smallPolyRoots (σ r) S ∪ Y) :=
  -- It is a polynomial of small degree in `Y`, and its coefficients can be chosen small.
  h.mem_smallPolyValues_smallPolyRoots hσ (subset_insert ..)
    (mem_smallPolyValues_of_mem (.inr (mem_insert ..)))
    (h.mem_smallPolyValues_of_isIntegral inverse ha)

end Size
