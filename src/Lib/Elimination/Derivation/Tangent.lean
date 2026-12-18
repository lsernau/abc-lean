import Lib.Elimination.Tactic
import Lib.Elimination.Polynomial.Factor
import Lib.Field.Transcendence.Derivation
import Lib.LinearAlgebra.BaseChange.Basic
import Lib.LinearAlgebra.Rank.Basic
import Lib.Polynomial.Derivative.DualNumber
import Lib.Polynomial.Derivative.Jacobian
import Lib.Polynomial.Roots.Hensel

/-!
# The tangent space to the relations of bounded size

This file defines a substitute for derivations that exists even in a number field `F`; it is used in
`New.Vojta`. A *relation of size* `g` of a tuple `y` over constants `S` is an integer polynomial in
`S` and the variables that vanishes at `y`, of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. The
substitute is the Zariski tangent space at `y` to these relations (`relationTangentSpace`). *Small*
means of size `σ s`, a term of a fast growing sequence; a *small root* is a root of a small
polynomial.

Let `y` have at most `σ.dim s` coordinates; the results below raise `s` by bounded amounts. By
Cramer's rule small vectors span this space (`isSpannedBy_relationTangentSpace`). In characteristic
zero, the entries of a tangent vector at some coordinates determine it if all coordinates are small
roots over these (`injOn_funLeft_relationTangentSpace`), and a coordinate at which all tangent
vectors vanish is a small root over `S` (`mem_smallPolyRoots_of_forall_tangent_eq_zero`). Hence
critical values of small polynomials are small roots (`eval_mem_smallPolyRoots_of_critical`), and
vectors tangent to the relations of a larger size extend from some coordinates to all
(`relationTangentSpace_comp_le_map_funLeft`).

Reference: Lang, Algebra, 3rd ed., ch. VIII §5; Weil, Foundations of Algebraic Geometry, 1946.
-/

open Set TrivSqZeroExt DualNumber

namespace Size

open MvPolynomial Module

variable {k F ι τ : Type} [Field k] [Field F] [Fintype ι] {σ : GrowthScale} {s g g' : ℕ}
    {S S' : Set F} {y u : ι → F}

variable (g y) in
/-- The Zariski tangent space at `y` to the zero set of the polynomials of size `g` over the
constants `S` that vanish at `y`; by default there are no constants. Its vectors imitate the `δ ∘ y`
for derivations `δ` that vanish on `S`. For example, at `(t, t ^ 2)` with `t` a root of no nonzero
integer polynomial of bounded size, it is the line through `(1, 2 t)` once `2 ≤ g`, even if `t` is
rational. -/
noncomputable abbrev relationTangentSpace (S : Set F := ∅) : Submodule F (ι → F) :=
  zariskiTangentSpace (smallPolysOver g S ι) y

/-- For constants that come from a ring `A`, the tangent space may be computed with polynomials over
`A`. -/
theorem mem_relationTangentSpace_image {A : Type} [CommRing A] [Algebra A F] {S : Set A} :
    u ∈ relationTangentSpace g y (algebraMap A F '' S) ↔
      u ∈ zariskiTangentSpace (smallPolysOver g S ι) y := by
  rw [relationTangentSpace, ← image_map_smallPolysOver]
  refine forall_mem_image.trans ?_
  simp [zariskiTangentSpace, derivAlong_apply, pderiv_map, aeval_def]

/-- A vector `u` is tangent to the relations of size `g` of `y` if and only if every integer
polynomial of size `g` that vanishes at `y` has derivative zero along `u`. -/
theorem mem_relationTangentSpace : u ∈ relationTangentSpace g y ↔
    ∀ ρ : MvPolynomial ι ℤ, PolySizeLE g ρ → aeval y ρ = 0 → derivAlong y u ρ = 0 := by
  rw [← image_empty (algebraMap ℤ F), mem_relationTangentSpace_image]
  simp [zariskiTangentSpace, mem_smallPolysOver_empty]

/-- A vector `u` is tangent to the relations of size `g` of `y` over `S` if and only if these
relations also hold at the point `y + ε u` over the dual numbers. -/
theorem mem_relationTangentSpace_iff_smallPolyValues : u ∈ relationTangentSpace g y S ↔
    ∀ a ∈ smallPolyValues g (algebraMap F F[ε] '' S ∪ range fun l ↦ inl (y l) + inr (u l)),
      a.fst = 0 → a = 0 := by
  simp only [mem_smallPolyValues_iff_exists_aeval, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, aeval_inl_add_inr]
  simp +contextual [zariskiTangentSpace, TrivSqZeroExt.ext_iff]

/-- The tangent space shrinks as the size and the set of constants grow. -/
theorem relationTangentSpace_anti (le : g' ≤ g) (subset : S' ⊆ S) :
    relationTangentSpace g y S ≤ relationTangentSpace g' y S' :=
  fun _ hu P hP ↦ hu P (smallPolysOver_mono le subset hP)

/-- **Derivations give tangent vectors.** For a derivation `D` over a ring that contains the
constants `S`, the vector `D y` is tangent to the relations of `y` over `S` of every size. -/
theorem _root_.Derivation.comp_mem_relationTangentSpace {R : Type} [CommRing R] [Algebra R F]
    (D : Derivation R F F) (hS : S ⊆ range (algebraMap R F)) (y : ι → F) :
    D ∘ y ∈ relationTangentSpace g y S :=
  relationTangentSpace_anti le_rfl (hS.trans image_univ.ge) <|
    mem_relationTangentSpace_image.2 fun P _ zero ↦ by
      rw [← D.apply_aeval_eq_derivAlong, zero, map_zero]

/-- If `y` satisfies no nonzero relation of size `g` over `S`, then every vector is tangent. -/
theorem relationTangentSpace_eq_top (free : ¬ HasSmallRelation g S y) :
    relationTangentSpace g y S = ⊤ :=
  eq_top_iff.2 fun u _ P small root ↦ by
    obtain rfl : P = 0 := by_contra fun ne ↦ free ⟨P, small, ne, root⟩
    simp [derivAlong_apply]

/-- A tangent vector vanishes at each coordinate where `y` vanishes. -/
theorem apply_eq_zero_of_eq_zero (hu : u ∈ relationTangentSpace g y S) (hg : 1 ≤ g) (i : ι) :
    y i = 0 → u i = 0 := by
  simpa using hu _ (smallPolysOver_mono hg le_rfl (X_mem_smallPolysOver i))

/-- **Base change.** Let the point `y` and the constants `T` come from a subfield `k`. The tangent
space over `F` is spanned by the one over `k`, as its equations are linear over `k`. -/
theorem relationTangentSpace_algebraMap [Algebra k F] {y : ι → k} {T : Set k}
    (constants : algebraMap k F '' T = S := by simp) :
    relationTangentSpace g (algebraMap k F ∘ y) S =
      (relationTangentSpace g y T).piBaseChange F := by
  -- The equation given by `P` has its coefficients `∂ₗ P (y)` in `k`. So a vector `u` solves it if
  -- and only if all its components `φ ∘ u` do.
  subst constants
  ext u
  have solves (P : MvPolynomial ι k) : derivAlong (algebraMap k F ∘ y) u P = 0 ↔
      ∀ φ : Dual k F, derivAlong y (φ ∘ u) P = 0 :=
    calc _ ↔ ∑ l, aeval y (pderiv l P) • u l = 0 := by
          simp only [derivAlong_apply, aeval_algebraMap_apply, Algebra.smul_def, mul_comm]
      _ ↔ _ := by
          simp [← forall_dual_apply_eq_zero_iff k (∑ l, _ • u l), derivAlong_apply, mul_comm]
  -- Both sides now say that each `φ ∘ u` solves each equation, with the quantifiers swapped.
  rw [mem_relationTangentSpace_image, Submodule.mem_piBaseChange_iff_forall_comp_mem]
  simp [zariskiTangentSpace, solves, aeval_algebraMap_apply, forall_comm (α := Dual k F)]

/-- Being tangent to the relations of size `g` is unchanged by an embedding `φ` of fields, which
takes the constants `T` to the constants `S`. -/
theorem map_mem_relationTangentSpace {y u : ι → k} {T : Set k} (φ : k →+* F)
    (constants : φ '' T = S := by simp) :
    φ ∘ u ∈ relationTangentSpace g (φ ∘ y) S ↔ u ∈ relationTangentSpace g y T := by
  algebraize [φ]
  exact (SetLike.ext_iff.1 (relationTangentSpace_algebraMap constants) _).trans
    Submodule.algebraMap_comp_mem_piBaseChange_iff

/-- Among the polynomials of a set `R ∋ 0` that vanish at `y` there are some, one for each variable,
whose Zariski tangent space at `y` lies in that of `R`. -/
theorem exists_tangentSpace_le {A : Type} [CommRing A] [Algebra A F] {R : Set (MvPolynomial ι A)}
    (zero_mem : 0 ∈ R) (y : ι → F) :
    ∃ ρ : ι → MvPolynomial ι A, (∀ l, ρ l ∈ R) ∧ (∀ l, aeval y (ρ l) = 0) ∧
      zariskiTangentSpace (range ρ) y ≤ zariskiTangentSpace R y := by
  -- Take relations `ρ` whose gradients span all gradients.
  let gradient (P : MvPolynomial ι A) (l) := aeval y (pderiv l P)
  have dot (u Q) : derivAlong y u Q = u ⬝ᵥ gradient Q := derivAlong_apply ..
  obtain ⟨ρ, relation, spans⟩ := Submodule.exists_span_image_le
    (A := {P ∈ R | aeval y P = 0}) ⟨zero_mem, map_zero _⟩ gradient
  obtain ⟨mem, root⟩ := forall_and.1 relation
  refine ⟨ρ, mem, root, fun u hu P hP zero ↦ ?_⟩
  obtain ⟨c, combination⟩ : ∃ c : ι → F, ∑ l, c l • gradient (ρ l) = gradient P :=
    (Submodule.mem_span_range_iff_exists_fun F).1 <|
      spans (Submodule.subset_span ⟨P, ⟨hP, zero⟩, rfl⟩)
  have tangent (l) : derivAlong y u (ρ l) = 0 := hu _ ⟨l, rfl⟩ (root l)
  calc derivAlong y u P
    _ = ∑ l, c l * derivAlong y u (ρ l) := by simp [dot, ← combination, dotProduct_sum]
    _ = 0 := by simp [tangent]

/-- For at most `σ s` coordinates, the tangent space to the relations of size `σ s` over `S` is
spanned by those of its vectors whose entries are integer polynomials of size `σ (s + 3)` in `S` and
`y`. -/
theorem isSpannedBy_relationTangentSpace (card : Fintype.card ι ≤ σ s) :
    (relationTangentSpace (σ s) y S).IsSpannedBy
      fun u ↦ ∀ l, u l ∈ smallPolyValues (σ (s + 3)) (S ∪ range y) := by
  -- Tangent vectors are linear relations between the columns `v l` of the matrix of all gradients.
  let v (l) (P : {P // P ∈ smallPolysOver (σ s) S ι ∧ eval y P = 0}) := eval y (pderiv l P.1)
  have kernel : relationTangentSpace (σ s) y S = (Fintype.linearCombination F v).ker := by
    ext
    simp [v, Fintype.linearCombination_apply, _root_.funext_iff, zariskiTangentSpace,
      derivAlong_apply]
  have entries (l P) : v l P ∈ smallPolyValues (σ (s + 1)) (S ∪ range y) :=
    eval_mem_smallPolyValues (pderiv_mem_smallPolysOver P.prop.1 l) y
  exact kernel ▸
    (hasSmallLinearRelations_pi _ (σ.two_mul_sq_le _)).isSpannedBy_ker (by small) entries

/-- **Chain rule.** Let `y i` be the value at `y ∘ e` of a polynomial `P` of size `g' < g` over `S`.
If `u` is tangent to the relations of size `g` over `S`, then `u i` is the derivative of `P` along
`u ∘ e`. -/
theorem apply_eq_derivAlong (hu : u ∈ relationTangentSpace g y S) [Fintype τ] (e : τ → ι)
    {P : MvPolynomial τ F} (size : P ∈ smallPolysOver g' S τ) (lt : g' < g) {i : ι}
    (value : y i = eval (y ∘ e) P) : u i = derivAlong (y ∘ e) (u ∘ e) P := by
  have small : X i - rename e P ∈ smallPolysOver (g' + 1) S ι :=
    sub_mem_smallPolyValues_succ_of_mem (.inr ⟨i, rfl⟩) (rename_mem_smallPolysOver size e)
  have kept := hu _ (smallPolysOver_mono lt le_rfl small) (by simp [eval_rename, value])
  rwa [map_sub, derivAlong_X, derivAlong_rename, sub_eq_zero] at kept

/-- A vector tangent to the relations of size `g` over `S` vanishes at each coordinate of `y` that
has a size `g' < g` over `S`. -/
theorem apply_eq_zero_of_mem_smallPolyValues (hu : u ∈ relationTangentSpace g y S) (lt : g' < g)
    {i : ι} (mem : y i ∈ smallPolyValues g' S) : u i = 0 := by
  simpa using apply_eq_derivAlong hu id (C_mem_smallPolyValues mem) lt (eval_C _).symm

variable [Fintype τ] {e : τ → ι}

/-- A vector tangent to the relations of `y` restricts, on any family `e` of coordinates, to a
vector tangent to the relations of `y ∘ e` of the same size. -/
theorem comp_mem_relationTangentSpace (hu : u ∈ relationTangentSpace g y S) (e : τ → ι) :
    u ∘ e ∈ relationTangentSpace g (y ∘ e) S := fun P hP zero ↦ by
  rw [← derivAlong_rename]
  exact hu _ (rename_mem_smallPolysOver hP e) (by rwa [aeval_rename])

/-- Constants are coordinates at rest: `u` is tangent to the relations of `y` over the constants `c`
if and only if `(0, u)` is tangent to the relations of `(c, y)`. -/
theorem elim_mem_relationTangentSpace {c : τ → F} :
    Sum.elim (fun _ ↦ 0) u ∈ relationTangentSpace g (Sum.elim c y) ↔
      u ∈ relationTangentSpace g y (range c) := by
  simp [mem_relationTangentSpace_iff_smallPolyValues, Sum.range_eq, ← range_comp, Function.comp_def,
    algebraMap_eq_inl]

/-- If a tangent vector vanishes at the coordinates `c`, then its restriction to any coordinates `e`
is tangent to the relations that have the coordinates `c` as constants. -/
theorem comp_mem_relationTangentSpace_of_comp_eq_zero (hu : u ∈ relationTangentSpace g y)
    {κ : Type} [Fintype κ] {c : κ → ι} (fixes : u ∘ c = 0) (e : τ → ι) :
    u ∘ e ∈ relationTangentSpace g (y ∘ e) (range (y ∘ c)) :=
  elim_mem_relationTangentSpace.1 <| by
    simpa [Sum.comp_elim, fixes] using! comp_mem_relationTangentSpace hu (Sum.elim c e)

/-- **Tangency is an algebraic condition.** Let the two sides of `G` satisfy the same equations of
size `σ (s + 3)`, and let `G` pair the at most `σ s` coordinates of `y` and `u` with those of `y'`
and `u'`. An integer polynomial of size `σ s` has derivative zero at `y` along `u` if and only if it
has derivative zero at `y'` along `u'`. -/
theorem SameSmallRelations.derivAlong_eq_zero_iff {G : Set (F × k)}
    (alike : SameSmallRelations (σ (s + 3)) G)
    (card : Fintype.card ι ≤ σ s) {P : MvPolynomial ι ℤ} (hP : PolySizeLE (σ s) P) {y' u' : ι → k}
    (hy : ∀ i, (y i, y' i) ∈ G) (hu : ∀ i, (u i, u' i) ∈ G) :
    derivAlong y u P = 0 ↔ derivAlong y' u' P = 0 := by
  -- It is enough that the pair of the two derivatives is a small element of `F × k` over `G`.
  refine alike (derivAlong y u P, derivAlong y' u' P) ?_
  have pair : (derivAlong y u P, derivAlong y' u' P) =
      ∑ i, (u i, u' i) * (aeval y (pderiv i P), aeval y' (pderiv i P)) := by
    simp [derivAlong_apply, ← prod_mk_sum]
  rw [pair]
  small [fun i ↦ (hP.pderiv i).aeval_mem_smallPolyValues_pairs hy]

/-- **The commutator of two tangent fields is tangent.** Let `y` have at most `σ s` coordinates. Let
`(u, v')` be tangent at the longer tuple `(y, v)`, and `(v, u')` at `(y, u)`, to the polynomials
over `S` of size (degree and log norm) `σ (s + 3)` that vanish there. So `v'` is a derivative of `v`
along `u`, and `u'` one of `u` along `v`. Then `v' - u'` is tangent at `y` to those of size `σ s`,
because second derivatives are symmetric. -/
theorem commutator_mem_relationTangentSpace (card : Fintype.card ι ≤ σ s) {v u' v' : ι → F}
    (hv : Sum.elim u v' ∈ relationTangentSpace (σ (s + 3)) (Sum.elim y v) S)
    (hu : Sum.elim v u' ∈ relationTangentSpace (σ (s + 3)) (Sum.elim y u) S) :
    v' - u' ∈ relationTangentSpace (σ s) y S := fun P small root ↦ by
  -- The derivative of a relation `P` is a polynomial `Q` in the point and the vector.
  let Q : MvPolynomial (ι ⊕ ι) F := ∑ l, X (.inr l) * rename .inl (pderiv l P)
  have Q_small : Q ∈ smallPolysOver (σ (s + 3)) S _ := by
    small [fun l ↦ rename_mem_smallPolysOver (pderiv_mem_smallPolysOver small l) (Sum.inl (β := ι))]
  have value (v) : aeval (Sum.elim y v) Q = derivAlong y v P := by
    simp [Q, eval_rename, derivAlong_apply]
  -- Its derivative is that of `P` plus the Hessian form `H`, which is symmetric.
  let H (u v : ι → F) := ∑ l, v l * derivAlong y u (pderiv l P)
  have slope (u v v') :
      derivAlong (Sum.elim y v) (Sum.elim u v') Q = derivAlong y v' P + H u v := by
    simp [Q, H, derivAlong_mul, derivAlong_rename, eval_rename,
      derivAlong_apply _ _ P, Finset.sum_add_distrib]
  have symm (u v) : H u v = H v u := by
    simp only [H, derivAlong_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [pderiv_comm, mul_left_comm]
  -- As `u` and `v` are tangent at `y`, `Q` vanishes at both tuples, and so do its derivatives.
  have along {u v u' v'} (hv : Sum.elim u v' ∈ relationTangentSpace (σ (s + 3)) (Sum.elim y v) S)
      (hu : Sum.elim v u' ∈ relationTangentSpace (σ (s + 3)) (Sum.elim y u) S) :
      derivAlong y v' P = -H u v := by
    have tangent : derivAlong y v P = 0 :=
      comp_mem_relationTangentSpace hu .inl P (by small) root
    rw [eq_neg_iff_add_eq_zero, ← slope]
    exact hv Q Q_small ((value _).trans tangent)
  simp [along hv hu, along hu hv, symm u]

/-- The chain rule for an integer polynomial `P` of size `g' < g`. -/
theorem apply_eq_derivAlong_of_lt (hu : u ∈ relationTangentSpace g y) {P : MvPolynomial τ ℤ}
    (size : PolySizeLE g' P) (lt : g' < g) {i : ι} (value : y i = aeval (y ∘ e) P) :
    u i = derivAlong (y ∘ e) (u ∘ e) P := by
  simpa [derivAlong_apply, pderiv_map, aeval_def] using apply_eq_derivAlong hu e
    (map_mem_smallPolysOver (algebraMap ℤ F) size) lt (by rwa [eval_map])

/-- The tuple of the points `b i` and all their differences `b i - b j`. Bounds for a vector `v`
against this tuple control the slopes `(v i - v j) / (b i - b j)` along with the `v i / b i`. -/
def pointsAndDifferences (b : τ → F) : τ ⊕ τ × τ → F := Sum.elim b fun q ↦ b q.1 - b q.2

/-- A tangent vector moves each difference of points by the difference of their velocities. -/
theorem eq_pointsAndDifferences {b : τ → F} {v : τ ⊕ τ × τ → F}
    (tangent : v ∈ relationTangentSpace (σ (s + 2)) (pointsAndDifferences b) S) :
    v = pointsAndDifferences (v ∘ .inl) := by
  ext (i | ⟨i, j⟩)
  · rfl
  have kept := tangent (X (.inr (i, j)) - (X (.inl i) - X (.inl j))) (by small)
    (by simp [pointsAndDifferences])
  rwa [map_sub, map_sub, derivAlong_X, derivAlong_X, derivAlong_X, sub_eq_zero] at kept

/-- **Implicit differentiation.** Let `A` be a domain of characteristic zero, and let the first
entry of `x` have an equation of size (degree and logarithmic height) `σ s` over `S` and the other
entries. Let the nonzero values of integer polynomials of size `σ (s + 3)` in `S` and `x` be units,
as in a field. There are quotients `c j` of such values with the following property under every map
`φ` to a field. If `u` is tangent to all hypersurfaces of size `σ (s + 2)` through the image of `x`,
its first entry is `∑ φ (c j) u j`. -/
theorem exists_forall_eq_dotProduct {A : Type} [CommRing A] [IsDomain A] [CharZero A] {S : Set A}
    {x : Option τ → A} (small : x none ∈ smallPolyRoots (σ s) (S ∪ range (x ∘ some)))
    (unit : ∀ a ∈ smallPolyValues (σ (s + 3)) (S ∪ range x), a ≠ 0 → IsUnit a := by simp) :
    ∃ c : τ → A, (∀ j, c j ∈ smallFractions (σ (s + 3)) (S ∪ range x)) ∧
      ∀ {F : Type} [Field F] (φ : A →+* F),
        ∀ u ∈ relationTangentSpace (σ (s + 2)) (φ ∘ x) (φ '' S), u none = φ ∘ c ⬝ᵥ u ∘ some := by
  -- Let `G` be the gradient of an equation `P` of which the first entry is a simple root.
  obtain ⟨P, size, root, simple⟩ := exists_eval_pderiv_ne_zero small
  let G (o) := eval x (pderiv o P)
  have G_mem (o) : G o ∈ smallPolyValues (σ (s + 3)) (S ∪ range x) :=
    eval_mem_smallPolyValues (pderiv_mem_smallPolysOver size o) x
  have G_unit : IsUnit (G none) := unit _ (G_mem none) simple
  choose c (hc : ∀ j, -G (some j) = G none * c j) using fun j ↦ G_unit.dvd (a := -G (some j))
  refine ⟨c, fun j ↦ ⟨_, neg_mem_smallPolyValues (G_mem j), _, G_mem none, G_unit, (hc j).symm⟩,
    fun φ u hu ↦ (G_unit.map φ).mul_left_cancel ?_⟩
  -- The vector `u` is tangent to the image of `P`.
  have kept : u none * φ (G none) + ∑ j, u (some j) * φ (G (some j)) = 0 := by
    simpa [derivAlong_apply, pderiv_map, ← eval₂_comp] using
      hu _ ((image_map_smallPolysOver φ).le ⟨P, size, rfl⟩) (by simp [← eval₂_comp, root])
  calc φ (G none) * u none = ∑ j, φ (-G (some j)) * u (some j) := by
        simpa [eq_neg_iff_add_eq_zero, mul_comm] using kept
    _ = φ (G none) * φ ∘ c ⬝ᵥ u ∘ some := by simp [hc, dotProduct, Finset.mul_sum, mul_assoc]

variable [CharZero F]

/-- **Uniqueness.** In characteristic zero, let each coordinate of `y` be a root of size `σ s` over
`S` and `y ∘ e`. Then a vector tangent to the relations of size `σ (s + 2)` over `S` is determined
by its entries at `e`. -/
theorem injOn_funLeft_relationTangentSpace
    (roots : ∀ i, y i ∈ smallPolyRoots (σ s) (S ∪ range (y ∘ e))) :
    InjOn (LinearMap.funLeft F F e) (relationTangentSpace (σ (s + 2)) y S) :=
  fun u hu w hw (agree : u ∘ e = w ∘ e) ↦ funext fun i ↦ by
  let p (o : Option τ) := o.elim i e
  obtain ⟨c, -, formula⟩ := exists_forall_eq_dotProduct (x := y ∘ p) (roots i)
  have entry {v} (hv : v ∈ relationTangentSpace (σ (s + 2)) y S) : v i = c ⬝ᵥ v ∘ e :=
    formula (.id F) (v ∘ p) (by simpa using comp_mem_relationTangentSpace hv p)
  rw [entry hu, entry hw, agree]

/-- In characteristic zero, if each coordinate of `y` is a root of size `σ s` over `S` and `#τ`
coordinates `y ∘ e`, then the vectors tangent to the relations of size `σ (s + 2)` form a space of
dimension at most `#τ`. -/
theorem finrank_relationTangentSpace_le
    (roots : ∀ i, y i ∈ smallPolyRoots (σ s) (S ∪ range (y ∘ e))) :
    finrank F (relationTangentSpace (σ (s + 2)) y S) ≤ Fintype.card τ :=
  (((LinearMap.funLeft F F e).domRestrict _).finrank_le_finrank_of_injective
    (injOn_funLeft_relationTangentSpace roots).injective).trans_eq (finrank_pi F)

/-- In characteristic zero, if `y` satisfies a nonzero relation of size `σ s` over `S`, then the
vectors tangent to the relations of size `σ (s + 2)` lie in a hyperplane. -/
theorem HasSmallRelation.finrank_relationTangentSpace_lt (h : HasSmallRelation (σ s) S y) :
    finrank F (relationTangentSpace (σ (s + 2)) y S) < Fintype.card ι := by
  -- All coordinates are roots over some coordinates `T` without relation, which are not all.
  obtain ⟨d, T, free, roots⟩ := exists_not_hasSmallRelation_forall_mem_smallPolyRoots σ s S y
  calc _ ≤ Fintype.card (Fin d) := finrank_relationTangentSpace_le roots
    _ < Fintype.card ι :=
        Fintype.card_lt_of_injective_not_surjective T T.injective (mt h.comp_surjective free)

/-- **Effective Sard lemma for a coordinate.** In characteristic zero, let `y` have at most
`σ.dim s` coordinates. If all vectors tangent to the relations of size (degree and logarithmic
height) `σ s` over `S` vanish at `i`, then `y i` is a root of a nonzero polynomial over `ℤ[S]` of
size `σ (s + 13)`. -/
theorem mem_smallPolyRoots_of_forall_tangent_eq_zero (card : Fintype.card ι ≤ σ.dim s) {i : ι}
    (fixed : ∀ v ∈ relationTangentSpace (σ s) y S, v i = 0) :
    y i ∈ smallPolyRoots (σ (s + 13)) S := by
  -- Let `z` have the small relations of `y` (`solves`) and specialize to it, so that polynomials
  -- vanishing at `z` vanish at `y` (`specializes`). It is enough that `z i` is algebraic, that is,
  -- killed by each derivation `D`.
  refine mem_smallPolyRoots_of_forall_isAlgebraic (s := s + 5) (by small)
    fun Ω _ _ z solves specializes ↦ ?_
  have := Algebra.charZero_of_charZero F Ω
  refine Derivation.isAlgebraic_of_forall_apply_eq_zero fun D ↦ by_contra fun moves ↦ ?_
  -- The vector `D z` is tangent at `z`. If it moves `z i`, so does a small tangent vector `U(z)`.
  have mem : D ∘ z ∈ relationTangentSpace (σ s) z (algebraMap F Ω '' S) :=
    D.comp_mem_relationTangentSpace (image_subset_range ..) z
  obtain ⟨u, ⟨tangent, small⟩, ne⟩ := Submodule.exists_apply_ne_zero_of_mem_span
    (isSpannedBy_relationTangentSpace (by small) mem) (.proj i) moves
  choose U U_small (U_eq : ∀ l, aeval z (U l) = u l) using
    fun l ↦ mem_smallPolyValues_iff_exists_aeval.1 (small l)
  -- Then `U(y)` is tangent at `y`: the derivative of a relation `P` along `U` vanishes at `z`,
  -- so at `y`.
  have tangent' : (fun l ↦ eval y (U l)) ∈ relationTangentSpace (σ s) y S := fun P small root ↦ by
    have along_u : derivAlong z u P = 0 :=
      mem_relationTangentSpace_image.1 tangent P small (solves P (by small) root)
    have at_z : aeval z (∑ l, U l * pderiv l P) = 0 := by
      simpa [derivAlong_apply, U_eq] using along_u
    simpa [derivAlong_apply] using specializes _ at_z
  -- So `U i` is a small relation of `y`, and hence vanishes at `z`.
  have at_y : eval y (U i) = 0 := fixed _ tangent'
  have at_z : aeval z (U i) = 0 := solves (U i) (by small [U_small i]) at_y
  exact ne ((U_eq i).symm.trans at_z)

/-- **Effective Sard lemma**: in characteristic zero, critical values are algebraic of bounded size.
Let `P` be a polynomial over `ℤ[S]` of size `σ s` in at most `σ.dim s` variables. If its derivative
vanishes along all vectors tangent to the relations of `y` of size `σ (s + 1)` over `S`, then `P(y)`
is a root of a nonzero polynomial over `ℤ[S]` of size `σ (s + 14)`. -/
theorem eval_mem_smallPolyRoots_of_critical (card : Fintype.card ι ≤ σ.dim s) {P : MvPolynomial ι F}
    (small : P ∈ smallPolysOver (σ s) S ι)
    (critical : ∀ v ∈ relationTangentSpace (σ (s + 1)) y S, derivAlong y v P = 0) :
    eval y P ∈ smallPolyRoots (σ (s + 14)) S := by
  -- The value is a coordinate of the point `(P(y), y)` of the graph of `P`.
  refine mem_smallPolyRoots_of_forall_tangent_eq_zero
    (y := (Option.elim · (eval y P) y)) (i := none)
    (by small) fun v tangent ↦ ?_
  have slope : v none = derivAlong y (v ∘ some) P :=
    apply_eq_derivAlong tangent some small (by small) rfl
  exact slope.trans (critical _ (comp_mem_relationTangentSpace tangent some))

/-- In characteristic zero, let `y` have at most `σ.dim s` coordinates, the bound of the growth
scale `σ` for numbers of variables, and let `e : τ → ι` choose some of them. If `y ∘ e` satisfies no
nonzero relation of size `σ (s + 13)` over `S`, then every `u : τ → F` is `v ∘ e` for some vector
`v` tangent at `y` to the relations of size `σ s` over `S`. -/
theorem map_relationTangentSpace_eq_top (card : Fintype.card ι ≤ σ.dim s)
    (free : ¬ HasSmallRelation (σ (s + 13)) S (y ∘ e)) :
    (relationTangentSpace (σ s) y S).map (.funLeft F F e) = ⊤ := by
  classical
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun F τ)).2 fun j ↦ ?_
  obtain ⟨v, keeps, moves⟩ : ∃ v ∈ relationTangentSpace (σ s) y (S ∪ y ∘ e '' {j}ᶜ),
      v (e j) ≠ 0 := by
    by_contra! fixed
    exact free (.of_mem_smallPolyRoots (mem_smallPolyRoots_of_forall_tangent_eq_zero card fixed))
  have fixes (i) (ne : i ≠ j) : v (e i) = 0 :=
    apply_eq_zero_of_mem_smallPolyValues keeps (σ.two_le s)
      (mem_smallPolyValues_self le_rfl (.inr ⟨i, ne, rfl⟩))
  have single : ((v (e j))⁻¹ • v) ∘ e = Pi.single j 1 :=
    Function.eq_update_iff.2 ⟨inv_mul_cancel₀ moves, by simp +contextual [fixes]⟩
  exact ⟨_, Submodule.smul_mem _ _ (relationTangentSpace_anti le_rfl subset_union_left keeps),
    by rwa [Pi.basisFun_apply]⟩

/-- In characteristic zero, let there be at most `σ.dim s` coordinates. If the vectors tangent to
the relations of size `σ s` form a space of dimension below `#τ`, then any `#τ` coordinates `y ∘ e`
satisfy a nonzero relation of size `σ (s + 13)` over `S`. -/
theorem hasSmallRelation_of_finrank_lt (card : Fintype.card ι ≤ σ.dim s)
    (rank : finrank F (relationTangentSpace (σ s) y S) < Fintype.card τ) :
    HasSmallRelation (σ (s + 13)) S (y ∘ e) := by
  by_contra free
  have onto : (relationTangentSpace (σ s) y S).map (.funLeft F F e) = ⊤ :=
    map_relationTangentSpace_eq_top card free
  grw [← Submodule.finrank_map_le (.funLeft F F e), onto] at rank
  simp at rank

/-- **Extension of tangent vectors.** In characteristic zero, let `e` select `m` of the at most
`σ.dim s` coordinates. Every vector tangent to the relations of `y ∘ e` of size
`g ≥ σ (s + 15 m + 2)` extends to a vector tangent to the relations of `y` of size `σ s`. -/
theorem relationTangentSpace_comp_le_map_funLeft (card : Fintype.card ι ≤ σ.dim s)
    (le : σ (s + 15 * Fintype.card τ + 2) ≤ g) :
    relationTangentSpace g (y ∘ e) S ≤ (relationTangentSpace (σ s) y S).map (.funLeft F F e) :=
  fun u hu ↦ by
  -- At some level `r` these coordinates are small over some of them, `J`, without small relation.
  obtain ⟨r, ⟨le_r, r_le⟩, d, J, -,
      root : ∀ i, y (e i) ∈ smallPolyRoots (σ r) (S ∪ range (y ∘ e ∘ J)),
      free : ¬ HasSmallRelation (σ (r + 15)) S (y ∘ e ∘ J)⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ S) (y ∘ e) 15
  -- The entries of a tangent vector at `J` can be prescribed, so some `w` agrees with `u` there.
  have onto : (relationTangentSpace (σ (r + 2)) y S).map (.funLeft F F (e ∘ J)) = ⊤ :=
    map_relationTangentSpace_eq_top (by small) free
  obtain ⟨w, hw : w ∈ relationTangentSpace (σ (r + 2)) y S, on_J : (w ∘ e) ∘ J = u ∘ J⟩ :=
    Submodule.eq_top_iff'.1 onto (u ∘ J)
  -- Both `w ∘ e` and `u` are tangent to the small equations, which determine the other entries.
  have size_le : σ (r + 2) ≤ g := (σ.mono (by simpa using r_le)).trans le
  have u_tangent : u ∈ relationTangentSpace (σ (r + 2)) (y ∘ e) S :=
    relationTangentSpace_anti size_le le_rfl hu
  have w_tangent : w ∘ e ∈ relationTangentSpace (σ (r + 2)) (y ∘ e) S :=
    comp_mem_relationTangentSpace hw e
  have agree : w ∘ e = u := injOn_funLeft_relationTangentSpace root w_tangent u_tangent on_J
  exact ⟨w, relationTangentSpace_anti (by small) le_rfl hw, agree⟩

end Size
