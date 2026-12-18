import Lib.Elimination.Integral.Dominates
import Lib.Elimination.Root.Family
import Lib.Valuation.Polynomial.Symmetric
import Lib.Field.Automorphism.GenericPoint
import Lib.Field.Adjoin
import Lib.Optimal.Projective.Locus
import Lib.Elimination.Variety.Component
import Lib.Elimination.Tactic
import Lib.Growth.Exponential
import Lib.Growth.Scale

/-!
# Linear sections, and the degree of a generic point

This file puts a subvariety in a set of bounded dimension, with equations whose degree is bounded in
terms of the degree of its generic point. The ambient space `P` is a set with homogeneous
coordinates `θ` whose image in complex projective space is locally closed. Let `x` be the coordinate
vector of a generic point over `K` of a subvariety, and `t` a transcendence basis among its entries.
The fibre through the point of the projection to these coordinates, together with the centre of the
projection, is a linear section
(`linearSection`). If the point has degree at most `m` over each such basis, a prime relation
between `t` and a further entry has degree at most `m` in each of its variables. So `x` has
equations of small total degree (`mem_smallPolyRoots_of_pointDegreeLE`, with a converse
`pointDegreeLE_of_mem_smallPolyRoots`). If any `d + 2` entries of
`x` have a small relation, these relations cut out a set of dimension at most `d` that contains the
subvariety (`exists_isCutOut_dim_le`).

A number or polynomial has *size* `g` over `S ⊆ ℂ` if it comes from an integer polynomial of degree
at most `g` and `ℓ¹`-norm at most `2 ^ g` by giving variables values in `S`; *small* in a name
refers to such a bound.

Reference: Mumford, Varieties defined by quadratic equations, 1970, Thm 1; Heintz, Definability and
fast quantifier elimination in algebraically closed fields, 1983.
-/

open MvPolynomial Set

/-- A polynomial of degree at most `σ s` in at most `σ s` variables, with coefficients in `T`, has
size `σ (s + 2)` over `T`. -/
theorem MvPolynomial.DegreeLEOver.mem_smallPolysOver {κ : Type} {T : Set ℂ} {F : MvPolynomial κ ℂ}
    {s : ℕ}
    {σ : GrowthScale} [Fintype κ] (hF : F.DegreeLEOver T (σ s)) (card : Fintype.card κ ≤ σ s) :
    F ∈ Size.smallPolysOver (σ (s + 2)) T κ :=
  Size.smallPolysOver_mono le_rfl hF.2 (Size.mem_smallPolysOver_coeffs hF.1 (by small))

/-- A polynomial of size `g` over `T` has degree at most `g` and coefficients of size `g` over
`T`. -/
theorem Size.degreeLEOver_smallPolyValues {κ : Type} {T : Set ℂ} {F : MvPolynomial κ ℂ} {g : ℕ}
    (small : F ∈ smallPolysOver g T κ) : F.DegreeLEOver (smallPolyValues g T) g :=
  (degreeLEOver_iff zero_mem_smallPolyValues).2
    ⟨totalDegree_le_of_mem_smallPolysOver small, coeff_mem_smallPolyValues small⟩

namespace QuasiProjectiveModel

variable {A : Type} (P : QuasiProjectiveModel A)

/-- The linear section on which the coordinates with the indices `j` are proportional to `t`: their
`2 × 2` minors with `t` vanish. For `t ≠ 0` this says that they are a multiple of `t`, possibly
zero. -/
def linearSection {ι : Type} (j : ι → P.κ) (t : ι → ℂ) : Set A :=
  {p ∈ P.carrier | ∀ a b, t a * P.coords p (j b) = t b * P.coords p (j a)}

variable {P} {V W : Set A} {δ : ℕ} {p : A} {K : Subfield ℂ}

/-- The equations of a linear section may be tested on any coordinate vector of a point. -/
theorem mem_linearSection_iff {ι : Type} {j : ι → P.κ} {t : ι → ℂ} {x : P.κ → ℂ}
    (hp : p ∈ P.carrier) (above : Proportional (P.coords p) x) :
    p ∈ P.linearSection j t ↔ ∀ a b, t a * x (j b) = t b * x (j a) := by
  obtain ⟨c, ne, rfl⟩ := above
  simp [linearSection, hp, mul_left_comm _ c, ne]

/-- A linear section is the zero set of linear forms over any field that contains `t`. -/
theorem isCutOut_linearSection {ι : Type} (j : ι → P.κ) {t : ι → ℂ} (mem : ∀ a, t a ∈ K) :
    P.IsCutOut K 1 (P.linearSection j t) := by
  let F (a : ι × ι) : MvPolynomial P.κ K :=
    C ⟨t a.1, mem _⟩ * X (j a.2) - C ⟨t a.2, mem _⟩ * X (j a.1)
  have linear (a) : (F a).IsHomogeneous 1 :=
    .sub (isHomogeneous_C_mul_X ..) (isHomogeneous_C_mul_X ..)
  refine ⟨range fun a => (F a).map (algebraMap K ℂ),
    forall_mem_range.2 fun a => ⟨((linear a).map _).totalDegree_le,
      (coeffs_subset_iff_mem_range K).2 ⟨_, rfl⟩⟩, sep_ext_iff.2 fun p _ => ?_⟩
  -- A form vanishes on the line of `p` if it vanishes at its coordinates.
  simp only [forall_mem_range, ideal, ((linear _).map _).mem_vanishingIdeal_coneOver_iff]
  simp [F, sub_eq_zero, Subfield.algebraMap_ofSubfield]

/-- A set that is cut out over `K` is cut out over each extension of `K`. -/
theorem IsCutOut.extendScalars (hV : P.IsCutOut K δ V) (L : IntermediateField K ℂ) :
    P.IsCutOut L.toSubfield δ V :=
  hV.mono (fun c hc => L.algebraMap_mem ⟨c, hc⟩) le_rfl

open IntermediateField in
/-- If `V` is cut out in degree `δ` over `K`, its intersection with the linear section on which some
coordinates are proportional to `t` is cut out in degree `δ + 1` over `K(t)`. -/
theorem IsCutOut.linearSection_inter {ι : Type} (hV : P.IsCutOut K δ V) (j : ι → P.κ) (t : ι → ℂ) :
    P.IsCutOut (adjoin K (range t)).toSubfield (δ + 1) (P.linearSection j t ∩ V) := by
  have slice := isCutOut_linearSection (K := (adjoin K (range t)).toSubfield) j
    fun i => subset_adjoin K _ (mem_range_self i)
  exact .inter (slice.mono le_rfl le_add_self) ((hV.extendScalars _).mono le_rfl δ.le_succ)

/-- The points with the same image in projective space as a given point form a subvariety. -/
theorem isSubvariety_setOf_proportional (hp : p ∈ P.carrier) :
    P.IsSubvariety {q ∈ P.carrier | Proportional (P.coords p) (P.coords q)} := by
  refine ⟨?_, ⟨p, hp, .rfl⟩, fun Y Z hY hZ cover => ?_⟩
  · -- It is the linear section given by all coordinates of `p`.
    have closed : P.IsClosed (P.linearSection id (P.coords p)) :=
      (isCutOut_linearSection (K := ⊤) id fun _ => trivial).isClosed
    convert closed using 1
    exact sep_ext_iff.2 fun q hq => by
      simp [proportional_iff_forall_mul_eq (P.ne_zero p hp), P.ne_zero q hq]
  · -- It lies in each closed set through `p`.
    exact (cover ⟨hp, .rfl⟩).imp (fun mem _ hq => hY.mem_of_proportional mem hq.1 hq.2)
      fun mem _ hq => hZ.mem_of_proportional mem hq.1 hq.2

/-- Over each countable field, a point of `P` is a generic point of some subvariety. The proof takes
the set of points with the same image in projective space. -/
theorem exists_isGenericPoint_of_mem (hp : p ∈ P.carrier) (K : Subfield ℂ) [Countable K] :
    ∃ W x, P.IsGenericPoint K W p x := by
  obtain ⟨q, x, generic⟩ := (isSubvariety_setOf_proportional hp).exists_isGenericPoint K
  -- The vector `x` above `q` also lies above `p`, as `p` and `q` have proportional coordinates.
  have above : Proportional (P.coords p) x := generic.mem.2.trans generic.above
  exact ⟨_, x, generic.isSubvariety, ⟨hp, .rfl⟩, above, generic.specializes⟩

/-- All points of a subvariety of dimension zero have the same image in projective space. -/
theorem IsSubvariety.proportional_of_dim_eq_zero {q : A} (hW : P.IsSubvariety W)
    (dim_eq : P.dim W = 0) (hp : p ∈ W) (hq : q ∈ W) : Proportional (P.coords p) (P.coords q) := by
  have closed : P.IsClosed W := hW.isClosed
  -- The points with the image of `p` form a subvariety of `W`, hence all of `W`.
  obtain rfl := P.isNoetherian.eq_of_dim_le (isSubvariety_setOf_proportional (closed.subset hp)) hW
    (fun r hr => closed.mem_of_proportional hp hr.1 hr.2) (dim_eq.trans_le zero_le)
  exact hq.2

/-! ### From the degree of a point to the degree of a subvariety -/

open IntermediateField Size

variable {x : P.κ → ℂ} {σ : GrowthScale} {s d : ℕ}

/-- Let `P` have at most `σ.dim s` coordinates. If the entries of a coordinate vector of `p` are
roots of nonzero polynomials of degree and height at most `σ s` in elements of a field `L`, then `p`
has degree at most `σ (s + 1)` over `L`. -/
theorem pointDegreeLE_of_mem_smallPolyRoots {k : Type} [Field k] [Algebra k ℂ]
    {L : IntermediateField k ℂ} (above : Proportional (P.coords p) x)
    (root : ∀ i, x i ∈ smallPolyRoots (σ s) L) (card : Fintype.card P.κ ≤ σ.dim s) :
    P.PointDegreeLE L (σ (s + 1)) p :=
  have ⟨finite, degree⟩ := finrank_adjoin_range_le (fun c hc => ⟨⟨c, hc⟩, rfl⟩) card root
  ⟨_, finite, degree, above.hasRatiosIn_adjoin⟩

/-- **A point of small degree has small equations.** Let `x` be a coordinate vector of `p` with
`d + 1` algebraically independent entries `t`, and let `p` have degree at most `σ s` over the field
of any such entries. Then each entry of `x` is a root of a nonzero polynomial over `K` and `t` of
total degree at most `σ (s + 4)`. Here `σ` is a fast-growing sequence of bounds, and `d` is less
than the term `σ.dim s` of a slower one. -/
theorem mem_smallPolyRoots_of_pointDegreeLE (above : Proportional (P.coords p) x)
    (few : d < σ.dim s) (degree : ∀ j : Fin (d + 1) → P.κ, AlgebraicIndependent K (x ∘ j) →
      P.PointDegreeLE (adjoin K (range (x ∘ j))) (σ s) p)
    {j : Fin (d + 1) → P.κ} (free : AlgebraicIndependent K (x ∘ j)) (i) :
    x i ∈ smallPolyRoots (σ (s + 4)) (algebraMap K ℂ '' univ ∪ range (x ∘ j)) := by
  -- The field `L` of `p` over such entries holds one that is not zero and all ratios, so all
  -- entries.
  have entry {j : Fin (d + 1) → P.κ} (free : AlgebraicIndependent K (x ∘ j)) (i) :
      IsAlgebraic (adjoin K (range (x ∘ j))) (x i) ∧
        (minpoly (adjoin K (range (x ∘ j))) (x i)).natDegree ≤ σ s := by
    obtain ⟨L, _, le, ratio_mem⟩ := degree j free
    have first : x (j 0) ∈ L := L.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨0, rfl⟩⟩
    have mem : x i ∈ L := by
      simpa [← above.div_eq, show x (j 0) ≠ 0 from free.ne_zero 0] using
        mul_mem (ratio_mem i (j 0)) first
    exact ⟨L.isAlgebraic_of_finiteDimensional mem, (natDegree_minpoly_le_finrank mem).trans le⟩
  -- A prime relation `Q` of the tuple `(x i, t)` divides all relations.
  let c (o : Option (Fin (d + 1))) := o.elim i j
  have tuple : (Option.elim · (x i) (x ∘ j)) = x ∘ c := by ext (_ | _) <;> rfl
  have dependent : ¬ AlgebraicIndependent K (x ∘ c) := by
    rw [← tuple, AlgebraicIndependent.option_iff]
    exact fun independent => independent.2 (isAlgebraic_adjoin_iff.1 (entry free i).1)
  obtain ⟨Q, prime, ker⟩ := free.exists_prime_forall_aeval_eq_zero_iff_dvd dependent (.refl _)
  -- If `Q` involves a variable, the other entries are independent, and its degree in this variable
  -- is the degree of the entry over the others.
  have each (o) : Q.degreeOf o ≤ σ s := by
    obtain zero | involves := eq_or_ne (Q.degreeOf o) 0
    · exact zero.trans_le zero_le
    -- Exchange the variables `o` and `none`.
    let e := Equiv.swap none o
    have others : AlgebraicIndependent K (x ∘ c ∘ e ∘ some) :=
      .of_degreeOf_ne_zero (fun P ↦ (ker P).1) e involves
    calc Q.degreeOf o = (minpoly (adjoin K (range (x ∘ c ∘ e ∘ some))) (x (c o))).natDegree :=
          (others.natDegree_minpoly_eq_degreeOf (x := x ∘ c) (e := e) prime.irreducible
            ((ker Q).2 dvd_rfl)).symm
      _ ≤ σ s := (entry others (c o)).2
  have card : Fintype.card (Fin (d + 1)) ≤ σ.dim s := by simpa
  exact mem_smallPolyRoots_of_degreeOf_le free prime.ne_zero (by rw [tuple, ker]) (by small [card])
    fun o => by small [each o]

/-- **Small relations of generic points bound the dimension of a set of small degree.** Let each of
at most `σ s` subvarieties have a generic point over `K` such that any `d + 2` entries of its vector
are a zero of a nonzero polynomial of size `σ s` over `K`. Then they all lie in a set of dimension
at most `d` that is cut out in degree `σ (s + 1)` over `K`. -/
theorem exists_isCutOut_dim_le {𝒲 : Set (Set A)} (few : 𝒲.encard ≤ σ s)
    (related : ∀ W ∈ 𝒲, ∃ p x, P.IsGenericPoint K W p x ∧
      ∀ c : Fin (d + 2) → P.κ, HasSmallRelation (σ s) (K : Set ℂ) (x ∘ c)) :
    ∃ Z, P.IsCutOut K (σ (s + 1)) Z ∧ P.dim Z ≤ d ∧ ∀ W ∈ 𝒲, W ⊆ Z := by
  -- For `d + 2` coordinates `c` let `G c` be the product of the relations `F W c`. It is small.
  obtain ⟨𝒲, rfl⟩ := (finite_of_encard_le_coe few).exists_finset_coe
  choose p x generic F small ne root using fun W : 𝒲 => related W W.2
  let G (c : Fin (d + 2) → P.κ) := rename c (∏ W, F W c)
  have bound (c) : (G c).DegreeLEOver K (σ (s + 1)) :=
    .mono (degreeLEOver_smallPolyValues <| rename_mem_smallPolysOver
      (prod_mem_smallPolyValues (by simpa using few) fun W _ => small W c) c)
      (smallPolyValues_subset_subring le_rfl) le_rfl
  -- It vanishes at the generic point of each `W`.
  have equation (W : 𝒲) (c) : eval (x W) (G c) = 0 := by
    rw [eval_rename, map_prod, Finset.prod_eq_zero (Finset.mem_univ W) (root W c)]
  -- On a subvariety of the common zeros of the `G c`, any `d + 2` coordinates are related.
  have dim_lt (Z) (hZ : P.IsSubvariety Z) (subset : Z ⊆ P.zeroSet (range G)) : P.dim Z < d + 1 :=
    hZ.coords_dependent_iff_dim_lt.1 fun c => ⟨∏ W, F W c,
      Finset.prod_ne_zero_iff.2 fun W _ => ne W c, ideal_anti subset (mem_ideal_zeroSet ⟨c, rfl⟩)⟩
  refine ⟨_, ⟨range G, forall_mem_range.2 bound, rfl⟩, P.isNoetherian.dim_le_of_forall
    fun Z hZ => Nat.le_of_lt_succ (dim_lt Z hZ.isSubvariety hZ.subset), fun W hW => ?_⟩
  exact (generic ⟨W, hW⟩).subset_zeroSet (forall_mem_range.2 fun c => ⟨(bound c).2, equation _ c⟩)

end QuasiProjectiveModel
