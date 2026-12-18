import Definitions.AbelianVariety.ClosedEmbedding
import Lib.Abelian.LogGroup.Basic
import Lib.Abelian.Variety.ProjectiveCoordinates
import Lib.Abelian.Form.TopDegree
import Lib.Polynomial.Homogeneous.Homogenize

/-!
# Coordinates, equations and subtraction laws of an abelian variety

This file describes an abelian variety, given as a group scheme, by homogeneous coordinates and
polynomials. Let `A` be an abelian variety over a field `K`. Its embedding in `ℙ^r` is given by
`c : A.ClosedEmbedding (r + 1)`: the affine open sets `X j ≠ 0` (`c.U j`, the *chart* `j`) with the
functions `X i / X j` on them (`c.s j i`). By `Lib.Abelian.Variety.ProjectiveCoordinates` a point
with values in a field gives a point of `ℙ^r` (`proj`) with the same coordinates
(`coordinates_iff`).

Every closed subset is the zero set of homogeneous polynomials (`exists_equations`): homogenize its
equations in the charts. A *subtraction law* is a vector of polynomials in the coordinates of `P`
and `Q` that gives coordinates of `P - Q` wherever it is not zero. At each pair of points over a
field some law is nonzero (`exists_isSubtractionLaw_aeval_ne_zero`): near the pair `P - Q` has
homogeneous coordinates that are regular functions on a product of two charts, and it remains to
clear the denominators. `Lib.Abelian.LogGroup.Abelian` uses both results to make `A` a
`GroupWithLogForms`.
-/

open MvPolynomial AlgebraicGeometry TensorProduct
open scoped LinearAlgebra.Projectivization
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_left productMap_right)
open Scheme.IdealSheafData (vanishingIdeal mem_support_iff_of_mem)

namespace AbelianVariety

variable {K : Type} [Field K] {A : AbelianVariety K} {r : ℕ} (c : A.ClosedEmbedding (r + 1))
  {L : Type} [Field L] [Algebra K L]

/-- Every point over a field lies in some chart. -/
theorem exists_pointMem_chart (P : A.points (algebraMap K L)) :
    ∃ j, PointMem P (c.U j) :=
  AbelianVariety.exists_pointMem_of_iSup_eq_top c.cover P

/-- The affine coordinates `X i / X j` generate the ring of the chart `j` as a `K`-algebra. -/
theorem surjective_aeval_ratio (j : Fin (r + 1)) :
    Function.Surjective (aeval (R := K) (c.s j)) := by
  intro s
  obtain ⟨p, hp⟩ := c.generate j s
  let P := universalPoint (c.affine j)
  have generated : pointValue P (c.U j) s =
      aeval (fun l => pointValue P (c.U j) (c.s j l)) p :=
    hp _ _ P (pointMem_universalPoint (c.affine j))
  simp only [P, pointValue_universalPoint] at generated
  exact ⟨p, generated.symm⟩

/-! ### Homogeneous coordinates -/

variable {c} {P Q : A.points (algebraMap K L)} {j b b' : Fin (r + 1)}
  {x y : Fin (r + 1) → L}

variable (c P) in
/-- The point of `ℙ^r` given by a point `P` of `A`: the class of its homogeneous coordinates. -/
noncomputable def proj : ℙ L (Fin (r + 1) → L) :=
  .mk L (c.coord P) <| Function.ne_iff.2 <|
    (exists_pointMem_chart c P).imp fun _ ↦ c.pointMem_iff.1

/-- The vectors of coordinates of this point are the multiples of those chosen by the embedding. -/
theorem hasCoordinates_iff :
    (proj c P).HasCoordinates x ↔ Proportional (c.coord P) x :=
  have has : (proj c P).HasCoordinates (c.coord P) := ⟨_, rfl⟩
  ⟨has.proportional, fun ⟨_, ht, eq⟩ ↦ eq ▸ has.smul ht⟩

/-- The affine coordinates of a point in any chart that contains it are homogeneous coordinates. -/
theorem hasCoordinates_affineCoord (mem : PointMem P (c.U j)) :
    (proj c P).HasCoordinates (c.affineCoord P j) :=
  hasCoordinates_iff.2 (c.proportional_coord mem)

/-- A point lies in the chart `j` if and only if its `j`-th coordinate is not zero. -/
theorem pointMem_iff (h : (proj c P).HasCoordinates x) : PointMem P (c.U j) ↔ x j ≠ 0 :=
  have same := hasCoordinates_iff.1 h
  c.pointMem_iff.trans ⟨same.apply_ne_zero, same.symm.apply_ne_zero⟩

/-- The affine coordinates are the ratios of the homogeneous ones. -/
theorem pointValue_ratio (h : (proj c P).HasCoordinates x) (ne : x j ≠ 0) (i) :
    pointValue P (c.U j) (c.s j i) = x i / x j := by
  rw [(hasCoordinates_iff.1 h).div_eq]
  exact c.affineCoord_eq_div ((pointMem_iff h).2 ne) i

/-- A polynomial in the functions `X i / X j` takes at a point with the coordinates `x` its value at
the ratios `x i / x j`. -/
theorem pointValue_aeval (h : (proj c P).HasCoordinates x) (ne : x j ≠ 0)
    (q : MvPolynomial (Fin (r + 1)) K) :
    pointValue P (c.U j) (aeval (c.s j) q) = aeval (x · / x j) q := by
  have mem := (pointMem_iff h).2 ne
  rw [← valueAlgHom_apply mem, comp_aeval_apply]
  simp only [valueAlgHom_apply mem, pointValue_ratio h ne]

/-- A point is determined by its image in `ℙ^r`. -/
theorem proj_injective : Function.Injective (proj (L := L) c) := fun _ _ eq ↦
  c.eq_of_proportional_coord (hasCoordinates_iff.1 ⟨_, eq.symm⟩)

/-- The homogeneous coordinates of a point, the multiples of its affine coordinates in some chart,
are the coordinates of its image in `ℙ^r`. -/
theorem coordinates_iff : c.HasCoordinates P y ↔ (proj c P).HasCoordinates y := by
  constructor
  · rintro ⟨j, mem, ne, eq⟩
    exact funext eq ▸ (hasCoordinates_affineCoord mem).smul ne
  · intro h
    obtain ⟨j, ne : y j ≠ 0⟩ := Function.ne_iff.1 h.ne_zero
    refine ⟨j, (pointMem_iff h).2 ne, ne, fun i ↦ ?_⟩
    rw [pointValue_ratio h ne, mul_div_cancel₀ _ ne]

/-! ### Equations -/

/-- If the ratios `x i / x j` satisfy the relations among the functions `X i / X j`, then `x` gives
coordinates of a point. -/
theorem exists_hasCoordinates (ne : x j ≠ 0)
    (relations : RingHom.ker (aeval (R := K) (c.s j)) ≤ RingHom.ker (aeval (x · / x j))) :
    ∃ P, (proj c P).HasCoordinates x := by
  -- The ratios define a homomorphism `f` on the ring of the chart, so a point `P`.
  let f := AlgHom.liftOfSurjective _ (surjective_aeval_ratio c j) _ relations
  have mem := pointMem_universalPoint (c.affine j)
  let P := A.mapPoints f (universalPoint (c.affine j))
  have ratios : c.affineCoord P j = (x · / x j) := funext fun i ↦ by
    refine (pointValue_mapPoints_universalPoint ..).trans ?_
    simpa using AlgHom.liftOfSurjective_apply _ (surjective_aeval_ratio c j) _ relations (X i)
  exact ⟨P, by simpa [ratios, Pi.smul_def, mul_div_cancel₀ _ ne] using
    (hasCoordinates_affineCoord (P := P) (mem.pointsMap ..)).smul ne⟩

/-- Extending the field of values does not change the point of the scheme under a point. -/
theorem mapPoints_mem_pointsIn_iff {E : Type} [Field E] [Algebra K E] (f : L →ₐ[K] E)
    {X : Set A.toOver.left} : A.mapPoints f P ∈ A.pointsIn X E ↔ P ∈ A.pointsIn X L := by
  refine ⟨fun mem ↦ ?_, fun mem ↦ Set.range_subset_iff.2 fun _ ↦ mem ⟨_, rfl⟩⟩
  -- The spectrum of a field is one point.
  exact Set.range_subset_iff.2 fun _ ↦ mem ⟨IsLocalRing.closedPoint E,
    congrArg P.toMul.left (Subsingleton.elim (α := PrimeSpectrum L) ..)⟩

variable (Z : TopologicalSpace.Closeds A.toOver.left)

/-- A point of an affine open set lies in the closed set `Z` if and only if all functions in the
ideal of `Z` vanish at it. -/
theorem mem_pointsIn_iff {U : A.toOver.left.Opens} (hU : IsAffineOpen U) (mem : PointMem P U) :
    P ∈ A.pointsIn Z L ↔
      ∀ s ∈ (vanishingIdeal Z).ideal ⟨U, hU⟩, pointValue P U s = 0 := by
  -- The image of `P` is a single point `p`, and `Z` is the support of its ideal sheaf.
  let p := (Additive.toMul P).left (IsLocalRing.closedPoint L)
  have range_eq : Set.range (Additive.toMul P).left = {p} :=
    Set.range_eq_singleton (ι := PrimeSpectrum L) fun _ ↦ congrArg _ (Subsingleton.elim ..)
  have value_eq_zero (s) : pointValue P U s = 0 ↔ p ∉ A.toOver.left.basicOpen s :=
    (sectionValue_ne_zero_iff (K := L) _ s).not_right
  have mem_iff : p ∈ Z ↔ p ∈ A.toOver.left.zeroLocus (U := U) ((vanishingIdeal Z).ideal ⟨U, hU⟩) :=
    mem_support_iff_of_mem (I := vanishingIdeal Z) (U := ⟨U, hU⟩) (mem trivial)
  simp [pointsIn, range_eq, value_eq_zero, mem_iff]

variable (c) in
/-- **A closed subset has homogeneous equations.** Over every field their nonzero solutions are the
vectors of coordinates of the points of the subset. -/
theorem exists_equations :
    ∃ (ι : Type) (F : ι → MvPolynomial (Fin (r + 1)) K), (∀ i, ∃ e, (F i).IsHomogeneous e) ∧
      ∀ {L : Type} [Field L] [Algebra K L] {y : Fin (r + 1) → L},
        (∀ i, aeval y (F i) = 0) ∧ y ≠ 0 ↔
          ∃ P, (proj c P).HasCoordinates y ∧ P ∈ A.pointsIn Z L := by
  -- Let `I j` hold the equations of `Z` in the chart `j`. Homogenize them, and multiply by `X j` so
  -- that they vanish off the chart.
  let I (j) := ((vanishingIdeal Z).ideal ⟨_, c.affine j⟩).comap (aeval (R := K) (c.s j))
  refine ⟨Σ j, I j, fun ⟨j, q, _⟩ => X j * homogenize j id q.totalDegree q,
    fun _ => ⟨_, (isHomogeneous_X ..).mul (isHomogeneous_homogenize ..)⟩, fun {L _ _ y} => ?_⟩
  -- These forms vanish at `y` if the equations hold in each chart that contains `y`, and only then.
  trans (∀ j, y j ≠ 0 → ∀ q ∈ I j, aeval (y · / y j) q = 0) ∧ y ≠ 0
  · refine and_congr_left' (Sigma.forall.trans (forall_congr' fun j => ?_))
    by_cases hj : y j = 0 <;> simp [hj, aeval_homogenize_of_ne_zero]
  have subset_iff {P j} (has : (proj c P).HasCoordinates y) (ne : y j ≠ 0) :
      P ∈ A.pointsIn Z L ↔ ∀ q ∈ I j, aeval (y · / y j) q = 0 := by
    rw [mem_pointsIn_iff Z (c.affine j) ((pointMem_iff has).2 ne)]
    simp [I, (surjective_aeval_ratio c j).forall, pointValue_aeval has ne]
  refine ⟨fun ⟨zero, hy⟩ ↦ ?_,
    fun ⟨P, has, le⟩ ↦ ⟨fun j ne ↦ (subset_iff has ne).1 le, has.ne_zero⟩⟩
  -- The relations of a chart are among its equations, so a solution belongs to a point.
  obtain ⟨j, ne : y j ≠ 0⟩ := Function.ne_iff.1 hy
  obtain ⟨P, has⟩ := exists_hasCoordinates ne fun q hq ↦ zero j ne q (Ideal.ker_le_comap _ hq)
  exact ⟨P, has, (subset_iff has ne).2 (zero j ne)⟩

/-! ### Subtraction laws -/

/-- Clearing denominators. Let `s` be a regular function on the product of the charts `b` and `b'`.
For all large `n`, the product `(x b * y b') ^ n * s` is a polynomial in the homogeneous coordinates
`x`, `y` of the two points. -/
theorem eventually_exists_aeval_eq
    (s : Γ(A.toOver.left, c.U b) ⊗[K] Γ(A.toOver.left, c.U b')) :
    ∀ᶠ n in .atTop, ∃ H : MvPolynomial _ K,
      ∀ {L : Type} [Field L] [Algebra K L] {P Q} {x y : _ → L}, (proj c P).HasCoordinates x →
        (proj c Q).HasCoordinates y → ∀ (memP : PointMem P _) (memQ : PointMem Q _),
          aeval (Sum.elim x y) H =
            (x b * y b') ^ n * productMap (valueAlgHom memP) (valueAlgHom memQ) s := by
  induction s with
  | tmul s t =>
    -- Write `s` and `t` as polynomials in the affine coordinates, and homogenize both in degree
    -- `n`.
    obtain ⟨p, rfl⟩ := surjective_aeval_ratio c b s
    obtain ⟨q, rfl⟩ := surjective_aeval_ratio c b' t
    filter_upwards [Filter.eventually_ge_atTop p.totalDegree,
      Filter.eventually_ge_atTop q.totalDegree] with n p_le q_le
    refine ⟨homogenize (.inl b) .inl n p * homogenize (.inr b') .inr n q,
      fun hP hQ memP memQ => ?_⟩
    have hx := (pointMem_iff hP).1 memP
    have hy := (pointMem_iff hQ).1 memQ
    rw [map_mul, aeval_homogenize_of_ne_zero p_le (by exact hx),
      aeval_homogenize_of_ne_zero q_le (by exact hy)]
    simp [valueAlgHom_apply memP, valueAlgHom_apply memQ, pointValue_aeval hP hx,
      pointValue_aeval hQ hy]
    ring
  | add s t hs ht =>
    refine (hs.and ht).mono fun n ⟨⟨H, hH⟩, H', hH'⟩ => ⟨H + H', fun hP hQ memP memQ => ?_⟩
    rw [map_add, map_add, mul_add, hH hP hQ memP memQ, hH' hP hQ memP memQ]

variable (c) in
/-- **A point over a ring has homogeneous coordinates near each field-valued point.** Let `Z` be a
point of `A` over a ring `R`, and `f` a homomorphism from `R` to a field. There is a vector `w` over
`R` with `f ∘ w ≠ 0` such that, for each homomorphism `φ` from `R` to a field with `φ ∘ w ≠ 0`, the
vector `φ ∘ w` gives homogeneous coordinates in `ℙ^r` of the point `φ Z` of `A`. -/
theorem exists_forall_hasCoordinates_comp {R : Type} [CommRing R] [Algebra K R]
    (Z : A.points (algebraMap K R)) (f : R →ₐ[K] L) :
    ∃ w, f ∘ w ≠ 0 ∧ ∀ {L : Type} [Field L] [Algebra K L] (φ : R →ₐ[K] L), φ ∘ w ≠ 0 →
      (proj c (A.mapPoints φ Z)).HasCoordinates (φ ∘ w) := by
  -- Near `f` the affine coordinates in a chart `j` are fractions `a l / d l`. Multiply them by the
  -- square of the common denominator `e = d l * q l`.
  obtain ⟨j, mem⟩ := exists_pointMem_chart c (A.mapPoints f Z)
  choose a d d_ne fraction using fun l ↦ mem.exists_pointValue_mul_eq (c.s j l)
  let e := ∏ l, d l
  choose q e_eq using fun l ↦ show d l ∣ e from Finset.dvd_prod_of_mem d (by simp)
  let w := e • (a * q)
  have has {L : Type} [Field L] [Algebra K L] (φ : R →ₐ[K] L) (ne : φ e ≠ 0) :
      (proj c (A.mapPoints φ Z)).HasCoordinates (φ ∘ w) := by
    have unit (l) : IsUnit (φ (d l)) := Ne.isUnit fun zero ↦ ne (by simp [e_eq l, zero])
    choose inside value using fun l ↦ fraction l φ (unit l)
    have multiple :
        φ ∘ w = φ e ^ 2 • c.affineCoord (A.mapPoints φ Z) j := by
      ext l
      simp [w, e_eq l, ← value]
      ring
    exact multiple ▸ (hasCoordinates_affineCoord (inside j)).smul (pow_ne_zero 2 ne)
  -- The spare factor makes `w` vanish wherever `e` does.
  exact ⟨w, (has f (by simp [e, Finset.prod_eq_zero_iff, d_ne])).ne_zero,
    fun φ ne ↦ has φ fun zero ↦ ne (by ext; simp [w, zero])⟩

variable (c) in
/-- The vector of polynomials `H` is a subtraction law: for points `P`, `Q` over any field, with
homogeneous coordinates `x`, `y`, the vector `H(x, y)` gives coordinates of `P - Q` if it is not
zero. -/
def IsSubtractionLaw (H : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K) : Prop :=
  ∀ ⦃L : Type⦄ [Field L] [Algebra K L] ⦃P Q : A.points (algebraMap K L)⦄ ⦃x y⦄,
    (proj c P).HasCoordinates x → (proj c Q).HasCoordinates y →
      ∀ l, aeval (Sum.elim x y) (H l) ≠ 0 →
        (proj c (P - Q)).HasCoordinates fun i => aeval (Sum.elim x y) (H i)

/-- **The subtraction laws are a complete system**: at each pair of points over a field some
subtraction law does not vanish. -/
theorem exists_isSubtractionLaw_aeval_ne_zero (hP : (proj c P).HasCoordinates x)
    (hQ : (proj c Q).HasCoordinates y) :
    ∃ H, IsSubtractionLaw c H ∧ ∃ l, aeval (Sum.elim x y) (H l) ≠ 0 := by
  -- Let `Z` be the difference of the universal points of two charts, a point over the ring of their
  -- product. Near the given pair it has coordinates `w`.
  obtain ⟨b, memP⟩ := exists_pointMem_chart c P
  obtain ⟨b', memQ⟩ := exists_pointMem_chart c Q
  let R := Γ(A.toOver.left, c.U b) ⊗[K] Γ(A.toOver.left, c.U b')
  let Z : A.points (algebraMap K R) :=
    A.mapPoints includeLeft (universalPoint (c.affine b)) -
      A.mapPoints includeRight (universalPoint (c.affine b'))
  obtain ⟨w, w_ne, has⟩ :=
    exists_forall_hasCoordinates_comp c Z (productMap (valueAlgHom memP) (valueAlgHom memQ))
  -- Clear the denominators: on the charts the polynomial `N l` is `(x b * y b') ^ n * w l`.
  -- Multiply by `x b * y b'` once more to get zero off the charts.
  obtain ⟨n, cleared⟩ :=
    (Filter.eventually_all.2 fun l ↦ eventually_exists_aeval_eq (w l)).exists
  choose N hN using cleared
  refine ⟨(X (.inl b) * X (.inr b') * N ·), fun L _ _ P Q x y hP hQ l ne ↦ ?_, ?_⟩
  · -- An entry that is not zero puts the pair in the charts.
    obtain ⟨⟨hx, hy⟩, N_ne⟩ : (x b ≠ 0 ∧ y b' ≠ 0) ∧ aeval (Sum.elim x y) (N l) ≠ 0 := by
      simpa using ne
    -- On the charts, `P - Q` is the image of `Z` under the evaluation `φ` at the pair.
    have memP := (pointMem_iff hP).2 hx
    have memQ := (pointMem_iff hQ).2 hy
    let φ := productMap (valueAlgHom memP) (valueAlgHom memQ)
    have image : A.mapPoints φ Z = P - Q := by
      rw [map_sub, mapPoints_mapPoints, mapPoints_mapPoints, productMap_left, productMap_right,
        mapPoints_universalPoint, mapPoints_universalPoint]
    have value (i) : aeval (Sum.elim x y) (N i) = (x b * y b') ^ n * φ (w i) := hN i hP hQ ..
    have coordinates : (proj c (P - Q)).HasCoordinates (φ ∘ w) :=
      image ▸ has φ (Function.ne_iff.2 ⟨l, right_ne_zero_of_mul (value l ▸ N_ne)⟩)
    simpa [value, pow_succ', mul_assoc, Pi.smul_def] using
      coordinates.smul (pow_ne_zero (n + 1) (mul_ne_zero hx hy))
  · -- At the given pair `x b` and `y b'` are not zero, and neither is some `w l`.
    simpa [hN _ hP hQ memP memQ, (pointMem_iff hP).1 memP, (pointMem_iff hQ).1 memQ] using
      Function.ne_iff.1 w_ne

end AbelianVariety
