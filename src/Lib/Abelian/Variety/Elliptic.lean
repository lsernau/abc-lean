import Lib.Abelian.Points
import Lib.Abelian.Form.TopDegree
import Lib.Curve.PlaneModel.Basic
import Lib.Curve.Scheme.OfFunctionField
import Lib.Elliptic.Reduction
import Lib.Field.LinearDisjointness.FibrePower
import Lib.Scheme.GroupLaw
import Lib.Scheme.ProjectivePoints

/-!
# Powers of an elliptic curve are abelian varieties

This file constructs the powers of an elliptic curve as abelian varieties and bounds their primes of
bad reduction. Let `K` be a subfield of `ℚ̄` and `W` a curve `y² = x³ + a₂ x² + a₄ x + a₆` over `ℤ`
whose discriminant `Δ` is not zero. There is an abelian variety over `K` with the function field of
`W ^ g` and good reduction at the primes not dividing `Δ` (`exists_abelianVariety`). Good reduction
means here that inertia fixes the torsion of order prime to the residue characteristic.

The variety `X` is the Zariski closure in `(ℙ²) ^ g` of a tuple `ρ` of independent generic points of
`W`. The generic point specializes to every point of `W`, that is, its polynomial relations hold at
all points, because they are multiples of the equation. So a tuple of points of `W` over a domain
comes from a point of `X` if each has a coordinate `1`. Over a local domain the addition laws of
Bosma and Lenstra give differences of this kind, and so the group law.
These varieties are the examples which show that the slope `g / 2` in the bound for the Faltings
height is sharp (`New.Abelian.FaltingsHeight.SlopeSharp`).

Reference: Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009, III.3.6, VII.4.1.
-/

open CategoryTheory AlgebraicGeometry IsModel CommRingCat FunctionField IntermediateField
  NumberField Set

namespace WeierstrassCurve.Projective

open PointOver

variable {W : Projective ℤ}

/-- The solutions of the affine equation are the zeros of its polynomial in two variables. -/
theorem equation_iff_aeval {K Ω : Type} [Field K] [CommRing Ω] [Algebra K Ω] {x y : Ω} :
    (W⁄Ω).toAffine.Equation x y ↔
      (Polynomial.Bivariate.equivMvPolynomial K (W⁄K).toAffine.polynomial).aeval ![x, y] = 0 := by
  simp [Affine.equation_iff', Affine.polynomial, add_assoc, add_mul]

section Generic

open MvPolynomial

variable {K E : Type} [Field K] [Field E] [Algebra K E] {x y : E}
  (equation : (W⁄E).toAffine.Equation x y) (hx : Transcendental K x)
include equation hx

variable {H : MvPolynomial (Fin 3) K} {e : ℕ} (hH : H.IsHomogeneous e)
  (zero : aeval ![x, y, 1] H = 0)

include hH zero in
/-- Let `(x, y)` solve the affine equation of `W`, with `x` transcendental over `K`. A homogeneous
polynomial `H` over `K` that vanishes at `(x, y, 1)` vanishes at each solution `s` of the projective
equation over a `K`-algebra whose last coordinate is a unit. -/
theorem aeval_eq_zero_of_equation_of_isUnit {A : Type} [CommRing A] [Algebra K A] {s : Fin 3 → A}
    (hs : (W⁄A).Equation s) (unit : IsUnit (s 2)) : aeval s H = 0 := by
  -- Write `s = u (a, b, 1)`. The affine equation is irreducible, so `(x, y)` specializes to
  -- `(a, b)`.
  obtain ⟨u, a, b, rfl⟩ : ∃ (u : Aˣ) (a b : A), s = u.1 • ![a, b, 1] :=
    ⟨unit.unit, unit.unit⁻¹.1 * s 0, unit.unit⁻¹.1 * s 1, by simp [← mul_assoc, fin3_def]⟩
  rw [equation_smul _ u.isUnit, equation_some, equation_iff_aeval (K := K)] at hs
  have minimal : Curve.IsIrreducibleEquation _ x y :=
    ⟨Affine.irreducible_polynomial.map _, hx, equation_iff_aeval.1 equation⟩
  have special : SpecializesOver K ![x, y, 1] ![a, b, 1] := by
    convert (minimal.specializesOver_of_aeval_eq_zero hs).aeval ![X 0, X 1, 1] using 1 <;>
      simp [← List.ofFn_inj]
  rw [hH.aeval_smul_eq_pow_mul, special H zero, mul_zero]

include hH zero in
/-- Let `(x, y)` solve the affine equation of `W`, with `x` transcendental over `K`. Every form over
`K` that vanishes at `(x, y, 1)` is a multiple of the cubic form of the curve. -/
theorem polynomial_dvd_of_isHomogeneous : (W⁄K).polynomial ∣ H := by
  -- The form is zero in the ring `A` of the cone over the curve with `Z` inverted. So the cubic
  -- divides some `Z ^ n H`.
  let q := Ideal.Quotient.mkₐ K (.span {(W⁄K).polynomial})
  let A := Localization.Away (q (X 2))
  let t := (IsScalarTower.toAlgHom K _ A).comp q
  have root : t (W⁄K).polynomial = 0 := by
    rw [AlgHom.comp_apply, show q _ = 0 from Ideal.Quotient.mk_singleton_self _, map_zero]
  have vanishes : t H = 0 := aeval_unique t ▸ aeval_eq_zero_of_equation_of_isUnit equation hx hH
    zero (by simpa [polynomial, equation_iff] using root)
    (IsLocalization.Away.algebraMap_isUnit (q (X 2)))
  obtain ⟨n, cleared⟩ : ∃ n : ℕ, (W⁄K).polynomial ∣ X 2 ^ n * H := by
    simpa [q, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] using
      IsLocalization.Away.exists_of_eq (S := A) (q (X 2)) (vanishes.trans (map_zero _).symm)
  -- The variable `Z` is prime and does not divide the cubic, which is not zero at `(1, 0, 0)`.
  have coprime : IsRelPrime (X 2) (W⁄K).polynomial := prime_X.irreducible.isRelPrime_iff_not_dvd.2
    fun dvd ↦ by simpa [eval_polynomial] using map_dvd (eval ![1, 0, 0]) dvd
  exact coprime.pow_left.symm.dvd_of_dvd_mul_left cleared

include hH zero in
/-- Let `(x, y)` solve the affine equation of `W`, with `x` transcendental over `K`. Every form over
`K` that vanishes at `(x, y, 1)` vanishes at each solution `s` of the projective equation. -/
theorem aeval_eq_zero_of_equation {A : Type} [CommRing A] [Algebra K A] {s : Fin 3 → A}
    (hs : (W⁄A).Equation s) : aeval s H = 0 := by
  have root : aeval s (W⁄K).polynomial = 0 := by simpa [polynomial, equation_iff] using hs
  simpa [root] using map_dvd (aeval s) (polynomial_dvd_of_isHomogeneous equation hx hH zero)

/-- A solution `(x, y)` with `x` transcendental over `K` is a generic point: `(x : y : 1)`
specializes over `K` to every point `s` of the projective curve over every extension of `K`. Both
points are scaled so that their `j`-th coordinate is `1`. -/
theorem specializesOver_of_transcendental {Ω : Type} [Field Ω] [Algebra K Ω] {s : Fin 3 → Ω}
    (hs : (W⁄Ω).Equation s) {j} (one : s j = 1) :
    SpecializesOver K (![x, y, 1] · / ![x, y, 1] j) s := by
  simpa [one] using SpecializesOver.div_of_forall_isHomogeneous
    (fun _ _ hH zero ↦ aeval_eq_zero_of_equation equation hx hH zero hs) (ne_zero_of_eq_one one)

/-- If `x` is transcendental, then `y` is not zero, since the form `Y` is not zero at the origin. -/
theorem ne_zero_of_transcendental : y ≠ 0 := fun zero ↦ by
  simpa using aeval_eq_zero_of_equation equation hx (isHomogeneous_X K 1) (by simpa)
    (W⁄K).equation_zero

end Generic

variable (W) in
open Polynomial Curve in
/-- The curve has a function field `E` over a field `K` of characteristic zero. It is generated by a
solution `(x, y)`, has the transcendence basis `x`, and `K` is algebraically closed in it. -/
theorem exists_functionField (K : Type) [Field K] [CharZero K] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (x y : E), IsIntegrallyClosedIn K E ∧
      IsTranscendenceBasis K (fun _ : Unit ↦ x) ∧ K⟮x, y⟯ = ⊤ ∧ (W⁄E).toAffine.Equation x y := by
  -- The affine equation is irreducible over all fields.
  obtain ⟨E, _, _, x, y, plane⟩ := exists_isPlaneModel_of_irreducible
    ((W⁄K).toAffine.irreducible_polynomial.map (Bivariate.equivMvPolynomial K))
    (by simp [Bivariate.degreeOf_one_equivMvPolynomial])
  have := plane.isFunctionField
  have constants : IsIntegrallyClosedIn K E := plane.isIntegrallyClosedIn_of_irreducible_map <| by
    rw [← Bivariate.equivMvPolynomial_map, ← Affine.map_polynomial]
    exact Affine.irreducible_polynomial.map _
  exact ⟨E, _, _, x, y, constants,
    plane.transcendental.isTranscendenceBasis _ (IsFunctionField.trdeg_eq K E),
    plane.adjoin_eq_top, equation_iff_aeval.2 plane.aeval_eq_zero⟩

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {F I : Type} [Field F] [Algebra K F]

section Closure

/-! ### The Zariski closure `X` of independent generic points `ρ` of the curve

The points `ρ i` are the images of one solution `(x, y)`, with `x` transcendental, under embeddings
`e i` whose images are algebraically independent (`free`). -/

variable {E : Type} [Field E] [Algebra K E] {x y : E} (e : I → E →ₐ[K] F)
  (hΔ : W.Δ ≠ 0) (equation : (W⁄E).toAffine.Equation x y) (hx : Transcendental K x)
  {R : Type} [CommRing R]

local notation "ρ" => (e · ∘ ![x, y, 1])

include equation hx in
/-- All coordinates of the generic points are nonzero. -/
theorem comp_ne_zero (i k) : ρ i k ≠ 0 := by
  fin_cases k <;> simp [hx.ne_zero, ne_zero_of_transcendental equation hx]

/-- The `i`-th component of a point `φ` over `R` of the standard affine chart `J` of `X`, a point
of the curve over `R`. Its coordinates are the values at `φ` of the coordinate functions: those of
`ρ i` divided by the one with the index `J i`. -/
noncomputable def chartPoint {J : I → Fin 3} (φ : multiprojectiveChart K ρ J →+* R) (i : I) :
    W.PointOver R := by
  let A := multiprojectiveChart K ρ J
  have ne := comp_ne_zero e equation hx
  have unit : IsUnit (W.Δ : A) := by
    simpa only [map_intCast] using (Int.cast_ne_zero.2 hΔ).isUnit.map (algebraMap K A)
  have ρ_eq : ρ i (J i) • A.val ∘ ratio K ρ J i = ρ i := funext fun _ ↦ mul_div_cancel₀ _ (ne i _)
  have solution : (W⁄A).Equation (ratio K ρ J i) := by
    rw [← baseChange_equation _ (f := A.val) Subtype.val_injective,
      ← equation_smul _ (ne i (J i)).isUnit, ρ_eq]
    exact ((equation_some ..).2 equation).baseChange (e i)
  exact ⟨φ ∘ ratio K ρ J i, fun _ _ r ↦
    solution.nonsingular_comp unit (i := J i) (by simp [ratio_self ne]) (r.comp φ)⟩

local notation "ξ" => chartPoint e hΔ equation hx

variable {e} {X : Over (Spec (.of K))} [IsProper X.hom] {η : Spec (.of F) ⟶ X.left}
  {h : IsModel X.hom η} {U : _ → X.left.Opens}
  (isChart : ∀ J, h.IsAffineChart (U J) (multiprojectiveChart K (e · ∘ ![x, y, 1]) J))
  {Ω : Type} [Field Ω] {j : Spec (.of Ω) ⟶ Spec (.of K)}

/-- The inclusion `X(Ω) ⊆ W(Ω) ^ I`. A point goes to its components, computed in any standard affine
chart that contains it. They determine the point, as they give its coordinates up to scalars. -/
noncomputable def components : (Over.mk j ⟶ X) ↪ I → (W⁄Ω).Point :=
  have chart (l : Over.mk j ⟶ X) := exists_eq_comp_fromSpec isChart l.left
  ⟨fun l i ↦ (ξ (chart l).choose_spec.choose i).toPoint (.id Ω), fun l l' same ↦
    Over.OverMorphism.ext <| (eq_iff_proportional isChart (comp_ne_zero e equation hx)
      (chart l).choose_spec.choose_spec (chart l').choose_spec.choose_spec (by simp)).2
        fun i ↦ Units.mk_eq_mk_iff.1 congr(($same i).point)⟩

local notation "c" => components hΔ equation hx isChart

/-- The components of a point of `X` can be computed in any standard affine chart that contains
it: if `l` is the image under `r` of a point `φ` of a chart, its components are the images of those
of `φ`. -/
theorem components_eq {l : Over.mk j ⟶ X} {J} (φ : multiprojectiveChart K ρ J →+* R)
    (r : R →+* Ω) (hl : l.left = Spec.map (ofHom (r.comp φ)) ≫ (isChart J).fromSpec) (i) :
    c l i = (ξ φ i).toPoint r :=
  Point.ext <| Units.mk_eq_mk_iff.2 <| (eq_iff_proportional isChart (comp_ne_zero e equation hx)
    (exists_eq_comp_fromSpec ..).choose_spec.choose_spec hl rfl).1 rfl i

variable [IsIntegrallyClosedIn K E] [Finite I] (free : IsFreeFamily K e)
include free

/-- Let `p` be a tuple of points of `W` over a domain `R` such that the coordinate `J i` of `p i` is
`1`. Then `p` is the tuple of components of a point `ψ` over `R` of the standard chart `J`. -/
theorem exists_algHom_chart [IsDomain R] [Algebra K R] (p : I → W.PointOver R)
    {J} (one : ∀ i, (p i).1 (J i) = 1) :
    ∃ ψ : multiprojectiveChart K ρ J →ₐ[K] R, ∀ i, ξ ψ.toRingHom i = p i := by
  -- In the field of fractions each point is a specialisation of the generic point, and free copies
  -- specialise jointly.
  let f := IsScalarTower.toAlgHom K R (FractionRing R)
  have joint : SpecializesOver K (fun (i, k) ↦ ρ i k / ρ i (J i))
      (f ∘ fun (i, k) ↦ (p i).1 k) := by
    simpa [Function.uncurry_def] using! free.specializesOver fun i ↦
      specializesOver_of_transcendental equation hx ((p i).2 f.toRingHom).1 (j := J i)
        (by simp [one])
  obtain ⟨ψ, hψ⟩ := (joint.trans (.of_injective _ f (IsFractionRing.injective ..))).exists_algHom
  exact ⟨ψ, fun i ↦ Subtype.ext (funext fun k ↦ hψ (i, k))⟩

variable [W.IsCharNeTwoNF]

/-- Points of `X` over a local domain `R` can be subtracted. For `l` and `l'` in `X(R)` there is `s`
in `X(R)` such that, after any map from `R` to a field, `s = l - l'` as tuples of points of the
curve (`components`). -/
theorem exists_components_eq_sub {R : CommRingCat} [IsDomain R] [IsLocalRing R] {i : Spec R ⟶ _}
    (l l' : Over.mk i ⟶ X) :
    ∃ s, ∀ {Ω : Type} [Field Ω] {j : Spec (.of Ω) ⟶ _} (u : Over.mk j ⟶ Over.mk i),
      c (u ≫ s) = c (u ≫ l) - c (u ≫ l') := by
  -- The points are points `φ`, `φ'` of charts. The tuple `s` of the differences of their components
  -- comes from a point `ψ` of a third chart.
  obtain ⟨f, rfl⟩ := Spec.map_surjective i
  let := f.hom.toAlgebra
  obtain ⟨J, φ, hl⟩ := exists_eq_comp_fromSpec (R := R) isChart l.left
  obtain ⟨J', φ', hl'⟩ := exists_eq_comp_fromSpec (R := R) isChart l'.left
  choose s J'' one difference using fun i ↦ (ξ φ i).exists_toPoint_eq_sub (ξ φ' i)
  obtain ⟨ψ, components_ψ⟩ := exists_algHom_chart hΔ equation hx free s one
  let d : Over.mk (Spec.map f) ⟶ X := Over.homMk _ ((isChart J'').toAffineChart.point_comp ψ)
  refine ⟨d, fun u ↦ funext fun i ↦ ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, Spec.map r = u.left := Spec.map_surjective u.left
  calc c (u ≫ d) i = (ξ ψ.toRingHom i).toPoint r.hom :=
        components_eq (hl := by simp [d, hr, Curve.AffineChart.point]) ..
    _ = (ξ φ i).toPoint r.hom - (ξ φ' i).toPoint r.hom := by rw [components_ψ, difference]
    _ = c (u ≫ l) i - c (u ≫ l') i := by
      rw [components_eq (φ := φ), components_eq (φ := φ')] <;> simp [hr, hl, hl']

include hΔ equation hx isChart in
/-- If the closure `X` of the generic points is geometrically integral, it has a group law, and this
abelian variety has good reduction at the primes that do not divide the discriminant. -/
theorem exists_groupLaw_hasGoodReductionAt [GeometricallyIntegral X.hom] :
    ∃ group, ∀ w,
    (W.Δ : 𝓞 K) ∉ w.asIdeal → (⟨X, group, ‹_›, ‹_›⟩ : AbelianVariety K).HasGoodReductionAt w := by
  -- The closure has a rational point `origin`, with all components `O = (0 : 1 : 0)`. It lies in
  -- the chart where the middle coordinates are `1`.
  let O : W.PointOver K := ⟨![0, 1, 0], by simp [comp_fin3, nonsingular_zero]⟩
  obtain ⟨ψ, -⟩ : ∃ ψ : multiprojectiveChart K ρ 1 →ₐ[K] K, ∀ i, ξ ψ.toRingHom i = O :=
    exists_algHom_chart hΔ equation hx free (fun _ ↦ O) fun _ ↦ rfl
  let chart := (isChart 1).toAffineChart
  let origin : Over.mk (𝟙 (Spec (.of K))) ⟶ X :=
    Over.homMk (chart.point ψ) ((chart.point_comp ψ).trans (Spec.map_id _))
  -- Points can be subtracted, so there is a group law for which the map `f` to the components is
  -- additive.
  obtain ⟨group, add⟩ :=
    exists_grpObj_map_mul_eq_add (exists_components_eq_sub hΔ equation hx isChart free) origin
  let A : AbelianVariety K := ⟨X, group, ‹_›, ‹_›⟩
  let f : A.geometricPoints →+ _ := .mk' (c ·.toMul) fun P Q ↦ add P.toMul Q.toMul
  -- Good reduction at `w` says that an element `σ` of inertia fixes each point `P` killed by an
  -- integer `n` prime to `w`.
  refine ⟨group, fun w good σ fixes inertia n P (hn : (n : 𝓞 K) ∉ w.asIdeal)
    (torsion : n • P = 0) ↦ show A.galoisAct σ fixes P = P from ?_⟩
  set Q := A.galoisAct σ fixes P
  -- The components of `Q` are conjugate to those of `P`, and differ from them by torsion points.
  obtain ⟨J, φ, hP⟩ := exists_eq_comp_fromSpec isChart P.toMul.left
  have hQ : Q.toMul.left = Spec.map (ofHom (σ.toRingHom.comp φ)) ≫ (isChart J).fromSpec := by
    simpa using! _ ≫= hP
  have killed : n • (f Q - f P) = 0 := by simp [Q, smul_sub, ← map_nsmul, torsion]
  -- On the curve, inertia fixes a point that it moves by such a torsion point.
  refine (c).injective (funext fun i ↦ ?_)
  have value : c P.toMul i = (ξ φ i).toPoint (.id _) := components_eq (r := .id _) (hl := hP) ..
  have conjugate : c Q.toMul i = (ξ φ i).toPoint σ.toRingHom := components_eq (hl := hQ) ..
  exact (ξ φ i).eq_of_isInertiaAt good inertia hn value conjugate (congrFun killed i)

end Closure

variable (K) in
/-- If the discriminant of `W` is not zero, the power `W ^ g` is an abelian variety with good
reduction at the primes that do not divide the discriminant. It is described by its function field,
which is generated by `g` solutions `(x i, y i)` of the equation of `W` whose `x i` form a
transcendence basis. -/
theorem exists_abelianVariety [W.IsCharNeTwoNF] (hΔ : W.Δ ≠ 0) (g : ℕ) :
    ∃ (A : AbelianVariety K) (x y : Fin g → A.functionField),
    IsTranscendenceBasis K x ∧ (∀ i, (W⁄A.functionField).toAffine.Equation (x i) (y i)) ∧
      adjoin K (range x ∪ range y) = ⊤ ∧ ∀ w, (W.Δ : 𝓞 K) ∉ w.asIdeal →
        A.HasGoodReductionAt w := by
  -- Take the closure `X` of `g` free copies `ρ` of the generic solution, which generate a regular
  -- field `F`. It has a group law.
  obtain ⟨E, _, _, x, y, _, basis, top, equation⟩ := W.exists_functionField K
  have hx : Transcendental K x := basis.1.transcendental ()
  obtain ⟨F, _, _, e, power⟩ := exists_isFibrePower (Fin g) (.of_adjoin_eq_top (toFinite _) top)
  let ρ (i) := e i ∘ ![x, y, 1]
  obtain ⟨X, η, h, U, proper, isChart⟩ :=
    exists_isAffineChart_multiprojectiveChart K (comp_ne_zero e equation hx)
  have regular : IsIntegrallyClosedIn K F := power.isIntegrallyClosedIn
  have integral : GeometricallyIntegral X.hom := h.geometricallyIntegral
  obtain ⟨group, good⟩ :=
    exists_groupLaw_hasGoodReductionAt hΔ equation hx isChart power.isFreeFamily
  -- The affine chart contains generators of `F`, so `F` is the function field `L` of `X`.
  have generates : adjoin K (range (e · x) ∪ range (e · y)) = ⊤ :=
    eq_top_mono (adjoin.mono _ _ _ (range_subset_iff.2 fun (i, k) ↦ by fin_cases k <;> simp))
      (power.adjoin_range_eq_top (y := ![x, y]) (by simpa [pair_comm y]))
  have mem (k i) : ρ i k ∈ multiprojectiveChart K ρ 2 := by
    simpa [ratio, ρ] using (ratio K ρ 2 i k).2
  have fractions : IsFractionRing (multiprojectiveChart K ρ 2) F :=
    Subalgebra.isFractionRing_of_adjoin_eq_top generates
    (union_subset (range_subset_iff.2 (mem 0)) (range_subset_iff.2 (mem 1)))
  let L := X.left.functionField
  let : Algebra K L := (Scheme.constants X.hom).toAlgebra
  obtain ⟨j : F ≃ₐ[K] L⟩ := (isChart 2).nonempty_algEquiv_functionField rfl
  -- Carry the solutions over to `L`.
  have independent : IsTranscendenceBasis K (e · x) :=
    (power.isTranscendenceBasis basis).comp_equiv (Equiv.prodUnique ..).symm
  have solution (i) : (W⁄L).toAffine.Equation (j (e i x)) (j (e i y)) :=
    equation.baseChange (j.toAlgHom.comp (e i))
  have generate : adjoin K (range (j ∘ (e · x)) ∪ range (j ∘ (e · y))) = ⊤ := by
    simpa [range_comp, adjoin_map, image_union, ← AlgHom.fieldRange_eq_map] using
      congrArg (IntermediateField.map j.toAlgHom) generates
  exact ⟨⟨X, group, proper, integral⟩, _, _, j.isTranscendenceBasis independent,
    solution, generate, good⟩

end WeierstrassCurve.Projective
