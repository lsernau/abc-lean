import Lib.Curve.PlaneModel.Basic
import Lib.Curve.Scheme.Dictionary
import Lib.Height.Northcott
import Lib.Height.Roots
import New.Corollaries.Mordell.PlaneCurve
import New.GeneralType.UniformBounds.Curve

/-!
# From function fields to curves

The bounds for curves are proved for function fields and their places; `Theorems.Mordell`,
`Theorems.Siegel` and `Theorems.Shafarevich` state them for smooth proper curves as schemes.
Rational points give places of degree one, the points at which a function is not regular are its
poles, and a plane model determines the curve. With Northcott's theorem there are finitely many
equations of bounded degree and height.
-/

open NumberField IsDedekindDomain MvPolynomial CategoryTheory Module Real Curve
open AlgebraicGeometry.Scheme (localRing)

namespace Theorems.Bridge

variable {F : Type} [Field F]

/-- A curve has at most as many rational points as its function field has places of degree one. -/
theorem card_point_le_encard (C : SmoothCurve F) :
    ENat.card C.Point ≤ {P : Place F C.field | P.deg = 1}.encard :=
  ENat.card_le_card_of_injective (f := fun x ↦ ⟨x.place, x.deg_place⟩)
    fun x _ eq ↦ x.place_injective (congrArg Subtype.val eq)

/-- A curve of genus `g ≥ 2` over a number field of degree `d` has at most `ack 11 (g + d + 1)`
rational points. -/
theorem card_point_le [NumberField F] (C : SmoothCurve F) (hg : 2 ≤ C.genus) :
    ENat.card C.Point ≤ ack 11 (C.genus + finrank ℚ F + 1) := by
  rw [C.genus_eq_genus_field] at hg ⊢
  exact (card_point_le_encard C).trans (uniform_mordell hg)

/-- The points of a curve at which `x` or `y` is not regular are as many as the places at which `x`
or `y` has a pole. -/
theorem encard_setOf_notMem_localRing (C : SmoothCurve F) (x y : C.field) :
    {P : C.X | x ∉ localRing P ∨ y ∉ localRing P}.encard =
      {v : Place F C.field | 1 < v.1 x ∨ 1 < v.1 y}.encard := by
  -- All functions are regular at the generic point, and the other points belong to places.
  rw [← C.point_injective.encard_image]
  congr 1
  ext P
  obtain rfl | ⟨v, rfl⟩ := C.eq_genericPoint_or_exists_point_eq P
  · refine iff_of_false (by simp [AlgebraicGeometry.localRing_genericPoint]) ?_
    rintro ⟨v, pole, eq⟩
    have regular (f : C.field) : v.1 f ≤ 1 :=
      C.mem_localRing_point.1 (by simp [eq, AlgebraicGeometry.localRing_genericPoint])
    exact pole.elim (regular x).not_gt (regular y).not_gt
  · simp only [C.point_injective.mem_set_image, Set.mem_ofPred_eq, C.mem_localRing_point, not_le]

/-- Two curves with the same plane model are isomorphic. -/
theorem exists_iso_of_isPlaneModel {C C' : SmoothCurve F} {G : MvPolynomial (Fin 2) F}
    {x y : C.field} {x' y' : C'.field} (model : IsPlaneModel G x y)
    (model' : IsPlaneModel G x' y') : ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom := by
  -- An embedding of function fields takes generators to generators, so it is an isomorphism.
  obtain ⟨ι, rfl, rfl⟩ := model'.exists_algHom model.toIsIrreducibleEquation
  have surjective : Function.Surjective ι := by
    rw [← AlgHom.fieldRange_eq_top, eq_top_iff, ← model.adjoin_eq_top,
      IntermediateField.adjoin_le_iff]
    exact Set.pair_subset ⟨x', rfl⟩ ⟨y', rfl⟩
  obtain ⟨f, _, f_hom, -⟩ :=
    C.exists_isIso_of_algEquiv (.ofBijective ι ⟨ι.injective, surjective⟩)
  exact ⟨asIso f, f_hom⟩

/-- The height of a coefficient is at most the sum of the heights of all coefficients. -/
theorem le_coeffHeight [NumberField F] {σ : Type} (G : MvPolynomial σ F) (e : σ →₀ ℕ) :
    absLogHeight₁ (G.coeff e) ≤ G.coeffHeight :=
  G.coeff.single_eval_le_sum absLogHeight₁_zero absLogHeight₁_nonneg e

variable (F) in
/-- A number field has finitely many polynomials of bounded degree with coefficients of bounded
height. -/
theorem finite_setOf_totalDegree_le_and_coeffHeight_le [NumberField F] (σ : Type) [Finite σ]
    (n : ℕ) (B : ℝ) : {G : MvPolynomial σ F | G.totalDegree ≤ n ∧ G.coeffHeight ≤ B}.Finite := by
  -- Such a polynomial is determined by its finitely many coefficients in degree at most `n`.
  have := (Finsupp.finite_of_degree_le (σ := σ) n).to_subtype
  refine .of_finite_image (f := fun G (e : {e : σ →₀ ℕ | e.degree ≤ n}) ↦ G.coeff e)
    ((Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le F B).subset ?_) ?_
  · rintro _ ⟨G, ⟨-, height_le⟩, rfl⟩ e
    exact (le_coeffHeight G _).trans height_le
  · rintro G ⟨hG, -⟩ G' ⟨hG', -⟩ eq
    ext e
    obtain le | lt := le_or_gt e.degree n
    · exact congrFun eq ⟨e, le⟩
    · rw [coeff_eq_zero_of_totalDegree_lt (hG.trans_lt lt),
        coeff_eq_zero_of_totalDegree_lt (hG'.trans_lt lt)]

variable (F) in
/-- Up to isomorphism, finitely many curves over a number field have a plane model of bounded degree
and height. -/
theorem exists_finite_of_isPlaneModel [NumberField F] (n : ℕ) (B : ℝ) :
    ∃ T : Set (SmoothCurve F), T.Finite ∧ ∀ C : SmoothCurve F,
      (∃ (G : MvPolynomial (Fin 2) F) (x y : C.field), IsPlaneModel G x y ∧
        G.totalDegree ≤ n ∧ G.coeffHeight ≤ B) →
      ∃ C' ∈ T, ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom := by
  -- Choose one curve for each of the finitely many equations that occur.
  let occurs := {G : MvPolynomial (Fin 2) F | (G.totalDegree ≤ n ∧ G.coeffHeight ≤ B) ∧
    ∃ (C : SmoothCurve F) (x y : C.field), IsPlaneModel G x y}
  have : Finite occurs :=
    (finite_setOf_totalDegree_le_and_coeffHeight_le F _ n B).subset fun _ ↦ And.left
  choose curve x' y' model' using fun G : occurs ↦ G.2.2
  refine ⟨Set.range curve, Set.finite_range _, ?_⟩
  rintro C ⟨G, x, y, model, small⟩
  let G' : occurs := ⟨G, small, C, x, y, model⟩
  exact ⟨curve G', ⟨G', rfl⟩, exists_iso_of_isPlaneModel model (model' G')⟩

/-- A curve with many rational points has a plane model of small degree and height. -/
theorem exists_isPlaneModel_of_lt_card [NumberField F] (C : SmoothCurve F) (two_le : 2 ≤ C.genus)
    (many : ack 9 (C.genus + 1) < ENat.card C.Point) :
    ∃ (G : MvPolynomial (Fin 2) F) (x y : C.field), IsPlaneModel G x y ∧
      G.totalDegree ≤ ack 9 (C.genus + 1) ∧
      G.coeffHeight ≤ ack 9 (C.genus + 1) * degreeDiscrError F (ack 9 (C.genus + 1)) := by
  rw [C.genus_eq_genus_field] at two_le many ⊢
  grw [card_point_le_encard] at many
  exact exists_isPlaneModel_coeffHeight_le two_le many

/-! ### Heights of points on a plane model -/

variable {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k] [IsAlgClosure K k]
  {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field} {δ : ℕ} {H : ℝ} {P : Fin 2 → K}

/-- The effective Mordell bound, for a plane model of a curve over an algebraic closure. -/
theorem absLogHeight₁_le_of_two_le_genus (model : IsPlaneModel (G.map (algebraMap K k)) x y)
    (two_le : 2 ≤ C.genus) (degree_le : G.totalDegree ≤ δ)
    (height_le : ∀ m, absLogHeight₁ (G.coeff m) ≤ H) (on_curve : eval P G = 0) (j : Fin 2) :
    absLogHeight₁ (P j) ≤ (15 * δ) ^ (2 * 10 ^ 8) * (H + log (rootDiscr K)) +
      (15 * δ * (1 + log (finrank ℚ K))) ^ 10 ^ 15 := by
  have := IsAlgClosure.isAlgClosed K (K := k)
  have := charZero_of_injective_algebraMap (algebraMap K k).injective
  have := Algebra.IsAlgebraic.trans ℚ K k
  exact PlaneModel.absLogHeight₁_le_of_two_le_genus model degree_le height_le
    (two_le.trans_eq C.genus_eq_genus_field) on_curve j

/-- The effective Siegel bound, for a plane model of a curve over an algebraic closure. -/
theorem absLogHeight₁_le_of_points_at_infinity (model : IsPlaneModel (G.map (algebraMap K k)) x y)
    (two_lt : 2 < 2 * C.genus + {Q : C.X | x ∉ localRing Q ∨ y ∉ localRing Q}.encard)
    (degree_le : G.totalDegree ≤ δ)
    (height_le : ∀ m, absLogHeight₁ (G.coeff m) ≤ H) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) (integral : ∀ j, P j ∈ S.integer K) (on_curve : eval P G = 0) (j : Fin 2) :
    absLogHeight₁ (P j) ≤
      (225 * δ ^ 3) ^ (2 * 10 ^ 8) * (H + truncatedCount S + log (rootDiscr K)) +
        (225 * δ ^ 3 * (1 + log (finrank ℚ K))) ^ 10 ^ 15 := by
  have := IsAlgClosure.isAlgClosed K (K := k)
  have := charZero_of_injective_algebraMap (algebraMap K k).injective
  have := Algebra.IsAlgebraic.trans ℚ K k
  -- The functions `x` and `y` have finitely many poles.
  classical
  have finite : {v : Place k C.field | 1 < v.1 x ∨ 1 < v.1 y}.Finite :=
    ((poles k x).support ∪ (poles k y).support).finite_toSet.subset fun v ↦ by
      simp [poles_apply, v.one_lt_valuation_iff]
  obtain ⟨n, at_infinity⟩ := finite.exists_encard_eq_coe
  rw [encard_setOf_notMem_localRing, at_infinity, C.genus_eq_genus_field] at two_lt
  exact PlaneModel.absLogHeight₁_le_of_places_at_infinity model degree_le height_le at_infinity
    (mod_cast two_lt) hS on_curve (fun v hv j ↦ integral j v hv) j

end Theorems.Bridge
