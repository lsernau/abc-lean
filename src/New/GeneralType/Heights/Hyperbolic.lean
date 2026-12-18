import New.GeneralType.Heights.General
import New.GeneralType.Heights.IntegralPoints
import New.GeneralType.Hyperbolic.Theorem
import Lib.Complex.Holomorphic.Kobayashi

/-!
# Heights on hyperbolic varieties

This file bounds the heights of algebraic points on varieties whose complex points are hyperbolic,
by joining the height bound of `Heights.General` to the theorem that hyperbolic implies big
(`isOfLogGeneralType_of_hyperbolicModulo`). A set is hyperbolic modulo `W` (`IsHyperbolicModulo`) if
two projectively distinct points that are joined by arbitrarily short chains of holomorphic discs
lie in `W`. A projective variety without entire curves is hyperbolic (Brody).

Let the variety and its boundary be cut out by forms of size `g` over a number field `k ⊆ ℂ`, and
let `y` be a point off the boundary over a number field `F ⊇ k`. Let the variety, less its boundary,
be hyperbolic modulo a hypersurface `h = 0` over `k`, of any size, that misses `y`. Then the height
of `y` relative to `F` is at most `G g * ∑ log N v + G (g + [F : ℚ]) * (1 + log |D_F|)`, summed over
the primes `v` at which `y` meets the boundary (`relativeHeightLE_of_hyperbolicModulo`). The point
`y` lies on a small subvariety `Z`, and the bound holds if `Z` is of logarithmic general type
(`exists_subvariety_relativeHeightLE_of_isOfLogGeneralType`). Now `h` is not identically zero on
`Z`, as it is not zero at `y`, so hyperbolicity makes `Z` of logarithmic general type. In the same
way a projective variety without entire curves has finitely many points over `F`
(`finite_of_isBrodyHyperbolic`). Used in `Heights.Algorithm` and `Theorems.LangVojta`.
-/

namespace FunctionField

open MvPolynomial NumberField IsDedekindDomain Module Set Size SeveralVariables

variable {k F ρ : Type} [Field k] [NumberField k] [Algebra k ℂ] [Field F] [NumberField F]
  [Algebra k F] {N : ℕ} {E : Set (MvPolynomial (Fin N) k)}

/-! ### Finiteness -/

/-- **Lang's conjecture for hyperbolic varieties.** A projective variety over a number field `k ⊆ ℂ`
whose complex points contain no nonconstant entire curve has finitely many points over every number
field `F ⊇ k`. -/
theorem finite_of_isBrodyHyperbolic (homogeneous : ∀ P ∈ E, ∃ a, P.IsHomogeneous a)
    (no_curve : IsBrodyHyperbolic {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0}) :
    {y : Projectivization F (Fin N → F) | ∀ P ∈ E, aeval y.rep P = 0}.Finite := by
  -- It suffices to treat the zeros of the ideal `I o` of each chart `y o = 1` of the variety.
  let I (o) := Ideal.span (insert (X o - 1) E)
  suffices finite : ∀ o, (zeroLocus F (I o)).Finite by
    refine (finite_iUnion fun o ↦ (finite o).setOf_rep_div_mem o).subset fun x hx ↦ ?_
    obtain ⟨o, ho : x.rep o ≠ 0⟩ := Function.ne_iff.1 x.rep_ne_zero
    have zero (P) (hP : P ∈ E) : aeval (x.rep · / x.rep o) P = 0 := by
      rw [(homogeneous P hP).choose_spec.aeval_div, hx P hP, zero_div]
    exact mem_iUnion.2 ⟨o, ho, by simpa [I, zeroLocus_span, ho] using zero⟩
  -- By Noetherian induction it suffices that each subvariety `Z`, with the generic point `x`, has
  -- finitely many points off some hypersurface.
  refine fun o ↦ Ideal.finite_zeroLocus_of_forall_isPrime fun 𝔭 _ le ↦ ?_
  obtain ⟨K, _, _, x, top, rfl⟩ := 𝔭.exists_ker_aeval_eq
  obtain ⟨one, keeps⟩ : x o = 1 ∧ ∀ P ∈ E, aeval x P = 0 := by
    simpa [I, Ideal.span_le, subset_def, sub_eq_zero] using le
  -- The variety is hyperbolic (Brody) and contains the complex points of `Z`, so `Z` is of general
  -- type. The form `1` gives the empty boundary and the empty hypersurface.
  have hyperbolic : IsHyperbolicModulo {Y : Fin N → ℂ | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0} ∅ :=
    no_curve.isHyperbolicModulo homogeneous (by simp)
  have on_variety {Y : Fin N → ℂ} (point : IsProjectiveSpecialization k x Y) :
      Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0 :=
    ⟨point.1, fun P hP ↦ point.2 P _ (homogeneous P hP).choose_spec (keeps P hP)⟩
  have big : IsOfLogGeneralType k K
      (commonZeroValuations x (fun _ : Unit ↦ (1 : MvPolynomial _ k)) 0) :=
    isOfLogGeneralType_of_hyperbolicModulo top one (fun _ ↦ isHomogeneous_one _ k) (by simp)
      (fun _ hY ↦ on_variety hY.1) ⟨1, by simp⟩ hyperbolic
  -- The boundary `1 = 0` is empty, so off some hypersurface `P = 0` there are finitely many points.
  obtain ⟨P, ne, finite⟩ := exists_finite_of_isOfLogGeneralType top big
  exact ⟨P, ne, (finite F ∅).subset fun y ⟨on, off⟩ ↦
    ⟨on, off, by simp [HasPolesAlong, commonZeroValuations]⟩⟩

/-! ### The height bounds

The polynomials of size `g` over algebraic numbers of size `g` form the set `smallPolys g`. The
letter `h` denotes a form, not a height, and `G` is any function with `ack 8 (g + 1) ≤ G g`. -/

variable {g a : ℕ} {G : ℕ → ℕ} (hG : ∀ g, ack 8 (g + 1) ≤ G g) (le : N ≤ g + 1)
  (hE : ∀ P ∈ E, (∃ a, P.IsHomogeneous a) ∧ P ∈ smallPolys g (Fin N))
  {h : MvPolynomial (Fin N) k} (form : h.IsHomogeneous a)
  {y : Fin N → F} (ne : y ≠ 0) (on : ∀ P ∈ E, aeval y P = 0) (h_ne : aeval y h ≠ 0)
include hG le hE form ne on h_ne

/-- **Heights on a hyperbolic variety with boundary.** Let the forms `E` and the forms `B j` of
degrees `e j` in at most `g + 1` variables have size `g`, and let `U` be the variety `E = 0` minus
the common zeros of the `B j`. Let `U(ℂ)` be Kobayashi hyperbolic modulo a hypersurface `h = 0`
over `k`, of any size. Then a point `y ∈ U(F)` off this hypersurface has relative height at most
`G g * ∑ log N v + G (g + [F : ℚ]) * (1 + log |D_F|)`, where `v` runs over the primes at which `y`
reduces into the common zeros of the `B j`. -/
theorem relativeHeightLE_of_hyperbolicModulo [Finite ρ] {B : ρ → MvPolynomial (Fin N) k} {e : ρ → ℕ}
    (hB : ∀ j, (B j).IsHomogeneous (e j) ∧ B j ∈ smallPolys g (Fin N))
    (off : ∃ j, aeval y (B j) ≠ 0)
    (hyperbolic : IsHyperbolicModulo
      {Y | Y ≠ 0 ∧ (∀ P ∈ E, aeval Y P = 0) ∧ ∃ j, aeval Y (B j) ≠ 0} {Y | aeval Y h = 0}) :
    RelativeHeightLE G g B e y := by
  -- Pass to an affine chart `y o ≠ 0`. A form vanishes at `y / y o` if and only if it does at `y`.
  have forms (j) := (hB j).1
  obtain ⟨o, ho : y o ≠ 0⟩ := Function.ne_iff.1 ne
  have scale {a} {P : MvPolynomial (Fin N) k} (hP : P.IsHomogeneous a) :
      aeval (y · / y o) P = 0 ↔ aeval y P = 0 := by
    simp [hP.aeval_div, ho]
  replace off : ∃ j, aeval (y · / y o) (B j) ≠ 0 := off.imp fun j ↦ mt (scale (forms j)).1
  replace h_ne : aeval (y · / y o) h ≠ 0 := mt (scale form).1 h_ne
  -- The point lies on a small variety `Z`. It satisfies the bound if `Z` is of log general type.
  obtain ⟨K, _, _, Z, one : Z.x o = 1, -, spec : SpecializesOver k Z.x (y · / y o), keeps, bound⟩ :=
    exists_subvariety_relativeHeightLE_of_isOfLogGeneralType hG (by simpa) hB (div_self ho) off
  -- The forms `E` are small equations of the point, so of `Z` and of its complex points `Y`. Hence
  -- those off the boundary lie in `U(ℂ)`.
  have mem_U (Y : Fin N → ℂ) : IsProjectiveSpecialization k Z.x Y ∧ (∃ j, aeval Y (B j) ≠ 0) →
      Y ≠ 0 ∧ (∀ P ∈ E, aeval Y P = 0) ∧ ∃ j, aeval Y (B j) ≠ 0 := by
    refine fun ⟨point, off⟩ ↦ ⟨point.1, fun P mem ↦ ?_, off⟩
    obtain ⟨⟨a, homogeneous⟩, small⟩ := hE P mem
    exact point.2 _ a homogeneous (keeps _ small ((scale homogeneous).2 (on P mem)))
  -- Neither `h` nor all `B j` vanish at the point, so not on `Z`. Then `Z` is of log general type,
  -- as hyperbolic implies big.
  have big : IsOfLogGeneralType k K (commonZeroValuations Z.x B e) :=
    isOfLogGeneralType_of_hyperbolicModulo Z.adjoin_x one forms (off.imp fun j ↦ mt (spec _)) mem_U
      ⟨h, mt (spec _) h_ne, fun _ ↦ id⟩ hyperbolic
  -- So the bound holds in the chart, and for `y`.
  exact (bound big).of_div forms ho

/-- **Heights on a hyperbolic projective variety**, the case of the empty boundary `1 = 0`. Let the
variety `E = 0` be Kobayashi hyperbolic modulo a hypersurface `h = 0` over `k`, of any size. A point
over `F` off this hypersurface has height at most `G (g + [F : ℚ]) * (1 + log |D_F|)` relative to
`F`. -/
theorem logHeight_le_of_hyperbolicModulo
    (hyperbolic : IsHyperbolicModulo {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0} {Y | aeval Y h = 0}) :
    Height.logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  simpa [RelativeHeightLE, boundaryPrimeSum, commonZeroValuations] using
    relativeHeightLE_of_hyperbolicModulo hG le hE form ne on h_ne
      (fun _ : Unit ↦ ⟨isHomogeneous_one _ k, one_mem_smallPolyValues⟩) (by simp)
      (by simpa using hyperbolic)

end FunctionField
