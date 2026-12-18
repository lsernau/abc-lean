import Lib.Automorphic.FormRing.Tangent
import Lib.Derivation.Covariant
import Lib.Polynomial.Derivative.Directional
import Lib.Valuation.Inertia.Field
import Lib.Valuation.LinearAlgebra.MaxValue
import Lib.Optimal.ArithmeticQuotient.Hermitian
import New.Period.Defs
import Lib.Elimination.Specialization.Reduction
import Lib.Hermitian.IntegralModel.SmoothModel

/-!
# Equations of small height modulo a large prime

This file serves a Lefschetz principle with bounds for a Shimura variety: equations of bounded
degree and height behave modulo a large prime `p` as they do over `ℂ`. It is used to show that the
variety stays smooth modulo `p` (`GoodPrimes.Smooth`) and to find frames of its de Rham bundle there
(`Display.DeRhamPrime.Basis`).

Modular forms `θ_i` embed the variety `Γ\X` in projective space. Let `C` be the Zariski closure of
the affine cone over the image, and `Λ ⊆ ℂ` the valuation ring of a place over `p` in the field of
definition.
Call a polynomial *small* if its degree and the degrees and heights of its algebraic coefficients
are below a bound, which is far above the data of the embedding (`IsSmall`) and far below `p`.

A point in a field of the ring `Λ[θ / θ_(J 0)]` of a chart (`WronskianChart`), say a point modulo
`p`, has a *partner*: a complex vector `w` with the same small equations
(`PadicPlace.exists_complex_point_map_eq_zero_iff`). This file shows that `w` is a point of the
chart (`IsSmall.exists_chart_point_eq_of_small_equations`). For small relations over `Λ` cut out `C`
(`IsSmall.isCutOutBy`): small complex relations do, and they are defined over `Λ`
(`IsSmall.exists_smallPolys_subset`).
-/

open MvPolynomial Size
open Matrix hiding map

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s t : ℕ}

namespace CongruenceTower

variable {T : D.CongruenceTower}

variable [T.IsCanonical]

/-! ### The relations between the coordinates -/

variable {p : ℕ} [Fact p.Prime] {v : PadicPlace p}

local notation "Λ" => T.baseRing v

/-- Let `P` be a polynomial over `Λ`. At a point `(y, a)` of the cone over the
domain, `P(θ)` has the value `P(a θ(y))`. -/
theorem evalForm_aeval_coord (P : MvPolynomial T.κ Λ) (z : D.domain × ℂˣ) :
    evalForm z (aeval T.coord P) =
      eval ((z.2 : ℂ) • T.θ z.1) (map (algebraMap Λ ℂ) P) := by
  rw [eval_map, MvPolynomial.map_aeval]
  exact eval₂Hom_congr (RingHom.ext fun a ↦ evalForm_algebraMap z _)
    (funext (evalForm_coord (k := T.weight) z)) rfl

/-- For `Q` homogeneous of degree `d`, the element `Q(θ)` of the ring of forms is a form of degree
`d`. -/
theorem isHomogeneous_aeval_coord {Q : MvPolynomial T.κ Λ} {d : ℕ} (hQ : Q.IsHomogeneous d) :
    IsHomogeneous d (aeval T.coord Q) :=
  IsWeightedHomogeneous.eval₂_mem _ hQ (fun _ ↦ isHomogeneous_algebraMap _) isHomogeneous_coord

variable {J : T.WronskianChart}

/-- A polynomial over `Λ` that vanishes on the complex cone of the lowest model
vanishes on each chart. -/
theorem aeval_coordinate_eq_zero {P : MvPolynomial T.κ Λ}
    (mem : map (algebraMap Λ ℂ) P ∈ MvPolynomial.vanishingIdeal ℂ T.cone) :
    aeval (J.coordinate v) P = 0 := by
  -- The form `P(θ)` is zero, as its values are those of `P` at the points `a θ(y)` of the cone.
  have relation : aeval T.coord P = 0 := ext_evalForm fun (y, a) ↦ by
    have on_cone : (a : ℂ) • T.θ y ∈ T.cone := ⟨y, y.2, a, a.ne_zero, rfl⟩
    rw [evalForm_aeval_coord, map_zero]
    exact mem _ on_cone
  exact Subtype.ext (by simp [J.coe_aeval_coordinate, relation])

namespace IsSmall

variable (hT : T.IsSmall σ s) (large : σ (s + 10 ^ 6) < p)
include hT large

omit [T.IsCanonical] in
/-- **The equations of the model are defined over `Λ`.** Let `p > σ (s + 10 ^ 6)`. For some bound
`σ r` of the lowest model, each complex polynomial of size `σ (r + 5000)` comes from a polynomial
of size `σ s` over `Λ`. -/
theorem exists_smallPolys_subset (v : PadicPlace p) :
    ∃ r, T.baseModel.IsSmall T.weight σ r ∧ smallPolys (σ (r + 5000)) T.κ ⊆
      map (algebraMap (T.baseRing v) ℂ) '' smallPolys (σ s) T.κ := by
  obtain ⟨r, le, model, rational⟩ := hT.exists_smallPolyRoots_subset
  exact ⟨r, model, (v.smallPolys_subset_image hT.absorbs.id_of_ack large
    fun a ha ↦ ⟨⟨a, rational ha⟩, rfl⟩).trans (Set.image_mono (smallPolys_mono le))⟩

omit [T.IsCanonical] in
/-- For `s ≤ t` and `p > σ (s + 10 ^ 6)`, polynomials over `Λ` of size `σ t` cut out the closure of
the cone. -/
theorem isCutOutBy (ht : s ≤ t) :
    (vanishingIdeal ℂ T.cone).IsCutOutBy (map (algebraMap Λ ℂ) '' smallPolys (σ t) T.κ) := by
  -- Complex polynomials of size `σ (r + 5000)` cut it out, and they come from `Λ`.
  obtain ⟨r, model, lift⟩ := hT.exists_smallPolys_subset large v
  have cut : (vanishingIdeal ℂ T.cone).IsCutOutBy (smallPolys (σ (r + 1000 + 4000)) T.κ) :=
    (model.mono le_self_add).isCutOutBy_smallPolys hT.absorbs.id_of_ack
  intro x zero
  refine cut x fun G mem small ↦ zero G mem ?_
  exact Set.image_mono (smallPolys_mono ht) (lift small)

/-- **Small equations cut out a chart.** Let `ξ` be the generic point of the chart `J`. Take the
polynomials over `Λ` with degree and coefficients bounded by `σ (s + 10)` that vanish at the ratios
`θ / θ_(J 0)` at `ξ`. A complex zero `w` of all of them is a point `θ(y) / θ_(J 0)(y)` of the chart.
Here `σ s` bounds the level, equations and field of the tower, and `p > σ (s + 10 ^ 6)`. -/
theorem exists_chart_point_eq_of_small_equations {w : T.κ → ℂ}
    (solves : ∀ P ∈ smallPolys (σ (s + 10)) T.κ,
      aeval (J.coordinate v) P = 0 → eval w (map (algebraMap Λ ℂ) P) = 0) :
    ∃ y : D.domain, T.θ y (J 0) ≠ 0 ∧ (T.θ y (J 0))⁻¹ • T.θ y = w := by
  have first : w (J 0) = 1 := by
    have equation := solves (X (J 0) - 1) (show _ ∈ smallPolysOver .. by small)
    simp only [map_sub] at equation
    simpa [sub_eq_zero] using equation
  -- The point `w` lies in the closure of the cone, so in the cone, as `X_(J 0) ≠ 0` there.
  have closure : w ∈ zeroLocus ℂ (vanishingIdeal ℂ T.cone) := by
    refine hT.isCutOutBy (v := v) large (s.le_add_right 10) w ?_
    rintro _ relation ⟨P, hP, rfl⟩
    exact solves P hP (aeval_coordinate_eq_zero relation)
  obtain ⟨y, hy, a, -, rfl⟩ : w ∈ T.cone :=
    hT.isSmall_baseModel.mem_cone J (ne_zero_of_eq_one first) closure
  obtain rfl : a = (T.θ y (J 0))⁻¹ := eq_inv_of_mul_eq_one_left first
  exact ⟨⟨y, hy⟩, right_ne_zero_of_mul_eq_one first, rfl⟩

end IsSmall

end CongruenceTower

end HermitianDatum
