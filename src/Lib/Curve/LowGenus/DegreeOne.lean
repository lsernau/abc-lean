import Lib.Curve.Extension.Fibre
import Lib.Curve.Weierstrass.Form

/-!
# Functions of degree one

A function with one simple pole generates the function field, so it takes each value at most once
(`subsingleton_fibre`). On a curve with marked places, such a function with its pole at the centre
has distinct values at the marks (`Pointed.injective_value`). This is used in
`New.Curves.SharpMordell.PointedCurve.RadiusHeight` and `New.Curves.SharpMordell.Pair.Disc`.

Reference: Hartshorne, Algebraic Geometry, 1977, IV 1.3.5.
-/

open IntermediateField

namespace Curve

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] {u : K}

/-- A generator of a function field is not constant. -/
theorem transcendental_of_adjoin_eq_top (top : k⟮u⟯ = ⊤) : Transcendental k u := fun algebraic ↦ by
  simpa [finrank_eq_one_iff_eq_top.2 top] using finrank_adjoin_eq_zero algebraic

/-- A generator of a function field takes each value at most once, since it has degree one. -/
theorem subsingleton_fibre (top : k⟮u⟯ = ⊤) (a : k) : (fibre k u a).Subsingleton := by
  simpa [finrank_eq_one_iff_eq_top.2 top, Set.encard_le_one_iff_subsingleton] using
    encard_fibre_le (transcendental_of_adjoin_eq_top top) a

/-- A function with one simple pole, at the centre, has distinct values at the marks. -/
theorem Pointed.injective_value {n : ℕ} (D : Pointed k K n) {t : K}
    (monic : D.centre.IsMonic t 1 u) : Function.Injective fun i ↦ (D.marked i).value u :=
  fun i l eq ↦ D.injective <|
    subsingleton_fibre (finrank_eq_one_iff_eq_top.1 (monic.finrank_eq D.deg_centre)) _
      (D.mem_fibre_value monic.regular i) (by simpa [eq] using D.mem_fibre_value monic.regular l)

end Curve
