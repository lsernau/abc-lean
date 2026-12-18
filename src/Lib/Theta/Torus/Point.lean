import Lib.Abelian.Torus.Rosati
import Lib.Theta.Transformation.EvenLevel
import Lib.Height.Ratio

/-!
# Points of a principally polarised torus

This file sets up the language for points of the abelian variety with period matrix `τ`, a point of
the Siegel space with index set `ι`. The real vector `x = (a, b)` stands for the point `τ a + b` of
`ℂ^ι`, so that the torus is the space of these vectors modulo `ℤ^ι × ℤ^ι`. The projective
coordinates of `x` are `thetaBasis 4 x`, the values at `4 x` of the unitary theta functions with
characteristics `c / 4`; they embed the torus in projective space.

A point is defined over a subfield `k` of `ℂ` if `k` holds the ratios of these coordinates
(`HasRatiosIn`). We define when a point is torsion (`IsTorsionPoint`). Canonical heights and the
Galois action on points are stated in these terms.
-/

open Matrix

noncomputable section

namespace SiegelSpace

/-! ### Torsion points -/

variable {κ κ' : Type}

/-- The real vector `x` is a torsion point of the torus `ℝ^κ / ℤ^κ`: its coordinates are
rational. -/
def IsTorsionPoint (x : κ → ℝ) : Prop := ∃ q : κ → ℚ, x = (↑) ∘ q

theorem isTorsionPoint_intCast (l : κ → ℤ) : IsTorsionPoint ((↑) ∘ l) :=
  ⟨(↑) ∘ l, funext fun _ => (Rat.cast_intCast _).symm⟩

theorem isTorsionPoint_div (l : κ → ℤ) (N : ℕ) : IsTorsionPoint fun s ↦ (l s / N : ℝ) :=
  ⟨fun s ↦ l s / N, funext fun _ ↦ by simp⟩

/-- An integer matrix takes torsion points to torsion points. -/
theorem IsTorsionPoint.intMulVec [Fintype κ] {x : κ → ℝ} (hx : IsTorsionPoint x)
    (φ : Matrix κ' κ ℤ) : IsTorsionPoint (φ.map (↑) *ᵥ x) := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨φ.map (↑) *ᵥ q, funext fun s => by simp [mulVec, dotProduct]⟩

/-! ### Coordinates -/

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι)

/-- The projective coordinates of a point are not all zero. -/
theorem thetaBasis_four_ne_zero (x : ι ⊕ ι → ℝ) : τ.thetaBasis 4 x ≠ 0 :=
  τ.unitaryThetaVector_ne_zero (by decide) _

end SiegelSpace

end
