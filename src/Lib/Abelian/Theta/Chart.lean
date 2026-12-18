import Lib.Abelian.Theta.AppellHumbert
import Lib.Abelian.Analytic.Uniformization
import Lib.Abelian.Variety.BasePointFree

/-!
# Morphisms to projective space are given by theta functions

This file shows that a morphism from an abelian variety `A` over `K ⊆ ℂ` to projective space is
given by theta functions. The morphism `f` has finite fibres (`FiniteMorphismToProj`), and
`exp : ℂ^g → A(ℂ)` is the exponential map. Then the images of the points `exp z` are given by
sections of one line bundle on the torus, and the Chern class of this bundle is a Riemann form.
The form and the sections are fixed once (`FiniteMorphismToProj.riemannForm`, `theta`).

Regular coordinates near a point are holomorphic along `exp`, so the theorem of Appell and Humbert
applies. `Lib.Abelian.Galois.Action` uses the theta functions to describe the Galois action.

Reference: Mumford, *Abelian Varieties*, 1970, §§2-3; Milne, *Abelian Varieties* (notes v2.0), 2008,
I Thm 2.8.
-/

open AlgebraicGeometry Filter Heisenberg Matrix SeveralVariables Topology

noncomputable section

namespace AbelianVariety

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (f : A.FiniteMorphismToProj)

namespace FiniteMorphismToProj

/-- Near each point of `ℂ^g` the map `f ∘ exp` is given by a holomorphic map `q` without zeros (a
local lift, `IsLiftAt`). -/
theorem exists_isLiftAt (z) : ∃ q, IsLiftAt (fun y ↦ f.coord (A.exp y)) q z := by
  -- Take the values of the regular functions `r` that give `f` near `exp z`.
  obtain ⟨V, r, mem, ne, value⟩ := f.regular (A.exp z)
  have analytic : AnalyticAt ℂ (fun y ↦ pointValue (A.exp y) V ∘ r) z :=
    .pi fun j ↦ ((A.hasLogDerivAt_exp z).analyticAt_and_fderiv_eq mem (r j)).1
  refine ⟨_, analytic, ne, ?_⟩
  filter_upwards [(A.hasLogDerivAt_exp z).eventually_pointMem mem,
    analytic.continuousAt.eventually_ne ne] with y mem ne using value mem ne

/-- A finite fibre contains no real line: if the points with the real coordinates `t • w` have the
same image for all real `t`, then `w = 0`. -/
theorem eq_zero_of_line_subset_fibre (w) (same : ∀ t : ℝ,
    Proportional (f.coord (A.expRealCoord 0)) (f.coord (A.expRealCoord (t • w)))) : w = 0 := by
  -- The line `H` has its image in the fibre, so the periods have finite index in it.
  let H := (LinearMap.toSpanSingleton ℝ _ w).toAddMonoidHom.range
  have : Finite (H.map A.expRealCoord) := (f.finite_fibre _).subset <| by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact same t
  refine eq_zero_of_relIndex_intVectors_ne_zero (H := H) ?_ fun t ↦ ⟨t, rfl⟩
  rw [← A.ker_expRealCoord, AddSubgroup.relIndex_ker]
  exact Nat.card_pos.ne'

/-- **A morphism to projective space is given by theta functions.** As `f` has finite fibres, there
are an ample line bundle `L(E, χ)` on the torus `A(ℂ)` and sections `ϑ` of it without common zero
that are homogeneous coordinates of `f`. -/
theorem exists_isAmpleFamily : ∃ E χ ϑ, IsAmpleFamily A.periodMap.complexStructure E ϑ χ ∧
    ∀ x, Proportional (f.coord (A.expRealCoord x)) (ϑ x) := by
  -- The map `f ∘ exp` is periodic with local holomorphic lifts, so Appell–Humbert applies. The
  -- Chern class is non-degenerate since the fibre through the origin contains no line.
  have period (l : _ → ℤ) : A.expRealCoord ((↑) ∘ l) = 0 := A.ker_expRealCoord.ge ⟨l, rfl⟩
  have periodic (l : _ → ℤ) : (f.coord ∘ A.expRealCoord).Periodic ((↑) ∘ l) := by simp [period]
  exact ComplexTorus.exists_isAmpleFamily (e := A.periodMap) f.exists_isLiftAt
    periodic f.eq_zero_of_line_subset_fibre

/-- The Riemann form `E` of the polarisation that `f` defines, in the basis of the period lattice.
It is the Chern class of the pull-back of the hyperplane bundle. -/
def riemannForm : Matrix A.PeriodIndex A.PeriodIndex ℤ := f.exists_isAmpleFamily.choose

/-- The semicharacter `χ` of the line bundle `L(E, χ)` whose sections give `f`. -/
def semicharacter : (A.PeriodIndex → ℤ) → Circle := f.exists_isAmpleFamily.choose_spec.choose

/-- The theta functions that give `f`, as functions of the real coordinates. -/
def theta : (A.PeriodIndex → ℝ) → f.ι → ℂ :=
  f.exists_isAmpleFamily.choose_spec.choose_spec.choose

/-- The theta functions are sections of the ample line bundle `L(E, χ)` without common zero. -/
theorem ample :
    IsAmpleFamily A.periodMap.complexStructure f.riemannForm f.theta f.semicharacter :=
  f.exists_isAmpleFamily.choose_spec.choose_spec.choose_spec.1

/-- The theta functions are homogeneous coordinates of `f`. -/
theorem lifts (x) : Proportional (f.coord (A.expRealCoord x)) (f.theta x) :=
  f.exists_isAmpleFamily.choose_spec.choose_spec.choose_spec.2 x

end FiniteMorphismToProj

end AbelianVariety

end
