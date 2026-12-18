import New.Shimura.GaloisOrbit.UniformizedModel.Value
import Lib.Complex.Holomorphic.QParam
import Lib.Complex.Variety.Generic
import Lib.Elimination.Root.Sign

/-!
# Lifting discs whose centre lies off the boundary

A holomorphic family of points of a Shimura variety of neat level
over a punctured disc either tends to the boundary, as at a
cusp, or has a limit in the Hermitian domain and no monodromy. This file shows that a limit off the
boundary in projective space gives the second case; the step "Dichotomy" sorts degenerations by it
(`Families.Degeneration`). Let `M` be a uniformised model (`UniformizedModel`): a connected space
`Pt` with a free action of a group `Γ`, whose quotient is embedded by `θ` in projective space, off a
boundary cut out by monomials. A map `y` on the upper half-plane *extends over the puncture* to `f`
(`ExtendsOverPuncture f y`) if `f` is continuous on the unit disc and `y u = f (exp (2 π i u))`.

The main result (`exists_extendsOverPuncture`): if homogeneous coordinates of a continuous map to
`Pt` extend over the puncture, with centre off the boundary, then so does the map itself, since the
image is closed off the boundary and the disc is simply connected. So the map has trivial monodromy
(`monodromy_eq_one`).
-/

open Filter Set Size Topology

namespace UniformizedModel

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}

open Complex Function.Periodic Metric
open scoped UpperHalfPlane

variable {y : ℍ → Pt} {f : ℂ → Pt}

/-- **A map extends over the puncture if its coordinates do, with centre off the boundary.** Let `y`
be a continuous map from the upper half-plane to `Pt`, with homogeneous coordinates `w`. Let
`w u = v (exp (2 π i u))` for a continuous `v` on the unit disc, and let one of the monomials that
cut out the boundary be nonzero at `v 0` (`interior`). Then
`y u = f (exp (2 π i u))` for a continuous map `f` from the disc to `Pt`. -/
theorem exists_extendsOverPuncture (continuous : Continuous y) {v : ℂ → M.κ → ℂ} {w : ℍ → M.κ → ℂ}
    (hv : ExtendsOverPuncture v w) (above : ∀ u, Proportional (M.θ (y u)) (w u))
    (interior : IsOffZeroLocus M.boundary (v 0)) : ∃ f, ExtendsOverPuncture f y := by
  -- The cone over the image is closed off the boundary, so it contains `v 0`, hence each `v q`.
  have centre : v 0 ∈ coneOver M.θ univ := M.mem_coneOver_of_mem_closure interior
    (mem_closure_of_tendsto hv.tendsto (.of_forall fun u ↦ ⟨y u, trivial, above u⟩))
  replace above (u) : Proportional (M.θ (y u)) (v (qParam 1 u)) := hv.apply_qParam u ▸ above u
  have point (q) (mem : q ∈ ball 0 1) : v q ∈ coneOver M.θ univ := by
    obtain rfl | ne := eq_or_ne q 0
    · exact centre
    · obtain ⟨u, rfl⟩ := exists_qParam_eq one_pos mem ne
      exact ⟨y u, trivial, above u⟩
  -- The disc is convex, so `v` has a continuous lift `g` through `y I`.
  have mem (u : ℍ) : qParam 1 u ∈ ball 0 1 := by simpa using norm_qParam_lt_one one_pos u.im_pos
  obtain ⟨g, hg, lifts, through⟩ := M.isUniformization.exists_continuousOn_lift (convex_ball ..)
    (continuous_quot_mk.comp_continuousOn hv.continuousOn) point (mem .I) (above .I)
  -- On the connected half-plane the two lifts `g ∘ q` and `y` agree, as they do at `I`.
  have agree : (fun u : ℍ ↦ g (qParam 1 u)) = y :=
    M.isUniformization.eq_of_proportional (hg.comp_continuous (by fun_prop) mem) continuous
      (fun u ↦ (lifts _ (mem u)).trans (above u).symm) through
  exact ⟨g, hg, congrFun agree⟩

/-- A map that extends over the puncture has no monodromy round it, as `Γ` acts freely. -/
theorem monodromy_eq_one (h : ExtendsOverPuncture f y) {γ : M.Γ}
    (turn : ∀ u, y ((1 : ℝ) +ᵥ u) = γ • y u) : γ = 1 :=
  IsCancelSMul.eq_one_of_smul ((turn .I).symm.trans (h.vadd_one .I))

end UniformizedModel
