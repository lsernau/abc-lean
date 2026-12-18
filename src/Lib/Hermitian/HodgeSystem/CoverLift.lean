import Lib.Complex.Plurisubharmonic.BernsteinWalsh
import Lib.Complex.RiemannDomain.Plurisubharmonic
import Lib.Complex.Holomorphic.Extension
import Lib.Complex.Holomorphic.QParam
import Lib.Topology.ProperCovering
import Lib.Complex.ChartedSet
import Lib.Complex.RiemannDomain.Holomorphic

/-!
# Liouville's theorem on a finite cover

This file carries facts of function theory on `ℂ^σ` over to the spaces on which period maps are
defined. The space `Y` is the universal covering of the complement of a hypersurface `Δ = 0` in
`ℂ^σ`, and `G` is a subgroup of finite index of its deck group.

A real analytic map `φ` into a finite-dimensional real space is constant after a linear map `L` if
and only if `L dφ = 0` (`forall_map_eq_iff`). An invariant real analytic function is constant if its
bounds above small balls of `ℂ^σ` hold everywhere (`eq_of_bounds_extend`): finitely many translates
of the set where it is largest cover `Y`, so this set has an interior point. This applies to
nonnegative plurisuperharmonic functions (`eq_of_leviFormDiag_nonpos`), which gives the theorem of
the fixed part (`Lib.Hermitian.HodgeSystem.FixedPart`).
-/

open MvPolynomial Set Filter Topology Complex SeveralVariables Pointwise

namespace UniversalCover

variable {σ : Type} [Fintype σ]
  {p : UniversalCover σ} {G : Subgroup (deck p)} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A real analytic map on the cover is constant if and only if its derivatives vanish. -/
theorem forall_eq_iff_fderiv_eq_zero {φ : p.Y → F} (hφ : p.Analytic ℝ φ) :
    (∀ x x', φ x = φ x') ↔ ∀ x w, p.fderiv ℝ φ x w = 0 := by
  refine ⟨fun const x w => ?_, fun zero => ?_⟩
  · simp [RiemannDomain.fderiv, Function.comp_def, const _ x]
  · exact (hφ.isLocallyConstant fun y =>
      ContinuousLinearMap.ext (zero y)).apply_eq_of_preconnectedSpace

/-- Let `φ` be a real analytic map from the cover to a finite-dimensional real space, and `L` a
linear map. Then `L φ` is constant if and only if `L` kills all directional derivatives of `φ`. -/
theorem forall_map_eq_iff [FiniteDimensional ℝ F] {φ : p.Y → F} (hφ : p.Analytic ℝ φ) {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →ₗ[ℝ] F') :
    (∀ x x', L (φ x) = L (φ x')) ↔ ∀ x w, L (p.fderiv ℝ φ x w) = 0 := by
  simpa only [hφ.fderiv_map] using forall_eq_iff_fderiv_eq_zero (hφ.map L)

/-- A real analytic map `φ` from the cover to a finite-dimensional real space is constant
modulo a subspace `W` if and only if all its directional derivatives lie in `W`. -/
theorem forall_sub_mem_iff_fderiv_mem [FiniteDimensional ℝ F] {φ : p.Y → F} (hφ : p.Analytic ℝ φ)
    (W : Submodule ℝ F) : (∀ x x', φ x - φ x' ∈ W) ↔ ∀ x w, p.fderiv ℝ φ x w ∈ W := by
  -- Both sides say that the image of `φ` in the quotient by `W` is constant.
  have : IsClosed (W : Set F) := W.isClosed_of_finiteDimensional
  simpa [Submodule.Quotient.eq] using forall_map_eq_iff hφ W.mkQ

variable [G.FiniteIndex] {φ : p.Y → ℝ} (analytic : p.Analytic ℝ φ)
  (invariant : ∀ (γ : G) x, φ (γ • x) = φ x)
include analytic invariant

/-- Let `φ` be a real analytic function on the covering `p : Y → ℂ^σ`, invariant under the subgroup
`G` of finite index of the deck group. If every bound for `φ` on the preimage of a neighbourhood of
a point `p o` holds on all of `Y`, then `φ` is constant. -/
theorem eq_of_bounds_extend (extend : ∀ o M, (∀ᶠ x in comap p (𝓝 (p o)), φ x ≤ M) → ∀ y, φ y ≤ M)
    (x x' : p.Y) : φ x = φ x' := by
  -- A number above the largest value on a fibre is a bound above a small ball, hence everywhere. So
  -- finitely many translates of the closed set `Z` where `φ` is largest cover `Y`.
  have continuous : Continuous φ := analytic.continuous
  let Z := ⋂ z, {y | φ z ≤ φ y}
  have closed : IsClosed Z := isClosed_iInter fun _ => isClosed_le continuous_const continuous
  have reached (y) : ∃ c : deck p ⧸ G, y ∈ c.out • Z :=
    (p.exists_eventually_lt_of_invariant continuous invariant y).imp fun c near =>
      mem_smul_set_iff_inv_smul_mem.2 <| mem_iInter.2 fun z => le_of_forall_gt_imp_ge_of_dense
        fun M lt => extend y M ((near M lt).mono fun _ => le_of_lt) z
  -- By Baire's theorem one of them has an interior point, so `Z` has one, `y`.
  obtain ⟨y, inside⟩ : (interior Z).Nonempty := by
    simpa [interior_smul] using
      nonempty_interior_of_iUnion_of_closed (fun _ => closed.smul _) (iUnion_eq_univ_iff.2 reached)
  -- Hence `φ` is constant near `y`. Apply the identity theorem.
  have locally : ∀ᶠ z in 𝓝 y, φ z = φ y := eventually_of_mem (mem_interior_iff_mem_nhds.1 inside)
    fun z hz => le_antisymm (mem_iInter.1 (interior_subset inside) z) (mem_iInter.1 hz y)
  have constant : ∀ z, φ z = φ y := analytic.eq_of_eventually_eq locally
  rw [constant, constant x']

/-- **Liouville's theorem.** A `G`-invariant real analytic function that is nonnegative and
plurisuperharmonic, that is, has a nonpositive Levi form in the local coordinates, is constant. -/
theorem eq_of_leviFormDiag_nonpos (nonpos : ∀ x w, leviFormDiag (φ ∘ p.sheet x) (p x) w ≤ 0)
    (nonneg : ∀ x, 0 ≤ φ x) (x x' : p.Y) : φ x = φ x' := by
  -- The function `-φ` is plurisubharmonic and at most `0`, so its local bounds hold everywhere.
  have levi (x w) : 0 ≤ leviFormDiag (-φ ∘ p.sheet x) (p x) w :=
    (neg_nonneg.2 (nonpos x w)).trans_eq (by simpa using! (leviFormDiag_const_mul (-1) ..).symm)
  have psh : p.Plurisubharmonic fun x => (-φ x : ℝ) :=
    fun x => plurisubharmonicAt_coe (analytic x).neg.contDiffAt (levi x)
  have extend (o M) (near : ∀ᶠ x in comap p (𝓝 (p o)), -φ x ≤ M) (y) : -φ y ≤ M :=
    mod_cast psh.liouville (M := M) (C := 0) (by simpa using nonneg) (mod_cast near) y
  exact neg_injective <| eq_of_bounds_extend (φ := -φ) (analytic · |>.neg)
    (congrArg Neg.neg <| invariant · ·) extend x x'

end UniversalCover
