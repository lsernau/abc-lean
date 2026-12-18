import Lib.Abelian.Torus.Frame
import Lib.Optimal.Projective.CoordinateRing
import Lib.Theta.Estimates.Wronskian
import Lib.Projective.Cone.BoundedEquations
import Lib.Theta.Identities.Riemann

/-!
# Equations for the image of a torus under theta functions

This file shows that the image of a principally polarised torus under theta functions is a
projective variety. The torus is that of a point `τ` of the Siegel space of genus `n = card ι`, and
`E` is the standard symplectic form, with matrix `-J ι ℤ`. For even `N` the image under the basis
`thetaBasis N` of the theta functions of type (Chern class) `N² E` is Zariski closed
(`SiegelSpace.zeroLocus_subset_closure_coneOver`, with `IsAmpleFamily.mem_coneOver_of_mem_closure`).
Indeed the affine cone over the image is an immersed manifold, closed away from the origin, and by
counting dimensions any `n + 2` of these functions satisfy a relation
(`SiegelSpace.projectsToDegree_coneOver`). `Lib.Theta.LineBundle.Chow` extends the result to all
polarised tori.

Reference: Mumford, Abelian Varieties, 1970, §§2-3; Mumford, On the equations defining abelian
varieties I, 1966.
-/

open Filter Matrix MvPolynomial Set Heisenberg

noncomputable section

/-- Let `g` be a system of sections of an ample line bundle without common zero. The cone of the
nonzero multiples of its values is closed away from the origin, as the torus is compact. -/
theorem Heisenberg.IsAmpleFamily.mem_coneOver_of_mem_closure {μ κ : Type} [Fintype μ]
    [DecidableEq μ] {E j χ} {g : (μ → ℝ) → κ → ℂ} (hg : IsAmpleFamily j E g χ)
    {y : κ → ℂ} (ne : y ≠ 0) (mem : y ∈ closure (coneOver g univ)) :
    y ∈ coneOver g univ := by
  -- It is the cone over the unit cube, since a period moves `x` to its fractional part.
  refine IsSemiproperAt.mem_coneOver_of_mem_closure
    ⟨ne, Icc 0 1, subset_univ _, isCompact_Icc, .of_forall fun _ x _ _ => ?_⟩
    hg.continuous.continuousOn (fun x _ => hg.ne_zero x) mem
  have period : x - Int.fract ∘ x ∈ intVectors μ := ⟨(⌊x ·⌋), funext (by simp)⟩
  exact ⟨Int.fract ∘ x, ⟨fun s => Int.fract_nonneg _, fun s => (Int.fract_lt_one _).le⟩,
    hg.proportional_of_sub_mem period⟩

namespace SiegelSpace

/-- The number `(n + 1)! N ^ (2 n)`, where `n = card ι`. On a torus of dimension `n` any `n + 2`
theta functions of an even level `N` satisfy a homogeneous relation of this degree
(`projectsToDegree_coneOver`). -/
def thetaRelationDegree (ι : Type) [Fintype ι] (N : ℕ) : ℕ :=
  (Fintype.card ι + 1).factorial * (N ^ 2) ^ Fintype.card ι

variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) {N : ℕ} [NeZero N]
  (even : Even N)
include even

/-- The theta basis of an even level `N` is an ample family of type `N² E`. -/
theorem isAmpleFamily_thetaBasis :
    IsAmpleFamily τ.complexStructure (N ^ 2 • -J ι ℤ) (τ.thetaBasis N) :=
  ⟨τ.isRiemannForm_neg_J.nsmul (NeZero.ne _), thetaBasis_mem_thetaFunctions even,
    fun _ => τ.unitaryThetaVector_ne_zero even _⟩

/-- On a torus of dimension `n` any `n + 2` or more linear forms satisfy a nonzero homogeneous
relation of degree `(n + 1)! N^{2n}` (`Ideal.ProjectsToDegree`) on the cone of the nonzero
multiples of the values of the theta basis of an even level `N` (`coneOver`). -/
theorem projectsToDegree_coneOver :
    (vanishingIdeal ℂ (coneOver (τ.thetaBasis N) univ)).ProjectsToDegree (Fintype.card ι + 1)
      (thetaRelationDegree ι N) := by
  -- A form of that degree `D` in the basis is a section of type `D N²`, and there are few such.
  set D := thetaRelationDegree ι N
  have : NeZero D := ⟨by simp [D, thetaRelationDegree, NeZero.ne, Nat.factorial_ne_zero]⟩
  let L := LinearMap.pi fun x => (aeval (R := ℂ) (τ.thetaBasis N x)).toLinearMap
  have maps_to : (homogeneousSubmodule _ ℂ D).map L ≤ τ.thetaSpace (D * N ^ 2) := by
    rintro _ ⟨Q, hQ, rfl⟩
    simpa only [thetaSpace, mul_smul, one_pow] using!
      eval_mem_thetaFunctions (thetaBasis_mem_thetaFunctions even) hQ
  have rank_le : Module.rank ℂ ((homogeneousSubmodule _ ℂ D).map L) ≤
      ((N ^ 2) ^ Fintype.card ι * (D + 1) ^ Fintype.card ι : ℕ) := by
    grw [Submodule.rank_mono maps_to, τ.rank_thetaSpace_le, ← D.le_add_right 1, mul_pow, mul_comm]
  exact _root_.projectsToDegree_coneOver L le_rfl rank_le fun Q _ zero x _ => congrFun zero x

/-- For even `N`, on a torus of dimension `n` the cone over the basis `θ_c (N ·)` of the theta
functions of order `N²` is the image of an immersion of dimension `n + 1`. -/
theorem isImmersed_coneOver : (coneOver (τ.thetaBasis N) univ).IsImmersed (Fintype.card ι + 1) := by
  -- The entire functions `θ` differ from the basis by the unitary factor, so give the same cone.
  let θ (z) (c : ThetaChar ι N) := τ.theta c.toReal z
  have same (x) : Proportional (θ (τ.periodMap x)) (τ.unitaryThetaVector N x) :=
    ⟨_, τ.unitaryFactor_ne_zero _, funext fun _ => mul_comm ..⟩
  have onto : Function.Surjective fun x => τ.periodMap (N • x) :=
    τ.periodMap.surjective.comp (nsmul_surjective N)
  have cones : coneOver (τ.thetaBasis N) univ = coneOver θ univ := Set.ext fun y => by
    simp only [coneOver, mem_ofPred, onto.exists, mem_univ, true_and]
    exact exists_congr fun x => ⟨(same _).trans, (same _).symm.trans⟩
  -- They have no common zero, and they separate tangent vectors as the unitary functions do.
  have immersion (x) : IsProjectiveImmersionAt θ (τ.periodMap x) := by
    have analytic : AnalyticAt ℂ θ (τ.periodMap x) :=
      .pi fun c => (τ.differentiable_theta _).analyticAt_of_finiteDimensional _
    refine ⟨analytic, (same x).symm.ne_zero (τ.unitaryThetaVector_ne_zero even x),
      τ.periodMap.surjective.forall.2 fun y radial => ?_⟩
    -- Along the line `x + t y` the path of `θ` is a multiple of that of the unitary functions.
    choose a ne along using fun t : ℝ => (same (x + t • y)).symm
    have line : HasDerivAt (fun t : ℝ => θ (τ.periodMap (x + t • y)))
        (fderiv ℂ θ (τ.periodMap x) (τ.periodMap y)) 0 := by
      simpa using! (analytic.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt _
    have zero : y = 0 :=
      τ.eq_zero_of_hasDerivAt_smul even along (ne 0) line (by simpa using radial)
    rw [zero, map_zero]
  simpa [cones] using _root_.isImmersed_coneOver isOpen_univ isConnected_univ
    fun z _ => τ.periodMap.surjective.forall.2 immersion z

/-- **The image of the torus is algebraic**, in the following form. The Zariski closure of the cone
over the theta basis of an even level `N`, the set of the nonzero multiples of its values, lies in
its topological closure. That closure adds only the origin, by
`IsAmpleFamily.mem_coneOver_of_mem_closure`. -/
theorem zeroLocus_subset_closure_coneOver :
    zeroLocus ℂ (vanishingIdeal ℂ (coneOver (τ.thetaBasis N) univ)) ⊆
      closure (coneOver (τ.thetaBasis N) univ) := by
  -- The cone is closed away from the origin, so where the coordinate `0` is not zero.
  refine (τ.isImmersed_coneOver even).zeroLocus_subset_closure (h := X 0)
    (τ.projectsToDegree_coneOver even) (fun y limit off => ?_)
    fun zero => τ.thetaBasis_ne_zero 0 (funext fun x => by simpa using zero _ ⟨x, trivial, .rfl⟩)
  exact (τ.isAmpleFamily_thetaBasis even).mem_coneOver_of_mem_closure
    (fun eq => by simp [eq] at off) limit

end SiegelSpace



