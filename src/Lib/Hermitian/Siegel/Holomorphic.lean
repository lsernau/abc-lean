import Lib.Hermitian.PeriodMap.HodgeMetric
import Lib.Theta.Transformation.EvenLevel
import Lib.Theta.NullCone.Frame
import Lib.Hermitian.Siegel.Reduction
import Lib.Analysis.Calculus.Matrix
import Lib.Theta.SiegelSpace.Coordinates
import Lib.Complex.Levi.Holomorphic

/-!
# The period matrix is holomorphic

This file shows that a period matrix depends holomorphically on a point of a hermitian symmetric
domain. The domain of a datum `D` lies in a real Lie algebra `𝔤_ℝ`, and has its complex structure
from the Harish-Chandra coordinates. Write `J_τ` for the complex structure of the torus with period
matrix `τ`. If a map `y ↦ τ(y)` satisfies `-J_τ(y) / 2 = ρ y` for a polarised representation `ρ` of
weight one, then the entries of `τ(y)` are holomorphic
(`HermitianDatum.IsPolarizedRep.isHolomorphic_entry`). Along a holomorphic map to the domain the
matrix `j = J_τ` satisfies the Cauchy–Riemann equation `dj(i w) = j dj(w)`. The real period matrix
`(Im τ, 0; Re τ, 1)` is the inverse of an affine function of `j`, and this turns the equation into
the Cauchy–Riemann equation for `τ`.

For `𝔤 = 𝔰𝔭` this makes the map from the domain to Siegel space holomorphic
(`Siegel.isHolomorphic_periodMatrix`); the standard representation is polarised of weight one
(`Siegel.isPolarizedRep_toMatrix`). The results are used for the theta-null model
(`Lib.Hermitian.Siegel.Model`) and for theta functions on mixed domains.
-/

open Matrix HermitianDatum Complex Topology

open scoped Matrix.Norms.Operator

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open SiegelSpace in
/-- **The period matrix is holomorphic.** Let `ρ` be a polarised representation of weight one, and
suppose that the complex structure of the period matrix `τ y` is `-2 ρ y` at each point `y` of the
domain. Then every entry of `τ y` is a holomorphic function of `y`. -/
theorem HermitianDatum.IsPolarizedRep.isHolomorphic_entry {n : ℕ} {D : HermitianDatum n} {ρ}
    {B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (h : D.IsPolarizedRep ρ B) {τ : (Fin n → ℝ) → SiegelSpace ι}
    (eq : ∀ y ∈ D.domain, (τ y).complexStructure = (-2 : ℝ) • ρ y) (a b : ι) :
    D.IsHolomorphic fun y => (τ y).val a b := by
  refine .of_differentiableOn fun {_ β _} _ hβ z hz => DifferentiableAt.differentiableWithinAt ?_
  -- Along a holomorphic map `β` the real period matrix `N` is the inverse of an affine function `Q`
  -- of the complex structure `j = -2 ρ β`. As `dj(i w) = j dj(w)`, also `dQ(i w) = j dQ(w)`.
  have analytic := hβ.analyticOnNhd z hz
  let L := LinearMap.mulRight ℝ (fromBlocks 0 0 1 0) ∘ₗ ((-2 : ℝ) • ρ)
  let Q (v) := L (β v) + fromBlocks 0 0 0 1
  let N (v) := (τ (β v)).realPeriodMatrix
  have Q_eq {v} (mem : β v ∈ D.domain) : Q v = (N v)⁻¹ := by
    simp [Q, L, N, inv_realPeriodMatrix, eq _ mem]
  have inverse : (fun v => (Q v)⁻¹) =ᶠ[𝓝 z] N :=
    (hβ.eventually_mem z hz).mono fun v mem => by simp [Q_eq mem, N]
  have unit : IsUnit (Q z) := by simp [Q_eq (hβ.mapsTo hz), N, isUnit_of_invertible]
  have hQ : AnalyticAt ℝ Q z := (L.analyticAt_comp analytic).add analyticAt_const
  have dL (w) : fderiv ℝ Q z w = L (fderiv ℝ β z w) :=
    congr($(fderiv_add_const _) w).trans (L.fderiv_comp_apply analytic w)
  have dQ (w) : fderiv ℝ Q z (I • w) = (τ (β z)).complexStructure * fderiv ℝ Q z w := by
    simp [dL, L, h.map_fderiv_I_smul hβ hz, eq _ (hβ.mapsTo hz), mul_assoc]
  -- As `dN = -N dQ N` and `N j = -J N`, we get `dN(i w) = -J dN(w)`.
  have hN : AnalyticAt ℝ N z := (hQ.matrix_inv unit).congr inverse
  have dN (w) : fderiv ℝ N z (I • w) = -J ι ℝ * fderiv ℝ N z w := by
    simp only [← inverse.fderiv_eq (𝕜 := ℝ), fderiv_matrix_inv hQ unit, inverse.eq_of_nhds]
    simp [dQ, N, ← mul_assoc, realPeriodMatrix_mul_complexStructure]
  -- For `τ = X + i Y` this says `dY(i w) = dX(w)`. So `Y - i X = -i τ` is holomorphic.
  have conjugate (w) :
      fderiv ℝ N z w (.inr a) (.inl b) = fderiv ℝ N z (I • w) (.inl a) (.inl b) := by
    simp [dN, J, Matrix.mul_apply, Matrix.one_apply]
  have entry (s) := (entryLinearMap ℝ ℝ s (.inl b)).toContinuousLinearMap.hasFDerivAt.comp z
    hN.differentiableAt.hasFDerivAt
  have holomorphic :
      DifferentiableAt ℂ (fun v => N v (.inl a) (.inl b) - I * N v (.inr a) (.inl b)) z :=
    (entry (.inl a)).differentiableAt_sub_I_mul (entry (.inr a)) conjugate
  have τ_eq (v) : (τ (β v)).val a b = I * (N v (.inl a) (.inl b) - I * N v (.inr a) (.inl b)) := by
    simp [N, realPeriodMatrix, imPart, Complex.ext_iff]
  simpa only [Function.comp_def, τ_eq] using holomorphic.const_mul I

/-! ### The Siegel datum -/

namespace Siegel

open SiegelSpace

/-- The Hodge form of the standard representation of `𝔰𝔭`, for twice the symplectic form, is the
polarisation form. -/
theorem mul_toMatrix_periodPoint (τ : SiegelSpace ι) :
    (2 : ℝ) • -J ι ℝ * toMatrix (periodPoint τ) = τ.polarizationForm := by
  simp [toMatrix_periodPoint, polarizationForm]

/-- The standard representation of `𝔰𝔭` is polarised of weight one. -/
theorem isPolarizedRep_toMatrix : (datum ι).IsPolarizedRep toMatrix ((2 : ℝ) • -J ι ℝ) where
  map_lie := toMatrix_lie
  skew x := by simp [mem_sp_iff.1 (toMatrix_mem_sp x)]
  mul_self := by
    simpa only [← range_periodPoint, Set.forall_mem_range] using toMatrix_periodPoint_mul_self
  posDef := by
    simpa only [← range_periodPoint, Set.forall_mem_range, mul_toMatrix_periodPoint] using
      posDef_polarizationForm

/-- The period point `-J_τ / 2` is a real analytic function of the entries of `τ`. -/
theorem analyticAt_periodPoint (τ : SiegelSpace ι) :
    AnalyticAt ℝ (periodPoint ∘ coord.invFun) τ.coord := by
  -- The real period matrix `N` is an affine function of the entries, and `J_τ = N⁻¹ (-J) N`.
  let N (c : Sym2 ι → ℂ) := fromBlocks ((ofSym2 c).map im) 0 ((ofSym2 c).map re) (1 : Matrix ι ι ℝ)
  have part (l : ℂ →L[ℝ] ℝ) (s) : AnalyticAt ℝ (fun c ↦ l (c s)) τ.coord :=
    (l ∘L .proj (φ := fun _ ↦ ℂ) s).analyticAt _
  have hN : AnalyticAt ℝ N τ.coord := by
    simpa [analyticAt_matrix_iff, N, analyticAt_const] using
      And.intro (part imCLM s(·, ·)) (part reCLM s(·, ·))
  have conj : AnalyticAt ℝ (fun c ↦ -(2⁻¹ : ℝ) • ((N c)⁻¹ * (-J ι ℝ * N c))) τ.coord := by
    have := hN.matrix_inv (isUnit_of_invertible τ.realPeriodMatrix)
    fun_prop
  refine (ofMatrix.analyticAt_comp conj).congr ?_
  filter_upwards [isOpen_range_coord.mem_nhds ⟨τ, rfl⟩]
  rintro _ ⟨τ', rfl⟩
  have N_eq : N τ'.coord = τ'.realPeriodMatrix := rfl
  simp only [N_eq, ← realPeriodMatrix_mul_complexStructure]
  simp [periodPoint]

/-- The complex structure of the period matrix of a point `y` of the domain is the matrix of `-2 y`.
-/
theorem complexStructure_periodMatrix {y : Fin (spDim ι) → ℝ} (hy : y ∈ (datum ι).domain) :
    (periodMatrix y).complexStructure = (-2 : ℝ) • toMatrix y := by
  conv_rhs => rw [← periodPoint_periodMatrix hy, toMatrix_periodPoint, smul_smul]
  norm_num

/-- The entries of the period matrix are holomorphic functions on the domain of `𝔰𝔭`. -/
theorem isHolomorphic_periodMatrix (a b : ι) :
    (datum ι).IsHolomorphic fun y => (periodMatrix y).val a b :=
  isPolarizedRep_toMatrix.isHolomorphic_entry (fun _ => complexStructure_periodMatrix) a b

/-- The coordinates of the period matrix are a holomorphic map on the domain of `𝔰𝔭`. -/
theorem isHolomorphic_coord_periodMatrix : ChartedSet.IsHolomorphic (datum ι).domain
    (datum ι).harishChandraCoord fun y => (periodMatrix y).coord :=
  ⟨fun hβ => .pi <| Sym2.ind fun a b => (isHolomorphic_periodMatrix a b).analyticOnNhd_comp hβ⟩

end Siegel
