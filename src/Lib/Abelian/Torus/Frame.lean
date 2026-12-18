import Lib.Abelian.Torus.Hom
import Lib.LinearAlgebra.BaseChange.ClosedSubgroup

/-!
# Lattices in `ℂ^g` and their covolumes

A lattice `Λ` in `ℂ^ι` is the image of `ℤ^{2ι}` under a real linear isomorphism `p : ℝ^{2ι} → ℂ^ι`
(`ComplexTorus.exists_apply_mem_iff`), so that the torus `ℂ^ι / Λ` is `ℝ^{2ι} / ℤ^{2ι}`. The image
of the unit cube is a fundamental domain. Its volume is the determinant of the imaginary and real
parts of the periods `p e_k`, up to sign (`ContinuousLinearEquiv.volume_preimage_symm_cube`). For
the periods of a point `τ` of Siegel space this determinant is `det (Im τ)`
(`SiegelSpace.det_mulVec_periodMap`). These facts are used in the uniformization of abelian
varieties and in the theory of theta functions.
-/

noncomputable section

open Complex Matrix MeasureTheory

variable {ι : Type} [Fintype ι]

/-- Every lattice in `ℂ^ι` is the set of points with integer coordinates, for suitable real linear
coordinates indexed by `ι ⊕ ι`. -/
theorem ComplexTorus.exists_apply_mem_iff (Λ : Submodule ℤ (ι → ℂ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : ∃ p : (ι ⊕ ι → ℝ) ≃L[ℝ] (ι → ℂ),
      ∀ x, p x ∈ Λ ↔ x ∈ intVectors _ := by
  -- Take the coordinates in a basis of the lattice, indexed like the real basis `imReBasis`.
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ
  let p := b.reindex (b.indexEquiv (imReBasis ι))
  have span_eq : .span ℤ (.range p) = Λ := by simp [p, b, Module.Basis.ofZLatticeBasis_span]
  refine ⟨p.equivFunL.symm, fun x ↦ ?_⟩
  -- A vector lies in the span of `p` over `ℤ` if and only if its coordinates are integers.
  rw [← span_eq, p.mem_span_iff_repr_mem ℤ]
  simp only [← p.equivFunL_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact mem_intVectors_iff.symm

variable [DecidableEq ι]

/-- The image of the unit cube under `p` has as volume the absolute value of the determinant of the
imaginary and real parts of the vectors `p e_k`. -/
theorem ContinuousLinearEquiv.volume_preimage_symm_cube (p : (ι ⊕ ι → ℝ) ≃L[ℝ] (ι → ℂ)) :
    volume (p.symm ⁻¹' Set.univ.pi fun _ ↦ .Ico 0 1) =
      .ofReal |(imReBasis ι).det (p <| Pi.single · 1)| := by
  -- The basis `imReBasis` spans a product of unit squares, of volume one.
  let square : Set ℂ := measurableEquivRealProd ⁻¹' Set.Ico 0 1 ×ˢ Set.Ico 0 1
  have product : ZSpan.fundamentalDomain (imReBasis ι) = Set.univ.pi fun _ ↦ square := by
    ext z
    simp [square, ← forall_and, and_comm]
  have area : volume square = 1 := by
    rw [volume_preserving_equiv_real_prod.measure_preimage_equiv]
    simp [Measure.volume_eq_prod]
  -- The image of the cube is spanned by the basis `p e_k`.
  let b := Module.Basis.ofEquivFun p.symm.toLinearEquiv
  calc _ = volume (ZSpan.fundamentalDomain b) := congrArg _ (Set.ext (by simp [b]))
    _ = _ := by
        rw [ZSpan.measure_fundamentalDomain _ _ (imReBasis ι)]
        simp [b, product, volume_pi_pi, area, Module.Basis.coe_ofEquivFun]

namespace SiegelSpace

variable (τ : SiegelSpace ι)

/-- Apply a complex matrix `P` to the periods of `τ`. The imaginary and real parts of the images
have the determinant `|det P|² det (Im τ)`. -/
theorem det_mulVec_periodMap (P : Matrix ι ι ℂ) :
    (imReBasis ι).det (fun k ↦ P *ᵥ τ.periodMap (Pi.single k 1)) = ‖P.det‖ ^ 2 * τ.imPart.det := by
  let t (k) := τ.periodMap (Pi.single k 1)
  have blocks : (imReBasis ι).toMatrix t = τ.realPeriodMatrix :=
    Matrix.ext (by simp [t, Module.Basis.toMatrix_apply, ↓repr_periodMap])
  -- The real determinant of `P` is the norm of the complex one.
  simpa [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, normSq_eq_norm_sq,
    Module.Basis.det_apply, blocks, realPeriodMatrix] using!
    (imReBasis ι).det_comp (P.toLin'.restrictScalars ℝ) t

/-- For a symplectic matrix `γ` one has `det Im (γτ) = |det R|² det Im τ`. Here `R` is the
tangent map, the matrix of the isomorphism that `γ` induces from the torus of `τ` to that of
`γτ`. -/
theorem det_imPart_smul (γ : symplecticGroup ι ℤ) :
    (γ • τ).imPart.det = ‖(τ.tangentMap γ).det‖ ^ 2 * τ.imPart.det := by
  -- The map `R` takes the periods of `τ` to `γ` times the periods of `γτ`.
  have image : (imReBasis ι).toMatrix (fun k ↦ τ.tangentMap γ *ᵥ τ.periodMap (Pi.single k 1)) =
      (γ • τ).realPeriodMatrix * γ.1.map (↑) := by
    ext i k
    rw [Module.Basis.toMatrix_apply, ← periodMap_smul, repr_periodMap, mulVec_mulVec]
    simp
  -- Take determinants; `det γ = 1`.
  rw [← det_mulVec_periodMap, Module.Basis.det_apply, image]
  simp [realPeriodMatrix, ← Int.cast_det, SymplecticGroup.det_eq_one γ.2]

end SiegelSpace

end
