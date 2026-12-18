import Lib.Abelian.Analytic.ComplexPoints
import Lib.Abelian.Analytic.Exponential
import Lib.Abelian.Torus.Frame
import Lib.Analysis.Calculus.Matrix
import Lib.LinearAlgebra.BaseChange.ClosedSubgroup

/-!
# Abelian varieties are complex tori

This file proves the uniformization theorem. Let `A` be an abelian variety of dimension `g` over a
subfield `K` of `ℂ`. Then the exponential map `ℂ^g → A(ℂ)` is onto (`exp_surjective`), and its
kernel is a lattice, the period lattice (`isZLattice_ker_exp`). Real coordinates in which the
lattice is `ℤ^{2g}` are fixed once (`periodMap`, `expRealCoord`).

In étale coordinates the translates of the exponential map have invertible derivatives, so they are
locally invertible. Thus the cosets of the image are open. By compactness the image has finite
index, hence is everything as `A(ℂ)` is divisible, and the discrete kernel is a lattice.
Endomorphisms of `A` lift to linear maps of `ℂ^g` (`exists_linear_lift_of_isMonHom`), so they are
integer matrices (`exists_isComplexTorusHom_of_isMonHom`). The theorem underlies the files on theta
functions, Galois action, the Faltings height and torsion points.

Reference: Milne, Abelian Varieties (notes v2.0), 2008, I Prop. 2.1; Mumford, Abelian Varieties,
1970, ch. I.
-/

open AlgebraicGeometry Filter FunctionField Topology

noncomputable section

namespace AbelianVariety

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}

variable (A) in
/-- The index set, of size `2g`, for a basis of the period lattice of `A`. -/
abbrev PeriodIndex : Type := Fin A.dim ⊕ Fin A.dim

/-- The exponential map `ℂ^g → A(ℂ)`: the homomorphism that takes the constant vector fields to the
invariant ones. -/
protected def exp : (Fin A.dim → ℂ) →+ A.points (algebraMap K ℂ) := A.exists_exp.choose

/-- At every point the derivative of `exp`, translated to the origin, is the identity. -/
theorem hasLogDerivAt_exp (z) : A.HasLogDerivAt A.exp z (.id ..) := A.exists_exp.choose_spec z

/-- **Inverse function theorem.** An analytic map `p : ℂ^g → A(ℂ)` whose logarithmic derivative at
`z` is the identity is open at `z`, and it takes the value `p z` at no other point near `z`. -/
theorem HasLogDerivAt.nhds_le_map {p z} (moves : A.HasLogDerivAt p z (.id ..)) :
    𝓝 (p z) ≤ map p (𝓝 z) ∧ ∀ᶠ w in 𝓝[≠] z, p w ≠ p z := by
  -- The map `p` is continuous at `z`. Étale coordinates `x` at `p z` are injective near this point.
  have continuous : ContinuousAt p z := tendsto_nhds_iff.2 fun _ mem ↦
    ⟨moves.eventually_pointMem mem, fun s ↦ (moves.analyticAt_and_fderiv_eq mem s).1.continuousAt⟩
  obtain ⟨c⟩ := nonempty_etaleChart (p z)
  let x (P : A.points (algebraMap K ℂ)) (j) := pointValue P c.U (c.coord j)
  obtain ⟨T, near, injective : T.InjOn x⟩ := c.exists_injOn_coord
  -- The derivative `D` of `x ∘ p` has the matrix `(Vₗ xⱼ) (p z)`, so it is an isomorphism `e`.
  choose analytic derivative using moves.analyticAt_and_fderiv_eq c.mem
  let D := fderiv ℂ (x <| p ·) z
  have det_eq : D.det =
      valueAlgHom c.mem (jacobian (A.invariantVectorFieldOn c.isAffineOpen) c.coord) :=
    (AnalyticAt.pi fun _ ↦ analytic _).differentiableAt.det_fderiv_eq _
      (by simp [derivative _ c.isAffineOpen, Pi.single_apply])
  have det_ne : D.det ≠ 0 := det_eq.trans_ne ((isUnit_jacobian _ c.etale).map _).ne_zero
  let e := D.toContinuousLinearEquivOfDetNeZero det_ne
  have strict : HasStrictFDerivAt (x <| p ·) e.toContinuousLinearMap z :=
    (AnalyticAt.pi fun _ ↦ analytic _).hasStrictFDerivAt
  -- So `x ∘ p` is open at `z`, and so is `p`.
  have image : map x (𝓝 (p z)) ≤ map x (map p (𝓝 z)) :=
    calc map x (𝓝 (p z)) ≤ 𝓝 (x (p z)) :=
          tendsto_pi_nhds.2 fun j ↦ (tendsto_nhds_iff.1 tendsto_id _ c.mem).2 _
      _ = map x (map p (𝓝 z)) := strict.map_nhds_eq_of_equiv.symm
  refine ⟨(map_le_map_iff_of_injOn near (continuous near) injective).1 image, ?_⟩
  -- As `e` is injective, `x ∘ p` takes its value at `z` at no other point nearby.
  exact (strict.hasFDerivAt.eventually_ne ⟨_, e.antilipschitzWith⟩).mono fun _ ↦ ne_of_apply_ne x

/-- The translates of the exponential map are open maps. -/
theorem isOpenMap_add_exp (P) : IsOpenMap (P + A.exp ·) :=
  .of_nhds_le fun z ↦ ((A.hasLogDerivAt_exp z).const_add P).nhds_le_map.1

/-- **Uniformization theorem, first part.** The exponential map is onto. -/
theorem exp_surjective : Function.Surjective A.exp := fun P ↦ by
  -- The cosets of the range `H` are open. By compactness `H` has a finite index `n`, so it contains
  -- `n A(ℂ) = A(ℂ)`.
  let H := A.exp.range
  have cosets : IsLocallyConstant (QuotientAddGroup.mk (s := H)) :=
    (IsLocallyConstant.iff_exists_open _).2 fun Q ↦
      ⟨_, (isOpenMap_add_exp Q).isOpen_range, ⟨0, by simp⟩, by simp [H]⟩
  have : Finite (_ ⧸ H) := by simpa [Set.finite_univ_iff] using cosets.range_finite
  obtain ⟨Q, rfl⟩ := exists_nsmul_eq H.index_ne_zero_of_finite P
  exact H.nsmul_index_mem Q

/-- The zeros of the exponential map are isolated. -/
instance : DiscreteTopology A.exp.ker.toIntSubmodule :=
  discreteTopology_subtype_iff.2 fun z (zero : A.exp z = 0) ↦
    inf_principal_eq_bot.2 (by simpa [zero] using! (A.hasLogDerivAt_exp z).nhds_le_map.2)

/-- **Uniformization theorem, second part.** The kernel of the exponential map is a lattice. So
`A(ℂ)` is `ℂ^g` modulo a lattice. -/
instance isZLattice_ker_exp : IsZLattice ℝ A.exp.ker.toIntSubmodule := by
  -- A non-zero linear form `l` that vanishes on the kernel is `m ∘ exp` for some `m`. As `exp` is
  -- open and onto, `m` would be a continuous map of the compact space `A(ℂ)` onto `ℝ`.
  refine ⟨by_contra fun ne_top ↦ ?_⟩
  obtain ⟨l, ne_zero, le_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne_top)
  obtain ⟨m, factors⟩ : ∃ m, ⇑l = m ∘ A.exp := (Function.factorsThrough_iff _).1 fun z w eq ↦
    LinearMap.sub_mem_ker_iff.1 (le_ker (Submodule.subset_span (by simp [eq])))
  have preimage (s) : m ⁻¹' s = (0 + A.exp ·) '' (l ⁻¹' s) := by
    simp [factors, Set.preimage_comp, exp_surjective]
  have continuous : Continuous m := ⟨fun s hs ↦
    preimage s ▸ isOpenMap_add_exp 0 _ (hs.preimage l.continuous_of_finiteDimensional)⟩
  have onto : (m ∘ A.exp).Surjective := factors ▸ LinearMap.surjective ne_zero
  exact (isCompact_range continuous).ne_univ onto.of_comp.range_eq

/-- The period map `ℝ^{2g} → ℂ^g` of `A`: a real linear isomorphism that takes `ℤ^{2g}` onto the
period lattice, the kernel of `exp`. -/
def periodMap : (A.PeriodIndex → ℝ) ≃L[ℝ] (Fin A.dim → ℂ) :=
  (ComplexTorus.exists_apply_mem_iff A.exp.ker.toIntSubmodule).choose

/-- The exponential map `ℝ^{2g} → A(ℂ)`, in the real coordinates given by the period map. It is
onto, with kernel `ℤ^{2g}`. -/
def expRealCoord : (A.PeriodIndex → ℝ) →+ A.points (algebraMap K ℂ) :=
  A.exp.comp A.periodMap.toLinearMap.toAddMonoidHom

/-- The kernel of the exponential map in real coordinates is `ℤ^{2g}`. -/
theorem ker_expRealCoord : A.expRealCoord.ker = intVectors _ :=
  AddSubgroup.ext (ComplexTorus.exists_apply_mem_iff A.exp.ker.toIntSubmodule).choose_spec

theorem expRealCoord_surjective : Function.Surjective A.expRealCoord :=
  A.exp_surjective.comp A.periodMap.surjective

/-- The covolume of the period lattice: the absolute value of the determinant of the imaginary and
real parts of the periods. -/
def covolume : ℝ := |(Complex.imReBasis _).det (A.periodMap <| Pi.single · 1)|

theorem covolume_pos : 0 < A.covolume := by
  simpa [covolume, Module.Basis.coe_ofEquivFun] using
    ((Complex.imReBasis _).isUnit_det (.ofEquivFun A.periodMap.symm.toLinearEquiv)).ne_zero

section Endomorphism

open CategoryTheory Matrix

variable (e : A.toOver ⟶ A.toOver) [IsMonHom e]

/-- **The analytic representation.** An endomorphism of `A` lifts along the exponential map to a
linear map of `ℂ^g`. -/
theorem exists_linear_lift_of_isMonHom : ∃ D : (Fin A.dim → ℂ) →L[ℂ] Fin A.dim → ℂ,
    ∀ z, A.exp (D z) = .ofMul ((A.exp z).toMul ≫ e) := by
  -- The map `g` on points commutes with the change of the ring. So `g ∘ exp` has a logarithmic
  -- derivative `D` at the origin.
  let g {R} [CommRing R] {i : K →+* R} : A.points i →+ A.points i :=
    open MonObj in (IsMonHom.monoidHom e _).toAdditive
  have natural {R S} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] (ψ : R →ₐ[K] S) (P) :
      A.mapPoints ψ (g P) = g (A.mapPoints ψ P) := congrArg Additive.ofMul (Category.assoc ..).symm
  obtain ⟨Q, near, -⟩ := A.hasLogDerivAt_exp 0
  obtain ⟨D, moves⟩ : ∃ D, A.HasLogDerivAt (g ∘ A.exp) 0 D :=
    ⟨.pi _, g Q, near.mono fun w eq ↦ (natural ..).trans (congrArg g eq), rfl⟩
  -- As it is a homomorphism, it has this logarithmic derivative everywhere. So has `exp ∘ D`, and
  -- they are equal.
  have everywhere (z) : A.HasLogDerivAt (g ∘ A.exp) z D := by
    have shifted : A.HasLogDerivAt ((g ∘ A.exp) ∘ (· - z)) z D :=
      moves.comp (by simp) ((hasFDerivAt_id z).sub_const z)
    simpa using! shifted.const_add (g (A.exp z))
  have composite (z) : A.HasLogDerivAt (A.exp ∘ D) z D :=
    (A.hasLogDerivAt_exp _).comp rfl D.hasFDerivAt (D.analyticAt z)
  exact ⟨D, eq_of_hasLogDerivAt (q := g ∘ A.exp) composite everywhere (by simp)⟩

/-- **The rational representation.** In real coordinates an endomorphism of `A` is given by an
integer matrix that commutes with the complex structure. -/
theorem exists_isComplexTorusHom_of_isMonHom :
    ∃ φ, IsComplexTorusHom A.periodMap.complexStructure A.periodMap.complexStructure φ ∧
      ∀ x, A.expRealCoord (φ.map (↑) *ᵥ x) = .ofMul ((A.expRealCoord x).toMul ≫ e) := by
  -- In real coordinates the linear lift `D` is a matrix `Φ` that keeps the periods, so an integer
  -- matrix.
  obtain ⟨D, lift⟩ := exists_linear_lift_of_isMonHom e
  let p := A.periodMap.toLinearEquiv
  let Φ := LinearMap.toMatrix' (p.symm.conj (D.toLinearMap.restrictScalars ℝ))
  have Φ_eq (y) : p (Φ *ᵥ y) = D (p y) := by simp [Φ]
  have J_eq (y) : p (A.periodMap.complexStructure *ᵥ y) = _ := p.apply_complexStructure_mulVec y
  have image (y) : A.expRealCoord (Φ *ᵥ y) = .ofMul ((A.expRealCoord y).toMul ≫ e) :=
    (congrArg A.exp (Φ_eq y)).trans (lift _)
  have periods (l) (hl : l ∈ intVectors _) : Φ *ᵥ l ∈ intVectors _ := by
    rw [← A.ker_expRealCoord, AddMonoidHom.mem_ker] at hl ⊢
    rw [image, hl]
    exact MonObj.one_comp e
  obtain ⟨φ, φ_eq : φ.map (↑) = Φ⟩ := exists_intCast_eq_of_mulVec_mem_intVectors periods
  refine ⟨φ, ext_iff_mulVec.2 fun y ↦ p.injective ?_, by simpa only [φ_eq] using image⟩
  simp [← mulVec_mulVec, φ_eq, Φ_eq, J_eq]

end Endomorphism

end AbelianVariety

end
