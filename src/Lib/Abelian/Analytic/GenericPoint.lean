import Lib.Abelian.Analytic.Uniformization
import Lib.Field.Automorphism.GenericPoint

/-!
# Almost all complex points of an abelian variety are generic

This file compares rational functions on an abelian variety with functions on its complex torus. Let
`A` be an abelian variety of dimension `g` over a subfield `K` of `ℂ`, with the exponential map
`exp : ℂ^g → A(ℂ)`. A complex point is called generic if it is given by an embedding of the function
field of `A` in `ℂ` over `K` (`pointOfEmbedding`). At such a point every rational function is
analytic, and its partial derivatives are given by the invariant vector fields
(`valueAtExp_of_exp_eq`). If `K` is countable, then `exp z` is generic for almost all `z`
(`ae_exp_mem_range_pointOfEmbedding`).

The idea is that at almost every point the directional derivatives of countably many functions are
induced by derivations of `ℂ` (`ae_exists_derivation_eq_fderiv`), and a point with independent
derivatives along `g` derivations is generic. The results are used to integrate top forms
(`Lib.Abelian.Analytic.InvariantForm`) and in `Lib.Theta.HeightComparison.IsogenyMatrix`.
-/

open AlgebraicGeometry Filter MeasureTheory Topology

variable (k : Type) {E β : Type} [Field k] [Countable k] [Algebra k ℂ] [Countable β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

open SeveralVariables in
/-- Let `k` be a countable subfield of `ℂ`, and `f i` countably many functions on a real vector
space of finite dimension. For almost every `z` and every direction `v` there is a `k`-derivation of
`ℂ` that takes the value `f i z` to the derivative of `f i` at `z` in the direction `v`, for all
`f i` that are real analytic at `z`. -/
theorem ae_exists_derivation_eq_fderiv (f : β → E → ℂ) : ∀ᵐ z, ∀ v, ∃ D : Derivation k ℂ ℂ,
    ∀ i, AnalyticAt ℝ (f i) z → D (f i z) = fderiv ℝ (f i) z v := by
  -- Let `S` be the ring of the polynomials in `f` that are analytic at `z`. For almost every `z`
  -- those with the value zero have the derivative zero.
  filter_upwards [ae_all_iff.2 fun q : MvPolynomial β k ↦ ae_fderiv_eq_zero_of_eq_zero (q.aeval f)]
    with z generic v
  let S := (MvPolynomial.aeval (R := k) f).range ⊓ analyticAtSubalgebra ℝ k z
  have smooth (g : S) : DifferentiableAt ℝ g.1 z := g.2.2.differentiableAt
  algebraize [(S.eval z).toRingHom]
  -- The derivative in the direction `v` is a derivation on `S`, which acts on `ℂ` by the values at
  -- `z`.
  let along : Derivation k S ℂ := .mk'
    { toFun g := fderiv ℝ g.1 z v
      map_add' g h := congr($(fderiv_add (smooth g) (smooth h)) v)
      map_smul' c g := congr($(fderiv_const_smul (smooth g) c) v) }
    fun g h ↦ congr($(fderiv_mul (smooth g) (smooth h)) v)
  -- It kills the functions with the value zero, so it is induced by a derivation of `ℂ`.
  have kills : ∀ g : S, g.1 z = 0 → along g = 0 := by
    rintro ⟨g, ⟨q, rfl : q.aeval f = g⟩, analytic⟩ zero
    exact congr($(generic q analytic zero) v)
  obtain ⟨D, extension : ∀ g : S, D (g.1 z) = along g⟩ := along.exists_extension_of_ker kills
  exact ⟨D, fun i analytic ↦ extension ⟨f i, ⟨.X i, by simp⟩, analytic⟩⟩

namespace AbelianVariety

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {z : Fin A.dim → ℂ} {χ : A.functionField →ₐ[K] ℂ} {U : A.toOver.left.Opens}

/-- The value at `exp z` of a rational function on `A`, set to zero if the function is not regular
there. -/
noncomputable def valueAtExp (f : A.functionField) (z : Fin A.dim → ℂ) : ℂ :=
  evalAt (L := ℂ) (A.exp z).toMul.left f

/-- Let `s` be a section over an affine open set that contains `exp z`. As a function on `ℂ^g`, the
rational function given by `s` (its germ at the generic point) has the value `s(exp z)` at `z`, is
analytic at `z`, and has there the derivative `∑ₗ (Vₗ s)(exp z) vₗ` in the direction `v`. Here the
`Vₗ` are the invariant vector fields that are the coordinate directions at the origin. -/
theorem valueAtExp_germ (hU : IsAffineOpen U) [Nonempty U] (hz : PointMem (A.exp z) U) (s) :
    letI f := A.valueAtExp (A.toOver.left.germToFunctionField U s)
    f z = pointValue (A.exp z) U s ∧ AnalyticAt ℂ f z ∧
      ∀ v, fderiv ℂ f z v = ∑ l,
        pointValue (A.exp z) U (A.invariantVectorFieldOn hU l s) * v l := by
  have near : (fun y ↦ pointValue (A.exp y) U s) =ᶠ[𝓝 z]
      A.valueAtExp (A.toOver.left.germToFunctionField U s) :=
    ((A.hasLogDerivAt_exp z).eventually_pointMem hz).mono fun _ mem ↦
      (evalAt_germ (pointMem_iff_closedPoint_mem.1 mem) s).symm
  obtain ⟨analytic, derivative⟩ := (A.hasLogDerivAt_exp z).analyticAt_and_fderiv_eq hz s
  exact ⟨near.eq_of_nhds.symm, analytic.congr near, by simpa [near.fderiv_eq] using derivative hU⟩

/-- **The invariant vector fields `Vₗ` are the partial derivatives on the torus.** Let `exp z` be
the point given by an embedding `χ` of the function field in `ℂ`. As a function on `ℂ^g`, a rational
function `f` has the value `χ f` at `z`, is analytic at `z`, and has there the derivative
`∑ₗ vₗ χ (Vₗ f)` in the direction `v`. -/
theorem valueAtExp_of_exp_eq (hz : A.exp z = A.pointOfEmbedding χ) (f : A.functionField) :
    A.valueAtExp f z = χ f ∧ AnalyticAt ℂ (A.valueAtExp f) z ∧
      ∀ v, fderiv ℂ (A.valueAtExp f) z v = ∑ l, v l * χ (A.invariantVectorField l f) := by
  obtain ⟨U, hU, _, s, rfl⟩ := A.exists_germToFunctionField_eq f
  have values := A.valueAtExp_germ hU (hz ▸ pointMem_pointOfEmbedding χ) s
  rw [hz] at values
  simpa [pointValue_pointOfEmbedding, A.invariantVectorField_germToFunctionField hU,
    mul_comm] using values

/-- If a derivation `δ` of `ℂ` acts on the values at `exp z` of the rational functions as the
real derivative in the direction `v`, then the logarithmic derivative of the point `exp z` along `δ`
is `v`. -/
theorem logDeriv_exp {δ : Derivation K ℂ ℂ} {v} (along : ∀ f, AnalyticAt ℝ (A.valueAtExp f) z →
    δ (A.valueAtExp f z) = fderiv ℝ (A.valueAtExp f) z v) : A.logDeriv δ (A.exp z) = v := by
  obtain ⟨U, hU, mem⟩ := (A.exp z).exists_isAffineOpen_pointMem
  have := mem.nonempty
  refine (A.logDeriv_eq_iff hU mem).2 fun s ↦ ?_
  obtain ⟨value, analytic, derivative⟩ := A.valueAtExp_germ hU mem s
  -- The function of `s` is complex analytic, so its real derivative is the complex one.
  have real := along _ analytic.restrictScalars
  rw [analytic.differentiableAt.fderiv_restrictScalars ℝ] at real
  simpa only [value, mul_comm] using! real.trans (derivative v)

variable [Countable K]

instance : Countable A.functionField := A.isModel_functionField.essFiniteType.countable

/-- **Almost all points are generic.** If `K` is countable, then for almost every `z` the point
`exp z` is given by an embedding of the function field in `ℂ`. -/
theorem ae_exp_mem_range_pointOfEmbedding : ∀ᵐ z, A.exp z ∈ Set.range A.pointOfEmbedding := by
  -- For each `v` the logarithmic derivative of `exp z` along some derivation `D v` of `ℂ` is `v`.
  filter_upwards [ae_exists_derivation_eq_fderiv K A.valueAtExp] with z derivation
  choose D hD using derivation
  -- A point with independent logarithmic derivatives is generic. Take the rows of the unit matrix.
  exact A.mem_range_pointOfEmbedding_of_det_ne_zero (μ := 1) (fun _ ↦ A.logDeriv_exp (hD _))
    (Matrix.det_one.trans_ne one_ne_zero)

end AbelianVariety
