import Lib.Analysis.Calculus.Matrix
import Lib.Hermitian.PeriodMap.HodgeMetric
import Lib.MixedDomain.Adjoint
import Lib.MixedDomain.Analytic.Holomorphic

/-!
# The gauge: a real splitting of the weight filtration over a mixed domain

This file splits the weight filtration at each point of a mixed Shimura domain and differentiates
the splitting along holomorphic maps. The mixed Shimura datum `M` has the Lie algebra
`P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, where the grading element `w` acts by `0`, `1`, `2` on the semisimple part
`𝔢`, on `V` and on `W`. Write `ρ` for the action of `𝔢` on `V` and `ψ` for the bracket `V × V → W`.
A point of the domain is a triple `p = (y, v, s)` in `𝔢_ℝ × V_ℝ × W_ℂ`, with Hodge cocharacter
`μ ∈ P_ℂ`. A *translation* is the exponential of `ad` of a vector of `V ⊕ W`, and the *gauge* at `p`
(`Point.gauge`) is the matrix `U p` on `P_ℝ` of the translation by `-(v, Re s)`.

For an automorphism `a` the matrix `U (a • p) * a * (U p)⁻¹` is the block diagonal part of `a`
(`Point.gauge_smul_mul`). The derivative of the gauge is `dU = -ad (A) U` for a one-form `A`
(`Point.maurerCartan`, `fderiv_gauge`). Both `μ` and the holomorphic coordinate plus the
cocharacter of its centre are translates by `(v, s)` of vectors of `ℂ w ⊕ 𝔢_ℂ`. The gauge makes
such a translate an affine function, so one
formula (`map_gauge_mulVec_fderiv_of_eq_expAd`) differentiates both. Along a holomorphic map this
gives the Cauchy–Riemann equations (`IsHolomorphicMap.cauchyRiemann_fibre`), which express `A` and
the derivative of `μ` (`IsHolomorphicMap.map_gauge_mulVec_fderiv_μ`) by `dy`, `dv` and `d (Im s)`.
The graded Lie algebra carries the sum of the Hodge forms of its pieces (`gradedHodgeForm`). This is
used for the theorem of the fixed part in `Lib.MixedDomain.Monodromy.FixedPart` and for an invariant
metric in `New.Mixed.Dichotomy.InvariantMetric`.
-/

open Matrix Set Complex
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β}

/-- The *gauge* at the point `p = (y, v, s)`: the matrix of the unipotent automorphism
`exp (-ad (v, Re s))` of `P_ℝ`, which moves `p` to `(y, 0, i Im s)`. Its inverse carries the
summands of `P_ℝ` to a real splitting of the weight filtration that varies equivariantly with
`p`. -/
def Point.gauge (p : M.Point) : Matrix M.Index M.Index ℝ :=
  (M.expAd (-p.v) (-re ∘ p.s)).toLinearMap.toMatrix'

variable (p : M.Point)

/-- The gauge acts on `P_ℂ` as the translation by `-(v, Re s)`. -/
theorem Point.map_gauge : p.gauge.map ofReal =
    (M.expAd (-ofReal ∘ p.v) (-ofReal ∘ re ∘ p.s)).toLinearMap.toMatrix' := by
  -- Both are the series `1 + A + A² / 2` in the matrix `A` of `-ad (v, Re s)`.
  have complex (a) : (M.adMatrix ℝ a).map ofReal = M.adMatrix ℂ (ofReal ∘ a) :=
    map_adMatrix a ofRealHom
  simp [gauge, toMatrix'_expAd, Matrix.map_add, Matrix.map_smul, map_ofReal_mul, complex,
    ← coe_smul]

/-- The gauge is invertible. -/
theorem Point.isUnit_gauge : IsUnit p.gauge :=
  LinearMap.isUnit_toMatrix'_iff.2 <| (Module.End.isUnit_iff _).2 (M.expAd _ _).bijective

/-- **Equivariance of the gauge.** Let `a` be an automorphism, acting on `P_ℝ`, with the linear part
`L`. Then the gauges `U` at `p` and at `a • p` satisfy `U (a • p) * a = L * U p`. -/
theorem Point.gauge_smul_mul (a : M.Aut) :
    (a • p).gauge * (M.adjointRep ℤ a).map (↑) = a.linearMatrix ℝ * p.gauge := by
  -- Write `a = exp (4 l, m) L` and `L = (γ, g)`. Both sides are an exponential times `L`: on the
  -- left by the Campbell–Hausdorff formula, on the right by moving `L` past `exp (-v, -Re s)`.
  refine ext_iff_mulVec.2 fun c => ?_
  simp only [gauge, map_adjointRep, ← mulVec_mulVec, adjointRep_mulVec, LinearMap.toMatrix'_mulVec,
    LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, expAd_expAd, Aut.linearMatrix_mulVec_expAd]
  -- Compare the exponents, whose components lie in `V` and in `W`.
  congr 2 <;> ext
  · -- In `V`: `-(4 l + g v) + 4 l = -g v`.
    simp [mulVec_neg]
  · -- In `W`, as `ψ` is alternating:
    -- `-(m + Re s + ψ (4 l, g v) / 2) + m + ψ (-(4 l + g v), 4 l) / 2 = -Re s`.
    simp [M.pairing_swap (Int.cast ∘ a.l) (_ *ᵥ _)]
    ring

/-! ### The Hodge form of the graded Lie algebra -/

variable (M) in
/-- The quadratic form on `P_ℝ = ℝw ⊕ 𝔢_ℝ ⊕ V_ℝ ⊕ W_ℝ` that is the orthogonal sum of the Hodge forms
of `𝔢` and `V` at `y` and of the standard forms on `ℝw` and `W_ℝ`. It is a Hodge metric on the
associated graded of the weight filtration. -/
def gradedHodgeForm (y : Fin n → ℝ) : Matrix M.Index M.Index ℝ :=
  fromBlocks 1 0 0 <| fromBlocks (M.pure.hodgeForm y) 0 0 <|
    fromBlocks (M.fibreHodgeForm y) 0 0 1

/-- The linear part of an automorphism `a` is an isometry from the graded Hodge form at `p` to the
one at `a • p`. -/
theorem Aut.transpose_mul_gradedHodgeForm_mul (a : M.Aut) :
    (a.linearMatrix ℝ)ᵀ * M.gradedHodgeForm (a • p).y * a.linearMatrix ℝ =
      M.gradedHodgeForm p.y := by
  simp [Aut.linearMatrix, gradedHodgeForm, fromBlocks_transpose, fromBlocks_multiply,
    a.fibreHodgeForm_equivariant, a.isRealAut.isHom.transpose_mul_hodgeForm_mul a.isRealAut.isUnit]

/-- Along a holomorphic map `y` to `X` the graded Hodge form `H` is a Hodge metric with bound `8`
and the operator `K = ad (2 y)`, since each of its blocks is. That is, `dH(w) = H dK(i w)`, and `K`
is skew-adjoint for `H` with `|K v|² ≤ 8 |v|²`. -/
theorem isHodgeMetricAt_gradedHodgeForm {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {y : E → Fin n → ℝ} {Ω z} (hy : M.pure.IsHolomorphicMap y Ω) (hz : z ∈ Ω) :
    IsHodgeMetricAt 8 (fun u => M.adMatrix ℝ (.mk 0 ((2 : ℝ) • y u) 0 0))
      (fun u => M.gradedHodgeForm (y u)) z := by
  -- The operator is block diagonal: `2 ad y` on `𝔢`, the action of `2 y` on `V`, else zero.
  have blocks (x) : M.adMatrix ℝ (.mk 0 ((2 : ℝ) • x) 0 0) = fromBlocks 0 0 0
      (fromBlocks ((2 : ℝ) • M.pure.ad ℝ x) 0 0 (fromBlocks ((2 : ℝ) • M.rep ℝ x) 0 0 0)) :=
    ext_iff_mulVec.2 fun b => by ext1 <;> simp [fromBlocks_mulVec, smul_mulVec] <;> rfl
  simpa only [blocks] using! (IsHodgeMetricAt.const .one).fromBlocks <|
    (hy.isHodgeMetricAt hz).fromBlocks <|
      (M.isPolarizedRep.isHodgeMetricAt hy hz).fromBlocks (.const .one)

/-! ### Derivatives -/

/-- The one-form `A = (dv, Re ds - ψ (v, dv) / 2)` at `p = (y, v, s)`, with values in `V ⊕ W`. Here
`ψ` is the bracket `V × V → W`. It is the Maurer–Cartan form `g⁻¹ dg` of the translation
`g = exp (v, Re s)`. -/
def Point.maurerCartan : M.Point →ₗ[ℝ] M.LieAlg ℝ :=
  IsLinearMap.mk' (fun d => .mk 0 0 d.v (re ∘ d.s - (1 / 2 : ℝ) • M.pairing ℝ p.v d.v))
    (by constructor <;> intros <;> ext <;> simp <;> ring)

variable {E : Type} [NormedAddCommGroup E] {f : E → M.Point} {z : E}

section Real

variable [NormedSpace ℝ E]

/-- **The logarithmic derivative of the gauge.** Let `f = (y, v, s)` be real analytic at `z`. Then
the gauge `U = exp (-ad (v, Re s))` along `f` is real analytic at `z`, and `dU = -ad (A) U` there,
for the Maurer–Cartan form `A`. -/
theorem fderiv_gauge (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (Point.gauge ∘ f) z ∧ ∀ w,
    fderiv ℝ (Point.gauge ∘ f) z w =
      -M.adMatrix ℝ ((f z).maurerCartan (fderiv ℝ f z w)) * (f z).gauge := by
  -- Let `p = f z` and `a d = ad (A d)`.
  let p := f z
  let A := p.maurerCartan
  let a := (M.adMatrix ℝ).toLinearMap ∘ₗ A
  -- By the Campbell–Hausdorff formula the gauge at `q` is `exp (a (p - q))` times the gauge at `p`.
  have hausdorff (q : M.Point) :
      q.gauge = (M.expAd (A (p - q)).v (A (p - q)).s).toLinearMap.toMatrix' * p.gauge := by
    refine ext_iff_mulVec.2 fun b => ?_
    simp only [Point.gauge, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LieHom.coe_toLinearMap,
      LieEquiv.coe_toLieHom, expAd_expAd]
    congr 2 <;> ext <;> simp [A, Point.maurerCartan, M.pairing_swap p.v q.v] <;> ring
  -- Along `f` this exponential is `1 + B + B² / 2`, for `B u = a (p - f u)`.
  let B (u) := a (p - f u)
  have expand : Point.gauge ∘ f = fun u => (1 + (B u + (1 / 2 : ℝ) • (B u * B u))) * p.gauge :=
    funext fun u => (hausdorff (f u)).trans congr($(M.toMatrix'_expAd ..) * p.gauge)
  have hB : AnalyticAt ℝ B z := a.analyticAt_comp (analyticAt_const.sub hf)
  rw [expand]
  refine ⟨by fun_prop, fun w => ?_⟩
  -- We have `dB = -a d`. As `B z = 0`, the square has derivative zero at `z`.
  let d := fderiv ℝ f z w
  have dB := a.toContinuousLinearMap.hasFDerivAt.comp z
    (hf.differentiableAt.hasFDerivAt.const_sub p)
  have dU := ((dB.add ((dB.mul' dB).const_smul (1 / 2 : ℝ))).const_add 1).mul_const' p.gauge
  calc _ = (a (-d) + (1 / 2 : ℝ) • (B z * a (-d) + a (-d) * B z)) * p.gauge := congr($dU.fderiv w)
    _ = -a d * p.gauge := by simp [B, p]

/-- **The derivative of a translate**, read through the gauge. Let `f = (y, v, s)` and `ν`, with
values in the Lie algebra `P_ℂ = ℂ w ⊕ 𝔢 ⊕ V ⊕ W`, be real analytic at `z`. Suppose that `ν` is the
Hodge cocharacter of `f` at `z`, and that near `z` we have `ν = exp (ad (v, s)) (-1 / 2, x, 0, 0)`,
where `x` is the component of `ν` in `𝔢`. Then the gauge `U = exp (-ad (v, Re s))` at `f z` takes
`dν` to `(0, dx, dv / 2 + i ρ(y) dv, ds - ψ (v, dv) / 2)`. Here `ρ` is the action of `𝔢` on `V`, and
`ψ` is the bracket `V × V → W`. This applies to the cocharacter itself and to the holomorphic
coordinate centred at `f z` plus the cocharacter of `f z`. -/
theorem map_gauge_mulVec_fderiv_of_eq_expAd (hf : AnalyticAt ℝ f z) {ν : E → M.LieAlg ℂ}
    (hν : AnalyticAt ℝ ν z) (centre : ν z = (f z).μ)
    (translate : ∀ᶠ u in nhds z,
      ν u = M.expAd (ofReal ∘ (f u).v) (f u).s (.mk (-1 / 2) (ν u).x 0 0))
    (w : E) : let d := fderiv ℝ f z w
    (f z).gauge.map ofReal *ᵥ fderiv ℝ ν z w = LieAlg.mk 0 (fderiv ℝ ν z w).x
      ((1 / 2 : ℂ) • ofReal ∘ d.v + I • ofReal ∘ (M.rep ℝ (f z).y *ᵥ d.v))
      (d.s - (1 / 2 : ℂ) • ofReal ∘ M.pairing ℝ (f z).v d.v) := by
  -- The product `σ = U ν = (-1 / 2, x, 0, i Im s)` is affine in `(ν, f)`.
  intro d
  let σ (u) : M.LieAlg ℂ := (f u).gauge.map ofReal *ᵥ ν u
  let L := IsLinearMap.mk' (R := ℝ)
    (fun q : M.LieAlg ℂ × M.Point => LieAlg.mk (M := M) 0 q.1.x 0 (I • ofReal ∘ im ∘ q.2.s))
    (by constructor <;> intros <;> ext <;> simp <;> ring)
  have affine : σ =ᶠ[nhds z] fun u => LieAlg.mk (-1 / 2) 0 0 0 + L (ν u, f u) := by
    filter_upwards [translate] with u hu
    simp only [σ, Point.map_gauge, LinearMap.toMatrix'_mulVec]
    rw [hu]
    refine (M.expAd_expAd ..).trans ?_
    ext <;> simp [L, Complex.ext_iff, neg_div]
  -- So `σ` and `dσ` are known at `z`, where `x = -i y`.
  have value : σ z = .mk (-1 / 2) (-I • ofReal ∘ (f z).y) 0 (I • ofReal ∘ im ∘ (f z).s) := by
    rw [affine.eq_of_nhds, centre]
    ext <;> simp [L, Point.μ]
  have deriv : fderiv ℝ σ z w = LieAlg.mk 0 (fderiv ℝ ν z w).x 0 (I • ofReal ∘ im ∘ d.s) := by
    rw [affine.fderiv_eq, fderiv_const_add, L.fderiv_comp_apply (hν.prod hf),
      hν.differentiableAt.fderiv_prodMk hf.differentiableAt]
    rfl
  -- As `dU = -ad (A) U`, the product rule gives `U dν = dσ + [A, σ]`.
  let A := (f z).maurerCartan d
  have product : (f z).gauge.map ofReal *ᵥ fderiv ℝ ν z w =
      fderiv ℝ σ z w + ⁅ofReal ∘ A, σ z⁆ := by
    obtain ⟨hU, dU⟩ := fderiv_gauge hf
    let j := ofRealAm.mapMatrix (m := M.Index)
    have leibniz : fderiv ℝ σ z w =
        j (-M.adMatrix ℝ A * (f z).gauge) *ᵥ ν z + j (f z).gauge *ᵥ fderiv ℝ ν z w := by
      rw [← dU w]
      exact (mulVecBilin ℝ ℝ ∘ₗ j.toLinearMap).fderiv_comp₂_apply hU hν w
    have complex : j (M.adMatrix ℝ A) = M.adMatrix ℂ (ofReal ∘ A) := map_adMatrix A ofRealHom
    rw [leibniz, map_mul, map_neg, complex, ← mulVec_mulVec, neg_mulVec, adMatrix_mulVec]
    exact (neg_add_cancel_comm _ _).symm
  -- Compute the bracket in each component, and take real and imaginary parts.
  rw [product, value, deriv]
  ext <;> simp [A, Point.maurerCartan, Complex.ext_iff, smul_mulVec, neg_mulVec,
    ← ofReal_comp_rep_mulVec] <;> ring

end Real

variable [NormedSpace ℂ E] {Ω : Set E} (hf : M.IsHolomorphicMap f Ω) (hz : z ∈ Ω) (w : E)
include hf hz

/-- **The Cauchy–Riemann equations along the fibres.** For a holomorphic map `(y, v, s)` to the
domain and a tangent vector `w` we have `dv (i w) = -2 ρ(y) dv w` and
`Im ds (i w) = Re ds w - ψ (v, dv w) / 2`, the component in `W` of the Maurer–Cartan form. Here `ρ`
is the action of `𝔢` on `V`, and `ψ` is the bracket `V × V → W`. -/
theorem IsHolomorphicMap.cauchyRiemann_fibre : let d := fderiv ℝ f z
    (d (I • w)).v = -((2 : ℝ) • M.rep ℝ (f z).y *ᵥ (d w).v) ∧
      im ∘ (d (I • w)).s = ((f z).maurerCartan (d w)).s := by
  -- The sum `ν` of the cocharacter of `f z` and the coordinate centred there is holomorphic. It
  -- is the translate by `(v, s)` of a pure vector.
  have centre := hf.mapsTo hz
  let ν (u) := (f z).μ + (f z).coord (f u)
  have holomorphic : AnalyticAt ℂ ν z := analyticAt_const.add (hf.analyticAt_coord z hz)
  have translate : ∀ᶠ u in nhds z,
      ν u = M.expAd (ofReal ∘ (f u).v) (f u).s (.mk (-1 / 2) (ν u).x 0 0) := by
    filter_upwards [hf.eventually_mem z hz] with u hu
    simp only [ν, Point.μ_add_coord centre hu]
    ext1 <;>
      simp [Point.abelianFibreCoord, Point.centralCoord, abelianFibreProj, sub_mulVec,
        smul_mulVec, neg_div]
  -- So the vector `c = U dν` is complex linear, and we know its components in `V` and `W`.
  let c (w) : M.LieAlg ℂ := (f z).gauge.map ofReal *ᵥ fderiv ℝ ν z w
  have rotate : c (I • w) = I • c w := by
    simp [c, (holomorphic.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv, mulVec_smul]
  have components := map_gauge_mulVec_fderiv_of_eq_expAd (hf.analyticOnNhd z hz)
    holomorphic.restrictScalars (by simp [ν]) translate
  -- The real part in `V` is the first equation, and the imaginary part in `W` is the second.
  constructor
  · ext j
    simpa [c, components] using congr(2 * (($rotate).v j).re)
  · ext k
    simpa [c, components, Point.maurerCartan] using congr((($rotate).s k).im)

/-- **The derivative of the Hodge cocharacter** `μ` along a holomorphic map `(y, v, s)` to the
domain. Let `U = exp (-ad (v, Re s))` be the gauge, put `t = Im s`, and let `w` be a tangent vector.
Then `U (dμ w)` is the vector `(-i dy w, (dv w - i dv (i w)) / 2, dt (i w) + i dt w)` of
`𝔢 ⊕ V ⊕ W`. So it is a complex combination of `dy`, `dv` and `dt`, as the theorem of the fixed part
needs. -/
theorem IsHolomorphicMap.map_gauge_mulVec_fderiv_μ : let d := fderiv ℝ f z
    (f z).gauge.map ofReal *ᵥ fderiv ℝ (Point.μ ∘ f) z w = LieAlg.mk 0 (-I • ofReal ∘ (d w).y)
      ((1 / 2 : ℂ) • (ofReal ∘ (d w).v - I • ofReal ∘ (d (I • w)).v))
      (ofReal ∘ im ∘ (d (I • w)).s + I • ofReal ∘ im ∘ (d w).s) := by
  -- The cocharacter is a translate by `(v, s)`, and its component in `𝔢` is `-i y`.
  intro d
  have real := hf.analyticOnNhd z hz
  have hμ : AnalyticAt ℝ (Point.μ ∘ f) z := (Point.analyticAt_μ _).comp real
  have pure : (fderiv ℝ (Point.μ ∘ f) z w).x = -I • ofReal ∘ (d w).y := by
    let L := -I • ofRealAm.toLinearMap.compLeft _ ∘ₗ (Point.y (M := M)).toLinearMap
    exact ((LieAlg.x.restrictScalars ℝ).fderiv_comp_apply hμ w).symm.trans
      (L.fderiv_comp_apply real w)
  obtain ⟨abelian, toric⟩ := hf.cauchyRiemann_fibre hz w
  rw [map_gauge_mulVec_fderiv_of_eq_expAd real hμ rfl (.of_forall fun u => (f u).μ_eq_expAd),
    pure]
  -- Take real and imaginary parts in each component, and use the Cauchy–Riemann equations.
  ext <;> simp [d, abelian, toric, Point.maurerCartan, Complex.ext_iff]

end PolarizedMixedDatum
