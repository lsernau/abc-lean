import Lib.Automorphic.Holomorphic.VanishingIdeal
import Lib.Hermitian.IntegralModel.WronskianChart

/-!
# Order of vanishing at points of the tower

This file compares the complex and the formal order of vanishing of a form at a point.
`T` is a canonical tower over a datum `D` (a Lie algebra `𝔤` of
rank `n` over `ℤ` with a period point, imitating an adjoint Shimura datum): the congruence covers of
a projective model of `Γ\X`, the *lowest model*, with coordinates `θ_i`. *Symmetries* of its ring of
forms are Hecke maps times *deck maps*, which fix the `θ_i`. A *point* `ξ` is a ring map from the
forms to a field `Ω` in a chart, with translates `ξψ : F ↦ ξ(ψF)`.

A *formal deformation* of a point `y` of the domain is a ring map from the forms to
`ℂ⟦X₁, …, X_dim⟧` whose constant term is evaluation at `y`, up to a scalar on the cone. A complex
combination of forms of one degree with a zero of order `d` at `y` has order `d` along every
deformation (`sum_smul_mem_pow`), by the chain rule in an étale chart; the chart comes from a smooth
model at some place. So symmetries, and automorphisms of `ℂ` over the field of definition, preserve
orders (`smul_mem_vanishingIdeal`). The two results are used in `Display.Transfer`, on the transfer
of vanishing between isogenous points, and in `Translates.Determinant.Liouville`.
-/

open MvPowerSeries

open Matrix in
/-- Let the `d θ i` generate the differentials of `A`. Let `s` and `t` be ring maps from `A` to
complex power series with the same constant terms, so deformations of one point. Let the Jacobian
determinant of the `s (θ i)` be a unit. If a complex combination of the `s (x k)` vanishes to order
`d`, so does the same combination of the `t (x k)`. -/
theorem MvPowerSeries.sum_smul_mem_pow_of_isUnit_jacobian {A κ α : Type} [CommRing A]
    [Fintype κ] [DecidableEq κ] [Fintype α] {θ : κ → A} {x : α → A}
    {c : α → ℂ} {d : ℕ}
    (span : Submodule.span A (.range fun i ↦ KaehlerDifferential.D ℤ A (θ i)) = ⊤)
    {s t : A →+* MvPowerSeries κ ℂ} (origin : ∀ a, constantCoeff (s a) = constantCoeff (t a))
    (parameters : IsUnit (Derivation.jacobian pderiv (s ∘ θ)).det)
    (mem : ∑ k, c k • s (x k) ∈ idealOfVars κ ℂ ^ d) :
    ∑ k, c k • t (x k) ∈ idealOfVars κ ℂ ^ d := by
  -- The partial derivatives `b k i` of the `x k` in the coordinates lose one order along `s`.
  set M := Derivation.jacobian pderiv (s ∘ θ)
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    obtain ⟨zero, partials⟩ := mem_idealOfVars_pow_succ_iff_pderiv_mem.1 mem
    choose b rule using fun k ↦ KaehlerDifferential.exists_chain_rule span (x k)
    have chain (u : A →+* MvPowerSeries κ ℂ) (q) : pderiv q (∑ k, c k • u (x k)) =
        ∑ i, (∑ k, c k • u (b k i)) * pderiv q (u (θ i)) := by
      simp only [map_sum, Derivation.map_smul, rule _ u _ (by simp), Finset.smul_sum,
        Finset.sum_mul, smul_mul_assoc]
      exact Finset.sum_comm
    -- Along `s` solve the chain rule, an invertible system, for the combinations `B i` of the
    -- `b k i`.
    let B (i) := ∑ k, c k • s (b k i)
    have order (i) : B i ∈ idealOfVars κ ℂ ^ d := by
      refine mem_of_sum_smul_mem (isUnit_det_transpose M parameters) (fun q ↦ ?_) i
      simpa [chain, B, M, mul_comm] using partials q
    -- By induction they have this order along `t`, and so have the derivatives of the sum.
    refine mem_idealOfVars_pow_succ_iff_pderiv_mem.2 ⟨by simpa [origin] using zero, fun q ↦ ?_⟩
    rw [chain]
    exact sum_mem fun i _ ↦ Ideal.mul_mem_right _ _ (ih (order i))

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p d m : ℕ}

/-! ### Complex and formal orders of vanishing -/

variable [Fact p.Prime] (v : PadicPlace p) [r : T.GoodReduction v] {y : D.domain}
include r

/-- **The complex order of vanishing bounds the formal one.** If a combination of forms of one
degree has a zero of order `d` at `y`, then it vanishes to order `d` along every formal deformation
`t` of the point, a map to power series whose constant term is evaluation at `y` up to a scalar on
the cone. The place `v` of good reduction serves only to supply étale charts. -/
theorem sum_smul_mem_pow {t : T.formRing →+* MvPowerSeries (Fin D.dim) ℂ}
    {α : Type} [Fintype α] {F : α → T.formRing} {a : α → ℂ} (hF : ∀ k, IsHomogeneous m (F k))
    (vanishes : ∑ k, a k • formToHolomorphic (F k) ∈ D.vanishingIdeal y d)
    (origin : IsScalarMultiple (constantCoeff.comp t) (evalForm (y, 1))) :
    ∑ k, a k • t (F k) ∈ idealOfVars _ ℂ ^ d := by
  -- Compare `t` with the Taylor series `s` of the forms, read as functions. There the order is `d`.
  have hδ := D.fixedChart.isCommuting_derivation
  let τ := hδ.taylorHom (evalAtPoint y)
  let s := τ.toRingHom.comp (formToHolomorphic : T.formRing →+* _)
  have same : IsScalarMultiple (constantCoeff.comp s) (evalForm (y, 1)) := .of_forall_eq <| by
    simp [s, τ, Derivation.constantCoeff_taylor, formToHolomorphic_apply]
  have order : ∑ k, a k • s (F k) ∈ idealOfVars _ ℂ ^ d := by
    simpa using! (D.fixedChart.vanishingIdeal_eq_comap y).le vanishes
  -- Pass to the values `s'` and `t'` of the functions on a chart `J` that contains `y`.
  obtain ⟨J, ne⟩ := ‹T.IsCanonical›.exists_wronskianChart _ y.2
  have unit {u : T.formRing →+* MvPowerSeries (Fin D.dim) ℂ}
      (origin : IsScalarMultiple (constantCoeff.comp u) (evalForm (y, 1))) :
      IsUnit (u (T.coord (J 0))) := by
    obtain ⟨c, -, scale⟩ := origin
    refine isUnit_iff_constantCoeff.2 (Ne.isUnit fun zero ↦ ne ?_)
    simpa [evalForm_coord, zero] using scale 1 _ (isHomogeneous_coord (J 0))
  obtain ⟨s', hs, s_eq⟩ := exists_mem_evaluationGraph_range (unit same)
  obtain ⟨t', ht, t_eq⟩ := exists_mem_evaluationGraph_range (unit origin)
  simp only [s_eq (hF _), t_eq (hF _), ← mul_smul_comm, ← Finset.mul_sum,
    Ideal.unit_mul_mem_iff_mem, (unit same).pow, (unit origin).pow] at order ⊢
  -- The affine coordinates are parameters along `s'`: their Jacobian `Δ` divides the series of the
  -- Wronskian `V`, which is not zero at `y`.
  let θ (i) := T.coord (J i)
  let w := s (θ 0)
  let f (i) := s' ⟨J.ξ (θ i), θ i, rfl⟩
  let Δ := (Derivation.jacobian (pderiv ·) (f ·.succ)).det
  let V := Derivation.wronskian D.fixedChart.derivation (formToHolomorphic <| θ ·)
  have one : f 0 = 1 := (congrArg s' (Subtype.ext J.ξ_coord)).trans s'.map_one
  have scaled : τ ∘ (formToHolomorphic <| θ ·) = (w * f ·) :=
    funext fun i ↦ by simpa using! s_eq (isHomogeneous_coord (J i))
  have series : τ V = w ^ (D.dim + 1) * Δ := by
    rw [Derivation.map_wronskian fun _ _ ↦ hδ.pderiv_taylor .., scaled, Derivation.wronskian_mul,
      Derivation.wronskian_eq_det _ one]
  have value : constantCoeff (τ V) = D.wronskians T.baseModel.θ y J :=
    (Derivation.constantCoeff_taylor ..).trans <| D.fixedChart.wronskian_apply <| by
      simp [θ, formToHolomorphic_apply, evalForm_coord]
  have parameters : IsUnit Δ := by
    apply isUnit_of_mul_isUnit_right
    rw [← series, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, value]
    exact J.wronskian_ne_zero T.weight_pos y.2 ne
  -- So the order passes from `s'` to `t'`: both deform evaluation at `y`, and these functions are
  -- étale over the chart.
  have centre (f) : constantCoeff (s' f) = constantCoeff (t' f) :=
    evaluationGraph.unique (evaluationGraph.of_isScalarMultiple (evaluationGraph.map (hs f) _) same)
      (evaluationGraph.of_isScalarMultiple (evaluationGraph.map (ht f) _) origin)
  have etale := formallyEtale_range v J
  have := PadicPlace.integers.formallyEtale r.unramified
  exact sum_smul_mem_pow_of_isUnit_jacobian ((r.etale J).span_eq_top etale.formallyUnramified)
    centre parameters order

/-- **Markings keep orders.** Let the conjugate by `φ` of the translate of `x` by `ψ` be the point
`y`, up to a scalar on the cone; for `y = x` this says that `ψ⁻¹` is a marking of `φ`, a symmetry
that moves level structures as `φ` does (`Point.IsMarking`). If a homogeneous form `F` has a zero of
order `d` at `y`, then `ψ F` has one at `x`. -/
theorem smul_mem_vanishingIdeal {x : D.domain} {ψ : T.Symmetry} {φ : ℂ →+* ℂ} {F : T.formRing}
    (moves : (((Point.ofCone (x, 1)).translate ψ).map φ).IsMultiple (.ofCone (y, 1)))
    (hF : IsHomogeneous m F) (vanishes : formToHolomorphic F ∈ D.vanishingIdeal y d) :
    formToHolomorphic (ψ • F) ∈ D.vanishingIdeal x d := by
  -- The Taylor series at `x` of the `ψ G`, conjugated by `φ`, are a formal deformation `t` of `y`.
  let s := (D.fixedChart.isCommuting_derivation.taylorHom (evalAtPoint x)).toRingHom.comp
    (formToHolomorphic : T.formRing →+* _)
  let t := (MvPowerSeries.map φ).comp (s.compSMul ψ)
  have centre : constantCoeff.comp t = φ.comp ((evalForm (x, 1)).compSMul ψ) :=
    RingHom.ext fun G ↦ by simp [t, s, Derivation.constantCoeff_taylor, formToHolomorphic_apply]
  have order : ∑ _ : Unit, (1 : ℂ) • t F ∈ idealOfVars _ ℂ ^ d :=
    sum_smul_mem_pow v (fun _ ↦ hF) (by simpa) (by rwa [centre])
  -- Conjugation by `φ` does not change which coefficients vanish.
  have descended : s (ψ • F) ∈ idealOfVars _ ℂ ^ d := by
    simpa [t, mem_idealOfVars_pow_iff] using order
  exact (D.fixedChart.vanishingIdeal_eq_comap x).ge descended

end HermitianDatum.CongruenceTower
