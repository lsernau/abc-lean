import Lib.Analysis.PolyBounded
import Lib.Complex.Holomorphic.Roots
import Lib.Complex.RiemannDomain.Plurisubharmonic
import Lib.Polynomial.Norm.Exhaustion
import Lib.Polynomial.Norm.Growth
import Lib.Complex.Variety.Etale
import Lib.Complex.Variety.Finite

/-!
# The complex points of an étale algebra

This file passes from étale algebras to complex covering spaces. Let `k ⊆ ℂ`, and let `B` be étale
over the polynomial ring `k[z]`, with `z` indexed by a finite set `σ`. By the implicit function
theorem `z` is a local homeomorphism from the complex points of `B` to `ℂ^σ` (`etale.domain`). If
`B` is finite over `k[z, 1 / Δ]`, it is a covering of `ℂ^σ ∖ {Δ = 0}` with finite fibres
(`isCoveringMapOn`, `finite_fiber`), by Cauchy's bound for roots. The file `Variety.EtaleModel`
applies this to function fields.

Reference: Grothendieck, Raynaud, Revêtements étales et groupe fondamental (SGA 1), 1971, XII Thm
5.1; cf. Grauert, Remmert, Komplexe Räume, 1958.
-/

open MvPolynomial Topology
open FunctionField (partials)

/-- **The Jacobian criterion**, in one direction. An étale algebra is `R[X₁, …, Xₙ] / (f₁, …, fₙ)`,
with as many equations as unknowns and with an invertible Jacobian `det (∂fⱼ / ∂Xᵢ)`. The condition
on `P.map` says that the rows of this determinant are indexed by the unknowns themselves. -/
theorem Algebra.Etale.exists_square_presentation (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Etale R S] :
    ∃ (ι : Type) (_ : Fintype ι) (P : SubmersivePresentation R S ι ι), ∀ i, P.map i = i := by
  obtain ⟨ι, κ, _, _, P, dim⟩ := (iff_isStandardSmoothOfRelativeDimension_zero.1 ‹_›).out
  let e := Equiv.ofBijective _ (P.map_inj.bijective_of_nat_card_le (Nat.le_of_sub_eq_zero dim))
  exact ⟨κ, .ofFinite κ, P.reindex e (.refl κ), e.symm_apply_apply⟩

namespace ComplexPoint

variable {k B σ : Type*} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] {z : σ → B}
  {Δ : MvPolynomial σ k} (hz : Algebra.FiniteEtaleAway z Δ)

section Etale

variable [Fintype σ] (etale : Algebra.IsEtaleCoordinates k z)
include etale

/-- Let `B` be étale over `k[z]`. Near each complex point `y` of `B` the map `z` to `ℂ^σ` has a
local inverse `s`, along which every element of `B` is analytic at the image of `y`. -/
theorem exists_analytic_local_inverse (y : ComplexPoint k B) :
    ∃ s : (σ → ℂ) → ComplexPoint k B, (∀ b, AnalyticAt ℂ (s · b) (y ∘ z)) ∧
      (∀ᶠ u : ComplexPoint k B in 𝓝 y, s (u ∘ z) = u) ∧ ∀ᶠ ξ in 𝓝 (y ∘ z), s ξ ∘ z = ξ := by
  -- Present `B` as `k[z][X₁, …, Xₙ] / (f₁, …, fₙ)`, with an invertible Jacobian.
  classical
  let := (aeval z : MvPolynomial σ k →ₐ[k] B).toAlgebra
  have : Algebra.Etale (MvPolynomial σ k) B := etale
  obtain ⟨ι, _, P, square⟩ := Algebra.Etale.exists_square_presentation (MvPolynomial σ k) B
  -- The values `w` of the `X i` at `y` are a simple solution of `f = 0`. The solutions near it are
  -- the graph of a function `ρ`.
  let x (ξ : σ → ℂ) := (aeval (R := k) ξ).toRingHom
  let w := y ∘ P.val
  have hx (F) : AnalyticAt ℂ (x · F) (y ∘ z) :=
    .aeval_mvPolynomial (analyticAt_pi_iff.1 analyticAt_id) F
  have value (u : ComplexPoint k B) (F) : eval₂ (x (u ∘ z)) (u ∘ P.val) F = u (aeval P.val F) := by
    have above : u.toRingHom.comp (algebraMap _ B) = x (u ∘ z) := RingHom.ext (comp_aeval_apply z u)
    exact above ▸ (map_aeval P.val u.toRingHom F).symm
  have jacobian : (Matrix.of fun i j ↦ eval₂ (x (y ∘ z)) w (pderiv i (P.relation j))).det =
      y P.jacobian := by
    rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply, AlgHom.map_det, AlgHom.map_det]
    congr! 1
    ext i j
    simp [w, value, P.jacobiMatrix_apply, square]
  obtain ⟨ρ, hρ, centre, graph⟩ := exists_analyticAt_eval₂_eq_zero_iff hx (by simp [w, value])
    (jacobian.trans_ne (P.jacobian_isUnit.map y).ne_zero)
  -- Each solution is a point `s ξ` of `B`.
  have points : ∀ᶠ ξ in 𝓝 (y ∘ z), ∃ s : ComplexPoint k B,
      ∀ F, s (aeval P.val F) = eval₂ (x ξ) (ρ ξ) F := by
    rw [← centre] at graph
    filter_upwards [(continuousAt_id.prodMk hρ.continuousAt).eventually graph] with ξ root
    have kernel : RingHom.ker (aeval P.val) ≤ RingHom.ker (eval₂Hom (x ξ) (ρ ξ)) := by
      rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker, Ideal.span_le]
      exact Set.range_subset_iff.2 (root.2 rfl)
    exact ⟨_, AlgHom.liftOfSurjective_apply ((aeval P.val).restrictScalars k)
      P.aeval_val_surjective (aevalTower (aeval ξ) (ρ ξ)) kernel⟩
  obtain ⟨s, hs⟩ := points.choice
  -- Every element of `B` is a polynomial `F` in the `X i`, and `z i` is a constant one.
  have analytic : ∀ b, AnalyticAt ℂ (s · b) (y ∘ z) := P.aeval_val_surjective.forall.2 fun F ↦
    (analyticAt_eval₂ hx hρ F).congr (hs.mono fun ξ eq ↦ (eq F).symm)
  have above : ∀ᶠ ξ in 𝓝 (y ∘ z), s ξ ∘ z = ξ := hs.mono fun ξ eq ↦ funext fun i ↦ by
    simpa [x, RingHom.algebraMap_toAlgebra] using eq (C (X i))
  -- A point `u` near `y` gives a solution near `w`, so it is `s ξ` for the point `ξ` below it.
  have solution : Continuous fun u : ComplexPoint k B ↦ (u ∘ z, u ∘ P.val) := by fun_prop
  refine ⟨s, analytic, ?_, above⟩
  filter_upwards [solution.fst.continuousAt hs, solution.continuousAt graph] with u eq root
  refine AlgHom.ext (P.aeval_val_surjective.forall.2 fun F ↦ ?_)
  rw [eq, root.1 (by simp [value]), value]

/-- The complex points of an algebra that is étale over `k[z]`, as a Riemann domain over `ℂ^σ`: the
projection by the values of `z` is a local homeomorphism. -/
noncomputable def _root_.Algebra.IsEtaleCoordinates.domain :
    RiemannDomain (ComplexPoint k B) (σ → ℂ) where
  toFun x i := x (z i)
  isLocalHomeomorph := by
    choose s analytic left right using exists_analytic_local_inverse etale
    have injective : IsLocallyInjective fun (x : ComplexPoint k B) i ↦ x (z i) :=
      isLocallyInjective_iff_nhds.2 fun y ↦ ⟨_, left y, Set.LeftInvOn.injOn fun _ ↦ id⟩
    refine injective.isLocalHomeomorph (by fun_prop) (.of_nhds_le fun y ↦ ?_)
    refine Filter.le_map_of_right_inverse (right y) (tendsto_iff.2 fun b ↦ ?_)
    simpa only [(left y).self_of_nhds] using! (analytic y b).continuousAt.tendsto

/-- Each element of `B` is a holomorphic function on the complex points. -/
theorem holomorphic_apply (b : B) : etale.domain.Holomorphic (· b) := by
  -- Near `y` it is the analytic function `s ξ b` of the coordinates `ξ`.
  intro y
  obtain ⟨s, analytic, left, -⟩ := exists_analytic_local_inverse etale y
  exact (analytic b).congr <| (etale.domain.comp_comp_sheet _ y).symm.trans <|
    etale.domain.comp_sheet_congr (left.mono fun u eq ↦ congr($eq b))

/-- **The chain rule** in the coordinates `z`. Let the complex points of `B` form a Riemann domain
`p` on which the elements of `B` are holomorphic. Then `da = ∑ᵢ (∂a / ∂zᵢ) dzᵢ` at every point, with
the algebraic partial derivatives. -/
theorem fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : RiemannDomain (ComplexPoint k B) E} (hp : ∀ b, p.Holomorphic (· b))
    (x : ComplexPoint k B) (v : E) (a : B) :
    p.fderiv ℂ (· a) x v = ∑ i, x (partials k z i a) * p.fderiv ℂ (· (z i)) x v := by
  -- `B` maps to the holomorphic functions, of which differentiation along `v` is a derivation.
  let φ : B →ₐ[k] p.holomorphic := (AlgHom.pi id).codRestrict (p.holomorphic.restrictScalars k) hp
  let D := (p.derivation v).restrictScalars k
  have chain : D (φ a) = ∑ i, φ (partials k z i a) • D (φ (z i)) := etale.apply_algHom φ D a
  simpa using! congr(($chain).1 x)

end Etale

include hz in
/-- No complex point of `B` lies over the hypersurface `Δ = 0`. -/
theorem aeval_ne_zero (x : ComplexPoint k B) : aeval (x ∘ z) Δ ≠ 0 :=
  (comp_aeval_apply z x Δ).symm.trans_ne (hz.isUnit.map x).ne_zero

variable [Fintype σ]
include hz

open Set

/-- Each `b ∈ B` is bounded by a power of the exhaustion `2 + ‖z‖ + 1 / |Δ(z)|`, which is large near
infinity and near `Δ = 0`. -/
theorem isPolyBounded_apply (b : B) :
    IsPolyBounded ⊤ (fun x : ComplexPoint k B ↦ x b) fun x ↦ Δ.exhaustion (x ∘ z) := by
  -- It is an integral element `Δ(z) ^ n b` times a power of `1 / Δ(z)`.
  obtain ⟨n, integral⟩ := hz.exists_isIntegralElem b
  set E := fun x : ComplexPoint k B ↦ Δ.exhaustion (x ∘ z)
  have coords : IsPolyBounded ⊤ (fun x : ComplexPoint k B ↦ x ∘ z) E := Δ.isPolyBounded_exhaustion _
  have inv : IsPolyBounded ⊤ (fun x ↦ (x (aeval z Δ))⁻¹) E := isPolyBounded_self.of_le <|
    .of_forall fun x ↦ by simpa [comp_aeval_apply] using! Δ.inv_norm_aeval_le_exhaustion (x ∘ z)
  refine ((inv.pow n).mul ((isPolyBounded_apply_of_isIntegralElem integral).comp coords)).congr
    (.of_forall fun x ↦ ?_)
  simp [(hz.isUnit.map x).ne_zero, -map_aeval]

/-- For an algebra `B` that is finite étale over `k[z, 1 / Δ]`, the map `z` from the complex points
of `B` to the set `Δ ≠ 0` is proper, since each `b ∈ B` is bounded by a continuous function of
`z`. -/
theorem isProperMap_of_finiteEtaleAway :
    IsProperMap (codRestrict hz.etale.domain {ξ | aeval ξ Δ ≠ 0} (aeval_ne_zero hz)) := by
  refine isProperMap_of_norm_le (hz.etale.domain.continuous.subtype_mk _) fun b ↦ ?_
  -- A power of the exhaustion `E` bounds `b`, and `E` is continuous where `Δ ≠ 0`.
  obtain ⟨C, l, le⟩ := isPolyBounded_top.1 (isPolyBounded_apply hz b)
  let E (ξ : {ξ : σ → ℂ | aeval ξ Δ ≠ 0}) := Δ.exhaustion ξ
  have continuous : Continuous E := by fun_prop (disch := simp) [exhaustion]
  exact ⟨fun ξ ↦ C * (1 + ‖E ξ‖) ^ l, by fun_prop, le⟩

/-- The complex points form a covering of the set `Δ ≠ 0`. -/
theorem isCoveringMapOn : IsCoveringMapOn hz.etale.domain {ξ | aeval ξ Δ ≠ 0} :=
  hz.etale.domain.isLocalHomeomorph.isCoveringMapOn_of_isProperMap
    (isOpen_ne_fun (continuous_aeval Δ) continuous_const) _ (isProperMap_of_finiteEtaleAway hz)

/-- The fibres are finite, because they are compact. -/
theorem finite_fiber (ξ) : (hz.etale.domain ⁻¹' {ξ}).Finite :=
  hz.etale.domain.isLocalHomeomorph.finite_fiber <|
    (isProperMap_of_finiteEtaleAway hz).isCompact_preimage
      (subsingleton_singleton.preimage Subtype.val_injective).isCompact

end ComplexPoint
