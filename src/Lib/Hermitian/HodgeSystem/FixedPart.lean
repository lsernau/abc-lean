import Lib.Hermitian.HodgeSystem.GaugeSystem
import Lib.LinearAlgebra.Denominator.Projector
import Lib.LinearAlgebra.Spectrum.Real

/-!
# The theorem of the fixed part

This file proves forms of the theorem of the fixed part and of the semisimplicity of monodromy from
the differential equation of the Hodge metric. `Y` is the universal covering of a hypersurface
complement in `ℂ^σ`, and `G` is a subgroup of finite index of its deck group. A Hodge local system
`R` is an integral representation `ρ` of `G`, the monodromy, with an invariant metric `H x`,
`x ∈ Y`, such that `dH(w) = H dK(i w)` for a bounded skew `K`; in a variation of Hodge structure,
`K` is twice the infinitesimal Weil operator. The augmentation ideal is the real span of the
`ρ γ - 1`.

The theorem for gauge systems, in the case of a single weight, shows that `K x - K x'` lies in the
augmentation ideal (`K_sub_mem_span`). The operator `(H x)⁻¹ H y` that compares two metrics
multiplies this ideal into itself (`inv_H_mul_H_mul_mem_span`). So the orthogonal complement of the
span of the `ρ γ v - v` is stable, and a vector `v` that is invariant modulo a subspace is congruent
to an invariant one (`exists_invariant_sub_mem`). These results are applied to pure and mixed period
maps and in the lower bound for Galois orbits.

Reference: Schmid, Variation of Hodge structure, 1973, Thm 7.22; Deligne, Hodge II, 1971, 4.1.2,
4.2.6; cf. Griffiths, Periods of integrals on algebraic manifolds III, 1970, Thm 7.1.
-/

open Matrix Set Submodule
open scoped Matrix.Norms.Operator

namespace UniversalCover

variable {σ ι : Type} [Fintype σ]
  [Fintype ι] {p : UniversalCover σ} {G : Subgroup (deck p)} [G.FiniteIndex]

namespace HodgeLocalSystem

open GaugeSystem

variable [DecidableEq ι] (R R' : p.HodgeLocalSystem G ι)

/-! ### The variation of the Hodge structure -/

/-- **Theorem of the fixed part.** The difference of the values at two points of `K`, twice the
infinitesimal Weil operator, lies in the augmentation ideal of the monodromy, the real span of the
matrices `ρ γ - 1`. -/
theorem K_sub_mem_span (x x' : p.Y) : R.K x - R.K x' ∈ span ℝ (range (R.ρ · - 1)) := by
  -- The derivatives lie in the span, by the theorem for the gauge `1` and the form `0`.
  have rigid : IsRigidForm (p := p) (G := G) (V := ℝ) 0 0 := by simp [IsRigidForm]
  have deriv (x w) : p.fderiv ℝ R.K x w ∈ span ℝ (range (R.ρ · - 1)) := by
    simpa [variation] using (ofHodge R).variation_mem_span rigid x w 0 0
  exact (forall_sub_mem_iff_fderiv_mem R.analytic_K _).2 deriv x x'

/-- **The fixed part for two Hodge local systems.** For two systems of the same rank and a square
matrix `b` over a commutative real algebra, `K' b - b K` is constant modulo the span of the
`ρ'(γ) b ρ(γ)⁻¹`. It follows from `K_sub_mem_span` for the local system of matrices from `R` to
`R'`. -/
theorem K_mul_sub_mul_mem_span {A : Type} [CommRing A] [Algebra ℝ A] (b : Matrix ι ι A)
    (x x' : p.Y) :
    (R'.K x - R'.K x').map (algebraMap ℝ A) * b - b * (R.K x - R.K x').map (algebraMap ℝ A) ∈ span A
      (range fun γ => (R'.ρ γ).map (algebraMap ℝ A) * b * (R.ρ γ⁻¹).map (algebraMap ℝ A)) :=
  mul_sub_mul_mem_span
    (mem_of_eq_of_mem (commutatorAction.map_sub ..) ((R.hom R').K_sub_mem_span x x')) b

/-! ### Invariants and coinvariants -/

/-- The operator `(H x)⁻¹ H y`, which compares the Hodge metrics at two points, multiplies the
augmentation ideal of the monodromy into itself. -/
theorem inv_H_mul_H_mul_mem_span (x y : p.Y) {m} (mem : m ∈ span ℝ (range (R.ρ · - 1))) :
    (R.H x)⁻¹ * R.H y * m ∈ span ℝ (range (R.ρ · - 1)) := by
  -- The ideal is the kernel of an equivariant map `Φ` from the system `E` of matrices to a gauge
  -- system `T`. Its gauge `U` is constant, so `U Φ` is a map of Hodge local systems.
  obtain ⟨κ, _, _, T, Φ, kernel, intertwines⟩ :=
    (ofHodge (V := ℝ) (Λ := 0) (A := 0) R).exists_kernel_eq_span
  let E := (ofSign ι 1).hom R
  have constant : ∀ y y', T.U y = T.U y' :=
    (forall_eq_iff_fderiv_eq_zero T.analyticAt).2 (by simp [T.fderiv_U])
  have hL (γ) : T.gr.ρ γ * (T.U x * Φ) = T.U x * Φ * E.ρ γ := by
    rw [← Matrix.mul_assoc, ← T.U_smul, constant _ x, Matrix.mul_assoc, intertwines,
      Matrix.mul_assoc]
    rfl
  -- Such a map respects the equation `H x C = H y m`, and `Φ m = 0`.
  set C := (R.H x)⁻¹ * R.H y * m
  have eq : E.H x *ᵥ vec C = E.H y *ᵥ vec m := by simp [E, C, hom, kronecker_mulVec_vec, mul_assoc]
  have image : (T.gr.H x * T.U x) *ᵥ Φ *ᵥ vec C = (T.gr.H x * T.U x) *ᵥ 0 := by
    simpa [← mulVec_mulVec, (kernel m).2 mem] using H_mulVec_eq_of_intertwines hL eq
  exact (kernel C).1 (mulVec_injective_of_isUnit ((T.gr.posDef x).isUnit.mul (T.isUnit x)) image)

/-- **Invariants surject onto coinvariants**, a case of Deligne's semisimplicity theorem. If the
monodromy fixes the vector `v` modulo a subspace `W`, then `v` is congruent to an invariant vector
modulo `W`. -/
theorem exists_invariant_sub_mem {v : ι → ℝ} {W : Submodule ℝ (ι → ℝ)}
    (moves : ∀ γ, R.ρ γ *ᵥ v - v ∈ W) : ∃ a, (∀ γ, R.ρ γ *ᵥ a = a) ∧ v - a ∈ W := by
  -- The span `N ≤ W` of the `ρ γ v - v` is stable under the monodromy and under the `(H x)⁻¹ H y`.
  obtain ⟨x⟩ : Nonempty p.Y := inferInstance
  let N := span ℝ (range (R.ρ · *ᵥ v - v))
  have mem (γ) : R.ρ γ *ᵥ v - v ∈ N := subset_span ⟨γ, rfl⟩
  have stable (γ) : N ≤ N.comap (R.ρ γ).mulVecLin := span_le.2 <| range_subset_iff.2 fun δ => by
    simpa [mulVec_sub] using sub_mem (mem (γ * δ)) (mem γ)
  have keeps (y) : N ≤ N.comap ((R.H x)⁻¹ * R.H y).mulVecLin :=
    span_le.2 <| range_subset_iff.2 fun δ => by
      simpa [← range_comp', ← mulVec_mulVec, sub_mulVec] using apply_mem_span_image_of_mem_span
        ((mulVecBilin ℝ ℝ).flip v) (R.inv_H_mul_H_mul_mem_span x y (subset_span ⟨δ, rfl⟩))
  -- Write `v = l + a` with `l ∈ N` and `a` orthogonal to `N` for `H x`, hence for all `H y`.
  have compl : IsCompl N ((R.H x).perp N) := ((R.posDef x).nondegenerateOn N).isCompl
  obtain ⟨l, a, hl, ha, eq⟩ := codisjoint_iff_exists_add_eq.1 compl.codisjoint v
  have orthogonal (y w) (hw : w ∈ N) : w ⬝ᵥ R.H y *ᵥ a = 0 := by
    simpa [(R.posDef _).isHermitian.isSymm.dotProduct_mulVec_comm (y := a)] using
      mem_perp.1 ha _ (keeps y hw)
  -- Then `ρ γ a - a` lies in `N`. It is orthogonal to `N`, as `ρ γ` is an isometry of two metrics.
  have moved (γ) : R.ρ γ *ᵥ a - a ∈ N := by
    simpa [← eq, mulVec_add, add_sub_add_comm] using sub_mem (mem γ) (sub_mem (stable γ hl) hl)
  have perp (γ) : R.ρ γ *ᵥ a ∈ (R.H x).perp N := mem_perp.2 fun w hw => by
    simpa [← map_mul, ← R.dotProduct_H_smul γ] using orthogonal (γ⁻¹ • x) _ (stable γ⁻¹ hw)
  have le : N ≤ W := span_le.2 (range_subset_iff.2 moves)
  refine ⟨a, fun γ => sub_eq_zero.1 ?_, by simpa [← eq] using le hl⟩
  exact disjoint_def.1 compl.disjoint _ (moved γ) (sub_mem (perp γ) ha)

/-- Let `y : Y → ℝ^ι` be equivariant for the monodromy and let `T ∈ G`. If the difference
`y (T • x) - y x` is constant modulo a subspace `W`, then this difference lies in `W` for all
`x`. -/
theorem smul_sub_mem_of_equivariant {y : p.Y → ι → ℝ}
    (equivariant : ∀ γ x, R.ρ γ *ᵥ y x = y (γ • x)) {T : G}
    {W : Submodule ℝ (ι → ℝ)} (constant : ∀ x x', y (T • x) - y x - (y (T • x') - y x') ∈ W)
    (x : p.Y) :
    y (T • x) - y x ∈ W := by
  -- The map `T - 1` takes the `ρ γ (y x) - y x` into `W`, hence also `y x - Z` for some invariant
  -- `Z`; and it kills `Z`.
  have moves (γ) : R.ρ γ *ᵥ y x - y x ∈ W.comap ((R.ρ T).mulVecLin - .id) := by
    simpa [mulVec_sub, equivariant, sub_sub_sub_comm] using constant (γ • x) x
  obtain ⟨Z, invariant, mem⟩ := R.exists_invariant_sub_mem moves
  simpa [mulVec_sub, equivariant, invariant] using mem

/-- Let `K`, twice the infinitesimal Weil operator, be equivariant for conjugation by the monodromy,
and let `T ∈ G`. If the difference `K (T • x) - K x` is constant modulo a space `W` of matrices,
then this difference lies in `W` for all `x`. -/
theorem K_smul_sub_mem (equivariant : ∀ γ x, R.K (γ • x) * R.ρ γ = R.ρ γ * R.K x) {T : G}
    {W : Submodule ℝ (Matrix ι ι ℝ)}
    (constant : ∀ x x', R.K (T • x) - R.K x - (R.K (T • x') - R.K x') ∈ W) (x : p.Y) :
    R.K (T • x) - R.K x ∈ W := by
  -- Regard `K` as an equivariant section of the local system of endomorphisms.
  have acts (γ x) : (R.hom R).ρ γ *ᵥ vec (R.K x) = vec (R.K (γ • x)) :=
    MonoidHom.onMatrices_mulVec_vec_of_mul_eq (equivariant γ x).symm
  have mem_iff (z) : vec z ∈ W.map (vecEquiv ι ℝ).toLinearMap ↔ z ∈ W :=
    (vecEquiv ι ℝ).injective.mem_set_image
  simp only [← mem_iff, vec_sub] at constant ⊢
  exact (R.hom R).smul_sub_mem_of_equivariant acts constant x

end HodgeLocalSystem

end UniversalCover
