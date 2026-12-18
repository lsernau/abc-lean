import Lib.Theta.LineBundle.ZeroClosure
import Lib.Theta.Torus.Endomorphism
import Lib.Theta.Torus.SubgroupCount

/-!
# The zero estimate on a principally polarised torus

This file shows that theta functions of bounded order that vanish on a subgroup also vanish on an
abelian subvariety of bounded complexity. Let `τ` be a period matrix of genus `g` and `Γ` a group of
points in real coordinates. Its *Zariski closure in order* `D` (`boundedDegreeZariskiClosure`), or
its *closure*, is a group, and a theta function of order `D` that vanishes on `Γ` vanishes on the
closure.

For an even square `D` there is a projection `q` of level `N` (so `q / N` is an orthogonal
projection), with `N` polynomial in `D`, that annihilates the closure and whose kernel in the real
vector space lies in the closure
(`SiegelSpace.exists_isProjection_boundedDegreeZariskiClosure_le_torusKer`). For the proof, the
closure is the kernel of a homomorphism onto a complex torus (`Lib.Theta.LineBundle.ZeroClosure`).
Its preimage in the dual of this torus is the kernel of the polarisation there, a finite group of
order `N`, and Bézout's inequality bounds `N`. The estimate is used to show that theta constants
determine `τ`, and for the determinant inequality of `Lib.Theta.SmallHeight`.

Reference: Bost, Périodes et isogénies des variétés abéliennes sur les corps de nombres, 1996, Thm
4.1 (crediting Philippon, earlier Masser–Wüstholz).
-/

open Matrix Module AddSubgroup Heisenberg

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {D : ℕ}
  {Γ : AddSubgroup (ι ⊕ ι → ℝ)}

variable (τ D Γ) in
/-- The *Zariski closure in order* `D` of the group `Γ`: its closure for the theta functions of
order `D`, that is of type `D E`. These functions vanish on the closure if they vanish on `Γ`. -/
noncomputable abbrev boundedDegreeZariskiClosure : AddSubgroup (ι ⊕ ι → ℝ) :=
  Heisenberg.boundedDegreeZariskiClosure τ.complexStructure (D • -J ι ℤ) Γ

variable (τ Γ) in
/-- **Zero estimate.** Let `M > 0` be even. There are an integer `N ≤ (2 ^ (2 g + 3) M²) ^ (2 g)`
and an endomorphism `q` such that `q / N` is an orthogonal projection, `q` annihilates the Zariski
closure of `Γ` in order `M²` modulo periods, and every real vector `ξ` with `q ξ = 0` lies in that
closure. The closure (`boundedDegreeZariskiClosure`) is a group on which the theta functions of
order `M²` vanish if they vanish on `Γ`; so they vanish on the abelian subvariety `q ξ = 0`. -/
theorem exists_isProjection_boundedDegreeZariskiClosure_le_torusKer {M : ℕ} [NeZero M]
    (even : Even M) :
    ∃ q, ∃ N ≤ (2 ^ (2 * Fintype.card ι + 3) * M ^ 2) ^ (2 * Fintype.card ι), τ.IsProjection q N ∧
      τ.boundedDegreeZariskiClosure (M ^ 2) Γ ≤ q.torusKer ∧
        ∀ ξ, q.map (↑) *ᵥ ξ = 0 → ξ ∈ τ.boundedDegreeZariskiClosure (M ^ 2) Γ := by
  -- The closure is the kernel of a map `ψ` onto a torus. The dual of this torus maps to `τ` by `φ`,
  -- which pulls the polarisation back to `Φ = ψ φ`.
  have theta := τ.isAmpleFamily_thetaBasis even
  set D := M ^ 2
  have D_ne : D ≠ 0 := NeZero.ne _
  obtain ⟨m, ψ, j, eq, hψ, injective⟩ := exists_eq_torusKer_of_boundedDegreeZariskiClosure_le
    (Γ := τ.boundedDegreeZariskiClosure D Γ)
      (iInf_le_of_le _ (boundedDegreeZariskiClosure_le_of_le le_rfl))
  let φ := -J ι ℤ * ψᵀ
  have principal : IsRiemannForm (-τ.complexStructureᵀ) (-J ι ℤ) :=
    τ.isRiemannForm_neg_J.dual one_ne_zero (by simp [J_squared])
  have hφ : IsComplexTorusHom (-jᵀ) τ.complexStructure φ := by
    simpa [φ] using principal.isComplexTorusHom_dual.mul hψ.transpose
  let Φ := ψ * φ
  have riemann : IsRiemannForm (-jᵀ) Φ := by
    simpa [Φ, φ, Matrix.mul_assoc] using principal.comap hψ.transpose injective
  have pullback {χ f} (hf : f ∈ thetaFunctions τ.complexStructure (D • -J ι ℤ) χ) :
      (f <| φ.map (↑) *ᵥ ·) ∈ thetaFunctions (-jᵀ) (D • Φ) (χ ∘ φ.mulVec) := by
    convert comp_mem_thetaFunctions hφ hf
    simp [Φ, φ, J_transpose, Matrix.mul_assoc, J_squared, -nsmul_eq_mul]
  -- On the dual torus the closure is the kernel of `Φ`, which has `N = |det Φ|` points. Count them.
  let N := Φ.det.natAbs
  have N_pos : 0 < N := Int.natAbs_pos.2 riemann.det_ne_zero
  have kernel (x) : x ∈ Φ.torusKer ↔ φ.map (↑) *ᵥ x ∈ τ.boundedDegreeZariskiClosure D Γ :=
    eq ▸ mem_torusKer_mul
  -- Pulling sections back along `φ` shows that it is closed in the type `D Φ`, and gives an ample
  -- family of this type.
  have closed : Heisenberg.boundedDegreeZariskiClosure (-jᵀ) (D • Φ) Φ.torusKer ≤ Φ.torusKer :=
    fun x hx => (kernel x).2 fun χ f hf zero =>
      hx _ _ (pullback hf) fun y hy => (kernel y).1 hy χ f hf zero
  have ample : IsAmpleFamily (-jᵀ) (D • Φ) _ :=
    ⟨riemann.nsmul D_ne, fun a => pullback (theta.mem a), fun _ => theta.ne_zero _⟩
  have m_le : m ≤ 2 * Fintype.card ι := by
    simpa [two_mul] using
      (ψᵀ.map ((↑) : ℤ → ℝ)).mulVecLin.finrank_le_finrank_of_injective injective
  have small : N ≤ (2 ^ (2 * Fintype.card ι + 3) * D) ^ (2 * Fintype.card ι) := by
    refine le_of_mul_le_mul_right ?_ N_pos
    calc N * N ≤ (2 ^ (m + 3) * D) ^ m * N := by
          simpa only [Fintype.card_fin, sq, natAbs_det_nsmul, mul_pow, mul_assoc] using
            natAbs_det_sq_le_of_boundedDegreeZariskiClosure_le ample riemann.det_ne_zero closed
      _ ≤ _ := by
          gcongr
          exact Nat.succ_le_of_lt (by positivity)
  -- Let `C = N Φ⁻¹`. The projection is `φ C ψ`, and it divides `N ψ`.
  let C := Φ.det.sign • Φ.adjugate
  have inverse : Φ * C = N • 1 := by
    rw [mul_smul_comm, mul_adjugate, smul_smul, Int.sign_mul_self, natCast_zsmul]
  -- The form `-C` polarises the target of `ψ`. So `C` is alternating and maps it to its dual.
  have dual : IsRiemannForm j (-C) := by simpa using riemann.dual N_pos.ne' inverse
  have hC : IsComplexTorusHom j (-jᵀ) C := by simpa using dual.isComplexTorusHom_dual.smul (-1)
  have skew : Cᵀ = -C := by simpa [neg_eq_iff_eq_neg] using dual.transpose_eq
  have multiple : ψ * (φ * C * ψ) = N • ψ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inverse, Matrix.smul_mul, Matrix.one_mul]
  have projection : τ.IsProjection (φ * C * ψ) N :=
    { hom := (hφ.mul hC).mul hψ
      pos := N_pos
      adjoint := by simp [symplecticAdjoint, φ, skew, J_transpose, Matrix.mul_assoc, J_squared]
      mul_self := by rw [Matrix.mul_assoc, multiple, Matrix.mul_smul] }
  refine ⟨_, N, small, projection, eq.trans_le (torusKer_le_torusKer_mul _ ψ),
    fun ξ zero => eq.ge ?_⟩
  -- If `φ C ψ ξ = 0`, then `N ψ ξ = 0`.
  have kills : N • ψ.map ((↑) : ℤ → ℝ) *ᵥ ξ = 0 := by
    rw [← smul_mulVec, ← Matrix.map_smul _ _ (by simp), ← multiple, map_mul_intCast,
      ← mulVec_mulVec, zero, mulVec_zero]
  simp [(smul_eq_zero_iff_right N_pos.ne').1 kills]

end SiegelSpace
