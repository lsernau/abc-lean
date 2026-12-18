import Lib.Chevalley.Group.Normalizer
import Lib.Hermitian.Adele.Level
import Lib.Hermitian.Datum.Faithful
import Lib.Lie.Automorphism.Centralizer
import Lib.Hermitian.SliceConjugation.Graph
import Lib.Hermitian.SliceConjugation.Slice

/-!
# Galois conjugates of Hecke maps

This file conjugates the Hecke maps that fix a point by an automorphism `σ` of `ℂ`. Here `X` is a
hermitian symmetric domain with Lie algebra `𝔤`, and `T` is a tower: a model of `Γ\X` with the
action of such `σ` on points and level structures. A marking `u` from `y` to `y'` is an automorphism
of `𝔤 ⊗ 𝔸_f` that records how `σ`, which takes `y` to `y'`, moves the level structures. If `g` is a
rational automorphism of `𝔤` that preserves `X` and fixes `y`, then `u g u⁻¹` is rational
(`exists_rational_conj_of_mulVec_eq`). The reason is that the graph of `g` is a weakly special
subdomain of `X × X`, and so is its conjugate, the graph of `u g u⁻¹`.

If `a ∈ 𝔤_ℚ` commutes with `y`, then `ad a` is a polynomial in such a `g`, so `u a` is rational
(`exists_mulVec_eq_of_mem_stabilizer`). This is used in `SliceConjugation.Stable`.

Reference: Borovoi 1984 and Milne 1983, Thm 7.1, as stated in Orr, Galois conjugates of special
points and special subvarieties in Shimura varieties, 2021, Thm 4.2(a)(ii).
-/

open Matrix FiniteAdele

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : ℂ ≃+* ℂ} {y y' : Fin n → ℝ}
  {u : T.K} {a : Fin n → ℚ}

/-- **The conjugate of a rational automorphism is rational.** Let `σ ∈ Aut ℂ` take `y` to `y'` and
act on their level structures by `u ∈ Aut (𝔤 ⊗ 𝔸_f)` (`Marking`), and let the rational automorphism
`α` of the domain fix `y`. Then `u α u⁻¹` is a rational matrix `β`, and it commutes with `ad y'`. -/
theorem exists_rational_conj_of_mulVec_eq (marking : T.Marking σ y y' u) {α}
    (hα : α ∈ D.rationalGroup) (fixes : α.1.map (Rat.castHom ℝ) *ᵥ y = y) :
    ∃ β : Matrix _ _ ℚ, Commute (D.ad ℝ y') (β.map (Rat.castHom ℝ)) ∧
      SemiconjBy u.1.1 (α.1.map ofRat) (β.map ofRat) := by
  -- The datum is faithful, so `𝔤` is a slice direction. So is its image under `a ↦ (a, α a)`, the
  -- graph of `α`.
  have graph : (D.prod D).IsSliceDirection (graphOn ⊤ α.1) (Fin.append y y) := by
    simpa only [← Rat.coe_castHom, map_graphMatrix, graphMatrix_mulVec, fixes] using!
      (T.isFaithful.isSliceDirection_top (T.mem_of_marking marking).1).map
        hα.isMorphism_graphMatrix
  -- So the pair `(u, u)` carries the graph onto a rational subalgebra `G` that `(y', y')`
  -- normalises. Its span is the graph of `u α u⁻¹`, which is therefore a rational matrix `β`.
  obtain ⟨G, hG : (D.prod D).IsNormalisedSubalgebra G (Fin.append y' y'), image, -⟩ :=
    exists_isAdelicImage_slice (marking_prod marking marking) graph
  have span : G.adelicSpan = graphOn ⊤ (u.1.1 * α.1.map ofRat * u.1⁻¹.1) := by
    rw [← image, Submodule.adelicSpan, piBaseChange_graphOn, Submodule.piBaseChange_top]
    exact directSum_smul_graphOn_eq_iff.2 (Units.inv_mul_cancel_right ..).symm
  obtain ⟨β, rfl, conj⟩ := exists_eq_graphOn span
  refine ⟨β, ext_iff_mulVec.2 fun x ↦ ?_, (Units.mul_inv_eq_iff_eq_mul _).1 conj⟩
  -- The bracket of `(y', y')` with `(x, β x)` lies in the graph of `β`.
  have mem : Fin.append x (β.map (↑) *ᵥ x) ∈ (graphOn ⊤ β).realSpan := by
    simp [append_mem_realSpan_graphOn]
  simpa [LieLattice.append_lie_append, append_mem_realSpan_graphOn, ← mulVec_mulVec] using!
    hG.ad_mem _ mem

/-- Let `σ` take `y` to `y'` and move the level structures by `u ∈ Aut (𝔤 ⊗ 𝔸_f)`. Then `u` maps a
rational element `a` that commutes with `y` to a rational element `b` that commutes with `y'`. -/
theorem exists_mulVec_eq_of_mem_stabilizer (marking : T.Marking σ y y' u)
    (ha : a ∈ D.stabilizer y) : ∃ b ∈ D.stabilizer y', u.1.1 *ᵥ ofRat ∘ a = ofRat ∘ b := by
  -- `ad a = p(α)` for an automorphism `α` that fixes `y`, so its conjugate is the rational matrix
  -- `M = p(β)`, where `β` commutes with `ad y'`. Let `b` be its projection to `𝔤` for the trace
  -- form.
  obtain ⟨α, hα, fixes, mem⟩ :=
    exists_mem_rationalGroup_ad_mem_adjoin (T.mem_of_marking marking).1 ha
  obtain ⟨p, hp : p.aeval α.1 = D.ad ℚ a⟩ := Algebra.adjoin_mem_exists_aeval _ _ mem
  obtain ⟨β, commute, conj⟩ := exists_rational_conj_of_mulVec_eq marking hα fixes
  have perfect := D.isKilling.isUnit_killing
  let M := p.aeval β
  refine ⟨D.killingProj ℚ M, ?_, ?_⟩
  · -- The projection is a map of `𝔤`-modules, and `M` commutes with `ad y'`.
    have central : M.map (Rat.castHom ℝ) * D.ad ℝ y' = D.ad ℝ y' * M.map (Rat.castHom ℝ) := by
      rw [map_aeval, aeval_intertwine commute.symm]
    rw [mem_stabilizer_iff, ← Rat.coe_castHom, D.comp_killingProj (perfect ℚ), lie_eq_zero_comm,
      ← D.killingProj_lie_ad (perfect ℝ), Commute.lie_eq central, map_zero]
  · -- The projection commutes with the automorphism `u`, and `M u = u (ad a)`.
    have conjugate : M.map ofRat * u.1 = u.1 * D.ad _ (ofRat ∘ a) := by
      rw [← D.map_ad, ← hp, map_aeval, map_aeval, aeval_intertwine conj.symm]
    rw [D.comp_killingProj (perfect ℚ), u.2.1.killingProj_eq_mulVec (perfect _) conjugate,
      D.killingProj_ad (perfect _)]

end HermitianDatum.CongruenceTower
