import New.Period.AlgebraicPoint.InnerMarking
import New.Period.Translates.FewLattices.Main

/-!
# A slice isogeny fixes the ideal that its mark detects

This file is a step towards a small hull in the period bound (`SmallHull`). There the two translates
lemma gives a *slice isogeny* `β` (`IsSliceIsogeny`): a rational automorphism of `𝔤 ⊗ F` such that
the least subalgebra `G` over `(β - 1) U` that `y` normalises nearly commutes modulo most small
primes (see `IsFarFromCommutingMod`) with the Galois conjugates of a rational matrix, the *mark*.
Notation and the words *small* and *crude* are as in `Denominator.CrudeDenominator`. `F ⊆ ℂ` is the
field of `X`, and this inclusion gives the *first* copy of `𝔤_ℂ` in `(𝔤 ⊗ F)_ℂ`. `B` is an ideal of
`𝔲 = U_ℂ`, `U = [mt, mt]`, placed in the first copy.

Main result (`IsSliceIsogeny.map_le_ker_or`): let the data be small
(`IsSmall`), and let the mark project onto the centraliser of a grading `ρ`. If `β ≠ 1` on `B`,
then at each small split place the image of `ρ` does not generate `B`.
1. The algebra `G` (`displacementAlgebra`) is crude. Its first component `N ≤ 𝔤_ℂ` is semisimple.
2. At split places `G` is far from commuting with matrices that have the two values `1`, `0` on `N`
   (`HasTwoValues`). So at small ones some Galois conjugate of the mark lacks them
   (`atSplitPlaces_not_hasTwoValues`). But if the image of `ρ` generates `B`, all conjugates have
   them (`MarksDegrees.hasTwoValues`), unless `B` commutes with `N`.
3. If `B` commutes with `N`, it commutes with `(β - 1) B`; as `B` is semisimple, `β = 1` on `B`.

Picture: `𝔤 = U = 𝔰𝔩₂ ⊕ 𝔰𝔩₂`, `F = ℚ`, and `B` is the first factor. What commutes with the
projections onto the centralisers of many coroots of `B` lies in the second factor, so `β` moves `y`
only there.
-/

open ConjAct Matrix Matrix.GeneralLinearGroup Submodule LieLattice FiniteAdele Size

noncomputable section

namespace LieLattice.IsSemisimpleSubalgebra

variable {n : ℕ} {L : LieLattice n}

/-- Let `g` be an automorphism of the Lie algebra, and `B` a semisimple subalgebra that commutes
with `g b - b` for all `b ∈ B`. Then `g` fixes `B` pointwise. -/
theorem mulVec_eq_of_sub_mem_centralizer {B g} (hB : L.IsSemisimpleSubalgebra B)
    (hg : g ∈ L.autGroup ℂ) (central : ∀ b ∈ B, g.1 *ᵥ b - b ∈ B.centralizer) :
    ∀ b ∈ B, g.1 *ᵥ b = b := by
  -- The map `ψ = g - 1` preserves brackets on `B`, so the image is spanned by its brackets. The
  -- Killing form vanishes on it, so it is zero by Cartan's criterion.
  let ψ := (g.1 - 1).mulVecLin
  have split (b) : g.1 *ᵥ b = b + ψ b := by simp [ψ]
  simp only [split, add_sub_cancel_left] at central
  have commute {a b} (ha : a ∈ B) (hb : b ∈ B) : ⁅ψ a, b⁆ = 0 := central a ha b hb
  have hom (a) (ha : a ∈ B) (b) (hb : b ∈ B) : ψ ⁅a, b⁆ = ⁅ψ a, ψ b⁆ := by
    simpa [split, commute ha hb, lie_eq_zero_comm.1 (commute hb ha)] using IsHom.mulVec_lie hg a b
  have perp {a b} (ha : a ∈ B) (hb : b ∈ B) : b ⬝ᵥ L.killing ℂ *ᵥ ψ a = 0 :=
    mem_killingPerp.1 (hB.centralizer_le_killingPerp (central a ha)) b hb
  have isotropic : B.map ψ ≤ L.killingPerp (B.map ψ) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_killingPerp]
    rintro _ ⟨b, hb, rfl⟩
    simpa [split, mulVec_add, perp ha hb, (L.killing_comm ..).trans (perp hb ha), -mulVec_mulVec]
      using hg.mulVec_dotProduct_killing b a g.isUnit
  have zero : B.map ψ = ⊥ :=
    eq_bot_of_le_killingPerp (by rw [← map_bracket hom, hB.perfect]) isotropic
  exact fun b hb ↦ by rw [split, show ψ b = 0 from zero.le ⟨b, hb, rfl⟩, add_zero]

/-- Let the grading `b` normalise the semisimple algebra `N` and not commute with it. The projection
onto the centraliser of `b` has the two values `1` and `0` on `N` (`HasTwoValues`): it fixes a
nonzero vector in each nonzero ideal of `N`, and its Killing adjoint kills a nonzero vector of
`N`. -/
theorem hasTwoValues {N b} (hN : L.IsSemisimpleSubalgebra N) (hL : L.IsKilling)
    (graded : L.IsGradingElement b) (hb : b ∈ N.normalizer) (moves : b ∉ N.centralizer) :
    L.HasTwoValues N N 0 (L.proj (L.multipleDegrees 0 b)) := by
  refine graded.hasTwoValues_proj hL hb (mt le_multipleDegrees_zero.1 moves)
    fun S le S_ne ideal ↦ ?_
  -- A vector of the ideal `S` commutes with `b`: the part of `b` in `S`, or any if that is zero.
  have hS : L.IsSemisimpleSubalgebra S := hN.of_isIdeal ⟨le, ideal⟩
  have normal : b ∈ S.normalizer := hN.normalizer_le_of_isIdeal ⟨le, ideal⟩ hb
  by_cases zero : L.proj S *ᵥ b = 0
  · obtain ⟨z, hz, z_ne⟩ := S.ne_bot_iff.1 S_ne
    exact ⟨z, hz, z_ne, hS.mem_centralizer_of_proj_eq_zero normal zero z hz⟩
  · exact ⟨L.proj S *ᵥ b, orthogonalProj_mem b, zero,
      (proj_mem_inf_kerAd normal (lie_self b)).2⟩

end LieLattice.IsSemisimpleSubalgebra

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {X : D.WeilRestriction} {L : T.ToralLift y}
  {mark : L.ToralMark X ⊤} {ρ : Fin n → ℂ}

local notation "𝔲" => complexSpan (derivedMumfordTateAlgebra D y)

namespace ToralLift.ToralMark

/-- Let `A = mark.A` be the projection onto the centraliser of the grading `ρ` (`MarksDegrees`), and
`v` a place over any prime `l`. Let `𝔲 = [mt, mt]_ℂ` normalise the semisimple algebra `N`, and let
the image of `ρ` under `L.w` at `v` lie in `𝔲` and not commute with `N`. Then for each `u` in the
Galois image at `y` over the field `k`, the conjugate of `A` by `u L.w` at `v` has the two values
`1` and `0` on `N` (`HasTwoValues`). Here `L` is a point isogenous to `y` modulo its own prime
`L.p`, and `L.w` is the action of the isogeny on `𝔤 ⊗ 𝔸_f` (`ToralLift`). -/
theorem MarksDegrees.hasTwoValues (marks : mark.MarksDegrees 0 ρ) (hy : y ∈ D.domain) {N}
    (hN : D.IsSemisimpleSubalgebra N) (keeps : 𝔲 ≤ N.normalizer) {l} [Fact l.Prime]
    {v : PadicPlace l} (mem : L.transport v ρ ∈ 𝔲) (moves : L.transport v ρ ∉ N.centralizer) {u}
    (hu : u ∈ T.galoisImage k y) :
    D.HasTwoValues N N 0 (toConjAct (v.actionAt (u * L.w)) • mark.A) := by
  -- The conjugate of the mark is the projection onto the centraliser of the conjugate `ρ'` of `ρ`.
  have aut := actionAt_mem_autGroup v (u * L.w)
  rw [marks.A_eq, D.conj_proj_degrees aut]
  set ρ' := (v.actionAt (u * L.w)).1 *ᵥ ρ
  have eq : ρ' = (v.actionAt u).1 *ᵥ L.transport v ρ := by simp [ρ']
  -- Galois keeps `𝔲` and its ideal `𝔲 ∩ Z(N)`. So `ρ'` lies in the first and not in the second.
  have hull := isEnvelope_derivedMumfordTateAlgebra hy
  have mem' : ρ' ∈ 𝔲 := eq ▸ actionAt_mulVec_mem_complexSpan hull.isNormalisedSubalgebra hu _ mem
  have kernel : IsIdeal (𝔲 ⊓ N.centralizer) 𝔲 :=
    hull.isSemisimpleSubalgebra_complexSpan.ad_mem.isIdeal_inf
      (keeps.trans normalizer_le_normalizer_centralizer)
  have moves' : ρ' ∉ N.centralizer := fun commutes ↦ moves <| by
    simpa only [eq, map_inv, inv_mulVec_mulVec] using!
      (hull.actionAt_mulVec_mem (v := v) kernel (inv_mem hu) ρ' ⟨mem', commutes⟩).2
  exact hN.hasTwoValues D.isKilling (marks.graded.map aut) (keeps mem') moves'

/-- Let `τ s` bound the data (`IsSmall`), and let the mark project onto the centraliser of a grading
`ρ` (`MarksDegrees`). Let `β` be a slice isogeny for the primes up to `b`, and let `𝔲` normalise the
first component `N` of its displacement algebra. At split places over primes `l ≤ b`
(`AtSplitPlaces`) the image of `ρ` commutes with `N` if it lies in `𝔲`. -/
theorem IsSliceIsogeny.atSplitPlaces_transport_mem_centralizer {b g g' β N}
    (link : mark.IsSliceIsogeny τ s k b g g' β) (h : mark.IsSmall σ τ s k)
    (marks : mark.MarksDegrees 0 ρ) (keeps : 𝔲 ≤ N.normalizer)
    (N_eq : N = X.firstComponent (X.datum.displacementAlgebra (X.diagonalPoint y) β)) :
    τ.AtSplitPlaces (s + 3 * 10 ^ 9) fun w ↦ w.l ≤ b →
      L.transport w.v ρ ∈ 𝔲 → L.transport w.v ρ ∈ N.centralizer := by
  -- We apply `atSplitPlaces_not_hasTwoValues` to `N` as a module over itself. It is the range of
  -- the crude matrix `P`: project onto the displacement algebra `G`, take the first component.
  set G := X.datum.displacementAlgebra (X.diagonalPoint y) β
  have hG : X.datum.IsSemisimpleSubalgebra G.complexSpan := link.isSemisimpleSubalgebra h
  let P := X.eval * X.datum.proj G.complexSpan
  have range : P.mulVecLin.range = N := by
    rw [mulVecLin_mul, LinearMap.range_comp, hG.nondegenerate.range_orthogonalProj, N_eq]
  have size := h.hasSmallSpecialBasePoint.sizeIn
  have P_mem (i j) : P i j ∈ smallPolyRoots (τ (s + 1500)) ∅ := by
    simp only [P, G, Matrix.mul_apply]
    small [size.rank_le, X.evalAt_mem_smallPolyRoots h.isSmallNumberField,
      link.proj_mem_smallPolyRoots h]
  -- `N` is semisimple, so the Killing complement of an ideal is a complementary submodule.
  have hN : D.IsSemisimpleSubalgebra N := N_eq ▸ hG.map (X.isHom_evalAt _)
  have compl (I) (le : I ≤ N) (ideal : N ≤ I.normalizer) : ∃ I', IsCompl I I' ∧ N ≤ I'.normalizer :=
    ⟨D.killingPerp I, (hN.of_isIdeal ⟨le, ideal⟩).nondegenerate.isCompl,
      fun _ ha _ ↦ lie_mem_killingPerp (ideal ha)⟩
  -- Each `a ∈ N` is the first component of some `ξ ∈ G`, and the copy `ς` is the first one.
  have alike (a) (ha : a ∈ N) : ∃ ξ ∈ G.complexSpan,
      a - X.eval *ᵥ ξ ∈ N.centralizer ∧ a - X.eval mark.ς *ᵥ ξ ∈ N.centralizer := by
    obtain ⟨ξ, hξ, rfl : X.eval *ᵥ ξ = a⟩ := N_eq.le ha
    exact ⟨ξ, hξ, by simp, by simp [marks.ς_eq]⟩
  -- So at split places some Galois conjugate of the mark lacks the two values `1`, `0` on `N`.
  have lacks : τ.AtSplitPlaces (s + 3 * 10 ^ 9) fun w ↦ w.l ≤ b → ¬ ∀ u ∈ T.galoisImage k y,
      D.HasTwoValues N N 0 (toConjAct (w.v.actionAt (u * L.w)) • mark.A) :=
    link.atSplitPlaces_not_hasTwoValues h zero_mem_smallPolyRoots
      (m_le := by small [size.rank_le_of_dim_eq h.isBoundedQuasiSplit.dim_eq])
      P_mem P_mem range range hN.nondegenerate hN.ad_mem compl alike
  -- But all conjugates have them if the image of `ρ` moves `N`.
  exact lacks.mono le_rfl fun w lacks le mem ↦ by_contra fun moves ↦
    lacks le fun u ↦ marks.hasTwoValues h.degreeHeightLE.mem hN keeps mem moves

/-- **A slice isogeny fixes `B`, or the mark does not detect `B`.** Let `τ s` bound the data
(`IsSmall`). Let `B` be an ideal of `𝔲 = [mt, mt]_ℂ`, and let `β` be a slice isogeny
(`IsSliceIsogeny`): a rational automorphism that matches the lattices of the adelic maps `g`, `g'`
and whose displacement algebra nearly commutes with the Galois conjugates of the mark at most primes
up to `b`. Let the mark project the first copy of `𝔤_ℂ` in `(𝔤 ⊗ F)_ℂ` onto the centraliser of the
grading `ρ` (`MarksDegrees`). Then `β` fixes each vector of the first copy of `B`, or there are at
most `τ.dim t` algebraic numbers of size `τ t` as follows (`AtSplitPlaces`): at each place over a
prime `l ≤ b` at which `ℤ_l` contains them, the image of `ρ` under `L.w` does not generate the ideal
`B`. The level `t = s + 3 * 10 ^ 9` is that of `atSplitPlaces_not_hasTwoValues`. -/
theorem IsSliceIsogeny.map_le_ker_or {b g g' β B} (link : mark.IsSliceIsogeny τ s k b g g' β)
    (h : mark.IsSmall σ τ s k) (marks : mark.MarksDegrees 0 ρ) (ideal : IsIdeal B 𝔲) :
    B.map X.incl.mulVecLin ≤ (β.1 - 1).mulVecLin.ker.complexSpan ∨
      τ.AtSplitPlaces (s + 3 * 10 ^ 9) fun w ↦ w.l ≤ b →
        adLieSpan 𝔲 (ℂ ∙ L.transport w.v ρ) ≠ B := by
  -- Let `β₁` be the first block of `β`. The first component `N` of the displacement algebra
  -- contains `(β₁ - 1) 𝔲`, and `𝔲` normalises it.
  obtain ⟨β₁, hβ₁, first, on_first, -⟩ :=
    X.exists_hasBlock_of_congr_one link.aut link.congr
  let N := X.firstComponent (X.datum.displacementAlgebra (X.diagonalPoint y) β)
  have N_eq : N = (D.mumfordTateAlgebra y).complexSpan.adLieSpan ((𝔲).map (β₁.1 - 1).mulVecLin) :=
    X.firstComponent_displacementAlgebra y first
  have keeps : 𝔲 ≤ N.normalizer :=
    N_eq ▸ (piBaseChange_mono derivedMumfordTateAlgebra_le).trans le_normalizer_adLieSpan
  by_cases central : N ≤ B.centralizer
  · -- Then `B` commutes with `(β₁ - 1) B`.
    have hB : D.IsSemisimpleSubalgebra B :=
      (isSemisimpleSubalgebra_complexSpan_derivedMumfordTateAlgebra
        h.degreeHeightLE.mem).of_isIdeal ideal
    have moved : (𝔲).map (β₁.1 - 1).mulVecLin ≤ N := le_adLieSpan.trans N_eq.ge
    have fixes : ∀ x ∈ B, β₁.1 *ᵥ x = x := hB.mulVec_eq_of_sub_mem_centralizer hβ₁
      fun x hx ↦ by simpa using central (moved (mem_map_of_mem (ideal.le hx)))
    exact .inl (on_first fixes)
  · -- At split places the image of `ρ` commutes with `N` if it lies in `𝔲`.
    refine .inr ((link.atSplitPlaces_transport_mem_centralizer h marks keeps rfl).mono le_rfl
      fun w commutes le generates ↦ central ?_)
    have mem : L.transport w.v ρ ∈ N.centralizer :=
      commutes le (ideal.le (generates.le mem_adLieSpan))
    -- If it generated `B`, then `B` would commute with `N` too.
    simpa only [generates] using le_centralizer_adLieSpan keeps mem

end ToralLift.ToralMark

end HermitianDatum.CongruenceTower

