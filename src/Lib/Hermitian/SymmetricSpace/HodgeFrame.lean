import Lib.Chevalley.Hodge.Projection
import Lib.Chevalley.Witt.PerfectLattice
import Lib.Hermitian.SpecialPoint.FrameAtPoint
import Lib.Lie.Root.SubalgebraRoots
import Lib.Automorphic.Meromorphic.Modular
import Lib.Hermitian.Adele.Away
import Lib.Hermitian.Automorphism.CocharacterConjugacy
import Lib.Hermitian.Model.Image
import Lib.Automorphic.Jet.GradientPoles

/-!
# Hodge frames

This file identifies the Hodge filtration at each point of a hermitian symmetric domain with a fixed
filtration of a split Lie algebra. The datum `D` consists of a Lie algebra `𝔤` on `ℤⁿ`
and a domain in `𝔤_ℝ`; the noncompact ideal `𝔤'` is the sum of the simple factors of `𝔤_ℂ` that act
nontrivially on the domain. The minuscule Chevalley lattice `H` is a split semisimple Lie algebra
over `ℤ` of dimension `m`, graded in degrees `-1`, `0`, `1` by a cocharacter `μ`.

A Hodge frame at `y` is a projection of `𝔤_ℂ` onto `𝔤' = H ⊗ ℂ` that matches `μ` with `-i y`, the
element that defines the Hodge grading at `y`. Some `H` admits one at every point
(`exists_hodgeFrame`): split the least ideal through `-i y` at the base point, then move the point
by inner automorphisms. Hodge frames preserve the Killing products of jets. They are used in
`New.Period.Display.DeRhamPrime.Defs`.
-/

open Matrix

noncomputable section

namespace HermitianDatum

variable {n m d : ℕ} {D : HermitianDatum n} {H : MinusculeChevalleyLattice m d}
  {y : Fin n → ℝ} {E : Matrix (Fin m) (Fin n) ℂ} {S : Matrix (Fin n) (Fin m) ℂ}

/-- The *minuscule Chevalley lattice of a frame* (a Chevalley basis) `F` of an ideal `𝔞` of `𝔤_ℂ` in
which the Hodge cocharacter of the base point of `D` is the coweight `μ`: the Chevalley lattice of
`F`, graded by `μ`. Its part of degree `-1` spans the `-1`-eigenspace `𝔭⁻` of the cocharacter, so
the rank of this part is the dimension of the symmetric domain. -/
@[instance_reducible]
def minusculeChevalleyLatticeOfFrame {𝔞} (F : D.Frame ℂ 𝔞 m) (ideal : 𝔞.IsIdeal) {μ}
    (eq : F.coweight μ = hodgeCocharacter D.base) : MinusculeChevalleyLattice m D.dim where
  toChevalleyLattice := F.H
  μ
  mem_minuscule :=
    F.abs_degree_le (isBoundedGrading_hodgeCocharacter base_mem_domain) (by simp [eq])
  card_eq := by
    -- A vector `v` of `𝔭⁻` is `[v, μ]`, so lies in `𝔞`.
    have minus := calc
      D.pMinus D.base = 𝔞 ⊓ D.degreePart (F.coweight μ) (-1) := by
        ext v
        simpa [D.mem_degreePart, Cocharacter.mem_tangent_iff, ← eq] using fun lie ↦ by
          simpa [← lie_skew v, lie] using ideal.mem_normalizer v (F.coweight μ) (F.mulVec_mem _)
      _ = (F.H.weightSpace ℂ {α | α ⬝ᵥ μ = -1}).map F.φ.mulVecLin := F.inf_degrees_coweight μ {-1}
    rw [← finrank_pMinus base_mem_domain, minus,
      ← (Submodule.equivMapOfInjective _ F.injective _).finrank_eq, F.H.finrank_weightSpace]
    exact (Nat.subtype_card _ Finset.mem_filter_univ).symm

variable (D) in
/-- **Hodge frames exist.** There is one graded split Lie algebra `H` over `ℤ` (a minuscule
Chevalley lattice), without compact factors, such that every point `x` of the domain has a Hodge
frame: a projection `E` of `𝔤_ℂ` onto `H ⊗ ℂ` whose section `S` takes the grading of `H` to
`-i x`. -/
theorem exists_hodgeFrame : ∃ (m : ℕ) (H : MinusculeChevalleyLattice m D.dim),
    H.compactPart ℂ H.μ = ⊥ ∧
    ∀ x : D.domain, ∃ E S, D.IsHodgeProjection H (hodgeCocharacter x.1) E S := by
  -- Let `𝔞` be the least ideal through the cocharacter `ν` of the base point.
  have hy := D.base_mem_domain
  have short := isBoundedGrading_hodgeCocharacter hy
  set ν := hodgeCocharacter D.base
  let 𝔞 := Submodule.adLieSpan ⊤ (ℂ ∙ ν)
  have ideal : 𝔞.IsIdeal := ⟨le_top, Submodule.le_normalizer_adLieSpan⟩
  have semisimple := D.isKilling.isSemisimpleSubalgebra_top.of_isIdeal ideal
  -- In some frame `F` of `𝔞` it is a coweight `μ`. This gives `H`.
  obtain ⟨F, μ, μ_eq : ν = F.coweight μ⟩ :=
    semisimple.exists_eq_coweight Submodule.mem_adLieSpan short
  let H := minusculeChevalleyLatticeOfFrame F ideal μ_eq.symm
  -- The projection onto `𝔞` factors through the frame, as `F E`.
  obtain ⟨E, retract : D.IsRetract 𝔞 _ E F.φ⟩ := F.exists_isRetract
  have projection : D.IsHodgeProjection H ν E F.φ := ⟨retract.isDirectFactor ideal, μ_eq.symm⟩
  -- As `ν` generates `𝔞`, there is no compact factor.
  have compact : H.compactPart ℂ μ = ⊥ :=
    F.compactPart_eq_bot (by simpa only [← μ_eq] using semisimple.adLieSpan_self)
  -- Compose `E` with an automorphism `g` that takes the cocharacter of `x` to `ν`.
  refine ⟨_, H, compact, fun x ↦ ?_⟩
  obtain ⟨⟨g, hg⟩, moves : g.1 *ᵥ hodgeCocharacter x.1 = ν⟩ := hodgeCocharacter_mem_orbit x.2 hy
  exact ⟨_, _, projection.mul (D.elementaryGroup_le_autGroup hg) moves⟩

/-! ### Products of jets -/

namespace Chart.IsCoordAt

variable {c : D.Chart} {t : Fin D.dim → D.Meromorphic} {y : D.domain} (ht : c.IsCoordAt t y)
  (hE : D.IsHodgeProjection H (hodgeCocharacter y.1) E S) {α : Type} (γ : α → JetIndex (Fin D.dim))
include ht hE

/-- A Hodge frame `E` preserves the Killing pairing with a jet: `B_H(E u, E z) = B(u, z)` for all
`z`. Here `t` is a system of local coordinates at `y` made of meromorphic functions, and `u` is the
value at `y` of one of the jets `γ` of `t`, a vector of `𝔤_ℂ`. -/
theorem transpose_mul_killing_mul : (E * (c.jetMatrix t γ).map (·.value y))ᵀ * H.killing ℂ * E =
    ((c.jetMatrix t γ).map (·.value y))ᵀ * D.killing ℂ := by
  refine hE.transpose_mul_killing_mul ?_
  rw [← Meromorphic.map_value_map_algebraMap (y := y) (S * E), ← Meromorphic.map_value_mul (by simp)
    (by exact fun _ _ ↦ ht.gradientJet_mem_regularAt ..),
    map_algebraMap_mul_jetMatrix hE.mem_centroid hE.mul_mulVec]

/-- Let `uᵢ` be jets of local coordinates at `y`. The values at `y` of their Killing products
`B(uᵢ, uⱼ)` and `B(uᵢ, [uₖ, uⱼ])` are the Killing products in `H` of the vectors `E uᵢ(y)`. -/
theorem map_value_killingProducts (o : Option α) :
    (D.killingProducts (c.jetMatrix t γ) o).map (·.value y) =
    H.killingProducts (E * (c.jetMatrix t γ).map (·.value y)) o := by
  rw [hE.isHom.killingProducts_mul (ht.transpose_mul_killing_mul hE γ)]
  exact Meromorphic.map_value_killingProducts (fun i a ↦ ht.gradientJet_mem_regularAt (γ a) i) o

end Chart.IsCoordAt

end HermitianDatum

