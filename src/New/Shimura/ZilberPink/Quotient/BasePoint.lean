import Definitions.Shimura.Model
import Lib.Hermitian.Slice.SpecialPoint

/-!
# A special point as base point

The bounds of the proof are for data whose base point is a small special point. The notions in which
the Zilber–Pink theorems are stated depend on the base point only through the domain and its
dimension (`HasSameDomain`), and every domain has such a point
(`exists_hasSameDomain_isSmallWithSpecialBasePoint`). Used in `Weight` and `Heights`.
-/

namespace HermitianDatum

variable {n s : ℕ} {D D' : HermitianDatum n} {σ : GrowthScale}

variable (D D') in
/-- The data `D` and `D'` differ only in the choice of a base point in one domain. -/
structure HasSameDomain : Prop where
  toLieLattice_eq : D.toLieLattice = D'.toLieLattice
  domain_eq : D.domain = D'.domain
  dim_eq : D.dim = D'.dim

/-- Let the rank and the structure constants of the Lie algebra be at most `s`, and let `σ` grow
fast enough (`hσ` says that `σ t ≤ σ.dim (t + 1)` for all `t`). The base point can be replaced by a
special point that lies in the real span of commuting integer vectors with entries at most
`σ (s + 200)`. -/
theorem exists_hasSameDomain_isSmallWithSpecialBasePoint (hσ : σ.Absorbs id)
    (size : D.toLieLattice.SizeLE s) :
    ∃ D', D.HasSameDomain D' ∧ D'.IsSmallWithSpecialBasePoint (σ (s + 200)) := by
  obtain ⟨y, hy, pointed⟩ :=
    exists_isSmallWithSpecialBasePoint_recenter hσ (size.mono σ.strictMono.le_apply)
  exact ⟨D.recenter y hy, ⟨rfl, connectedComponentIn_eq hy, (dim_recenter hy).symm⟩, pointed⟩

-- These lemmas write the two structures as the conjunctions of their fields.
mk_iff_of_inductive_prop HermitianDatum.IsForm HermitianDatum.isForm_iff
mk_iff_of_inductive_prop HermitianDatum.IsModel HermitianDatum.isModel_iff

namespace HasSameDomain

variable (same : D.HasSameDomain D')
include same

theorem symm : D'.HasSameDomain D :=
  ⟨same.toLieLattice_eq.symm, same.domain_eq.symm, same.dim_eq.symm⟩

theorem aut_eq : D.aut = D'.aut := by
  rw [aut, aut, same.toLieLattice_eq, same.domain_eq]

theorem isArithmetic {Γ} (hΓ : D.IsArithmetic Γ) : D'.IsArithmetic Γ :=
  ⟨same.aut_eq ▸ hΓ.le, same.aut_eq ▸ hΓ.isFiniteRelIndex⟩

theorem isSpecial_eq : D.IsSpecial = D'.IsSpecial := by
  delta HermitianDatum.IsSpecial subdomain
  rw [same.toLieLattice_eq, same.domain_eq]

theorem complexityAtMost_eq : D.ComplexityAtMost = D'.ComplexityAtMost := by
  delta ComplexityAtMost subdomain
  rw [same.toLieLattice_eq, same.domain_eq]

theorem isZariskiClosed_eq : D.IsZariskiClosed = D'.IsZariskiClosed := by
  delta IsZariskiClosed
  simp only [isForm_iff]
  delta HermitianDatum.IsFrame HermitianDatum.FrameMatrix
  rw [same.toLieLattice_eq, same.domain_eq, same.dim_eq]

theorem isCutOutInWeight_eq : D.IsCutOutInWeight = D'.IsCutOutInWeight := by
  delta IsCutOutInWeight
  simp only [isForm_iff]
  delta HermitianDatum.IsFrame HermitianDatum.FrameMatrix
  rw [same.toLieLattice_eq, same.domain_eq, same.dim_eq]

/-- Functions of the frames of `D` are functions of the frames of `D'`, with the same cones, and
they are models for the one datum if and only if they are for the other. -/
theorem exists_cone_eq {r : ℕ} (θ : Fin r → D.FrameMatrix → ℂ) :
    ∃ θ' : Fin r → D'.FrameMatrix → ℂ, D.cone θ = D'.cone θ' ∧
      ∀ Λ R ζ, D.IsModel Λ θ R ζ ↔ D'.IsModel Λ θ' R ζ := by
  revert θ
  simp only [isModel_iff, isForm_iff]
  delta HermitianDatum.cone HermitianDatum.IsFrame HermitianDatum.FrameMatrix
  rw [same.toLieLattice_eq, same.domain_eq, same.dim_eq]
  exact fun θ => ⟨θ, rfl, fun _ _ _ => .rfl⟩

end HasSameDomain

end HermitianDatum
