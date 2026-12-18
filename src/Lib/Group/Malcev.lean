import Lib.CommAlg.Affine.Nullstellensatz

/-!
# The theorems of Malcev and Baumslag

A group is *residually finite* if each element other than `1` survives in a finite quotient. This
holds for a finitely generated group of matrices over a field (Malcev,
`Group.malcev_residuallyFinite`): the entries lie in a finitely generated ring, which has enough
finite residue fields. It passes from a finitely generated group to its automorphism group
(Baumslag, `MulAut.baumslag_residuallyFinite`), as that permutes the finitely many maps to each
finite group. Both theorems are applied to Fuchsian groups in `Lib.Group.Cusped`.

Reference: Malcev 1940; Baumslag 1963; Lyndon, Schupp, Combinatorial Group Theory, III.7 and IV.4.
-/

open Function Set
open scoped MatrixGroups

namespace Group

variable {G : Type} [Group G]

/-- **Malcev's theorem.** A finitely generated group of matrices over a field is residually
finite. -/
theorem malcev_residuallyFinite [FG G] {n K : Type} [Fintype n] [DecidableEq n]
    [Field K] (ρ : G →* Matrix n n K) (injective : Injective ρ) : ResiduallyFinite G := by
  -- The entries lie in a finitely generated ring `S`.
  obtain ⟨F, generates, finite⟩ := Monoid.fg_iff.1 (fg_iff_monoid_fg.1 ‹FG G›)
  let S := Algebra.adjoin ℤ (⋃ δ ∈ F, range (uncurry (ρ δ)))
  have : Algebra.FiniteType ℤ S := .adjoin_of_finite (finite.biUnion fun _ _ ↦ finite_range _)
  have entries : ⊤ ≤ S.toSubring.matrix.toSubmonoid.comap ρ := generates ▸ Submonoid.closure_le.2
    fun δ hδ i j ↦ Algebra.subset_adjoin (mem_biUnion hδ ⟨(i, j), rfl⟩)
  let lift : G →* Matrix n n S :=
    { toFun δ := .of fun i j ↦ ⟨ρ δ i j, entries (Submonoid.mem_top δ) i j⟩
      map_one' := by
        simp [← Matrix.ext_iff, Subtype.ext_iff, Matrix.one_apply, apply_ite Subtype.val]
      map_mul' := by simp [← Matrix.ext_iff, Subtype.ext_iff, Matrix.mul_apply] }
  -- Map `S` to a finite ring in which some entries of `g` and of `1` stay different.
  refine residuallyFinite_of_forall_exists_finite_monoidHom.{0, 0} fun g ne ↦ ?_
  obtain ⟨i, j, differ⟩ : ∃ i j, lift g i j ≠ lift 1 i j := by
    simpa [lift, ← Matrix.ext_iff] using injective.ne ne
  obtain ⟨I, _, apart⟩ := Ideal.exists_finite_quotient_notMem (sub_ne_zero.2 differ)
  refine ⟨GL n (S ⧸ I), inferInstance, inferInstance,
    ((Ideal.Quotient.mk I).mapMatrix.toMonoidHom.comp lift).toHomUnits, fun one ↦ apart ?_⟩
  simpa [← Ideal.Quotient.eq, Matrix.one_apply] using congr($one i j)

end Group

/-- **Baumslag's theorem.** The automorphism group of a finitely generated, residually finite group
is residually finite. -/
theorem MulAut.baumslag_residuallyFinite (Λ : Type) [Group Λ] [Group.FG Λ]
    [Group.ResiduallyFinite Λ] :
    Group.ResiduallyFinite (MulAut Λ) := by
  -- If `g⁻¹` moves `γ`, some finite quotient `Q` of `Λ` separates the two.
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0, 0} fun g hg ↦ ?_
  obtain ⟨γ, ne⟩ : ∃ γ, g⁻¹ γ ≠ γ := DFunLike.ne_iff.1 (inv_ne_one.2 hg)
  obtain ⟨N, apart⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _ ne
  let Q := Λ ⧸ N.toSubgroup
  -- The automorphisms permute the finitely many homomorphisms to `Q`, and `g` moves the projection.
  obtain ⟨F, generates, finite⟩ := Group.fg_iff.1 ‹Group.FG Λ›
  have := finite.to_subtype
  have : Finite (Λ →* Q) := .of_injective (fun φ ↦ F.domRestrict φ) fun _ _ eq ↦
    MonoidHom.eq_of_eqOn_dense generates (domRestrict_eq_domRestrict_iff.1 eq)
  let : MulAction (MulAut Λ) (Λ →* Q) :=
    { smul g φ := φ.comp g⁻¹.toMonoidHom, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  exact ⟨_, inferInstance, inferInstance, MulAction.toPermHom _ (Λ →* Q),
    fun one ↦ apart congr($one (QuotientGroup.mk' _) γ)⟩

/-- A finitely generated group has countably many automorphisms. -/
theorem MulAut.countable (Λ : Type) [Group Λ] [Group.FG Λ] : Countable (MulAut Λ) := by
  -- The group is countable, and an automorphism is determined by the images of the generators.
  obtain ⟨F, _, π, onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 ‹Group.FG Λ›
  have := onto.countable
  refine Function.Injective.countable (f := fun (g : MulAut Λ) a ↦ g (π (.of a))) fun g g' eq ↦ ?_
  have same : g.toMonoidHom.comp π = g'.toMonoidHom.comp π := FreeGroup.ext_hom _ _ (congrFun eq)
  exact MulEquiv.ext (onto.forall.2 (DFunLike.congr_fun same))
