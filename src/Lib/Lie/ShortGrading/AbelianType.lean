import Lib.Chevalley.RootSystem.Deligne
import Lib.Lie.Root.SplitElement
import Lib.Lie.Root.SubalgebraRoots
import Lib.Lie.Subalgebra.Reductive

/-!
# Abelian type for subalgebras

This file carries Deligne's condition for Shimura data of abelian type between subalgebras of a
complex Lie algebra `𝔤 = ℂⁿ` and their root systems. Call `μ` tripotent if `(ad μ)³ = ad μ`, and let
`𝓜` be a set of tripotent elements that normalise a simple subalgebra `𝔥`. A representation `ρ` of
`𝔥` is two-step if `ρ a * ρ b = 0` whenever `a` and `b` lie in one eigenspace, for a nonzero
eigenvalue, of some `ad μ` with `μ ∈ 𝓜`. Abelian type means that a nonzero two-step representation
exists (`HasTwoStepRep`). It passes from simple ideals to algebras and to conjugate gradings. In a
Chevalley basis `F` (a frame) a conjugate of each `μ` acts on `𝔥` as a minuscule coweight
(`Frame.exists_weylOrbit_conjugates`, `Frame.abs_degree_le`), so failure of abelian type passes to
the root system (`Frame.isNonabelianType`). The results are used in `New.Extras.MumfordTate`.

Reference: Milne, Shimura varieties and moduli, 2011, 10.8; Deligne, Variétés de Shimura, 1979,
1.3.10; Satake, 1965.
-/

open Matrix Submodule

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace LieLattice

variable {n : ℕ} (L : LieLattice n)

/-- The tripotent elements of `V`: those `μ` with `(ad μ)³ = ad μ`, which therefore grade `𝔤` in the
degrees `-1, 0, 1`. The Hodge cocharacters of a Shimura datum are examples. -/
abbrev tripotents (V : Submodule ℂ (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  {μ ∈ V | L.IsBoundedGrading 1 μ}

variable {L} {I 𝔥 : Submodule ℂ (Fin n → ℂ)} {𝓜 𝓜' : Set (Fin n → ℂ)} {μ : Fin n → ℂ}

/-- A nonzero element of a simple subalgebra generates it as an ideal. -/
theorem IsSimpleSubalgebra.adLieSpan_eq (simple : L.IsSimpleSubalgebra 𝔥) (mem : μ ∈ 𝔥)
    (ne : μ ≠ 0) : 𝔥.adLieSpan (ℂ ∙ μ) = 𝔥 :=
  (simple.1.ad_mem.isIdeal_adLieSpan mem).le.antisymm <|
    simple.le_of_not_disjoint le_normalizer_adLieSpan fun disjoint ↦
      ne (disjoint.le_bot ⟨mem, mem_adLieSpan⟩)

/-- The root system of a simple subalgebra is irreducible. -/
theorem Frame.isSimple {m : ℕ} (F : L.Frame ℂ 𝔥 m) (simple : L.IsSimpleSubalgebra 𝔥) :
    F.H.IsSimple := fun _ ne ↦ F.compactPart_eq_bot <|
  simple.adLieSpan_eq (F.mulVec_mem _) ((map_ne_zero_iff _ F.coweight_injective).2 ne)

/-- The projection onto a semisimple subalgebra `I` maps every subspace that contains `I` onto
`I`. -/
theorem IsSemisimpleSubalgebra.map_proj_eq (hI : L.IsSemisimpleSubalgebra I) (le : I ≤ 𝔥) :
    𝔥.map (L.proj I).mulVecLin = I :=
  le_antisymm (Set.forall_mem_image.2 fun a _ ↦ orthogonalProj_mem a)
    fun a ha ↦ ⟨a, le ha, hI.nondegenerate.orthogonalProj_eq_self_iff.2 ha⟩

/-! ### Families of abelian type -/

/-- If a simple ideal `I` of `𝔥` has a nonzero two-step representation for a set `𝓜` of elements
that normalise `I`, so has `𝔥`: compose it with the orthogonal projection onto `I`. -/
theorem HasTwoStepRep.of_isSimpleIdeal (h : L.HasTwoStepRep I 𝓜) (hI : L.IsSimpleIdeal 𝔥 I)
    (stable : 𝓜 ⊆ I.normalizer) : L.HasTwoStepRep 𝔥 𝓜 :=
  h.comap (hI.map_proj_eq hI.le) (fun _ ha b _ ↦ hI.proj_mulVec_lie (hI.normalizes ha) b)
    fun μ hμ ↦ ⟨μ, hμ, fun a _ ↦ orthogonalProj_ad_comm (stable hμ) a⟩

/-- Let `𝓜` and `𝓜'` be sets of gradings, and let a semisimple `𝔥` have a nonzero representation
that is two-step for `𝓜'` (elements of one nonzero degree act with product zero). Suppose that each
`μ ∈ 𝓜` has a conjugate that acts on `𝔥` as a member of `𝓜'`, the conjugation being a product of
automorphisms `exp (ad y)` with `y` nilpotent in the normaliser of `𝔥`. Then `𝔥` has one for `𝓜`. -/
theorem HasTwoStepRep.of_conj (h : L.HasTwoStepRep 𝔥 𝓜') (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (conj : ∀ μ ∈ 𝓜, ∃ g ∈ L.elementaryGroup 𝔥.normalizer, ∃ μ' ∈ 𝓜',
      g.1 *ᵥ μ - μ' ∈ 𝔥.centralizer) : L.HasTwoStepRep 𝔥 𝓜 := by
  -- The normaliser acts through its projection `p` to `𝔥`, so `g` lifts to a matrix `G` in the
  -- representation. It carries the degrees for `μ` to those for `μ'`.
  obtain ⟨m, ρ, ρ_ne, map_ad, graded⟩ := h
  refine ⟨m, ρ, ρ_ne, map_ad, fun μ hμ k ne a ha b hb ↦ ?_⟩
  obtain ⟨g, hg, μ', hμ', central⟩ := conj μ hμ
  let p := L.proj 𝔥
  have hom (y) (hy : y ∈ 𝔥.normalizer) (x) : ρ (p *ᵥ ⁅y, x⁆) = ⁅ρ (p *ᵥ y), ρ (p *ᵥ x)⁆ := by
    rw [h𝔥.proj_mulVec_lie hy, map_ad _ (orthogonalProj_mem y) _ (orthogonalProj_mem x)]
  obtain ⟨G, hG⟩ := exists_semiconjBy_of_mem_elementaryGroup (ρ := ρ ∘ₗ p.mulVecLin) hom hg
  have stays : ∀ x ∈ 𝔥, g.1 *ᵥ x ∈ 𝔥 := mulVec_mem_of_mem_elementaryGroup le_rfl hg
  have lifts (x) (hx : x ∈ 𝔥) : SemiconjBy G.1 (ρ x) (ρ (g.1 *ᵥ x)) := by
    simpa [p, h𝔥.nondegenerate.orthogonalProj_eq_self_iff.2, hx, stays, -mulVec_mulVec] using hG x
  have mem {x} (hx : x ∈ 𝔥 ⊓ L.degreePart μ k) : g.1 *ᵥ x ∈ 𝔥 ⊓ L.degreePart μ' k := by
    refine ⟨stays x hx.1, mem_degreePart.2 ?_⟩
    rw [← lie_eq_of_sub_mem_centralizer central (stays x hx.1)]
    exact mem_degreePart.1 (IsHom.mulVec_mem_degrees (elementaryGroup_le_autGroup hg) hx.2)
  refine G.mul_right_eq_zero.1 ?_
  calc G * (ρ a * ρ b) = ρ (g.1 *ᵥ a) * ρ (g.1 *ᵥ b) * G :=
        (lifts a ha.1).mul_right (lifts b hb.1)
    _ = 0 := by rw [graded μ' hμ' k ne _ (mem ha) _ (mem hb), zero_mul]

/-- Let `𝔥` have no nonzero two-step representation for `𝓜`. If `𝔥` acts in two steps on a subspace
`N` of `𝔤` that it normalises, then it commutes with `N`. -/
theorem le_centralizer_of_not_hasTwoStepRep (nonabelian : ¬ L.HasTwoStepRep 𝔥 𝓜)
    {N : Submodule ℂ (Fin n → ℂ)} (stable : 𝔥 ≤ N.normalizer)
    (twoStep : ∀ μ ∈ 𝓜, ∀ k ≠ 0, ∀ a ∈ 𝔥 ⊓ L.degreePart μ k, ∀ b ∈ 𝔥 ⊓ L.degreePart μ k,
      ∀ x ∈ N, ⁅a, ⁅b, x⁆⁆ = 0) : 𝔥 ≤ N.centralizer := by
  -- Extend the action on `N` to a representation `ρ` on `𝔤`, through a projection `P` onto `N`.
  obtain ⟨P, P_mem : ∀ x, P *ᵥ x ∈ N, fixes : ∀ x ∈ N, P *ᵥ x = x⟩ :=
    N.exists_projection_of_isDedekindDomain ℂ
  let ρ := LinearMap.mulRight ℂ P ∘ₗ L.ad ℂ
  have acts (a x) : ρ a *ᵥ x = ⁅a, P *ᵥ x⁆ := (mulVec_mulVec ..).symm
  have product (a) {b} (hb : b ∈ 𝔥) (x) : (ρ a * ρ b) *ᵥ x = ⁅a, ⁅b, P *ᵥ x⁆⁆ := by
    rw [← mulVec_mulVec, acts, acts, fixes _ (stable hb _ (P_mem x))]
  have graded : L.IsTwoStepRep 𝔥 𝓜 ρ :=
    { map_ad a ha b hb := ext_iff_mulVec.2 fun x ↦ by
        rw [Ring.lie_def, sub_mulVec, product a hb, product b ha, acts, lie_lie]
      mul_eq_zero μ hμ k ne a ha b hb := ext_iff_mulVec.2 fun x ↦ by
        rw [product a hb.1, twoStep μ hμ k ne a ha b hb _ (P_mem x), zero_mulVec] }
  have kills : 𝔥 ≤ ρ.ker := by_contra fun ne ↦ nonabelian ⟨n, ρ, ne, graded⟩
  exact fun a ha ↦ mem_centralizer_iff'.2 fun x hx ↦ by
    rw [← fixes x hx, ← acts, kills ha, zero_mulVec]

/-- If a simple subalgebra has no nonzero two-step representation for `𝓜`, some member of `𝓜` does
not commute with it; otherwise the adjoint representation would serve. -/
theorem IsSimpleSubalgebra.exists_notMem_centralizer (simple : L.IsSimpleSubalgebra 𝔥)
    (nonabelian : ¬ L.HasTwoStepRep 𝔥 𝓜) : ∃ μ ∈ 𝓜, μ ∉ 𝔥.centralizer := by
  -- Else `𝔥` has no elements of nonzero degree.
  by_contra! central
  refine simple.not_le_centralizer <| le_centralizer_of_not_hasTwoStepRep nonabelian simple.ad_mem
    fun μ hμ k ne a ha b _ x _ ↦ ?_
  have zero : a = 0 := eq_zero_of_mem_degrees ha.2 (mem_degreePart_zero.2 (central μ hμ a ha.1))
  simp [zero]

/-! ### The coweights of a family -/

namespace Frame

variable {m : ℕ} (F : L.Frame ℂ 𝔥 m) (simple : L.IsSimpleSubalgebra 𝔥)

include simple in
/-- Failure of abelian type passes to the root system. Call a representation two-step for `𝓜` if any
two elements in one eigenspace of an `ad μ`, `μ ∈ 𝓜`, with nonzero eigenvalue, act with product
zero. Let `𝔥` be simple, with no nonzero such representation. Let each `μ ∈ 𝓜`, moved by a product
of automorphisms `exp (ad y)` with `y ∈ 𝔥` nilpotent, act on `𝔥` as a member of a set `𝒩` of
minuscule coweights. Then `𝒩` has a nonzero member, and no nonzero representation is two-step for
`𝒩` (`IsNonabelianType`). -/
theorem isNonabelianType {𝒩 : Set (Fin F.H.rank → ℤ)} (subset : 𝒩 ⊆ F.H.minuscule)
    (conj : ∀ μ ∈ 𝓜, ∃ ν ∈ 𝒩, ∃ g ∈ L.elementaryGroup 𝔥,
      g.1 *ᵥ μ - F.coweight ν ∈ 𝔥.centralizer)
    (nonabelian : ¬ L.HasTwoStepRep 𝔥 𝓜) : F.H.IsNonabelianType 𝒩 := by
  -- The coweights themselves are not of abelian type for `𝔥`.
  have coweights : ¬ L.HasTwoStepRep 𝔥 (F.coweight '' 𝒩) := fun abelian ↦ by
    refine nonabelian (abelian.of_conj simple.1 fun μ hμ ↦ ?_)
    obtain ⟨ν, hν, g, hg, central⟩ := conj μ hμ
    exact ⟨g, elementaryGroup_mono (IsSubalgebra.le_normalizer simple.ad_mem) hg, _, ⟨ν, hν, rfl⟩,
      central⟩
  have nonzero : ∃ ν ∈ 𝒩, ν ≠ 0 := by
    obtain ⟨_, ⟨ν, hν, rfl⟩, moves⟩ := simple.exists_notMem_centralizer coweights
    exact ⟨ν, hν, fun zero ↦ moves (by simp [zero])⟩
  -- The abelian type would pull back from the Chevalley lattice along the inverse `π` of the frame.
  obtain ⟨π, retract⟩ := F.exists_isRetract
  have back (a) : π *ᵥ F.φ *ᵥ a = a := retract.mulVec_mulVec_eq a
  have onto : 𝔥.map π.mulVecLin = ⊤ := top_unique fun a _ ↦ ⟨_, F.mulVec_mem a, back a⟩
  refine ⟨F.isSimple simple, subset, nonzero, fun abelian ↦ coweights (abelian.comap onto ?_ ?_)⟩
  · -- It preserves the brackets in `𝔥`.
    simp [← F.range_eq, ← F.isHom.mulVec_lie, back, -mulVec_mulVec]
  · -- It turns the bracket with `F.coweight ν` into that with `ν`.
    refine Set.forall_mem_image.2 fun ν hν ↦ ⟨_, ⟨ν, hν, rfl⟩, ?_⟩
    simp [← F.range_eq, coweight_apply, ← F.isHom.mulVec_lie, back, -mulVec_mulVec]

end Frame

end LieLattice
