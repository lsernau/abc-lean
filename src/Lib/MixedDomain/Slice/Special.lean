import Lib.MixedDomain.Analytic.Holomorphic

/-!
# Mumford–Tate algebras and the special closure of a point

This file shows that every point of a mixed domain lies in a least special subvariety. Let `M` be a
mixed Shimura datum with Lie algebra `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`. The special subdomain of a rational
subalgebra `U` is the set of points whose Hodge cocharacter lies in `U_ℂ`, and the Mumford–Tate
algebra of `p` is the least `U` whose special subdomain contains `p`. For a group `Γ` of integral
automorphisms, a special set is the `Γ`-orbit of a nonempty special subdomain: the preimage of a
special subvariety of the quotient.

The orbit of the subdomain of the Mumford–Tate algebra of `p` is the least special set through `p`
(`isLeast_specialClosure`), because integral automorphisms map Mumford–Tate algebras to Mumford–Tate
algebras. The file also has criteria for a weakly special subdomain through `p` to lie in the least
special one (`IsSliceInClosure`). `Lib.MixedDomain.Slice.Morphism` and the files of `New.Mixed` use
these facts.

Reference: Gao, Towards the André–Oort conjecture for mixed Shimura varieties, 2017, Prop. 2.6(1),
Def. 5.9, Lemma 5.11.
-/

open Matrix Module
open scoped Pointwise

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {U V : LieSubalgebra ℚ (M.LieAlg ℚ)} {p q : M.Point}
      {Γ : Subgroup M.Aut}
  {a : M.Aut} {S T : Set M.Point} {B B' : ℕ}

/-! ### Mumford–Tate algebras -/

theorem mem_specialSubdomain_mumfordTateAlgebra (hp : p ∈ M.domain) :
    p ∈ specialSubdomain (mumfordTateAlgebra p) :=
  ⟨hp, mumfordTateAlgebra_le_iff.1 le_rfl⟩

theorem mumfordTateAlgebra_le (hp : p ∈ specialSubdomain U) : mumfordTateAlgebra p ≤ U :=
  sInf_le hp.2

theorem isNormalizedBy_mumfordTateAlgebra (hp : p ∈ M.domain) :
    IsNormalizedBy (mumfordTateAlgebra p) p :=
  isNormalizedBy_of_mem_specialSubdomain (mem_specialSubdomain_mumfordTateAlgebra hp)

/-- Two conditions on a rational subalgebra `U` and a point `p`: the point normalises `U`, so that
the slice of `U` through `p` is a weakly special subdomain, and this slice lies in the least special
subdomain through `p`, that of its Mumford–Tate algebra. For the point `(2, 4, 3)` of `𝔾ₘ³`, whose
special closure is `y = x²`, the cosets through it of the subtori of this surface are such slices.
-/
structure IsSliceInClosure (U : LieSubalgebra ℚ (M.LieAlg ℚ)) (p : M.Point) : Prop where
  /-- The Hodge cocharacter of `p` normalises `U_ℂ`, so the slice is weakly special. -/
  isNormalizedBy : IsNormalizedBy U p
  subset : slice U p ⊆ specialSubdomain (mumfordTateAlgebra p)

/-- The point `p` itself is a slice in its special closure. -/
theorem isSliceInClosure_bot (hp : p ∈ M.domain) : IsSliceInClosure ⊥ p :=
  ⟨isNormalizedBy_bot hp, by simpa [slice_bot hp] using mem_specialSubdomain_mumfordTateAlgebra hp⟩

/-- The special subdomain of the graded subalgebra `ℚ w ⊕ H ⊕ B ⊕ L` consists of the points
`(y, v, s)` of the domain with `y ∈ H_ℝ`, `v ∈ B_ℝ` and `s ∈ L_ℂ`. -/
theorem mem_specialSubdomain_graded_iff {H B L pure acts pairs} :
    p ∈ specialSubdomain (graded (H := H) (B := B) (L := L) ⊤ pure acts pairs) ↔
      p ∈ M.domain ∧ p.y ∈ H.realSpan ∧ p.v ∈ B.realSpan ∧ p.s ∈ L.complexSpan := by
  simp [mem_specialSubdomain_iff, parts_graded, mem_complexSpan_graded_iff,
    Submodule.ofReal_mem_piBaseChange_iff]

/-- Let `p` normalise `U`. Suppose that the pure part of `U` normalises the Mumford–Tate algebra of
`p.y`, and that the graded parts of `U` in `V` and `W` lie in those of the Mumford–Tate algebra of
`p`. Then the slice of `U` through `p` (the weakly special subdomain in the direction of `U`) lies
in the least special subdomain through `p`. -/
theorem IsNormalizedBy.isSliceInClosure_of_parts_le (hU : IsNormalizedBy U p)
    (pure : PolarizedMixedDatum.purePart U ≤ (M.pure.mumfordTateAlgebra p.y).normalizer)
    (abelian : abelianPart U ≤ abelianPart (mumfordTateAlgebra p))
    (toric : toricPart U ≤ toricPart (mumfordTateAlgebra p)) : IsSliceInClosure U p := by
  -- Both sets are slices through `p`. Compare them component by component.
  refine ⟨hU, fun q => ?_⟩
  have mem := mem_specialSubdomain_mumfordTateAlgebra hU.mem
  have pure_le : M.pure.mumfordTateAlgebra p.y ≤
      PolarizedMixedDatum.purePart (mumfordTateAlgebra p) :=
    HermitianDatum.mumfordTateAlgebra_le isSubalgebra_purePart (y_mem_realSpan_purePart mem)
  rw [hU.mem_slice_iff, mem_specialSubdomain_iff_of_mem mem]
  rintro ⟨y_mem, v_mem, s_mem⟩
  -- The normaliser of the Mumford–Tate algebra of `p.y` has the same slice as this algebra.
  replace y_mem : q.y ∈ M.pure.slice (M.pure.mumfordTateAlgebra p.y) p.y :=
    (M.pure.slice_normalizer_mumfordTateAlgebra hU.mem).le (HermitianDatum.slice_mono pure y_mem)
  exact ⟨HermitianDatum.slice_mono pure_le y_mem, Submodule.piBaseChange_mono abelian v_mem,
    Submodule.piBaseChange_mono toric s_mem⟩

/-- If `p` normalises `U` and `U` normalises the Mumford–Tate algebra of `p`, then the slice of `U`
through `p` lies in the least special subdomain. -/
theorem IsNormalizedBy.isSliceInClosure_of_le_normalizer (hU : IsNormalizedBy U p)
    (le : U ≤ (mumfordTateAlgebra p).normalizer) : IsSliceInClosure U p := by
  -- Both sets are slices through `p`, and `p.μ ∈ mt p` brackets `U_ℂ` into `mt p`.
  have mem := mem_specialSubdomain_mumfordTateAlgebra hU.mem
  have bracket (b) (hb : b ∈ U.complexSpan) : ⁅p.μ, b⁆ ∈ (mumfordTateAlgebra p).complexSpan :=
    Submodule.lie_mem_comm.1
      (mem_complexSpan_normalizer_iff.1 (Submodule.piBaseChange_mono le hb) _ mem.2)
  exact ⟨hU, (hU.isStable.slice_subset_of_lie_mem (isNormalizedBy_mumfordTateAlgebra hU.mem)
    bracket).trans_eq (slice_eq_specialSubdomain mem)⟩

/-- Let `p` normalise `U` and lie on the special subdomain of `V`. The slice of `U` through `p` lies
in this subdomain if and only if cutting `U` with `V` does not lower its dimension. -/
theorem IsNormalizedBy.slice_subset_specialSubdomain_iff (hU : IsNormalizedBy U p)
    (hp : p ∈ specialSubdomain V) :
    slice U p ⊆ specialSubdomain V ↔ sliceDim U ≤ sliceDim (V ⊓ U) := by
  -- Both sides say that the tangent space `T` of the slice lies in `V_ℂ`.
  have hV := isNormalizedBy_of_mem_specialSubdomain hp
  let T := U.complexSpan ⊓ Cocharacter.tangent p.μ
  rw [← slice_eq_specialSubdomain hp, hU.sliceDim_eq, (hV.inf hU).sliceDim_eq, complexSpan_inf,
    inf_assoc]
  calc slice U p ⊆ slice V p ↔ T ≤ V.complexSpan := hU.isStable.slice_subset_iff hV.isStable
    _ ↔ V.complexSpan ⊓ T = T := inf_eq_right.symm
    _ ↔ finrank ℂ T ≤ finrank ℂ ↥(V.complexSpan ⊓ T) :=
      ⟨fun eq => by rw [eq], Submodule.eq_of_le_of_finrank_le inf_le_right⟩

/-- **Parallel slices.** Let `U` and `V` be rational subalgebras. Let `p` and `q` lie on the special
subdomain `X_V`, and let `dim X_V` be at most the dimension of the least special subdomain through
`p`. Let `p` normalise `U`. If the weakly special subdomain (slice) of `U` through `q` lies in the
least special subdomain through `q`, then the same holds at `p`. -/
theorem IsSliceInClosure.of_sliceDim_le (inside : IsSliceInClosure U q)
    (hq : q ∈ specialSubdomain V) (hp : p ∈ specialSubdomain V) (le : sliceDim V ≤ specialDim p)
    (hU : IsNormalizedBy U p) : IsSliceInClosure U p := by
  -- The slice through `q` lies in `X_V`, a condition on the dimensions of `U` and `V ⊓ U` alone.
  have keeps : sliceDim U ≤ sliceDim (V ⊓ U) :=
    (inside.isNormalizedBy.slice_subset_specialSubdomain_iff hq).1
      (inside.subset.trans (specialSubdomain_mono (mumfordTateAlgebra_le hq)))
  -- So the slice through `p` lies in `X_V` too, which is the least special subdomain through `p`.
  have least : specialSubdomain V ⊆ specialSubdomain (mumfordTateAlgebra p) := by
    rwa [← slice_eq_specialSubdomain hp,
      (isNormalizedBy_of_mem_specialSubdomain hp).slice_subset_specialSubdomain_iff
        (mem_specialSubdomain_mumfordTateAlgebra hp.1), inf_eq_left.2 (mumfordTateAlgebra_le hp)]
  exact ⟨hU, ((hU.slice_subset_specialSubdomain_iff hp).2 keeps).trans least⟩

/-! ### Special sets -/

/-- An integral automorphism `a` maps the special subdomain of `U` onto that of the image of `U`. -/
theorem Aut.specialSubdomain_map (a : M.Aut) :
    specialSubdomain (U.map a.toHom.lie) = a • specialSubdomain U := by
  -- The cocharacter of `a • p` is the image of that of `p` under an injective map.
  have injective : Function.Injective a.toHom.complex :=
    mulVec_injective_of_isUnit ((Group.isUnit a).map (M.adjointRep ℂ))
  refine Set.ext <| (MulAction.surjective a).forall.2 fun p => ?_
  rw [Set.smul_mem_smul_set_iff]
  refine and_congr (a.smul_mem_domain_iff p) ?_
  rw [Hom.complexSpan_map, a.μ_smul]
  exact injective.mem_set_image

theorem IsSpecialOfComplexityLE.isSpecial (hS : IsSpecialOfComplexityLE Γ S B) : IsSpecial Γ S :=
  hS.imp fun _ hU => ⟨hU.1, hU.2.2⟩

variable (Γ) in
/-- For every growth scale `σ` and all large `s`, the special closure of a given point of the domain
has complexity at most `σ s`. -/
theorem eventually_isSpecialOfComplexityLE_specialClosure (hp : p ∈ M.domain) (σ : GrowthScale) :
    ∀ᶠ s in .atTop, IsSpecialOfComplexityLE Γ (specialClosure Γ p) (σ s) :=
  ((mumfordTateAlgebra p).eventually_spanSizeLE σ).mono fun _ small =>
    ⟨_, ⟨p, mem_specialSubdomain_mumfordTateAlgebra hp⟩, small, rfl⟩

/-- The points of a `Γ`-orbit have the same special closure. -/
theorem specialClosure_smul (ha : a ∈ Γ) : specialClosure Γ (a • p) = specialClosure Γ p := by
  -- The least special subdomain through `a • p` is the translate of that through `p`.
  have algebra : mumfordTateAlgebra (a • p) = _ := a.toHom.mumfordTateAlgebra_apply
  rw [specialClosure, algebra, Aut.specialSubdomain_map, Zariski.orbit_image ha, specialClosure]

/-- The **special closure** of a point `p` of the domain is the least special set that contains
`p`. -/
theorem isLeast_specialClosure (hp : p ∈ M.domain) :
    IsLeast {S | IsSpecial Γ S ∧ p ∈ S} (specialClosure Γ p) := by
  have mem := mem_specialSubdomain_mumfordTateAlgebra hp
  refine ⟨⟨⟨mumfordTateAlgebra p, ⟨p, mem⟩, rfl⟩, Zariski.subset_orbit mem⟩, ?_⟩
  rintro _ ⟨⟨U, -, rfl⟩, a, ha, q, hq, rfl⟩
  calc specialClosure Γ (a • q) = specialClosure Γ q := specialClosure_smul ha
    _ ⊆ Zariski.orbit Γ (specialSubdomain U) :=
      Set.smul_subset_smul_left (specialSubdomain_mono (mumfordTateAlgebra_le hq))

end PolarizedMixedDatum
