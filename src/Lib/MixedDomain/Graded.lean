import Lib.Hermitian.Slice.Direction
import Lib.MixedDomain.Adjoint
import Lib.MixedDomain.Hodge

/-!
# The graded parts of a subalgebra

This file describes a special subdomain of a mixed Shimura domain by linear equations. The Lie
algebra of a mixed datum `M` is `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, where `ad w` is `0`, `1`, `2` on `𝔢`, `V`,
`W`, and a point `p = (y, v, s)` has a Hodge cocharacter `μ ∈ P_ℂ`. A subalgebra `U` has graded
parts in `𝔢`, `V` and `W` for the weight filtration: its pure, abelian and toric parts, whose
spans over a field `K` are the parts of `U_K` (`piBaseChange_parts`). A translation is an
automorphism `exp (ad z)` with `z ∈ V ⊕ W`. If a translate of `w` normalises `U_ℂ`, the translation
maps the complex span of the three parts onto `U_ℂ ∩ (𝔢 ⊕ V ⊕ W)` (`expAd_mem_iff`), because `U_ℂ`
is the sum of its eigenspaces for that translate. Hence a point of the domain lies in the special
subdomain `{μ ∈ U_ℂ}` if and only if `y` lies in the real span of the pure part and the translate of
`w` by `(v, s)` lies in `U_ℂ` (`mem_specialSubdomain_iff`). `Lib.MixedDomain.Slice.Basic` uses this
for weakly special subdomains.

Reference: Gao, *Towards the André-Oort conjecture for mixed Shimura varieties*, 2017 (arXiv
1310.1302), Props. 2.9, 5.4, 7.2.
-/

open Matrix Complex

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β}

/-- If the bracket `V × V → W` maps `B × B` into `L`, for rational subspaces `B` and `L`, then the
same holds for their spans over a `ℚ`-algebra `K`. -/
theorem pairing_mem_piBaseChange {K : Type} [CommRing K] [Algebra ℚ K]
    {B : Submodule ℚ (α ⊕ α → ℚ)} {L : Submodule ℚ (β → ℚ)}
    (le : Submodule.map₂ (M.pairing ℚ) B B ≤ L) {v v' : α ⊕ α → K} (hv : v ∈ B.piBaseChange K)
    (hv' : v' ∈ B.piBaseChange K) : M.pairing K v v' ∈ L.piBaseChange K := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (M.pairing K) ?_ v v' hv hv'
  rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
  exact Submodule.subset_span
    ⟨_, le (Submodule.apply_mem_map₂ _ hb hb'), M.comp_pairing b b' (algebraMap ℚ K)⟩

/-! ### The three parts -/

section Parts

open LieAlg

/-- The pure part of a subalgebra `U`: the image in `𝔢` of `U ∩ (𝔢 ⊕ V ⊕ W)`. It describes the
projection of the subdomain of `U` to the hermitian domain. -/
def purePart (U : LieSubalgebra ℚ (M.LieAlg ℚ)) : Submodule ℚ (Fin n → ℚ) :=
  (U.toSubmodule ⊓ t.ker).map x

/-- The abelian part of a subalgebra `U`: the image in `V` of `U ∩ (V ⊕ W)`. It gives the direction
of the subdomain of `U` in the abelian fibres. -/
def abelianPart (U : LieSubalgebra ℚ (M.LieAlg ℚ)) : Submodule ℚ (α ⊕ α → ℚ) :=
  (U.toSubmodule ⊓ (t.ker ⊓ x.ker)).map v

/-- The toric part of a subalgebra `U`: the intersection `U ∩ W`. It gives the direction of the
subdomain of `U` in the toric fibres. -/
def toricPart (U : LieSubalgebra ℚ (M.LieAlg ℚ)) : Submodule ℚ (β → ℚ) :=
  (U.toSubmodule ⊓ (t.ker ⊓ x.ker ⊓ v.ker)).map s

end Parts

variable {U V : LieSubalgebra ℚ (M.LieAlg ℚ)} {H : Submodule ℚ (Fin n → ℚ)} {p : M.Point}
  {a : M.LieAlg ℂ} {l : α ⊕ α → ℂ} {m : β → ℂ}

theorem mem_toricPart_iff {s} : s ∈ toricPart U ↔ .mk 0 0 0 s ∈ U := by
  simp [toricPart, LieAlg.exists_iff M]

open LieAlg in
/-- The spans of the three parts of `U` over a field `K` of characteristic zero are the
corresponding parts of `U_K`. -/
theorem piBaseChange_parts {K : Type} [Field K] [CharZero K] :
    (purePart U).piBaseChange K = (U.piBaseChange K ⊓ t.ker).map x ∧
    (abelianPart U).piBaseChange K = (U.piBaseChange K ⊓ (t.ker ⊓ x.ker)).map v ∧
    (toricPart U).piBaseChange K = (U.piBaseChange K ⊓ (t.ker ⊓ x.ker ⊓ v.ker)).map s := by
  -- Spans over `K` commute with intersections, and with images and kernels of coordinate maps.
  have image {κ : Type} (e : κ → M.Index) (W : Submodule ℚ (M.LieAlg ℚ)) :
      (W.map (.funLeft ℚ ℚ e)).piBaseChange K = (W.piBaseChange K).map (.funLeft K K e) := by
    simp only [Submodule.piBaseChange, Submodule.map_span, Submodule.map_coe, Set.image_image]
    rfl
  obtain ⟨ker_t, ker_x, ker_v⟩ : (t (M := M)).ker = t.ker.piBaseChange (K := ℚ) K ∧
      (x (M := M)).ker = x.ker.piBaseChange (K := ℚ) K ∧
      (v (M := M)).ker = v.ker.piBaseChange (K := ℚ) K := by
    -- An element of `K` is zero if and only if its rational components are.
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [Submodule.mem_piBaseChange_iff_forall_comp_mem,
      funext_iff, forall_and, forall_comm (α := _ →ₗ[ℚ] ℚ), Module.forall_dual_apply_eq_zero_iff]
  -- So the intersections on the right are the spans of the rational intersections that define the
  -- parts, and `x`, `v` and `s` are coordinate maps.
  simp only [ker_t, ker_x, ker_v, ← Submodule.piBaseChange_inf]
  exact ⟨image .., image .., image ..⟩

/-- The component in `𝔢` of a vector of `U_ℂ` without component along `w` lies in the complex span
of the pure part. -/
theorem x_mem_complexSpan_purePart (ha : a ∈ U.complexSpan) (ht : a.t = 0) :
    a.x ∈ (purePart U).complexSpan :=
  piBaseChange_parts.1.ge ⟨a, ⟨ha, ht⟩, rfl⟩

/-- If `[U, V] ⊆ W`, the same holds for the pure parts. -/
theorem lie_mem_purePart {W : LieSubalgebra ℚ (M.LieAlg ℚ)} (mem : ∀ a ∈ U, ∀ b ∈ V, ⁅a, b⁆ ∈ W) :
    ∀ x ∈ purePart U, ∀ x' ∈ purePart V, ⁅x, x'⁆ ∈ purePart W := by
  rintro _ ⟨a, ⟨ha, -⟩, rfl⟩ _ ⟨b, ⟨hb, -⟩, rfl⟩
  exact ⟨⁅a, b⁆, ⟨mem a ha b hb, rfl⟩, rfl⟩

/-- The pure part of `U` is a subalgebra of `𝔢`. -/
theorem isSubalgebra_purePart : (purePart U).IsSubalgebra :=
  lie_mem_purePart fun _ ha _ => U.lie_mem ha

/-- The abelian part of `V` is invariant under the action of the pure part of a subalgebra `U` that
normalises `V`. -/
theorem rep_mulVec_mem_abelianPart (le : U ≤ V.normalizer) :
    ∀ x ∈ purePart U, ∀ v ∈ abelianPart V, M.rep ℚ x *ᵥ v ∈ abelianPart V := by
  rintro _ ⟨a, ⟨ha, a_t⟩, rfl⟩ _ ⟨b, ⟨hb, b_t, b_x⟩, rfl⟩
  exact ⟨⁅a, b⁆, ⟨V.ideal_in_normalizer (le ha) hb, by simp_all⟩, by simp_all⟩

/-- The brackets of vectors of the abelian part of `U` lie in the toric part. -/
theorem map₂_pairing_le_toricPart :
    Submodule.map₂ (M.pairing ℚ) (abelianPart U) (abelianPart U) ≤ toricPart U := by
  rw [Submodule.map₂_le]
  rintro _ ⟨a, ⟨ha, a_t, a_x⟩, rfl⟩ _ ⟨b, ⟨hb, b_t, b_x⟩, rfl⟩
  exact ⟨⁅a, b⁆, ⟨U.lie_mem ha hb, by simp_all⟩, by simp_all⟩

variable (M) in
/-- The rational subspace `B ⊆ V` defines an abelian subvariety of the fibre over the point `y` of
the pure domain: its real span is a complex subspace of `V_ℝ` for the complex structure at `y`. -/
structure IsAbelianSubspace (y : Fin n → ℝ) (B : Submodule ℚ (α ⊕ α → ℚ)) : Prop where
  mem : y ∈ M.pure.domain
  /-- The real span of `B` is preserved by `ρ(y)`, a real multiple of the complex structure. -/
  mulVec_mem : ∀ v ∈ B.realSpan, M.rep ℝ y *ᵥ v ∈ B.realSpan

/-- Let `p = (y, v, s)` and let `B` be an abelian subspace at `y`. The component `v / 2 + i ρ(y) v`
in `V` of the Hodge cocharacter of `p` lies in `B_ℂ` if and only if `v ∈ B_ℝ`. -/
theorem IsAbelianSubspace.v_μ_mem_iff {B} (hB : M.IsAbelianSubspace p.y B) :
    p.μ.v ∈ B.complexSpan ↔ p.v ∈ B.realSpan := by
  have re_eq : re ∘ p.μ.v = (2⁻¹ : ℝ) • p.v := by simp [Point.μ, funext_iff]
  have im_eq : im ∘ p.μ.v = M.rep ℝ p.y *ᵥ p.v := by simp [Point.μ, funext_iff]
  rw [Submodule.mem_piBaseChange_iff_re_im_mem_realSpan, re_eq, im_eq,
    Submodule.smul_mem_iff _ (by simp)]
  exact and_iff_left_of_imp (hB.mulVec_mem _)

/-! ### Subalgebras with given parts -/

section Graded

variable {T : Submodule ℚ ℚ} {B : Submodule ℚ (α ⊕ α → ℚ)} {L : Submodule ℚ (β → ℚ)}
  {pure : H.IsSubalgebra} {acts : ∀ x ∈ H, ∀ v ∈ B, M.rep ℚ x *ᵥ v ∈ B}
  {pairs : Submodule.map₂ (M.pairing ℚ) B B ≤ L}

variable (T pure acts pairs) in
/-- The graded subalgebra `T w ⊕ H ⊕ B ⊕ L` of `P`, for subspaces `T ⊆ ℚ`, `H ⊆ 𝔢`, `B ⊆ V` and
`L ⊆ W` such that `H` is a subalgebra, `H` preserves `B`, and brackets of vectors of `B` lie in
`L`. -/
def graded : LieSubalgebra ℚ (M.LieAlg ℚ) where
  toSubmodule := T.comap LieAlg.t ⊓ (H.comap LieAlg.x ⊓ (B.comap LieAlg.v ⊓ L.comap LieAlg.s))
  lie_mem' := by
    simp +contextual [Submodule.add_mem_iff_left, Submodule.sub_mem_iff_left, Submodule.smul_mem,
      pure _, acts, Submodule.map₂_le.1 pairs]

/-- The pure, abelian and toric parts of `T w ⊕ H ⊕ B ⊕ L` are `H`, `B` and `L`. -/
theorem parts_graded : purePart (graded T pure acts pairs) = H ∧
    abelianPart (graded T pure acts pairs) = B ∧ toricPart (graded T pure acts pairs) = L := by
  have nonempty : (∃ v, v ∈ B) ∧ ∃ s, s ∈ L := ⟨B.nonempty, L.nonempty⟩
  simp [purePart, abelianPart, toricPart, graded, Submodule.ext_iff, nonempty,
    LieAlg.exists_iff M]

/-- A vector lies in the complex span of `T w ⊕ H ⊕ B ⊕ L` if and only if each of its four
components lies in the complex span of the corresponding summand. -/
theorem mem_complexSpan_graded_iff : a ∈ (graded T pure acts pairs).complexSpan ↔
    (∀ φ : ℂ →ₗ[ℚ] ℚ, φ a.t ∈ T) ∧ a.x ∈ H.complexSpan ∧ a.v ∈ B.complexSpan ∧
      a.s ∈ L.complexSpan := by
  simp only [Submodule.mem_piBaseChange_iff_forall_comp_mem, ← forall_and]
  rfl

/-- Let `B ⊆ V` be an abelian subspace at `y`, and let `L ⊆ W` contain the brackets of vectors of
`B`. Every point `(y, v, s)` with `v ∈ B_ℝ` normalises the subalgebra `B ⊕ L`. -/
theorem IsAbelianSubspace.isNormalizedBy_graded {pure acts} (hB : M.IsAbelianSubspace p.y B)
    (hv : p.v ∈ B.realSpan) : IsNormalizedBy (graded (H := ⊥) ⊥ pure acts pairs) p where
  mem := hB.mem
  isSubalgebra := isSubalgebra_complexSpan
  lie_mem := by
    -- On `V` the component `μ.x = -i y` acts by `-i ρ(y)`, and `μ.v` lies in `B_ℂ`.
    have abelian : ∀ v ∈ B.complexSpan, M.rep ℂ p.μ.x *ᵥ v ∈ B.complexSpan := by
      simp +contextual [Point.x_μ, rep_hodgeCocharacter, neg_mulVec, smul_mulVec,
        Submodule.smul_mem, Submodule.map_ofReal_mulVec_mem_piBaseChange hB.mulVec_mem]
    have toric : ∀ v ∈ B.complexSpan, M.pairing ℂ p.μ.v v ∈ L.complexSpan :=
      fun _ => pairing_mem_piBaseChange pairs (hB.v_μ_mem_iff.2 hv)
    -- The bracket of `μ` with `(0, 0, v, s)` is `(0, 0, -v / 2 + ρ(μ.x) v, -s + ψ(μ.v, v))`.
    simp +contextual [Submodule.mem_transporter', mem_complexSpan_graded_iff,
      Module.forall_dual_apply_eq_zero_iff, add_mem, Submodule.smul_mem, abelian, toric]

end Graded

/-! ### Subalgebras normalised by a point -/

/-- A point normalises `U` if and only if it lies in the special subdomain of the normaliser of
`U`. -/
theorem isNormalizedBy_iff_mem_specialSubdomain_normalizer :
    IsNormalizedBy U p ↔ p ∈ specialSubdomain U.normalizer :=
  ⟨fun hU => ⟨hU.mem, mem_complexSpan_normalizer_iff.2 hU.lie_mem⟩,
    fun ⟨hp, μ_mem⟩ => ⟨hp, isSubalgebra_complexSpan, mem_complexSpan_normalizer_iff.1 μ_mem⟩⟩

/-- Every point of the special subdomain of `U` normalises `U`. -/
theorem isNormalizedBy_of_mem_specialSubdomain (hp : p ∈ specialSubdomain U) : IsNormalizedBy U p :=
  ⟨hp.1, isSubalgebra_complexSpan, isSubalgebra_complexSpan _ hp.2⟩

theorem isNormalizedBy_bot (hp : p ∈ M.domain) : IsNormalizedBy ⊥ p :=
  ⟨hp, isSubalgebra_complexSpan, by simp [Submodule.mem_transporter']⟩

/-- A point that normalises two subalgebras normalises their intersection. -/
theorem IsNormalizedBy.inf (hU : IsNormalizedBy U p) (hV : IsNormalizedBy V p) :
    IsNormalizedBy (U ⊓ V) p where
  mem := hU.mem
  isSubalgebra := isSubalgebra_complexSpan
  lie_mem := by
    rw [complexSpan_inf]
    exact fun a ⟨haU, haV⟩ => ⟨hU.lie_mem a haU, hV.lie_mem a haV⟩

/-! ### The normal form -/

/-- A subspace `S` of `P_ℂ = ℂ w ⊕ 𝔢 ⊕ V ⊕ W` that is stable under `ad w`, for `w = (1, 0, 0, 0)`,
is graded. So a vector `(0, x, v, s)` lies in `S` if and only if `S` has vectors of the forms
`(0, x, *, *)`, `(0, 0, v, *)` and `(0, 0, 0, s)`, whose *leading components* are `x`, `v` and
`s`. -/
theorem mem_iff_of_lie_weight_mem {S : Submodule ℂ (M.LieAlg ℂ)}
    (stable : ∀ {b}, b ∈ S → ⁅(.mk 1 0 0 0 : M.LieAlg ℂ), b⁆ ∈ S) {x v s} :
    .mk 0 x v s ∈ S ↔
      (∃ v' s', .mk 0 x v' s' ∈ S) ∧ (∃ s', .mk 0 0 v s' ∈ S) ∧ .mk 0 0 0 s ∈ S := by
  -- The components of a vector of `S` lie in `S`, as they are eigenvectors of `ad w` for `2, 1, 0`.
  have toric {x v s} (mem : .mk 0 x v s ∈ S) : .mk 0 0 0 s ∈ S := by
    convert S.smul_mem (2⁻¹ : ℂ) (sub_mem (stable (stable mem)) (stable mem)) using 1
    ext <;> simp
    ring
  have abelian {x v s} (mem : .mk 0 x v s ∈ S) : .mk 0 0 v 0 ∈ S := by
    convert sub_mem (stable mem) (S.smul_mem (2 : ℂ) (toric mem)) using 1
    ext1 <;> simp
  have pure {x v s} (mem : .mk 0 x v s ∈ S) : .mk 0 x 0 0 ∈ S := by
    convert S.sub_mem (S.sub_mem mem (abelian mem)) (toric mem) using 1
    ext1 <;> simp
  constructor
  · exact fun mem => ⟨⟨_, _, mem⟩, ⟨_, abelian mem⟩, toric mem⟩
  · rintro ⟨⟨_, _, hx⟩, ⟨_, hv⟩, hs⟩
    convert add_mem (add_mem (pure hx) (abelian hv)) hs using 1
    ext1 <;> simp

/-- **Normal form of a subalgebra.** Call the image of a vector under `exp (ad (l, m))`, for
`(l, m) ∈ V_ℂ ⊕ W_ℂ`, its translate. Let the translate of `w = (1, 0, 0, 0)` normalise `U_ℂ`. Then
the translate of a vector `(0, x, v, s)` lies in `U_ℂ` if and only if `x`, `v` and `s` lie in the
complex spans of the graded parts of `U` in `𝔢`, `V` and `W` (its pure, abelian and toric parts). -/
theorem expAd_mem_iff (normal : M.expAd l m (.mk 1 0 0 0) ∈ U.normalizer.complexSpan)
    (ht : a.t = 0) : M.expAd l m a ∈ U.complexSpan ↔ a.x ∈ (purePart U).complexSpan ∧
      a.v ∈ (abelianPart U).complexSpan ∧ a.s ∈ (toricPart U).complexSpan := by
  -- The preimage `S` of `U_ℂ` under the translation is stable under `ad w`, so it is graded.
  let S := U.complexSpan.comap (M.expAd l m).toLinearMap
  have stable {b} (hb : b ∈ S) : ⁅(.mk 1 0 0 0 : M.LieAlg ℂ), b⁆ ∈ S := by
    rw [Submodule.mem_comap, LieHom.coe_toLinearMap, LieHom.map_lie]
    exact mem_complexSpan_normalizer_iff.1 normal _ hb
  -- A translation keeps the leading component of a vector, so `U_ℂ` has the same parts as `S`.
  obtain ⟨pure, abelian, toric⟩ : (a.x ∈ (purePart U).complexSpan ↔ ∃ v s, .mk 0 a.x v s ∈ S) ∧
      (a.v ∈ (abelianPart U).complexSpan ↔ ∃ s, .mk 0 0 a.v s ∈ S) ∧
      (a.s ∈ (toricPart U).complexSpan ↔ .mk 0 0 0 a.s ∈ S) := by
    simp only [piBaseChange_parts, Submodule.mem_map]
    refine ⟨?_, ?_, ?_⟩ <;> rw [(M.expAd l m).surjective.exists] <;> simp [S, LieAlg.exists_iff M]
  -- So the three conditions say that `S` contains `(0, a.x, a.v, a.s)`, which is `a`.
  rw [pure, abelian, toric, ← mem_iff_of_lie_weight_mem stable, ← ht, LieAlg.eta]
  exact Submodule.mem_comap.symm

/-- Let `U_ℂ` contain the translate of `w` by `(l, m)`. The translate of a vector `a` of `P_ℂ` lies
in `U_ℂ` if and only if the components of `a` in `𝔢`, `V` and `W` lie in the complex spans of the
pure, abelian and toric parts of `U`. -/
theorem expAd_mem_complexSpan_iff (mem : M.expAd l m (.mk 1 0 0 0) ∈ U.complexSpan) :
    M.expAd l m a ∈ U.complexSpan ↔ a.x ∈ (purePart U).complexSpan ∧
      a.v ∈ (abelianPart U).complexSpan ∧ a.s ∈ (toricPart U).complexSpan := by
  rw [← Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ a.t mem), ← map_smul, ← map_sub,
    expAd_mem_iff (Submodule.piBaseChange_mono U.le_normalizer mem) (by simp)]
  simp

/-! ### The normal form at a point -/

/-- The *Deligne grading* at `p = (y, v, s)`: the translate `(1, 0, -v, -2 s)` of `w = (1, 0, 0, 0)`
by `(v, s)`. It splits the weight filtration, commutes with the Hodge cocharacter of `p`, and is an
affine function of the fibre coordinates `v` and `s`. -/
abbrev Point.deligneGrading (p : M.Point) : M.LieAlg ℂ := M.expAd (ofReal ∘ p.v) p.s (.mk 1 0 0 0)

/-- The Deligne grading is equivariant, as the linear part of an automorphism fixes `w`. -/
theorem Aut.deligneGrading_smul (a : M.Aut) :
    (a • p).deligneGrading = M.adjointRep ℂ a *ᵥ p.deligneGrading := by
  rw [adjointRep_mulVec, expAd_linearMatrix_mulVec_expAd]
  simp [linearMatrix_mulVec]

/-- If `U_ℂ` contains the Hodge cocharacter `μ` of `p`, it contains the Deligne grading, which is
`w' - [w', μ]` for `w' = -2 Re μ`. -/
theorem deligneGrading_mem_complexSpan (hp : p ∈ specialSubdomain U) :
    p.deligneGrading ∈ U.complexSpan := by
  let w' : M.LieAlg ℂ := .mk 1 0 (-ofReal ∘ p.v) ((-2 : ℂ) • ofReal ∘ re ∘ p.s)
  -- Both identities are checked in the four components of `ℂ w ⊕ 𝔢 ⊕ V ⊕ W`.
  have w'_eq : w' = (-2 : ℂ) • ofReal ∘ re ∘ p.μ := by
    ext <;> norm_num [w', Point.μ, ← mul_assoc]
  have grading_eq : p.deligneGrading = w' - ⁅w', p.μ⁆ := by
    rw [p.μ_eq_expAd]
    ext1 <;> simp [w', mulVec_neg, smul_mulVec, neg_mulVec]
    module
  -- `U_ℂ` is defined over `ℝ`, so it contains `Re μ`.
  have re_mem : ofReal ∘ re ∘ p.μ ∈ U.complexSpan :=
    Submodule.ofReal_mem_piBaseChange_iff.2 (Submodule.re_comp_mem_realSpan hp.2)
  have w'_mem : w' ∈ U.complexSpan := w'_eq ▸ Submodule.smul_mem _ (-2) re_mem
  rw [grading_eq]
  exact sub_mem w'_mem (isSubalgebra_complexSpan _ w'_mem _ hp.2)

/-- **The equations of a special subdomain.** A point `p = (y, v, s)` lies in the special subdomain
of `U` if and only if it lies in the domain, `y` lies in the real span of the pure part of `U`, and
the translate `p.deligneGrading` of `w` by `(v, s)` lies in `U_ℂ`. -/
theorem mem_specialSubdomain_iff :
    p ∈ specialSubdomain U ↔
      p ∈ M.domain ∧ p.y ∈ (purePart U).realSpan ∧ p.deligneGrading ∈ U.complexSpan := by
  -- The cocharacter `μ` is the translate of `-w / 2 - i y` by `(v, s)`.
  have μ_mem_iff (mem : p.deligneGrading ∈ U.complexSpan) :
      p.μ ∈ U.complexSpan ↔ p.y ∈ (purePart U).realSpan := by
    rw [p.μ_eq_expAd, expAd_mem_complexSpan_iff mem]
    simp [Submodule.smul_mem_iff, Submodule.ofReal_mem_piBaseChange_iff]
  refine ⟨fun hp => ?_, fun ⟨hp, y_mem, mem⟩ => ⟨hp, (μ_mem_iff mem).2 y_mem⟩⟩
  have mem := deligneGrading_mem_complexSpan hp
  exact ⟨hp.1, (μ_mem_iff mem).1 hp.2, mem⟩

/-- If `(y, v, s)` lies in the special subdomain of `U`, then `y` lies in the real span of the pure
part. -/
theorem y_mem_realSpan_purePart (hp : p ∈ specialSubdomain U) : p.y ∈ (purePart U).realSpan :=
  (mem_specialSubdomain_iff.1 hp).2.1

/-- In a fibre that meets the special subdomain of `U`, a point lies in the subdomain as soon as
its Deligne grading lies in `U_ℂ`. -/
theorem mem_specialSubdomain_of_deligneGrading_mem (hp : p ∈ specialSubdomain U) {v s}
    (mem : (Point.mk p.y v s).deligneGrading ∈ U.complexSpan) : .mk p.y v s ∈ specialSubdomain U :=
  mem_specialSubdomain_iff.2 ⟨hp.1, (y_mem_realSpan_purePart hp :), mem⟩

/-- If `(y, v, s)` normalises `U`, then `y` lies in the real span of the pure part of the normaliser
of `U`. -/
theorem IsNormalizedBy.y_mem_realSpan (hU : IsNormalizedBy U p) :
    p.y ∈ (purePart U.normalizer).realSpan :=
  y_mem_realSpan_purePart (isNormalizedBy_iff_mem_specialSubdomain_normalizer.1 hU)

/-- If `p = (y, v, s)` normalises `U`, then the pure part of `U` is a subalgebra of `𝔢` normalised
by `y`, as the pure part of the normaliser of `U` normalises it. -/
theorem IsNormalizedBy.purePart (hU : IsNormalizedBy U p) :
    M.pure.IsNormalisedSubalgebra (purePart U) p.y :=
  ⟨hU.mem, isSubalgebra_purePart, fun _ => M.pure.lie_mem_of_mem_piBaseChange
    (lie_mem_purePart fun _ ha _ => U.ideal_in_normalizer ha) hU.y_mem_realSpan⟩

/-- If `p = (y, v, s)` normalises `U`, then the real span of the abelian part of `U` is a complex
subspace of `V_ℝ`, for the complex structure defined by `y`. -/
theorem IsNormalizedBy.isAbelianSubspace_abelianPart (hU : IsNormalizedBy U p) :
    M.IsAbelianSubspace p.y (abelianPart U) := by
  refine ⟨hU.mem, fun v hv => ?_⟩
  -- The pure part of the normaliser of `U` preserves the abelian part of `U`, and the bilinear map
  -- `(x, v) ↦ ρ(x) v` passes to real spans.
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (toLin'.toLinearMap ∘ₗ M.rep ℝ) ?_
    p.y v hU.y_mem_realSpan hv
  rintro _ ⟨x, hx, rfl⟩ _ ⟨b, hb, rfl⟩
  exact Submodule.subset_span ⟨_, rep_mulVec_mem_abelianPart le_rfl x hx b hb,
    funext fun i => by simp [← M.map_rep, ← RingHom.map_mulVec]⟩

/-! ### Subalgebras whose special subdomain has a point -/

variable (hp : p ∈ specialSubdomain U)
include hp

/-- A rational subalgebra whose special subdomain has a point contains a vector `(1, 0, v, s)`, that
is, a conjugate of `w` by a rational translation. -/
theorem exists_conj_weight_mem : ∃ v s, LieAlg.mk 1 0 v s ∈ U := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero' ℂ)
  exact ⟨_, _, by simpa [hφ] using
    Submodule.mem_piBaseChange_iff_forall_comp_mem.1 (deligneGrading_mem_complexSpan hp) φ⟩

/-- If `p` and its translate by `l ∈ V_ℝ`, `m ∈ W_ℂ` lie in the special subdomain of `U`, then the
element `(l, m)` of `V_ℂ ⊕ W_ℂ ⊆ P_ℂ` lies in `U_ℂ`. -/
theorem mk_mem_complexSpan_of_translate_mem {l m} (moved : p.translate l m ∈ specialSubdomain U) :
    LieAlg.mk (M := M) 0 0 (ofReal ∘ l) m ∈ U.complexSpan := by
  -- The two Deligne gradings differ by `d = (l, 2 m + ψ(l, p.v))`, and `ad p.deligneGrading`
  -- separates the components of `d`.
  let d := p.deligneGrading - (p.translate l m).deligneGrading
  have grading := deligneGrading_mem_complexSpan hp
  have mem : d ∈ U.complexSpan := sub_mem grading (deligneGrading_mem_complexSpan moved)
  have eq : .mk 0 0 (ofReal ∘ l) m = (3 / 2 : ℂ) • d - (1 / 2 : ℂ) • ⁅p.deligneGrading, d⁆ := by
    ext1 <;> simp [d, Point.translate, ofReal_comp_pairing, M.pairing_swap _ (ofReal ∘ l)] <;>
      module
  rw [eq]
  exact sub_mem (Submodule.smul_mem _ _ mem)
    (Submodule.smul_mem _ _ (isSubalgebra_complexSpan _ grading _ mem))

end PolarizedMixedDatum
