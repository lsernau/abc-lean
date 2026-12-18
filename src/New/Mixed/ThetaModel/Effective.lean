import New.Mixed.ThetaModel.CentralQuotient
import Lib.Optimal.PilaZannier.LargeOrbits
import Lib.Optimal.Complexity.Small
import New.Mixed.ThetaModel.Uniformized
import Lib.MixedDomain.Model.Product
import New.Mixed.ThetaModel.Torsion
import New.Shimura.ZilberPink.Counting.TameOnSiegelSet
import New.Shimura.CanonicalTower.Theta

/-!
# Effective equations of special subvarieties in a theta model

The height and counting arguments of `New.Mixed`, for step 16 (*Large orbits*) of the overview, need
bounds for the equations of a mixed Shimura variety and of its special subvarieties; this file, the
main one of its folder, proves them. A theta tower `𝒯` embeds the variety in projective space over a
number field `ℚ(ζ)`, off a *boundary* cut out by monomials. One number bounds all its constants
(`ConstantsLE`); the first part shows this for towers over an effective pure tower, for products and
for the target of central quotients. A special subvariety `S` has *complexity* at most `N` if
integer vectors with entries at most `N` span its Lie algebra. *Small* means polynomial in `N`: if
the term `σ s` of a sequence (`GrowthScale`) bounds the constants, and one step of it absorbs the
row `ack 9` of Ackermann's function (`Absorbs`), the equations have degree and logarithmic height at
most `(N + 2) ^ σ (s + 1)`.

Main result (`mem_cone_conjugates_of_eval_eq_zero`): a point `w` off the boundary lies on a
conjugate of `S` over `ℚ(ζ)` if it satisfies the small equations over `ℤ[ζ]` of the union of these
conjugates. They are special of small complexity, so few and of small degree. If `w` is on none, a
complex form `F` of small degree vanishes on them but not at `w`. Restrict to their points of small
height, a Galois stable set. The linear relations among monomials on it are defined over `ℚ(ζ)`, and
of small height by Cramer's rule; so `F` is a combination of small forms over `ℤ[ζ]` that vanish at
these points. Such forms vanish on the conjugates (`Torsion`), hence at `w`. The corollaries have
two shapes.
* Coefficients in `ℤ[C]` for constants `C ∋ ζ` (`smallPolysOver`): the cones are Boolean
  combinations of zero sets (`isConstructibleOfSize_cone_conjugates`, `isConstructibleOfSize_cone`).
* Algebraic coefficients of bounded degree and height (`AlgebraicSizeLE g`): the
  variety (`sizeLE_model`, `hasEquationsOfSize`) and `S` in it (`hasEquationsOfSize_special`).
-/

open Matrix MvPolynomial HermitianDatum Set Size
open scoped Pointwise

namespace PolarizedMixedDatum.ThetaTower

variable {n n' : ℕ} {α α' β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M : PolarizedMixedDatum n α β}
  {M' : PolarizedMixedDatum n' α' β'} {𝒯 : M.ThetaTower} {𝒯' : M'.ThetaTower} {σ : GrowthScale}
      {s : ℕ}

/-! ### Bounded towers: criterion, products and central quotients -/

variable (𝒯) in
/-- The theta tower `𝒯♯` of the auxiliary mixed Shimura variety `M♯` of `CentralQuotient`, used to
divide `M` by subtori. Here `M` is a torus torsor, with cocharacter space `W = ℚ^β`, over an abelian
scheme `A` over a pure Shimura variety. The datum `M♯` is the Heisenberg datum over `M` with index
set `M.Index`, a torus torsor over a power of `A`, and `𝒯♯` has the pure tower of `𝒯` and the theta
functions of that power (`ThetaTower.heisenberg`). Every rational subspace `L` of `W` is the kernel
of some morphism `M → M♯`, so one bounded model serves for all quotients of `M` by such `L`. -/
noncomputable def centralQuotientTower : M.centralQuotientTarget.ThetaTower := 𝒯.heisenberg _

/-- **A theta embedding over an effective model of the pure Shimura variety is bounded.** Let `σ` be
a fast growing sequence with `σ t ≤ σ.dim (t + 1)` for all `t` (`hσ`). Let `σ s` bound the ranks,
structure constants and base point of `M`, and the equations and height constants of the pure model
(`IsEffective`). Then `σ (s + 100)` bounds these, the number of coordinates of `𝒯` and the constant
of a Siegel set that meets all orbits (`ConstantsLE`). The last of these accounts for the `100`. -/
theorem constantsLE_of_isEffective (hσ : σ.Absorbs id) (datum : M.SizeLE (σ s))
    (pure : 𝒯.pureTower.IsEffective (σ s)) : 𝒯.ConstantsLE (σ (s + 100)) where
  pure := pure.mono (σ.mono le_self_add)
  siegelSetCovers := pure.siegelSetCovers hσ
  datum := datum.mono (σ.mono le_self_add)
  card_le := by
    -- The index of a coordinate is a kind, a theta characteristic and the index of a pure one.
    have genus_le : Fintype.card α ≤ σ.dim (s + 1) := hσ.le_dim_succ_of_le_size datum.genus_le
    exact (Fintype.card_prod ..).trans_le (by small [datum.card_β, pure.card_le])

/-- A bound for the constants of the tower, which include the number of coordinates, bounds the
dimension of the special closure of each point of the domain. -/
theorem ConstantsLE.specialDim_le {b p} (h : 𝒯.ConstantsLE b) (hp : p ∈ M.domain) :
    specialDim p ≤ b :=
  have hull := 𝒯.specialStructure.isSubvariety _ (𝒯.specialStructure.special_hull hp)
  𝒯.dim_hull hp ▸ hull.dim_lt_card.le.trans h.card_le

variable (𝒯) in
/-- The points whose images in the model are conjugate, over the field `ℚ(ζ)` of the model, to the
image of a point of `S`. For a subvariety `S` this is the union of its Galois conjugates. -/
def conjugates (S : Set M.Point) : Set M.Point :=
  {x | ∃ τ, τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ ∧ x ∈ 𝒯.model.conjugate τ S}

theorem conjugates_subset_domain {S} : 𝒯.conjugates S ⊆ M.domain :=
  fun _ ⟨_, _, _, _, conjugate⟩ => conjugate.right_mem

theorem mem_conjugates {S p} (hp : p ∈ S) (mem : p ∈ M.domain) : p ∈ 𝒯.conjugates S :=
  ⟨.refl ℂ, rfl, p, hp, mem, mem, .rfl⟩

theorem mem_conjugates_of_isConjugate {S p x} (hp : p ∈ 𝒯.conjugates S) {τ : ℂ ≃+* ℂ}
    (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ) (hx : 𝒯.model.IsConjugate τ p x) : x ∈ 𝒯.conjugates S :=
  have ⟨τ', fix', z, hz, to_p⟩ := hp
  ⟨τ'.trans τ, by simp [fix, fix'], z, hz, to_p.trans hx⟩

/-- A point of the domain whose image lies in the cone over the union of the conjugates lies in this
union. -/
theorem mem_conjugates_of_mem_cone {S p} (hp : p ∈ M.domain)
    (mem : 𝒯.θ p ∈ 𝒯.model.cone (𝒯.conjugates S)) : p ∈ 𝒯.conjugates S :=
  have ⟨_, hq, same⟩ := mem
  mem_conjugates_of_isConjugate hq (τ := .refl ℂ) rfl ⟨conjugates_subset_domain hq, hp, same⟩

/-- The cone over a conjugate lies in the cone over the union of the conjugates. -/
theorem cone_conjugate_subset {S} {τ : ℂ ≃+* ℂ} (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ) :
    𝒯.model.cone (𝒯.model.conjugate τ S) ⊆ 𝒯.model.cone (𝒯.conjugates S) :=
  coneOver_mono fun _ hp => ⟨τ, fix, hp⟩

/-- A polynomial vanishes on the union of the conjugates if it vanishes on each of them. -/
theorem mem_ideal_conjugates {S F} (zero : ∀ τ : ℂ ≃+* ℂ, τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ →
    F ∈ 𝒯.model.ideal (𝒯.model.conjugate τ S)) : F ∈ 𝒯.model.ideal (𝒯.conjugates S) :=
  fun v ⟨p, ⟨τ, fix, hp⟩, above⟩ => zero τ fix v ⟨p, hp, above⟩

/-- The domain is its own union of conjugates. -/
theorem conjugates_domain : 𝒯.conjugates M.domain = M.domain :=
  conjugates_subset_domain.antisymm fun _ hp => mem_conjugates hp hp

namespace ConstantsLE

variable (hσ : σ.Absorbs (ack 9)) (h : 𝒯.ConstantsLE (σ s))
include h hσ

/-- If `σ` absorbs `ack 9`, the product of two towers bounded by `σ s` is bounded by `σ (s + 1)`. -/
theorem prod (h' : 𝒯'.ConstantsLE (σ s)) : (𝒯.prod 𝒯').ConstantsLE (σ (s + 1)) := by
  -- In a slower scale `τ` the pure product is effective, and the data add up.
  obtain ⟨τ, t, hτ, le, top⟩ := hσ.exists_between s
  replace h := h.mono le
  replace h' := h'.mono le
  have pure : (𝒯.prod 𝒯').pureTower.IsEffective (τ (t + 100)) := h.pure.prod hτ.id_of_ack h'.pure
  have datum : (M.prod M').SizeLE (τ (t + 100)) := (h.datum.prod h'.datum).mono (by small)
  exact (constantsLE_of_isEffective hτ.id_of_ack datum pure).mono ((τ.mono (by omega)).trans top)

/-- The tower `𝒯♯` (`centralQuotientTower`) for the quotients by subspaces of `W` is bounded by
`σ (s + 1)`, if `𝒯` is bounded by `σ s` and `σ` absorbs `ack 9`. -/
theorem centralQuotientTarget : 𝒯.centralQuotientTower.ConstantsLE (σ (s + 1)) := by
  -- It has the pure tower of `𝒯`, and its datum is small in a slower scale `τ`, whose levels
  -- up to `t + 110` lie below `σ (s + 1)` (`top`).
  obtain ⟨τ, t, hτ, le, top⟩ := hσ.exists_between s
  replace h := h.mono le
  -- The index set lists the coordinates of the Lie algebra, so the ranks bound its size.
  have index_le : Fintype.card M.Index ≤ τ (t + 5) := by
    small [h.datum.pure.dim_le, h.datum.card_α, h.datum.card_β]
  have datum : M.centralQuotientTarget.SizeLE (τ (t + 10)) :=
    (h.datum.mono (by small)).heisenberg (s := t + 5) index_le
  -- The criterion costs `100` further levels.
  have budget : τ (t + 10 + 100) ≤ σ (s + 1) := (τ.mono (by omega)).trans top
  exact (constantsLE_of_isEffective hτ.id_of_ack datum (h.pure.mono (by small))).mono budget

/-! ### Equations

Unless they are omitted, two hypotheses stand: `σ s` bounds the constants of `𝒯` (`h`), and applying
row 9 of the Ackermann function costs one step of `σ` (`hσ`). Then a slower *inner* scale fits
`10 ^ 19` of its steps into one step of `σ` (`Absorbs.exists_between`). -/

variable {S : Set M.Point} {N : ℕ}

omit hσ h in
/-- **Conjugates of small special subvarieties.** Let `σ.dim s`, the bound of the scale for
exponents, bound the constants of the theta tower, and let the automorphism `τ` of `ℂ` fix its field
of definition `ℚ(ζ)`. If `S` is special of complexity at most `σ s` (integer vectors of that size
span its Lie algebra), its conjugate under `τ` is special of complexity at most `σ (s + 300)`. -/
theorem isSpecialOfComplexityLE_conjugate (bounded : 𝒯.ConstantsLE (σ.dim s)) {τ : ℂ ≃+* ℂ}
    (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ)
    (hS : IsSpecialOfComplexityLE 𝒯.Γ S (σ s)) :
    IsSpecialOfComplexityLE 𝒯.Γ (𝒯.model.conjugate τ S) (σ (s + 300)) := by
  -- The conjugate of `S` is special of the same dimension, and is the hull of one of its points
  -- `x`, a conjugate of some `p ∈ S`.
  let G := 𝒯.specialStructure
  obtain ⟨special, same_dim⟩ := isSpecial_conjugate fix hS.isSpecial
  obtain ⟨x, ⟨p, hp, hx⟩, closure : 𝒯.model.conjugate τ S = G.hull x⟩ := G.exists_eq_hull special
  obtain ⟨b, hb, reduced⟩ :=
    (bounded.mono (σ.dim_le_size s)).exists_smul_mem_reducedSet hx.right_mem
  have moved : 𝒯.model.IsConjugate τ p (b • x) := hx.trans (isConjugate_smul hb hx.right_mem)
  -- The reduced translate `b • x` lies on a small special set of no larger dimension. This set
  -- contains `x`, so it is the hull.
  obtain ⟨U, small, mem : b • x ∈ specialSubdomain U,
    dim_le : sliceDim U ≤ 𝒯.model.dim S⟩ :=
    exists_spanSizeLE_of_isConjugate fix moved bounded.datum hS hp reduced
  rw [← 𝒯.dim_smul_specialSubdomain mem, ← same_dim, closure] at dim_le
  have eq : Zariski.orbit 𝒯.Γ (specialSubdomain U) = G.hull x :=
    G.eq_hull_of_dim_le ⟨U, ⟨_, mem⟩, rfl⟩ (Zariski.mem_orbit_of_smul_mem hb mem) dim_le
  exact ⟨U, ⟨_, mem⟩, small, closure.trans eq.symm⟩

/-- **The union of the Galois conjugates of a special subvariety is cut out by small equations over
`ℤ[ζ]`**, off the boundary (the common zeros of the monomials `∏ j ∈ B, x j`). Let `σ s` bound the
constants of the theta tower, and let `S` be special of complexity at most `N`. Let `w` be a vector
off the boundary at which all polynomials over `ℤ[ζ]` of degree and logarithmic height at most
`(N + 2) ^ σ (s + 1)` (`smallPolysOver`) vanish that vanish on the conjugates of `S` over `ℚ(ζ)`.
Then `w` is a coordinate vector of a point of one of them. -/
theorem mem_cone_conjugates_of_eval_eq_zero (hS : IsSpecialOfComplexityLE 𝒯.Γ S N) {w}
    (off : IsOffZeroLocus 𝒯.boundary w)
    (equations : ∀ G ∈ 𝒯.model.ideal (𝒯.conjugates S),
      G ∈ smallPolysOver ((N + 2) ^ σ (s + 1)) {𝒯.pureTower.ζ} _ → eval w G = 0) :
    w ∈ 𝒯.model.cone (𝒯.conjugates S) := by
  -- Sizes are taken in the scale `π` of the powers of `N + 2`, with exponents in an inner scale
  -- `υ`. From the step `t` on, conjugates cost `300` steps, the separating form `726`, the points
  -- of small height `1000` and descent to `ℤ[ζ]` `80`.
  obtain ⟨υ, t, hυ, le, top⟩ := hσ.exists_between s
  let P := 𝒯.model
  let π := υ.exp (N + 2)
  have hπ : π.DimAbsorbs (2 ^ ·) := (hυ.dimAbsorbs_pow N).two_pow_of_ack
  have size_le : π (t + 2106) ≤ (N + 2) ^ σ (s + 1) :=
    Nat.pow_le_pow_right (by omega) ((υ.mono (by omega)).trans top)
  have small : 𝒯.ConstantsLE (π.dim t) := h.mono le
  replace hS : IsSpecialOfComplexityLE 𝒯.Γ S (π t) := hS.mono (υ.le_pow t _)
  -- A form `F` of small degree separates `w` from the small special sets whose cones miss it. If
  -- the claim fails, the conjugates of `S` are among them.
  obtain ⟨k, hk : k ≤ π (t + 1026), F, hF, ne : eval w F ≠ 0, separates : ∀ T,
      IsSpecialOfComplexityLE 𝒯.Γ T (π (t + 300)) → w ∉ P.cone T → F ∈ P.ideal T⟩ :=
    (small.mono (by small)).exists_isHomogeneous_separating (s := t + 300) hπ off
  by_contra notMem
  have simple {τ} (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ) :
      IsSpecialOfComplexityLE 𝒯.Γ (P.conjugate τ S) (π (t + 300)) :=
    small.isSpecialOfComplexityLE_conjugate fix hS
  have vanish : F ∈ P.ideal (𝒯.conjugates S) := mem_ideal_conjugates fun τ fix =>
    separates _ (simple fix) fun mem => notMem (cone_conjugate_subset fix mem)
  -- So `F` vanishes on the stable set `W` of the algebraic vectors of small height over the
  -- conjugates.
  let W := {v ∈ P.cone (𝒯.conjugates S) |
    ∀ i, IsAlgebraic ℚ (v i) ∧ NumberField.absLogHeight₁ (v i) ≤ π (t + 2026)}
  have stable (τ : ℂ ≃+* ℂ) (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ) : ∀ v ∈ W, τ ∘ v ∈ W := by
    rintro v ⟨⟨p, hp, above⟩, low⟩
    obtain ⟨q, hq⟩ := exists_isConjugate fix (conjugates_subset_domain hp)
    refine ⟨⟨q, mem_conjugates_of_isConjugate hp fix hq, hq.proportional_comp above⟩, fun i => ?_⟩
    exact ⟨(low i).1.algHom τ.toRingHom.toRatAlgHom, by simpa using (low i).2⟩
  -- By descent `F` is a combination of small forms over `ℤ[ζ]` that vanish on `W`. One of them,
  -- `G`, is not zero at `w`.
  have hζ : 𝒯.pureTower.ζ ∈ smallPolyRoots (π (t + 2026)) ∅ :=
    smallPolyRoots_mono (by small) subset_rfl small.pure.ζ_mem_smallPolyRoots
  have spanned : F ∈ Submodule.span ℂ {G ∈ smallPolysOver (π (t + 2106)) {𝒯.pureTower.ζ} P.κ |
      G.support ⊆ F.support ∧ G ∈ vanishingIdeal ℂ W} :=
    mem_span_of_stable hζ (by small [small.card_le]) (fun _ => And.right) stable
      (hF.totalDegree_le.trans (by small)) fun v hv => vanish v hv.1
  obtain ⟨G, ⟨G_small, support, zero⟩, G_ne⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span spanned (aeval w).toLinearMap ne
  -- But `G` vanishes on each conjugate, hence at `w`.
  have on_conjugates : G ∈ P.ideal (𝒯.conjugates S) := mem_ideal_conjugates fun τ fix =>
    (small.mono (by small)).mem_ideal_of_absLogHeight₁_le hπ ((simple fix).mono (by small))
      (hF.of_support_subset support) hk fun v hv low => zero v ⟨cone_conjugate_subset fix hv, low⟩
  exact G_ne (equations G on_conjugates (smallPolysOver_mono size_le subset_rfl G_small))

/-- Let `S` be special of complexity at most `N`. Whether a vector lies in the cone over the
conjugates of `S` over `ℚ(ζ)` depends only on which polynomials of degree and logarithmic height at
most `(N + 2) ^ σ (s + 1)` over a set of constants `C ∋ ζ` vanish at it. -/
theorem isConstructibleOfSize_cone_conjugates (hS : IsSpecialOfComplexityLE 𝒯.Γ S N) {C}
    (ζ_mem : 𝒯.pureTower.ζ ∈ C) :
    IsConstructibleOfSize ((N + 2) ^ σ (s + 1)) C (𝒯.model.cone (𝒯.conjugates S)) := by
  -- Let `y` have the equations of a vector `x` of the cone. It has the same zero coordinates, so it
  -- is off the boundary too.
  intro x y alike hx
  have same (j) : x j = 0 ↔ y j = 0 := alike.eq_zero_iff (σ := σ.exp (N + 2)) (.inr ⟨j, rfl⟩)
  have off : IsOffZeroLocus 𝒯.boundary y := 𝒯.isBoundary.isOffZeroLocus_of_forall
    (coneOver_mono conjugates_subset_domain hx) fun j => (same j).not.1
  exact h.mem_cone_conjugates_of_eval_eq_zero hσ hS off fun G mem small =>
    (sameSmallRelations_graph_id_union_pairs_iff.1 alike G
      (smallPolysOver_mono le_rfl (singleton_subset_iff.2 ζ_mem) small)).1 (mem x hx)

/-- Whether a vector lies on the cone over the model depends only on which polynomials of size
`3 ^ σ (s + 1)` over a set of constants `C ∋ ζ` vanish at it: the domain is special of complexity
one. -/
theorem isConstructibleOfSize_cone {C} (ζ_mem : 𝒯.pureTower.ζ ∈ C) :
    IsConstructibleOfSize (3 ^ σ (s + 1)) C (𝒯.model.cone M.domain) :=
  𝒯.conjugates_domain ▸ h.isConstructibleOfSize_cone_conjugates hσ (N := 1)
    (mod_cast isSpecialOfComplexityLE_domain) ζ_mem

/-- Let `S` be special of complexity at most `σ s`. A vector off the boundary lies over a conjugate
of `S` over `ℚ(ζ)` if it satisfies the equations of their union of degree at most `σ (s + 24)` whose
coefficients are roots of nonzero integer polynomials of that size. -/
theorem mem_cone_conjugates_of_equations (hS : IsSpecialOfComplexityLE 𝒯.Γ S (σ s)) {w}
    (off : IsOffZeroLocus 𝒯.boundary w)
    (equations : ∀ G ∈ 𝒯.model.equations (smallPolyRoots (σ (s + 24)) ∅) (σ (s + 24))
      (𝒯.conjugates S), eval w G = 0) :
    w ∈ 𝒯.model.cone (𝒯.conjugates S) := by
  -- It suffices that the small equations `G` over `ℤ[ζ]` are among the given ones.
  refine h.mem_cone_conjugates_of_eval_eq_zero hσ hS off fun G mem small => equations G ⟨mem, ?_⟩
  -- Both `G` and the root `ζ` have size at most `σ (s + 4)`.
  have absorbs := hσ.id_of_ack
  have size_le : (σ s + 2) ^ σ (s + 1) ≤ σ (s + 4) := by small
  have ζ_mem : {𝒯.pureTower.ζ} ⊆ smallPolyRoots (σ (s + 4)) ∅ :=
    singleton_subset_iff.2 (mem_smallPolyRoots_of_le h.pure.ζ_mem_smallPolyRoots le_self_add)
  replace small : G ∈ smallPolysOver (σ (s + 4)) (smallPolyRoots (σ (s + 4)) ∅) _ :=
    smallPolysOver_mono size_le ζ_mem small
  -- Twenty more levels make the coefficients of `G` small roots themselves.
  exact algebraicSizeLE_of_mem_smallPolysOver absorbs small

/-- **The theta embedding has bounded equations.** Let the term `σ s` of a fast growing sequence
bound the constants of the tower. Then the embedding has at most `σ (s + 24)` coordinates, and the
cone over its image is locally closed, given by equations and inequations of degree at most
`σ (s + 24)` whose coefficients are algebraic numbers of degree and logarithmic height about as
large. -/
theorem sizeLE_model : 𝒯.model.SizeLE (σ (s + 24)) := by
  -- Let `y` satisfy the small equations and be nonzero where a vector `x` of the cone is. It is off
  -- the boundary, so lies over the domain, which is special of complexity one and equal to its
  -- conjugates.
  refine QuasiProjectiveModel.sizeLE_of_forall_ne_zero (h.card_le.trans (by small))
    fun x hx y ne zero => ?_
  have off : IsOffZeroLocus 𝒯.boundary y := 𝒯.isBoundary.isOffZeroLocus_of_forall hx ne
  have simple : IsSpecialOfComplexityLE 𝒯.Γ M.domain (σ s) :=
    isSpecialOfComplexityLE_domain.mono (σ.one_le _)
  have mem_cone := h.mem_cone_conjugates_of_equations hσ simple off
  rw [conjugates_domain] at mem_cone
  exact mem_cone zero

/-- Let `σ s` bound the constants of the tower. Then `g = σ (s + 26)` bounds the number of
coordinates `θ` and the size of an integer equation for `ζ`, and the cone over the image is
constructible by polynomials of size `g` (`HasEquationsOfSize`). This is `sizeLE_model`, at the cost
of two more steps, for `uniformizedModel`: the domain with the action of `Γ` and the same `θ`, the
form to which the height inequalities apply. -/
theorem hasEquationsOfSize : 𝒯.uniformizedModel.HasEquationsOfSize (σ (s + 26)) where
  card_le := by small [h.card_le]
  ζ_mem_smallPolyRoots := mem_smallPolyRoots_of_le h.pure.ζ_mem_smallPolyRoots le_self_add
  isSmallConstructible := by
    -- The coordinates are the same, on the domain as a type. The cone of a model of bounded size is
    -- constructible.
    have cone_eq : coneOver 𝒯.uniformizedModel.θ Set.univ = 𝒯.model.cone M.domain := by
      ext
      simp [coneOver]
    exact cone_eq ▸ (h.sizeLE_model hσ).isSmallConstructible

/-- **Special subvarieties have bounded equations.** A special subvariety of complexity at most
`σ s` (a bound for the entries of integral generators of its subalgebra) is cut out in the model by
polynomials of degree at most `σ (s + 253)` whose coefficients are roots of integer polynomials of
that size. -/
theorem hasEquationsOfSize_special (hS : IsSpecialOfComplexityLE 𝒯.Γ S (σ s)) :
    𝒯.model.HasEquationsOfSize (σ (s + 253)) S := by
  -- We show that `S` is a component of the union `V` of its conjugates, which has small equations.
  -- Then `S` has small equations too.
  let P := 𝒯.model
  let G := 𝒯.specialStructure
  let V := 𝒯.conjugates S
  have cut : P.HasEquationsOfSize (σ (s + 24)) V :=
    P.isCutOut_of_forall_eval_eq_zero_imp_mem conjugates_subset_domain fun p hp zero =>
      mem_conjugates_of_mem_cone hp
        (h.mem_cone_conjugates_of_equations hσ hS (𝒯.isBoundary.isOffZeroLocus p hp) zero)
  have subvariety : P.IsSubvariety S := G.isSubvariety S hS.isSpecial
  -- A subvariety `W` of `V` lies in the hull of one of its points `p`, so in a conjugate of `S`.
  have dim_le (W) (hW : P.IsSubvariety W) (hWV : W ⊆ V) : P.dim W ≤ P.dim S := by
    obtain ⟨p, hp, ⟨-, generic : W ⊆ G.hull p⟩, -⟩ := G.exists_isSpecialClosure_hull hW
    obtain ⟨τ, fix, mem : p ∈ P.conjugate τ S⟩ := hWV hp
    obtain ⟨special, same_dim⟩ := isSpecial_conjugate fix hS.isSpecial
    exact (P.isNoetherian.dim_mono (generic.trans (G.hull_subset special mem))).trans_eq same_dim
  have component : P.IsComponent S V :=
    ⟨⟨subvariety, fun _ hp => mem_conjugates hp (subvariety.isClosed.subset hp)⟩,
      fun W ⟨hW, hWV⟩ le => (P.isNoetherian.eq_of_dim_le subvariety hW le (dim_le W hW hWV)).ge⟩
  -- A component of a set with small equations is itself cut out by small equations.
  exact cut.of_isComponent (h.sizeLE_model hσ) hσ.id_of_ack component

end ConstantsLE

end PolarizedMixedDatum.ThetaTower
