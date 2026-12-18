import Lib.MixedDomain.Monodromy.NormalFunction
import Lib.MixedDomain.Model.Degree
import Lib.Hermitian.SliceConjugation.Stable
import Lib.Optimal.Projective.Locus

/-!
# The quasi-projective model of a mixed Shimura variety

This file shows that theta coordinates make a connected mixed Shimura variety `Γ \ X`
quasi-projective, and describes how automorphisms of `ℂ` act on its points. The mixed domain `X` has
points `(y, v, s)`, with `y` in a hermitian domain, `v ∈ V_ℝ` and `s ∈ W_ℂ`. A theta tower `𝒯` gives
`Γ` and homogeneous coordinates `θ`: products of a theta function of level four, a character of
`W_ℂ` and a coordinate of a model of the pure Shimura variety. A slice is a weakly special subdomain
of `X`.

The image of `θ` is locally closed (`ThetaTower.model`), and that of a nonempty special subdomain is
a subvariety of the same dimension (`isSubvariety_and_dim_smul_specialSubdomain`): the Zariski
closure has no larger dimension, and `θ` is semiproper off the boundary. Both facts hold for every
linear system on a slice that refines `θ`, so its image is closed off the boundary too
(`IsLinearSystem.mem_coneOver_of_mem_zeroLocus`).
Let an automorphism of
`ℂ` take `y` to `y'`, with a marking that carries `B` onto a subspace `B'` that defines an abelian
subvariety and has its brackets in `L`. Then it maps the coset `B_ℝ × L_ℂ` over `y` into
`B'_ℝ × L_ℂ` over `y'` (`exists_isConjugate_mem_coset`), as torsion points are Zariski dense there.
Heights of points (`Lib.MixedDomain.Model.Height`) refer to this model.

Reference: Pink, *A combination of the conjectures of Mordell–Lang and André–Oort*, 2005, Facts
2.3(e) (from Pink 1990, 9.24); Milne, *Canonical models of (mixed) Shimura varieties*, 1990, VI,
Theorem 1.6; for the coordinates, Mumford 1966.
-/

open Matrix MvPolynomial Set Topology Module
open scoped Pointwise

noncomputable section

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {p q : M.Point} {τ : ℂ ≃+* ℂ}
  {U : LieSubalgebra ℚ (M.LieAlg ℚ)}

/-! ### The Zariski closure of a slice -/

variable (𝒯) in
/-- On each slice the coordinates of the model are a linear system of some size. -/
theorem exists_isLinearSystem_θ (U p) : ∃ b, 𝒯.IsLinearSystem (slice U p) b 𝒯.θ := by
  obtain ⟨b, growth⟩ := 𝒯.pureTower.exists_mem_growthLE
  exact ⟨_, isLinearSystem_θ growth⟩

namespace IsLinearSystem

variable (hU : IsNormalizedBy U p) {ι : Type} {z : M.Point → ι → ℂ} {b : ℕ}
  (hz : 𝒯.IsLinearSystem (slice U p) b z)
include hU hz

/-- At some level `s` of a scale `σ` the slice is small, and `σ s` bounds a given number `r` and
the size of the linear system. -/
theorem exists_isSmallSlice (r : ℝ) : ∃ σ s, 𝒯.IsSmallSlice U p σ s ∧ r ≤ σ s ∧
    𝒯.IsLinearSystem (slice U p) (σ s) z := by
  let σ : GrowthScale := .slowest
  obtain ⟨s, small, r_le, b_le⟩ := ((𝒯.eventually_isSmallSlice hU σ).and
    ((σ.eventually_le r).and (σ.eventually_le b))).exists
  exact ⟨σ, s, small, r_le, hz.mono (Nat.cast_le.1 b_le)⟩

/-- The cone of a linear system over a slice of dimension `d` is the image of a connected open set
of dimension `d + 1` under an analytic immersion. -/
theorem isImmersed_cone [Fintype ι] : (coneOver z (slice U p)).IsImmersed (sliceDim U + 1) := by
  -- Some members `z ∘ j` are a nonzero multiple of the immersion `θ`.
  obtain ⟨c⟩ := hU.nonempty_sliceChart
  have immersion (v) (hv : v ∈ c.target) : IsProjectiveImmersionAt (z ∘ c.point) v := by
    obtain ⟨j, ne, multiple⟩ := hz.refines _ (c.point_mem hv)
    have analytic (i) : AnalyticAt ℂ (fun v => z (c.point v) i) v :=
      c.isHolomorphic_iff.1 (hz.mem_sections i).1 v hv
    have theta : IsProjectiveImmersionAt (𝒯.θ ∘ c.point) v :=
      𝒯.isLocalEmbedding.isProjectiveImmersionAt c slice_subset_domain hv
    exact theta.of_refines (.pi analytic) j ne <|
      Filter.eventually_of_mem (c.isOpen_target.mem_nhds hv) fun _ hw => multiple _ (c.point_mem hw)
  exact c.isImmersed_coneOver (self_mem_slice hU.mem) immersion

/-- On a slice of dimension `e`, any `e + 2` linear forms in a linear system satisfy an equation. -/
theorem exists_projectsToDegree :
    ∃ k, (vanishingIdeal ℂ (coneOver z (slice U p))).ProjectsToDegree (sliceDim U + 1) k :=
  have ⟨_, _, small, _, system⟩ := hz.exists_isSmallSlice hU 0
  ⟨_, small.projectsToDegree system⟩

variable {j : _ → ι} (refines : ∀ x ∈ slice U p, z x ∘ j ∈ ℂ ∙ 𝒯.θ x) {u : ι → ℂ}
  (off : IsOffZeroLocus 𝒯.boundary (u ∘ j))
include refines off

/-- Let `j` pick members of the linear system `z` that are proportional to the coordinates `θ` of
the model, and let the entries `u ∘ j` of a vector `u` lie off the boundary, the common zero set of
the monomials `∏ c ∈ B, x c` for `B ∈ 𝒯.boundary`. Then near `u` the cone over the values of `z` on
the slice is the cone over a compact part of the slice (`IsSemiproperAt`). -/
theorem isSemiproperAt : IsSemiproperAt z (slice U p) u := by
  -- This holds for `θ` on the whole domain, with a compact set `K`.
  have theta : IsSemiproperAt 𝒯.θ M.domain (u ∘ j) := 𝒯.isBoundary.isSemiproperAt (u ∘ j) off
  have u_ne : u ≠ 0 := fun zero => theta.point_ne_zero (by simp [zero])
  obtain ⟨K, subset, compact, near⟩ := theta.exists_isCompact
  -- In some scale all is small. So finitely many `c ∈ T` represent the `a ∈ Γ` that
  -- move a point of the slice into `K`. Take the points of the slice in the union of the `c⁻¹ K`.
  obtain ⟨r, norm_le⟩ := compact.isBounded.exists_norm_le
  obtain ⟨σ, s, small, r_le, system⟩ := hz.exists_isSmallSlice hU r
  obtain ⟨T, -, -, net⟩ := small.exists_net system
  have union : IsCompact (⋃ c ∈ T, c⁻¹ • K) :=
    T.isCompact_biUnion fun c _ => compact.image c⁻¹.continuous_const_smul
  refine ⟨u_ne, slice U p ∩ ⋃ c ∈ T, c⁻¹ • K, inter_subset_left,
    union.inter_left isClosed_slice, ?_⟩
  -- If `v` is near `u` and a multiple of `z q`, then `q` is equivalent to a point `x` of `K`.
  filter_upwards [(Pi.continuous_precomp j).continuousAt.eventually near] with v in_K q hq line
  obtain ⟨x, mem, above⟩ : 𝒯.θ q ∈ coneOver 𝒯.θ K :=
    in_K q hq.1 (mapsTo_comp_span (refines q hq) line)
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ 𝒯.Γ, x = a • q := (proportional_iff hq.1 (subset mem)).1 above.symm
  obtain ⟨c, hc, g, rfl, keeps, same⟩ : ∃ c ∈ T, ∃ g, a = c * g ∧ g ∈ symmetries (slice U p) z :=
    net a ha q hq ((norm_le _ mem).trans (by small))
  have in_slice : g • q ∈ slice U p := keeps.le (smul_mem_smul_set hq)
  have in_translate : g • q ∈ c⁻¹ • K := ⟨_, mem, by simp [mul_smul]⟩
  exact ⟨g • q, ⟨in_slice, mem_biUnion hc in_translate⟩, (same q hq).symm⟩

/-- In the same situation, if `u` lies in the Zariski closure of the cone over the values of `z`, it
lies in the cone. -/
theorem mem_coneOver_of_mem_zeroLocus [Fintype ι]
    (closure : u ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver z (slice U p)))) :
      u ∈ coneOver z (slice U p) := by
  -- A boundary monomial `h` with `h u ≠ 0` is not zero on the cone, and `z` is semiproper off
  -- `h = 0`.
  obtain ⟨h, ne, interior⟩ := off.exists_eval_ne_zero
  have proper (v) (ne : eval v h ≠ 0) : IsSemiproperAt z (slice U p) v :=
    hz.isSemiproperAt hU refines (interior v ne)
  have notMem : h ∉ vanishingIdeal ℂ (coneOver z (slice U p)) := mt (closure h) ne
  obtain ⟨_, related⟩ := hz.exists_projectsToDegree hU
  exact (hz.isImmersed_cone hU).mem_coneOver_of_isSemiproperAt related (hz.continuousOn hU)
    hz.refines.ne_zero proper notMem (proper u ne) closure

end IsLinearSystem

/-- The image of a weakly special subdomain is Zariski closed away from the boundary. Let
`slice U p` be the weakly special subdomain through `p` in the direction of a subalgebra `U` that
`p` normalises, and let `C` be the affine cone over its image in projective space. The boundary is
the common zero set of the monomials `∏ j ∈ B, x j` for `B ∈ 𝒯.boundary`. If `x` lies in the Zariski
closure of `C` and one of these monomials does not vanish at `x`, then `x` lies in `C`. -/
theorem mem_cone (hU : IsNormalizedBy U p) {x} (off : IsOffZeroLocus 𝒯.boundary x) :
    x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver 𝒯.θ (slice U p))) → x ∈ coneOver 𝒯.θ (slice U p) :=
  have ⟨_, system⟩ := 𝒯.exists_isLinearSystem_θ U p
  system.mem_coneOver_of_mem_zeroLocus hU (j := id)
    (fun _ _ => Submodule.mem_span_singleton_self _) off

/-! ### The model -/

variable (𝒯) in
/-- The quasi-projective model of the mixed Shimura variety `Γ \ X`. Its homogeneous coordinates are
the products of a theta coordinate of level four and a coordinate of the model of the pure Shimura
variety. -/
abbrev model : QuasiProjectiveModel M.Point where
  κ := (Option β × ThetaChar α 4) × 𝒯.pureTower.κ
  carrier := M.domain
  coords := 𝒯.θ
  ne_zero _ := θ_ne_zero
  locallyClosed x hx := by
    -- The domain is the slice of `⊤`. Its cone is closed where a boundary monomial is not zero.
    obtain ⟨F, ne, interior⟩ := (𝒯.isBoundary.isOffZeroLocus_of_mem hx).exists_eval_ne_zero id
    obtain ⟨p, hp, -⟩ := hx
    refine ⟨F, ne, fun v hv off => ?_⟩
    rw [← slice_top (p := p)] at hv ⊢
    exact mem_cone (isNormalizedBy_of_mem_specialSubdomain (specialSubdomain_top.ge hp))
      (interior v off) hv

/-- The union of the translates of `S` by `Γ` has the same cone in the model as `S`. -/
theorem cone_orbit {S : Set M.Point} (subset : S ⊆ M.domain) :
    𝒯.model.cone (Zariski.orbit 𝒯.Γ S) = coneOver 𝒯.θ S :=
  𝒯.model.cone_orbit (fun a _ p => (a.smul_mem_domain_iff p).2)
    (fun _ hp _ => proportional_iff hp) subset

/-- **Special sets are subvarieties.** The translates by `Γ` of a nonempty special subdomain `X_U`
form an irreducible closed subset of the model, whose dimension is the complex dimension of
`X_U`. -/
theorem isSubvariety_and_dim_smul_specialSubdomain (hp : p ∈ specialSubdomain U) :
    𝒯.model.IsSubvariety (Zariski.orbit 𝒯.Γ (specialSubdomain U)) ∧
      𝒯.model.dim (Zariski.orbit 𝒯.Γ (specialSubdomain U)) = sliceDim U := by
  -- The fibres of the model are the orbits, and `X_U` is a slice. The cone of the slice is closed
  -- and immersed, and its linear forms are related.
  have hU := isNormalizedBy_of_mem_specialSubdomain hp
  rw [← slice_eq_specialSubdomain hp]
  obtain ⟨_, system⟩ := 𝒯.exists_isLinearSystem_θ U p
  have immersed : (coneOver 𝒯.θ (slice U p)).IsImmersed (sliceDim U + 1) :=
    system.isImmersed_cone hU
  obtain ⟨_, related⟩ := system.exists_projectsToDegree hU
  exact 𝒯.model.isSubvariety_orbit (fun a _ p => (a.smul_mem_domain_iff p).2)
    (fun _ hp _ => proportional_iff hp) slice_subset_domain
    (fun x hx mem => mem_cone hU (𝒯.isBoundary.isOffZeroLocus_of_mem mem) hx)
    immersed related

/-! ### Conjugation in the model -/

variable {p' : M.Point}

/-- Let `τ` fix the generator `ζ` of the field of definition of the pure model, and carry the image
of `p` to that of `p'`. Then `τ` takes `p.y` to `p'.y` in the pure tower, with some marking `u` (the
automorphism of `𝔢 ⊗ ℤ̂` that records how `τ` moves the level structures), and it matches the
torsion points of the abelian fibres by some marking `g`. -/
theorem exists_marking_of_isConjugate (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ)
    (h : 𝒯.model.IsConjugate τ p p') :
    ∃ u g, 𝒯.pureTower.Marking τ p.y p'.y u ∧ M.IsMarking τ p.y p'.y g := by
  obtain ⟨hp, hp', proportional⟩ := h
  obtain ⟨-, pure⟩ := (proportional_comp_θ_iff hp).1 proportional
  obtain ⟨u, marking⟩ := 𝒯.pureTower.exists_marking_of_proportional fix hp hp' pure
  obtain ⟨g, isMarking⟩ := 𝒯.exists_isMarking marking
  exact ⟨u, g, marking, isMarking⟩

/-- If `τ` takes `p.y` to `p'.y` in the pure tower, then it carries the image of `p` to that of `p'`
if and only if it carries the unitary theta coordinates of `p` to a multiple of those of `p'`. -/
theorem isConjugate_iff_of_marking {u} (marking : 𝒯.pureTower.Marking τ p.y p'.y u) :
    𝒯.model.IsConjugate τ p p' ↔ Proportional (τ ∘ M.unitaryCoord p) (M.unitaryCoord p') := by
  obtain ⟨hp, hp'⟩ := 𝒯.pureTower.mem_of_marking marking
  exact ⟨fun ⟨_, _, proportional⟩ => ((proportional_comp_θ_iff hp).1 proportional).1, fun fibre =>
    ⟨hp, hp', (proportional_comp_θ_iff hp).2 ⟨fibre, 𝒯.pureTower.proportional_of_marking marking⟩⟩⟩

/-- A point of the domain and its translate by an element of `Γ` have the same image in the
model. -/
theorem isConjugate_smul {γ} (hγ : γ ∈ 𝒯.Γ) (hp : p ∈ M.domain) :
    𝒯.model.IsConjugate (.refl ℂ) p (γ • p) :=
  ⟨hp, (γ.smul_mem_domain_iff p).2 hp, proportional_θ_smul hγ hp⟩

/-- **Conjugation commutes with multiplication.** If `τ` fixes `ζ` and carries the image of `p` to
that of `p'`, it does so for the multiples `t p = (y, t v, t² s)` with `t ∈ ℕ`; `t = 0` gives the
origins. -/
theorem isConjugate_dilate (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ) (h : 𝒯.model.IsConjugate τ p p')
    (t : ℕ) : 𝒯.model.IsConjugate τ (p.dilate t) (p'.dilate t) := by
  -- Read hypothesis and claim on the theta line bundles, where multiples give multiples.
  obtain ⟨u, g, marking, isMarking⟩ := exists_marking_of_isConjugate fix h
  rw [isConjugate_iff_of_marking (by exact marking)] at h ⊢
  simp only [← bundleCoord_bundlePoint, bundlePoint_dilate] at h ⊢
  exact isMarking.isMarking.isConjugateBundlePoint_multiple isMarking.level h t

/-- **Conjugation of cosets.** Let `τ` take `y` to `y'` in the pure tower, and act on the torsion
points of the abelian fibres by the profinite matrix `g`. Let `g` carry the subspace `B` of `V` onto
a subspace `B'` that defines an abelian subvariety over `y'`, and let the subspace `L` of `W`
contain the brackets of `B'`. Then `τ` carries the image of each point of `B_ℝ × L_ℂ` over `y` to
that of a point of `B'_ℝ × L_ℂ` over `y'`. -/
theorem exists_isConjugate_mem_coset {y y' u g} (marking : 𝒯.pureTower.Marking τ y y' u)
    (isMarking : M.IsMarking τ y y' g) {B B'}
    (image : Submodule.IsAdelicImage (g.map FiniteAdele.ofProfinite) B B')
    (hB' : M.IsAbelianSubspace y' B') {L : Submodule ℚ (β → ℚ)}
    (pairs : Submodule.map₂ (M.pairing ℚ) B' B' ≤ L) (hp : p ∈ M.coset B L y) :
    ∃ q ∈ M.coset B' L y', 𝒯.model.IsConjugate τ p q := by
  -- The second coset is a slice, so off the boundary its cone is Zariski closed. It suffices to
  -- show that the polynomials that vanish on it also vanish at the conjugate of the coordinates of
  -- `p`.
  obtain rfl : p.y = y := hp.1
  obtain ⟨mem : p ∈ M.domain, hy'⟩ := 𝒯.pureTower.mem_of_marking marking
  -- It is the slice of the subalgebra `U = B' ⊕ L`.
  let U := graded (H := ⊥) ⊥ (by simp [Submodule.IsSubalgebra]) (by simp) pairs
  have parts : purePart U = ⊥ ∧ abelianPart U = B' ∧ toricPart U = L := parts_graded
  have stable : IsNormalizedBy U (.mk y' 0 0) :=
    IsAbelianSubspace.isNormalizedBy_graded hB' (zero_mem _)
  have slice_eq : slice U (.mk y' 0 0) = M.coset B' L y' := Set.ext fun q => by
    simp [stable.mem_slice_iff, parts, HermitianDatum.slice_bot hy', coset]
  -- If `F` vanishes on the second cone, its conjugate `G` vanishes at the torsion points of the
  -- first one, so at `p`.
  have zariski : τ ∘ 𝒯.θ p ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver 𝒯.θ (M.coset B' L y'))) := by
    intro F zero
    obtain ⟨G, rfl⟩ := map_surjective (τ : ℂ →+* ℂ) τ.surjective F
    -- The first coset consists of the points whose Deligne grading lies in `N_ℂ`.
    let N := B.comap (LieAlg.v (M := M)) ⊓ L.comap LieAlg.s
    have grading {q : M.Point} : q.deligneGrading ∈ N.complexSpan ↔ q ∈ M.coset B L q.y := by
      rw [Submodule.mem_piBaseChange_iff_forall_comp_mem]
      simp [N, coset, forall_and, ← Submodule.mem_piBaseChange_iff_forall_comp_mem,
        Submodule.ofReal_mem_piBaseChange_iff]
    refine (eval_comp_map_eq_zero_iff τ).2 ((isHolomorphic_eval G).eq_zero_of_forall_torsionPoint
      mem (grading.2 hp) fun b c torsion => ?_)
    obtain ⟨hb, hc⟩ : b ∈ B ∧ c ∈ L := torsionPoint_mem_coset_iff.1 (grading.1 torsion)
    obtain ⟨q, hq, fibre⟩ := isMarking.exists_mem_coset_proportional_coord image hb hc
    obtain ⟨-, -, conjugate⟩ := (isConjugate_iff_of_marking (by rwa [hq.1])).2 fibre
    exact (eval_comp_map_eq_zero_iff τ).1 (zero _ ⟨q, hq, conjugate.symm⟩)
  have off : IsOffZeroLocus 𝒯.boundary (τ ∘ 𝒯.θ p) := by
    simpa [IsOffZeroLocus] using 𝒯.isBoundary.isOffZeroLocus p mem
  obtain ⟨q, hq, above⟩ : ∃ q ∈ slice U (.mk y' 0 0), Proportional (𝒯.θ q) (τ ∘ 𝒯.θ p) :=
    mem_cone stable off (by rwa [slice_eq])
  exact ⟨q, slice_eq.le hq, mem, hq.1, above.symm⟩

/-- An automorphism of `ℂ` that fixes the generator `ζ` of the field of definition of the pure model
carries the image of every point of the domain to that of a point of the domain. -/
theorem exists_isConjugate (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ) (hp : p ∈ M.domain) :
    ∃ p', 𝒯.model.IsConjugate τ p p' := by
  -- Conjugate the whole fibre over `p.y`, which is the coset of `B = V` and `L = W`.
  obtain ⟨y', u, marking⟩ := 𝒯.pureTower.exists_marking τ fix p.y hp
  obtain ⟨g, isMarking⟩ := 𝒯.exists_isMarking marking
  have abelian : M.IsAbelianSubspace y' ⊤ := ⟨(𝒯.pureTower.mem_of_marking marking).2, by simp⟩
  obtain ⟨q, -, conjugate⟩ : ∃ q ∈ M.coset ⊤ ⊤ y', 𝒯.model.IsConjugate τ p q :=
    exists_isConjugate_mem_coset marking isMarking (B := ⊤)
      (by simp [Submodule.isAdelicImage_iff]) abelian le_top ⟨rfl, by simp⟩
  exact ⟨q, conjugate⟩

end PolarizedMixedDatum.ThetaTower

