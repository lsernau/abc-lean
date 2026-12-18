import Lib.Height.MultiplicativeRelations
import Lib.Abelian.Height.LinearRelations
import New.Mixed.Descent.Arithmetic
import New.Mixed.ThetaModel.Moderate
import New.Period.Main

/-!
# The period bound on a mixed Shimura variety

This file bounds the complexity of the special closure of an algebraic point by a power of its
degree and height, as the period estimates of Masser and Wüstholz do for the endomorphisms of an
abelian variety; hence the name. It is the mixed form of the period bound (`New.Period`) in step 16
of the overview (Large orbits). It does not use the mixed dichotomy (`New.Mixed.Dichotomy`);
`New.Mixed.Heights.NoDescent` uses both.
A point of the domain is `p = (y, v, s)`, with `y` in the pure base, `v ∈ V_ℝ` on the abelian
fibre and `s ∈ W_ℂ` a logarithm on the toric fibre. The *complexity* of a special subvariety bounds
integer generators of its Lie algebra.

The main result is `ConstantsLE.isSpecialOfComplexityLE_specialClosure`. The least torsion coset
through `v` is small (Habegger–Pila, `HasDefinitionFieldOfSmallDegree.exists_least_torsion_coset`).
A special correspondence (a *descent*, `IsDescent`) contracts it and takes `p` to a point `q` of the
zero section `v = 0`, again of small degree and height (`exists_descendsTo_v_eq_zero`). There large
Galois orbits for `y` and the least torsion coset through the point `exp (2 π i s)` of the torus
(`NumberField.exists_least_torsion_coset`) give the special closure of `q`. It pulls back to that of
`p` (`exists_isSpecialOfComplexityLE_of_descendsTo`).

The lemmas hold in any growth scale `σ` (`GrowthScale`), two of them under `σ.DimAbsorbs (ack 5)`.
In `σ s` the letter `s` is an index, not the toric coordinate. Read `σ.dim s` as a bound for the
constants of the model, `σ s` as a bound for degree and height, and `σ (s + c)` as a power of it:
the theorem applies the lemmas to the scale `σ.exp (D + 2)`, with the terms `(D + 2) ^ σ r` and the
exponent bounds `σ r`.

Reference: Habegger, Pila, O-minimality and certain atypical intersections, arXiv 1409.0771, Prop.
9.1 (one abelian variety, after Masser); Loxton, van der Poorten, Multiplicative dependence in
number fields, Acta Arith. 42, 1983.
-/

open Matrix Complex Module NumberField SiegelSpace
open scoped Real Pointwise

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {k : IntermediateField ℚ ℂ} {p : M.Point}
      {σ : GrowthScale}
  {s r D : ℕ}

namespace IsDefinedOver

variable [NumberField k] (hp : 𝒯.IsDefinedOver k p) (bounded : 𝒯.ConstantsLE (σ.dim s))
  (degree_le : finrank ℚ k ≤ σ s) (height_le : 𝒯.model.height p ≤ σ s)
include hp bounded degree_le height_le

/-- Let the data of the tower be at most `σ.dim s`, and let `p` be defined over `k`, with `[k : ℚ]`
and height at most `σ s`. Then some `Γ`-translate of `p` has norm at most `σ (s + 46)`, since by
Liouville's inequality `p` is far from the boundary. -/
theorem exists_norm_smul_le : ∃ a ∈ 𝒯.Γ, ‖a • p‖ ≤ σ (s + 46) := by
  have product_le : finrank ℚ k * 𝒯.model.height p ≤ σ (s + 1) :=
    σ.mul_le_cast (mod_cast degree_le) height_le 𝒯.model.height_nonneg
  have far : 𝒯.IsFarFromBoundary p (σ (s + 1)) :=
    (hp.hasRatiosIn_θ.closedBall_of_finrank_mul_absLogHeight_le product_le).isOffZeroLocus
      (𝒯.isBoundary.isOffZeroLocus p hp.mem)
  exact far.exists_norm_smul_le (bounded.mono (by small)) hp.mem

/-- **The abelian coordinate lies on a small torsion coset.** Let `p`, with pure and abelian
coordinates `y` and `v`, have degree and height at most `σ s`, and let `‖y‖ ≤ σ s`. Then a multiple
`t v` lies on an abelian subvariety of the fibre over `y` whose homology `B` is contained in the
piece in `V` of the Mumford–Tate algebra of `p` (`abelianPart`). Both `t ≥ 1` and integer generators
of `B` are at most `σ (s + 142)` (`IsTorsionCosetThrough`). The hypothesis `hσ` (`x ≤ σ.dim t`
implies `ack 5 x ≤ σ.dim (t + 1)`) covers the constants that depend only on the dimension. -/
theorem exists_isTorsionCosetThrough_le_abelianPart (hσ : σ.DimAbsorbs (ack 5))
    (norm_le : ‖p.y‖ ≤ σ s) : ∃ B ≤ abelianPart (mumfordTateAlgebra p),
      M.IsAbelianSubspace p.y B ∧ B.IsTorsionCosetThrough p.v (σ (s + 142)) := by
  -- The point given by `v` on the abelian variety over `y` is rational and has small height.
  let τ := M.τ p.y
  have card_le := bounded.datum.genus_le
  have torus : τ.HasDefinitionFieldOfSmallDegree (fixingSubgroup _ (k : Set ℂ)) σ (s + 20) :=
    { le := fixingSubgroup_le_levelStabilizer hp.pure
      dimAbsorbs := hσ
      card_le_dim := by small
      index_mem := k.finrank_eq_index_fixingSubgroup (ℂ ≃+* ℂ) ▸ ⟨finrank_pos, by small⟩ }
  have error_le : τ.heightDiffBound ≤ σ (s + 10) :=
    heightDiffBound_le bounded.datum hp.pure (hp.base_height_le.trans height_le)
  have structure_le (i j) : |τ.complexStructure i j| ≤ σ (s + 3) :=
    bounded.datum.abs_complexStructure_le hp.mem norm_le i j
  have null_le : absLogHeight (τ.thetaNull 4) ≤ σ (s + 2) := by
    grw [absLogHeight_thetaNull_le hp.pure, hp.base_height_le, height_le]
    small
  -- Let `B` define the least torsion coset through `v`.
  have low : p.v ∈ τ.pointsOfHeightLE (fixingSubgroup _ (k : Set ℂ)) (σ (s + 20)) :=
    hp.v_mem_pointsOfHeightLE (by small)
  obtain ⟨B, stable, coset, least⟩ :=
    torus.exists_least_torsion_coset (by small) (by small) low
  -- The abelian part is complex and contains `v` up to a rational `l`, so it contains `B`.
  have mem : p ∈ specialSubdomain (mumfordTateAlgebra p) :=
    mem_specialSubdomain_mumfordTateAlgebra hp.mem
  obtain ⟨l, m, centre⟩ := exists_torsionPoint_mem_specialSubdomain mem
  obtain ⟨-, near : p.v - Rat.cast ∘ l ∈ (abelianPart (mumfordTateAlgebra p)).realSpan, -⟩ :=
    (mem_specialSubdomain_iff_of_mem centre).1 mem
  have abelian : M.IsAbelianSubspace p.y (abelianPart (mumfordTateAlgebra p)) :=
    (isNormalizedBy_mumfordTateAlgebra hp.mem).isAbelianSubspace_abelianPart
  exact ⟨B, least _ ((M.isAbelianSubspace_iff_stable hp.mem).1 abelian) l near,
    (M.isAbelianSubspace_iff_stable hp.mem).2 stable, coset⟩

/-- **The toric coordinate is torsion of small order modulo a small subtorus.** Let `p` lie on the
zero section `v = 0` and have degree and height at most `σ s`. Its toric coordinate `p.s` lies in
`W_ℂ`, the Lie algebra of the central torus. Then the Mumford–Tate algebra of `p` contains, in its
piece in `W`, a subspace `L` such that a multiple `t • p.s` lies in `L_ℂ + W_ℤ`. The term
`σ (s + 19)` bounds `t ≥ 1` and integer generators of `L` (`IsTorsionCosetThrough`). -/
theorem exists_isTorsionCosetThrough_le_toricPart (zero : p.v = 0) :
    ∃ L ≤ toricPart (mumfordTateAlgebra p), L.IsTorsionCosetThrough p.s (σ (s + 19)) := by
  -- The numbers `exp (2 π i s_j)` are ratios of coordinates, so lie in `k` and have small height.
  obtain ⟨c, ne⟩ := M.exists_coord_ne_zero p none
  have exp_eq (i) : M.thetaCoord p (none, c) / M.thetaCoord p (some i, c) =
      exp (2 * π * I * p.s i) := by
    rw [← inv_div, inv_eq_iff_eq_inv, div_eq_iff ne]
    simp [thetaCoord, unitaryCoord, torusPoint, zero, exp_neg, mul_left_comm]
  have numbers (i) : exp (2 * π * I * p.s i) ∈ k ∧
      absLogHeight₁ (exp (2 * π * I * p.s i)) ≤ σ s := by
    grw [← exp_eq, ← height_le, ← hp.absLogHeight_coord_le]
    exact ⟨hp.hasRatiosIn_coord .., hp.hasRatiosIn_coord.absLogHeight₁_div_le ..⟩
  -- Let `L` define the least torsion coset through them. The toric part contains `s` up to a
  -- rational `m`, so it contains `L`.
  obtain ⟨L, coset, least⟩ := exists_least_torsion_coset bounded.datum.card_β degree_le
    (numbers · |>.1) (numbers · |>.2)
  have mem : p ∈ specialSubdomain (mumfordTateAlgebra p) :=
    mem_specialSubdomain_mumfordTateAlgebra hp.mem
  obtain ⟨l, m, centre⟩ := exists_torsionPoint_mem_specialSubdomain mem
  have near : p.s - (↑) ∘ m ∈ (toricPart (mumfordTateAlgebra p)).complexSpan := by
    obtain ⟨-, -, toric⟩ := (mem_specialSubdomain_iff_of_mem centre).1 mem
    simpa [zero, torsionPoint] using toric
  exact ⟨L, least _ m near, coset⟩

/-- **Descent to the zero section.** Let the scale absorb `ack 5` on dimensions (`hσ`), and let `p`
have degree and height at most `σ s`. Then `p` descends (`DescendsTo`, which asks no drop of
dimension) to a point `q` with abelian coordinate zero: a special correspondence sends `p` to `q`,
like the quotient by an abelian subvariety that lies in the special closure of `p`. The term
`σ (s + 298)` bounds the complexity of the correspondence and the size of a Siegel set that contains
`q`. -/
theorem exists_descendsTo_v_eq_zero (hσ : σ.DimAbsorbs (ack 5)) :
    ∃ q ∈ M.reducedSet (σ (s + 298)), q.v = 0 ∧ 𝒯.DescendsTo 𝒯 p q (σ (s + 298)) := by
  -- Pass to a small translate `x`.
  obtain ⟨a, ha, near⟩ := hp.exists_norm_smul_le bounded degree_le height_le
  set x := a • p
  have hx : 𝒯.IsDefinedOver k x := hp.smul ha
  have reduced : x ∈ M.reducedSet (σ (s + 67)) :=
    (bounded.datum.mono (by small)).mem_reducedSet hx.mem near
  -- Its abelian coordinate lies on a small torsion coset of an abelian subvariety `B`. Descend
  -- along `B` to a point `(y, 0, z)`.
  obtain ⟨B, B_le, stable, coset⟩ :=
    hx.exists_isTorsionCosetThrough_le_abelianPart (s := s + 46) (bounded.mono (by small))
      (degree_le := by small) ((isConjugate_smul ha hp.mem).height_eq.trans_le (by small)) hσ
      (Point.norm_le_iff.1 near).1
  obtain ⟨R, z, R_small, descent⟩ : ∃ R z, R.SpanSizeLE (σ (s + 298)) ∧
      IsDescent (M' := M) R x (.mk x.y 0 z) :=
    stable.exists_isDescent (bounded.datum.mono (by small)) coset B_le
      (reducedSet_mono (by small) reduced)
  -- A central translation bounds the real part of `z`.
  let q : M.Point := .mk x.y 0 fun i ↦ z i - ⌊(z i).re⌋
  have translate : M.intTranslation 0 (fun i ↦ -⌊(z i).re⌋) • .mk x.y 0 z = q := by
    ext <;> simp [q, intTranslation_smul, Point.translate, neg_add_eq_sub]
  have descends : 𝒯.DescendsTo 𝒯 (a⁻¹ • x) q (σ (s + 298)) :=
    translate ▸ (descent.descendsTo 𝒯 𝒯 R_small).smul (inv_mem ha) (intTranslation_mem_Γ ..)
  have re_le (i) : |(q.s i).re| ≤ σ (s + 298) := by
    simpa [q, Int.abs_fract] using (Int.fract_lt_one (z i).re).le.trans (σ.one_le_cast (s + 298))
  exact ⟨q, ⟨(reducedSet_mono (by small) reduced).1, by simp [q], re_le⟩, rfl,
    by simpa [x] using descends⟩

/-- The period bound on the zero section `v = 0` of the abelian fibre. Let `p` on it have degree and
height at most `σ s` and lie in the Siegel set `reducedSet (σ s)`, and let its image `p.y` in the
pure base have complexity at most `σ (s + 10)`. Then the special closure of `p` has complexity at
most `σ (s + 140)`. -/
theorem isSpecialOfComplexityLE_of_v_eq_zero (reduced : p ∈ M.reducedSet (σ s)) (zero : p.v = 0)
    (pure_le : M.pure.complexity p.y ≤ σ (s + 10)) :
    IsSpecialOfComplexityLE 𝒯.Γ (specialClosure 𝒯.Γ p) (σ (s + 140)) := by
  -- An isogeny of small order `t` moves `s` into a small subspace `L` of the toric part.
  obtain ⟨L, L_le, L_small, t, ⟨pos, t_le⟩, b,
      near : (t : ℂ) • p.s - Int.cast ∘ b ∈ L.complexSpan⟩ :=
    hp.exists_isTorsionCosetThrough_le_toricPart bounded degree_le height_le zero
  have on_coset : M.intTranslation 0 (-(t • b)) • p.dilate t ∈ M.coset ⊥ L p.y := by
    -- The toric coordinate of this point is `t (t s - b)`.
    simp only [coset, intTranslation_smul, Point.translate]
    refine ⟨rfl, by simp [zero],
      Set.mem_of_eq_of_mem (funext fun _ ↦ ?_) (Submodule.smul_mem _ (t : ℂ) near)⟩
    simp [mul_sub, sq, mul_assoc, neg_add_eq_sub]
  -- Take it over the normaliser `H` of the Mumford–Tate algebra of `p.y`, which is small.
  have mt := M.pure.isNormalisedSubalgebra_mumfordTateAlgebra hp.mem
  let H := (M.pure.mumfordTateAlgebra p.y).normalizer
  have H_small : H.SpanSizeLE (σ (s + 10 + 30)) :=
    mt.normalizer.spanSizeLE_of_mem_siegelSet_one (by small [bounded.datum.pure.dim_le])
      (reducedSet_mono (by small) reduced).1 pure_le
  obtain ⟨U, small, hU, pure, abelian, toric⟩ : ∃ U, U.SpanSizeLE (σ (s + 95)) ∧
      p ∈ specialSubdomain U ∧ purePart U = H ∧ abelianPart U = ⊥ ∧ toricPart U = L :=
    exists_spanSizeLE_of_mem_coset (bounded.datum.mono (by small)) (t_le := by small) pos
      (reducedSet_mono (by small) reduced) bot_le (L_small.mono (by small)) (pairs := by simp)
      on_coset mt.normalizer.isSubalgebra (acts := by simp) mt.mem_realSpan_normalizer H_small
  -- The pure part of `U` is `H` and the other parts lie in those of the Mumford–Tate algebra, so
  -- the two subdomains are equal.
  have inside : IsSliceInClosure U p :=
    (isNormalizedBy_of_mem_specialSubdomain hU).isSliceInClosure_of_parts_le pure.le
      (abelian.trans_le bot_le) (toric.trans_le L_le)
  have least : specialSubdomain U ⊆ specialSubdomain (mumfordTateAlgebra p) :=
    (slice_eq_specialSubdomain hU).ge.trans inside.subset
  have closure_eq : specialClosure 𝒯.Γ p = Zariski.orbit 𝒯.Γ (specialSubdomain U) :=
    congrArg (Zariski.orbit 𝒯.Γ) ((specialSubdomain_mono (mumfordTateAlgebra_le hU)).antisymm least)
  exact ⟨U, ⟨p, hU⟩, small.mono (by small), closure_eq⟩

end IsDefinedOver

/-- **Period bound.** The complexity of the special closure of an algebraic point is polynomial in
its degree and height. Let `σ r` bound the constants of the projective model (`ConstantsLE`), in a
growth scale `σ` that absorbs Ackermann's function `ack 9`. If `p` is defined over `k`, with
`[k : ℚ]` and height at most `D`, then its special closure has complexity at most
`σ.exp (D + 2) (r + 1760) = (D + 2) ^ σ (r + 1760)`. -/
theorem ConstantsLE.isSpecialOfComplexityLE_specialClosure (hσ : σ.Absorbs (ack 9))
    (h : 𝒯.ConstantsLE (σ r)) [NumberField k] (hp : 𝒯.IsDefinedOver k p)
    (degree_le : finrank ℚ k ≤ D) (height_le : 𝒯.model.height p ≤ D) :
    IsSpecialOfComplexityLE 𝒯.Γ (specialClosure 𝒯.Γ p) (σ.exp (D + 2) (r + 1760)) := by
  -- Work in the scale `ρ` of the powers of `D`. Descend to a point `q` of the zero section.
  set ρ := σ.exp (D + 2)
  replace degree_le : finrank ℚ k ≤ ρ r := degree_le.trans (σ.le_pow r D)
  replace height_le : 𝒯.model.height p ≤ ρ r := height_le.trans (mod_cast σ.le_pow r D)
  have bounded : 𝒯.ConstantsLE (ρ.dim r) := h
  obtain ⟨q, reduced, zero : q.v = 0, descent : 𝒯.DescendsTo 𝒯 p q (ρ (r + 298))⟩ :=
    hp.exists_descendsTo_v_eq_zero bounded degree_le height_le
      ((hσ.of_ack_le (by norm_num)).dimAbsorbs_pow D)
  -- Degree and height stay small: `p` has one conjugate over `k`, so `q` has few.
  have few : 𝒯.model.PointDegreeLE k (ρ (r + 298)) p :=
    ⟨⊥, inferInstance, by simp [ρ.one_le], fun i j ↦ ⟨⟨_, hp.hasRatiosIn_θ i j⟩, rfl⟩⟩
  obtain ⟨few' : 𝒯.model.PointDegreeLE k (ρ (r + 338)) q,
      linear : 𝒯.model.height q ≤ ρ (r + 324) * (𝒯.model.height p + 1)⟩ :=
    h.pointDegreeLE_and_height_le hσ h (σ.mono (by omega)) descent few
  obtain ⟨k', _, -, relative : finrank ℚ k' ≤ ρ (r + 338) * finrank ℚ k,
      hq : 𝒯.IsDefinedOver k' q⟩ :=
    exists_isDefinedOver_of_pointDegreeLE hp.ζ_mem descent.mem_domain.2 few'
  have q_degree_le : finrank ℚ k' ≤ ρ (r + 1000) := relative.trans (by small)
  have q_height_le : 𝒯.model.height q ≤ ρ (r + 1000) := by
    grw [linear, height_le]
    small
  -- Galois orbits on the pure base are large, so `q.y` has small complexity.
  have pure_le : M.pure.complexity q.y ≤ ρ (r + 1010) :=
    calc M.pure.complexity q.y
      _ ≤ (finrank ℚ k' + 2) ^ ρ.dim (r + 500) := bounded.pure.sizeLE_baseModel.complexity_le
        (hσ.of_ack_le (by norm_num)) hq.pure.mem hq.pure.hasRatiosIn
      _ ≤ ρ (r + 1010) := by small
  -- So the special closure of `q` is small (`140` levels). Pull it back (`620` levels).
  have simple : IsSpecialOfComplexityLE 𝒯.Γ (specialClosure 𝒯.Γ q) (ρ (r + 1140)) :=
    hq.isSpecialOfComplexityLE_of_v_eq_zero (bounded.mono (by small)) q_degree_le q_height_le
      (reducedSet_mono (by small) reduced) zero pure_le
  obtain ⟨S, pulled, mem, dim_le⟩ := h.exists_isSpecialOfComplexityLE_of_descendsTo hσ h
    (σ.mono (by omega)) (descent.mono (by small)) simple (𝒯.specialStructure.mem_hull hq.mem)
  rw [dim_specialClosure hq.mem, add_le_add_iff_right, ← dim_hull hp.mem] at dim_le
  rwa [𝒯.specialStructure.eq_hull_of_dim_le pulled.isSpecial mem dim_le] at pulled

end PolarizedMixedDatum.ThetaTower
