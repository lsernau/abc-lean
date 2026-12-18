import Lib.Curve.Extension.BaseChange
import Lib.Curve.Determined.Forms
import Lib.Curve.Extension.BranchSet
import Lib.Curve.PlaneModel.Small
import Lib.Pluricanonical.Moduli.Model

/-!
# Moduli of a curve

This file defines numbers attached to a curve that play the part of the `j`-invariant. Let `K / k`
be a function field of genus at least two, with `k` perfect and algebraically closed in `K`. A basis
`φ` of the regular 3-canonical forms embeds the curve in projective space, and its projections to
the coordinate planes have equations of bounded degree (`HasPlaneProjectionsOver`). A *modulus* of
size `d` is a number with an equation of degree and logarithmic height at most `d` over the
coefficients of these equations, for every choice (`moduliOfSize`).

In characteristic zero the tricanonical curve has moduli in the sense of varieties of general type
(`exists_hasModuli`): constants that are small over the cross ratios of many generic points. These
do not depend on the basis (`IsPluricanonicalBasis.crossRatio_eq`), so such constants are moduli in
the sense above, also after an extension of the constants
(`IsConstantExtension.image_subset_moduliOfSize`). Over algebraically closed constants the curve has
a plane model that is small over them (`IsConstantExtension.exists_isPlaneModel_moduli`). *Small*
means given by equations with a bound `𝒮 s`, a term of a fast growing sequence.

Reference: Hammer, Herrlich, A remark on the moduli field of a curve, 2003 (after Wolfart; without
bounds for the sizes).
-/

open FunctionField IntermediateField Module Set Size Matrix Shafarevich Uniform Specialization
open scoped Pointwise

namespace Curve

variable {k K : Type} [Field k] [Field K] [Algebra k K] {s r n : ℕ} {x : K}
  {φ : Fin r → K} {i j : Fin r} {S : Set k}

variable (x S) in
/-- In some basis `φ a (dx)³` of the regular 3-canonical forms, with `r` members, the projections of
the tricanonical curve to the planes with the homogeneous coordinates `φ i`, `φ j`, `φ a` have
equations over the constants `S`, for some `i ≠ j` and all `a`: each affine coordinate `φ a / φ i`
has an equation over `S` and `φ j / φ i`, of degree and logarithmic height at most `15 r`. For
example, `S` may be the set of the coefficients of the irreducible equations; these have degree at
most `12 g` in genus `g`, where `r = 5 g - 5`, and this explains the bound `15 r`. -/
def HasPlaneProjectionsOver : Prop :=
  ∃ (r : ℕ) (φ : Fin r → K) (i j : Fin r), IsPluricanonicalBasis k x 3 φ ∧ j ≠ i ∧
    ∀ a, φ a / φ i ∈ smallPolyRoots (15 * r) (algebraMap k K '' S ∪ {φ j / φ i})

variable (k x) in
/-- The numbers that are algebraic, of bounded degree and height, over the coefficients of the curve
in every presentation. A number is a *modulus of size `d`* if, for every set `S` of coefficients for
the plane projections of the tricanonical curve in any basis, it is a root of a nonzero polynomial
`H(A, X)`, where `A` is a tuple in `S` and `H` has integer coefficients, degree at most `d` and
`ℓ¹`-norm at most `2 ^ d`. The model is the `j`-invariant of an elliptic curve, which satisfies such
an equation over the coefficients of every Weierstrass equation of the curve. The function `x` only
serves to write forms. -/
def moduliOfSize (d : ℕ) : Set k :=
  {c | ∀ ⦃S⦄, HasPlaneProjectionsOver x S → c ∈ smallPolyRoots d S}

/-- The cross ratios of points `ι` of a pluricanonical curve depend neither on the basis of forms
nor on a common denominator. -/
theorem IsPluricanonicalBasis.crossRatio_eq {e : Fin r → K} {q : K}
    (he : IsPluricanonicalBasis k x n e) (hφ : IsPluricanonicalBasis k x n φ) (hq : q ≠ 0)
    {I L : Type} [Field L] [Algebra k L] (ι : I → K →ₐ[k] L) :
    crossRatio (ι · ∘ (φ · / q)) = crossRatio (ι · ∘ e) := by
  -- The two families differ by a change of basis `g` and a factor at each point.
  obtain ⟨g, det_ne : g.det ≠ 0, φ_eq⟩ := he.exists_det_ne_zero hφ
  have change (o a) : ι o (φ a / q) = (ι o q)⁻¹ * ∑ b, g a b • ι o (e b) := by
    simp [φ_eq, Matrix.Module.smul_apply, div_eq_inv_mul]
  simpa only [Function.comp_def, change] using
    crossRatio_mul_sum_smul (p := fun o b ↦ ι o (e b)) det_ne (by simp [hq])

variable [IsFunctionField k K] [IsIntegrallyClosedIn k K]

/-- The ratio of two members of a basis of forms is transcendental, so a transcendence basis of the
curve. -/
theorem IsPluricanonicalBasis.isTranscendenceBasis_div (hφ : IsPluricanonicalBasis k x n φ)
    (ne : j ≠ i) : IsTranscendenceBasis k fun _ : Fin 1 ↦ φ j / φ i :=
  (hφ.linearIndependent.transcendental_div ne).isTranscendenceBasis _
    (IsFunctionField.trdeg_eq k K)

/-- **Equations for the plane projections.** Let `k` be perfect and algebraically closed in `K`, let
`dx ≠ 0`, and put `d = 12 g` for the genus `g ≥ 2`. Let `φ` be a basis of the regular 3-canonical
forms. If the linear relations among `(d + 1)²` products of `d` members of `φ` are spanned by those
with coefficients in `S`, then some plane projections have equations over `S`. -/
theorem IsPluricanonicalBasis.hasPlaneProjectionsOver [PerfectField k] (hx : diff k x ≠ 0)
    (hg : 2 ≤ genus k K) (hφ : IsPluricanonicalBasis k x 3 φ)
    {d : ℕ} (hd : d = 12 * genus k K)
    (rel : HasSmallLinearRelations ((d + 1) ^ 2) S (range φ ^ d)) :
    HasPlaneProjectionsOver x S := by
  have r_eq : r + 5 = 5 * genus k K := hφ.rank_eq hx hg
  obtain ⟨j, i, ne⟩ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 (by omega)
  refine ⟨r, φ, i, j, hφ, ne, fun a ↦ ?_⟩
  -- The ratios have at most `6 g - 6` poles, so the degrees of `φ j / φ i` and `φ a / φ i` add up
  -- to at most `d`.
  have φ_ne := hφ.linearIndependent.ne_zero i
  have degree : finrank k⟮φ j / φ i⟯ K + finrank k⟮φ a / φ i⟯ K ≤ d := by
    linarith [hφ.finrank_adjoin_div_le hx j i, hφ.finrank_adjoin_div_le hx a i]
  -- The factor `φ i ^ d` takes their monomials to products of `d` members of `φ`.
  have products (b c) (le : b + c ≤ d) :
      φ i ^ d * ((φ j / φ i) ^ b * (φ a / φ i) ^ c) ∈ range φ ^ d := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le le
    have product : φ j ^ b * φ a ^ c * φ i ^ e ∈ range φ ^ (b + c + e) := by
      rw [pow_add, pow_add]
      apply_rules [mul_mem_mul, pow_mem_pow, mem_range_self]
    convert product using 1
    simp [div_pow, pow_add, field]
  -- So they have an irreducible equation `G` of size at most `1 + 3 d ≤ 15 r` over `S`.
  obtain ⟨G, small, hG⟩ := exists_isIrreducibleEquation_mem_smallPolysOver
    (hφ.linearIndependent.transcendental_div ne) degree
    (rel.mono (fun _ ↦ mem_smallPolyValues_self le_rfl) le_rfl) (pow_ne_zero d φ_ne)
    fun b c le ↦ products b c (le.trans degree)
  exact smallPolyRoots_mono (by omega) (by simp) (hG.mem_smallPolyRoots small hG.aeval_eq_zero)

/-- In characteristic zero and genus at least two, the ratios of a basis of the regular 3-canonical
forms are the generic point of a birational pluricanonical image. -/
theorem IsPluricanonicalBasis.isPluricanonicalGenericPoint [CharZero k] (hx : Transcendental k x)
    (hg : 2 ≤ genus k K) (hφ : IsPluricanonicalBasis k x 3 φ) (i) :
    IsPluricanonicalGenericPoint k 3 (φ · / φ i) :=
  have coordinate : IsTranscendenceBasis k fun _ : Fin 1 ↦ x :=
    hx.isTranscendenceBasis _ (IsFunctionField.trdeg_eq ..)
  have same := pluricanonical_eq_pluriforms hx.diff_ne_zero 3
  .of_span_eq three_pos coordinate
    (by simpa [same] using isBirationalSystem_tricanonical hg hx.diff_ne_zero)
    hφ.linearIndependent (hφ.span_eq.trans same) i

/-- **Moduli of the tricanonical curve.** In characteristic zero, let the genus lie between `2` and
`𝒮 s`, for the fast growing sequence `𝒮`. Call a number *small over* a set if it has an equation
over it of degree and logarithmic height at most `𝒮 (s + 515)`. The generic point `ξ` of the
tricanonical curve is small over a function `t` and constants `A`. There are constants `τ` that
stand for the point of the curve in a moduli space (`HasModuli`): the cross ratios of independent
generic points are small over `τ` and the values of `t` at the points, and for many points `τ` and
these values are small over the cross ratios. -/
theorem exists_hasModuli [CharZero k] (hg : 2 ≤ genus k K) (genus_le : genus k K ≤ 𝒮 s) :
    ∃ (r : ℕ) (ξ : Fin r → K) (τ : Set k) (t : K) (A : Finset k),
      HasModuli 𝒮 (s + 515) 3 A ξ τ fun _ : Fin 1 ↦ t := by
  -- Let `φ` be a basis of the 3-canonical forms. The ratios `ξ a = φ a / φ i` are small over `ξ j`
  -- and few coefficients `A` of plane projections, so the theorem on small points applies.
  obtain ⟨x, hx⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  obtain ⟨r, φ, hφ⟩ := exists_isPluricanonicalBasis k x 3
  have r_eq : r + 5 = 5 * genus k K := hφ.rank_eq hx.diff_ne_zero hg
  obtain ⟨j, i, ne⟩ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 (by omega)
  let ξ (a) := φ a / φ i
  obtain ⟨A, -, few : A.card ≤ Nat.card (Fin r) * (𝒮 (s + 8) * 2 ^ 𝒮 (s + 8)),
      root : ∀ a, ξ a ∈ smallPolyRoots (𝒮 (s + 8)) (algebraMap k K '' A ∪ {ξ j})⟩ :=
    exists_finset_forall_mem_smallPolyRoots (hφ.div_mem_smallPolyRoots hx.diff_ne_zero genus_le
      (hφ.linearIndependent.transcendental_div ne))
  -- As `r ≤ 𝒮 (s + 5)`, the level `s + 15` bounds these sizes; the moduli cost `500` steps.
  have r_le : r ≤ 𝒮 (s + 5) := hφ.rank_le hx.diff_ne_zero hg genus_le
  have small : IsSmallPluricanonicalPoint 𝒮 (s + 15) 3 A ξ fun _ : Fin 1 ↦ ξ j :=
    { hφ.isPluricanonicalGenericPoint hx.transcendental hg i with
      m_le := by small
      fibre := hφ.isTranscendenceBasis_div ne
      card_le := few.trans (by simpa using by small [absorbs_id])
      n_le := 𝒮.one_le _
      r_le := by small
      subset_smallPolyRoots := range_subset_iff.2 fun a ↦
        smallPolyRoots_mono (by small) (by simp) (root a) }
  obtain ⟨τ, z, hτ : HasModuli 𝒮 (s + 15 + 500) 3 A ξ τ z, -⟩ := small.exists_hasModuli absorbs_id
  obtain ⟨t, rfl⟩ : ∃ t, z = fun _ ↦ t := ⟨z 0, funext fun i ↦ congrArg z i.eq_zero⟩
  exact ⟨r, ξ, τ, t, A, hτ⟩

/-! ### Moduli in the ground field -/

namespace IsConstantExtension

variable {F K₀ : Type} [Field F] [CharZero F] [Field K₀] [Algebra F K₀]
  [Algebra F k] [Algebra K₀ K] (h : IsConstantExtension F K₀ k K) {t : K₀}
  {ξ : Fin r → K₀} {b : Finset F} {τ : Set F}
  (hτ : HasModuli 𝒮 s 3 b ξ τ fun _ : Fin 1 ↦ t)
include h hτ

/-- **Invariants of generic points give moduli.** Let `K / k` be the constant extension of `K₀ / F`
in characteristic zero, and let `ξ` be the generic point of the
tricanonical curve over `F`. Let the constants `τ` stand for the point of the curve in a moduli
space: each has an equation of degree and logarithmic height at most `𝒮 s` over the cross ratios of
generic points (`HasModuli`). Then the image of each member of `τ` has such an equation, with the
bound `𝒮 (s + 90)`, over the coefficients of the plane projections of `K / k` in any basis
(`moduliOfSize`). The numeral is not sharp. -/
theorem image_subset_moduliOfSize [IsFunctionField F K₀] :
    algebraMap F k '' τ ⊆ moduliOfSize k (algebraMap K₀ K t) (𝒮 (s + 90)) := by
  -- Let `ρ` be the ratios of any basis `φ` over `k`, with plane projections over `S`.
  rintro _ ⟨a, ha, rfl⟩ S ⟨r', φ, i', j, hφ, j_ne, projection⟩
  -- Independent generic points `ι` of `K / k` are such points `ι₀` of `K₀ / F`.
  let L := UniversalDomain k
  obtain ⟨ι, free⟩ : ∃ ι : Fin (𝒮 s) → K →ₐ[k] L, IsFreeFamily k ι :=
    exists_isFreeFamily k _ inferInstance
  obtain ⟨_, _, _⟩ := h.exists_isScalarTower
  let ι₀ (o) := ((ι o).restrictScalars F).comp (IsScalarTower.toAlgHom F K₀ K)
  have free₀ : IsFreeFamily F ι₀ := fun _ _ basis ↦
    (free (h.isTranscendenceBasis basis)).restrictScalars (algebraMap F k).injective
  -- The forms have a basis `ω` over `F`, hence over `k`, with the cross ratios of `ξ`.
  obtain ⟨ω, linear, spans, same₀ : crossRatio (ι₀ · ∘ ξ) = crossRatio (ι₀ · ∘ ω)⟩ :=
    hτ.exists_span_eq_and_crossRatio_eq hτ.fibre ι₀
  have ht : Transcendental F t := hτ.fibre.1.transcendental 0
  have over_F : IsPluricanonicalBasis F t 3 ω :=
    ⟨linear, spans.trans (pluricanonical_eq_pluriforms ht.diff_ne_zero 3).symm⟩
  have basis : IsPluricanonicalBasis k (algebraMap K₀ K t) 3 (algebraMap K₀ K ∘ ω) :=
    h.isPluricanonicalBasis ht over_F
  obtain rfl : r = r' := basis.finrank_eq.symm.trans hφ.finrank_eq
  let ρ (a) := φ a / φ i'
  -- So `c = a` is small over the cross ratios, which are the same for `ξ`, `ω` and `φ`.
  let c := algebraMap k L (algebraMap F k a)
  have over_ratios : c ∈ smallPolyRoots (𝒮 s) (range (crossRatio (ι · ∘ ρ))) := by
    have same : crossRatio (ι · ∘ ρ) = crossRatio (ι₀ · ∘ ξ) :=
      (basis.crossRatio_eq hφ (hφ.linearIndependent.ne_zero i') ι).trans same₀.symm
    rw [same]
    exact hτ.parameters_subset free₀ (by simp) (.inl ⟨a, ha, rfl⟩)
  -- The coordinates of the points are small over the set `Y` of `S` and the values `u` of `ρ j`,
  -- as `15 r ≤ 𝒮 (s + 10)`. Hence so are the cross ratios, and then `c`.
  let u (o : Fin (𝒮 s) × Fin 1) := ι o.1 (ρ j)
  let Y := algebraMap k L '' S ∪ range u
  have r_le : r ≤ 𝒮 s := hτ.r_le
  have small (o a) : ι o (ρ a) ∈ smallPolyRoots (𝒮 (s + 10)) Y :=
    smallPolyRoots_mono (by small [absorbs_id]) le_rfl <| map_mem_smallPolyRoots (ι o).injective
      (by simp [Y, u, ρ, image_image, insert_subset_iff]) (projection a)
  have invariants (v) : crossRatio (ι · ∘ ρ) v ∈ smallPolyRoots (𝒮 (s + 50)) Y :=
    crossRatio_mem_smallPolyRoots absorbs_id (by small) small v
  have over_values : c ∈ smallPolyRoots (𝒮 (s + 80)) Y :=
    mem_smallPolyRoots_of_subset_smallPolyRoots absorbs_id over_ratios
      (range_subset_iff.2 invariants)
  -- The values `u` are independent over `k`, so they drop out of the equation of a constant.
  have independent : AlgebraicIndependent k u := (free (hφ.isTranscendenceBasis_div j_ne) :)
  have over_S : c ∈ smallPolyRoots (𝒮 (s + 90)) (algebraMap k L '' S ∪ range ![]) :=
    mem_smallPolyRoots_of_isAlgebraic_adjoin independent
      (by simpa using by small) nofun over_values ((isAlgebraic_algebraMap _).tower_top _)
  rwa [range_empty, union_empty, map_mem_smallPolyRoots_iff (algebraMap k L).injective] at over_S

omit [IsFunctionField k K] [IsIntegrallyClosedIn k K] in
/-- **A curve has a plane model with coefficients of bounded degree and height over its moduli.**
Let `K / k`, with `k` algebraically closed, be the constant extension of `K₀ / F` in characteristic
zero. Let `τ` be moduli of the tricanonical curve over `F`, with the generic point `ξ`, the
coordinate `t` and the bound `𝒮 s`, for the fast growing sequence `𝒮` (`HasModuli`); *size* bounds
degree and logarithmic height. Then there is a plane model `G(t, y) = 0` such that `G` has size
`𝒮 (s + 185)` over the numbers with an equation of that size over `τ`. The numeral is not sharp. -/
theorem exists_isPlaneModel_moduli [IsAlgClosed k] [IsIntegrallyClosedIn F K₀] :
    ∃ (y : K) (G : MvPolynomial (Fin 2) k), IsPlaneModel G (algebraMap K₀ K t) y ∧
      G ∈ smallPolysOver (𝒮 (s + 185))
        (smallPolyRoots (𝒮 (s + 185)) (algebraMap F k '' τ)) (Fin 2) := by
  -- Let `T` be the image of `τ` in `k`.
  have : CharZero k := Algebra.charZero_of_charZero F k
  have ht : Transcendental F t := hτ.fibre.1.transcendental 0
  let π := algebraMap K₀ K
  let T := algebraMap F k '' τ
  -- The point `ξ` generates `K / k`. So do the small roots `W` over `Y = T ∪ {t}`.
  have point : adjoin k (range (π ∘ ξ)) = ⊤ := by
    simpa only [range_comp π] using h.adjoin_image_eq_top hτ.adjoin_eq_top
  let Y := algebraMap k K '' T ∪ {π t}
  let W := smallPolyRoots (𝒮 (s + 120)) Y
  have top : adjoin k W = ⊤ := by
    simpa [W, Y, range_comp] using hτ.adjoin_smallPolyRoots_eq_top absorbs_id
      (isGenericUpTo_ofRingHom π) point (fun c _ ↦ h.commutes c) .of_isAlgClosed le_rfl
  -- The moduli are few, so `Y` and `W` have few members.
  obtain ⟨finite_τ, few_τ : τ.ncard ≤ 𝒮 (s + 7)⟩ := hτ.finite_and_ncard_le absorbs_id
  have : Finite τ := finite_τ
  have few_Y : Y.ncard ≤ 𝒮.dim (s + 120) := by small [absorbs_id]
  obtain ⟨finite, count⟩ : W.Finite ∧ W.ncard ≤ 𝒮 (s + 126) :=
    ncard_le_of_subset_smallPolyRoots absorbs_id (toFinite _) few_Y subset_rfl
  have few : W.ncard ≤ 𝒮.dim (s + 127) := by small [absorbs_id]
  -- A primitive element gives the plane model.
  obtain ⟨y, -, G, model : IsPlaneModel G (π t) y, degree : G.totalDegree ≤ 𝒮 (s + 141),
      coeff_mem : ∀ m, G.coeff m ∈ smallPolyRoots (𝒮 (s + 181)) T⟩ :=
    exists_isPlaneModel_coeff_mem_roots absorbs_id (h.transcendental ht) finite few top
      fun _ hw ↦ mem_smallPolyRoots_of_le hw (by omega)
  -- A polynomial with small degree and small coefficients is small.
  exact ⟨y, G, model, mem_smallPolysOver_of_coeff (𝒮.two_le _) (by small) fun m ↦
    mem_smallPolyValues_of_mem (smallPolyRoots_mono (by small) subset_rfl (coeff_mem m))⟩

end IsConstantExtension

end Curve
