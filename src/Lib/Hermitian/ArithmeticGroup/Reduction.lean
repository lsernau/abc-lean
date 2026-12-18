import Lib.Combinatorics.CardBound
import Lib.Group.IndexBound
import Lib.Group.Transversal
import Lib.Hermitian.Datum.Image
import Lib.Hermitian.ArithmeticGroup.FreeAction
import Lib.GeometryOfNumbers.Reduction
import Lib.Lie.Grading.Commuting

/-!
# Siegel sets and classes of bases

This file proves two facts of reduction theory, with explicit bounds. `D` is a Lie algebra on `ℤⁿ`
with a hermitian symmetric domain. Each point of the domain gives a positive definite form `Q` on
`ℝⁿ`, its Hodge form. The point lies in the *Siegel set* of a basis `P` of `ℤⁿ`, with constant `C`,
if `|Q(m, e)| ≤ C Q(m, m)` for all integer vectors `m` and all `e` in `P`. Bounds are terms of a
fast growing sequence `σ` (`GrowthScale`). The index `s` is taken so large that `n ≤ σ.dim s`, which
implies `σ s ^ n ≤ σ (s + 1)`; so a few further terms absorb the powers in the estimates.

The condition on `P` says that it lies in a multiple of the Voronoi cell of the point, which in turn
is small in `P`. So in such bases an integral map `A` with an integral adjoint `B` has entries at
most a small multiple of `tr (A B)` (`abs_le_of_adjoint`), and two points of one Siegel set are
reduced by the same bases, up to a small factor (`mem_siegelSet_mul`). The bases with structure
constants at most `σ s` form at most `σ (s + 6)` orbits under the automorphisms of the domain
(`exists_finset_small_bases`): bases with the same structure constants differ by an automorphism of
the Lie algebra, and those that preserve the domain have index at most `3 ^ n`.

Reference: Witte Morris, Introduction to arithmetic groups, 2015, Thm 19.2.6, 19.4.8
(Borel–Harish-Chandra 1962); Bakker, Klingler, Tsimerman, Tame topology of arithmetic quotients,
2018, Def. 4.11; Orr, Height bounds and the Siegel property, 2018, Thm 1.1.
-/

open Matrix

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-! ### Siegel sets -/

/-- The Siegel set of the basis formed by the columns of `P`: the points of the domain whose Hodge
form `Q` is weakly reduced in this basis, that is, `|Q(m, e)| ≤ C Q(m, m)` for all integer vectors
`m` and all columns `e`. No cusp is preferred: it is not one classical Siegel set
`|Re z| ≤ C`, `Im z ≥ 1 / C`, but like a union of such sets moved to the cusps of small height.
For `𝔰𝔩₂` with the basis `E`, `H`, `F` and `C = 1` it contains all points `i η`, `η > 0`, of the
upper half plane, because at these points the basis is orthogonal. -/
def siegelSet (P : GL (Fin n) ℤ) (C : ℝ) : Set (Fin n → ℝ) :=
  {y ∈ D.domain | ((D.hodgeForm y).gramCols P.1).IsWeaklyReduced C}

variable {D} {x y : Fin n → ℝ} {P P' : GL (Fin n) ℤ} {C : ℝ} {σ : GrowthScale} {s : ℕ}

/-- The reduced points are those of the Siegel set of the standard basis: the Hodge form `Q` of such
a point satisfies `|Q(m, eᵢ)| ≤ C Q(m, m)` for all integer vectors `m`. -/
theorem mem_siegelSet_one_iff :
    y ∈ D.siegelSet 1 C ↔ y ∈ D.domain ∧ (D.hodgeForm y).IsWeaklyReduced C := by
  simp [siegelSet, gramCols_one]

theorem siegelSet_mono {C' : ℝ} (le : C ≤ C') : D.siegelSet P C ⊆ D.siegelSet P C' :=
  fun _ ⟨mem, reduced⟩ ↦ ⟨mem, reduced.mono le⟩

variable (D) in
/-- The translates under `Γ` of the Siegel set of the standard basis with the constant `b` cover the
domain, as those of `|Re z| ≤ 1 / 2`, `Im z ≥ 1 / 2` under `SL₂(ℤ)` cover the upper half plane. -/
def SiegelSetCovers (Γ : Subgroup D.aut) (b : ℕ) : Prop :=
  ∀ ⦃y⦄, y ∈ D.domain → ∃ γ ∈ Γ, γ • y ∈ D.siegelSet 1 b

theorem SiegelSetCovers.mono {Γ b b'} (covers : D.SiegelSetCovers Γ b) (le : b ≤ b') :
    D.SiegelSetCovers Γ b' :=
  fun _ hy ↦ (covers hy).imp fun _ ↦ .imp_right (siegelSet_mono (mod_cast le) ·)

/-- An invertible integral morphism `Q` carries the Siegel set of `P` onto that of `Q P`, as it is
an isometry for the Hodge forms. -/
theorem smul_mem_siegelSet_iff {D' : HermitianDatum n} {Q : GL (Fin n) ℤ}
    (hQ : D'.IsMorphism D (Q.1.map (↑))) :
    Q • y ∈ D.siegelSet (Q * P) C ↔ y ∈ D'.siegelSet P C := by
  have hodge : (D.hodgeForm (Q • y)).gramCols Q.1 = D'.hodgeForm y :=
    hQ.isHom.transpose_mul_hodgeForm_mul (isUnit_map_intCast ..)
  simp [siegelSet, gramCols_mul, hodge, hQ.domain_eq]

/-- An integral automorphism `γ` carries the Siegel set of `P` onto that of `γ P`. -/
theorem act_mem_siegelSet_iff (γ : D.aut) :
    γ • y ∈ D.siegelSet (γ * P) C ↔ y ∈ D.siegelSet P C :=
  smul_mem_siegelSet_iff (isRealAut_coe γ).toIsMorphism

/-- Every point `y` of the domain has a neighbourhood in the domain that lies in the Siegel set of
one basis `P` of `ℤⁿ`, with a constant that depends only on the rank `n`. The constant is stated as
a term of the fast growing sequence `σ`: if `n` is at most `σ.dim s`, the bound for exponents at
index `s`, then the term `σ (s + 5)` exceeds the constant given by the reduction theory of positive
definite forms in `n` variables. -/
theorem exists_eventually_mem_siegelSet (dim : n ≤ σ.dim s) (hy : y ∈ D.domain) :
    ∃ P, ∀ᶠ w in nhdsWithin y D.domain, w ∈ D.siegelSet P (σ (s + 5)) := by
  -- A basis `P` that is reduced at `y` stays so nearby.
  obtain ⟨P, reduced⟩ := (posDef_hodgeForm hy).exists_isWeaklyReduced
  have continuous : Continuous fun w => (D.hodgeForm w).gramCols P.1 :=
    (continuous_const.mul D.continuous_hodgeForm).mul continuous_const
  have near := (continuous.tendsto y).eventually reduced.eventually
  refine ⟨P, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds near] with w hw weak
  have posDef := (posDef_hodgeForm hw).gramCols P
  exact ⟨hw, (weak posDef).mono (by small)⟩

/-- If `n ≤ σ.dim s`, the Siegel sets with constant `σ (s + 5)` cover the domain. -/
theorem exists_mem_siegelSet (dim : n ≤ σ.dim s) (hy : y ∈ D.domain) :
    ∃ P, y ∈ D.siegelSet P (σ (s + 5)) :=
  (exists_eventually_mem_siegelSet dim hy).imp fun _ near => near.self_of_nhdsWithin hy

variable (dim : n ≤ σ.dim s) (hy : y ∈ D.siegelSet P (σ s))
include dim hy

/-- **Siegel's bound for adjoints.** Let `y` lie in the Siegel set of `P` with constant `σ s`, and
`x` in that of `P'` with constant `C`. Let the integer matrices `A` and `B` be adjoint for the Hodge
forms, `Q_y(A w, v) = Q_x(w, B v)`, with `tr (A B) ≤ T`. Then the matrix of `A` in the bases `P'`
and `P` has entries at most `σ (s + 4) C T` in absolute value, if `n ≤ σ.dim s`. -/
theorem abs_le_of_adjoint (hx : x ∈ D.siegelSet P' C) {A B : Matrix (Fin n) (Fin n) ℤ}
    (adjoint : (A.map (↑))ᵀ * D.hodgeForm y = D.hodgeForm x * B.map (↑)) {T : ℝ}
    (trace_le : trace (R := ℝ) (A.map (↑) * B.map (↑)) ≤ T) (i j) :
    |((P⁻¹.1 * A * P'.1) i j : ℝ)| ≤ σ (s + 4) * C * T := by
  -- A change of bases keeps adjoints and traces.
  let A' := P⁻¹.1 * A * P'.1
  let B' := P'⁻¹.1 * B * P.1
  have adjoint' := calc (A'.map (↑))ᵀ * (D.hodgeForm y).gramCols P.1
    _ = (P'.1.map (↑))ᵀ * ((A.map (↑))ᵀ * D.hodgeForm y) * P.1.map (↑) := by
      simp only [A', gramCols, ← mul_assoc, ← transpose_mul, ← map_mul_intCast, P.mul_inv, one_mul]
    _ = (D.hodgeForm x).gramCols P'.1 * B'.map (↑) := by
      simp only [B', adjoint, gramCols, mul_assoc, ← map_mul_intCast, P'.mul_inv_cancel_left]
  have trace_le' : trace (R := ℝ) (A'.map (↑) * B'.map (↑)) ≤ T := by
    rw [map_mul_intCast _ P.1, ← mul_assoc, trace_mul_comm]
    simpa [A', ← map_mul_intCast, mul_assoc, -coe_units_inv] using trace_le
  exact hy.2.abs_le_of_adjoint (by simpa) hx.2 adjoint' trace_le' i j

/-- **The points of a Siegel set are reduced by the same bases.** Let `x` and `y` be two points of
one Siegel set, with constant `σ s`, where `n ≤ σ.dim s`. If `y` lies in the Siegel set of `P'`
with constant `C`, then so does `x`, with constant `C σ (s + 6)`. This is a step towards the
Siegel property, which classically says that a Siegel set meets only finitely many of its
translates under the arithmetic group. -/
theorem mem_siegelSet_mul (hx : x ∈ D.siegelSet P (σ s)) (reduced : y ∈ D.siegelSet P' C)
    (hC : 0 ≤ C) : x ∈ D.siegelSet P' (C * σ (s + 6)) := by
  -- The identity is self-adjoint at `y` and has trace `n`. So by Siegel's bound the members of `P'`
  -- have small coordinates in `P`.
  have entry_le (i j) : |((P⁻¹.1 * P'.1) i j : ℝ)| ≤ σ (s + 4) * C * n := by
    simpa using abs_le_of_adjoint dim hy reduced (A := 1) (B := 1) (adjoint := by simp)
      (trace_le := by simp) i j
  -- A change of basis with entries at most `a` multiplies the constant `σ s` of `x` by `n a`.
  have weak : ((D.hodgeForm x).gramCols P'.1).IsWeaklyReduced (n * (σ (s + 4) * C * n) * σ s) := by
    simpa [← gramCols_mul, -coe_units_inv] using hx.2.gramCols (P := P⁻¹ * P') entry_le
  refine ⟨hx.1, weak.mono ?_⟩
  -- Two steps up the scale absorb the product, as `n ≤ σ.dim s`.
  calc (n * (σ (s + 4) * C * n) * σ s : ℝ)
    _ = C * (n * n * σ s * σ (s + 4)) := by ring
    _ ≤ C * σ (s + 6) := mul_le_mul_of_nonneg_left (by small) hC

omit dim hy

/-! ### Classes of bases -/

variable (D) in
/-- At most `3 ^ n` period points `z` commute with the base point `y₀`, that is, have `[y₀, z] = 0`:
they all lie in a finite set `Z` of that size at most. The period points (`periodPoints`) are the
elements of `𝔤_ℝ = ℝⁿ` that define a polarised Hodge structure; the domain is one component. -/
theorem exists_finset_periodPoints_lie_eq_zero : ∃ Z : Finset (Fin n → ℝ),
    Z.card ≤ 3 ^ n ∧ ∀ z ∈ D.periodPoints, ⁅D.base, z⁆ = 0 → z ∈ Z := by
  -- Two such points `z`, `w` commute, as `[z, w]` lies in `𝔨(y₀) ∩ 𝔭(z) = 0`, with `y₀` the base
  -- point. The `-i z` are gradings with degrees `-1, 0, 1`. So they are few.
  let Z := {z ∈ D.periodPoints | ⁅D.base, z⁆ = 0}
  have commute (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) :
      ⁅hodgeCocharacter z, hodgeCocharacter w⁆ = 0 := by
    have real : ⁅z, w⁆ = 0 := D.eq_zero_of_lie_eq_zero_of_mem_tangent D.base_mem hz.1
      (by rw [leibniz_lie, hz.2, hw.2, zero_lie, lie_zero, add_zero]) lie_mem_tangent
    simp [hodgeCocharacter_apply, ← LieLattice.ofReal_comp_lie, real]
  obtain ⟨𝒮, card_le, mem_iff⟩ := D.isKilling.exists_finset_isBoundedGrading_card_le
    (S := hodgeCocharacter '' Z) (by simpa only [Set.forall_mem_image]) 1
  refine ⟨𝒮.image (-Complex.im ∘ ·), Finset.card_image_le.trans card_le, fun z hz zero ↦ ?_⟩
  have mem : hodgeCocharacter z ∈ 𝒮 := mem_iff.2
    ⟨⟨z, ⟨hz, zero⟩, rfl⟩, D.isBoundedGrading_one_iff.2 (D.ad_hodgeCocharacter_pow_three hz)⟩
  exact Finset.mem_image.2 ⟨_, mem, funext (by simp [hodgeCocharacter_apply])⟩

variable {R : Type} [CommRing R] (f : R →+* ℝ) {K : Subgroup (GL (Fin n) R)}

/-- Among the automorphisms of the Lie algebra, those that preserve the domain have index at most
`3 ^ n`. The coefficients lie in a ring `R` with a map `f` to `ℝ`, such as `ℤ` or `ℚ`, and `K` is
the group of the automorphisms over `R` that preserve the domain. -/
theorem relIndex_autGroup_mem_Icc (hK : ∀ g, g ∈ K ↔ D.IsRealAut (g.map f).1) :
    K.relIndex (D.autGroup R) ∈ Set.Icc 1 (3 ^ n) := by
  -- Let `Z` hold the period points that commute with the base point `y₀`. An automorphism
  -- `g` takes some point `w g` of the domain into `Z`: take a point that commutes with `g⁻¹ y₀`.
  obtain ⟨Z, card_le, mem_Z⟩ := D.exists_finset_periodPoints_lie_eq_zero
  let ρ : D.autGroup R →* GL (Fin n) ℝ := (GeneralLinearGroup.map f).comp (D.autGroup R).subtype
  have aut (g) : D.IsAutomorphism (ρ g).1 := ⟨Units.isUnit _, LieLattice.IsHom.map g.2 f⟩
  have meets (g) : ∃ w ∈ D.domain, ρ g • w ∈ Z := by
    have period (g) {w} (hw : w ∈ D.domain) : ρ g • w ∈ D.periodPoints :=
      (aut g).isHom.mulVec_mem_periodPoints (mem_periodPoints hw) (aut g).isUnit
    have lie (u v : Fin n → ℝ) : ρ g • ⁅u, v⁆ = ⁅ρ g • u, ρ g • v⁆ :=
      (aut g).isHom.mulVec_lie u v
    obtain ⟨w, hw, commute⟩ := exists_lie_eq_zero (period g⁻¹ base_mem_domain)
    exact ⟨w, hw, mem_Z _ (period g hw) (by simpa [lie] using congr(ρ g • $commute))⟩
  choose w hw mem using meets
  -- So the index is at most `#Z`: if `a (w a) = b (w b)`, then `b⁻¹ a` takes a point of the domain
  -- into the domain, and so lies in `K`.
  refine Subgroup.index_mem_Icc_of_mem_finset card_le mem fun a b eq ↦ ?_
  have moved : ρ (b⁻¹ * a) • w a ∈ D.domain := by
    simpa [mul_smul, eq] using hw b
  exact (hK _).2 (isRealAut_of_mulVec_mem (aut (b⁻¹ * a)) (hw a) moved)

/-- **Bases with small structure constants fall into few classes.** Let `K` be the group of the
automorphisms over `R` that preserve the domain, and let `H` have finite index in `K`. Let the
bases `P a` of `Rⁿ`, for `a ∈ A`, have integral structure constants of absolute value at most `σ s`,
a term of a fast growing sequence with `n ≤ σ.dim s`, and let each `a` carry a *mark*, a member of a
finite set `T`. Then there are at most `σ (s + 6) [K : H] #T` indices `b ∈ A` such that each
`a ∈ A` has the mark of one of them with `P b = γ (P a)` for some `γ ∈ H`. -/
theorem exists_finset_small_bases (dim_le : n ≤ σ.dim s)
    (hK : ∀ g, g ∈ K ↔ D.IsRealAut (g.map f).1) (H : Subgroup K) [H.FiniteIndex] {α Ω : Type}
    {A : Set α} {P : α → GL (Fin n) R}
    (small : ∀ a ∈ A, ∃ L : LieLattice n, L.IsHom D.toLieLattice (P a).1 ∧ L.SizeLE (σ s))
    {mark : α → Ω} {T : Finset Ω} (mem : ∀ a ∈ A, mark a ∈ T) :
    ∃ S : Finset α, ↑S ⊆ A ∧ S.card ≤ σ (s + 6) * H.index * T.card ∧
      ∀ a ∈ A, ∃ b ∈ S, ∃ γ ∈ H, γ * P a = P b ∧ mark b = mark a := by
  -- Let `L a` be the Lie lattice given by `P a`. Its structure constants lie in a small set and
  -- determine the orbit of `P a` under the automorphisms of the Lie algebra.
  have : Nonempty (LieLattice n) := ⟨D.toLieLattice⟩
  choose! L hom size using small
  obtain ⟨M, card_M, mem_M⟩ :=
    Matrix.exists_finset_card_le_forall_mem_of_natAbs_le (ι := Fin n) (σ := σ) (s := s) (by simpa)
  let types := (Fintype.piFinset fun _ : Fin n ↦ M) ×ˢ T
  have maps : A.MapsTo (fun a ↦ ((L a).c, mark a)) types := fun a ha ↦ by
    simpa [types] using ⟨fun i ↦ mem_M _ ((size a ha).natAbs_le i), mem a ha⟩
  have aut (a) (ha : a ∈ A) (b) (hb : b ∈ A) (constants : (L b).c = (L a).c) :
      P b * (P a)⁻¹ ∈ D.autGroup R := by
    have lattice : L b = L a := (LieLattice.mk.injEq ..).mpr constants
    exact (lattice ▸ hom b hb).mul ((hom a ha).of_mul_eq_one (P a).mul_inv)
  -- The group `H` has index at most `[K : H] 3 ^ n` in the group of these automorphisms.
  have in_K : (H.map K.subtype).relIndex K ∈ Set.Icc 1 H.index := by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      H.comap_map_eq_self_of_injective K.subtype_injective]
    exact ⟨H.index_pos, le_rfl⟩
  have index : (H.map K.subtype).relIndex (D.autGroup R) ∈ Set.Icc 1 (H.index * 3 ^ n) :=
    Subgroup.relIndex_mem_Icc_trans in_K (relIndex_autGroup_mem_Icc f hK)
  obtain ⟨S, subset, card_le, represents⟩ := Subgroup.exists_finset_smul_eq index P maps
    fun a ha b hb same ↦ ⟨⟨_, aut a ha b hb congr($same.1)⟩, inv_mul_cancel_right ..⟩
  refine ⟨S, subset, ?_, fun a ha ↦ ?_⟩
  · calc S.card ≤ types.card * (H.index * 3 ^ n) := card_le
      _ = M.card ^ n * 3 ^ n * H.index * T.card := by simp [types, mul_assoc, mul_comm]
      _ ≤ σ (s + 6) * H.index * T.card := by grw [show M.card ^ n * 3 ^ n ≤ σ (s + 6) by small]
  obtain ⟨b, hb, same, g, ⟨γ, hγ, eq⟩, moves⟩ := represents a ha
  exact ⟨b, hb, γ, hγ, (congr($eq * P a)).trans moves, congr($same.2)⟩

end HermitianDatum
