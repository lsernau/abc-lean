import Lib.Abelian.Galois.TorsionField
import Lib.Abelian.Analytic.Uniformization
import New.Shimura.CMTorsion.Gluing

/-!
# Torsion points over the compositum of all CM fields

This is the main file of the folder, which proves the uniform bound behind the torsion conjecture
(`Theorems.torsion_conjecture`; for elliptic curves over `K`, Merel's theorem) from a bound of
Szpiro type for theta heights and a dichotomy: either the height is small, or one passes to a
smaller dimension. Let `A` be an abelian variety over a number field `K ⊂ ℂ`, and `ℚ^cm` the
compositum of all CM fields. Then `A` has at most `([K:ℚ] + 1) ^ B` torsion points over `K ℚ^cm`,
with `B` depending only on `dim A` (`encard_torsion_adjoin_cmNumbers_le_pow`, from
`encard_torsion_pointsOverCMNumbers_le`, which states the bound in a growth scale). CM varieties are
no exception: on a CM elliptic curve over a real field, if `g` acts on the torsion as a unit `u` of
`End ⊗ ℤ̂`, then its conjugate by complex conjugation acts as `ū`, so few torsion points lie over
`K ℚ^cm`.

Read the files from the top down; each reduces to the next. On these points `g` and `c g c` act
alike, for complex conjugation `c`, if both fix `K` (this file). `Gluing` turns those killed by `n`
into an endomorphism `φ` of another abelian variety that is congruent modulo `n` to an antilinear
map.
`Antilinear` shows, by induction on the dimension, that `n` then divides a bounded multiple of `φ`.
`AntilinearSubtorus` is the linear algebra of the induction step.

**Idea.** With `c` complex conjugation, `g` and `c g c` agree on `ℚ^cm`. So the gluing lemma bounds
the order of a torsion point over `K ℚ^cm`, say by `Y`. These points therefore lie in the union of
the groups `A[N]` with `N ≤ Y`, and `A[N]` has `N ^ (2 dim A)` points.

## Glossary

* *CM numbers* (`Complex.cmNumbers`): the compositum `ℚ^cm` of all CM fields in `ℂ`.
* *points over the CM numbers* (`AbelianVariety.pointsOverCMNumbers`): the group `A(K ℚ^cm)`.
* *periods*: the lattice of a complex torus.
* *homomorphism of tori* (`IsComplexTorusHom`): an integer matrix that intertwines two complex
  structures; an *endomorphism* commutes with the complex structure `J`, an *antilinear map*
  anticommutes with it.
* *antilinear modulo `n`* (`IsAntilinearMod`): an endomorphism congruent to an antilinear map.
* *trace denominator* (`HasTraceDenominator`) of a ring `C` of integer matrices: an `N ≥ 1` such
  that `N` times the projection onto the span of `C`, orthogonal for `tr (x y)`, maps all integer
  matrices into `C`.
* *averaging ring* (`IsAveragingRing`): a ring `C ⊇ End X` with a trace denominator, over which
  antilinear maps average to antilinear maps that one real matrix `u ≠ 0` kills.
* *marking* (`IsTorusMarking`): a matrix over `ℤ̂` that represents an automorphism of `ℂ` on the
  torsion and multiplies the Riemann form by the cyclotomic character.
* *Zarhin model* (`ZarhinModel`): the principally polarised torus `(X^∨)⁴ × X⁴`.
* *scale* (`GrowthScale`): sequences `σ.dim s ≤ σ s` of bounds, the first for exponents. One *step*,
  from `s` to `s + 1`, allows doubling `σ.dim s` and raising `σ s` to the power `σ.dim s`. The
  bounds are stated as terms of a scale. The polynomial form is the case where the `σ s` are
  polynomials in `[K:ℚ]`, as in `encard_torsion_adjoin_cmNumbers_le_pow`.
-/

open Matrix Module ProfiniteInt SiegelSpace

namespace AbelianVariety

variable {K : Type} [Field K] {A : AbelianVariety K} [Algebra K ℂ]

variable (A) in
/-- The group `A(K ℚ^cm)` of the *points over the CM numbers*, that is, over the compositum of `K`
and all CM fields: the complex points fixed by every automorphism of `ℂ` over `K` that fixes `ℚ^cm`
pointwise. -/
noncomputable def pointsOverCMNumbers : AddSubgroup (A.points (algebraMap K ℂ)) :=
  FixedPoints.addSubgroup (fixingSubgroup Gal(ℂ/K) (Complex.cmNumbers : Set ℂ)) _

/-- Automorphisms over `K` that agree on `ℚ^cm` agree on the points over `K ℚ^cm`. -/
theorem smul_eq_smul_of_mem_pointsOverCMNumbers {g g' : Gal(ℂ/K)}
    (agree : ∀ x ∈ Complex.cmNumbers, g' x = g x) {P} (hP : P ∈ A.pointsOverCMNumbers) :
    g' • P = g • P := by
  have fixes : g⁻¹ * g' ∈ fixingSubgroup Gal(ℂ/K) (Complex.cmNumbers : Set ℂ) :=
    fun ⟨x, hx⟩ ↦ g.symm_apply_eq.2 (agree x hx)
  rw [← inv_smul_eq_iff, ← mul_smul]
  exact hP ⟨_, fixes⟩

/-- The group `Aut(ℂ/K)` keeps the points over `K ℚ^cm`, since the conjugates of CM numbers are CM
numbers. -/
theorem smul_mem_pointsOverCMNumbers (g : Gal(ℂ/K)) {P} (hP : P ∈ A.pointsOverCMNumbers) :
    g • P ∈ A.pointsOverCMNumbers := by
  rintro ⟨g', fixes⟩
  have conjugate {x} (hx : x ∈ Complex.cmNumbers) : g x ∈ Complex.cmNumbers :=
    fun φ ↦ hx g ▸ hx (φ * g)
  exact (mul_smul g' g P).symm.trans
    (smul_eq_smul_of_mem_pointsOverCMNumbers (fun x hx ↦ fixes ⟨_, conjugate hx⟩) hP)

section Scale

variable [NumberField K] {σ : GrowthScale} {s d : ℕ} (hσ : σ.DimAbsorbs (2 ^ ·))
  (dim_le : 16 * A.dim ≤ d) (ack_le : ack 5 (ack 5 (d + 80)) ≤ σ.dim s)
  (degree_le : finrank ℚ K ≤ σ s)
include hσ dim_le ack_le degree_le

/-- A torsion point of `A` over `K ℚ^cm` has order at most `σ (s + 140 d + 1)`. Here `d` is not the
degree of `K`: it bounds the dimension `16 dim A` of the Zarhin model of a cover of `Ā × A`. The
degree enters only through `σ s`. The `σ.dim t ≤ σ t` are fast-growing
integer sequences (`GrowthScale`) that are large against `d` and `[K:ℚ]`: with `ack` Ackermann's
function, `2 ^ σ.dim t ≤ σ.dim (t + 1)` for all `t`, `ack 5 (ack 5 (d + 80)) ≤ σ.dim s` and
`[K:ℚ] ≤ σ s`. The bound is that of `CMTorsion.Gluing`, with one more step for passing to a field
stable under complex conjugation. -/
theorem addOrderOf_le_of_mem_pointsOverCMNumbers {P} (hP : P ∈ A.pointsOverCMNumbers)
    (torsion : IsOfFinAddOrder P) :
    addOrderOf P ≤ σ (s + 140 * d + 1) := by
  -- Let `n P = 0`. Write the `n`-torsion points as `a / n` in the basis of periods, and let `D`
  -- hold the `a` with `a / n` over `K ℚ^cm`. The gluing lemma gives a bounded `N` with
  -- `N D ⊆ n ℤ ^ (2 dim A)`, once `g` and `c g c` (`c` is conjugation) act alike on `D` modulo `n`
  -- for `g` in a subgroup of small index.
  obtain ⟨n, hn, killed⟩ := torsion.exists_nsmul_eq_zero
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  let point := A.torsionPoint n
  have period (a) : point (n • a) = 0 :=
    (map_nsmul ..).trans (nsmul_eq_zero_iff_exists_eq_torsionPoint.2 ⟨a, rfl⟩)
  let D := A.pointsOverCMNumbers.comap point
  have multiple (a) : n • a ∈ D := by simp only [D, AddSubgroup.mem_comap, period, zero_mem]
  let U := A.tateRepresentation
  -- The subgroup: the `g` over `K` with `c g c` over `K` too. Its index is at most `[K:ℚ]²`.
  let H := (MulSemiringAction.toRingAut Gal(ℂ/K) ℂ).range
  let c := (MulAut.conj (starRingAut : ℂ ≃+* ℂ)).toMonoidHom
  have index_H : H.index ∈ Set.Icc 1 (σ s) :=
    Complex.index_range_toRingAut K ▸ ⟨finrank_pos, degree_le⟩
  have index_inf : (H ⊓ H.comap c).index ∈ Set.Icc 1 (σ s * σ s) :=
    Subgroup.index_inf_mem_Icc index_H (Subgroup.index_comap_mem_Icc c index_H)
  replace index_inf : (H ⊓ H.comap c).index ∈ Set.Icc 1 (σ (s + 1)) :=
    Set.Icc_subset_Icc_right (by small) index_inf
  have rank_le : 8 * Fintype.card A.PeriodIndex ≤ d := by
    simpa [← two_mul, ← mul_assoc] using dim_le
  obtain ⟨N, ⟨pos, N_le⟩, kills⟩ : ∃ N ∈ Set.Icc 1 (σ _), ∀ a ∈ D, ∃ b, N • a = n • b := by
    refine f.ample.isRiemannForm.exists_exponent_le_of_conj_eq hσ index_inf
      (σ.le_dim_of_level_le ack_le le_self_add) rank_le multiple ?_
    rintro _ ⟨⟨g, rfl⟩, g', eq : g'.toRingEquiv = c g⟩
    have conjugate : IsTorusMarking (c g) _ f.riemannForm _ f.riemannForm (U g') :=
      eq ▸ f.isTorusMarking g'
    refine ⟨U g, U g', f.isTorusMarking g, conjugate, fun a mem ↦ ?_⟩
    -- On `ℚ^cm` conjugation commutes with `g`, so `g' = c g c` agrees with `g`.
    have agree (x) (hx : x ∈ Complex.cmNumbers) : g' x = g x :=
      calc g' x = star (g (star x)) := congr($eq x)
        _ = star (star (g x)) := congrArg star (hx g)
        _ = g x := star_star _
    -- Hence both take the point `a / n` over `K ℚ^cm` to one point `a' / n` over `K ℚ^cm`.
    obtain ⟨a', image⟩ := exists_mulVecModEq n (U g) a
    have moved : g • point a = point a' := A.smul_torsionPoint_eq_iff.2 image
    have moved' : g' • point a = point a' :=
      (smul_eq_smul_of_mem_pointsOverCMNumbers agree mem).trans moved
    have stable : point a' ∈ A.pointsOverCMNumbers := moved ▸ smul_mem_pointsOverCMNumbers g mem
    exact ⟨a', stable, image, A.smul_torsionPoint_eq_iff.1 moved'⟩
  -- So `n` divides `N a` for the point `P = a / n`, and `N` kills `P`.
  obtain ⟨a, rfl : P = point a⟩ := nsmul_eq_zero_iff_exists_eq_torsionPoint.1 killed
  obtain ⟨b, eq⟩ := kills a hP
  calc addOrderOf (point a) ≤ N :=
        addOrderOf_le_of_nsmul_eq_zero pos (by rw [← map_nsmul, eq, period])
    _ ≤ _ := N_le.trans (σ.mono (by omega))

/-- **Uniform bound for the torsion over `K ℚ^cm`.** Let `σ.dim t ≤ σ t` be integer sequences that
are large against `d ≥ 16 dim A` and `[K:ℚ]`, as in `addOrderOf_le_of_mem_pointsOverCMNumbers`. Then
`A` has at most `σ (s + 140 d + 3)` torsion points over `K ℚ^cm`: two terms after the bound for
their orders, one for the power `2 dim A` and one for the union over the orders. The letter `d`
bounds a dimension, not the degree. So the index can be chosen in terms of `dim A` alone, and in a
scale of powers of a multiple of `[K:ℚ]` the bound is polynomial in `[K:ℚ]`. -/
theorem encard_torsion_pointsOverCMNumbers_le :
    {P ∈ A.pointsOverCMNumbers | IsOfFinAddOrder P}.encard ≤ σ (s + 140 * d + 3) := by
  -- Each point is killed by its order `N ≤ σ r`, and `N` kills at most `N ^ (2 dim A)` points.
  let r := s + 140 * d + 1
  have rank_le : 2 * A.dim ≤ σ.dim s := le_of_ack_ack_le (by omega) ack_le
  have kernel_le (N) (hN : N ∈ Set.Icc 1 (σ r)) :
      {P : A.points (algebraMap K ℂ) | N • P = 0}.encard ≤ σ (r + 1) :=
    have : NeZero N := .of_pos hN.1
    calc _ ≤ (N ^ (2 * A.dim) : ℕ∞) := A.encard_setOf_nsmul_eq_zero_le N
      _ ≤ σ (r + 1) :=
        mod_cast σ.pow_le_size_succ_of_le_dim hN.2 (σ.le_dim_of_level_le rank_le (by omega))
  have subset :
      {P ∈ A.pointsOverCMNumbers | IsOfFinAddOrder P} ⊆ ⋃ N ∈ Set.Icc 1 (σ r), {P | N • P = 0} := by
    intro P ⟨hP, torsion⟩
    have order : addOrderOf P ∈ Set.Icc 1 (σ r) :=
      ⟨torsion.addOrderOf_pos,
        addOrderOf_le_of_mem_pointsOverCMNumbers hσ dim_le ack_le degree_le hP torsion⟩
    exact Set.mem_biUnion order (addOrderOf_nsmul_eq_zero P)
  have card_le : (Set.Icc 1 (σ r)).encard ≤ σ r := by simp [Set.encard_Icc]
  exact (Set.encard_le_encard subset).trans (σ.encard_biUnion_le card_le kernel_le r.le_succ)

end Scale

/-! ### The bound as a polynomial in the degree -/

open IntermediateField in
/-- The points over the CM numbers are the points over the field generated by them over `K`. -/
theorem mem_pointsOverCMNumbers_iff {P} : P ∈ A.pointsOverCMNumbers ↔
    P ∈ (A.mapPoints (adjoin K (Complex.cmNumbers : Set ℂ)).val).range := by
  -- An automorphism over `K` fixes the CM numbers if and only if it fixes the field they generate.
  refine .trans ⟨fun fixed σ ↦ ?_, fun fixed ⟨σ, hσ⟩ ↦ ?_⟩
    (A.mem_range_mapPoints_iff (k := adjoin K (Complex.cmNumbers : Set ℂ))).symm
  · exact fixed ⟨σ.restrictScalars K, fun x ↦ σ.commutes ⟨x, subset_adjoin K _ x.2⟩⟩
  · have le : adjoin K (Complex.cmNumbers : Set ℂ) ≤ fixedField (.zpowers σ) :=
      adjoin_le_iff.2 fun x hx ⟨_, n, rfl⟩ ↦
        MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy.2 (hσ ⟨x, hx⟩) n
    exact fixed (.ofRingEquiv (f := σ) fun x ↦ le x.2 ⟨σ, Subgroup.mem_zpowers σ⟩)

variable (A) [NumberField K] {g d : ℕ} (degree_le : finrank ℚ K ≤ d) (dim_le : A.dim ≤ g)
include degree_le dim_le

open IntermediateField in
/-- An abelian variety of dimension at most `g` over a number field `K ⊆ ℂ` of degree at most `d`
has at most `(d + 1) ^ ack 6 (g + 9)` torsion points over `K ℚ^cm`. -/
theorem encard_torsion_adjoin_cmNumbers_le_pow :
    {P : A.points (algebraMap K (adjoin K (Complex.cmNumbers : Set ℂ))) |
      IsOfFinAddOrder P}.encard ≤ ((d + 1) ^ ack 6 (g + 9) : ℕ) := by
  -- Use a scale `σ` with sizes polynomial in `d + 1`. The data are taken at the level
  -- `s = ack 5 (16 g + 80)`, where the scale has the dimension `ack 5 s`, and the bound is the size
  -- at a higher level `l`.
  set a := ack 6 (g + 9)
  have hd : 0 < d := finrank_pos.trans_le degree_le
  let σ := (GrowthScale.ackermann 4 le_rfl).polySameDim (d + 1)
  have hσ : σ.DimAbsorbs (ack 4) := (GrowthScale.absorbs_ackermann le_rfl).dimAbsorbs.polySameDim _
  let s := ack 5 (16 * g + 80)
  have degree_le' : finrank ℚ K ≤ σ s :=
    calc finrank ℚ K ≤ d + 1 := by omega
      _ ≤ σ s := GrowthScale.le_polySameDim ..
  let l := s + 140 * (16 * g) + 3
  -- Two applications of `ack 5` to linear arguments cost one row.
  have exponent_le : ack 5 (l + 2) ≤ a :=
    calc ack 5 (l + 2) = ack 5 (s + (140 * (16 * g) + 5)) := congrArg _ (by omega)
      _ ≤ ack 6 (g + 7 + 2) := Growth.ack_ack_add_le_ack_succ (by omega)
  have size_le : σ l ≤ (d + 1) ^ a :=
    calc σ l ≤ (d + 1) ^ ack 5 (l + 2) := GrowthScale.polySameDim_le_pow_size _ (by omega) l
      _ ≤ (d + 1) ^ a := Nat.pow_le_pow_right (by omega) exponent_le
  let f := A.mapPoints (adjoin K (Complex.cmNumbers : Set ℂ)).val
  calc _ ≤ {P ∈ A.pointsOverCMNumbers | IsOfFinAddOrder P}.encard :=
        Set.encard_le_encard_of_injOn (f := f)
          (fun P torsion ↦ ⟨mem_pointsOverCMNumbers_iff.2 ⟨P, rfl⟩, f.isOfFinAddOrder torsion⟩)
          (mapPoints_injective _).injOn
    _ ≤ σ l := encard_torsion_pointsOverCMNumbers_le hσ.two_pow_of_ack (by omega) le_rfl degree_le'
    _ ≤ _ := mod_cast size_le

omit [Algebra K ℂ] in
/-- An abelian variety of dimension at most `g` over a number field `K` of degree at most `d` has at
most `(d + 1) ^ ack 6 (g + 9)` rational torsion points. -/
theorem encard_torsion_le_pow : {P : A.points (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    ((d + 1) ^ ack 6 (g + 9) : ℕ) := by
  -- Embed `K` in `ℂ`. The points over `K` inject into those over `K ℚ^cm`.
  have : Algebra K ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toAlgebra
  let j := algebraMap K (IntermediateField.adjoin K (Complex.cmNumbers : Set ℂ))
  let f := A.pointsMap j j.comp_id
  refine le_trans ?_ (encard_torsion_adjoin_cmNumbers_le_pow A degree_le dim_le)
  have torsion ⦃P⦄ (hP : IsOfFinAddOrder P) : IsOfFinAddOrder (f P) := f.isOfFinAddOrder hP
  exact Set.encard_le_encard_of_injOn (f := f) torsion (pointsMap_injective j.injective _).injOn

end AbelianVariety
