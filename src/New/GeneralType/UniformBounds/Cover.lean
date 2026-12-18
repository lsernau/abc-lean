import New.GeneralType.UniformBounds.Theorem
import Definitions.Variety.Affine

/-!
# Covering the points over a field of bounded degree by boundedly many subvarieties

This file extends the uniform Bombieri–Lang statement to the points over one field of bounded
degree; the cover depends on the field, the bounds only on its degree. By `UniformBounds.Theorem`
the points over `ℚ` of a variety that dominates one of general type and positive dimension lie on a
proper hypersurface whose degree does not depend on the coefficients of its equations. That proof
does not work over a number field, where the height bound behind it contains the logarithm of the
discriminant, which the degree does not bound; so this file reduces to `ℚ`. The model
case here is `k₀ = ℚ`, `k` its algebraic closure, and `Ω` a number field of bounded degree. In
general `k` is an algebraic closure of a field `k₀` of which every finite subset *specialises to
`ℚ`*, that is, lies in a subring with a homomorphism to `ℚ` (`SpecializesToRat`), such as `ℚ(t)`,
and `Ω` spans a space of bounded dimension over `k₀`. Some bounds are values `σ s` of a sequence
(`GrowthScale`) that *absorbs* a row of Ackermann's function, `ack m (σ s) ≤ σ.dim (s + 1)`, as
`σ = σ.dim = ack (m + 1)` does; here `σ.dim ≤ σ` bounds numbers of variables. The index `s` is the
*level*, and offsets such as `2000` are crude counts of steps. `IsSmallFamily σ s univ` bounds the
degrees of equations over independent parameters, like `y² = f(t)`, and no height.

Main result (`exists_cover_dominatesNoGeneralType`): if `X ⊆ kᴺ` has equations of bounded degree,
its points over `Ω` are covered by boundedly many subvarieties of bounded degree that dominate no
variety of general type and positive dimension (`HasLangDimensionZero`). As in Weil restriction,
write a point as `∑ θ i • v i` with `v` over `k₀`, where the `θ i` are a basis of the span of `Ω`,
and cover these `v` by varieties on which they are dense. Their
images under `v ↦ ∑ θ i • v i` are the cover: a quotient of general type would descend to `k₀`, and
so contradict the density. A variety is given by a generic point `w`, and `rationalPoints k w` is
its set of points over `k`; for algebraically closed `k` this set stands for the variety itself. If
the points are dense, some member of the cover is the whole variety
(`hasLangDimensionZero_of_isDenseUpToDegree`). So the points over a number field `F` are not
dense on a variety of general type and positive dimension over `F`, with a bound in `[F : ℚ]`, `N`
and the degrees (`not_isDenseUpToDegree_of_numberField`). `UniformBounds.Curve` and
`UniformBounds.Points` use these results.

That the weak Lang conjecture implies uniform bounds on the number of points, without values for
them, is known for curves (Caporaso, Harris, Mazur 1997; Pacelli 1997) and for families in which all
subvarieties are of general type (Abramovich, Voloch 1996, with Abramovich's fibred power theorem).
-/

namespace Uniform

open MvPolynomial IntermediateField Module Set FunctionField Size
open AffineVariety

variable {k : Type} [Field k] {σ : GrowthScale} {s b N : ℕ} {X : Set (Fin N → k)}

variable {L : Type} [Field L] [Algebra k L] {w : Fin N → L}

/-- The points of `X ⊆ kᴺ` with coordinates in `Ω`. -/
def points (Ω : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ Ω}

/-- Let at most `σ.dim s` functions `W` have equations of degree at most `σ s` over at most
`σ.dim s` independent parameters (`small`), in characteristic zero. The
points over `k` of the variety whose generic point `w` consists of linear forms in them are cut out
in each degree `b ≥ σ (s + 70)`. -/
theorem isCutOutInDegree_rationalPoints [CharZero k] {W : Set L}
    (small : IsSmallFamily σ s (univ : Set k) W) (linear : range w ⊆ Submodule.span k W)
    (hb : σ (s + 70) ≤ b) : IsCutOutInDegree b (rationalPoints k w) :=
  ⟨{P | aeval w P = 0 ∧ P.totalDegree ≤ b}, fun _ ↦ And.right,
    Subset.antisymm (fun _ hy P hP ↦ hy P hP.1) fun _ hy ↦
      small.specializesOver_of_totalDegree_le linear fun P zero degree ↦
        hy P ⟨zero w rfl, degree.trans hb⟩⟩

/-- If `X` is cut out in degree `b` and dense up to degree `b` at the generic point of a variety,
then it contains the variety. -/
theorem IsDenseUpToDegree.rationalPoints_subset (dense : IsDenseUpToDegree k b w X)
    (cut : IsCutOutInDegree b X) : rationalPoints k w ⊆ X := by
  obtain ⟨T, degree, rfl⟩ := cut
  exact fun y hy P hP ↦ hy P (dense P (fun _ hx ↦ hx P hP) (degree P hP))

variable (X) in
/-- The set `X` is an irreducible variety of *Lang dimension* zero (Harris): it dominates no variety
of general type and positive dimension. Precisely, it has a generic point `w` in a field `L`,
perhaps larger than `k(w)`, that contains the function field of no such variety. In characteristic
zero points and linear subspaces are examples. These varieties are the members of the cover in
Lang's conjecture. -/
def HasLangDimensionZero : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (w : Fin N → L),
    X = rationalPoints k w ∧ ¬ HasGeneralTypeQuotient k L

/-- Let `w` be any generic point of a variety of Lang dimension zero. A function field of general
type inside `k(w)` has dimension zero. -/
theorem HasLangDimensionZero.isAlgebraic [IsAlgClosed k] (h : HasLangDimensionZero X)
    (generic : vanishingIdeal k X = RingHom.ker (aeval w)) {W : Type} [Field W] [Algebra k W]
    (j : W →ₐ[k] adjoin k (range w)) (big : IsOfLogGeneralType k W) : Algebra.IsAlgebraic k W := by
  -- Two generic points have the same equations, so `k(w)` embeds in the field of the other.
  obtain ⟨L', _, _, w', rfl, no_quotient⟩ := h
  rw [vanishingIdeal_setOf_specializesOver] at generic
  obtain ⟨i : adjoin k (range w) →ₐ[k] L', -⟩ :=
    SpecializesOver.exists_algHom_adjoin generic.ge generic.le
  by_contra free
  exact no_quotient ⟨W, _, _, i.comp j, mt trdeg_eq_zero_iff.1 free, big⟩

section Cover

variable {k₀ : Type} [Field k₀] [CharZero k₀] [CharZero k] [IsAlgClosed k] [Algebra k₀ k]
  [Algebra.IsAlgebraic k₀ k] (rational : SpecializesToRat k₀) {g : ℕ} {Ω : Set k}
  (hΩ : Module.rank k₀ (Submodule.span k₀ Ω) ≤ g) (card : N ≤ g) (h : IsCutOutInDegree g X)
include rational hΩ card h

omit hΩ card in
/-- One member of the cover. Let `k₀` specialise to `ℚ`, and let `X ⊆ kᴺ` have equations of degree
at most `g ≤ t`. Let a variety over `k₀` have the generic point `z`, with at most `σ t` coordinates
(`few`) that form a small family of level `t`, and let a set `B` of its points over `k₀` be dense up
to degree `σ (t + 2000) ≤ b`. If the map `π : v ↦ ∑ θ i • v i`, with `θ i ∈ k`, sends `B` into `X`,
then it sends `B` into a subvariety of `X` of Lang dimension zero with equations of degree at most
`b`. The `2000` and `ack 7` are those of `not_isDenseUpToDegree_of_hasGeneralTypeQuotient`. -/
theorem exists_mapsTo_hasLangDimensionZero (hσ : σ.Absorbs (ack 7)) {t n : ℕ} {K : Type} [Field K]
    [Algebra k₀ K] {z : Fin N × Fin n → K} (top : adjoin k₀ (range z) = ⊤)
    (few : Fintype.card (Fin N × Fin n) ≤ σ t)
    (family : IsSmallFamily σ t (univ : Set k₀) (range z))
    {B} (points : B ⊆ rationalPoints k₀ z) (dense : IsDenseUpToDegree k₀ (σ (t + 2000)) z B)
    (le : g ≤ t) (hb : σ (t + 2000) ≤ b) {θ : Fin n → k} {π : _ → Fin N → k}
    (hπ : ∀ v a, π v a = ∑ i, v (a, i) • θ i) (on_X : MapsTo π B X) :
    ∃ Z, MapsTo π B Z ∧ Z ⊆ X ∧ IsCutOutInDegree b Z ∧ HasLangDimensionZero Z := by
  -- The subvariety is the image of the variety. The map `π` is given by linear forms `φ`.
  let φ (a : Fin N) : MvPolynomial (Fin N × Fin n) k := ∑ i, θ i • MvPolynomial.X (a, i)
  have degree_φ (a) : (φ a).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_smul_le ..).trans (totalDegree_X _).le
  obtain rfl : π = fun v a ↦ eval (algebraMap k₀ k ∘ v) (φ a) := by
    ext
    simp [hπ, φ, Algebra.smul_def, mul_comm]
  -- The variety is geometrically irreducible. Take the image under `φ` of its base change to `k`,
  -- with the generic point `w`.
  have : IsIntegrallyClosedIn k₀ K :=
    (dense.mono (σ.mono (by omega)) points).isIntegrallyClosedIn top family
  have finite : Algebra.EssFiniteType k₀ K := .of_adjoin_eq_top (finite_range z) top
  obtain ⟨L, _, _, _, _, j, base : IsFieldBaseChange k j⟩ := exists_isFieldBaseChange k₀ K k
  let w (a) := aeval (j ∘ z) (φ a)
  have linear : range w ⊆ Submodule.span k (range (j ∘ z)) := range_subset_iff.2 fun a ↦ by
    simpa [w, φ] using Submodule.sum_smul_mem _ θ fun i _ ↦
      Submodule.subset_span (mem_range_self (f := j ∘ z) (a, i))
  have cut : IsCutOutInDegree b (rationalPoints k w) :=
    isCutOutInDegree_rationalPoints (family.image j) linear ((σ.mono (by omega)).trans hb)
  -- It lies in `X`, since the image of `B` does and is dense on it.
  have dense_w : IsDenseUpToDegree k g w X := by
    refine .mono ?_ le_rfl on_X.image_subset
    simpa only [image_image] using! (dense.baseChange j).polynomialImage degree_φ
      (by simpa using σ.strictMono.le_apply.trans' (by omega))
  -- A quotient of general type would descend to `k₀`, but the rational points `B` are dense.
  have : IsAlgClosure k₀ k := ⟨‹_›, ‹_›⟩
  have no_quotient : ¬ HasGeneralTypeQuotient k L := fun quotient ↦
    not_isDenseUpToDegree_of_hasGeneralTypeQuotient top few family rational hσ
      (base.hasGeneralTypeQuotient finite quotient) (dense.mono le_rfl points)
  exact ⟨rationalPoints k w, fun v hv ↦ ((points hv).out.baseChange j).aeval φ,
    dense_w.rationalPoints_subset h, cut, L, _, _, w, rfl, no_quotient⟩

/-- **Uniform cover by subvarieties that dominate no variety of general type.** Let `k` be an
algebraic closure of a field `k₀` such as `ℚ` or `ℚ(t)` (`rational`). Let `Ω ⊆ k` span a space of
dimension at most `g` over `k₀`, as a number field of degree at most `g` does over `ℚ`. Let
`X ⊆ kᴺ`, with `N ≤ g`, be the zero set of polynomials of degree at most `g` (`IsCutOutInDegree`),
and let `b ≥ ack 9 (g + 1)`. Then the points of `X` with coordinates in `Ω`
lie in at most `b` irreducible subvarieties of `X`, each defined in degree at most `b` and
dominating no variety of general type and positive dimension (`HasLangDimensionZero`). -/
theorem exists_cover_dominatesNoGeneralType (hb : ack 9 (g + 1) ≤ b) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ b ∧ points Ω X ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, Z ⊆ X ∧ IsCutOutInDegree b Z ∧ HasLangDimensionZero Z := by
  -- Bounds are terms `σ s = ack 8 s`. The last level `u` exceeds `g` by `2020` for each step of
  -- an induction on the dimension.
  let σ := GrowthScale.ackermann 7 (by norm_num)
  have hσ : σ.Absorbs (ack 7) := GrowthScale.absorbs_ackermann _
  have absorbs := hσ.id_of_ack
  let u := g + 2 + 2020 * (g * g + 1)
  have u_le : σ u ≤ b := hb.trans' (Growth.ack_le_ack_succ_of_le_mul_sq (by lia))
  -- The span of `Ω` has a basis of `n ≤ g` numbers `θ i`.
  have := Module.rank_lt_aleph0_iff.1 (hΩ.trans_lt Cardinal.natCast_lt_aleph0)
  let n := finrank k₀ (Submodule.span k₀ Ω)
  have few : n ≤ g := finrank_le_of_rank_le hΩ
  let θ := finBasis k₀ (Submodule.span k₀ Ω)
  -- Let `π v` be the point with the coefficients `v` over `k₀`. The `v` with `π v ∈ X` fall into
  -- few parts `B` that are dense on small varieties over `k₀`.
  let π (v : Fin N × Fin n → k₀) (a : Fin N) : k := ∑ i, v (a, i) • θ i
  have card_le : Fintype.card (Fin N × Fin n) ≤ σ.dim (g + 2) := by simpa using by small
  obtain ⟨𝒬, few_𝒬 : 𝒬.encard ≤ σ u, cover : ⋃₀ 𝒬 = π ⁻¹' X, pieces⟩ :=
    hasDenseCover (π ⁻¹' X) card_le (by simpa using by grw [card, few])
  have image (B) (hB : B ∈ 𝒬) :
      ∃ Z, MapsTo π B Z ∧ Z ⊆ X ∧ IsCutOutInDegree b Z ∧ HasLangDimensionZero Z := by
    obtain ⟨t, t_ge : t ≥ g + 2, t_le : t + 2000 ≤ u, K, _, _, z, top, family, points, dense⟩ :=
      pieces B hB
    exact exists_mapsTo_hasLangDimensionZero rational h hσ top (σ.le_size_of_le_dim card_le t_ge)
      family points dense (by omega) ((σ.mono t_le).trans u_le) (fun _ _ ↦ rfl)
      ((subset_sUnion_of_mem hB).trans cover.le)
  choose! Z maps members using image
  refine ⟨Z '' 𝒬, by grw [encard_image_le, few_𝒬, u_le], fun y ⟨on_X, mem⟩ ↦ ?_,
    forall_mem_image.2 members⟩
  -- A point `y` has a coefficient vector `v`, which lies in some part.
  choose v eq using fun a ↦ θ.mem_submodule_iff'.1 (Submodule.subset_span (mem a))
  obtain rfl : π v.uncurry = y := funext fun a ↦ (eq a).symm
  obtain ⟨B, hB, mem_B⟩ := cover.ge on_X
  exact ⟨Z B, ⟨B, hB, rfl⟩, maps B hB mem_B⟩

/-- **A variety with dense points over one `Ω` dominates no variety of general type.** With the
hypotheses of the cover, let `X` lie on the variety with generic point `w`, and let its points over
`Ω` be dense there up to degree `ack 9 (g + 2)`: each hypersurface of at most this degree through
them contains `w`. Then `X` is a member of the cover, so it has Lang dimension zero. -/
theorem hasLangDimensionZero_of_isDenseUpToDegree (on : X ⊆ rationalPoints k w)
    (dense : IsDenseUpToDegree k (ack 9 (g + 2)) w (points Ω X)) : HasLangDimensionZero X := by
  -- Some member of the cover is dense at `w`, so it is all of `X`.
  let b := ack 9 (g + 1)
  obtain ⟨𝒵, few : 𝒵.encard ≤ b, cover, members⟩ :=
    exists_cover_dominatesNoGeneralType rational hΩ card h le_rfl
  have sq_le : b * b ≤ ack 9 (g + 2) := (GrowthScale.ackermann 8 (by norm_num)).mul_le le_rfl le_rfl
  obtain ⟨Z, hZ, dense_Z : IsDenseUpToDegree k b w Z⟩ :=
    (dense.mono sq_le cover).exists_mem_of_sUnion few
  obtain ⟨inside, cut, zero⟩ := members Z hZ
  rwa [(on.trans (dense_Z.rationalPoints_subset cut)).antisymm inside]

end Cover

/-- **Uniform Bombieri–Lang over number fields.** Let `z` be the generic point of a variety of
general type and positive dimension over a number field `F`, and let the bounds `σ s` grow so fast
that `ack 9 (σ s) ≤ σ.dim (s + 1)`. Let `σ s` bound the degree of `F`, the
number of coordinates and the degrees of their equations over independent parameters (`small`). Then
the points over `F` lie on a hypersurface of degree at most `σ (s + 90)` that does not contain the
variety. General type is `IsOfLogGeneralType`, with the empty boundary. The proof applies
the last theorem to `k₀ = ℚ` and `Ω = F`. Precisely, `small` bounds the number of coordinates by
`σ.dim s`; this second sequence of the scale is at most `σ`, and equal to it on the Ackermann
scales. -/
theorem not_isDenseUpToDegree_of_numberField {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] (dim : Algebra.trdeg F K ≠ 0) (hσ : σ.Absorbs (ack 9))
    (degree_le : finrank ℚ F ≤ σ s) (card : N ≤ σ s) {z : Fin N → K} (top : adjoin F (range z) = ⊤)
    (small : IsSmallFamily σ s (univ : Set F) (range z)) (big : IsOfLogGeneralType F K) :
    ¬ IsDenseUpToDegree F (σ (s + 90)) z (rationalPoints F z) := fun dense ↦ by
  -- Let `w` be the generic point of the variety over an algebraic closure `k`. It is of general
  -- type.
  let k := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ k := .trans ℚ F k
  have := big.fg
  obtain ⟨L, _, _, _, _, j, base : IsFieldBaseChange k j⟩ := exists_isFieldBaseChange F K k
  let w := j ∘ z
  have generates : adjoin k (range w) = ⊤ :=
    (adjoin_range_comp_of_adjoin_eq_top j top).trans base.adjoin_range
  -- Its points over the image `Ω` of `F` are dense, also for polynomials over `k`.
  let Ω := (IsScalarTower.toAlgHom ℚ F k).toLinearMap.range
  have rank_le : Module.rank ℚ (Submodule.span ℚ (Ω : Set k)) ≤ σ (s + 70) := by
    rw [Submodule.span_eq]
    grw [rank_range_le, ← finrank_eq_rank, Nat.cast_le]
    small
  have cut : IsCutOutInDegree (σ (s + 70)) (rationalPoints k w) :=
    isCutOutInDegree_rationalPoints (small.image j) Submodule.subset_span le_rfl
  have absorbed : ack 9 (σ (s + 70) + 2) ≤ σ.dim (s + 73) := hσ (s + 72) _ (by small)
  have among : (algebraMap F k ∘ ·) '' rationalPoints F z ⊆ points Ω (rationalPoints k w) :=
    forall_mem_image.2 fun y hy ↦ ⟨hy.out.baseChange j, fun _ ↦ mem_range_self _⟩
  -- So it has Lang dimension zero. But its function field `L` is of general type.
  have zero : HasLangDimensionZero (rationalPoints k w) :=
    hasLangDimensionZero_of_isDenseUpToDegree Rat.specializesToRat rank_le (by small) cut
      subset_rfl ((dense.baseChange j).mono (by small) among)
  have point : Algebra.IsAlgebraic k L :=
    zero.isAlgebraic (vanishingIdeal_setOf_specializesOver k w)
      ((equivOfEq generates).trans topEquiv).symm.toAlgHom
      (big.imp fun _ ↦ (base.hasBigPluricanonicalSystem_iff big.fg).2)
  exact dim (base.trdeg_eq.symm.trans trdeg_eq_zero)

end Uniform
