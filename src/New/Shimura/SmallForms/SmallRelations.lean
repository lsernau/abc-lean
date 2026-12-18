import Lib.Automorphic.FormRing.Cone
import Lib.Automorphic.Meromorphic.Modular
import Lib.Elimination.Ideal.Cramer
import New.Shimura.SmallForms.SmallTestValues

/-!
# Relations between automorphic forms from their values at special points

This file bounds the polynomial relations between automorphic forms in terms of their values. Let
`X` be a hermitian symmetric domain with a special (CM) base point `y₀`, and `Γ` an arithmetic
group. The *values* of a form `f` are the numbers `(f ∣ w)(y₀)` (`heckeValue`), for the rational
automorphisms `w` of `X` of bounded denominator, and a *relation* is a weighted homogeneous
polynomial that vanishes on given forms, like `E₄³ - E₆² - 1728 Δ`. *Small* means of degree and
logarithmic height at most a fixed later term of a fast growing sequence (`GrowthScale`) whose
`s`-th term bounds the Lie algebra, the point `y₀` (`HasSmallSpecialBasePoint`), the index of `Γ`
and the weight of the given forms.

A form for `Γ` of small weight is zero if its values at the `w` of small denominator are
(`detectsForms_mul`, from the file `SmallTestValues`). So the relations of small
degree are the equations of the vectors of values, and by Cramer's rule they are spanned by
relations whose coefficients are small polynomials in the values (`mem_span_relations`); here
*small* refers to a second scale, which also bounds the number of forms. For forms
of one weight that immerse `X` in projective space, these cut out the Zariski
closure of the affine cone over the forms (`isCutOutBy_smallPolysOver`). Main result
(`div_mem_smallPolyRoots`): if forms `f, θ_0, …, θ_N` of one weight, `N = dim X`, have algebraic
values of bounded degree and height and the `t_l = θ_l / θ_0` are algebraically independent, then `f
/ θ_0` has a bounded equation over `ℤ[t]`, like a modular function over `ℤ[j]`. A dimension count
gives a relation, and the values are eliminated from its coefficients. Used in `Main`,
`Deformation.Cones`, `Model.Values` and `IntegralModel.GoodPrimes`.
-/

open Matrix MvPolynomial Set Size

namespace HermitianDatum

variable {n k j s u : ℕ} {D : HermitianDatum n} {κ : Type} {θ : (Fin n → ℝ) → κ → ℂ}
  {Γ : Subgroup D.aut} {σ : GrowthScale} {d : κ → ℕ}

/-- **Relations are read off from values.** Let the rational automorphisms `w` of denominator at
most `B` detect the forms of weight `k j` for `Γ`: a form that vanishes at all points `w y₀` is
zero. Let `θ_i` be forms of weight `k d_i`, and let `F` be homogeneous of degree `j` when the `i`-th
variable has the degree `d_i`. Then `F(θ) = 0` on the domain if and only if `F` vanishes at the
vectors `(θ ∣ w)(y₀)`. -/
theorem DetectsForms.eval_eq_zero_iff {B}
    (detects : D.DetectsForms (D.automorphicForms Γ (k * j)) (k * j) (D.autDenLE B))
    (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ (k * d i)) {F} (hF : IsWeightedHomogeneous d F j) :
    (∀ y ∈ D.domain, eval (θ y) F = 0) ↔
      F ∈ vanishingIdeal ℂ ((fun w i ↦ D.heckeValue (k * d i) (θ · i) w) '' D.autDenLE B) := by
  simp only [mem_vanishingIdeal_iff, forall_mem_image, aeval_eq_eval, heckeValue, ← slash_eval hF]
  have form : (fun y ↦ eval (θ y) F) ∈ D.automorphicForms Γ (j * k) :=
    hF.eval_mem_graded (k := k) fun i ↦ by simpa [mul_comm] using hθ i
  refine ⟨fun zero w hw ↦ ?_,
    fun zero y hy ↦ congrFun (detects _ (mul_comm j k ▸ form) zero) ⟨y, hy⟩⟩
  exact slash_eq_zero (zero _ (hw.1.mapsTo base_mem_domain))

/-- **Relations are spanned by small ones.** Let the rational automorphisms `w` of denominator at
most `B` detect the forms of weight `k j`. Let `θ_i` be forms of weights `k d_i`, and let `A`
contain their values `(θ_i ∣ w)(y₀)`. Let `F(θ) = 0`, with `F` homogeneous of degree `j` when the
`i`-th variable has the degree `d_i`. Then `F` is a complex linear combination of such relations of
degree `j` that are integer polynomials in the variables and in elements of `A`, of degree and
logarithmic height at most `τ (u + 8)`. Here `τ` is a fast growing sequence: `τ u` bounds the total
degree of `F` and `τ.dim u` the number of forms. -/
theorem DetectsForms.mem_span_relations [Fintype κ] {B A} {τ : GrowthScale}
    (detects : D.DetectsForms (D.automorphicForms Γ (k * j)) (k * j) (D.autDenLE B))
    (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ (k * d i))
    (values : ∀ w ∈ D.autDenLE B, ∀ i, D.heckeValue (k * d i) (θ · i) w ∈ A)
    (card : Fintype.card κ ≤ τ.dim u) {F} (hF : IsWeightedHomogeneous d F j)
    (degree : F.totalDegree ≤ τ u) (zero : ∀ y ∈ D.domain, eval (θ y) F = 0) :
    F ∈ Submodule.span ℂ {G ∈ smallPolysOver (τ (u + 8)) A κ |
      G.IsWeightedHomogeneous d j ∧ ∀ y ∈ D.domain, eval (θ y) G = 0} := by
  -- The relations of degree `j` are the equations of the vectors `W` of values. This is a linear
  -- system over `A` for the coefficients, so Cramer's rule gives small solutions.
  let W := (fun w i ↦ D.heckeValue (k * d i) (θ · i) w) '' D.autDenLE B
  have cramer : F ∈ Submodule.span ℂ {G ∈ smallPolysOver (τ (u + 8)) A κ |
      G.support ⊆ F.support ∧ G ∈ vanishingIdeal ℂ W} :=
    mem_span_of_mem_vanishingIdeal (forall_mem_image.2 values) card degree
      ((detects.eval_eq_zero_iff hθ hF).1 zero)
  -- They involve only monomials of `F`, so they are homogeneous of degree `j`, hence relations.
  refine Submodule.span_mono ?_ cramer
  rintro G ⟨small, support, vanishes⟩
  have hG : IsWeightedHomogeneous d G j := hF.of_support_subset support
  exact ⟨small, hG, (detects.eval_eq_zero_iff hθ hG).2 vanishes⟩

namespace HasSmallSpecialBasePoint

/-! Standing hypotheses: `σ s` bounds the Lie algebra, its special point `y₀`, the index of `Γ` and
the weight `k`; the bounds `σ.dim` for the rank and for exponents satisfy
`2 ^ σ.dim r ≤ σ.dim (r + 1)`. -/

variable (base : D.HasSmallSpecialBasePoint σ s) (hσ : σ.DimAbsorbs (2 ^ ·))
  [Γ.FiniteIndex] (hΓ : Γ.index ≤ σ s) (hk : k ≤ σ s)
include base hσ hΓ hk

/-- A form of weight `k j`, `j ≤ σ (s + 216)`, is determined by its values `(f ∣ w)(y₀)` for the
rational automorphisms `w` of denominator at most `σ (s + 920)`. -/
theorem detectsForms_mul (hj : j ≤ σ (s + 216)) :
    D.DetectsForms (D.automorphicForms Γ (k * j)) (k * j) (D.autDenLE (σ (s + 920))) :=
  (base.mono (s.le_add_right 220)).detectsForms hσ (hΓ.trans (by small)) (by small)

/-- The ideal of the affine cone over the forms: the polynomials that vanish at all nonzero
multiples of the vectors `θ(y)`, `y` in the domain. -/
local notation "𝓘" => vanishingIdeal ℂ (coneOver θ (domain D))

/-- **Small equations cut out the cone.** Let `σ s` bound the Lie algebra, its special point `y₀`
and the index of `Γ`. Let `θ_i` be at most `τ.dim u` forms of a weight `k ≤ σ s` that immerse `X` in
projective space: the affine cone over them is the image of a connected open set of dimension
`dim X + 1` under an analytic immersion (`Set.IsImmersed`). Let `A` contain the values
`(θ_i ∣ w)(y₀)`, `w` of denominator at most `σ (s + 920)`, and let `σ (s + 216) ≤ τ u`; equations up
to that degree cut out the closure of the cone. Then so do the equations that are integer
polynomials in the variables and in elements of `A`, of degree and logarithmic height at most
`τ (u + 8)`. Here `τ` is a second fast growing sequence, as there may be many more forms than `σ`
allows. -/
theorem isCutOutBy_smallPolysOver [Fintype κ] {A} {τ : GrowthScale}
    (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ k)
    (values : ∀ w ∈ D.autDenLE (σ (s + 920)), ∀ i, D.heckeValue k (θ · i) w ∈ A)
    (card : Fintype.card κ ≤ τ.dim u) (le : σ (s + 216) ≤ τ u)
    (immersed : (coneOver θ D.domain).IsImmersed (D.dim + 1)) :
    Ideal.IsCutOutBy 𝓘 (smallPolysOver (τ (u + 8)) A κ) := by
  -- The cone is immersed, and its degree `d` is small. So its homogeneous equations of degree at
  -- most `d` cut it out.
  obtain ⟨d, small, degree⟩ := exists_projectsToDegree base.discrLE hΓ hk hθ
  have d_le : d ≤ σ (s + 216) := by small
  have forms : Ideal.IsCutOutBy 𝓘 {F | ∃ j ≤ d, F.IsHomogeneous j} :=
    immersed.isCutOutBy_forms degree
  -- A form of this degree vanishes on the cone if and only if it does on the vectors `W` of values.
  let W := (fun w i ↦ D.heckeValue k (θ · i) w) '' D.autDenLE (σ (s + 920))
  refine forms.smallPolysOver (W := W) (forall_mem_image.2 values) (fun j hj F hF ↦ ?_) card
    (d_le.trans le)
  simpa [W, hF.mem_vanishingIdeal_coneOver_iff] using
    (base.detectsForms_mul hσ hΓ hk (hj.trans d_le)).eval_eq_zero_iff (by simpa) hF

/-- **Forms with small values have small equations**, like a modular function over `ℤ[j]`. Let `f`
and `θ_0, …, θ_N`, `N = dim X`, be forms of one weight for `Γ`, with algebraically independent
ratios `t_l = θ_l / θ_0`. Let their values `(f ∣ w)(y₀)` and `(θ_l ∣ w)(y₀)` be roots of nonzero
integer polynomials of degree and logarithmic height at most `2 ^ σ u`, for all rational
automorphisms `w` of denominator at most `σ (s + 920)`; these `w` determine the forms that occur.
Then `f / θ_0` is a root of a nonzero polynomial over `ℤ[t]` of degree and logarithmic height at
most `2 ^ σ (u + 10)`. The standing hypotheses bound the datum, the index and the weight in terms of
`σ s`, and `u ≥ s + 970` makes `σ u` at least the number of values used. -/
theorem div_mem_smallPolyRoots (hu : s + 970 ≤ u)
    {f} (hf : f ∈ D.automorphicForms Γ k) {θ : (Fin n → ℝ) → Fin (D.dim + 1) → ℂ}
    (hθ : ∀ l, (θ · l) ∈ D.automorphicForms Γ k) (free : AlgebraicIndependent ℂ (D.affineCoord θ))
    (f_values : ∀ w ∈ D.autDenLE (σ (s + 920)), D.heckeValue k f w ∈ smallPolyRoots (σ.exp 2 u) ∅)
    (values : ∀ w ∈ D.autDenLE (σ (s + 920)), ∀ l,
      D.heckeValue k (θ · l) w ∈ smallPolyRoots (σ.exp 2 u) ∅) :
    D.meromorphicOfFun f / D.meromorphicOfFun (θ · 0) ∈
      smallPolyRoots (σ.exp 2 (u + 10)) (range (D.affineCoord θ)) := by
  -- If `θ_0 = 0`, the quotient is `0` by the convention `x / 0 = 0`.
  obtain zero | ne := eq_or_ne (D.meromorphicOfFun (θ · 0)) 0
  · rw [zero, div_zero]
    exact zero_mem_smallPolyRoots
  -- The forms `z = (θ_0, f, θ_1, …, θ_N)` have a relation that is small over their few values.
  -- Divide it by a power of `θ_0` to get an equation for `f / θ_0`, and eliminate the values.
  let z : Option (Option (Fin D.dim)) → (Fin n → ℝ) → ℂ
    | none => (θ · 0)
    | some none => f
    | some (some l) => (θ · l.succ)
  have forms : ∀ i, z i ∈ D.automorphicForms Γ k := by simp [z, Option.forall, hf, hθ]
  have dim_le := base.dim_domain_le
  -- The forms have a homogeneous relation `F` of small degree.
  obtain ⟨j, degree, F, F_ne, hF, zero⟩ : ∃ j ≤ σ (s + 216), ∃ F ≠ 0,
      IsHomogeneous F j ∧ ∀ y ∈ D.domain, eval (z · y) F = 0 :=
    ⟨_, by small, exists_isHomogeneous_eval_eq_zero base.discrLE (by simp) forms⟩
  -- The set `A` of their values consists of few small numbers.
  let A := ⋃ w ∈ D.autDenLE (σ (s + 920)), range fun i ↦ D.heckeValue k (z i) w
  obtain ⟨finite, few⟩ : A.Finite ∧ A.ncard ≤ σ (s + 925) * Fintype.card _ := finite_heckeValues
    (hΓ.trans (by small)) (base.discrLE.mono le_self_add).dim_le fun i ↦ (forms i).2
  have A_small : A ⊆ smallPolyRoots (σ.exp 2 u) ∅ :=
    iUnion₂_subset fun w hw ↦ range_subset_iff.2 fun
      | none => values w hw 0
      | some none => f_values w hw
      | some (some l) => values w hw l.succ
  -- `F` is a combination of relations that are small over `A`, and one of them, `Q`, is not zero.
  have combination : F ∈ Submodule.span ℂ {G ∈ smallPolysOver (σ.exp 2 (s + 228)) A _ |
      G.IsHomogeneous j ∧ ∀ y ∈ D.domain, eval (z · y) G = 0} :=
    (base.detectsForms_mul hσ hΓ hk degree).mem_span_relations (by simpa)
      (fun _ hw _ ↦ mem_biUnion hw (by simp)) (τ := σ.exp 2) (u := s + 220)
      (show _ ≤ σ _ by small) hF (hF.totalDegree_le.trans (σ.le_two_pow_of_le (by small))) zero
  obtain ⟨Q, ⟨Q_small, hQ, Q_zero⟩, Q_ne : Q ≠ 0⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span combination .id F_ne
  -- Read `Q` in the field of meromorphic functions and divide it by `θ_0 ^ j`. This is a relation
  -- between `x = f / θ_0` and the `t_l`.
  let φ := algebraMap ℂ D.Meromorphic
  let Z (i) := D.meromorphicOfFun (z i)
  set x := D.meromorphicOfFun f / D.meromorphicOfFun (θ · 0)
  set t := D.affineCoord θ
  have vanishes : aeval Z Q = 0 :=
    aeval_meromorphicOfFun_eq_zero (isHolomorphic_of_mem_automorphicForms <| forms ·) Q_zero
  have relation : HasSmallRelation (σ.exp 2 (s + 228)) (φ '' A) fun i ↦ Z (some i) / Z none :=
    hasSmallRelation_div_of_isHomogeneous hQ Q_ne Q_small ne vanishes
  -- As the `t_l` are independent, `x` is small over them and `A`. Eliminate `A`.
  have root : x ∈ smallPolyRoots (σ.exp 2 (s + 228)) (φ '' A ∪ range t) :=
    relation.mem_smallPolyRoots free
  have card : (φ '' A).ncard ≤ σ u := by
    grw [ncard_image_le finite, few, ← σ.mono hu]
    small
  exact mem_smallPolyRoots_trans (finite.image φ) card root
    (forall_mem_image.2 fun _ mem ↦ algebraMap_mem_smallPolyRoots (A_small mem))

end HasSmallSpecialBasePoint

end HermitianDatum
