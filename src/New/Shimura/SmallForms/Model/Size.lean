import Lib.Optimal.FormModel.Rigidity
import New.Shimura.SmallForms.SmallBase
import Lib.Hermitian.Model.TowerProduct
import Lib.Optimal.ArithmeticQuotient.Recenter
import Lib.Optimal.Complexity.Small

/-!
# The size of a projective model

This file defines `Model.SizeLE`, the standing hypothesis of the effective results on Shimura
varieties up to the Zilber–Pink theorem. The hermitian symmetric domain `X = D.domain` is given by a
Lie algebra `𝔤` over `ℤ` and a base point of `X ⊆ 𝔤_ℝ`. A *model* `P` embeds its
quotient by an arithmetic group `Γ` in projective space, by holomorphic functions `θ_i` on `X` with
`θ(γ y)` proportional to `θ(y)`; its `cone` is the set of the nonzero multiples of the `θ(y)`. It
has *size* `g` if `g` bounds the structure constants of `𝔤`, the base point, the index of `Γ`, the
number and the growth of the `θ_i`, and the degrees and logarithmic heights of polynomials that
describe the cone. The factor of proportionality is arbitrary, so the `θ_i` need not be automorphic
forms of a weight `k`; a *small model* (`Model.IsSmall`) is in addition made of normalised cusp
forms. Bounds are terms `σ s` of a fast growing sequence (`GrowthScale`), and `σ.Absorbs id` says
that a term may serve as an exponent one step later.

Results: if `σ.Absorbs id`, the Segre product of two models of size `σ s` has size `σ (s + 100)`
(`Model.SizeLE.prod`);
a model by forms has bounded size if its datum, index, weight and local equations are bounded
(`Model.sizeLE_of_mem_automorphicForms`); and locally any model of bounded size is a linear
projection of the cusp forms of a large weight (`Model.SizeLE.exists_imageSpan_eq`), which
compares it with a small model. Used in `Model.Values`, `CanonicalTower`, `ZilberPink` and
`New.Period`.
-/

open Matrix Set Size

noncomputable section

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'}
    {σ : GrowthScale} {s t k g g' : ℕ}
  {P : D.Model}

/-! ### Models of bounded size and their products -/

variable (P) in
/-- All data of the model `P` of `Γ \ X` have size at most `g`: the datum with its base
point and the index of `Γ` (`IsSmallQuotient`), the number of coordinates, their order of growth
and the affine cone over the image. An example is given by the theta nulls on Siegel space
(`Siegel.sizeLE_model`). The last field concerns the image alone; it follows, with a larger bound,
from `QuasiProjectiveModel.SizeLE`, which asks for local equations. -/
structure Model.SizeLE (g : ℕ) : Prop extends D.IsSmallQuotient P.Γ g where
  /-- The number of coordinates. -/
  card_le : Fintype.card P.κ ≤ g
  /-- Each coordinate is holomorphic and `O((1 + ‖y‖) ^ g)`. -/
  mem_growthLE : ∀ i, (P.θ · i) ∈ D.growthLE g
  /-- The cone over the image is constructible of size `g`. Take the integer polynomials of degree
  at most `g` and `ℓ¹`-norm at most `2 ^ g`, evaluated at the coordinates of a point and at
  algebraic numbers with equations of this size. Whether the point lies on the cone depends only on
  which of them vanish. An example is the set `x₀ x₂ = √2 x₁²`, `x₀ ≠ 0`, with `g = 3`. -/
  isSmallConstructible : IsSmallConstructible g P.cone

theorem Model.SizeLE.mono (h : P.SizeLE g) (le : g ≤ g') : P.SizeLE g' :=
  ⟨h.toIsSmallQuotient.mono le, h.card_le.trans le,
    fun i => growthLE_mono le (h.mem_growthLE i), h.isSmallConstructible.mono le⟩

theorem Model.SizeLE.of_le (h : P.SizeLE (σ s)) (le : s ≤ t) : P.SizeLE (σ t) := h.mono (σ.mono le)

/-- **The size of a Segre product.** If `σ s` bounds the data of two models (`Model.SizeLE`), then
`σ (s + 100)` bounds those of their Segre product. Here `σ` grows so fast (`hσ`) that
`σ s ^ σ s ≤ σ (s + 2)`; the number `100` is not sharp. -/
theorem Model.SizeLE.prod (h : P.SizeLE (σ s)) (hσ : σ.Absorbs id) {P' : D'.Model}
    (h' : P'.SizeLE (σ s)) :
    (P.prod P').SizeLE (σ (s + 100)) where
  sizeLE := (h.sizeLE.prod h'.sizeLE).mono (by small)
  index_le := index_map_prodAut_mem_Icc.2.trans <| by
    small [h.index_le, h'.index_le, h.sizeLE.dim_le, h'.sizeLE.dim_le]
  card_le := by small [h.card_le, h'.card_le]
  mem_growthLE c :=
    growthLE_mono (by small) (mul_mem_growthLE_prod (h.mem_growthLE c.1) (h'.mem_growthLE c.2))
  isSmallConstructible := by
    -- The cone consists of the multiples `z` of the products of points of the two cones.
    let IsMultiple (z : P.κ × P'.κ → ℂ) : Prop :=
      ∃ a ∈ P.cone, ∃ b ∈ P'.cone, ∃ r : ℂ, r ≠ 0 ∧ z = r • fun c => a c.1 * b c.2
    have cone_eq : (P.prod P').cone = {z | IsMultiple z} :=
      (congrArg (coneOver _) domain_prod).trans coneOver_segreMap
    rw [cone_eq]
    -- It suffices that this formula has the same truth value at points `z`, `z'` whose coordinates
    -- satisfy the same small equations over the small numbers.
    refine .of_agree hσ (finite_smallPolyRoots finite_empty) fun G constants z z' same => ?_
    show Agree σ G (s + 100) (IsMultiple z) (IsMultiple z')
    -- Eliminate the quantifiers over `a`, `b` and `r`. Each binds few numbers and costs `11`
    -- levels.
    refine .exists_vector (by small [h.card_le]) fun _ _ a a' _ => .and ?left <|
      .exists_vector (by small [h'.card_le]) fun _ _ b b' _ => .and ?right <|
      .exists_scalar fun _ _ r r' _ => ?equations
    -- The statements `a ∈ P.cone` and `a' ∈ P.cone` agree, as the cone is constructible.
    case left =>
      refine h.isSmallConstructible.agree_mem (by small) ?_ ?_ <;> corresponds
    case right =>
      refine h'.isSmallConstructible.agree_mem (by small) ?_ ?_ <;> corresponds
    -- What is left, `r ≠ 0` and `z c = r * a c.1 * b c.2`, is polynomial in corresponding numbers.
    corresponds

/-! ### Comparison with forms -/

/-- Let the coordinates of the model `P` be forms of weight at most `σ s`. Let `σ s` also bound the
datum and the index (`IsSmallQuotient`) and the local equations of the image
(`QuasiProjectiveModel.SizeLE`, a condition on the image alone). Then `P` has size at most `σ (s +
10)`. -/
theorem Model.sizeLE_of_mem_automorphicForms (forms : ∀ i, (P.θ · i) ∈ D.automorphicForms P.Γ k)
    (quotient : D.IsSmallQuotient P.Γ (σ s)) (hk : k ≤ σ s)
    (size : P.toQuasiProjectiveModel.SizeLE (σ s)) : P.SizeLE (σ (s + 10)) where
  toIsSmallQuotient := quotient.mono (by small)
  card_le := σ.le_size_of_level_le size.card_le le_self_add
  mem_growthLE i :=
    growthLE_mono (by small [quotient.sizeLE.dim_le]) (automorphicForms_le_growthLE k (forms i))
  isSmallConstructible := size.isSmallConstructible.mono (by small)

/-- **Models are linear projections of cusp forms.** Let the model `P`, with coordinates `P.θ`, have
size at most `σ s`, and let a second family `θ` of cusp forms for `P.Γ` span all those of its
weight `k ≥ σ (s + 10)`. There is a family of matrices such that at each point `x` the images of
`θ x` span the line through `P.θ x`: locally the model is a linear projection of `θ`. -/
theorem Model.SizeLE.exists_imageSpan_eq (h : P.SizeLE (σ s)) {κ : Type} [Fintype κ]
    {θ : (Fin n → ℝ) → κ → ℂ} (hθ : D.SpansCuspForms P.Γ k θ) (large : σ (s + 10) ≤ k) :
    ∃ c : D.domain → Matrix P.κ κ ℂ, ∀ x ∈ D.domain, imageSpan c (θ x) = ℂ ∙ P.θ x := by
  -- For each `y` take `v y` with the value `1` at `y` such that the `v y * P.θ_i` are cusp forms,
  -- so combinations of the members of `θ`.
  choose v mem value using fun y : D.domain => P.exists_mul_mem_boundedForms h.mem_growthLE
    (large.trans' (by small [h.sizeLE.dim_le])) y.2
  choose c hc using fun y i => hθ.exists_eq_sum (mem y i)
  refine ⟨fun y => of (c y), fun x hx => ?_⟩
  have eq (y) : of (c y) *ᵥ θ x = v y x • P.θ x := funext fun i => (hc y i x hx).symm
  -- All images lie on the line, and that for `y = x` is `P.θ x`.
  refine Submodule.span_eq_span ?_ ?_
  · exact range_subset_iff.2 fun y => Submodule.mem_span_singleton.2 ⟨_, (eq y).symm⟩
  · exact singleton_subset_iff.2 (Submodule.subset_span ⟨⟨x, hx⟩, by simp [eq, value ⟨x, hx⟩]⟩)

end HermitianDatum
