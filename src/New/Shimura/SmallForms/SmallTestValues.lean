import Lib.Automorphic.BailyBorel.EtaleLocus
import Lib.Automorphic.Degree.HeckeOrbit
import Lib.Automorphic.HeckeTranslate
import Lib.Growth.Exponential
import Lib.LinearAlgebra.Subspace.EchelonBasis
import New.Shimura.SmallForms.SmallBase

/-!
# Test points and small test values

This file normalises a basis of the cusp forms of one weight by their values at rational translates
of a special point, a substitute for `q`-expansions; the result is the hypothesis of `Main`. The
datum `D` is a Lie algebra over `ℤ` with a special base point `y₀` of its hermitian symmetric
domain, both bounded (`HasSmallSpecialBasePoint`). Bounds are terms `τ s` or `σ s` of a fast growing
sequence (`GrowthScale`) whose companion `τ.dim` grows exponentially at each step
(`DimAbsorbs (2 ^ ·)`), and *small* means at most `τ (s + c)` for an absolute constant `c`. The cusp
forms are the forms of bounded Petersson norm (`boundedForms`).

A set `W` of rational automorphisms *detects* a space of forms if only the zero form vanishes at
all *test points* `α y₀`, `α ∈ W` (`heckeValue`, `DetectsForms`). Those of small denominator detect
the forms of small weight and index (`HasSmallSpecialBasePoint.detectsForms`), as such a form
divides a cusp form that is nearly largest at a point close to a test point. Main result
(`HasSmallSpecialBasePoint.exists_hasSmallTestValues`): for a group of small index that is trivial
modulo `3`, and a small weight with `IsLargeWeight`, some basis of the cusp forms embeds the
quotient and has *small test values*: at test points that detect the cusp forms its values are
algebraic, of degree and logarithmic height at most `2 ^ τ (s + c)`. The proof takes the basis dual
to some test points, which has the values `0` and `1` there. The property survives when few cusp
forms with small values are adjoined (`HasSmallTestValues.sumElim`).
-/

open Matrix Set Size

namespace HermitianDatum

variable {n k w : ℕ} {D : HermitianDatum n} {Γ Λ : Subgroup D.aut} {σ τ : GrowthScale} {s u : ℕ}
  {κ : Type} [Fintype κ] {θ : (Fin n → ℝ) → κ → ℂ} {f : (Fin n → ℝ) → ℂ} {α : GL (Fin n) ℚ}

/-! ### Test points -/

variable (D k) in
/-- The value `(f ∣ α)(y₀)` at the base point of the translate of `f`, in weight `k`, by the
rational matrix `α`. For an automorphism `α` it is `f(α y₀)` divided by the `k`-th power of the
factor of automorphy. These numbers take the place of Fourier coefficients. -/
noncomputable abbrev heckeValue (f : (Fin n → ℝ) → ℂ) (α : GL (Fin n) ℚ) : ℂ :=
  D.slash k (α.1.map (↑)) f D.base

theorem heckeValue_one : D.heckeValue k f 1 = f D.base := by
  simp [heckeValue, slash_one base_mem_domain]

/-- The values of a translate are values, as `(f ∣ β) ∣ α = f ∣ β α`. -/
theorem heckeValue_slash (hα : α ∈ D.rationalGroup) (β : GL (Fin n) ℚ) :
    D.heckeValue k (D.slash k (β.1.map (↑)) f) α = D.heckeValue k f (β * α) := by
  rw [heckeValue, slash_slash hα base_mem_domain, ← map_mul_ratCast, ← Units.val_mul]

/-- **Forms have few values.** Let the functions `θ_i`, `i : κ`, have the weights `d_i` for a group
`Γ` of index at most `τ s`, and let the rank `n` be at most `τ.dim s`. The set `A` of all numbers
`(θ_i ∣ α)(y₀)` (`heckeValue`), for all `i` and all rational automorphisms `α` of denominator at
most `τ s`, is finite with at most `τ (s + 5) * #κ` elements. -/
theorem finite_heckeValues [Γ.FiniteIndex] (hΓ : Γ.index ≤ τ s) (dim_le : n ≤ τ.dim s) {d : κ → ℕ}
    (hθ : ∀ i, D.HasWeight Γ (d i) (θ · i)) :
    let A := ⋃ α ∈ D.autDenLE (τ s), range fun i ↦ D.heckeValue (d i) (θ · i) α
    A.Finite ∧ A.ncard ≤ τ (s + 5) * Fintype.card κ := by
  -- The value at `α` depends on the coset `Γ α` only, and few matrices `β` represent these.
  intro A
  obtain ⟨R, -, few, represents⟩ := exists_eqOn_slash hΓ dim_le
  let values : R × κ → ℂ := fun (β, i) ↦ D.heckeValue (d i) (θ · i) β
  have subset : A ⊆ range values := iUnion₂_subset fun α hα ↦ range_subset_iff.2 fun i ↦
    (represents α hα).elim fun β same ↦ ⟨(β, i), same (hθ i) base_mem_domain⟩
  refine ⟨(finite_range _).subset subset, ?_⟩
  grw [ncard_le_ncard subset, ncard_range_le_card, Fintype.card_prod, Fintype.card_coe, few]

variable (D) in
/-- The set `W` of rational matrices *detects* the members of a space `V` of forms of weight `k`: an
`f ∈ V` with `(f ∣ α)(y₀) = 0` for all `α ∈ W` is zero on the domain. For automorphisms `α` this
says that a form is determined by its values at the points `α y₀`. -/
def DetectsForms (V : Submodule ℂ ((Fin n → ℝ) → ℂ)) (k : ℕ) (W : Set (GL (Fin n) ℚ)) :
    Prop :=
  ∀ f ∈ V, (∀ α ∈ W, D.heckeValue k f α = 0) → D.restrict f = 0

/-- Let `W` detect the forms of weight `k + l`, and let `β ≠ 0` be a form of weight `l`. The test
points at which `β` does not vanish detect the forms of weight `k`. -/
theorem DetectsForms.sep_ne_zero {l W β}
    (detects : D.DetectsForms (D.automorphicForms Γ (k + l)) (k + l) W)
    (hβ : β ∈ D.automorphicForms Γ l) (ne : D.restrict β ≠ 0) :
    D.DetectsForms (D.automorphicForms Γ k) k {α ∈ W | D.heckeValue l β α ≠ 0} := fun f hf zero ↦ by
  -- The form `f β` vanishes at all test points, so it is zero. Cancel `β` in the
  -- integral domain of holomorphic functions.
  have product : D.restrict (f * β) = 0 := detects _ (mul_mem_automorphicForms hf hβ) fun α hα ↦ by
    rw [heckeValue, slash_mul_slash]
    exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne ↦ zero α ⟨hα, ne⟩)
  let F : D.holomorphic := ⟨_, restrict_mem_holomorphic.2 hf.1.1⟩
  let B : D.holomorphic := ⟨_, restrict_mem_holomorphic.2 hβ.1.1⟩
  have cancel : F * B = 0 := Subtype.ext product
  rw [mul_eq_zero_iff_right (Subtype.coe_ne_coe.1 ne)] at cancel
  exact congrArg Subtype.val cancel

/-- **Test points.** Let the term `τ s` of a fast growing sequence bound the Lie algebra and its
base point `y₀`, a point with complex multiplication (`HasSmallSpecialBasePoint`), and let `τ.dim`
grow exponentially at each step (`hτ`). A form of weight at most `τ s` for a group of index at most
`τ s` is zero if it vanishes at all `α y₀`, with `α` a rational automorphism of denominator at most
`τ (s + 700)`. -/
theorem HasSmallSpecialBasePoint.detectsForms (base : D.HasSmallSpecialBasePoint τ s)
    (hτ : τ.DimAbsorbs (2 ^ ·)) [Γ.FiniteIndex] (hΓ : Γ.index ≤ τ s) (hw : w ≤ τ s) :
    D.DetectsForms (D.automorphicForms Γ w) w (D.autDenLE (τ (s + 700))) := by
  intro f hf zero
  by_contra ne
  obtain ⟨α, hα, α_ne⟩ := exists_apply_mulVec_ne_zero base.sizeIn
    ⟨base_mem_domain, base.sizeLE.norm_base_le⟩ hτ hΓ hf hw ne
  exact div_ne_zero α_ne (pow_ne_zero w (hα.1.automorphyFactor_ne_zero base_mem_domain))
    (zero α (autDenLE_mono (by small) hα))

variable (D) in
/-- The cusp forms `θ_i` of weight `k` have *small test values*: their values are algebraic, of
bounded degree and height, at `y₀` and at enough points `w y₀` to determine a cusp form. This
normalises the `θ_i` arithmetically, as algebraic Fourier coefficients do for modular forms. The
bound on the values leaves room for more forms than a basis with the values `0` and `1`. The
structure also holds the standing bounds. The term `σ s` of a fast growing sequence bounds the Lie
algebra and its special base point `y₀` (`HasSmallSpecialBasePoint`). The `θ_i` span the cusp forms
and embed `Λ \ X` in projective space, and `σ s` bounds their weight and number and the index of `Λ`
(`IsEmbeddingOfSizeLE`). -/
structure HasSmallTestValues (Λ : Subgroup D.aut) (k : ℕ) (θ : (Fin n → ℝ) → κ → ℂ)
    (σ : GrowthScale) (s : ℕ) :
    Prop extends D.HasSmallSpecialBasePoint σ s, D.IsEmbeddingOfSizeLE Λ k (σ s) θ where
  /-- The companion sequence `σ.dim`, which bounds the rank, grows exponentially at each step. -/
  dimAbsorbs : σ.DimAbsorbs (2 ^ ·)
  /-- The values `θ_i(y₀)` are roots of nonzero integer polynomials of degree and logarithmic height
  at most `σ.exp 2 s = 2 ^ σ s`. -/
  base_mem_smallPolyRoots (i) : θ D.base i ∈ smallPolyRoots (σ.exp 2 s) ∅
  /-- The cusp forms are detected by those automorphisms `w` of denominator at most `σ s` for which
  all values `(θ_i ∣ w)(y₀)` are roots of such polynomials. -/
  detects : D.DetectsForms (D.boundedForms Λ k) k {w ∈ D.autDenLE (σ s) |
    ∀ i, D.heckeValue k (θ · i) w ∈ smallPolyRoots (σ.exp 2 s) ∅}

namespace HasSmallTestValues

variable (hθ : D.HasSmallTestValues Λ k θ σ s)
include hθ

/-- The property passes to later terms of the scale. -/
theorem mono (le : s ≤ u) : D.HasSmallTestValues Λ k θ σ u :=
  { hθ.toIsEmbeddingOfSizeLE.mono (σ.mono le), hθ.toHasSmallSpecialBasePoint.mono le, hθ with
    base_mem_smallPolyRoots i := mem_smallPolyRoots_of_le (hθ.base_mem_smallPolyRoots i) le
    detects f hf zero := hθ.detects f hf fun w ⟨hw, small⟩ =>
      zero w ⟨autDenLE_mono (σ.mono le) hw, fun i ↦ mem_smallPolyRoots_of_le (small i) le⟩ }

/-- **Adjoining forms.** Let `η_i` be further cusp forms whose values `(η_i ∣ w)(y₀)` at the base
point `y₀` are algebraic, of degree and logarithmic height at most `2 ^ σ u`, for all rational
automorphisms `w` of denominator at most `σ s`, where `u ≥ s`. If there are at most `σ u` forms in
all, then `η` and `θ` together, numbered by any bijection `c`, have small test values with the bound
`σ u`. -/
theorem sumElim {ι ν : Type} [Fintype ν] {η : (Fin n → ℝ) → ι → ℂ} (c : ν ≃ ι ⊕ κ) (le : s ≤ u)
    (mem : ∀ i, (η · i) ∈ D.boundedForms Λ k) (card_le : Fintype.card ν ≤ σ u)
    (values : ∀ i, ∀ w ∈ D.autDenLE (σ s),
      D.heckeValue k (η · i) w ∈ smallPolyRoots (σ.exp 2 u) ∅) :
    D.HasSmallTestValues Λ k (fun y ↦ (η y ⊕ᵥ θ y) ∘ c) σ u := by
  -- The larger family `f` spans the cusp forms too.
  let f (y) := η y ⊕ᵥ θ y
  have cusp : ∀ j, (f · j) ∈ D.boundedForms Λ k := Sum.rec mem hθ.mem_boundedForms
  have spans : D.SpansCuspForms Λ k (f · ∘ c) := .of_comp (c.symm ∘ .inr)
    (by simpa [f, Function.comp_def] using hθ.toSpansCuspForms) (cusp <| c ·)
  -- Where the values of `θ` are small, all values are.
  have small {w} (hw : w ∈ D.autDenLE (σ s))
      (old : ∀ j, D.heckeValue k (θ · j) w ∈ smallPolyRoots (σ.exp 2 s) ∅) :
      ∀ j, D.heckeValue k (f · j) w ∈ smallPolyRoots (σ.exp 2 u) ∅ :=
    Sum.rec (values · w hw) fun j ↦ mem_smallPolyRoots_of_le (old j) le
  exact { spans, hθ.mono le with
    card_le
    base_mem_smallPolyRoots j := by
      simpa only [heckeValue_one] using! small (one_mem_autDenLE (σ.one_le s))
        (by simpa only [heckeValue_one] using hθ.base_mem_smallPolyRoots) (c j)
    detects g hg zero := hθ.detects g hg fun w ⟨hw, old⟩ =>
      zero w ⟨autDenLE_mono (σ.mono le) hw, (small hw old <| c ·)⟩ }

end HasSmallTestValues

/-- **A basis with small test values.** Let the term `τ s` of a fast growing sequence bound the Lie
algebra and its base point, and let `τ.dim` grow exponentially at each step (`hτ`). Let `Γ` consist
of elements congruent to `1` modulo `3`, and let `τ s` bound its index and a weight `w` with
`IsLargeWeight w`. Then some basis of the cusp forms of weight `w` embeds `Γ \ X` with size at most
`τ (s + 700)`, and has algebraic values of size `2 ^ τ (s + 700)` at points that determine a cusp
form (`HasSmallTestValues`). The proof takes the basis dual to some test points, with the values `0`
and `1`. -/
theorem HasSmallSpecialBasePoint.exists_hasSmallTestValues (base : D.HasSmallSpecialBasePoint τ s)
    (hτ : τ.DimAbsorbs (2 ^ ·)) (large : D.IsLargeWeight w) (three : Γ ≤ D.congruenceSubgroup 3)
    [Γ.FiniteIndex] (hΓ : Γ.index ≤ τ s) (hw : w ≤ τ s) :
    ∃ (r : ℕ) (z : (Fin n → ℝ) → Fin r → ℂ),
      D.HasSmallTestValues Γ w z τ (s + 700) ∧ D.IsFormBasis Γ w z := by
  -- The functionals `ℓ α : f ↦ (f ∣ α)(y₀) = j(α, y₀) ^ (-w) f(α y₀)` separate the cusp forms.
  have := finite_cuspFormSpace Γ w
  let ℓ (α : D.autDenLE (τ (s + 700))) : Module.Dual ℂ (D.cuspFormSpace Γ w) :=
    (D.automorphyFactor ((α.1.1.map (↑)).map Complex.ofReal) D.base ^ w)⁻¹ •
      LinearMap.proj ⟨_, α.2.1.mapsTo base_mem_domain⟩ ∘ₗ (D.cuspFormSpace Γ w).subtype
  have value (α f hf) : D.heckeValue w f α.1 = ℓ α ⟨D.restrict f, hf⟩ :=
    div_eq_inv_mul ..
  have separates (F) (zero : ∀ α, ℓ α F = 0) : F = 0 := by
    obtain ⟨_, f, hf, rfl⟩ := F
    exact Subtype.ext <| base.detectsForms hτ hΓ hw f (boundedForms_le_automorphicForms hf)
      fun α hα => (value ⟨α, hα⟩ f _).trans (zero _)
  -- So some of them are the coordinates of a basis `B`, and we may include `ℓ 1` unless it is zero.
  let one : D.autDenLE (τ (s + 700)) := ⟨1, one_mem_autDenLE (τ.one_le _)⟩
  let S := {φ | φ = ℓ one ∧ ℓ one ≠ 0}
  have independent : LinearIndepOn ℂ id S := by
    by_cases zero : ℓ one = 0 <;> simp [S, zero]
  obtain ⟨B, included : S ⊆ range B.coord, coord : range B.coord ⊆ range ℓ⟩ :=
    (Module.finBasis ..).exists_range_coord_subset separates independent
      fun _ h ↦ ⟨one, h.1.symm⟩
  obtain ⟨z, basis, eq : ∀ j, D.restrict (z · j) = B j⟩ := exists_isFormBasis_restrict_eq B
  -- At `y₀` and at the points of the coordinates the values of the basis are `0` and `1`.
  have small (α) (h : ℓ α = 0 ∨ ℓ α ∈ range B.coord) (j) :
      D.heckeValue w (z · j) α ∈ smallPolyRoots (τ.exp 2 (s + 700)) ∅ := by
    have zero_or_one : ℓ α (B j) ∈ ({0, 1} : Set ℂ) := by
      obtain zero | ⟨i, coord⟩ := h
      · simp [zero]
      · simp [← coord, Finsupp.single_apply, em']
    simpa only [value _ _ (eq j ▸ (B j).2), eq] using
      pair_subset zero_mem_smallPolyRoots one_mem_smallPolyRoots zero_or_one
  -- The weight is large, so the basis embeds the quotient; `small` raises bounds to later terms.
  have embedding : D.IsEmbeddingOfSizeLE Γ w (τ (s + 700)) z :=
    (basis.isEmbeddingOfSizeLE base.discrLE large three (by small) (by small)).mono (by small)
  refine ⟨_, z, { embedding, base.mono le_self_add with
    dimAbsorbs := hτ
    base_mem_smallPolyRoots := by
      simpa only [one, heckeValue_one] using
        small one (or_iff_not_imp_left.2 fun ne => included ⟨rfl, ne⟩)
    detects f hf zero := ?_ }, basis⟩
  -- A cusp form that vanishes at the points of the coordinates has the coordinates zero.
  let F : D.cuspFormSpace Γ w := ⟨D.restrict f, f, hf, rfl⟩
  have vanishes : F = 0 := B.forall_coord_eq_zero_iff.1 fun i => by
    obtain ⟨α, eq : ℓ α = B.coord i⟩ := coord (mem_range_self i)
    calc B.coord i F = D.heckeValue w f α.1 := by rw [← eq, value α f F.2]
      _ = 0 := zero _ ⟨α.2, small _ (.inr ⟨i, eq.symm⟩)⟩
  exact congrArg Subtype.val vanishes

end HermitianDatum
