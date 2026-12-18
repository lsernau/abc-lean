import Lib.Automorphic.Jet.GradientPoles
import Lib.Automorphic.Jet.InvariantForm

/-!
# Bounded equations for the Killing products of jets

This file bounds the coefficients of the differential equation that uniformises an arithmetic
quotient `Λ \ X` of a hermitian symmetric domain; through `SmallForms.JetProductPolynomials` they
enter the period bound in step 16 of the overview (*Large orbits*). For `Λ`-invariant meromorphic
coordinates `t` and `∂_k = ∂/∂t_k`, the Killing form `B` identifies `dt_i` with a vector `ξ_i` of
`𝔭⁺ ⊆ 𝔤_ℂ`, the *gradient* of `t_i`. The vector `H = 2 ∑ ∂_i ξ_i` is a grading element,
`[H, ξ_i] = -ξ_i`. The *jets* are the `ξ_i`, `∂_k ξ_i` and `∂_k H`, and their *products* are the
functions `B(v, v')`, `B(v, [v', v''])` and `B(∂_k v, v')` of jets (`jetProducts`): the metric, the
bracket and the flat connection of `𝔤` in the moving vectors. For `𝔰𝔩₂` the gradient `ν(z)` of `z`
is nilpotent and quadratic in `z`, `ξ = t' ν`, `H = 2 ν' + 2 (t'' / t') ν`, and `B(∂H, ∂H)` is `4`
times the Schwarzian derivative of `z` in `t`.

A function has *size* `g` if it is a root of a nonzero polynomial over `ℤ[t]` of degree and
logarithmic height at most `g` (`smallPolyRoots`), and is *small* if `g` is a term `σ (s + c)` of a
fast growing sequence (`GrowthScale`), `σ s` bounding the data and `c` absolute. We assume
`σ r ≤ σ.dim (r + 1)` for all `r` (`Absorbs id`) and `dim X ≤ σ.dim s`. Main result
(`jetProducts_subset_smallPolyRoots`), for `𝔤` without a compact rational factor (`IsFaithful`):
if the products lie in the complex span of boundedly many small invariant functions, they are
small. We assume that `t ∘ δ` is small, for an
automorphism `δ` whose powers approximate all rotations about the base point, like
`z ↦ (2 z + 1) / (2 - z)` at `i`. Idea: for the Gram matrix `G` of the `∂_k H`, `∂_k ξ_i` the change
of coordinates from `t ∘ δ` to `t` gives a small `P` such that `G - Pᵀ (G ∘ δ) P` is small. This
linear system has only one `Λ`-invariant solution: the difference of two is a tensor invariant under
`Λ` and all rotations, hence zero (`Jet.InvariantForm`). So `G` is small, and all products are
polynomials in `G` and its derivatives.
-/

open Matrix Set Size Submodule
open Derivation (jacobian)

namespace HermitianDatum.Chart

open HermitianDatum.Meromorphic

variable {n : ℕ} {D : HermitianDatum n} {c : D.Chart} {σ : GrowthScale} {s : ℕ}
  {t τ : Fin D.dim → D.Meromorphic}

/-- The matrix of the Killing form. -/
local notation "K" => LieLattice.killing (toLieLattice D) (Meromorphic D)
/-- The Killing form `B(x, y)` of two meromorphic functions with values in `𝔤_ℂ`. -/
local notation "B(" x ", " y ")" => x ⬝ᵥ K *ᵥ y
/-- The jets of `t`, meromorphic functions with values in `𝔤_ℂ`: the gradient `ξ_i` at `inl i`,
`∂_k ξ_i` at `inr (k, some i)` and `∂_k H` at `inr (k, none)`. -/
local notation "v" => gradientJet c t
/-- The derivations `∂_k = ∂/∂t_k` of the field of meromorphic functions. -/
local notation "∂" => partialDerivWrt c t
/-- The roots of nonzero polynomials over `ℤ[t]` of degree and logarithmic height at most `σ u`. -/
local notation "𝒮" u:max => smallPolyRoots (GrowthScale.size σ u) (range t)
/-- The indices `(k, none)` of the `∂_k H` and `(k, some i)` of the `∂_k ξ_i`. -/
local notation "I" => Fin (dim D) × Option (Fin (dim D))

/-- The Gram matrix of the jets `∂_k H` and `∂_k ξ_i`: `Sum.inr` selects these jets, and
`Sum.inl none` the products `B(v, v')`. -/
local notation "G" t:max => productMatrix c t Sum.inr (Sum.inl none)

/-- For coordinates `τ` with nonzero Jacobian, the Killing product of a gradient and a jet is small
over `ℤ[t]`, since it is `0` or `-1`. -/
theorem gradient_dotProduct_mem_smallPolyRoots (hτ : (jacobian c.del τ).det ≠ 0) (i b) :
    B(c.gradientJet τ (.inl i), c.gradientJet τ b) ∈ 𝒮 (s + 1) := by
  have constant : B(c.gradientJet τ (.inl i), c.gradientJet τ b) =
      if b = .inr (i, none) then -1 else 0 := gradient_dotProduct_gradientJet hτ i b
  rw [constant]
  split_ifs <;> small

variable (ht : (jacobian c.del t).det ≠ 0) (dim_le : D.dim ≤ σ.dim s)
include ht dim_le

/-- **The Gram matrix bounds all products.** Let `t` be coordinates (`ht`: the Jacobian is not zero)
on a domain of dimension at most `σ.dim s`, where `σ.dim` is the slower sequence that bounds
exponents and numbers of variables; these hypotheses stand from here on. Let the Killing
products of any two of the jets `∂_k H`, `∂_k ξ_i` have size `σ s`. Then all `B(v, v')`,
`B(v, [v', v''])` and `B(∂_k v, v')` for jets `v`, `v'`, `v''` have size `σ (s + 200)`. -/
theorem jetProducts_subset_smallPolyRoots_of_gram (gram : ∀ p q, (G t) p q ∈ 𝒮 s) :
    c.jetProducts t ⊆ 𝒮 (s + 200) := by
  -- Three formulas express the products through the Gram matrix and its derivatives. Sums, products
  -- and derivatives of small functions are small. First, the products with gradients are constants.
  simp only [productMatrix, LieLattice.killingProducts, Matrix.mul_assoc] at gram
  have pair : ∀ a b, B(v a, v b) ∈ 𝒮 (s + 1)
    | .inl i, b => gradient_dotProduct_mem_smallPolyRoots ht i b
    | a, .inl i => D.killing_comm (v a) _ ▸ gradient_dotProduct_mem_smallPolyRoots ht i a
    | .inr p, .inr q => mem_smallPolyRoots_of_le (gram p q) s.le_succ
  -- Write `ξ` for the gradients, `Y` for the other jets and `wedge x y z w` for `B(x ∧ y, z ∧ w)`.
  let ξ (j) := v (.inl j)
  let Y (k o) := v (.inr (k, o))
  let wedge (x y z w : Fin n → D.Meromorphic) := B(x, z) * B(y, w) - B(y, z) * B(x, w)
  -- The derivative of a gradient is a jet, and the first derivatives determine the second ones.
  have derivative (k) : ∀ a b, B(∂ k ∘ v a, v b) ∈ 𝒮 (s + 120)
    | .inl i, b => mem_smallPolyRoots_of_le (pair (.inr (k, i)) b) (by omega)
    | .inr (l, o), b => by
      have formula : B(∂ k ∘ v (.inr (l, o)), v b) =
          (∑ j, (wedge (Y k (some j)) (Y j o) (Y l none) (v b) +
            wedge (Y l (some j)) (Y j none) (Y k o) (v b) -
            ∂ j B(Y k o, Y l none) * B(ξ j, v b))) / if o = none then 2 else 1 :=
        second_deriv_dotProduct ht k l o (v b)
      have deriv_pair (j a b) : ∂ j B(v a, v b) ∈ 𝒮 (s + 23) :=
        partialDerivWrt_mem_smallPolyRoots ht (pair a b) j
      simp only [formula, wedge, ξ, Y]
      split_ifs <;> small
  -- The formulas for `ad ξ_i` and `ad ∂_k u` give the brackets.
  have bracket (b b') : ∀ a, B(v a, ⁅v b, v b'⁆) ∈ 𝒮 (s + 200)
    | .inl i => by
      have formula : B(v (.inl i), ⁅v b, v b'⁆) = ∑ j, wedge (∂ j ∘ ξ i) (ξ j) (v b) (v b') :=
        col_gradient_dotProduct_lie ht i (v b) (v b')
      simp only [formula, wedge, ξ]
      small
    | .inr (k, o) => by
      have formula : B(v (.inr (k, o)), ⁅v b, v b'⁆) =
          ∑ j, wedge (∂ j ∘ Y k o) (ξ j) (v b) (v b') +
            ∑ j, wedge (Y j o) (Y k (some j)) (v b) (v b') :=
        gradientJet_dotProduct_lie ht k o (v b) (v b')
      simp only [formula, wedge, ξ, Y]
      small
  -- These are the three kinds of products.
  rintro _ ⟨⟨(_ | o) | k, a, b⟩, rfl⟩ <;>
    simp only [productMatrix, LieLattice.killingProducts, Matrix.mul_assoc]
  · show B(v a, v b) ∈ 𝒮 (s + 200)
    exact mem_smallPolyRoots_of_le (pair a b) (by omega)
  · show B(v a, ⁅v o, v b⁆) ∈ 𝒮 (s + 200)
    exact bracket o b a
  · show B(∂ k ∘ v a, v b) ∈ 𝒮 (s + 200)
    exact mem_smallPolyRoots_of_le (derivative k a b) (by omega)

variable (hσ : σ.Absorbs id)
include hσ

/-- **The Gram matrix is invariant under `δ` up to small terms.** Let `δ` be an automorphism such
that the `t_i ∘ δ` have size `σ s` over `ℤ[t]` (degree and logarithmic height of an equation). For a
square matrix `M` of functions let `L M` be `M` minus its pull-back `Pᵀ (M ∘ δ) P`, where `P`
changes the coordinates from `t ∘ δ` to `t` (`pullbackForm`). Then the entries of `L M` have size
`σ (s + 300)` in two cases: if those of `M` have size `σ (s + 1)`, and if `M` is the Gram matrix `G`
of the jets, on whose size nothing is assumed. In one variable the second case is the chain rule for
the Schwarzian derivative. The hypothesis `hσ`, which stands from here on, says
`σ r ≤ σ.dim (r + 1)` for all `r`: a size may serve as an exponent one step later. -/
theorem sub_pullbackForm_mem_smallPolyRoots {δ} (hδ : D.IsRealAut δ)
    (pull : ∀ i, compAut D δ (t i) ∈ 𝒮 s) :
    letI L := .id - c.pullbackForm t t δ
    (∀ M, (∀ p q, M p q ∈ 𝒮 (s + 1)) → ∀ p q, L M p q ∈ 𝒮 (s + 300)) ∧
      ∀ p q, L (G t) p q ∈ 𝒮 (s + 300) := by
  -- Let `ξ` and `Y` be the gradients and the other jets for `τ = t ∘ δ`. The matrix for `t` is
  -- `ξ R + Y P`, where `R` and `P` are made of derivatives of the change of coordinates.
  let τ := compAut D δ ∘ t
  have hτ : (jacobian c.del τ).det ≠ 0 := det_jacobian_compAut_ne_zero hδ ht
  have direct (i j) : jacobian (c.partialDerivWrt t) τ i j ∈ 𝒮 (s + 22) :=
    partialDerivWrt_mem_smallPolyRoots ht (pull i) j
  have inverse (i j) : c.partialDerivWrt τ j (t i) ∈ 𝒮 (s + 47) := by
    rw [← Derivation.jacobian_apply, ← inv_jacobian_partialDerivWrt ht hτ]
    exact inv_apply_mem_smallPolyRoots (by small) direct i j
  -- The entries of `frameChange` are the `∂t_i/∂τ_j` and sums of their derivatives along `t_i`.
  have second (i j) : ∂ i (c.partialDerivWrt τ j (t i)) ∈ 𝒮 (s + 69) :=
    partialDerivWrt_mem_smallPolyRoots ht (inverse i j) i
  have frame (o o') : c.frameChange τ t o o' ∈ 𝒮 (s + 140) := by
    cases o <;> cases o' <;> simp [frameChange, JetIndex.withDivergence] <;> small
  let R := of fun j (p : I) ↦ ∂ p.1 (c.frameChange τ t (some j) p.2)
  have rest (j p) : R j p ∈ 𝒮 (s + 162) := partialDerivWrt_mem_smallPolyRoots ht (frame ..) _
  -- An entry of `P` is some `∂τ_i/∂t_j` times an entry of `frameChange`.
  let P := c.tensorChange τ t
  have tensor (p q) : P p q ∈ 𝒮 (s + 150) :=
    mul_mem_smallPolyRoots (mem_smallPolyRoots_of_le (direct ..) (by omega)) (frame ..)
  refine ⟨fun M small p q ↦ ?_, fun p q ↦ ?_⟩
  · -- The entries of `M` are small over `t`, so composed with `δ` they are small over `τ`.
    have pulled (p q) : compAut D δ (M p q) ∈ 𝒮 (s + 50) :=
      mem_smallPolyRoots_of_subset_smallPolyRoots hσ
        ((map_mem_smallPolyRoots_iff (compAut D δ).toRingEquiv.toRingHom.injective).2 (small ..))
        (by simpa [range_subset_iff])
    change (M - Pᵀ * M.map (compAut D δ) * P) p q ∈ _
    small
  -- The products `E` of `ξ` and `Y`, and `F` of `ξ` and `ξ`, are constant. Expand `G`, and note
  -- that `G ∘ δ` is the Gram matrix for `τ`.
  let ξ := c.gradient τ
  let Y := c.jetMatrix τ .inr
  let E := ξᵀ * (K * Y)
  have dual (j p) : E j p ∈ 𝒮 (s + 1) := gradient_dotProduct_mem_smallPolyRoots hτ j (.inr p)
  let F := ξᵀ * (K * ξ)
  have gradients (i j) : F i j ∈ 𝒮 (s + 1) := gradient_dotProduct_mem_smallPolyRoots hτ i (.inl j)
  have jets : c.jetMatrix t .inr = ξ * R + Y * P := jetMatrix_inr_eq hτ ht
  have eq : G t - Pᵀ * (G t).map (compAut D δ) * P =
      Rᵀ * F * R + Pᵀ * Eᵀ * R + Rᵀ * E * P := calc
    _ = (ξ * R + Y * P)ᵀ * K * (ξ * R + Y * P) - Pᵀ * (Yᵀ * K * Y) * P := by
      rw [← productMatrix_pull hδ]
      simp only [productMatrix, LieLattice.killingProducts, jets, Y, τ]
    _ = _ := by
      -- Multiply out; the matrix `K` is symmetric.
      simp only [E, F, transpose_add, transpose_mul, transpose_transpose, D.isSymm_killing.eq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
  refine mem_of_eq_of_mem (congrFun₂ eq p q) ?_
  clear_value R E F P
  small

/-- **The products of jets are small.** Let the coordinates `t` and at most `σ s` functions `g m` of
size `σ s` over `ℤ[t]` be invariant under an arithmetic group `Λ`, and let the complex span of the
`g m` contain the Killing products of jets (`jetProducts`). Let the automorphism `δ` fix the base
point, let the rotations about that point be limits of powers of `δ` (`GeneratesRotations`), and let
the `t_i ∘ δ` have size `σ s`. Then each product has size `σ (s + 600)` over `ℤ[t]`. Standing
hypotheses: the dimension is at most `σ.dim s`, and `σ r ≤ σ.dim (r + 1)` for all `r`. The Lie
algebra has no compact rational factor. -/
theorem jetProducts_subset_smallPolyRoots (faithful : D.IsFaithful)
    {Λ : Subgroup D.aut} [Λ.FiniteIndex] {δ} (hδ : D.GeneratesRotations δ)
    (pull : ∀ i, compAut D δ (t i) ∈ 𝒮 s) {ι : Type} [Fintype ι] (card : Fintype.card ι ≤ σ s)
    {g : ι → D.Meromorphic} (small : ∀ m, g m ∈ 𝒮 s) (spans : c.jetProducts t ⊆ span ℂ (range g))
    (fixes_t : ∀ γ ∈ Λ, compAut D (D.realMatrix γ) ∘ t = t)
    (fixes_g : ∀ γ ∈ Λ, ∀ m, compAut D (D.realMatrix γ) (g m) = g m) :
    c.jetProducts t ⊆ 𝒮 (s + 600) := by
  -- The Gram matrix is a combination of the matrices `X i` with one entry `g m`.
  classical
  let X : I × I × ι → _ := fun (p, q, m) ↦ single p q (g m)
  obtain ⟨a, combination⟩ : ∃ a : _ → ℂ, ∑ i, a i • X i = G t := by
    choose a ha using fun p q ↦ (mem_span_range_iff_exists_fun ℂ).1 <|
      spans (productMatrix_mem_jetProducts (γ := .inr) (.inl none) p q)
    refine ⟨fun (p, q, m) ↦ a p q m, Matrix.ext fun p q ↦ ?_⟩
    simp [X, Matrix.sum_apply, Fintype.sum_prod_type, single_apply, ite_and, ha]
  have entry (i p q) : X i p q ∈ 𝒮 (s + 1) := by
    simp only [X, single_apply]
    split_ifs <;> small
  -- The linear map `L M = M - Pᵀ (M ∘ δ) P` has small values at all these matrices.
  let L := .id - c.pullbackForm t t δ
  obtain ⟨value, gram : ∀ p q, L (G t) p q ∈ 𝒮 (s + 300)⟩ :=
    sub_pullbackForm_mem_smallPolyRoots ht dim_le hσ hδ.toIsRealAut pull
  have free : AlgebraicIndependent ℂ t := Derivation.algebraicIndependent_of_det_ne_zero _ ht
  -- The small linear system `∑ e i • L (X i) = L G` has the solution `a`, so also a small one `e`.
  obtain ⟨e, he, solves⟩ : ∃ e : I × I × ι → ℂ, (∀ i, e i ∈ smallPolyRoots (σ (s + 363)) ∅) ∧
      ∀ p : I × I, ∑ i, e i • L (X i) p.1 p.2 = L (G t) p.1 p.2 :=
    exists_sum_smul_eq_of_sum_smul_eq free (few := by small) hσ (card := by small)
      (fun i p ↦ value _ (entry i) ..) (fun p ↦ gram ..) (c := a)
      fun p ↦ by simp [← combination, Matrix.sum_apply]
  -- The difference `Z` is a form that is invariant under `δ` and `Λ`, so it is zero.
  let Z := G t - ∑ i, e i • X i
  have rotation : L Z = 0 := by
    ext p q
    simp [Z, Matrix.sum_apply, solves (p, q)]
  have arithmetic (γ) (hγ : γ ∈ Λ) : c.pullbackForm t t (D.realMatrix γ) Z = Z := by
    -- As `γ` fixes `t`, it acts entry by entry; and it fixes the `X i`.
    have fixes (i) : c.pullbackForm t t (D.realMatrix γ) (X i) = X i := by
      simp [pullbackForm, fixes_t γ hγ, tensorChange_self ht, X, fixes_g γ hγ]
    simp only [Z, ← combination, map_sub, map_sum, map_smul, fixes]
  have eq : G t = ∑ i, e i • X i := sub_eq_zero.1 <|
    eq_zero_of_pullbackForm_eq hδ faithful ht (sub_eq_zero.1 rotation).symm arithmetic
  -- So the entries of `G` are sums of few small terms, and they bound all products.
  have coeff (i) : algebraMap ℂ _ (e i) ∈ 𝒮 (s + 363) := algebraMap_mem_smallPolyRoots (he i)
  have entries (p q) : (G t) p q ∈ 𝒮 (s + 400) := by
    simp only [eq, Matrix.sum_apply, Matrix.smul_apply, Algebra.smul_def (A := D.Meromorphic)]
    small
  exact jetProducts_subset_smallPolyRoots_of_gram ht (by small) entries

end HermitianDatum.Chart
