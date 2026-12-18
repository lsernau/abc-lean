import Lib.GradedDatum.Embedding
import Lib.MixedDomain.Slice.Ideal

/-!
# Embeddings into Heisenberg data: existence, and bounds for their size

This file shows that every graded Shimura datum `D` embeds in a standard one (`nonempty_embedding`),
and bounds the size of an embedding in terms of the choices that define it. An *embedding*
(`Embedding`) maps `D`, injectively on the domain, to a *Heisenberg datum*, that of a torus bundle
over a power of the universal abelian variety, times a pure datum. It consists of a *symplectic
sum* (`SymplecticSum`: polarisations and a symplectic basis) and a semisimple factor with extended
scalars. The sum has *depth* `N` (`IsDeep`) if the vectors of positive degree with integral image
are divisible by `2 N`.
An object has *size* at most `b` (`SizeLE`) if `b` bounds its dimensions and the heights of the
numbers that define it. Bounds are taken from a rapidly increasing sequence `σ 0, σ 1, …`
(`GrowthScale`), so that a sum or product of matrices only raises the index by a constant.

If there is a symplectic sum of size at most `σ s`, there is a small one of any depth `0 < N ≤ σ s`
(`SymplecticSum.SizeLE.exists_isDeep`). An embedding is small if the choices that define it are
(`Embedding.sizeLE`), as its matrices are rational expressions in them. The small choices are put
together in `SizeLE.exists_thetaModel`. `Lib.GradedDatum.Leaf` continues from here.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, 2.26 (reduction
lemma); Gao, Towards the André-Oort conjecture for mixed Shimura varieties, 2017, Lemma 2.12.
-/

open Matrix PolarizedMixedDatum Set

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} {D : GradedShimuraDatum n} {σ : GrowthScale} {s N : ℕ}

/-! ### Sizes -/

/-- The linear form that gives the coefficient of `w` has small height: if the datum has size at
most `σ s`, each of its coordinates is a root of a nonzero integer polynomial of size at most
`σ (s + 80)`, in the sense of `Size.PolySizeLE`. -/
theorem SizeLE.gradingCoeff_mem_smallPolyRoots (hσ : σ.Absorbs id) (size : D.SizeLE (σ s))
    (i : Fin n) :
    D.gradingCoeff i ∈ Size.smallPolyRoots (σ (s + 80)) ∅ := by
  have n_le := size.dim_le
  have w_small := size.heightLE
  have killing := size.toSizeLE.killing_apply_mem_smallPolyValues (R := ℚ) (S := ∅)
  have length : D.w ⬝ᵥ D.killing ℚ *ᵥ D.w ∈ Size.smallPolyRoots (σ (s + 60)) ∅ := by small
  rw [gradingCoeff, Pi.smul_apply, smul_eq_mul]
  small [Size.inv_mem_smallPolyRoots length]

/-- The height of the matrix of an embedding is bounded in terms of the choices that define it. Let
`σ` be a rapidly increasing sequence of bounds (`GrowthScale`, with the growth condition `hσ`).
Suppose that `σ s` bounds the sizes of `D` and of the symplectic sum, and the heights of the map to
the semisimple factor `𝔰 ⊗ F`. Then `σ (s + 320)` bounds the heights of the entries of the matrix of
`e`. The `320` is a crude allowance for a few matrix products. -/
theorem Embedding.ratSizeLE_matrix (e : D.Embedding) (hσ : σ.Absorbs id) (size : D.SizeLE (σ s))
    (sum : e.toSymplecticSum.SizeLE (σ s))
    (factor : (e.extension.diagonal ℚ * e.factor.π).RatSizeLE (σ s)) :
    e.matrix.RatSizeLE (σ (s + 320)) := by
  -- Only the Siegel rows need an argument. They are entries of `-J rep eᵢ`, a product of the given
  -- matrices and `ad (y i)`. Here `y i = x₀ - t w`, where `x₀` is the component of `eᵢ` in `P₀` and
  -- `t` its coefficient of `w`. The tactic `small` bounds sums and products; each sum of products
  -- takes a few dozen steps of the scale.
  have n_le := size.dim_le
  obtain ⟨g_le, χ, basis, coords⟩ := sum
  let y (i) := (D.proj ℚ 0).col i - D.gradingCoeff i • D.gradingElement ℚ
  have y_small (i j) : y i j ∈ Size.smallPolyRoots (σ (s + 170)) ∅ := by
    change D.proj ℚ 0 j i - D.gradingCoeff i * D.w j ∈ _
    small [size.ratSizeLE_proj hσ 0 (by simp) j i, size.gradingCoeff_mem_smallPolyRoots hσ i,
      size.heightLE j]
  have ad_small (i) : (D.ad ℚ (y i)).RatSizeLE (σ (s + 170 + 30)) :=
    (size.mono (by small)).ratSizeLE_ad hσ (y_small i)
  have rep_eq (i) : e.rep ℚ (Pi.single i 1) =
      e.coords * blockDiagonal (fun _ : Option (Fin n) => D.ad ℚ (y i)) * e.basis := by
    simp [e.rep_apply, e.diagonalAction_apply, y]
  have siegel (i) : (-J _ ℚ * e.rep ℚ (Pi.single i 1)).RatSizeLE (σ (s + 320)) := by
    rw [rep_eq]
    small [RatSizeLE.blockDiagonal fun _ : Option (Fin n) => ad_small i,
      ratSizeLE_J (σ := σ) (s := s) (Fin e.g)]
  rintro (_ | j | (⟨a, o | o⟩ | ⟨a, o | o⟩) | o) i
  · -- The row of the coefficient of `w`.
    exact Size.mem_smallPolyRoots_of_le (size.gradingCoeff_mem_smallPolyRoots hσ i) (by omega)
  · -- The Siegel rows and those of the semisimple factor.
    induction j using Fin.addCases with
    | left j => exact mem_of_eq_of_mem (Fin.append_left ..) (siegel i _ _)
    | right j => exact mem_of_eq_of_mem (Fin.append_right ..) (factor.mono (by small) j i)
  · -- The first half of the rows of the inclusion of the summand `o` of `H`.
    exact coords.mono (by small) (.inl a) (i, o)
  · -- The rows of the second copy are zero.
    exact Size.zero_mem_smallPolyRoots
  · -- The second half, likewise.
    exact coords.mono (by small) (.inr a) (i, o)
  · exact Size.zero_mem_smallPolyRoots
  · -- The row of the polarisation `o`.
    exact χ.mono (by small) o i

/-- The height of the map back `ψ` is bounded in terms of that of the embedding `Λ`. Let `σ s` bound
the dimensions and heights of `D` and of the ambient datum, and the heights of the matrix of `Λ`.
Then `σ (s + 200)` bounds the heights of the matrix of `ψ`. The `200` is a crude allowance for an
inverse and two products. -/
theorem Embedding.ratSizeLE_mapBackMatrix (e : D.Embedding) (hσ : σ.Absorbs id)
    (size : D.SizeLE (σ s)) (datum : e.ambientDatum.SizeLE (σ s))
    (matrix : e.matrix.RatSizeLE (σ s)) : e.mapBackMatrix.RatSizeLE (σ (s + 200)) := by
  -- The map back is `G⁻¹ Λᵀ` for `G = Λᵀ Λ + κᵀ κ`, where `κ` is the projection onto the kernel.
  -- The entries of `G` are sums of products, over the few rows of `Λ` and of `κ`.
  let G := e.matrixᵀ * e.matrix + e.kernelProjᵀ * e.kernelProj
  have n_le := size.dim_le
  have rows_le : (Finset.univ : Finset e.ambientDatum.Index).card ≤ σ.dim (s + 1 + 2) :=
    (datum.mono (hσ.le_dim_succ_of_le_size le_rfl)).card_index_le
  have κ_small : e.kernelProj.RatSizeLE (σ (s + 16)) :=
    size.toSizeLE.ratSizeLE_proj_of_isIdeal hσ D.ad_injective e.isPureIdeal_ker.isIdeal
  have G_small : G.RatSizeLE (σ (s + 100)) := by
    unfold G
    small
  have inverse_small : G⁻¹.RatSizeLE (σ (s + 100 + 40)) := G_small.inv (by small)
  show (G⁻¹ * e.matrixᵀ).RatSizeLE _
  small

/-- **An embedding is small if the choices that define it are.** Let `σ s` bound the sizes of `D`,
of the symplectic sum, of the pure factor `𝔰`, and of `𝔰 ⊗ F` with the diagonal map to it. Then the
embedding has size at most `σ (s + 1500)`, crudely. -/
theorem Embedding.sizeLE (e : D.Embedding) (hσ : σ.Absorbs id) (size : D.SizeLE (σ s))
    (sum : e.toSymplecticSum.SizeLE (σ s)) (factor : e.factor.SizeLE (σ s))
    (extension : e.extension.datum.SizeLE (σ s))
    (diagonal : (e.extension.diagonal ℚ).RatSizeLE (σ s)) : e.SizeLE (σ (s + 1500)) := by
  -- The ambient datum depends only on `𝔰 ⊗ F`, `g` and `n`. The matrix of `ψ` is computed from that
  -- of `Λ`.
  have datum : e.ambientDatum.SizeLE (σ (s + 5 + 5)) :=
    (sizeLE_universalFamily extension (by small [sum.g_le])).heisenberg (by small [size.dim_le])
  have matrix : e.matrix.RatSizeLE (σ (s + 100 + 320)) :=
    e.ratSizeLE_matrix hσ (size.mono (by small)) (sum.mono (by small))
      (by small [factor.π, factor.dim_le])
  have inverse : e.mapBackMatrix.RatSizeLE (σ (s + 420 + 200)) :=
    e.ratSizeLE_mapBackMatrix hσ (size.mono (by small)) (datum.mono (by small)) matrix
  exact
    { source := size.mono (by small)
      sum := sum.mono (by small)
      datum := datum.mono (by small)
      matrix := by small
      mapBackMatrix := by small
      factor := factor.mono (by small) }

/-! ### Existence -/

/-- The symplectic sum has depth `N`: let a vector of `P₁ ⊕ P₂` have an integral image in the first
summand of `H` and integral values under the forms `χ_o`; then it is `2 N` times an integral vector
of `P₁ ⊕ P₂`. So for an embedding the integral translations along the image of the domain come from
automorphisms of level `N`. -/
def SymplecticSum.IsDeep (e : D.SymplecticSum) (N : ℕ) : Prop :=
  ∀ x ∈ D.unipotentRadicalOf ℝ, ∀ (l : _ → ℤ) (m : _ → ℤ),
    (e.inclusion none).map (↑) *ᵥ x = (↑) ∘ l → e.χ.map (↑) *ᵥ x = (↑) ∘ m →
      ∃ y : Fin n → ℤ, (↑) ∘ y ∈ D.unipotentRadicalOf ℝ ∧ x = (2 * N : ℝ) • (↑) ∘ y

/-- **Small symplectic sums of any depth.** Let `σ` be a rapidly increasing sequence of bounds
(`GrowthScale`, with the growth condition `hσ`), and let `σ s` bound `N > 0` and the size of a
symplectic sum. Then there is a symplectic sum of size at most `σ (s + 1100)`, crudely, and of depth
`N` (`IsDeep`): a real vector of `P₁ ⊕ P₂` with an integral image in the first summand of `H` and
integral values under the polarisations `χ_o` is `2 N` times an integral vector of `P₁ ⊕ P₂`. -/
theorem SymplecticSum.SizeLE.exists_isDeep {e : D.SymplecticSum} (size : e.SizeLE (σ s))
    (hσ : σ.Absorbs id) (pos : 0 < N) (hN : N ≤ σ s) :
    ∃ e' : D.SymplecticSum, e'.IsDeep N ∧ e'.SizeLE (σ (s + 1100)) := by
  -- Let `d` be a denominator of the basis. Multiply the basis by `q = 2 N d`, and divide the
  -- forms by `q²`.
  obtain ⟨d, Z, d_pos, d_le, Z_eq : Z.map (↑) = (d : ℚ) • e.basis, -⟩ :=
    size.basis.exists_common_denominator_le hσ
  set q : ℚ := 2 * N * d with q_eq
  have q_pos : 0 < q := by positivity
  obtain ⟨ξ, dual_mul : ξ.map ((↑) : ℤ → ℚ) * e.χ = D.proj ℚ 2⟩ := e.exists_mul_χ
  have dual : (q ^ 2 • ξ.map ((↑) : ℤ → ℚ)) * (q⁻¹ ^ 2 • e.χ) = D.proj ℚ 2 := by
    simp [dual_mul, q_pos.ne']
  let e' : D.SymplecticSum :=
    { g := e.g, χ := q⁻¹ ^ 2 • e.χ, basis := q • e.basis, coords := q⁻¹ • e.coords
      isPolarization o := by
        -- The form is the positive multiple `q⁻² χ_o`.
        convert (e.isPolarization o).smul (c := (q : ℝ)⁻¹ ^ 2) (by positivity) using 1
        ext
        simp
      χ_mul_proj := by rw [Matrix.smul_mul, e.χ_mul_proj]
      exists_mul_χ := ⟨(2 * N * d : ℤ) ^ 2 • ξ, by simpa [Matrix.map_smul', ← q_eq] using dual⟩
      coords_mul_basis := by simp [e.coords_mul_basis, q_pos.ne']
      basis_mul_coords := by simp [e.basis_mul_coords, q_pos.ne']
      symplectic := by
        simp only [show ∀ o, (q⁻¹ ^ 2 • e.χ) o = q⁻¹ ^ 2 • e.χ o from fun _ => rfl, map_smul]
        simp [e.symplectic, smul_smul, sq, ← Pi.smul_def, blockDiagonal_smul, -Matrix.mul_neg] }
  -- The depth is `N`: a vector is recovered from its image by the new basis `2 N Z` and by
  -- `q² ξ = 2 N (d q ξ)`.
  have basis_eq : e'.basis = (2 * N : ℚ) • Z.map (↑) := by rw [Z_eq, smul_smul]
  have deep : e'.IsDeep N := fun x hx l m l_eq m_eq => by
    let y := Z.submatrix (·, none) id *ᵥ l + (d * (2 * N * d) : ℤ) • ξ *ᵥ m
    have x_eq : x = (2 * N : ℝ) • (↑) ∘ y := by
      rw [e'.eq_proj_zero_add dual x, mem_unipotentRadicalOf_iff.1 hx, l_eq, m_eq, basis_eq]
      simp [y, e', q_eq, funext_iff, mulVec, dotProduct, sq, mul_add, Finset.mul_sum, mul_assoc]
    exact ⟨y, (Submodule.smul_mem_iff _ (by positivity)).1 (x_eq ▸ hx), x_eq⟩
  -- The rescaled matrices are small.
  have scale : q ∈ Size.smallPolyRoots (σ (s + 100)) ∅ := by
    rw [q_eq]
    small
  have inverse_scale := Size.inv_mem_smallPolyRoots scale
  have forms : (q⁻¹ ^ 2 • e.χ).RatSizeLE (σ (s + 1100)) := by small [size.χ]
  have basis : (q • e.basis).RatSizeLE (σ (s + 1100)) := by small [size.basis]
  have coords : (q⁻¹ • e.coords).RatSizeLE (σ (s + 1100)) := by small [size.coords]
  exact ⟨e', deep, size.g_le.trans (by small), forms, basis, coords⟩

variable (D) in
/-- Every graded Shimura datum has an embedding into a Heisenberg datum. The proof takes `F = ℚ`. -/
theorem nonempty_embedding : Nonempty D.Embedding := by
  obtain ⟨b, size⟩ := D.exists_sizeLE
  replace size : D.SizeLE (Size.𝒮 b) := size.mono Size.𝒮.strictMono.le_apply
  obtain ⟨H, -⟩ := size.exists_symplecticSum Size.absorbs_id
  obtain ⟨S, pure, -⟩ := size.exists_isPure Size.absorbs_id
  exact ⟨H, S, pure, ⊥, bot_le⟩

end GradedShimuraDatum
