import Lib.Elimination.Tactic
import Lib.Hermitian.Datum.Faithful
import Lib.Hermitian.SpecialPoint.Basic
import Lib.Lie.Subalgebra.Retract

/-!
# Subalgebras as Lie lattices and as hermitian data

This file writes a semisimple subalgebra `U` of a Lie lattice `L` (a Lie algebra `𝔤` over `ℤ` with a
basis) in a basis of its own, given by the inclusion `φ` and by the projection `π`, orthogonal for
the Killing form, in the new coordinates (`IsRetract`). If `L` has small rank and structure
constants and `U` has small generators, then there is such a basis with small integer structure
constants (`SizeLE.exists_isRetract`).

A period point is a `y ∈ 𝔤_ℝ` with `(ad y)³ = -ad y` for which `1 + 2 (ad y)²` is a Cartan
involution. If `y` has these properties on `U` and normalises it, then `π y` is a period point of
`U`, as the Killing form of `𝔤` restricts to a polarisation
(`IsRetract.mulVec_mem_periodPoints`). So `U` with the base point `π y` is a hermitian datum, the
analogue of a Shimura subdatum (`exists_subdatum` in `Datum.FaithfulPart`). This is applied to
derived Mumford–Tate algebras, to the sum of the noncompact rational factors, and to the pure factor
of a mixed datum.
-/

open Matrix Submodule

noncomputable section

namespace LieLattice

variable {n m : ℕ} {L : LieLattice n} {L' : LieLattice m}

/-- Let the real vector `y` normalise `U`. If `(ad y)³ = -ad y` on `U` and the Hodge form of `y` is
positive definite there, then the projection of `y` is a period point of `L'`. -/
theorem IsRetract.mulVec_mem_periodPoints {U : Submodule ℝ (Fin n → ℝ)} {π φ y}
    (h : L.IsRetract U L' π φ) (hy : y ∈ U.normalizer)
    (cube : ∀ x ∈ U, L.ad ℝ y ^ 3 *ᵥ x = -⁅y, x⁆)
    (pos : ∀ x ∈ U, x ≠ 0 → 0 < x ⬝ᵥ L.hodgeForm y *ᵥ x) : π *ᵥ y ∈ L'.periodPoints := by
  -- On `U` the vector `y` acts as `y' = π y`, so `(ad y')³ = -ad y'`.
  set y' := π *ᵥ y
  have injective : φ.mulVec.Injective := Function.LeftInverse.injective h.mulVec_mulVec_eq
  have acts (x) : ⁅y, φ *ᵥ x⁆ = φ *ᵥ ⁅y', x⁆ := h.lie_mulVec hy x
  have cube' : L'.ad ℝ y' ^ 3 = -L'.ad ℝ y' := ext_iff_mulVec.2 fun x ↦ injective <| by
    simpa only [pow_three, ← mulVec_mulVec, ad_mulVec, acts, neg_mulVec, mulVec_neg] using
      cube _ (h.mulVec_mem x)
  -- A central element of `L'` commutes with `U`, so it projects to zero.
  have centre (z) (zero : L'.ad ℝ z = 0) : z = 0 := by
    have central : φ *ᵥ z ∈ U.centralizer := fun x hx ↦ by
      obtain ⟨a, rfl⟩ := h.range_eq.ge hx
      simpa [zero, ← mulVec_mulVec] using congr($(h.isHom z) *ᵥ a).symm
    rw [← h.mulVec_mulVec_eq z, h.mulVec_eq_zero central]
  -- Let `L'` act on `L` by `ρ`. Its trace form is the restriction of the Killing form, and so gives
  -- the restriction of the Hodge form of `y`.
  let ρ := L.ad ℝ ∘ₗ φ.mulVecLin
  have hodge (x) : (ρ x * ρ (L'.cartanInvolution y' *ᵥ x)).trace =
      -(φ *ᵥ x ⬝ᵥ L.hodgeForm y *ᵥ φ *ᵥ x) := by
    simp [ρ, ← dotProduct_killing_mulVec_eq_trace, dotProduct_hodgeForm_mulVec, acts,
      cartanInvolution_mulVec_eq, mulVec_add, mulVec_smul, mul_add, -mulVec_mulVec]
  refine mem_periodPoints_of_trace_neg cube' centre ρ (by simp [ρ, h.isHom.mulVec_lie, ad_lie])
    fun x ne ↦ ?_
  rw [hodge, neg_lt_zero]
  exact pos _ (h.mulVec_mem x) (by simpa using injective.ne ne)

/-- **Small subalgebras have small bases.** Let `σ s`, a term of a fast growing sequence
(`GrowthScale`) whose terms may serve as exponents one level later (`σ.Absorbs id`), bound the rank
and the structure constants of `L` and the entries of integer vectors that span the semisimple
subalgebra `U`. Then `U` has a basis with integer structure constants such that `σ (s + 185)`,
which leaves ample room for products and one inverse, bounds these and the heights of the entries of
the inclusion and the projection. -/
theorem SizeLE.exists_isRetract {σ : GrowthScale} {s : ℕ} {U : Submodule ℚ (Fin n → ℚ)}
    (size : L.SizeLE (σ s)) (hσ : σ.Absorbs id) (hU : L.IsSemisimpleSubalgebra U)
    (small : U.SpanSizeLE (σ s)) :
    ∃ (m : ℕ) (L' : LieLattice m) (π : Matrix (Fin m) (Fin n) ℚ) (φ : Matrix (Fin n) (Fin m) ℚ),
      L.IsRetract U L' π φ ∧ L'.SizeLE (σ (s + 185)) ∧ π.RatSizeLE (σ (s + 185)) ∧
        φ.RatSizeLE (σ (s + 185)) := by
  -- The rank, the generators of `U` and the Killing form are bounded at level `s + 3`. So `U` has
  -- a small integer basis `B` in which the projection has the coordinates `H / d`.
  have n_le := size.dim_le
  obtain ⟨m, m_le, B, H, d, ne, HB, BH, d_le : d.natAbs ≤ σ (s + 9),
      B_le : ∀ i k, (B i k).natAbs ≤ σ (s + 3),
      H_le : ∀ k i, (H k i).natAbs ≤ σ (s + 11)⟩ :=
    hU.nondegenerate.exists_small_mul_eq_smul_orthogonalProj (s := s + 3)
      (L.map_intCast_killing ℚ) (by small) (small.mono (by small)) size.natAbs_killing_le
  replace m_le : m ≤ σ s := m_le.trans (by simpa)
  -- Here `H B = d` and `B H = d • proj U`. To clear the denominator of the structure constants,
  -- pass to the basis `φ = d B`, with the coordinates `π = H / d²`.
  let φ := (d : ℚ) • B.map ((↑) : ℤ → ℚ)
  let π := ((d : ℚ) * d)⁻¹ • H.map ((↑) : ℤ → ℚ)
  have left : π * φ = 1 := by simp [π, φ, ← map_mul_intCast, HB, smul_smul, ne]
  have right : φ * π = L.proj U := by
    simp [π, φ, ← map_mul_intCast, BH, smul_smul, mul_assoc, ne]
  -- The projection fixes the columns of `φ`, so they lie in `U`, and it fixes their brackets.
  have fixes {x} : L.proj U *ᵥ x = x ↔ x ∈ U := hU.nondegenerate.orthogonalProj_eq_self_iff
  have columns : L.proj U * φ = φ := by rw [← right, Matrix.mul_assoc, left, Matrix.mul_one]
  have mem (i) : φ.col i ∈ U := fixes.1 congr(($columns).col i)
  have keeps (i) : L.proj U * (L.ad ℚ (φ.col i) * φ) = L.ad ℚ (φ.col i) * φ := ext_col fun j ↦
    fixes.2 (hU.ad_mem _ (mem i) _ (mem j))
  -- So the structure constants are the coordinates `π ad(φᵢ) φ` of the brackets. The factors
  -- `d⁻² · d · d` cancel and leave the integers `c i = H ad(Bᵢ) B`, which define `L'`.
  let c (i) := H * (L.ad ℤ (B.col i) * B)
  have integral (i) : (c i).map (↑) = π * (L.ad ℚ ((d : ℚ) • (↑) ∘ B.col i) * φ) := by
    simp [c, π, φ, map_mul_intCast, map_intCast_ad, smul_smul, mul_assoc, ne]
  have free : φ.mulVec.Injective := Function.LeftInverse.injective (g := π.mulVec) fun _ ↦ by
    simp [left]
  obtain ⟨L', c_eq : L'.c = c, hom : L'.IsHom L φ⟩ :=
    exists_isHom_of_intCast ((mulVec_injective_iff.1 free).restrict_scalars' ℤ) fun i ↦ by
      rw [integral, ← Matrix.mul_assoc, right]
      exact keeps i
  -- Sizes: `small` bounds sums and products of bounded numbers a few levels higher. An entry of
  -- `c i` is a sum of `n²` products of entries of `H`, `ad(Bᵢ)` and `B`.
  have ad_le (i j k) : (L.ad ℤ (B.col i) j k).natAbs ≤ σ (s + 5) :=
    (size.mono (by small)).natAbs_ad_le (B_le · i) j k
  have c_le (i j k) : (c i j k).natAbs ≤ σ (s + 185) := by
    unfold c
    small
  have L'_small : L'.SizeLE (σ (s + 185)) := ⟨by small, by rwa [c_eq]⟩
  -- An entry of `π` or `φ` is a product; the inverse of `d²` costs two levels.
  have d_small : (d : ℚ) * d ∈ Size.smallPolyRoots (σ (s + 160)) ∅ := by small
  have inv_small : ((d : ℚ) * d)⁻¹ ∈ Size.smallPolyRoots (σ (s + 162)) ∅ :=
    Size.inv_mem_smallPolyRoots d_small
  have π_small (i j) : ((d : ℚ) * d)⁻¹ * H i j ∈ Size.smallPolyRoots (σ (s + 185)) ∅ := by small
  have φ_small (i j) : (d : ℚ) * B i j ∈ Size.smallPolyRoots (σ (s + 185)) ∅ := by small
  exact ⟨m, L', π, φ, ⟨hU, hom, left, right⟩, L'_small, π_small, φ_small⟩

end LieLattice
