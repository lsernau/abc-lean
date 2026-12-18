import Lib.Height.Ratio
import New.Period.AlgebraicPoint.Coordinates

/-!
# The height of a point on no small slice

This file supplies the height bound in the induction for large Galois orbits (step 16 of the
overview, `New.Period.Main`): a point `y` of degree at most `τ r` of a Shimura variety lies on a
small slice (defined below) of denominator at most `τ (r + 66)` or has logarithmic height at most
`τ (r + 40)` (`IsEffective.hasSmallSlice_or_degreeHeightLE`). Here `τ` is a fast growing sequence
(`GrowthScale`); in use its terms are polynomials in the degree of `y`. The tower is assumed to be
effective (`IsEffective`): its sizes are bounded, the degrees of its covers are polynomial in the
level, and it obeys a bound of Szpiro type (`HasSzpiroBound`). This is the main theorem of the
folder.

Here `X ⊆ 𝔤_ℝ` is the hermitian domain of a Lie algebra `𝔤` on `ℤⁿ`. A rational subalgebra `U` with
`[y, U_ℝ] ⊆ U_ℝ` gives the *slice* `X ∩ (y + U_ℝ)`, a weakly special subdomain through `y`. It is
a *small slice* (`HasSmallSlice`) if `U` is an ideal of the Mumford–Tate algebra `mt(y)`, the
Killing-orthogonal projection onto `U` has a small denominator, and `U` does not commute with `y`,
so that the slice is not a point. If `mt(y) = 𝔰𝔩₂ × 𝔰𝔩₂` on `ℍ²`, then `U = 0 × 𝔰𝔩₂` has denominator
`1` and slice `{y₁} × ℍ`.

By step 15, the *dichotomy*, which rests on `HasSzpiroBound`, `y` has small height or a Galois
degeneration (`LevelLattice.SizeLE.height_le_or_hasGaloisDegeneration`). The monodromy of a
degeneration gives a small slice (`hasSmallSlice_of_galoisDegeneration`). As a corollary, if the
translates of a Siegel set with a small constant cover the domain, CM points with a small torus have
small degree and height (`exists_degreeHeightLE_of_special`); `Mixed.ThetaModel.Torsion` uses this.
-/

open Module IntermediateField

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {τ : GrowthScale} {r : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

namespace IsEffective

variable (hT : T.IsEffective (τ.dim r)) (hτ : τ.DimAbsorbs (2 ^ ·))
include hT hτ

/-- **A point has a small slice or small height.** Let `y` be defined over a number field `k` of
degree at most `τ r`. Then it has a small slice (`HasSmallSlice`) of denominator at most
`τ (r + 66)`, or `[k : ℚ]` and the logarithmic height of `y` are at most `τ (r + 40)`. The numerals
only count polynomial losses.

Here `τ` is a scale: `τ r ^ τ.dim r ≤ τ (r + 1)`, and in use `τ r` is a polynomial in the degree. By
`hT` the exponent `τ.dim r` bounds the constants of the tower: the size of `𝔤` and of the equations,
the exponent in the degrees of the covers of level `2 ^ j` and the constant in the bound of Szpiro
type (`IsEffective`). By `hτ`, `2 ^ τ.dim t ≤ τ.dim (t + 1)` for all `t`; the dichotomy needs
this, as its number of polynomial losses grows with the constants. -/
theorem hasSmallSlice_or_degreeHeightLE (hy : T.IsDefinedOver k y) (degree_le : finrank ℚ k ≤ τ r) :
    D.HasSmallSlice y (τ (r + 66)) ∨ T.DegreeHeightLE k y (τ (r + 40)) := by
  -- By the dichotomy for the Lie lattice, `y` has small height or a Galois degeneration.
  have := hy.finiteDimensional
  have dichotomy : NumberField.absLogHeight (T.θ y) ≤ τ (r + 40) ∨
      T.adjointHodgeVariation.HasGaloisDegeneration ⟨y, hy.mem⟩ (τ (r + 40)) :=
    hT.sizeLE_adjointHodgeVariation.height_le_or_hasGaloisDegeneration
      (y := ⟨y, hy.mem⟩) le_rfl hT.hasSzpiroBound hy.hasRatiosIn degree_le hτ
  obtain height_le | degeneration := dichotomy
  · exact .inr { hy with finrank_le := degree_le.trans (τ.mono (by omega)), height_le }
  -- A degeneration of size `τ (r + 40)` gives a slice of denominator `τ (r + 40 + 26)`. This needs
  -- `n² ≤ τ.dim (r + 40)`, which holds as `n ≤ τ.dim r` and a step of `τ.dim` absorbs `2 ^ ·`.
  have lattice : D.toLieLattice.SizeLE (τ.dim r) := hT.sizeLE.toSizeLE
  have sq_le : n * n ≤ τ.dim (r + 40) := by small [lattice.dim_le, hτ]
  exact .inl (hasSmallSlice_of_galoisDegeneration (s := r + 40)
    (lattice.mono (τ.dim_mono (by omega))) sq_le degeneration)

/-- **CM points with a small torus have small degree and height.** Let `T` and `τ` be as in
`hasSmallSlice_or_degreeHeightLE`, and let the translates of the Siegel set with constant `τ r`
cover the domain (`reduces`). Let `y` have norm at most `τ r` and lie in the real span of a rational
torus with integral generators of entries at most `τ r` (`IsSmallWithSpecialBasePoint`, for the
datum with base point `y`). Then `y` is defined over a number field of degree at most `τ (r + 85)`,
and has logarithmic height at most `τ (r + 85)`; the `85` counts polynomial losses. -/
theorem exists_degreeHeightLE_of_special (reduces : D.SiegelSetCovers T.Γ (τ r))
    {hy : y ∈ D.domain} (pointed : (D.recenter y hy).IsSmallWithSpecialBasePoint (τ r)) :
    ∃ k, T.DegreeHeightLE k y (τ (r + 85)) := by
  -- A subalgebra `R` of small denominator determines `y` in the whole domain. So the degree is
  -- small, and then the height, as `y` is on no small slice.
  obtain ⟨R, isolated : D.IsIsolatedBySubalgebra R ⊤ y, den : D.den R ≤ τ (r + 10)⟩ :=
    pointed.isIsolatedBySubalgebra_top hT.sizeLE.toSizeLE
  -- The field of definition `ℚ(ζ)` of the tower has degree at most `τ.dim r`.
  obtain ⟨integral, degree_le⟩ : IsIntegral ℚ T.ζ ∧ finrank ℚ ℚ⟮T.ζ⟯ ≤ τ.dim r :=
    Size.finrank_adjoin_simple_le_of_mem_smallPolyRoots (Set.empty_subset _) hT.ζ_mem_smallPolyRoots
  have := adjoin.finiteDimensional integral
  obtain ⟨k, -, defined, degree : finrank ℚ k ≤ τ (r + 44) * finrank ℚ ℚ⟮T.ζ⟯⟩ :=
    isolated.exists_isDefinedOver (reduces.mono (by small)) den (by small [hT.sizeLE.dim_le])
      (mem_adjoin_simple_self ℚ _)
  replace degree : finrank ℚ k ≤ τ (r + 45) := degree.trans (by small)
  have dichotomy := (hT.mono (by small)).hasSmallSlice_or_degreeHeightLE hτ defined degree
  exact ⟨k, dichotomy.resolve_left isolated.not_hasSmallSlice⟩

end IsEffective

end HermitianDatum.CongruenceTower
