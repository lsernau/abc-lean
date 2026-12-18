import Lib.Hermitian.Slice.Subalgebra
import Lib.Hermitian.BoundedDomain.Holomorphic

/-!
# Slices: weakly special subdomains

This file gives the basic properties of the weakly special subdomains of a hermitian symmetric
domain. Let `X` be the domain of the datum `D`, realised in the real Lie algebra `𝔤_ℝ`, and `U` a
rational subalgebra normalised by a point `y` of `X`. The slice of `U` through `y` is
`X ∩ (y + U_ℝ)`. It is linear in the Harish-Chandra chart centred at `y`, so it is determined by its
tangent space `[y, U_ℝ]`. Hence the slice of `U` lies in that of `V` if `[y, U_ℝ] ⊆ V_ℝ`
(`IsNormalisedSubalgebra.slice_subset_of_lie_mem`). This is used in
`Lib.Hermitian.Slice.Direction`.
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U V : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}

/-! ### Inclusions of slices -/

/-- For subalgebras `U` and `V` normalised by `y`, the slice of `U` through `y` lies in that of `V`
if its tangent space `[y, U_ℝ]` lies in `V_ℝ`. -/
theorem IsNormalisedSubalgebra.slice_subset_of_lie_mem (hU : D.IsNormalisedSubalgebra U y)
    (hV : D.IsNormalisedSubalgebra V y) (le : ∀ b ∈ U.realSpan, ⁅y, b⁆ ∈ V.realSpan) :
    D.slice U y ⊆ D.slice V y := by
  simp only [← slice_periodDomain, ← isNormalisedSubalgebra_periodDomain_iff] at hU hV ⊢
  exact hU.slice_subset_of_lie_mem hV (hodgeCocharacter_lie_mem_iff.2 le)

/-! ### The dimension of a slice -/

/-- The slice of the whole Lie algebra has the dimension of the domain. -/
theorem sliceDim_top : D.sliceDim ⊤ = D.dim := by
  rw [(isNormalisedSubalgebra_top base_mem_domain).sliceDim_eq, Submodule.complexSpan,
    Submodule.piBaseChange_top, top_inf_eq, finrank_pMinus base_mem_domain]

end HermitianDatum
