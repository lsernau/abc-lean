import Lib.Hermitian.Datum.Extension

/-!
# The diagonal image of a reduced point is reduced

This file shows that a Siegel set of a hermitian domain maps into a Siegel set under extension of
scalars. `D` is a Lie algebra `𝔤` on `ℤⁿ` with its hermitian symmetric domain, and `E` the algebra
`𝔤 ⊗ F` over `ℚ`, for a totally real field `F`, with the basis `eᵢ ⊗ b` for `b` in a chosen integral
basis of `F` whose conjugates are bounded in terms of the degree and discriminant. The Hodge form of
a point `y` is `Q(a, b) = -B(a, θ b)`, with `B` the Killing form and `θ` the Cartan involution at
`y`. The point is *reduced* with constant `C` (`siegelSet 1`) if `|Q(m, eᵢ)| ≤ C Q(m, m)` for all
integer vectors `m` and basis vectors `eᵢ`. Then `y ⊗ 1` is reduced, with a constant bounded in
terms of `C` and the degree and discriminant of `F` (`diagonalPoint_mem_siegelSet_one`); bounds are
terms `σ s` of a rapidly increasing sequence (`GrowthScale`). Idea: the Hodge form at `y ⊗ 1` is the
sum of those at `y` over the embeddings of `F`, so `Q(m, eᵢ ⊗ b) = Q(m', eᵢ)` for the integer vector
`m' = Tr(b m)`. `New.Period.Translates.SliceIsogeny.Main` uses this.
-/

open Matrix NumberField

namespace HermitianDatum.WeilRestriction

variable {n s : ℕ} {D : HermitianDatum n} {σ : GrowthScale} (E : D.WeilRestriction)
  (hF : E.F.IsSmallNumberField σ s)
include hF

/-- Extension of scalars from `𝔤` to `𝔤 ⊗ F` preserves the Siegel set of the standard basis. Here
`σ` is a rapidly increasing sequence of bounds,
and `F` has degree at most `σ.dim s` and discriminant at most `σ s`. If the Hodge form `Q`
at `y` satisfies `|Q(m, eᵢ)| ≤ σ s * Q(m, m)` for all integer vectors `m` and basis vectors `eᵢ`,
then the Hodge form at `y ⊗ 1` in `𝔤 ⊗ F` satisfies the same with the constant `σ (s + 30)`. This
absorbs a factor `([F : ℚ] β) ^ 2`, with `β` a bound for the conjugates of the integral basis. -/
theorem diagonalPoint_mem_siegelSet_one {y} (hy : y ∈ D.siegelSet 1 (σ s)) :
    E.diagonalPoint y ∈ E.datum.siegelSet 1 (σ (s + 30)) := by
  rw [mem_siegelSet_one_iff] at *
  -- For `b` in the integral basis of `F`, `Q(m, eᵢ ⊗ b) = Q(m', eᵢ)` with the integer vector
  -- `m' = Tr(b m)`, a bounded combination of the components of `m`.
  have mem := E.mapsTo_diagonal hy.1
  refine ⟨mem, posDef_hodgeForm mem, fun m p ↦ ?_⟩
  -- The index `p` stands for `eᵢ ⊗ b`, with `i = p.divNat`. Read `m` as a vector `M` over `𝓞 F`.
  let b := E.integralBasis p.modNat
  let M := (E.integralBasis.piFin n).equivFun.symm m
  let m' (i) := Algebra.trace ℤ _ (b * M i)
  let Q := E.datum.hodgeNormSq (E.diagonalPoint y)
  -- A trace is the sum over the real embeddings `ι φ`.
  let ι (φ : E.F →+* ℂ) : E.F →+* ℝ := (E.isReal φ).embedding
  have cast (a : 𝓞 E.F) : (Algebra.trace ℤ _ a : ℝ) = ∑ φ, ι φ a :=
    Complex.ofReal_injective (by simp [ι, ← ratCast_trace_eq_sum, ← Algebra.coe_trace_int])
  have trace : (↑) ∘ m' = ∑ φ, ι φ b • E.realEvalAt φ *ᵥ (↑) ∘ m := funext fun i ↦ by
    simp [m', M, ι, cast, evalAt, mulVec, dotProduct, mul_comm]
  -- The Hodge form at `y ⊗ 1` is a sum over the components. Those of `eᵢ ⊗ b` are the `φ(b) eᵢ`,
  -- and the factors `φ(b)` go into the trace.
  have column (φ) : E.realEvalAt φ *ᵥ Pi.single p 1 = ι φ b • Pi.single p.divNat 1 :=
    funext fun i ↦ by simp [b, ι, evalAt_apply, Pi.single_apply]
  have entry : (E.datum.hodgeForm (E.diagonalPoint y) *ᵥ (↑) ∘ m) p =
      (D.hodgeForm y *ᵥ (↑) ∘ m') p.divNat := by
    simpa [column, trace, mulVec_sum, mulVec_smul, -mulVec_single, -mulVec_mulVec] using!
      E.hodgeForm_eq_sum y (Pi.single p 1) ((↑) ∘ m)
  -- The conjugates of `b` are small, and no component is longer than `m`.
  have conjugate (φ) : |ι φ b| ≤ σ (s + 10) := by
    grw [← Real.norm_eq_abs, ← Complex.norm_real, ComplexEmbedding.IsReal.coe_embedding_apply,
      norm_embedding_le_house]
    exact E.house_integralBasis_le hF _
  have bound : D.hodgeNormSq y ((↑) ∘ m') ≤ (Fintype.card (E.F →+* ℂ) * σ (s + 10)) ^ 2 *
      Q ((↑) ∘ m) :=
    trace ▸ hy.2.posDef.posSemidef.dotProduct_mulVec_sum_smul_le
      (fun _ ↦ E.hodgeNormSq_realEvalAt_mulVec_le _ hy.1 _) fun _ ↦ conjugate _
  calc _ = |(D.hodgeForm y *ᵥ (↑) ∘ m') p.divNat| := congrArg _ entry
    _ ≤ σ s * D.hodgeNormSq y ((↑) ∘ m') := hy.2.abs_le ..
    _ ≤ σ s * (Module.finrank ℚ E.F * σ (s + 10)) ^ 2 * Q ((↑) ∘ m) := by
        grw [bound, ← mul_assoc, Embeddings.card]
    _ ≤ σ (s + 30) * Q ((↑) ∘ m) :=
        mul_le_mul_of_nonneg_right (by small [hF.finrank_le]) (hodgeNormSq_nonneg mem _)

end HermitianDatum.WeilRestriction
