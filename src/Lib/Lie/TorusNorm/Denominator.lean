import Lib.Lie.TorusNorm.Rotation
import Lib.Hermitian.Adele.Denominator

/-!
# The denominator of the norm of a cocharacter

Let `h` be a cocharacter with the degrees `-1, 0, 1`, over a number field `F`, of a rational torus
that fixes a point of a hermitian symmetric domain. The denominator of the rational matrix
`∏_φ φ(u ^ h)` divides a power of the product of a denominator of `u` and `u⁻¹`, the denominator of
the centraliser of the torus, the Killing discriminant and a factorial
(`IsTorusAt.isHecke_torusNorm`). The reason is that at each place the norm of `u ^ h` is bounded
in terms of `|u|` and `|u|⁻¹` (`Lib.Lie.Norm.Grading`).
-/

open Matrix NumberField

namespace HermitianDatum

variable {n N : ℕ} {D : HermitianDatum n} {F : Type} [Field F] [NumberField F] {h : Fin n → F}
  {u : Fˣ}

/-- **The denominator of `∏_φ φ(u ^ h)`** (`torusNorm`), the product of the conjugates of the map
`u ^ h` that is `u ^ k` in degree `k`. Let `h` lie in the torus `𝔷` and have the degrees `-1, 0, 1`,
and let `N u` and `N u⁻¹` be algebraic integers, where `N > 0`. Let `q` be the product of
`(2 (n + 1))!`, the absolute Killing discriminant and the denominator of the projection onto the
centraliser of `𝔷`; it clears the denominators of `h` and of the differences of degrees. Then the
product is a rational automorphism of the domain, and `(q ^ 4 N) ^ [F : ℚ]` is a denominator of it
and of its inverse (`IsHecke`). -/
theorem IsTorusAt.isHecke_torusNorm {𝔷 x} (torus : D.IsTorusAt 𝔷 x) (mem : h ∈ 𝔷.piBaseChange F)
    (graded : D.IsBoundedGrading 1 h) (N_pos : 0 < N) (hu : IsIntegral ℤ (N * u.1))
    (hu' : IsIntegral ℤ (N * u.1⁻¹)) :
    letI q := (2 * (n + 1)).factorial * (D.killing ℤ).det.natAbs * D.den 𝔷.centralizer
    D.IsHecke ((q ^ 4 * N) ^ Module.finrank ℚ F) (D.torusNorm h u) := by
  -- Take a place `v` over the prime `l`. The number `q ^ 4 N` is a denominator at `v` of the
  -- factors and of their inverses.
  set q := (2 * (n + 1)).factorial * (D.killing ℤ).det.natAbs * D.den 𝔷.centralizer
  have hh := graded.mem_cocharacters mem
  have q_pos : 0 < q := by
    positivity [D.isKilling.det_ne_zero, (D.proj 𝔷.centralizer).den_pos]
  refine ⟨by positivity, (torus.torusNorm_fixes hh u).2, fun l _ ↦ ?_⟩
  obtain ⟨v⟩ : Nonempty (PadicPlace l) := inferInstance
  have good : D.HasGoodReductionUpTo v.abs (n + 1) (v.abs q)⁻¹ :=
    .of_factorial_mul_det_killing_dvd (by omega) q_pos (dvd_mul_right ..)
  let b := (v.abs q)⁻¹ ^ 4 * (v.abs N)⁻¹ ^ 1
  have factor (φ : F →+* ℂ) :
      v.abs.IsBoundedWithInverse b (D.gradingCocharacter (φ ∘ h) (u.map φ)) := by
    have h_le : v.abs.supNorm (φ ∘ h) ≤ (v.abs q)⁻¹ :=
      (torus.supNorm_le_inv_abs_of_mem_cocharacters v ((comp_mem_cocharacters_iff φ).2 hh)).trans
        (v.inv_abs_le_of_dvd (by simp [q, mul_assoc]) q_pos)
    have le_inv {x : F} (hx : IsIntegral ℤ (N * x)) : v.abs (φ x) ≤ (v.abs N)⁻¹ :=
      v.abs_le_inv_of_isIntegral N_pos (by simpa using map_isIntegral_int φ hx)
    exact good.isBoundedWithInverse_gradingCocharacter h_le (graded.comp φ) le_add_self
      (le_inv hu) (by simpa using le_inv hu')
  -- So its power is one of their product, and `v` extends the `l`-adic absolute value of `ℚ`.
  have product : v.abs.IsBoundedWithInverse (∏ _ : F →+* ℂ, b)
      ((D.torusNorm h u).map (Rat.castHom ℂ)) :=
    torus.torusNorm_induction hh u (r := fun g b ↦ v.abs.IsBoundedWithInverse b g)
      ⟨v.abs.matrixNorm_one_le, v.abs.matrixNorm_one_le⟩ fun φ _ _ ↦ (factor φ).mul
  have extends_abs : ((D.torusNorm h u).toPadic l).map v.ofPadic =
      (D.torusNorm h u).map (Rat.castHom ℂ) := Units.ext (by ext; simp)
  rw [← extends_abs, v.isBoundedWithInverse_map_ofPadic] at product
  exact product.mono (by simp [b, Embeddings.card, ← v.abs_ofPadic, mul_pow, mul_comm])

end HermitianDatum
