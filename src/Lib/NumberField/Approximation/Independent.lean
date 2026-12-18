import Lib.Elimination.Root.PrimitiveElement
import Lib.Field.Automorphism.Complex
import Lib.NumberField.Approximation.Covering
import Lib.NumberField.Discriminant.SmallField

/-!
# Elements with independent conjugates or prescribed arguments

This file constructs small algebraic integers `u ≠ 0` of a number field `K ⊆ ℂ` whose conjugates
have nearly prescribed arguments, or are multiplicatively independent. To avoid explicit constants,
bounds are stated on a growth scale `τ` (`GrowthScale`): two sequences `τ.dim s ≤ τ s` such that
passing from `s` to `s + 1` allows doubling the first and raising the second to the power `τ.dim s`.
The field is small of level `s` (`IsSmallNumberField`): its degree is at most `τ.dim s` and its
absolute discriminant at most `τ s`.

For prescribed arguments (`exists_polar_norm_sub_le`), take an algebraic integer near a large point
of `K ⊗ ℝ` with these arguments. For independence (`exists_independent`), take `u = Q + y` for an
integral generator `y` of `K` and a large `Q ∈ ℕ`. In a relation, the conjugate with the largest
exponent would divide the product of the others, hence the product of its differences from them,
which is too small. `Lib.Lie.Automorphism.Centralizer` uses both results to construct rational
automorphisms of a Lie algebra.
-/

open NumberField Complex

/-- A nonzero algebraic integer in `ℂ` has absolute value at least `1` after some automorphism of
`ℂ`. -/
theorem IsIntegral.exists_one_le_norm_ringEquiv {x : ℂ} (integral : IsIntegral ℤ x) (ne : x ≠ 0) :
    ∃ σ : ℂ ≃+* ℂ, 1 ≤ ‖σ x‖ := by
  let L := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional integral.tower_top
  let a : 𝓞 L := ⟨IntermediateField.AdjoinSimple.gen ℚ x, isIntegral_algebraMap_iff.1 integral⟩
  obtain ⟨φ, le⟩ := exists_conjugate_one_le_norm (α := a) fun zero ↦ ne congr((($zero : L) : ℂ))
  obtain ⟨σ, rfl⟩ := surjective_comp (algebraMap L ℂ) φ
  exact ⟨σ, le⟩

/-- In a nontrivial multiplicative relation among nonzero algebraic integers, one of them divides
the product of the others. -/
theorem NumberField.exists_dvd_prod_erase {α : Type*} [Fintype α] [DecidableEq α] {z : α → 𝓞 ℂ}
    (ne : ∀ i, (z i : ℂ) ≠ 0) {w : α → ℤ} (w_ne : w ≠ 0)
    (relation : ∏ i, (z i : ℂ) ^ w i = 1) : ∃ i, z i ∣ ∏ j ∈ Finset.univ.erase i, z j := by
  -- Let `i` have the exponent of largest size. Up to inverting the relation it is `m > 0`.
  -- Multiplied by the `m`-th power of the product of the others, the relation has no negative
  -- exponent. So the divisibility holds for the `m`-th powers.
  have : Nonempty α := (Function.ne_iff.1 w_ne).nonempty
  obtain ⟨i, largest⟩ := Finite.exists_max (|w ·|)
  wlog nonneg : 0 ≤ w i generalizing w
  · exact this (w := -w) (by simpa) (by simpa) (by simpa) (by simp; omega)
  obtain ⟨m, eq⟩ := Int.eq_ofNat_of_zero_le nonneg
  have m_ne : m ≠ 0 := fun zero ↦ w_ne (funext (by simpa [eq, zero] using largest))
  have power : (∏ j ∈ Finset.univ.erase i, z j) ^ m =
      z i ^ m * ∏ j ∈ Finset.univ.erase i, z j ^ (w j + m).toNat := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), eq] at relation
    ext
    simp [← zpow_natCast, show ∀ j, 0 ≤ w j + m by grind, zpow_add₀, ne,
      Finset.prod_mul_distrib, Finset.prod_zpow, ← mul_assoc, relation]
  have := IsIntegrallyClosed.of_isIntegrallyClosedIn (𝓞 ℂ) ℂ
  exact ⟨i, (IsIntegrallyClosed.pow_dvd_pow_iff m_ne).1 ⟨_, power⟩⟩

/-- **Large conjugates that lie close together are independent.** Let the conjugates `φ u` of an
algebraic integer `u ∈ K` be distinct, differ by at most `R ≥ 1`, and exceed `R ^ [K : ℚ]` in
absolute value. Then `∏ φ u ^ w φ = 1` only if all the integers `w φ` are zero. -/
theorem NumberField.eq_zero_of_prod_zpow_eq_one {K : Type} [Field K] [NumberField K] {u : 𝓞 K}
    (injective : Function.Injective fun φ : K →+* ℂ ↦ φ u) {R : ℝ} (one_le : 1 ≤ R)
    (close : ∀ φ ψ : K →+* ℂ, ‖φ u - ψ u‖ ≤ R)
    (large : ∀ φ : K →+* ℂ, R ^ Module.finrank ℚ K < ‖φ u‖) {w : (K →+* ℂ) → ℤ}
    (relation : ∏ φ, φ u ^ w φ = 1) : w = 0 := by
  -- Otherwise some conjugate `z ι` divides the product of the others, among the algebraic integers.
  classical
  by_contra w_ne
  let z (φ : K →+* ℂ) := RingOfIntegers.mapRingHom φ u
  obtain ⟨ι, dvd⟩ := exists_dvd_prod_erase (z := z)
    (fun φ ↦ norm_pos_iff.1 ((large φ).trans' (by positivity))) w_ne relation
  set S := Finset.univ.erase ι
  -- So it divides the product of the differences, with a quotient `x ≠ 0`.
  obtain ⟨x, x_eq⟩ : z ι ∣ ∏ φ ∈ S, (z φ - z ι) := by
    simpa [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] using dvd
  replace x_eq : ∏ φ ∈ S, (φ u - ι u) = ι u * x := by simpa [z] using congr(($x_eq : ℂ))
  have x_ne : (x : ℂ) ≠ 0 := right_ne_zero_of_mul <| x_eq ▸ Finset.prod_ne_zero_iff.2
    fun φ mem ↦ sub_ne_zero.2 (injective.ne (Finset.ne_of_mem_erase mem))
  -- Some conjugate of `x` has absolute value at least one. But the conjugates of `u` exceed the
  -- products of differences.
  obtain ⟨σ, le : 1 ≤ ‖σ x‖⟩ := x.isIntegral_coe.exists_one_le_norm_ringEquiv x_ne
  refine (large (σ.toRingHom.comp ι)).not_ge ?_
  calc ‖σ (ι u)‖ ≤ ‖σ (ι u * x)‖ := by grw [map_mul, norm_mul, ← le, mul_one]
    _ = ∏ φ ∈ S, ‖σ.toRingHom.comp φ u - σ.toRingHom.comp ι u‖ := by simp [← x_eq]
    _ ≤ _ := by grw [close, Finset.prod_const, S.card_le_univ, Embeddings.card]

open Module in
/-- Some algebraic integer of `K` with pairwise distinct conjugates, hence a generator of `K`, has
house at most `[K : ℚ] ^ 2 * exp (logDegreeRootDiscr K)`. -/
theorem NumberField.exists_injective_house_le (K : Type) [Field K] [NumberField K] :
    ∃ θ : 𝓞 K, Function.Injective (fun φ : K →+* ℂ ↦ φ θ) ∧
      house (θ : K) ≤ finrank ℚ K ^ 2 * Real.exp (logDegreeRootDiscr K) := by
  -- A combination of a small basis with small coefficients is a primitive element.
  obtain ⟨b, hb⟩ := exists_basis_house_le K
  obtain ⟨c, c_le, primitive⟩ :=
    IntermediateField.exists_primitive_element_coeff_le_finrank b.adjoin_range_eq_top
  rw [Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ fun _ ↦ IsAlgClosed.splits _] at primitive
  obtain ⟨integral, house_le⟩ := isIntegral_and_house_sum_le hb c_le
  exact ⟨⟨∑ i, c i * b i, integral⟩, primitive.comp (RingHom.equivRatAlgHom K ℂ).injective,
    by simpa [sq, mul_assoc] using! house_le⟩

namespace IntermediateField.IsSmallNumberField

variable {K : IntermediateField ℚ ℂ} [NumberField K] {τ : GrowthScale} {s : ℕ}
  (hK : K.IsSmallNumberField τ s)
include hK

/-- **Prescribed arguments.** Let `K` have degree at most `τ.dim s` and absolute discriminant at
most `τ s`, on a growth scale `τ`. Let the angles `ψ φ` be opposite at complex conjugate embeddings.
Then the conjugates `φ u` of some algebraic integer `u ≠ 0` have absolute value at most `τ (s + 15)`
and arguments `θ φ` within `1 / τ s` of the `ψ φ`. The number `15` is a
generous count of the steps of the scale that the construction takes. -/
theorem exists_polar_norm_sub_le {ψ : (K →+* ℂ) → ℝ}
    (odd : ∀ φ, ψ (ComplexEmbedding.conjugate φ) = -ψ φ) :
    ∃ u : Kˣ, IsIntegral ℤ u.1 ∧ house u.1 ≤ τ (s + 15) ∧
      ∃ θ : (K →+* ℂ) → ℝ, (∀ φ : K →+* ℂ, ‖φ u‖ * exp (θ φ * I) = φ u) ∧
        ‖θ - ψ‖ ≤ (τ s : ℝ)⁻¹ := by
  -- Take `u` near the point `x` with these arguments and a large absolute value. Its conjugates
  -- are `x φ (1 + r φ)` with a tiny `r φ`.
  let x (φ) := τ (s + 10) * exp (ψ φ * I)
  have norm_x (φ) : ‖x φ‖ = τ (s + 10) := by simp [x]
  obtain ⟨u, near⟩ : ∃ u : 𝓞 K, ∀ φ : K →+* ℂ, ‖x φ - φ u‖ ≤ τ (s + 5) :=
    (exists_integer_norm_sub_le (by simp [x, odd, ← exp_conj])).imp
      fun _ le φ ↦ (le φ).trans hK.exp_logDegreeRootDiscr_le
  let r (φ : K →+* ℂ) := (φ u - x φ) / x φ
  have x_ne (φ) : x φ ≠ 0 := norm_pos_iff.1 ((τ.cast_pos _).trans_eq (norm_x φ).symm)
  have u_eq (φ) : φ u = x φ * (1 + r φ) := by simp [r, mul_add, mul_div_cancel₀, x_ne]
  have r_le (φ) : 2 * ‖r φ‖ ≤ (τ s : ℝ)⁻¹ := by
    grw [norm_div, norm_sub_rev, near, norm_x, ← mul_div_assoc, div_eq_mul_inv]
    exact GrowthScale.mul_inv_le_inv (by small)
  have half (φ) : ‖r φ‖ ≤ 1 / 2 := by linarith [r_le φ, τ.inv_le_one s]
  have ne : (u : K) ≠ 0 := fun zero ↦ by
    linarith [half (algebraMap K ℂ), show ‖r (algebraMap K ℂ)‖ = 1 by simp [r, zero, x_ne]]
  refine ⟨.mk0 u ne, u.isIntegral_coe, house_le_iff_forall_embedding.2 fun φ ↦ ?_,
    fun φ ↦ ψ φ + arg (1 + r φ), fun φ ↦ ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_⟩
  · grw [Units.val_mk0, norm_le_norm_add_norm_sub (x φ), near, norm_x]
    small
  · -- Arguments add in products.
    simp [u_eq, x, add_mul, exp_add, mul_mul_mul_comm]
  · calc _ = |(log (1 + r φ)).im| := by simp [log_im]
      _ ≤ 3 / 2 * ‖r φ‖ := (abs_im_le_norm _).trans (norm_log_one_add_half_le_self (half φ))
      _ ≤ _ := by linarith [r_le φ, norm_nonneg (r φ)]

/-- **Independent conjugates.** Let `K` have degree at most `τ.dim s` and absolute discriminant at
most `τ s`. Then the conjugates of some algebraic integer `u ≠ 0` have absolute value at most
`τ (s + 30)` and are multiplicatively independent. -/
theorem exists_independent : ∃ u : Kˣ, IsIntegral ℤ u.1 ∧ house u.1 ≤ τ (s + 30) ∧
    ∀ w : (K →+* ℂ) → ℤ, ∏ φ, φ u ^ w φ = 1 → w = 0 := by
  -- Add a large natural number to an algebraic integer `y` with distinct, bounded conjugates.
  obtain ⟨y, injective, house_le⟩ := exists_injective_house_le K
  have y_le (φ : K →+* ℂ) : ‖φ y‖ ≤ τ (s + 10) := (norm_embedding_le_house ..).trans <|
    house_le.trans (by small [hK.finrank_le, hK.exp_logDegreeRootDiscr_le])
  let u := y + τ (s + 25)
  have u_eq (φ : K →+* ℂ) : φ u = φ y + τ (s + 25) := by simp [u]
  have close (φ ψ : K →+* ℂ) : ‖φ u - ψ u‖ ≤ τ (s + 15) := by
    simpa [u_eq] using by small [y_le φ, y_le ψ]
  have large (φ : K →+* ℂ) : (τ (s + 15) : ℝ) ^ Module.finrank ℚ K < ‖φ u‖ := by
    have room : τ (s + 15) ^ Module.finrank ℚ K + 1 + ‖φ y‖ ≤ τ (s + 25) := by
      small [y_le φ, hK.finrank_le]
    linarith [show τ (s + 25) ≤ ‖φ u‖ + ‖φ y‖ by simpa [u_eq] using norm_sub_le (φ u) (φ y)]
  have ne : (u : K) ≠ 0 := fun zero ↦ (large (algebraMap K ℂ)).not_ge (by simp [zero])
  have u_le (φ : K →+* ℂ) : ‖φ u‖ ≤ τ (s + 30) := u_eq φ ▸ by small [y_le φ]
  exact ⟨.mk0 u ne, u.isIntegral_coe, house_le_iff_forall_embedding.2 u_le,
    fun _ ↦ eq_zero_of_prod_zpow_eq_one (fun _ _ eq ↦ injective (by simpa [u_eq] using eq))
      (τ.one_le_cast _) close large⟩

end IntermediateField.IsSmallNumberField
