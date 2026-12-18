import Lib.Modular.Forms.Hecke
import Lib.Valuation.Congruence

/-!
# The action of `Aut ℂ` on the points of `Y(N)`

This file describes how an automorphism `σ` of `ℂ` acts on the values `f Y τ` of the arithmetic
modular functions. For an invertible matrix `Y` modulo `N`, which gives the level structure, these
are classically the functions over `ℤ` on `Y(N)`. If `σ (j τ) = j τ'`, there is a matrix `M` with
`σ (f 1 τ) = f M τ'` for all `f` (`exists_isGaloisMatrix`), obtained from the action of `σ` on
`q`-expansions. This Galois matrix describes `σ` on the `N`-torsion. Its determinant is the
cyclotomic character, and without complex multiplication (`NonCM`) it is unique up to sign
(`NonCM.eq_or_eq_neg_of_forall_eq`).

Let `M` and `M'` be Galois matrices of `σ` at the two ends of an isogeny `X`. Without complex
multiplication, there is an isogeny `X'` of the same degree between the conjugate curves with
`M' X = X' M` modulo `N` (`IsGaloisMatrix.exists_isIsogeny_mul_eq`). The files on the torsion
representation, central curves and the size of Hecke points use these results.

Reference: Shimura, Introduction to the Arithmetic Theory of Automorphic Functions, 1971, ch. 6;
Lang, Elliptic Functions, 1973, ch. 6.
-/

open UpperHalfPlane Matrix
open ProfiniteInt (cyclotomic isUnit_cyclotomic)
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace Modular

variable {N : ℕ} [NeZero N] {σ ρ : ℂ ≃+* ℂ} {τ τ' τ'' τ₁ τ₂ τ₁' τ₂' : ℍ} {M M' : MatMod N}
  {X : MatInt}

/-- `M` is a Galois matrix of `σ` from `τ` to `τ'`: the automorphism `σ` carries the elliptic curve
of `τ` to that of `τ'` and acts on the `N`-torsion through `M`, up to an automorphism of the curve,
which is a sign unless `j τ` is `0` or `1728`. This is expressed by the arithmetic modular functions
of level `N`: `σ` carries their values at `τ` to their values at `τ'` with the level structure
`M`. This last sentence is the definition; for torsion points see `exists_torsionRep`. -/
def IsGaloisMatrix (σ : ℂ ≃+* ℂ) (τ τ' : ℍ) (M : MatMod N) : Prop :=
  ∀ f ∈ arithmeticForms N 0, σ (f 1 τ) = f M τ'

namespace IsGaloisMatrix

/-- `σ` carries the value at `τ` with any level structure `Y` to the value at `τ'` with the level
structure `M Y`. -/
theorem map_apply (h : IsGaloisMatrix σ τ τ' M) {f} (hf : f ∈ arithmeticForms N 0) (Y) :
    σ (f Y τ) = f (M * Y) τ' := by
  simpa only [one_mul] using h _ (hf.comp_mul_right Y)

/-- An automorphism with a Galois matrix from `τ` to `τ'` carries `j τ` to `j τ'`. -/
theorem map_jInvariant (h : IsGaloisMatrix σ τ τ' M) : σ (jInvariant τ) = jInvariant τ' := by
  simpa using h _ jFunction_mem_arithmeticForms

/-- The determinant of a Galois matrix is the cyclotomic character: `σ ζ_N = ζ_N ^ det M`. -/
theorem det_eq (h : IsGaloisMatrix σ τ τ' M) : M.det = (cyclotomic σ).reduce N :=
  ZMod.injective_stdAddChar <| by
    simpa [map_stdAddChar] using (h _ stdAddChar_det_mem_arithmeticForms).symm

/-- A Galois matrix is invertible. -/
theorem isUnit (h : IsGaloisMatrix σ τ τ' M) : IsUnit M := by
  simp [isUnit_iff_isUnit_det, h.det_eq, (isUnit_cyclotomic σ).map]

/-- The product of Galois matrices is a Galois matrix of the composite automorphism. -/
theorem trans (h : IsGaloisMatrix σ τ τ' M) (h' : IsGaloisMatrix ρ τ' τ'' M') :
    IsGaloisMatrix (σ.trans ρ) τ τ'' (M' * M) := fun f hf ↦ by
  rw [RingEquiv.trans_apply, h f hf, h'.map_apply hf]

/-- The inverse `M'` of a Galois matrix `M` is a Galois matrix of the inverse automorphism. -/
theorem symm (h : IsGaloisMatrix σ τ τ' M) (inverse : M * M' = 1) :
    IsGaloisMatrix σ.symm τ' τ M' := fun f hf ↦ by
  rw [σ.symm_apply_eq, h.map_apply hf, inverse]

/-- Replacing the target `τ'` by `g τ'`, for `g ∈ SL(2, ℤ)`, replaces a Galois matrix `M` by
`g M`. -/
theorem smul (h : IsGaloisMatrix σ τ τ' M) (g : SL(2, ℤ)) :
    IsGaloisMatrix σ τ (g • τ') (reduce N g * M) := fun f hf ↦ by
  rw [h f hf, hf.apply_smul]

/-- An integer matrix that is a Galois matrix modulo `L` is one modulo each `N ∣ L`. -/
theorem of_dvd {L : ℕ} [NeZero L] (h : IsGaloisMatrix σ τ τ' (reduce L X)) (dvd : N ∣ L) :
    IsGaloisMatrix σ τ τ' (reduce N X) := fun f hf ↦ by
  obtain ⟨F, hF, F_eq⟩ := hf.exists_of_dvd dvd
  simpa only [F_eq, map_one, mapMatrix_reduce] using h F hF

end IsGaloisMatrix

variable (N τ) in
/-- The group of the pairs `(σ, M)` of an automorphism of `ℂ` that fixes `j τ` and a Galois matrix
of `σ` from `τ` to itself. -/
def galoisGraph : Subgroup ((ℂ ≃+* ℂ) × GL (Fin 2) (ZMod N)) where
  carrier := {x | IsGaloisMatrix x.1 τ τ x.2.1}
  one_mem' _ _ := rfl
  mul_mem' h h' := h'.trans h
  inv_mem' h := h.symm (Units.mul_inv _)

variable (N τ) in
/-- The group of all Galois matrices from `τ` to itself. Without complex multiplication it is
classically the image of the Galois representation on the `N`-torsion over `ℚ(j τ)`, with `-1`
adjoined. -/
abbrev galoisImage : Subgroup (GL (Fin 2) (ZMod N)) := (galoisGraph N τ).map (.snd ..)

/-! ### Existence -/

/-- **Existence of Galois matrices.** An automorphism of `ℂ` that carries `j τ` to `j τ'` has a
Galois matrix from `τ` to `τ'` in every level `N`. There is no formula for the matrix here. At
points with complex multiplication, Shimura's reciprocity law gives one if `σ` fixes the imaginary
quadratic field. -/
theorem exists_isGaloisMatrix (hj : σ (jInvariant τ) = jInvariant τ') (N : ℕ) [NeZero N] :
    ∃ M : MatMod N, IsGaloisMatrix σ τ τ' M := by
  -- If `σ ζ_N = ζ_N ^ s`, then `σ` acts on the expansions through `diag(s, 1)`. It acts on the
  -- values in the same way, up to one change `W` of the level structure.
  obtain ⟨W, hW⟩ := exists_sheet_map_apply_eq_of_isConjugate (N := N) hj (1 : MatMod N)
  refine ⟨cyclotomicMatrix N σ * W, fun f hf => ?_⟩
  simpa [-cons_mul] using hW _ hf.mem_forms _ (hf.isConjugate σ)

/-! ### Uniqueness -/

/-- Let `τ` have no complex multiplication. If `f M τ = f M' τ` for all arithmetic modular functions
`f`, then `M = ± M'`. -/
theorem NonCM.eq_or_eq_neg_of_forall_eq (hτ : NonCM τ)
    (eq : ∀ f ∈ arithmeticForms N 0, f M τ = f M' τ) : M = M' ∨ M = -M' := by
  -- Otherwise a form `f` of weight `2 k` separates them, and so does `(E₄ E₆ / Δ) ^ k f`.
  by_contra ne
  obtain ⟨k, f, hf, separates⟩ := exists_mem_arithmeticForms_ne ne
  obtain ⟨F, hF, F_eq⟩ := hf.exists_apply_eq_mul_div k k k (by ring)
  simpa [F_eq, ModularForm.discriminant_ne_zero, mul_ne_zero_iff.1 hτ.E₄_mul_E₆_ne_zero,
    separates τ] using (eq F hF).symm

/-! ### Isogenies -/

/-- **Conjugation of isogenies.** Let `M` be a Galois matrix of `σ` from `τ₁` to `τ₁'`, let `X` be
an isogeny from `τ₁` to `τ₂`, and let `σ (j τ₂) = j τ₂'`. Then there is an isogeny `X'` from `τ₁'`
to `τ₂'` of the same degree with `σ (f X τ₂) = f (X' M) τ₂'` for all arithmetic modular functions
`f`. -/
theorem IsGaloisMatrix.exists_isIsogeny_map_apply_reduce_eq (hM : IsGaloisMatrix σ τ₁ τ₁' M)
    (hX : IsIsogeny X τ₁ τ₂)
    (h₂ : σ (jInvariant τ₂) = jInvariant τ₂') : ∃ X', IsIsogeny X' τ₁' τ₂' ∧ X'.det = X.det ∧
      ∀ f ∈ arithmeticForms N 0, σ (f (reduce N X) τ₂) = f (reduce N X' * M) τ₂' := by
  -- Evaluation at a point `Z τ` is a character `χ` of the ring of arithmetic functions, and the sum
  -- over all `Z` is arithmetic. By the independence of characters, `σ` carries the character of `Z`
  -- to that of some `Z'`. For `X = γ Z` take `X' = γ' Z'`.
  obtain ⟨m, Z, hZ, γ, rfl, rfl⟩ := hX.exists_mem_heckeReps
  let χ (ρ : ℂ ≃+* ℂ) (W τ Z) : arithmeticForms N 0 →* ℂ :=
    ⟨⟨fun f => ρ (f.1 (reduce N Z * W) (moebiusAct Z τ)), map_one ρ⟩, fun _ _ => map_mul ρ _ _⟩
  have trace (f) : ∑ Z ∈ heckeReps m, χ σ 1 τ₁ Z f = ∑ Z ∈ heckeReps m, χ (.refl ℂ) M τ₁' Z f := by
    simpa [χ, heckeOperator_apply, slash] using hM _ (f.2.heckeOperator m)
  obtain ⟨Z', hZ', eq⟩ := MonoidHom.exists_eq_of_sum_eq trace hZ
  have conj (f) (hf : f ∈ arithmeticForms N 0) :
      σ (f (reduce N Z) (moebiusAct Z τ₁)) = f (reduce N Z' * M) (moebiusAct Z' τ₁') := by
    simpa [χ] using congr($eq.symm ⟨f, hf⟩)
  obtain ⟨γ', rfl⟩ : ∃ γ' : SL(2, ℤ), γ' • moebiusAct Z' τ₁' = τ₂' := by
    rw [← jInvariant_eq_iff, ← h₂, jInvariant_smul, ← coe_jFunction N,
      conj _ jFunction_mem_arithmeticForms]
  refine ⟨γ' * Z', (isIsogeny_coe_iff.2 rfl).mul (isIsogeny_moebiusAct hZ' _), ?_, fun f hf => ?_⟩
  · simp [det_of_mem_heckeReps hZ, det_of_mem_heckeReps hZ']
  · simp only [map_mul, mul_assoc, hf.apply_smul, conj f hf]

/-- Let `M` and `M'` be Galois matrices of `σ` at the two ends of an isogeny `X`, without complex
multiplication. Then `M' X = X' M` modulo `N` for an isogeny `X'` of the same degree. -/
theorem IsGaloisMatrix.exists_isIsogeny_mul_eq (hM : IsGaloisMatrix σ τ₁ τ₁' M)
    (hM' : IsGaloisMatrix σ τ₂ τ₂' M') (hτ : NonCM τ₂') (hX : IsIsogeny X τ₁ τ₂) :
    ∃ X', IsIsogeny X' τ₁' τ₂' ∧ X'.det = X.det ∧ M' * reduce N X = reduce N X' * M := by
  -- For the conjugate `Y` of `X` all functions agree at `M' X` and `Y M`. Take `X' = ± Y`.
  obtain ⟨Y, hY, det_Y, conj⟩ := hM.exists_isIsogeny_map_apply_reduce_eq hX hM'.map_jInvariant
  obtain comm | comm : M' * reduce N X = reduce N Y * M ∨ M' * reduce N X = -(reduce N Y * M) :=
    hτ.eq_or_eq_neg_of_forall_eq fun f hf => (hM'.map_apply hf _).symm.trans (conj f hf)
  · exact ⟨Y, hY, det_Y, comm⟩
  · exact ⟨(-1 : ℤ) • Y, (isIsogeny_smul_iff (by simp)).2 hY, by simp [det_Y, det_neg],
      by simp [comm]⟩

/-- If `τ` has no complex multiplication and `σ (j τ) = j τ'`, then `τ'` has none either. -/
theorem NonCM.conj (hτ : NonCM τ) (hj : σ (jInvariant τ) = jInvariant τ') : NonCM τ' := by
  -- An endomorphism of `τ'` is conjugate to a scalar `k`, so it is `k` modulo a large `N`. Hence
  -- its lower left entry vanishes.
  refine fun X hX => ⟨X 1 1, hX.eq_smul_one ?_⟩
  let N := (X 1 0).natAbs + 1
  obtain ⟨M, hM⟩ := exists_isGaloisMatrix (σ.symm_apply_eq.2 hj.symm) N
  obtain ⟨X', hX', -, comm⟩ := hM.exists_isIsogeny_mul_eq hM hτ hX
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, X' = k • 1 := hτ X' hX'
  -- Cancel `M` in `M X = k M`.
  have scalar : reduce N X = k • 1 :=
    hM.isUnit.mul_left_cancel (by simp [comm, Int.cast_comm])
  have dvd : (N : ℤ) ∣ X 1 0 := by
    simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd] using congr($scalar 1 0)
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (Nat.lt_succ_self _)]

end Modular
