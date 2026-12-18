import Mathlib

/-!
# Pairings given by a linear form on an algebra

This file reduces a bilinear pairing given by multiplication to the standard dot product. Let `F` be
a commutative algebra over a field `k`, and `A`, `B` finite-dimensional subspaces of `F`. A linear
form `P` on `F` pairs them by `(ζ, η) ↦ P (ζ η)`. The kernel of the pairing in `A` (`pairingKer`)
consists of the `ζ ∈ A` that pair to zero with all of `B`.

There are linear maps of `A` and `B` onto some `k ^ m` that turn the pairing into the dot product
(`exists_eq_dotProduct`); they come from a basis of the space of linear forms that `A` induces on
`B`. So the kernels in `A` and in `B` both have codimension `m` (`finrank_pairingKer_add`).
`New.Curves.CanonicalClass.FunctionField.FrobeniusPairing` applies this to spaces of pluricanonical
forms on a curve.
-/

open Function Module Submodule

namespace Module.Dual

variable {k F : Type*} [Field k] [CommRing F] [Algebra k F] (P : Dual k F) (A B : Submodule k F)

/-- The left kernel of the pairing `(ζ, η) ↦ P (ζ η)` of `A` with `B`: the `ζ ∈ A` with
`P (ζ η) = 0` for all `η ∈ B`. -/
def pairingKer : Submodule k F := A ⊓ P.ker / B

variable {P A B} in
theorem mem_pairingKer {ζ : F} : ζ ∈ P.pairingKer A B ↔ ζ ∈ A ∧ ∀ η ∈ B, P (ζ * η) = 0 := .rfl

theorem pairingKer_le : P.pairingKer A B ≤ A := inf_le_left

instance [FiniteDimensional k A] : FiniteDimensional k (P.pairingKer A B) :=
  finiteDimensional_of_le inf_le_left

/-- **Normal form of a pairing.** Let the linear form `P` on the algebra `F` pair the subspaces `A`
and `B` by `P (ζ η)`, with `A` finite-dimensional. There are linear maps `ℓ` of `A` and `ℓ'` of `B`
onto some `k ^ m` such that `P (ζ η)` is the dot product of `ℓ ζ` and `ℓ' η`; so `m` is the rank. -/
theorem exists_eq_dotProduct [FiniteDimensional k A] :
    ∃ (m : ℕ) (ℓ : A →ₗ[k] Fin m → k) (ℓ' : B →ₗ[k] Fin m → k), Surjective ℓ ∧
      Surjective ℓ' ∧ ∀ (ζ : A) (η : B), P (ζ * η) = ℓ ζ ⬝ᵥ ℓ' η := by
  -- The members of `A` give forms on `B`. Let `ℓ'` list the values of a basis `e` of these forms,
  -- and let `ℓ` be the coordinates in this basis.
  let Φ : A →ₗ[k] Dual k B := ((LinearMap.mul k F).compr₂ P).domRestrict₁₂ A B
  let e := finBasis k Φ.range
  let ℓ' := e.dualBasis.equivFun.toLinearMap ∘ₗ Φ.range.subtype.flip
  have onto' : Surjective ℓ' := e.dualBasis.equivFun.surjective.comp
    (LinearMap.flip_surjective_iff₁.2 Φ.range.injective_subtype)
  refine ⟨_, e.equivFun.toLinearMap ∘ₗ Φ.rangeRestrict, ℓ',
    e.equivFun.surjective.comp Φ.surjective_rangeRestrict, onto', fun ζ η ↦ ?_⟩
  calc P (ζ * η) = (∑ s, e.repr (Φ.rangeRestrict ζ) s • e s).1 η := by rw [e.sum_repr]; rfl
    _ = _ := by simp [ℓ', dotProduct, -Basis.sum_repr]

variable {P A B} in
/-- Let `ℓ` and `ℓ'` map `A` and `B` onto `k ^ m` and turn the pairing into the dot product. Then
the kernel of the pairing in `A` is the kernel of `ℓ`, and has codimension `m`. -/
theorem pairingKer_eq_map_ker [FiniteDimensional k A] {m : ℕ} {ℓ : A →ₗ[k] Fin m → k}
    {ℓ' : B →ₗ[k] Fin m → k} (onto : Surjective ℓ) (onto' : Surjective ℓ')
    (eq : ∀ (ζ : A) (η : B), P (ζ * η) = ℓ ζ ⬝ᵥ ℓ' η) :
    P.pairingKer A B = ℓ.ker.map A.subtype ∧ finrank k (P.pairingKer A B) + m = finrank k A := by
  have zero_iff (ζ : A) : ℓ ζ = 0 ↔ ∀ η : B, P (ζ * η) = 0 := by
    simp only [← dotProduct_eq_zero_iff, onto'.forall, eq]
  have ker : P.pairingKer A B = ℓ.ker.map A.subtype := ext fun ζ ↦ by
    simp [mem_pairingKer, zero_iff, and_comm]
  rw [ker, finrank_map_subtype_eq, ← ℓ.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.2 onto]
  simp [add_comm]

variable [FiniteDimensional k A]

/-- The kernel of the pairing in `A` and its kernel in `B` have the same codimension. -/
theorem finrank_pairingKer_add [FiniteDimensional k B] :
    finrank k (P.pairingKer A B) + finrank k B = finrank k (P.pairingKer B A) + finrank k A := by
  obtain ⟨m, ℓ, ℓ', onto, onto', eq⟩ := P.exists_eq_dotProduct A B
  linarith [(pairingKer_eq_map_ker onto onto' eq).2, (pairingKer_eq_map_ker onto' onto
    fun η ζ ↦ by rw [mul_comm, eq, dotProduct_comm]).2]

variable {P A B} in
/-- Let `A` be finite-dimensional, and `φ` a linear form on `F` that vanishes at each `η ∈ B` that
pairs to zero with all of `A`. Then there is a `ζ ∈ A` with `φ η = P (ζ η)` for all `η ∈ B`. -/
theorem exists_forall_eq_apply_mul {φ : Dual k F} (zero : ∀ η ∈ P.pairingKer B A, φ η = 0) :
    ∃ ζ ∈ A, ∀ η ∈ B, φ η = P (ζ * η) := by
  -- On `B` the form `φ` vanishes where all forms `P (ζ ·)` do, so it is one of them.
  let Φ := ((LinearMap.mul k F).compr₂ P).domRestrict₁₂ A B
  have vanishes : φ.domRestrict B ∈ Φ.flip.ker.dualAnnihilator := (mem_dualAnnihilator _).2
    fun η hη ↦ zero η ⟨η.2, fun ζ mem ↦ by simpa [mul_comm] using! congr($hη ⟨ζ, mem⟩)⟩
  obtain ⟨ζ, eq⟩ : φ.domRestrict B ∈ Φ.range :=
    Φ.flip.dualAnnihilator_ker_eq_range_flip.le vanishes
  exact ⟨ζ, ζ.2, fun η hη ↦ congr($eq ⟨η, hη⟩).symm⟩

end Module.Dual
