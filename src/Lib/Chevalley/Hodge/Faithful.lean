import Lib.Chevalley.Hodge.Parabolic
import Lib.Chevalley.RootSystem.Subalgebra

/-!
# The action on the tangent space is faithful

This file shows that in characteristic zero an element whose vector field on the flag variety
vanishes to second order at the base point has degree one, if there are no compact factors. Let
`𝔤 = 𝔤₋₁ + 𝔤₀ + 𝔤₁` be the grading of a split semisimple Lie algebra by a minuscule cocharacter `μ`.
The *tangent space* is `𝔤₋₁`, and `𝔠` (`compactPart`) is the centraliser of `𝔤₋₁ + 𝔤₁`, classically
the sum of the simple factors on which `μ` vanishes.

Let `𝔠 = 0`. Over a ring `R` of *large characteristic* (the integers from `1` to a bound depending
on `𝔤` are units), `𝔤₋₁` and `𝔤₁` generate `𝔤` (`eq_top_of_coweight_lie_mem`). Over a field of
characteristic zero, a vector whose brackets all lie in `𝔤₀ + 𝔤₁` lies in `𝔤₁`
(`coweight_lie_eq_self`); so there `𝔤₀` acts faithfully on `𝔤₋₁`. Read by `Hodge.StructureGroup`,
`Crystalline.Extension` and `Jet.Graded`.

Reference: Kobayashi–Nagano, On filtered Lie algebras and geometric structures I, 1964 (for graded
Lie algebras of the first kind).
-/

open Matrix

variable {n d : ℕ} {R : Type} [CommRing R]

namespace MinusculeChevalleyLattice

open ChevalleyLattice

variable {H : MinusculeChevalleyLattice n d}

/-- Let `μ` vanish on no simple factor (`compactPart` is zero over some field `K` of characteristic
zero), and let `R` have large characteristic. Then the odd part `[μ, 𝔤] = 𝔤₋₁ + 𝔤₁` generates the
Lie algebra over `R`: a subalgebra `M` that contains it is everything. -/
theorem eq_top_of_coweight_lie_mem (hR : H.IsLargeCharacteristic R) {K : Type} [Field K]
    [CharZero K] (noncompact : H.compactPart K H.μ = ⊥) {M : Submodule R (Fin n → R)}
    (hM : M.IsSubalgebra) (odd : ∀ x, ⁅H.coweight R H.μ, x⁆ ∈ M) : M = ⊤ := by
  have moving {j} (hj : H.degree H.μ j ≠ 0) : Pi.single j 1 ∈ M := by
    have mem := odd (Pi.single j 1)
    obtain eq | eq | eq := H.degree_cases j <;> simp_all [coweight_lie_single]
  -- A root vector of degree zero is a bracket of two odd ones up to a unit.
  have rootVector {i} (root : H.wt i ≠ 0) : Pi.single i 1 ∈ M := by
    refine (ne_or_eq (H.degree H.μ i) 0).elim moving fun zero ↦ ?_
    obtain ⟨j, k, hj, hk, sum : H.wt i = H.wt j + H.wt k⟩ := exists_wt_eq_add noncompact root zero
    exact hR.single_mem_of_wt_eq_add hM root (wt_ne_zero_of_degree_ne_zero hj)
      (wt_ne_zero_of_degree_ne_zero hk) sum (moving hj) (moving hk)
  exact hR.eq_top_of_simple_mem hM fun a ↦ ⟨rootVector (by simp), rootVector (by simp)⟩

local notation "𝛍" => coweight (toChevalleyLattice H) _ (MinusculeChevalleyLattice.μ H)

variable (H) in
/-- The degrees are `-1, 0, 1`, so `(ad μ)³ = ad μ`. -/
theorem lie_lie_lie_coweight (x : Fin n → R) : ⁅𝛍, ⁅𝛍, ⁅𝛍, x⁆⁆⁆ = ⁅𝛍, x⁆ := funext fun i ↦ by
  obtain eq | eq | eq := H.degree_cases i <;> simp [coweight_lie_apply, eq]

variable {K : Type} [Field K] [CharZero K]

/-- Over a field of characteristic zero, a matrix that intertwines the operators `ad μ` of two
minuscule Chevalley lattices keeps degrees. -/
theorem apply_eq_zero_of_degree_ne {m d'} {H' : MinusculeChevalleyLattice m d'}
    {S : Matrix _ _ K} (graded : H.ad K 𝛍 * S = S * H'.ad K (H'.coweight K H'.μ)) {i j}
    (ne : H.degree H.μ i ≠ H'.degree H'.μ j) : S i j = 0 := by
  simpa [ad_coweight, mul_comm, ne] using congrFun₂ graded i j

/-- The bracket of two vectors of the odd part `[μ, 𝔤]` has degree zero, as there are no degrees
`± 2`. -/
theorem lie_lie_lie_eq_zero (x y : Fin n → K) : ⁅𝛍, ⁅⁅𝛍, x⁆, ⁅𝛍, y⁆⁆⁆ = 0 := by
  have cube := H.lie_lie_lie_coweight ⁅⁅𝛍, x⁆, ⁅𝛍, y⁆⁆
  simp only [leibniz_lie 𝛍 ⁅𝛍, _⁆, lie_add, lie_lie_lie_coweight] at cube ⊢
  linear_combination (norm := module) (3⁻¹ : K) • cube

/-- Over a field of characteristic zero, the compact factors are the centraliser of the odd part,
the image of `ad μ`. -/
theorem mem_compactPart_iff_ad_mul {x} :
    x ∈ H.compactPart K H.μ ↔ H.ad K x * H.ad K (H.coweight K H.μ) = 0 := by
  rw [mem_centralizer_weightSpace_iff, ad_coweight, ← Matrix.ext_iff, forall_comm]
  simp [← H.ad_mulVec, funext_iff, or_iff_not_imp_right, imp_forall_iff, degree]

/-- Over a field of characteristic zero, let `μ` vanish on no simple factor of `𝔤`. If all brackets
with `w` lie in `𝔤₀ + 𝔤₁`, that is, have no coordinates at the basis vectors of degree `-1`
(`tangentRoot`), then `⁅μ, w⁆ = w`, that is, `w` lies in `𝔤₁`. -/
theorem coweight_lie_eq_self (noncompact : H.compactPart K H.μ = ⊥) {w : Fin n → K}
    (vanishes : ∀ (v : Fin n → K) a, ⁅w, v⁆ (H.tangentRoot a) = 0) :
    ⁅H.coweight K H.μ, w⁆ = w := by
  -- Let `A = ad w` and `M = ad μ`. The hypothesis says `M² A = M A`. As `A` and `M` are skew for
  -- the Killing form, the adjoint equation is `A M² = -A M`.
  set μ := H.coweight K H.μ with μ_eq
  have left (v) : ⁅μ, ⁅μ, ⁅w, v⁆⁆⁆ = ⁅μ, ⁅w, v⁆⁆ := funext fun i ↦ by
    obtain ⟨a, rfl⟩ | eq | eq := (H.degree_cases i).imp_left mem_range_tangentRoot.2 <;>
      simp [μ, coweight_lie_apply, *]
  have right (v) : ⁅w, ⁅μ, ⁅μ, v⁆⁆⁆ = -⁅w, ⁅μ, v⁆⁆ :=
    H.eq_of_forall_killing_eq (H.isKilling.isUnit_killing K) fun z ↦ by
      simpa [H.lie_dotProduct_killing, mulVec_neg, neg_eq_iff_eq_neg, -lie_skew] using
        congr($(left z) ⬝ᵥ H.killing K *ᵥ v)
  -- Brackets of odd vectors are even, so `M (M A - A M) M = 0`. This is `2 M A M`.
  have middle (v) : ⁅μ, ⁅w, ⁅μ, v⁆⁆⁆ = 0 := by
    have even : ⁅μ, ⁅⁅μ, w⁆, ⁅μ, v⁆⁆⁆ = 0 := lie_lie_lie_eq_zero w v
    simpa [left, right, ← two_smul K, -lie_skew] using even
  -- Therefore `w - ⁅μ, w⁆` commutes with the odd part, and vanishes.
  have compact : w - ⁅μ, w⁆ ∈ H.compactPart K H.μ :=
    mem_compactPart_iff_ad_mul.2 <| ext_iff_mulVec.2 fun v ↦ by
      simp [← mulVec_mulVec, ← μ_eq, middle, right, sub_mulVec, -lie_skew]
  exact (sub_eq_zero.1 (noncompact.le compact)).symm

end MinusculeChevalleyLattice
