import Lib.Chevalley.Group.Conjugacy
import Lib.Lie.Automorphism.ElementaryGroup
import Lib.Lie.Subalgebra.Simple

/-!
# The centraliser of the vectors of nonzero degree for a cocharacter

Let `H` be a split semisimple Lie algebra over `ℤ` with a Chevalley basis, `R` a ring of
coefficients and `μ` a cocharacter; the degree of a basis vector is the pairing of its weight with
`μ`. The centraliser of the vectors of nonzero degree (`compactPart`) is an ideal
(`isIdeal_compactPart`); over a field of characteristic zero it lies in degree zero
(`compactPart_le_weightSpace_degree_zero`). Classically it is then the sum of the simple factors on
which `μ` vanishes; that is not proved here. If it is zero, the roots of nonzero degree span the
root space (`exists_degree_ne_zero`), and each root of degree zero is a sum of two of them
(`exists_wt_eq_add`), so the vectors of nonzero degree generate the Lie algebra
(proved for minuscule `μ` in `Lib.Chevalley.Hodge.Faithful`).

Reference: standard.
-/

open Matrix

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {k : Type} [Field k] [CharZero k] {μ : Fin H.rank → ℤ}

/-- The centraliser of the vectors of nonzero degree for `μ`. Classically, over a field of
characteristic zero, it is the sum of the simple factors on which `μ` vanishes; for a Hodge
cocharacter these are the compact factors of the real group. -/
abbrev compactPart (H : ChevalleyLattice n) (R : Type) [CommRing R] (μ : Fin H.rank → ℤ) :
    Submodule R (Fin n → R) := (H.weightSpace R {β | β ⬝ᵥ μ ≠ 0}).centralizer

/-- A change of the ring of coefficients maps `compactPart` into `compactPart`. -/
theorem comp_mem_compactPart {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x}
    (hx : x ∈ H.compactPart R μ) : f ∘ x ∈ H.compactPart S μ := by
  simp only [mem_centralizer_weightSpace_iff, ← ad_mulVec, ← H.map_ad, funext_iff] at hx ⊢
  exact fun j hj i ↦ by simpa using congr(f $(hx j hj i))

/-- The centraliser of the vectors of nonzero degree is an ideal, over any commutative ring. -/
theorem isIdeal_compactPart {F : Type} [CommRing F] (μ : Fin H.rank → ℤ) :
    (H.compactPart F μ).IsIdeal := by
  -- Let `V` be the span of the vectors of nonzero degree. Each basis vector normalises its
  -- centraliser.
  have normalizes (i) : Pi.single i 1 ∈ (H.compactPart F μ).normalizer := fun x hx ↦ by
    by_cases zero : H.degree μ i = 0
    · -- A vector of degree zero preserves `V`.
      exact Submodule.lie_mem_centralizer (fun v ↦ lie_mem_weightSpace (Φ := {β | β ⬝ᵥ μ = 0})
        (by simp +contextual [add_dotProduct]) (single_mem_weightSpace zero 1)) hx
    · -- The others lie in `V`, so they commute with `x`.
      simp [Submodule.mem_centralizer_iff.1 hx _ (single_mem_weightSpace zero 1)]
  have all : (H.compactPart F μ).normalizer = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun F _)).2 (by simpa)
  exact ⟨le_top, all.ge⟩

/-- In characteristic zero, the compact part lies in degree zero for `μ`. Indeed each of its vectors
`x` is orthogonal to the basis vectors `eⱼ` of nonzero degree, as `([μ, eⱼ], x) = (μ, [eⱼ, x]) = 0`
for the Killing form. -/
theorem compactPart_le_weightSpace_degree_zero :
    H.compactPart k μ ≤ H.weightSpace k {β | β ⬝ᵥ μ = 0} := fun x hx ↦
  H.isLargeCharacteristic_of_charZero.killing_mulVec_mem_weightSpace_iff.1 fun j hj ↦ by
    replace hj : H.degree μ j ≠ 0 := by simpa using! hj
    have commute := Submodule.mem_centralizer_iff.1 hx _ (single_mem_weightSpace hj 1)
    simpa [ad_coweight, hj, commute, -mulVec_mulVec, ← ad_mulVec] using
      H.killing_assoc (H.coweight _ μ) (Pi.single j 1) x

/-- Let the compact part of `μ` be zero. Then the roots that are nonzero on `μ` span the rational
root space: each coweight `κ ≠ 0` is nonzero on one of them. Else it would commute with their root
vectors. -/
theorem exists_degree_ne_zero (noncompact : H.compactPart k μ = ⊥) {κ} (ne : κ ≠ 0) :
    ∃ i, H.degree μ i ≠ 0 ∧ H.degree κ i ≠ 0 := by
  by_contra! apart
  have central : H.coweight k κ = 0 := noncompact.le fun _ hx ↦
    coweight_lie_eq_zero_iff.2 fun i moves ↦ hx i (mt (apart i) moves)
  exact ne ((map_eq_zero_iff _ coweight_injective).1 central)

/-- Let the compact part of `μ` be zero. Then each root is nonzero on some conjugate of `μ`. -/
theorem exists_degree_apply_ne_zero (noncompact : H.compactPart ℂ μ = ⊥) {i}
    (root : H.wt i ≠ 0) : ∃ w : H.weylGroup, H.degree (w μ) i ≠ 0 := by
  -- If `i` vanishes on `μ`, reflect `μ` in a root `j` that does not and is not orthogonal to `i`.
  by_cases zero : H.degree μ i = 0
  · obtain ⟨j, moves, oblique⟩ := exists_degree_ne_zero noncompact (coroot_ne_zero root)
    exact ⟨_, degree_reflection_ne_zero (degree_coroot_ne_zero_symm oblique) zero moves⟩
  · exact ⟨1, zero⟩

/-- Let the compact part of `μ` be zero. Then a root of degree zero for `μ` is the sum of two roots
of nonzero degree. -/
theorem exists_wt_eq_add (noncompact : H.compactPart k μ = ⊥) {i} (root : H.wt i ≠ 0)
    (zero : H.degree μ i = 0) :
    ∃ j p, H.degree μ j ≠ 0 ∧ H.degree μ p ≠ 0 ∧ H.wt i = H.wt j + H.wt p := by
  -- Some root `β` of nonzero degree is not orthogonal to `α`. Subtract `± β`, whichever is acute.
  obtain ⟨j, moves, oblique⟩ := exists_degree_ne_zero noncompact (coroot_ne_zero root)
  wlog acute : 0 < H.degree (H.coroot i) j generalizing j
  · exact this (H.oppositeRoot j) (by simpa) (by simpa) (by grind)
  obtain ⟨p, sum⟩ := exists_wt_eq_add_of_degree_coroot_pos acute
  exact ⟨j, p, moves, by grind [degree_add_degree (ν := μ) sum], sum⟩

end ChevalleyLattice
