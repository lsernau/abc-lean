import Lib.Hermitian.Siegel.Tower
import Lib.Theta.Torus.Power
import Lib.MixedDomain.Product
import Lib.MixedDomain.Theta.Basic
import Lib.Hermitian.Siegel.Pointed

/-!
# Heisenberg data

This file constructs the mixed Shimura data that serve as targets for embeddings of
general mixed data. Let `M` be a mixed datum whose part `V` is the lattice `Λ` with polarisation
`E`, and let `O` be a finite set. The Heisenberg datum (`PolarizedMixedDatum.heisenberg`) has the
same hermitian domain, `V = Λ^O ⊕ Λ^O` and `W = ℤ^O`; the bracket of `(x, y)` and `(x', y')` has the
coordinates `E (x_o, x'_o) - E (y_o, y'_o)`. The endomorphism for the coordinate `o` replaces `x_o`
by `y_o`. The basic example of `M` is the universal principally polarised abelian variety
(`universalFamily`). The embeddings are constructed in `Lib.GradedDatum.Embedding`.

Reference: Gao, *Towards the André-Oort conjecture for mixed Shimura varieties*, 2017 (arXiv
1310.1302), §2.3, Lemma 2.12; Pink, *Arithmetical compactification of mixed Shimura varieties*,
1990, 2.26, as cited by Gao.
-/

open Matrix

noncomputable section

namespace PolarizedMixedDatum

/-! ### The Heisenberg datum -/

section Heisenberg

variable {n : ℕ} {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
  (M : PolarizedMixedDatum n α γ) (O : Type) [Fintype O] [DecidableEq O]

/-- The Heisenberg datum over `M` with index set `O`. Let `M` have the pure part `𝔢` of rank `n` and
the lattice `Λ = ℤ^α ⊕ ℤ^α` with polarisation `E`. The new datum has the same pure part, it has
`W = ℤ^O`, and `V = Λ^O ⊕ Λ^O` is the sum of copies of `Λ` indexed by `O ⊕ O`: a vector `(x, y)` has
`x_o` at the index `inl o` and `y_o` at `inr o`. The polarisation is the orthogonal sum of the
copies of `E`, and the coordinate `o` of the bracket of `(x, y)` and `(x', y')` is
`E (x_o, x'_o) - E (y_o, y'_o)` (`pairing_heisenberg`). -/
@[instance_reducible]
def heisenberg : PolarizedMixedDatum n (α × (O ⊕ O)) O where
  pure := M.pure
  -- The pure part acts diagonally on the copies of `Λ`.
  ρ i := symplecticPower _ (M.ρ i)
  -- The endomorphism for the coordinate `k` of `W` replaces `x_k` by `y_k`: it is the pullback
  -- along the map of `O ⊕ O` that sends `inl k` to `inr k` and fixes the other indices. For the
  -- base kind `none` the map of indices is the identity.
  ε o := symplecticComap _ (Prod.map id (o.elim id fun k => Function.update id (.inl k) (.inr k)))
  -- The abelian fibres are powers of those of `M`.
  τ y := (M.τ y).power _
  ρ_bracket i j := by
    simpa only [map_sub, map_mul, map_sum, map_zsmul] using
      congrArg (symplecticPower (O ⊕ O)) (M.ρ_bracket i j)
  ρ_mem_sp i := by
    rw [Siegel.mem_sp_iff, ← symplecticPower_J, transpose_tensorOne, ← map_mul,
      M.transpose_ρ_mul_J, map_neg, map_mul, mul_neg]
  ε_none := by
    ext (⟨a, c⟩ | ⟨a, c⟩) <;> rfl
  natAbs_ε_le o a b := natAbs_one_apply_le ..
  commute_ε i o := commute_symplecticPower (M.ρ i) _
  complexStructure_τ hy := by
    simp only [SiegelSpace.complexStructure_power, M.complexStructure_eq hy, rep_apply, map_smul,
      map_sum, map_tensorOne, Int.cast_zero]

section Ring

variable {O} {R : Type} [CommRing R] (v v' : α × (O ⊕ O) ⊕ α × (O ⊕ O) → R)

/-- The pure Lie algebra acts diagonally on the copies of `Λ` in the Heisenberg datum. -/
theorem rep_heisenberg (x : Fin n → R) :
    (M.heisenberg O).rep R x = symplecticPower _ (M.rep R x) := by
  simp only [rep_apply, map_smul, map_sum, heisenberg, map_tensorOne, Int.cast_zero]

/-- The coordinate `o` of the bracket of `v = (x, y)` and `v' = (x', y')` in the Heisenberg datum is
`E (x_o, x'_o) - E (y_o, y'_o)`. -/
theorem pairing_heisenberg (o : O) : (M.heisenberg O).pairing R v v' o =
    bilinForm (-J _ ℤ) (v ∘ powerSummand (.inl o)) (v' ∘ powerSummand (.inl o)) -
      bilinForm (-J _ ℤ) (v ∘ powerSummand (.inr o)) (v' ∘ powerSummand (.inr o)) := by
  -- Both forms are sums over the summands, and they differ only in the summand `x_o`.
  let E (c) := bilinForm (-J _ ℤ) (v ∘ powerSummand c) (v' ∘ powerSummand c)
  calc _ = ∑ c, (E c - E (Function.update id (.inl o) (.inr o) c)) := by
        simp only [pairing_eq_sub, bilinForm_neg_J_power, Finset.sum_sub_distrib, E, heisenberg,
          symplecticComap_mulVec, Function.comp_assoc, map_comp_powerSummand, Option.elim_some]
    _ = E (.inl o) - E (.inr o) := by
        rw [Fintype.sum_eq_single (.inl o)] <;> simp +contextual

/-- If the components `y_o` and `y'_o` of `v = (x, y)` and `v' = (x', y')` are orthogonal, then the
polarisation of the Heisenberg datum at `(v, v')` is the sum of the coordinates of their bracket. -/
theorem bilinForm_neg_J_eq_sum_pairing_heisenberg
    (zero : ∀ o, bilinForm (-J _ ℤ) (v ∘ powerSummand (.inr o)) (v' ∘ powerSummand (.inr o)) = 0) :
    bilinForm (-J _ ℤ) v v' = ∑ o, (M.heisenberg O).pairing R v v' o := by
  rw [bilinForm_neg_J_power]
  simp [pairing_heisenberg, zero, -map_neg]

end Ring

variable {M}

/-- The automorphism of the Heisenberg datum induced by the linear part of an automorphism `a` of
`M`. It acts as `a` on `𝔢` and on each copy of `Λ`, and its translation part is zero. -/
def Aut.heisenberg (a : M.Aut) : (M.heisenberg O).Aut where
  γ := a.γ
  g := ⟨symplecticPower _ a.g.1, by
    rw [SymplecticGroup.mem_iff', ← symplecticPower_J, transpose_tensorOne, ← map_mul,
      ← map_mul, SymplecticGroup.mem_iff'.1 a.g.2]⟩
  l := 0
  m := 0
  mul_rep x := by simp only [rep_heisenberg, ← map_mul, a.mul_rep]
  commute_ε _ := commute_symplecticPower a.g.1 _

variable {O} in
/-- If the size of `M` and the cardinality of `O` are at most `σ s`, then the Heisenberg datum has
size at most `σ (s + 5)`. Here `σ` is a `GrowthScale`, an increasing sequence of bounds; the five
steps absorb the sums and products in the construction. -/
theorem SizeLE.heisenberg {σ : GrowthScale} {s : ℕ} (size : M.SizeLE (σ s))
    (hO : Fintype.card O ≤ σ s) : (M.heisenberg O).SizeLE (σ (s + 5)) := by
  have genus_le := size.genus_le
  refine ⟨size.pure.mono (by small), by small, by small, fun i => ?_⟩
  -- An entry of the block diagonal power of `M.ρ i` is `0` or an entry of `M.ρ i`.
  exact tensorOne_apply_induction (p := (Int.natAbs · ≤ σ (s + 5))) (Nat.zero_le _)
    fun a b => by small [size.ρ]

end Heisenberg

/-! ### The universal family -/

open Siegel

variable {m : ℕ} (S : HermitianDatum m) (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The mixed datum of the universal principally polarised abelian variety of dimension `|ι|`,
pulled back to the product of Siegel space and the domain of `S`. The pure part is `𝔰𝔭 × S`, with
`𝔰𝔭` acting on `V = ℤ^ι ⊕ ℤ^ι` in the standard way and `S` acting by zero, and `W = 0`. -/
@[instance_reducible]
def universalFamily : PolarizedMixedDatum (spDim ι + m) ι Empty where
  pure := (datum ι).prod S
  ρ := Fin.append spBasis 0
  ε _ := 1
  τ y := periodMatrix (y ∘ Fin.castAdd m)
  ρ_bracket i j := by
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp [LieLattice.prod, directSum_apply, Fin.sum_univ_add, ← Ring.lie_def, lie_spBasis, datum]
  ρ_mem_sp := by simp [Fin.forall_fin_add, spBasis, toMatrix_mem_sp]
  complexStructure_τ hy :=
    (complexStructure_periodMatrix (HermitianDatum.mem_domain_prod.1 hy).1).trans
    (by simp [Fin.sum_univ_add, toMatrix_eq_sum])
  ε_none := rfl
  natAbs_ε_le _ := natAbs_one_apply_le
  commute_ε _ _ := .one_right _

variable {ι} in
/-- An element of `𝔰𝔭 × S` acts on `V` by the matrix of its component in `𝔰𝔭`. -/
theorem rep_universalFamily {R : Type} [CommRing R] (x : Fin (spDim ι + m) → R) :
    (universalFamily S ι).rep R x = toMatrix (x ∘ Fin.castAdd m) := by
  simp [rep_apply, universalFamily, Fin.sum_univ_add, toMatrix_eq_sum]

variable {S ι} in
/-- The automorphism of the universal family given by an integral symplectic matrix `δ` and an
integral automorphism `ε` of `S`. It acts on `V` by `δ`, and its translation part is zero. -/
def universalFamilyAut (δ : symplecticGroup ι ℤ) (ε : S.aut) : (universalFamily S ι).Aut where
  γ := HermitianDatum.prodAut (symplecticAut δ, ε)
  g := δ
  l := 0
  m := 0
  mul_rep x := by
    -- The matrix `δ` acts on `𝔰𝔭` by conjugation.
    obtain ⟨y, y', rfl⟩ := Fin.exists_eq_append x
    have := (SymplecticGroup.isUnit δ).invertible
    simp [rep_universalFamily, directSum_mulVec_append, Function.comp_def, coe_symplecticAut,
      toMatrix_conjMatrix_mulVec (SymplecticGroup.isUnit δ) (symplecticGroup.similitude δ)]
  commute_ε := by simp [universalFamily]

variable {S ι} {σ : GrowthScale} {s : ℕ}

/-- Let `σ` be a `GrowthScale`, an increasing sequence of bounds. If `|ι|` and the size of `S` (its
rank, structure constants and base point) are at most `σ s`, then the universal family has size at
most `σ (s + 5)`. -/
theorem sizeLE_universalFamily (size : S.SizeLE (σ s)) (hι : Fintype.card ι ≤ σ s) :
    (universalFamily S ι).SizeLE (σ (s + 5)) :=
  have siegel : (datum ι).SizeLE (σ (s + 4)) := sizeLE_datum (by small)
  have ρ_le (i a b) : ((universalFamily S ι).ρ i a b).natAbs ≤ 1 := by
    cases i using Fin.addCases <;> simp [universalFamily, natAbs_spBasis_le]
  { pure := (siegel.prod (size.mono (by small))).mono (by small)
    card_α := by small
    card_β := Nat.zero_le _
    ρ i a b := (ρ_le i a b).trans (σ.one_le _) }

end PolarizedMixedDatum

