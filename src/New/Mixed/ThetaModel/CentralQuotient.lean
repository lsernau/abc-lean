import Lib.MixedDomain.HeisenbergDatum
import Lib.MixedDomain.Slice.Ideal
import Lib.MixedDomain.Theta.Coord
import Lib.MixedDomain.Reduction.SmallSpan

/-!
# Quotients of a mixed datum by subspaces of `W`

The proof of mixed Zilber–Pink lowers dimensions by contracting weakly special subvarieties
(`New.Mixed.Descent.Basic`), and a contraction begins by dividing the torus fibres by a subtorus.
This file does so by maps into one fixed variety, so that one bounded model serves for all subtori;
so `(x, y) ↦ (x / y) ^ 4` divides `𝔾_m²` by the diagonal, up to an isogeny. The mixed datum `M` has
the Lie algebra `ℚ w ⊕ 𝔢 ⊕ V ⊕ W`: `w` is the grading element, the pure part `𝔢` acts by `M.ρ` on
the lattice `V = ℤ^α ⊕ ℤ^α` of the abelian fibres, with polarisation `E`, and `W = ℤ^β`, the lattice
of the torus, receives the bracket `ψ : V × V → W`. So `.mk 0 0 0 z` is the element `z` of `W`, and
`b.s` is the `W`-component of `b`. For a finite set `O` the *Heisenberg datum* has the same `𝔢`, the
lattices `V^O ⊕ V^O` and `ℤ^O`, and the bracket with coordinates `E (x_o, x'_o) - E (y_o, y'_o)`.
For one index it gives the `𝔾_m`-torsor `ℒ ⊠ ℒ⁻¹` on `A × A`, `ℒ` the theta bundle of the fibre `A`.

Main result (`exists_sizeLE_hom_ker_eq_toricPart`): each rational subalgebra `N` has a morphism `φ`
from `M` to one Heisenberg datum `M♯`, with a bound for its matrix, such that `ker φ ⊆ N` and `φ N`
meets the toric part of `M♯` in `0`. The proof gives the kernel `N ∩ W`. Restrict integral equations
of `N` to linear forms `χ_o` on `W`, and define `a_o ∈ End V` by `E (v, a_o v') = χ_o (ψ (v, v'))`.
Send `v` to `x_o = (1 + a_o) v`, `y_o = (1 - a_o) v`, and `z ∈ W` to `(4 χ_o z)_o`. Brackets are
respected, as `a_o` is self-adjoint for `E` and `(1 + a)² - (1 - a)² = 4 a`. The difference is
needed because `χ_o ∘ ψ` need not be a polarisation.
-/

open Matrix

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β O : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (M : PolarizedMixedDatum n α β) {σ : GrowthScale} {s : ℕ}

/-- The datum `M♯` into which every quotient of `M` by a rational subspace of `W` (a central
subspace of the unipotent radical `V ⊕ W`) is mapped. It is the Heisenberg datum whose index set
`O` is that of the coordinates of the Lie algebra: the same `𝔢`, the lattice `V^O ⊕ V^O` of tuples
`(x_o, y_o)`, and the bracket to `ℤ^O` with coordinates `E (x_o, x'_o) - E (y_o, y'_o)`, `E` the
polarisation. So many indices carry the linear equations of any subspace of the Lie algebra, and
`V` embeds as there is at least one. -/
abbrev centralQuotientTarget := M.heisenberg M.Index

/-- **Each coordinate of the bracket comes from an endomorphism.** For an integral linear form `χ`
on `W` there is an endomorphism `a` of `V` that commutes with `𝔢` and has
`E (v, a v') = χ (ψ (v, v'))`, where `E` is the polarisation, with the Gram matrix `-J`. If `W = ℤ`
and `ψ = E`, then `a` is the scalar `χ`. For the bound, `σ.dim s ≤ σ s` are two fast growing
sequences (`GrowthScale`; the index `s` is not a coordinate). If `σ.dim s` bounds the size of `M`
(ranks, structure constants, action on `V` and base point) and `σ s` the coefficients of `χ`, then
`σ (s + 10)` bounds the entries of `a`. -/
theorem exists_polarization_mulVec_eq_pairing (size : M.SizeLE (σ.dim s)) {χ : β → ℤ}
    (χ_le : ∀ k, (χ k).natAbs ≤ σ s) :
    ∃ a : Matrix (α ⊕ α) (α ⊕ α) ℤ, (∀ i j, (a i j).natAbs ≤ σ (s + 10)) ∧
      (∀ i, Commute (M.ρ i) a) ∧
      ∀ v v', bilinForm (-J α ℤ) v (a.map (↑) *ᵥ v') = (↑) ∘ χ ⬝ᵥ M.pairing ℂ v v' := by
  -- Take `a = J Ψ`, for the Gram matrix `Ψ` of `χ ∘ ψ`. Then `J a = -Ψ`, as `J² = -1`.
  let Ψ := ∑ k, χ k • M.ψ k
  let a := J α ℤ * Ψ
  have gram : J α ℤ * a = -Ψ := by simp [a, ← mul_assoc, J_squared]
  refine ⟨a, fun i j ↦ ?small, fun i ↦ ?commute, fun v v' ↦ ?form⟩
  case small =>
    simp only [a, Ψ, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    small [σ.natAbs_J_le s (ι := α), size.natAbs_ψ_le, size.card_α, size.card_β]
  case commute =>
    -- Both `J` and `Ψ` exchange `ρ` and `-ρᵀ`, and `J` cancels.
    refine ((isUnit_iff_isUnit_det _).2 (isUnit_det_J α ℤ)).mul_left_cancel ?_
    calc J α ℤ * (M.ρ i * a) = -(M.ρ i)ᵀ * (J α ℤ * a) := by simp [← mul_assoc, transpose_ρ_mul_J]
      _ = -Ψ * M.ρ i := by
          simp [gram, Ψ, Finset.mul_sum, Finset.sum_mul, transpose_ρ_mul_ψ, -zsmul_eq_mul]
      _ = J α ℤ * (a * M.ρ i) := by rw [← mul_assoc, gram]
  case form =>
    calc _ = -bilinForm (J α ℤ * a) v v' := by simp [bilinForm_apply, map_mul_intCast]
      _ = bilinForm Ψ v v' := by simp [gram]
      _ = _ := by
          simp only [Ψ, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
          simp [↓pairing_apply, ↓← bilinForm_apply, dotProduct]

/-- **Morphisms to a Heisenberg datum.** Let `χ = (χ_o)` be a nonempty family of integral linear
forms on `W`, indexed by `O`. There is a morphism `φ` from `M` to the Heisenberg datum with index
set `O` such that the preimage of the summand `ℤ^O` lies in `W`, where `φ` is `4 χ`: if `φ b = z`
lies in this summand, then `b` equals its `W`-component `b.s`, and `4 χ (b.s) = z`. If `σ.dim s`
bounds the size of `M` and `σ s` the entries of `χ`, then `σ (s + 12)` bounds the entries of the
matrix of `φ` (`φ.SizeLE`). -/
theorem exists_sizeLE_hom_heisenberg [Fintype O] [DecidableEq O] [Nonempty O]
    (size : M.SizeLE (σ.dim s)) {χ : Matrix O β ℤ} (χ_le : ∀ o k, (χ o k).natAbs ≤ σ s) :
    ∃ φ : M.Hom (M.heisenberg O), φ.SizeLE (σ (s + 12)) ∧
      ∀ b z, φ.lie b = .mk 0 0 0 z → b = .mk 0 0 0 b.s ∧ (4 • χ).map (↑) *ᵥ b.s = z := by
  -- Write `χ_o ψ (v, v') = E (v, a_o v')`. It is also `E (a_o v, v')`, as `E` and `ψ` alternate.
  let E : LinearMap.BilinForm ℂ _ := bilinForm (-J α ℤ)
  let Ψ (o v v') := (↑) ∘ χ o ⬝ᵥ M.pairing ℂ v v'
  choose a a_le (commute : ∀ o i, Commute (M.ρ i) (a o))
      (right : ∀ o v v', E v ((a o).map (↑) *ᵥ v') = Ψ o v v')
    using fun o ↦ M.exists_polarization_mulVec_eq_pairing size (χ_le o)
  have left (o v v') : E ((a o).map (↑) *ᵥ v) v' = Ψ o v v' := by
    rw [bilinForm_swap (by simp), right]
    simp [Ψ, M.pairing_swap v v']
  -- On `V` take the map `g` with the components `x_o = (1 + a_o) v` and `y_o = (1 - a_o) v`.
  let A := Sum.elim (1 + a ·) (1 - a ·)
  let g : Matrix (α × (O ⊕ O) ⊕ α × (O ⊕ O)) (α ⊕ α) ℤ :=
    fromRows (of fun c ↦ A c.2 (.inl c.1)) (of fun c ↦ A c.2 (.inr c.1))
  have component {R : Type} [CommRing R] (v : α ⊕ α → R) (c) :
      (g.map (↑) *ᵥ v) ∘ powerSummand c = (A c).map (↑) *ᵥ v := by
    ext (j | j) <;> rfl
  have equivariant (x : Fin n → ℂ) (v) :
      (M.heisenberg O).rep ℂ x *ᵥ g.map (↑) *ᵥ v = g.map (↑) *ᵥ M.rep ℂ x *ᵥ v := by
    -- On the Heisenberg datum `ρ` acts on each component separately.
    refine funext_powerSummand fun c ↦ ?_
    have commute_A (i) : Commute (M.ρ i) (A c) := by
      cases c <;> simp [A, Commute.add_right, Commute.sub_right, commute]
    rw [rep_heisenberg, symplecticPower_mulVec_comp, component, component]
    simp [(M.commute_rep x commute_A).eq]
  have bracket (v v' : α ⊕ α → ℂ) : (M.heisenberg O).pairing ℂ (g.map (↑) *ᵥ v) (g.map (↑) *ᵥ v') =
      (4 • χ).map (↑) *ᵥ M.pairing ℂ v v' := by
    -- The coordinate `o` of the bracket is `E (x_o, x'_o) - E (y_o, y'_o)`. Expand it.
    ext o
    calc _ = 2 * (E ((a o).map (↑) *ᵥ v) v' + E v ((a o).map (↑) *ᵥ v')) := by
          simp [pairing_heisenberg, component, A, E, Matrix.map_add, Matrix.map_sub, add_mulVec,
            sub_mulVec]
          ring
      _ = 4 * Ψ o v v' := by
          rw [left, right]
          ring
      _ = _ := by simp [Ψ, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have A_le (c i j) : (A c i j).natAbs ≤ σ (s + 12) := by
    cases c <;> simp only [A, Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply, Matrix.add_apply] <;>
      small [(natAbs_one_apply_le i j).trans (σ.one_le s)]
  have g_le : ∀ c j, (g c j).natAbs ≤ σ (s + 12) := Sum.rec (fun _ ↦ A_le _ _) fun _ ↦ A_le _ _
  let φ : M.Hom (M.heisenberg O) :=
    .blockDiagonal 1 g _ (by simpa [heisenberg] using HermitianDatum.isRealAut_one.toIsMorphism)
      (by simpa using equivariant) bracket
  refine ⟨φ, Hom.sizeLE_blockDiagonal (σ.one_le _)
    (fun i j ↦ (natAbs_one_apply_le i j).trans (σ.one_le _)) g_le (by small), fun b z eq ↦ ?_⟩
  -- Only elements of `W` are sent to `ℤ^O`, since `x_o + y_o = 2 v`.
  have components : φ.lie b = .mk b.t b.x (g.map (↑) *ᵥ b.v) ((4 • χ).map (↑) *ᵥ b.s) := by
    simp [Hom.lie_apply, φ, Hom.blockDiagonal, fromBlocks_map, fromBlocks_mulVec, -nsmul_eq_mul]
    rfl
  obtain ⟨t_eq, x_eq, v_eq, s_eq⟩ :
      b.t = 0 ∧ b.x = 0 ∧ g.map (↑) *ᵥ b.v = 0 ∧ (4 • χ).map (↑) *ᵥ b.s = z :=
    LieAlg.ext_iff.1 (components.symm.trans eq)
  have v_zero : b.v = 0 := by
    obtain ⟨o⟩ := ‹Nonempty O›
    have zero (c) : (A c).map (↑) *ᵥ b.v = 0 := by rw [← component, v_eq, Pi.zero_comp]
    have sum : (1 + a o).map (↑) *ᵥ b.v + (1 - a o).map (↑) *ᵥ b.v = 0 + 0 :=
      congr($(zero (.inl o)) + $(zero (.inr o)))
    simpa [Matrix.map_add, Matrix.map_sub, add_mulVec, sub_mulVec, ← two_smul ℚ] using sum
  exact ⟨LieAlg.ext t_eq x_eq v_zero rfl, s_eq⟩

/-- **Division by the toric part `N ∩ W` of a rational subalgebra `N`** of the Lie algebra of `M`.
There is a morphism `φ : M → M♯` with `ker φ ⊆ N` such that `φ N` meets the toric summand of `M♯` in
zero. The map that the proof constructs has kernel `N ∩ W`; the contraction in `Descent.Arithmetic`
uses only these two consequences. If the size of `M` is at most `σ.dim s`, and integral vectors with
entries at most `σ s` span `N`, then the matrix of `φ` has entries at most `σ (s + 17)`. -/
theorem exists_sizeLE_hom_ker_eq_toricPart (size : M.SizeLE (σ.dim s))
    {N : LieSubalgebra ℚ (M.LieAlg ℚ)} (hN : N.SpanSizeLE (σ s)) :
    ∃ φ : M.Hom M.centralQuotientTarget, φ.SizeLE (σ (s + 17)) ∧
      φ.lie.ker ≤ N ∧ toricPart (N.map φ.lie) = ⊥ := by
  -- Write `N` as the kernel of a small matrix `X`, and let `χ` be its restriction to `W`.
  obtain ⟨X, small, ker_eq⟩ := (hN.mono (by small)).exists_ker_eq size.card_index_le
  let χ := X.submatrix id (.inr ∘ .inr ∘ .inr)
  obtain ⟨φ, φ_small, central⟩ :=
    M.exists_sizeLE_hom_heisenberg (size.mono (by small)) (χ := χ) fun _ _ ↦ small ..
  -- An element `a` with an image `z` in the toric summand lies in `W`. So `z = 0` means `a ∈ N`.
  have kernel {a z} (eq : φ.lie a = .mk 0 0 0 z) : z = 0 ↔ a ∈ N := by
    obtain ⟨a_eq, z_eq⟩ := central a z eq
    calc z = 0 ↔ X.map (↑) *ᵥ LieAlg.mk 0 0 0 a.s = 0 := by
          simp [← z_eq, χ, LieAlg.mk, funext_iff, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
      _ ↔ a ∈ N := a_eq ▸ SetLike.ext_iff.1 ker_eq a
  refine ⟨φ, φ_small, fun a zero ↦ (kernel (by simpa using zero)).1 rfl, eq_bot_iff.2 fun z hz ↦ ?_⟩
  obtain ⟨a, ha, eq⟩ := mem_toricPart_iff.1 hz
  exact (kernel eq).2 ha

end PolarizedMixedDatum
