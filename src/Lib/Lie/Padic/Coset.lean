import Lib.Lie.Norm.Basic
import Lib.Group.IndexBound
import Lib.Lie.Padic.Group
import Lib.LinearAlgebra.Spectrum.MinimalDegree

/-!
# Cosets of bounded index on which a matrix coefficient does not vanish

This file finds, in an `l`-adic matrix group, a whole coset of an open subgroup on which the minimal
polynomial has large degree. Let `l` be a prime and `ρ` a continuous representation of a topological
group `Γ` by matrices over `ℚ_l` with entries in `ℤ_l`. The theorems bound `Subgroup.index`, which
is `0` for infinite index. Open subgroups have finite index if `Γ` is compact, or if `Γ` is the
group of automorphisms of a field extension with the Krull topology, such as `Aut(ℂ/k)`.

The matrices `ρ Γ` span an order `R` over `ℤ_l`, and the kernel of `Γ → R / l R` has an index that
is bounded in terms of `l` and the size of the matrices. By Nakayama's lemma, as in the method of
Faltings and Serre, a linear form that is nonzero on `ρ Γ` has no zero on some coset of it
(`exists_coset_forall_apply_ne_zero`). Applied to a tensor power of `ρ`, this gives a coset on which
the minimal polynomial has at least the degree it has at a given element of the Lie algebra
(`exists_coset_forall_le_minpolyDegree`). `New.Period.GaloisImage.Frobenius` uses this to find
Frobenius elements whose minimal polynomial has large degree.

Reference: Serre's theorem on Frobenius tori (generic Frobenius elements), as in Pink, l-adic
algebraic monodromy groups, cocharacters, and the Mumford-Tate conjecture, 1998, Thm 3.7 (citing
Serre; Chi, Cor. 3.8).
-/

open Matrix Padic
open scoped Matrix.Norms.Elementwise TensorProduct

variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Cosets without zeros of a linear form -/

namespace MonoidHom

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

open IsLocalRing Submodule in
/-- Let `ρ` be continuous with integral matrices of size `N`, and `f` a linear form that does not
vanish identically on `ρ Γ`. There is an open normal subgroup `H` that contains `ker ρ`, such that
`f ∘ ρ` has no zero on some coset `g H`. If the index of `H` is finite, as it is for compact `Γ`, it
is at most `l ^ (N ^ 2)`. -/
theorem exists_coset_forall_apply_ne_zero {ρ : Γ →* Matrix ι ι ℚ_[l]} (continuous : Continuous ρ)
    (integral : ∀ γ a b, ‖ρ γ a b‖ ≤ 1) {f : Matrix ι ι ℚ_[l] →ₗ[ℤ_[l]] ℚ_[l]} {γ₀}
    (ne : f (ρ γ₀) ≠ 0) : ∃ H ≥ ρ.ker, H.Normal ∧ IsOpen (H : Set Γ) ∧
      H.index ≤ l ^ Fintype.card ι ^ 2 ∧ ∃ g, ∀ γ, g⁻¹ * γ ∈ H → f (ρ γ) ≠ 0 := by
  -- The group spans an order `R` in the lattice `Λ` of integral matrices. Take the kernel of its
  -- reduction `π` to the finite ring `R / l R = 𝔽 ⊗ R`.
  let R := Algebra.adjoin ℤ_[l] (Set.range ρ)
  have span_eq : span ℤ_[l] (Set.range ρ) = R.toSubmodule :=
    (Algebra.adjoin_coe_eq_span ℤ_[l] (mrange ρ)).symm
  let Λ := ((Algebra.linearMap ℤ_[l] ℚ_[l]).mapMatrix (m := ι) (n := ι)).range
  have R_le : R.toSubmodule ≤ Λ := span_eq.ge.trans <|
    span_le.2 (Set.forall_mem_range.2 fun γ ↦ ⟨of fun a b ↦ ⟨_, integral γ a b⟩, rfl⟩)
  have finite : Module.Finite ℤ_[l] R := .of_injective _ (inclusion_injective R_le)
  let ρ' := ρ.codRestrict R fun γ ↦ Algebra.subset_adjoin ⟨γ, rfl⟩
  let 𝔽 := ResidueField ℤ_[l]
  let reduce : R →ₐ[ℤ_[l]] 𝔽 ⊗[ℤ_[l]] R := Algebra.TensorProduct.includeRight
  let π := (reduce.toMonoidHom.comp ρ').toHomUnits
  have card : Nat.card (𝔽 ⊗[ℤ_[l]] R) = l ^ Module.finrank ℤ_[l] R := by
    rw [Module.natCard_eq_pow_finrank (K := 𝔽), Module.finrank_baseChange,
      Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]
  have : Finite (𝔽 ⊗[ℤ_[l]] R) := Nat.finite_of_card_ne_zero (card.trans_ne (NeZero.ne _))
  refine ⟨π.ker, fun γ hγ ↦ ?ker, inferInstance, ?isOpen, ?index, ?ne_zero⟩
  case ker => simp [π, show ρ' γ = 1 from Subtype.ext hγ]
  case isOpen =>
    -- It has finite index and is closed, as the finitely generated module `l R` is compact.
    have := continuousSMul_of_algebraMap ℤ_[l] ℚ_[l] continuous_subtype_val
    have compact : IsCompact (reduce.toLinearMap.ker : Set R) := isCompact_of_fg .of_finite
    have difference : Continuous fun γ ↦ ρ' γ - 1 := (continuous.subtype_mk _).sub continuous_const
    have preimage : (π.ker : Set Γ) = (fun γ ↦ ρ' γ - 1) ⁻¹' reduce.toLinearMap.ker := by
      simp [π, Set.ext_iff, sub_eq_zero]
    have closed : IsClosed (π.ker : Set Γ) := preimage ▸ compact.isClosed.preimage difference
    exact π.ker.isOpen_of_isClosed_of_finiteIndex closed
  case index =>
    have rank_le : Module.finrank ℤ_[l] R ≤ Fintype.card ι ^ 2 := by
      simpa [Module.finrank_matrix, sq] using
        (finrank_mono R_le).trans (LinearMap.finrank_range_le _)
    have injects : Nat.card π.range ≤ Nat.card (𝔽 ⊗[ℤ_[l]] R) :=
      Nat.card_le_card_of_injective _ (Units.val_injective.comp Subtype.val_injective)
    grw [Subgroup.index_ker, injects, card, rank_le]
    exact NeZero.pos l
  case ne_zero =>
    -- Otherwise `f` has a zero `γ g` in each coset `g H`. The zeros span `R / l R`, so they span
    -- `R` by Nakayama's lemma.
    by_contra! zero
    choose γ mem zero using zero
    have same (g) : reduce (ρ' (γ g)) = reduce (ρ' g) := congrArg Units.val (π.eq_iff.2 (mem g))
    have spans : span ℤ_[l] (Set.range ρ') = ⊤ :=
      (span_range_subtype_eq_top_iff R.toSubmodule _).2 span_eq
    replace spans : span ℤ_[l] (Set.range fun g ↦ ρ' (γ g)) = ⊤ := by
      rw [← map_tensorProduct_mk_eq_top, map_span, ← Set.range_comp] at spans ⊢
      exact (congrArg (span _ <| .range ·) (funext same)).trans spans
    have vanishes : f ∘ₗ R.val.toLinearMap = 0 := LinearMap.ext_on_range spans zero
    exact ne congr($vanishes (ρ' γ₀))

/-- **A coset on which the minimal polynomial has large degree.** Let `ρ` be continuous with
integral matrices of size `N`, and `a` in the Lie algebra of `ρ Γ`, read along `φ`. There is an
open normal subgroup `H` that contains `ker ρ`, such that for all `γ` in some coset `g H` the degree
of the minimal polynomial of `ρ γ` is at least that of `φ a`. If the index of `H` is finite, as it
is for compact `Γ`, it is at most `l ^ ((N + 1) ^ (2 N ^ 2))`; the exponent bounds the number of
entries of a tensor power of `ρ`. -/
theorem exists_coset_forall_le_minpolyDegree {ρ : Γ →* GL ι ℚ_[l]}
    (continuous : Continuous fun γ ↦ (ρ γ).1) (integral : ∀ γ a b, ‖ρ γ a b‖ ≤ 1)
    {φ : (ι → ℚ_[l]) →ₗ[ℚ_[l]] Matrix ι ι ℚ_[l]} {a} (ha : a ∈ ρ.range.padicLie φ) :
    ∃ H ≥ ρ.ker, H.Normal ∧ IsOpen (H : Set Γ) ∧
      H.index ≤ l ^ (Fintype.card ι + 1) ^ (2 * Fintype.card ι ^ 2) ∧
      ∃ g, ∀ γ, g⁻¹ * γ ∈ H → (φ a).minpolyDegree ≤ (ρ γ).1.minpolyDegree := by
  -- A multiple of `φ a` is the logarithm of a limit `B` of matrices `ρ γ`, so `φ a` is a polynomial
  -- in `B`.
  obtain ⟨t, t_ne, small, limit⟩ := exists_exp_smul_mem_closure ha
  set B := NormedSpace.exp (t • φ a)
  have mem : φ a ∈ Algebra.adjoin ℚ_[l] {B} := by
    simpa [t_ne] using Subalgebra.smul_mem _ (hasPadicLog_exp small).mem_adjoin t⁻¹
  -- The degree is at least that of `B` wherever a linear form `f` on a tensor power `τ` of `ρ` does
  -- not vanish, as at some `ρ γ₀`.
  obtain ⟨d, d_le, f, f_ne, detects⟩ := B.exists_apply_tensorPower_ne_zero
  have continuous_power : Continuous fun C : Matrix ι ι ℚ_[l] ↦ C.tensorPower (Fin d) :=
    continuous_matrix fun a b ↦
      continuous_finsetProd .univ fun i _ ↦ continuous_id.matrix_elem (a i) (b i)
  have nonzero_open : IsOpen {C : Matrix ι ι ℚ_[l] | f (C.tensorPower (Fin d)) ≠ 0} :=
    isOpen_ne_fun (f.continuous_of_finiteDimensional.comp continuous_power) continuous_const
  obtain ⟨_, ne_at_γ₀, _, ⟨γ₀, rfl⟩, rfl⟩ := mem_closure_iff.1 limit _ nonzero_open f_ne
  let τ := MonoidHom.comp ⟨⟨tensorPower (Fin d), piKronecker_one⟩, fun _ _ ↦ piKronecker_mul ..⟩
    ((Units.coeHom _).comp ρ)
  have integral_τ (γ) (a b : Fin d → ι) : ‖∏ i, ρ γ (a i) (b i)‖ ≤ 1 :=
    (norm_prod ..).trans_le (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ integral ..)
  -- The form has no zero in some coset `g H`. The size of `τ` bounds the index.
  obtain ⟨H, ker_le, normal, isOpen, index_le, g, ne⟩ :=
    exists_coset_forall_apply_ne_zero (ρ := τ) (continuous_power.comp continuous) integral_τ
      (f := f.restrictScalars _) ne_at_γ₀
  have size_le :
      Fintype.card (Fin d → ι) ^ 2 ≤ (Fintype.card ι + 1) ^ (2 * Fintype.card ι ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul']
    gcongr <;> omega
  have ker_τ : ρ.ker ≤ τ.ker := fun γ hγ ↦ by simp [τ, mem_ker.1 hγ, piKronecker_one]
  exact ⟨H, ker_τ.trans ker_le, normal, isOpen,
    index_le.trans (Nat.pow_le_pow_right (NeZero.pos l) size_le), g,
    fun γ hγ ↦ (minpolyDegree_le_of_mem_adjoin mem).trans (detects _ (ne γ hγ))⟩

end MonoidHom
