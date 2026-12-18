import Mathlib

/-!
# Traces in representations of finite groups

This file collects the facts on traces in finite-dimensional complex representations `ρ` of a finite
group `G` that are needed for Artin L-functions (`Lib.LFunction.Artin.Basic`) and for Brauer's
induction theorem.

For an endomorphism `A` of finite order and `|z| < 1`, the local factor `det (1 - z A)⁻¹` is the
exponential of `∑ tr (A ^ j) z ^ j / j` (`inv_det_one_sub_smul_eq_exp`), as one sees in a basis of
eigenvectors. Functions induced from a subgroup (`inducedClassFun`) satisfy Frobenius reciprocity
against class functions (`IsClassFun`) (`expect_inducedClassFun_mul`), in particular for the mean
against a character (`multiplicity`). An example of an induced function is the sum of the powers of
a linear character (`sum_mul_pow_eq_inducedClassFun`). Averaging over `G` projects onto the
invariant vectors, so a trace on the invariants, and in particular their dimension, is a mean of
traces over `G` (`expect_trace_mul`, `expect_character`). The character of a permutation
representation counts fixed points (`character_ofMulAction`); on an orbit it is induced from a
stabiliser (`inducedClassFun_stabilizer_one`).

Reference: Serre, Linear Representations of Finite Groups, 1977, Exercise 9.3, for the local factor.
-/

open Module
open scoped BigOperators Pointwise

/-! ### Endomorphisms of finite order -/

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {A : End ℂ V}

section Order

variable {m : ℕ} [NeZero m] [Fintype (rootsOfUnity m ℂ)] (hA : A ^ m = 1)
include hA

open Classical in
/-- An endomorphism of a finite-dimensional complex vector space with `A ^ m = 1`, where `m ≠ 0`, is
diagonal in some basis. The diagonal entries are `m`-th roots of unity `ζ`, and the number of
entries `ζ` is the dimension of the eigenspace of `ζ`. -/
theorem exists_toMatrix_eq_diagonal :
    ∃ b : Basis (Σ ζ : rootsOfUnity m ℂ, Fin (finrank ℂ (A.eigenspace ζ.1))) ℂ V,
      LinearMap.toMatrix b b A = .diagonal fun i => (i.fst.1 : ℂ) := by
  -- As `X ^ m - 1` is squarefree, `V` is the direct sum of the eigenspaces. Collect bases of these.
  have semisimple : A.IsSemisimple := isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.X_pow_sub_one_separable_iff.2 (NeZero.ne (m : ℂ))).squarefree (by simp [hA])
  have spans : ⨆ ζ : rootsOfUnity m ℂ, A.eigenspace ζ.1 = ⊤ := by
    refine top_unique (semisimple.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v hv => ?_))
    obtain rfl | ne := eq_or_ne v 0
    · exact zero_mem _
    have root : μ ^ m = 1 :=
      smul_left_injective ℂ ne (by simp [← HasEigenvector.pow_apply ⟨hv, ne⟩, hA])
    exact Submodule.mem_iSup_of_mem (rootsOfUnity.mkOfPowEq μ root) hv
  have internal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (A.eigenspaces_iSupIndep.comp rootsOfUnity.coe_injective) spans
  let b := internal.collectedBasis fun ζ => finBasis ℂ (A.eigenspace ζ.1)
  have eigen (i) : A (b i) = (i.fst.1 : ℂ) • b i :=
    mem_eigenspace_iff.1 (internal.collectedBasis_mem _ i)
  refine ⟨b, Matrix.ext fun i j => ?_⟩
  simp +contextual [LinearMap.toMatrix_apply, eigen, Matrix.diagonal_apply, Finsupp.single_apply,
    eq_comm]

/-- If `A ^ m = 1` with `m ≠ 0`, the trace of `A` is the sum of the `m`-th roots of unity, each
counted with the dimension of its eigenspace. -/
theorem trace_eq_sum_finrank_eigenspace :
    LinearMap.trace ℂ V A = ∑ z : rootsOfUnity m ℂ, finrank ℂ (A.eigenspace z.1) * (z.1 : ℂ) := by
  classical
  obtain ⟨b, diagonal⟩ := exists_toMatrix_eq_diagonal hA
  simp [LinearMap.trace_eq_matrix_trace ℂ b, diagonal, Fintype.sum_sigma]

/-- If `A ^ m = 1` with `m ≠ 0`, the dimension of a stable subspace `W` is the sum of the dimensions
of the eigenspaces in `W`. -/
theorem sum_finrank_inf_eigenspace {W : Submodule ℂ V} (hW : ∀ v ∈ W, A v ∈ W) :
    ∑ z : rootsOfUnity m ℂ, finrank ℂ ↥(W ⊓ A.eigenspace z.1) = finrank ℂ W := by
  -- Count a basis of `W` that is made of bases of the eigenspaces of the restriction.
  obtain ⟨b, -⟩ := exists_toMatrix_eq_diagonal (A := A.restrict hW) (m := m) <| by
    ext
    simp [pow_restrict m hW, hA]
  rw [finrank_eq_card_basis b, Fintype.card_sigma]
  congr! 1 with z
  rw [Submodule.inf_genEigenspace A W hW, Submodule.finrank_map_subtype_eq, Fintype.card_fin]

end Order

/-- If `A ^ m = 1` with `m ≠ 0`, and `|z| < 1`, the local factor `det (1 - z A)⁻¹` is the
exponential of the sum of the `tr (A ^ j) z ^ j / j` over `j ≥ 1`. The term `j = 0` is zero, since
division by zero gives zero. -/
theorem inv_det_one_sub_smul_eq_exp {m : ℕ} [NeZero m] (hA : A ^ m = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (LinearMap.det (1 - z • A))⁻¹ =
      Complex.exp (∑' j : ℕ, LinearMap.trace ℂ V (A ^ j) * z ^ j / j) := by
  -- Both sides are `∏ (1 - ζ z)⁻¹` over the diagonal entries `ζ` of `A`.
  classical
  have := Fintype.ofFinite (rootsOfUnity m ℂ)
  obtain ⟨b, eq⟩ := exists_toMatrix_eq_diagonal hA
  obtain ⟨ζ, diagonal, norm_eq⟩ : ∃ ζ, LinearMap.toMatrix b b A = .diagonal ζ ∧ ∀ i, ‖ζ i‖ = 1 :=
    ⟨_, eq, fun i => Complex.norm_eq_one_of_mem_rootsOfUnity i.fst.2⟩
  have norm_lt (i) : ‖ζ i * z‖ < 1 := by simpa [norm_eq]
  have det_eq : LinearMap.det (1 - z • A) = ∏ i, (1 - ζ i * z) := by
    simp [← LinearMap.det_toMatrix b, diagonal, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
      mul_comm z]
  have trace_eq (j : ℕ) : LinearMap.trace ℂ V (A ^ j) * z ^ j = ∑ i, (ζ i * z) ^ j := by
    simp [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.toMatrix_pow, diagonal,
      Matrix.diagonal_pow, Finset.sum_mul, mul_pow]
  have series : HasSum (fun j : ℕ => LinearMap.trace ℂ V (A ^ j) * z ^ j / j)
      (∑ i, -Complex.log (1 - ζ i * z)) := by
    simpa only [trace_eq, Finset.sum_div] using
      hasSum_sum fun i _ => Complex.hasSum_taylorSeries_neg_log (norm_lt i)
  rw [series.tsum_eq, det_eq, Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_neg, Complex.exp_log (isUnit_one_sub_of_norm_lt_one (norm_lt i)).ne_zero]

end Module.End

/-! ### Means -/

/-- Let `r` map a nonempty finite set `X` to a finite group. If each left translation of the group
lifts to a permutation of `X`, then `r` preserves means. -/
theorem Fintype.expect_comp_of_exists_perm {X Γ 𝕜 : Type*} [Fintype X] [Nonempty X] [Group Γ]
    [Fintype Γ] [RCLike 𝕜] (r : X → Γ)
    (lift : ∀ τ, ∃ e : Equiv.Perm X, ∀ x, r (e x) = τ * r x) (f : Γ → 𝕜) :
    𝔼 x, f (r x) = 𝔼 τ, f τ := by
  -- The mean of `f (τ * r x)` over one variable does not depend on the other.
  have left (τ) : 𝔼 x, f (τ * r x) = 𝔼 x, f (r x) :=
    (lift τ).elim fun e he => expect_equiv e _ _ (by simp [he])
  have right (x) : 𝔼 τ, f (τ * r x) = 𝔼 τ, f τ := expect_equiv (.mulRight _) _ _ fun _ => rfl
  simpa [left, right] using Finset.expect_comm .univ .univ fun τ x => f (τ * r x)

/-- A surjective homomorphism of finite groups preserves means. -/
theorem MonoidHom.expect_comp_of_surjective {G Γ : Type*} [Group G] [Fintype G] [Group Γ]
    [Fintype Γ] {r : G →* Γ} (onto : Function.Surjective r) (f : Γ → ℂ) :
    𝔼 σ, f (r σ) = 𝔼 τ, f τ :=
  Fintype.expect_comp_of_exists_perm r (onto.forall.2 fun ρ => ⟨.mulLeft ρ, map_mul r ρ⟩) f

/-- If a homomorphism `r` maps the finite subgroup `U` onto `V`, the mean of `f ∘ r` over `U` is
that of `f` over `V`. -/
theorem Subgroup.expect_comp_of_map_eq {G Γ : Type*} [Group G] [Group Γ] {r : G →* Γ}
    {U : Subgroup G} {V : Subgroup Γ} [Fintype U] [Fintype V] (map_eq : U.map r = V) (f : Γ → ℂ) :
    𝔼 σ : U, f (r σ) = 𝔼 τ : V, f τ := by
  subst map_eq
  exact MonoidHom.expect_comp_of_surjective (r.subgroupMap_surjective U) (f ·)

/-! ### Induced functions -/

/-- A *class function* on a group takes the same value at conjugate elements. -/
def IsClassFun {G : Type*} [Group G] (χ : G → ℂ) : Prop := ∀ σ τ, χ (τ * σ * τ⁻¹) = χ σ

/-- The composite of a class function with a homomorphism is a class function. -/
theorem IsClassFun.comp {G Γ : Type*} [Group G] [Group Γ] {χ : Γ → ℂ} (hχ : IsClassFun χ)
    (r : G →* Γ) : IsClassFun (χ ∘ r) := fun σ τ => by simpa using hχ (r σ) (r τ)

namespace Subgroup

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G)

open Classical in
/-- The class function on the finite group `G` induced from a function `φ` on the subgroup `H`, by
Frobenius' formula. If `φ` is the character of a representation, this is the character of the
induced representation. -/
noncomputable def inducedClassFun (φ : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0

/-- An induced function is invariant under conjugation. -/
@[simp] theorem inducedClassFun_conj (φ : H → ℂ) (g x : G) :
    H.inducedClassFun φ (x * g * x⁻¹) = H.inducedClassFun φ g := by
  classical
  exact congrArg (HMul.hMul _) (Fintype.sum_equiv (.mulLeft x⁻¹) _ _ fun y => by simp [mul_assoc])

open Classical in
/-- Induction spreads each value `φ h` over the conjugates of `h` in `G`. -/
theorem inducedClassFun_eq_expect [Fintype H] (φ : H → ℂ) (g : G) :
    H.inducedClassFun φ g = ∑ x : G, 𝔼 h : H, if x * h * x⁻¹ = g then φ h else 0 := by
  rw [inducedClassFun, Finset.mul_sum]
  congr! 1 with x
  obtain ⟨y, rfl⟩ := (MulAut.conj x).surjective g
  by_cases mem : y ∈ H
  · lift y to H using mem
    simp [mul_assoc, NNRat.smul_def]
  · simp [mul_assoc, mem, ne_of_mem_of_not_mem (SetLike.coe_mem _) mem]

open Classical in
/-- **Frobenius reciprocity.** For a class function `θ`, the mean over `G` of `θ` times the function
induced from `φ` is the mean over `H` of `φ θ`. -/
theorem expect_inducedClassFun_mul [Fintype H] (φ : H → ℂ) {θ : G → ℂ} (hθ : IsClassFun θ) :
    𝔼 g, H.inducedClassFun φ g * θ g = 𝔼 h : H, φ h * θ h := by
  -- Take the mean over `G` first. For each `x` and `h` only the term at `x h x⁻¹` is left.
  simp only [inducedClassFun_eq_expect, Finset.sum_mul, Finset.expect_mul, Finset.expect_sum_comm,
    Finset.expect_comm (.univ (α := G))]
  simp [hθ _, ← Finset.mul_expect, NNRat.smul_def]

/-- Induction preserves the mean of a function. -/
theorem expect_inducedClassFun [Fintype H] (φ : H → ℂ) : 𝔼 g, H.inducedClassFun φ g = 𝔼 h, φ h := by
  simpa using H.expect_inducedClassFun_mul φ (θ := 1) fun _ _ => rfl

end Subgroup

open Classical Finset in
/-- The character induced from the trivial character of the stabiliser of `x` counts the fixed
points in the orbit of `x`. -/
theorem MulAction.inducedClassFun_stabilizer_one {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (x : X) (σ : G) :
    (stabilizer G x).inducedClassFun 1 σ = #{y | y ∈ orbit G x ∧ σ • y = y} := by
  -- The points of the orbit correspond to the cosets of the stabiliser. Count the `τ` for which `σ`
  -- fixes `τ x` coset by coset.
  let S : Set X := {y | y ∈ orbit G x ∧ σ • y = y}
  have cosets : Nat.card (ofQuotientStabilizer G x ⁻¹' S) = Nat.card S :=
    Nat.card_preimage_of_injective (injective_ofQuotientStabilizer G x)
      fun _ ⟨⟨τ, eq⟩, _⟩ => ⟨τ, eq⟩
  have count : Nat.card {τ : G | τ • x ∈ S} = Nat.card (stabilizer G x) * Nat.card S :=
    cosets ▸ QuotientGroup.card_preimage_mk _ (ofQuotientStabilizer G x ⁻¹' S)
  rw [Subgroup.inducedClassFun, inv_mul_eq_iff_eq_mul₀ (mod_cast Nat.card_pos.ne')]
  simpa [S, mul_smul, inv_smul_eq_iff, Fintype.card_subtype, ← Nat.cast_mul] using count

/-! ### Linear characters -/

namespace MonoidHom

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
/-- A linear character is a class function. -/
theorem isClassFun (ψ : G →* ℂˣ) : IsClassFun (ψ ·) := fun _ _ => by simp

open Classical in
/-- The mean of a linear character is one if it is trivial and zero otherwise. -/
theorem expect_coe_units (ψ : G →* ℂˣ) : 𝔼 g, (ψ g : ℂ) = if ψ = 1 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by simp)]
  simpa [DFunLike.ext_iff] using sum_hom_units ((Units.coeHom ℂ).comp ψ)

omit [Fintype G] in
open Classical in
/-- Let the linear character `ψ` have order `d`, the index of its kernel. Then the geometric sum
`1 + ψ + ⋯ + ψ ^ (d - 1)` is `d` on the kernel, and zero outside it. -/
theorem sum_pow_apply (ψ : G →* ℂˣ) (g : G) :
    ∑ j ∈ .range ψ.ker.index, (ψ g : ℂ) ^ j = if ψ g = 1 then ψ.ker.index else 0 := by
  have root : (ψ g : ℂ) ^ ψ.ker.index = 1 := by simpa [Units.ext_iff] using ψ.ker.pow_index_mem g
  split_ifs with trivial <;> simp [trivial, geom_sum_eq, root]

open Classical in
/-- The function induced from the kernel of a linear character `ψ` by a linear character `χ` is
`χ` times the index on the kernel, and zero outside it. -/
theorem inducedClassFun_ker (χ ψ : G →* ℂˣ) (g : G) :
    ψ.ker.inducedClassFun (χ ·) g = if ψ g = 1 then ψ.ker.index * (χ g : ℂ) else 0 := by
  have index_eq : (ψ.ker.index : ℂ) = (Nat.card ψ.ker : ℂ)⁻¹ * Fintype.card G := by
    rw [Fintype.card_eq_nat_card, ← ψ.ker.card_mul_index, Nat.cast_mul,
      inv_mul_cancel_left₀ (mod_cast Nat.card_pos.ne')]
  -- A conjugate of `g` lies in the kernel if and only if `g` does.
  simp [index_eq, Subgroup.inducedClassFun, mul_assoc]

/-- Let `χ` and `ψ` be linear characters, and let `ψ` have order `d`, the index of its kernel. Then
`χ ψ + χ ψ ^ 2 + ⋯ + χ ψ ^ d` is the character induced from the restriction of `χ` to the kernel. -/
theorem sum_mul_pow_eq_inducedClassFun (χ ψ : G →* ℂˣ) :
    ∑ j ∈ .range ψ.ker.index, (fun g => ((χ * ψ ^ (j + 1)) g : ℂ)) =
      ψ.ker.inducedClassFun (χ ·) := by
  classical
  ext g
  -- Both sides are `d * χ g` on the kernel and zero outside it.
  simp +contextual [pow_succ, ← mul_assoc, ← Finset.sum_mul, sum_pow_apply, inducedClassFun_ker,
    mul_comm (χ g : ℂ)]

end MonoidHom

/-! ### Fixed vectors -/

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- The fixed space of the subgroup `H`: the vectors that every element of `H` fixes. -/
noncomputable abbrev fixedSpace (H : Subgroup G) : Submodule ℂ V := invariants (ρ.comp H.subtype)

section FixedSpace

variable {ρ} {H H' : Subgroup G} {v : V}

theorem mem_fixedSpace : v ∈ ρ.fixedSpace H ↔ H ≤ ρ.stabilizer v :=
  ⟨fun mem h hh => mem ⟨h, hh⟩, fun le h => le h.2⟩

theorem fixedSpace_anti (le : H ≤ H') : ρ.fixedSpace H' ≤ ρ.fixedSpace H :=
  fun _ hv => mem_fixedSpace.2 (le.trans (mem_fixedSpace.1 hv))

theorem fixedSpace_sup : ρ.fixedSpace (H ⊔ H') = ρ.fixedSpace H ⊓ ρ.fixedSpace H' := by
  ext v
  simp only [Submodule.mem_inf, mem_fixedSpace, sup_le_iff]

variable (ρ) in
theorem fixedSpace_conj (g : G) (H : Subgroup G) :
    ρ.fixedSpace (MulAut.conj g • H) = (ρ.fixedSpace H).map (ρ g) := by
  rw [← Submodule.map_comap_eq_of_surjective (ρ.apply_bijective g).2 (ρ.fixedSpace _)]
  congr 1
  ext v
  simp only [Submodule.mem_comap, mem_fixedSpace, stabilizer_conj]
  exact Subgroup.pointwise_smul_le_pointwise_smul_iff

variable (ρ) in
/-- The fixed spaces of conjugate subgroups have the same dimension. -/
theorem finrank_fixedSpace_conj (g : G) (H : Subgroup G) :
    finrank ℂ (ρ.fixedSpace (MulAut.conj g • H)) = finrank ℂ (ρ.fixedSpace H) :=
  ρ.fixedSpace_conj g H ▸ (LinearEquiv.ofBijective _ (ρ.apply_bijective g)).finrank_map_eq _

variable (ρ) in
/-- An element that normalises `H` preserves the fixed space of `H`. -/
theorem apply_mem_fixedSpace {g : G} (hg : MulAut.conj g • H = H) :
    ∀ v ∈ ρ.fixedSpace H, ρ g v ∈ ρ.fixedSpace H := fun _ hv =>
  hg ▸ (ρ.fixedSpace_conj g H).ge (Submodule.mem_map_of_mem hv)

end FixedSpace

/-- If an endomorphism `T` restricts to `A` on the invariant vectors, the mean of the traces of the
`ρ(g) T` over `G` is the trace of `A`. -/
theorem expect_trace_mul [FiniteDimensional ℂ V] [Fintype G] {T : End ℂ V} {A : End ℂ ρ.invariants}
    (hA : ∀ x, (A x : V) = T x) : 𝔼 g, LinearMap.trace ℂ V (ρ g * T) = LinearMap.trace ℂ _ A := by
  -- The mean of the `ρ(g) T` has its values in the invariants, on which it is `A`.
  let _ : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero (by simp)
  have mem (v) : (ρ.averageMap * T) v ∈ ρ.invariants := ρ.averageMap_invariant _
  have restrict : (ρ.averageMap * T).restrict (fun v _ => mem v) = A := by
    ext x
    simpa [← hA] using ρ.averageMap_id _ (A x).2
  rw [← restrict, LinearMap.trace_restrict_eq_of_forall_mem _ _ mem]
  simp [averageMap, GroupAlgebra.average, Finset.sum_mul, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul]

open Classical in
/-- The character of the permutation representation on a finite set `X` counts fixed points. -/
theorem character_ofMulAction {X : Type*} [Fintype X] [MulAction G X] (g : G) :
    (ofMulAction ℂ G X).character g = Finset.card {x : X | g • x = x} := by
  simp [character, LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis X ℂ), Matrix.trace,
    LinearMap.toMatrix_apply, MonoidAlgebra.basis, Finsupp.single_apply]

/-- The mean of a function `θ` on `G` against the character of `ρ`. If `θ` is a character and `ρ` is
irreducible, it is the multiplicity in `θ` of the dual of `ρ`. It is zero if `V` has infinite
dimension. -/
noncomputable def multiplicity [Fintype G] : (G → ℂ) →+ ℂ :=
  .mk' (fun θ => 𝔼 g, θ g * ρ.character g) fun _ _ => by simp [add_mul, Finset.expect_add_distrib]

/-- **Frobenius reciprocity** for a function induced from `H` and the restriction of `ρ` to `H`. -/
theorem multiplicity_inducedClassFun [Fintype G] (H : Subgroup G) [Fintype H] (φ : H → ℂ) :
    ρ.multiplicity (H.inducedClassFun φ) = multiplicity (ρ.comp H.subtype) φ :=
  H.expect_inducedClassFun_mul φ ρ.char_conj

variable [FiniteDimensional ℂ V]

/-- The dimensions of the fixed spaces of `H` and `H'` add up to at most those of the fixed spaces
of a common subgroup `U` and of the subgroup that they generate. -/
theorem finrank_fixedSpace_add_le {U H H' : Subgroup G} (le : U ≤ H) (le' : U ≤ H') :
    finrank ℂ (ρ.fixedSpace H) + finrank ℂ (ρ.fixedSpace H') ≤
      finrank ℂ (ρ.fixedSpace U) + finrank ℂ (ρ.fixedSpace (H ⊔ H')) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, fixedSpace_sup, add_le_add_iff_right]
  exact Submodule.finrank_mono (sup_le (fixedSpace_anti le) (fixedSpace_anti le'))

variable [Fintype G]

/-- The mean of a character is the dimension of the invariants. -/
theorem expect_character : 𝔼 g, ρ.character g = finrank ℂ ρ.invariants := by
  simpa [character] using ρ.expect_trace_mul (T := 1) (A := 1) fun _ => rfl

/-- The character of `ρ`, paired with that of the permutation representation on `G / H`, gives the
dimension of the fixed space of `H`. -/
theorem multiplicity_inducedClassFun_one (H : Subgroup G) :
    ρ.multiplicity (H.inducedClassFun 1) = finrank ℂ (ρ.fixedSpace H) := by
  have := Fintype.ofFinite H
  rw [multiplicity_inducedClassFun, ← expect_character]
  simp [multiplicity]

end Representation
