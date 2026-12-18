import Lib.Field.Transcendence.AlgebraicIndependent
import Lib.CommAlg.Affine.JacobianCriterion
import Lib.Derivation.Generators
import Lib.Derivation.Taylor
import Lib.LinearAlgebra.Determinant.AlternatingMap
import Lib.LinearAlgebra.Determinant.Bounds
import Lib.Valuation.Basic

/-!
# Partial derivatives and Jacobians in a function field

This file develops the calculus of Jacobians in a field extension `K / k` of characteristic zero and
finite transcendence degree. A transcendence basis `z` has partial derivatives `∂/∂zᵢ`, the
derivations dual to it (`partials`). The Jacobian `jacobian D u` of a family `u` is
`det (D j (u i))`, and its logarithmic Jacobian `logJacobian D u` is `det (D j (u i) / u i)`.

A derivation is determined by its values on `z`, which gives the chain rule
(`IsTranscendenceBasis.apply_eq_sum_map_smul`) and, by taking determinants, the rules for Jacobians
under a change of coordinates, along an embedding of fields and in a tower. The main result is
the Jacobian criterion: `u` is a transcendence basis if and only if `det (∂uᵢ/∂zⱼ)` is nonzero
(`IsTranscendenceBasis.jacobian_ne_zero_iff`). The last sections pass between two bases by
exchanging one member at a time, choose coordinates that are best at a valuation, and describe the
top forms `du₁ ∧ ⋯ ∧ duₙ` and their values on derivations. These rules let
`Lib.Pluricanonical.Basic` work with pluricanonical forms without choosing a model of `K`.
-/

variable {k K L σ τ ρ : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {z u : σ → K} {D : σ → Derivation k K K}

namespace FunctionField

/-! ### Partial derivatives -/

variable [DecidableEq σ] [DecidableEq τ]

/-- In characteristic zero and for algebraically independent `z`, the field `∂/∂zᵢ` has the values
on `z` that define it. -/
theorem _root_.AlgebraicIndependent.partials_apply [CharZero k] (hz : AlgebraicIndependent k z)
    (i j : σ) : partials k z i (z j) = if i = j then 1 else 0 := by
  unfold partials
  convert Classical.epsilon_spec
    (Derivation.exists_apply_eq_of_algebraicIndependent hz fun j ↦ if i = j then (1 : K) else 0) j

/-! ### Jacobians -/

variable [Fintype σ] [Fintype τ]

/-- The Jacobian of functions whose derivatives lie in a subring lies in that subring. -/
theorem jacobian_mem {S : Type*} [SetLike S K] [SubringClass S K] {O : S}
    (h : ∀ i j, D j (u i) ∈ O) : jacobian D u ∈ O :=
  Matrix.det_mem_of_forall_mem h

/-- The logarithmic Jacobian of functions whose logarithmic derivatives lie in a subring lies in
that subring. -/
theorem logJacobian_mem {S : Type*} [SetLike S K] [SubringClass S K] {O : S}
    (h : ∀ j i, D j (u i) / u i ∈ O) : logJacobian D u ∈ O :=
  Matrix.det_mem_of_forall_mem fun i j ↦ h j i

theorem jacobian_comp_equiv (D : σ → Derivation k K K) (u : σ → K) (e : τ ≃ σ) :
    jacobian (D ∘ e) (u ∘ e) = jacobian D u :=
  Matrix.det_submatrix_equiv_self e (Derivation.jacobian D u)

/-- Multiplying each derivation `D i` by `c i` multiplies the Jacobian by `∏ c i`. -/
theorem jacobian_smul (c : σ → K) (D : σ → Derivation k K K) (u : σ → K) :
    jacobian (fun i ↦ c i • D i) u = (∏ i, c i) * jacobian D u :=
  Matrix.det_mul_row c (Derivation.jacobian D u)

/-- If the derivations of the second block vanish on `u`, the Jacobian matrix of `(u, w)` is block
triangular, so that the Jacobian is the product of that of `u` for the first block and that of `w`
for the second. -/
theorem jacobian_sumElim_of_apply_eq_zero {E : σ ⊕ τ → Derivation k K K}
    (const : ∀ i j, E (.inr j) (u i) = 0) (w : τ → K) :
    jacobian E (Sum.elim u w) = jacobian (E ∘ .inl) u * jacobian (E ∘ .inr) w := by
  simp only [jacobian]
  rw [← Matrix.det_fromBlocks_zero₁₂ _ (Derivation.jacobian (E ∘ .inl) w)]
  congr 1
  ext (i | i) (j | j) <;> simp [const]

/-- **Jacobians on a fibration.** Let `E ⊆ F` be subfields of `K` over `k`, and let the functions
`s` lie in `E`. On extensions `θ` of derivations `v` of `E` and on derivations `δ` over `F`, the
form `ds ∧ du` has the value `ds(v) · du(δ)`, since the `δ` vanish on `s`. -/
theorem jacobian_sumElim_of_extends {E F : Type*} [Field E] [Field F] [Algebra k E] [Algebra k F]
    [Algebra E F] [Algebra E K] [Algebra F K] [IsScalarTower k F K] [IsScalarTower E F K]
    {v : τ → Derivation k E E} {θ : τ → Derivation k K K} (lifts : ∀ j, (θ j).Extends (v j))
    (δ : σ → Derivation F K K) (s : τ → E) (u : σ → K) :
    jacobian (Sum.elim θ (δ · |>.restrictScalars k)) (Sum.elim (algebraMap E K ∘ s) u) =
      algebraMap E K (jacobian v s) * jacobian δ u := by
  rw [jacobian_sumElim_of_apply_eq_zero (by simp [IsScalarTower.algebraMap_apply E F K]),
    ← jacobian_hom_comp lifts]
  rfl

/-- If `duᵢ = ∑ⱼ Aᵢⱼ dzⱼ` holds on the derivations `D`, then so does `du = det A · dz`. -/
theorem jacobian_eq_det_mul (A : Matrix σ σ K) (chain : ∀ i l, D l (u i) = ∑ j, A i j * D l (z j)) :
    jacobian D u = A.det * jacobian D z :=
  (congrArg _ (Matrix.ext chain)).trans (Matrix.det_mul ..)

/-- **Chain rule for Jacobians.** Let the derivations `δᵢ` of `S` act on the image of `φ : B → S` as
the combinations `∑ₗ μᵢₗ Vₗ` of derivations `Vₗ` of `B`. Then Jacobians for the `δᵢ` are `det μ`
times those for the `Vₗ`. -/
theorem jacobian_comp_eq_mul_det {B S : Type*} [CommRing B] [CommRing S] [Algebra k B] [Algebra k S]
    (φ : B →ₐ[k] S) {V : σ → Derivation k B B} {δ : σ → Derivation k S S} {μ : Matrix σ σ S}
    (chain : ∀ i f, δ i (φ f) = ∑ l, μ i l * φ (V l f)) (x : σ → B) :
    jacobian δ (φ ∘ x) = φ (jacobian V x) * μ.det := by
  rw [jacobian, jacobian, φ.map_det, ← μ.det_transpose, ← Matrix.det_mul]
  exact congrArg _ (Matrix.ext fun j i ↦ by simp [chain, Matrix.mul_apply, mul_comm])

end FunctionField

namespace IsTranscendenceBasis

open FunctionField

/-! ### Derivations and transcendence bases -/

theorem trdeg_eq_fintypeCard [Fintype σ]
    (hz : IsTranscendenceBasis k z) : Algebra.trdeg k K = Fintype.card σ := by
  simpa using hz.lift_cardinalMk_eq_trdeg.symm

open Submodule in
/-- In characteristic zero the differentials of a transcendence basis of a field span its Kähler
differentials. -/
theorem span_range_kaehlerDifferential_eq_top [CharZero k]
    (hz : IsTranscendenceBasis k z) :
    span K (.range fun i ↦ KaehlerDifferential.D k K (z i)) = ⊤ := by
  -- Modulo the span `N` the universal derivation kills the basis, so it is zero.
  set N := span K (.range fun i ↦ KaehlerDifferential.D k K (z i))
  have zero : N.mkQ.compDer (KaehlerDifferential.D k K) = 0 :=
    derivation_ext hz fun i ↦ (Quotient.mk_eq_zero N).2 (subset_span ⟨i, rfl⟩)
  exact KaehlerDifferential.eq_top_of_forall_D_mem fun a ↦ (Quotient.mk_eq_zero N).1 congr($zero a)

variable [CharZero k]

/-- Derivations with the values of the partial derivatives on `z` are the partial derivatives. Here
`z` is a transcendence basis and `k` has characteristic zero. -/
theorem eq_partials [DecidableEq σ] (hz : IsTranscendenceBasis k z)
    (dual : ∀ i j, D i (z j) = if i = j then 1 else 0) : D = partials k z :=
  funext fun i ↦ derivation_ext hz fun j ↦ (dual i j).trans (hz.1.partials_apply i j).symm

/-- The partial derivatives commute, since their brackets vanish on the coordinates. Here `z` is a
transcendence basis and `k` has characteristic zero. -/
theorem isCommuting_partials (hz : IsTranscendenceBasis k z) :
    Derivation.IsCommuting (partials k z) := fun i j a ↦ by
  classical
  have bracket : ⁅partials k z i, partials k z j⁆ = 0 := derivation_ext hz <| by
    simp [Derivation.commutator_apply, hz.1.partials_apply, apply_ite (partials k z _)]
  exact sub_eq_zero.1 congr($bracket a)

variable [Fintype σ]

/-- **Chain rule** along a ring homomorphism `φ`. An additive map `δ` that vanishes on `k` and
satisfies `δ(ab) = φ(a) δb + φ(b) δa` is given by `δa = ∑ φ(∂a/∂zᵢ) δzᵢ`. Here `z` is a finite
transcendence basis and `k` has characteristic zero. -/
theorem apply_eq_sum_map_smul {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (hz : IsTranscendenceBasis k z) (φ : K →+* A) {δ : K → M}
    (add : ∀ a b, δ (a + b) = δ a + δ b) (mul : ∀ a b, δ (a * b) = φ a • δ b + φ b • δ a)
    (const : ∀ a, δ (algebraMap k K a) = 0) (a : K) :
    δ a = ∑ i, φ (partials k z i a) • δ (z i) := by
  -- The difference `ε` of the two sides obeys the same rules and vanishes on `z`. So it is zero.
  classical
  let ε (a) := δ a - ∑ i, φ (partials k z i a) • δ (z i)
  refine sub_eq_zero.1 <| KaehlerDifferential.apply_mem_of_leibniz (N := (⊥ : Submodule A M))
    hz.span_range_kaehlerDifferential_eq_top φ (δ := ε) (by simp) ?add ?mul (by simp [ε, const])
    (by simp [ε, hz.1.partials_apply]) a
  all_goals simp [ε, add, mul, add_smul, mul_smul, smul_sub, Finset.sum_add_distrib,
    Finset.smul_sum, add_sub_add_comm]

/-- The chain rule `δ a = ∑ ∂a/∂zᵢ · δ zᵢ` for a derivation with values in any vector space. Here
`z` is a finite transcendence basis and `k` has characteristic zero. -/
theorem apply_eq_sum_smul {M : Type*} [AddCommGroup M] [Module K M] [Module k M]
    (hz : IsTranscendenceBasis k z) (δ : Derivation k K M) (a : K) :
    δ a = ∑ i, partials k z i a • δ (z i) :=
  hz.apply_eq_sum_map_smul (.id K) δ.map_add δ.leibniz δ.map_algebraMap a

/-- The chain rule along an embedding `j : K → L`: for a derivation `δ` of `L` one has
`δ (j a) = ∑ j (∂a/∂zᵢ) · δ (j zᵢ)`. Here `z` is a finite transcendence basis and `k` has
characteristic zero. -/
theorem apply_algHom_eq_sum (hz : IsTranscendenceBasis k z) (j : K →ₐ[k] L) (δ : Derivation k L L)
    (a : K) : δ (j a) = ∑ i, j (partials k z i a) * δ (j (z i)) :=
  hz.apply_eq_sum_map_smul j.toRingHom (δ := δ ∘ j) (by simp) (by simp) (by simp) a

/-- If `z` is a transcendence basis of `K / k` and its image under `j` is independent over `F`, then
`j` commutes with the partial derivatives with respect to these families. Here `k` has
characteristic zero. -/
theorem partials_algHom {F : Type*} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L]
    {j : K →ₐ[k] L} (hz : IsTranscendenceBasis k z) (hz' : AlgebraicIndependent F (j ∘ z)) (l a) :
    partials F (j ∘ z) l (j a) = j (partials k z l a) := by
  classical
  have : CharZero F := Algebra.charZero_of_charZero k F
  have dual (i : σ) : partials F (j ∘ z) l (j (z i)) = if l = i then 1 else 0 :=
    hz'.partials_apply l i
  simpa [dual] using hz.apply_algHom_eq_sum j ((partials F (j ∘ z) l).restrictScalars k) a

/-- The derivations `∂/∂zᵢ` form a basis of the derivations. Here `z` is a finite transcendence
basis and `k` has characteristic zero. -/
theorem exists_basis_eq_partials (hz : IsTranscendenceBasis k z) :
    ∃ B : Module.Basis σ K (Derivation k K K), ⇑B = partials k z := by
  classical
  refine ⟨.mk (v := partials k z) ?_ fun δ _ ↦ ?_, Module.Basis.coe_mk _ _⟩
  · -- The coefficients of a linear relation are its values on `z`.
    exact Fintype.linearIndependent_iff.2 fun c relation j ↦ by
      simpa [hz.1.partials_apply] using congr($relation (z j))
  · -- They span by the chain rule.
    refine (Submodule.mem_span_range_iff_exists_fun K).2
      ⟨fun i ↦ δ (z i), Derivation.ext fun a ↦ ?_⟩
    simpa [mul_comm] using (hz.apply_eq_sum_smul δ a).symm

/-! ### Jacobians in coordinates -/

variable [DecidableEq σ] [DecidableEq τ] [Fintype τ]

/-- The Jacobian of the coordinates with respect to their own partial derivatives is `1`. Here `z`
is a transcendence basis and `k` has characteristic zero. -/
theorem jacobian_self (hz : IsTranscendenceBasis k z) : jacobian (partials k z) z = 1 :=
  jacobian_eq_one hz.1.partials_apply

/-- **Chain rule for Jacobians** along an embedding `j : K → L`: for derivations `E` of `L`, the
Jacobian of `j ∘ u` is `j (det (∂u/∂z))` times the Jacobian of `j ∘ z`. Here `z` is a transcendence
basis and `k` has characteristic zero. -/
theorem jacobian_map (hz : IsTranscendenceBasis k z) (j : K →ₐ[k] L) (E : σ → Derivation k L L)
    (u : σ → K) : jacobian E (j ∘ u) = j (jacobian (partials k z) u) * jacobian E (j ∘ z) := by
  rw [jacobian.eq_def (partials k z), j.map_det]
  exact jacobian_eq_det_mul _ fun i l ↦ hz.apply_algHom_eq_sum j (E l) (u i)

/-- The chain rule in the first group of functions: `du ∧ dv = det (∂u/∂z) dz ∧ dv` for functions
`u` on `K`, embedded in `L` by `j`, and `v` on `L`. Here `z` is a transcendence basis and `k` has
characteristic zero. -/
theorem jacobian_sumElim_map (hz : IsTranscendenceBasis k z) (j : K →ₐ[k] L)
    (E : σ ⊕ τ → Derivation k L L) (u : σ → K) (v : τ → L) :
    jacobian E (Sum.elim (j ∘ u) v) =
      j (jacobian (partials k z) u) * jacobian E (Sum.elim (j ∘ z) v) := by
  -- The block matrix `A = diag (j (∂u/∂z), 1)` writes `(du, dv)` in terms of `(dz, dv)`.
  let A : Matrix (σ ⊕ τ) (σ ⊕ τ) L :=
    .fromBlocks ((Derivation.jacobian (partials k z) u).map j) 0 0 1
  have det : j (jacobian (partials k z) u) = A.det := by simpa [A] using! j.map_det _
  rw [det]
  refine jacobian_eq_det_mul A fun i l ↦ ?_
  obtain a | b := i
  · -- The row of `u a` is the chain rule along `j`.
    simpa [A] using hz.apply_algHom_eq_sum j (E l) (u a)
  · -- The row of `v b` is a row of the identity matrix.
    simp [A, Matrix.one_apply]

/-- The chain rule for several embeddings `ε i : K → L`, with a transcendence basis `z i` of `K` for
each. The Jacobian of all the `ε i (u a)` together is that of all the `ε i (z i a)`, times the
product of the `ε i (det (∂u/∂zᵢ))`. Here `k` has characteristic zero. -/
theorem jacobian_uncurry_map {z : τ → σ → K}
    (hz : ∀ i, IsTranscendenceBasis k (z i)) (ε : τ → K →ₐ[k] L) (E : τ × σ → Derivation k L L)
    (u : σ → K) : jacobian E (Function.uncurry (ε · ∘ u)) =
      (∏ i, ε i (jacobian (partials k (z i)) u)) * jacobian E
        (Function.uncurry fun i ↦ ε i ∘ z i) := by
  let A : Matrix (σ × τ) (σ × τ) L :=
    .blockDiagonal fun i ↦ (Derivation.jacobian (partials k (z i)) u).map (ε i)
  have det : ∏ i, ε i (jacobian (partials k (z i)) u) = A.det := by
    rw [Matrix.det_blockDiagonal]
    exact Finset.prod_congr rfl fun i _ ↦ (ε i).map_det _
  rw [det, ← A.det_submatrix_equiv_self (.prodComm τ σ)]
  refine jacobian_eq_det_mul _ fun ⟨i, a⟩ l ↦ ?_
  simp [A, (hz i).apply_algHom_eq_sum (ε i) (E l) (u a), Fintype.sum_prod_type_right,
    Matrix.blockDiagonal_apply]

/-- The chain rule for Jacobians: for any derivations `D`, the Jacobian of `u` is the Jacobian of
the coordinates `z` times `det (∂u/∂z)`. Here `z` is a transcendence basis and `k` has
characteristic zero. -/
theorem jacobian_chain_rule (hz : IsTranscendenceBasis k z) (D : σ → Derivation k K K) (u : σ → K) :
    jacobian D u = jacobian D z * jacobian (partials k z) u :=
  (hz.jacobian_map (.id k K) D u).trans (mul_comm _ _)

/-- The Jacobians `∂z/∂u` and `∂u/∂z` of a change of coordinates are inverse to each other. Here `k`
has characteristic zero. -/
theorem jacobian_mul_jacobian_eq_one (hz : IsTranscendenceBasis k z) {u : σ → K}
    (hu : IsTranscendenceBasis k u) : jacobian (partials k u) z * jacobian (partials k z) u = 1 :=
  (hz.jacobian_chain_rule _ u).symm.trans hu.jacobian_self

/-- The chain rule along an embedding `j : K → L`: for derivations `E` of `L`, the logarithmic
Jacobian of `j ∘ u` is the Jacobian of `j ∘ z` times the image of the logarithmic Jacobian of `u` in
the coordinates `z`. Here `z` is a transcendence basis and `k` has characteristic zero. -/
theorem logJacobian_map (hz : IsTranscendenceBasis k z) (j : K →ₐ[k] L) (E : σ → Derivation k L L)
    (u : σ → K) : logJacobian E (j ∘ u) = jacobian E (j ∘ z) * j (logJacobian (partials k z) u) :=
      by
  simp [logJacobian_eq_jacobian_div_prod, hz.jacobian_map j E u, mul_comm, mul_div_assoc']

/-! ### Absolute and relative coordinates -/

section Relative

variable {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] {t : τ → F}
  {y : σ → K}

omit [CharZero k] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] in
/-- Transcendence bases of `F/k` and of `K/F` together form one of `K/k`. -/
theorem sumElim_algebraMap (ht : IsTranscendenceBasis k t)
    (hy : IsTranscendenceBasis F y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap F K ∘ t) y) := by
  simpa using (ht.sumElim_comp hy).comp_equiv (Equiv.sumComm τ σ)

/-- The chain rule along the base: for coordinates `t` of `F / k` and functions `s` in `F` we have
`ds ∧ du = det (∂s/∂t) dt ∧ du`. Here `k` has characteristic zero. -/
theorem jacobian_sumElim_algebraMap (ht : IsTranscendenceBasis k t)
    (δ : τ ⊕ σ → Derivation k K K) (s : τ → F) (u : σ → K) :
    jacobian δ (Sum.elim (algebraMap F K ∘ s) u) =
      jacobian (partials k t) s • jacobian δ (Sum.elim (algebraMap F K ∘ t) u) :=
  (ht.jacobian_sumElim_map (IsScalarTower.toAlgHom k F K) δ s u).trans (Algebra.smul_def ..).symm

end Relative

/-! ### The Jacobian criterion -/

/-- The Jacobian of a transcendence basis for derivations that are linearly independent over `K` is
nonzero. Here `k` has characteristic zero. -/
theorem jacobian_ne_zero (hu : IsTranscendenceBasis k u)
    (hD : LinearIndependent K D) : jacobian D u ≠ 0 := by
  intro singular
  obtain ⟨c, ne_zero, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 singular
  have relation : ∑ j, c j • D j = 0 := derivation_ext hu fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
  exact ne_zero (funext (Fintype.linearIndependent_iff.1 hD c relation))

/-- As many functions as there are coordinates form a transcendence basis, if their Jacobian for
some derivations is nonzero. Here `k` has characteristic zero. -/
theorem isTranscendenceBasis_of_jacobian_ne_zero (hz : IsTranscendenceBasis k z)
    (ne : jacobian D u ≠ 0) :
    IsTranscendenceBasis k u :=
  (Derivation.algebraicIndependent_of_det_ne_zero D ne)
    |>.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [hz.trdeg_eq_fintypeCard])

/-- **Jacobian criterion**: `u` is a transcendence basis if and only if `det (∂uᵢ/∂zⱼ) ≠ 0`. Here
`z` is a transcendence basis and `k` has characteristic zero. -/
theorem jacobian_ne_zero_iff (hz : IsTranscendenceBasis k z) (u : σ → K) :
    jacobian (partials k z) u ≠ 0 ↔ IsTranscendenceBasis k u :=
  ⟨hz.isTranscendenceBasis_of_jacobian_ne_zero,
    fun hu ↦ right_ne_zero_of_mul_eq_one (hz.jacobian_mul_jacobian_eq_one hu)⟩

/-- The logarithmic Jacobian of one transcendence basis with respect to another is nonzero. Here `k`
has characteristic zero. -/
theorem logJacobian_ne_zero_of_isTranscendenceBasis (hz : IsTranscendenceBasis k z)
    (hu : IsTranscendenceBasis k u) : logJacobian (partials k z) u ≠ 0 := by
  rw [logJacobian_eq_jacobian_div_prod]
  exact div_ne_zero ((hz.jacobian_ne_zero_iff u).2 hu)
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ hu.1.ne_zero i)

/-! ### Exchange of coordinates -/

/-- **Induction by exchange.** Let a property hold for the transcendence basis `z`, and let it pass
from a transcendence basis to every transcendence basis obtained from it by replacing one member.
Then it holds for every transcendence basis `u` with the same index set. -/
theorem exchange_induction {P : (σ → K) → Prop} (hz : IsTranscendenceBasis k z)
    (hu : IsTranscendenceBasis k u) (base : P z)
    (step : ∀ w, IsTranscendenceBasis k w → P w → ∀ j b,
      IsTranscendenceBasis k (Function.update w j b) → P (Function.update w j b)) : P u := by
  -- Induct on the set `S` of places where two bases differ.
  suffices ∀ S : Finset σ, (∀ l ∉ S, z l = u l) → P u from this .univ (by simp)
  intro S agree
  induction S using Finset.induction generalizing z u with
  | empty => rwa [← funext fun l ↦ agree l (Finset.notMem_empty l)]
  | insert i S _ ih =>
    -- The field `k` is infinite, so two proper subspaces do not cover `K`. Hence some `b` can take
    -- the place `i` in both bases.
    have proper {w : σ → K} (hw : IsTranscendenceBasis k w) :
        (partials k w i).toLinearMap.ker ≠ ⊤ := fun top ↦ by
      simpa [hw.1.partials_apply] using top.ge (x := w i) trivial
    obtain ⟨b, z_ne, u_ne⟩ : ∃ b, partials k z i b ≠ 0 ∧ partials k u i b ≠ 0 := by
      simpa using Submodule.exists_forall_notMem_of_forall_ne_top
        ![(partials k z i).toLinearMap.ker, (partials k u i).toLinearMap.ker]
        (by simp [proper hz, proper hu])
    rw [← jacobian_update hz.1.partials_apply, hz.jacobian_ne_zero_iff] at z_ne
    rw [← jacobian_update hu.1.partials_apply, hu.jacobian_ne_zero_iff] at u_ne
    -- Put `b` into `z`, pass to `u` with `b` in it by induction, and take `b` out again.
    have first : P (Function.update z i b) := step z hz base i b z_ne
    have second : P (Function.update u i b) := ih z_ne u_ne first (by grind)
    simpa [hu] using step _ u_ne second i (u i)

/-! ### The best coordinates at a valuation -/

/-- **Coordinates with the largest Jacobian at a valuation.** Let `O` be a valuation ring of `K`,
and let only the zero derivation be killed by all of the finitely many forms `dwᵢ / ρᵢ`. Then some
of the `wᵢ` are a transcendence basis `u` such that all the forms take values in `O` on the
derivations `ρ ∂/∂u` dual to the chosen forms. The weights are `ρ = 1` for partial derivatives and
`ρ = w` for logarithmic derivatives. Here `k` has characteristic zero. -/
theorem exists_comp_forall_apply_div_mem (hz : IsTranscendenceBasis k z) (O : ValuationSubring K)
    {I : Type*} [Finite I] (w ρ : I → K)
    (detect : ∀ δ : Derivation k K K, (∀ i, δ (w i) / ρ i = 0) → δ = 0) :
    ∃ e : σ → I, IsTranscendenceBasis k (w ∘ e) ∧
      ∀ a i, ρ (e a) * partials k (w ∘ e) a (w i) / ρ i ∈ O := by
  -- Among the forms take a basis whose determinant is largest at `O`, and its dual basis `E`.
  let φ : Derivation k K K →ₗ[K] I → K :=
    { toFun δ i := δ (w i) / ρ i
      map_add' _ _ := funext fun _ ↦ add_div ..
      map_smul' _ _ := funext fun _ ↦ mul_div_assoc .. }
  obtain ⟨B, -⟩ := hz.exists_basis_eq_partials
  obtain ⟨E, e, small : ∀ a i, O.valuation (E a (w i) / ρ i) ≤ 1,
      pivot : ∀ a b, E a (w (e b)) / ρ (e b) = _⟩ :=
    B.exists_echelon_le_one O.valuation
      ((injective_iff_map_eq_zero φ).2 fun δ zero ↦ detect δ (congrFun zero))
  have ne (a) : ρ (e a) ≠ 0 := fun zero ↦ by simpa [zero] using pivot a a
  -- The fields `E / ρ` are dual to the chosen functions. So these are a transcendence basis, and
  -- the fields are its partial derivatives.
  let D (a) := (ρ (e a))⁻¹ • E a
  have dual (a b) : D a (w (e b)) = if a = b then 1 else 0 := by
    simp +contextual [D, (div_eq_iff (ne b)).1 (pivot a b), ne]
  have basis : IsTranscendenceBasis k (w ∘ e) :=
    hz.isTranscendenceBasis_of_jacobian_ne_zero ((jacobian_eq_one dual).trans_ne one_ne_zero)
  exact ⟨e, basis, by
    simpa [D, ← basis.eq_partials dual, ne, O.valuation_le_one_iff, -map_div₀] using small⟩

/-! ### Top forms -/

section TopForm

open exteriorPower

variable {n : ℕ} {z : Fin n → K}

/-- The value `ω(D₁, …, Dₙ)` of a top form `ω` on `n` derivations of `K`. For `ω = φ dz₁ ∧ ⋯ ∧ dzₙ`
it is `φ det (Dⱼ zᵢ)`. -/
noncomputable def _root_.FunctionField.formPairing (D : Fin n → Derivation k K K) :
    ⋀[K]^n Ω[K⁄k] →ₗ[K] K :=
  alternatingMapToDual K _ n fun j ↦ (D j).liftKaehlerDifferential

omit [CharZero k] in
theorem _root_.FunctionField.formPairing_topWedge (D : Fin n → Derivation k K K) (z : Fin n → K) :
    formPairing D (topWedge k z) = jacobian D z := by
  simp [topWedge, formPairing, jacobian, Derivation.jacobian]

/-- For a transcendence basis `z` the form `dz₁ ∧ ⋯ ∧ dzₙ` is not zero, since it has the value `1`
on the fields `∂/∂zᵢ`. Here `k` has characteristic zero. -/
theorem topWedge_ne_zero (hz : IsTranscendenceBasis k z) : topWedge k z ≠ 0 := fun zero ↦ by
  simpa [zero, hz.jacobian_self] using formPairing_topWedge (partials k z) z

/-- For a transcendence basis `z` one has `du₁ ∧ ⋯ ∧ duₙ = det (∂uᵢ/∂zⱼ) · dz₁ ∧ ⋯ ∧ dzₙ`. Here `k`
has characteristic zero. -/
theorem topWedge_eq_smul (hz : IsTranscendenceBasis k z) (u : Fin n → K) :
    topWedge k u = jacobian (partials k z) u • topWedge k z := by
  rw [topWedge, funext fun i ↦ hz.apply_eq_sum_smul (KaehlerDifferential.D k K) (u i)]
  exact AlternatingMap.map_sum_smul_eq_det_smul _ (Derivation.jacobian (partials k z) u) _

/-- If `z₁, …, zₙ` is a transcendence basis, every `n`-form is a multiple of `dz₁ ∧ ⋯ ∧ dzₙ`. Here
`k` has characteristic zero. -/
theorem exists_smul_topWedge_eq (hz : IsTranscendenceBasis k z) (ω : ⋀[K]^n Ω[K⁄k]) :
    ∃ φ : K, φ • topWedge k z = ω := by
  -- The forms `du₁ ∧ ⋯ ∧ duₙ` span.
  refine (Submodule.span_singleton_eq_top_iff K _).1 ?_ ω
  rw [eq_top_iff, ← ιMulti_span_of_span K n Ω[K⁄k]
    (KaehlerDifferential.span_range_derivation k K), Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨u, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 hv
  exact Submodule.mem_span_singleton.2 ⟨jacobian (partials k z) u, (hz.topWedge_eq_smul u).symm⟩

/-- Let the transcendence basis `z` have a nonzero Jacobian `J` for the derivations `D`. Then there
is exactly one top form with a given value on `D`, since `φ dz₁ ∧ ⋯ ∧ dzₙ` has the value `φ J`. Here
`k` has characteristic zero. -/
theorem formPairing_bijective (hz : IsTranscendenceBasis k z) {D : Fin n → Derivation k K K}
    (ne : jacobian D z ≠ 0) : Function.Bijective (formPairing D) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ω ↦ ?_, fun a ↦
    ⟨(a / jacobian D z) • topWedge k z, by simp [formPairing_topWedge, ne]⟩⟩
  obtain ⟨φ, rfl⟩ := hz.exists_smul_topWedge_eq ω
  simp +contextual [formPairing_topWedge, ne]

end TopForm

end IsTranscendenceBasis
