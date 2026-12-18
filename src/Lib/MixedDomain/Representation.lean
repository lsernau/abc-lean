import Lib.Abelian.Torus.Hom
import Lib.LinearAlgebra.BaseChange.ComplexDescent
import Lib.Hermitian.Slice.Subalgebra
import Lib.Hermitian.ArithmeticGroup.Reduction
import Lib.Hermitian.Siegel.Datum

/-!
# Mixed Shimura data in integral coordinates

This file defines the linear algebra data from which a connected mixed Shimura variety is built. A
polarised mixed datum (`PolarizedMixedDatum`), or mixed datum for short, consists of a hermitian
datum, that is, a Lie algebra `𝔢` over `ℤ` with a hermitian symmetric domain `X ⊆ 𝔢_ℝ`, and a
representation `ρ : 𝔢 → 𝔰𝔭(V)` on the lattice `V = ℤ^α ⊕ ℤ^α` with endomorphisms `ε_k`, `k ∈ β`. The
polarisation `E` of `V` is the standard symplectic form, with Gram matrix `-J`. The forms
`ψ_k = E - ε_k^* E` are the coordinates of an alternating map `ψ : V × V → W = ℤ^β`. Over a point of
`X` the variety has, at neat level, as fibre a torus torsor over an abelian variety; its
`𝔾ₘ`-torsors are differences `ℒ ⊗ (ε_k^* ℒ)⁻¹` of pull-backs of the theta line bundle `ℒ`, up to
sign and isogeny. This shape lets theta functions at `v` and at the `ε_k v` embed the fibre
(`Lib.MixedDomain.Theta.Coord`), and other data are embedded in such ones
(`Lib.GradedDatum.Embedding`). For `ε_k = 1`, or `V = 0`, we have `ψ_k = 0` and a factor `𝔾ₘ`; so
`𝔢 = 0`, `V = 0`, `W = ℤ²` is `𝔾ₘ²`. On `V = Λ ⊕ Λ` the map `ε (x, y) = (x + y, 0)` gives
`ψ = -E(x, y') - E(y, x')`, the class of the Poincaré bundle on `A × A` up to sign.

The action `ρ` and the bracket `ψ` are extended to any commutative ring (`rep`, `pairing`). For each
`y ∈ X` the operator `-2 ρ(y)` is the complex structure of the torus of a period matrix `τ y`, which
is part of the datum. So the Hodge form `2 E(v, ρ(y) v')` is positive definite
(`posDef_fibreHodgeForm`). `Lib.MixedDomain.Basic` builds the Lie algebra and the domain of a mixed
datum from these.

Reference: Gao, Towards the André–Oort conjecture for mixed Shimura varieties, 2017, Def. 2.1, §2.2;
after Pink, Arithmetical compactification of mixed Shimura varieties, 1990, ch. 2.
-/

open Matrix

noncomputable section

/-- The entries of the standard symplectic matrix are at most `1`, so at most `σ s`. -/
theorem GrowthScale.natAbs_J_le (σ : GrowthScale) (s : ℕ) {ι : Type} [DecidableEq ι] (i j : ι ⊕ ι) :
    (J ι ℤ i j).natAbs ≤ σ s := by
  cases i <;> cases j <;> simp [J, Matrix.one_apply, apply_ite (Int.natAbs · ≤ σ s), σ.one_le]

/-- A *polarised mixed datum* is a mixed Shimura datum in integral coordinates: a hermitian datum
`𝔢` of rank `n` and a symplectic representation `ρ` of it on `V = ℤ^α ⊕ ℤ^α`, polarised by the
standard symplectic form, with one endomorphism `ε_k` for each coordinate `k` of `W = ℤ^β`. For
example, `𝔰𝔭_2g` with its standard representation gives the universal abelian variety if `W = 0`,
and its punctured theta line bundle if `W = ℤ` and `ε = 0`. -/
structure PolarizedMixedDatum (n : ℕ) (α β : outParam Type) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] where
  /-- The part of weight zero: the Lie algebra `𝔢` with its hermitian symmetric domain. -/
  pure : HermitianDatum n
  /-- The action of the basis vectors of `𝔢` on `V`. -/
  ρ : Fin n → Matrix (α ⊕ α) (α ⊕ α) ℤ
  /-- The endomorphism of `V` of each kind: a coordinate of `W`, or the base kind `none`. -/
  ε : Option β → Matrix (α ⊕ α) (α ⊕ α) ℤ
  /-- The period matrix of the abelian fibre over `y`. Only its values on the pure domain matter. -/
  τ : (Fin n → ℝ) → SiegelSpace α
  /-- `ρ` is a representation: it maps brackets of basis vectors to commutators. -/
  ρ_bracket : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, pure.c i k j • ρ k
  /-- The polarisation is invariant under `𝔢`. -/
  ρ_mem_sp : ∀ i, ρ i ∈ LieAlgebra.Symplectic.sp α ℤ
  /-- The endomorphism of the base kind is the identity. -/
  ε_none : ε none = 1
  /-- The entries of the endomorphisms are `0`, `1` or `-1`. -/
  natAbs_ε_le : ∀ o i j, (ε o i j).natAbs ≤ 1
  /-- The endomorphisms commute with `𝔢`, so they are complex linear on every fibre. -/
  commute_ε : ∀ i o, Commute (ρ i) (ε o)
  /-- At a point `y` of the pure domain, `-2 ρ(y)` is the complex structure of the torus of
  `τ y`. -/
  complexStructure_τ {y} : y ∈ pure.domain →
    (τ y).complexStructure = (-2 : ℝ) • ∑ i, y i • (ρ i).map (Int.cast : ℤ → ℝ)

attribute [class] PolarizedMixedDatum

namespace PolarizedMixedDatum

/-- A mixed datum `M` supplies its pure part `M.pure` to instance search, so that `Fin n → R` gets
the Lie bracket of `𝔢_R`. The finiteness instances on `α` and `β` are read off the type of `M`. -/
@[reducible] instance {n : ℕ} {α β : Type} {_ : Fintype α} {_ : DecidableEq α} {_ : Fintype β}
    {_ : DecidableEq β} [M : PolarizedMixedDatum n α β] : HermitianDatum n := M.pure

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (M : PolarizedMixedDatum n α β)

/-! ### The action and the bracket over a ring -/

/-- The matrix `ρ(x)` by which `x ∈ 𝔢_R` acts on `V_R`, for any commutative ring `R`. -/
def rep (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (α ⊕ α) (α ⊕ α) R :=
  Fintype.linearCombination R fun i => (M.ρ i).map (↑)

/-- The Gram matrix of the coordinate `k` of the bracket: the polarisation minus its pull-back under
`ε_k`. -/
def ψ (k : β) : Matrix (α ⊕ α) (α ⊕ α) ℤ := (M.ε k)ᵀ * J α ℤ * M.ε k - J α ℤ

theorem complexStructure_eq {y} (hy : y ∈ M.pure.domain) :
    (M.τ y).complexStructure = (-2 : ℝ) • M.rep ℝ y :=
  M.complexStructure_τ hy

theorem transpose_ρ_mul_J (i) : (M.ρ i)ᵀ * J α ℤ = -(J α ℤ * M.ρ i) :=
  (Siegel.mem_sp_iff.1 (M.ρ_mem_sp i)).trans (mul_neg ..)

theorem transpose_ρ_mul_ψ (i k) : (M.ρ i)ᵀ * M.ψ k = -(M.ψ k * M.ρ i) := by
  -- `ρ i` is skew for `J`, and it commutes with `ε_k`.
  have swap : (M.ρ i)ᵀ * (M.ε k)ᵀ = (M.ε k)ᵀ * (M.ρ i)ᵀ := by
    simp only [← transpose_mul, (M.commute_ε i k).eq]
  rw [ψ, mul_sub, ← mul_assoc, ← mul_assoc, swap, mul_assoc (M.ε k)ᵀ, transpose_ρ_mul_J]
  -- It remains to move `ρ i` past `ε_k` in `ε_kᵀ J ρ_i ε_k`.
  simp [sub_mul, mul_assoc, (M.commute_ε i k).eq, neg_add_eq_sub]

/-- The invariant alternating map `ψ : V_R × V_R → W_R`, for any commutative ring `R`. It is the Lie
bracket of the unipotent radical `V ⊕ W`, not the polarisation. -/
def pairing (R : Type) [CommRing R] : (α ⊕ α → R) →ₗ[R] (α ⊕ α → R) →ₗ[R] β → R :=
  .mk₂ R (fun v v' k => v ⬝ᵥ (M.ψ k).map (↑) *ᵥ v') (by simp [funext_iff]) (by simp [funext_iff])
    (by simp [funext_iff, mulVec_add]) (by simp [funext_iff, mulVec_smul])

section Ring

variable {R S : Type} [CommRing R] [CommRing S] (x x' : Fin n → R) (v v' : α ⊕ α → R)

theorem rep_apply : M.rep R x = ∑ i, x i • (M.ρ i).map (↑) := rfl

theorem pairing_apply (k : β) : M.pairing R v v' k = v ⬝ᵥ (M.ψ k).map (↑) *ᵥ v' := rfl

/-- The coordinate `k` of the bracket is `E (v, v') - E (ε_k v, ε_k v')`, for the polarisation
`E`. -/
theorem pairing_eq_sub (k : β) : M.pairing R v v' k =
    bilinForm (-J _ ℤ) v v' -
      bilinForm (-J _ ℤ) ((M.ε k).map (↑) *ᵥ v) ((M.ε k).map (↑) *ᵥ v') := by
  simp [pairing_apply, ← bilinForm_apply, ψ, bilinForm_transpose_mul_mul, neg_add_eq_sub]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- The action `ρ` maps brackets to commutators. -/
theorem rep_lie_eq_commutator :
    M.rep R ⁅x, x'⁆ = M.rep R x * M.rep R x' - M.rep R x' * M.rep R x := by
  refine M.pure.map_lie_of_single (fun i j ↦ ?_) x x'
  simpa only [rep, Fintype.linearCombination_apply_single, one_smul, map_sub, map_mul, map_sum,
    map_zsmul] using! congrArg (Int.castRingHom R).mapMatrix (M.ρ_bracket i j)

/-- The action `ρ` commutes with change of coefficients. -/
theorem map_rep (f : R →+* S) : (M.rep R x).map f = M.rep S (f ∘ x) := by
  ext k l
  simp [rep_apply, Matrix.sum_apply]

/-- Over any ring, `ρ(x)` is skew for every integral bilinear form that is invariant under the basis
of `𝔢`. -/
theorem transpose_rep_mul_of_invariant {E : Matrix (α ⊕ α) (α ⊕ α) ℤ}
    (invariant : ∀ i, (M.ρ i)ᵀ * E = -(E * M.ρ i)) :
    (M.rep R x)ᵀ * E.map ((↑) : ℤ → R) = -(E.map ((↑) : ℤ → R) * M.rep R x) := by
  have on_basis (i : Fin n) : ((M.ρ i).map ((↑) : ℤ → R))ᵀ * E.map (↑) =
      -(E.map (↑) * (M.ρ i).map (↑)) := by
    have image := congrArg (Int.castRingHom R).mapMatrix (invariant i)
    rwa [map_neg, map_mul, map_mul] at image
  simp [rep_apply, transpose_sum, Finset.sum_mul, Finset.mul_sum, on_basis]

/-- Over any ring, `ρ(x)` commutes with every integer matrix that commutes with the basis of `𝔢`. -/
theorem commute_rep {a : Matrix (α ⊕ α) (α ⊕ α) ℤ} (commute : ∀ i, Commute (M.ρ i) a) :
    Commute (M.rep R x) (a.map (↑)) :=
  .sum_left .univ _ _ fun i _ => ((commute i).map (Int.castRingHom R).mapMatrix).smul_left (x i)

/-- `ρ(x)` is skew for the polarisation. -/
theorem transpose_rep_mul_J : (M.rep R x)ᵀ * J α R = -(J α R * M.rep R x) := by
  simpa only [map_intCast_J] using M.transpose_rep_mul_of_invariant x M.transpose_ρ_mul_J

/-- The bracket `ψ` commutes with change of coefficients. -/
theorem comp_pairing (f : R →+* S) : f ∘ M.pairing R v v' = M.pairing S (f ∘ v) (f ∘ v') := by
  ext k
  simp [pairing_apply, dotProduct, mulVec]

theorem intCast_comp_pairing (R : Type) [CommRing R] (z z' : α ⊕ α → ℤ) :
    (↑) ∘ M.pairing ℤ z z' = M.pairing R ((↑) ∘ z) ((↑) ∘ z') :=
  M.comp_pairing z z' (Int.castRingHom R)

@[simp] theorem pairing_self : M.pairing R v v = 0 := by
  ext k
  simp [pairing_eq_sub, ↓bilinForm_neg_J, dotProduct_comm]

theorem pairing_swap : M.pairing R v' v = -M.pairing R v v' :=
  (LinearMap.IsAlt.neg (B := M.pairing R) M.pairing_self v v').symm

/-- `ρ(x)` is skew for the bracket `ψ`. -/
theorem pairing_rep_mulVec :
    M.pairing R (M.rep R x *ᵥ v) v' = -M.pairing R v (M.rep R x *ᵥ v') := by
  ext k
  have skew := M.transpose_rep_mul_of_invariant x (M.transpose_ρ_mul_ψ · k)
  rw [pairing_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, skew]
  simp [pairing_apply, neg_mulVec]

/-- The form `ψ (v, ρ x v')` is symmetric. -/
theorem pairing_rep_mulVec_comm :
    M.pairing R v (M.rep R x *ᵥ v') = M.pairing R v' (M.rep R x *ᵥ v) := by
  rw [M.pairing_swap (M.rep R x *ᵥ v'), pairing_rep_mulVec, neg_neg]

/-- A similitude of the polarisation that commutes with the `ε_k` is a similitude of the bracket. -/
theorem pairing_mulVec_of_commute {g : Matrix (α ⊕ α) (α ⊕ α) R} {c : R}
    (similitude : gᵀ * J α R * g = c • J α R)
    (commute : ∀ o, Commute g ((M.ε o).map (↑))) :
    M.pairing R (g *ᵥ v) (g *ᵥ v') = c • M.pairing R v v' := by
  -- Both terms of `E (v, v') - E (ε_k v, ε_k v')` are multiplied by `c`.
  ext k
  have swap (v) : (M.ε k).map (↑) *ᵥ g *ᵥ v = g *ᵥ (M.ε k).map (↑) *ᵥ v := by simp [(commute k).eq]
  have scale (u u') : bilinForm (-J α ℤ) (g *ᵥ u) (g *ᵥ u') = c • bilinForm (-J α ℤ) u u' := by
    simp only [↓map_neg, LinearMap.neg_apply, bilinForm_apply, map_intCast_J, similitude,
      ← dotProduct_transpose_mul_mul_mulVec _ g, smul_mulVec, dotProduct_smul, smul_neg]
  simp only [pairing_eq_sub, swap, scale, Pi.smul_apply, smul_sub]

end Ring

variable {M}

theorem ofReal_comp_rep_mulVec (x : Fin n → ℝ) (v : α ⊕ α → ℝ) :
    Complex.ofReal ∘ (M.rep ℝ x *ᵥ v) = M.rep ℂ (Complex.ofReal ∘ x) *ᵥ Complex.ofReal ∘ v :=
  (ofReal_comp_mulVec ..).trans (congrArg (· *ᵥ _) (M.map_rep x Complex.ofRealHom))

theorem ofReal_comp_pairing (v v' : α ⊕ α → ℝ) :
    Complex.ofReal ∘ M.pairing ℝ v v' = M.pairing ℂ (Complex.ofReal ∘ v) (Complex.ofReal ∘ v') :=
  M.comp_pairing v v' Complex.ofRealHom

/-! ### The Hodge form -/

/-- For `y` in the pure domain `ρ(y)² = -1/4`, so that `-2 ρ(y)` is a complex structure on `V_ℝ`. -/
theorem rep_mul_self_of_mem_domain {y : Fin n → ℝ} (hy : y ∈ M.pure.domain) :
    M.rep ℝ y * M.rep ℝ y = (-1 / 4 : ℝ) • 1 := by
  have square := (M.τ y).isRiemannForm_neg_J.mul_self
  rw [M.complexStructure_eq hy, smul_mul_smul] at square
  linear_combination (norm := module) (4⁻¹ : ℝ) • square

variable (M) in
/-- The Gram matrix of the form `2 E(v, ρ(y) v')` on `V_ℝ`, where `E` is the polarisation. It is
linear in `y ∈ 𝔢_ℝ`; for `y` in the pure domain it is the positive definite Hodge form of the
abelian fibre over `y`. -/
def fibreHodgeForm (y : Fin n → ℝ) : Matrix (α ⊕ α) (α ⊕ α) ℝ := (2 : ℝ) • -J α ℝ * M.rep ℝ y

variable {y : Fin n → ℝ}

/-- On the pure domain the Hodge form of `V` is the polarisation form of the period matrix. -/
theorem fibreHodgeForm_eq (hy : y ∈ M.pure.domain) :
    M.fibreHodgeForm y = (M.τ y).polarizationForm := by
  simp [SiegelSpace.polarizationForm, M.complexStructure_eq hy, fibreHodgeForm]

/-- **The Hodge form of `V` is positive definite** at every point of the pure domain. -/
theorem posDef_fibreHodgeForm (hy : y ∈ M.pure.domain) : (M.fibreHodgeForm y).PosDef :=
  fibreHodgeForm_eq hy ▸ (M.τ y).posDef_polarizationForm

end PolarizedMixedDatum

