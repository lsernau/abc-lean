import Lib.Automorphic.Jet.Matrices

/-!
# Gradients of meromorphic coordinates

This file attaches to meromorphic coordinates `t_i` on a hermitian symmetric domain meromorphic
functions with values in its complex Lie algebra `𝔤`. The Killing form `B` identifies the cotangent
space at `y` with `𝔭⁺_y`, the `i`-eigenspace of `ad y`. The *gradient* `ξ_i` is the vector that
corresponds to `dt_i`: `B(ξ_i, w)` is the derivative of `t_i` along the tangent vector `w`.
The *jets* of `t` are the `ξ_i` and the derivatives `∂_k ξ_i`, `∂_k H` in the `t_k`, where
`H = 2 ∑ ∂_i ξ_i`. They are equivariant, as the differentials are: an automorphism `g` takes each
jet of `t ∘ g` to the jet of `t` composed with `g` (`Chart.mul_jetMatrix_pull`). They lie in the
ideal `𝔤'` of `𝔤` that acts nontrivially on the domain. `Jet.GradientPoles`, `Jet.Grading` and
`Jet.Graded` study their poles, brackets and span.

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, III Prop 3.2, Rem 3.6.
-/

open Matrix Set
open Derivation (jacobian)

noncomputable section

/-! ### Jets of a family of vectors -/

/-- The index of a jet of vectors `ξ_i`. With `H = 2 ∑ ∂_i ξ_i`, the index `inl i` names `ξ_i`,
`inr (k, some i)` names `∂_k ξ_i` and `inr (k, none)` names `∂_k H`. -/
abbrev JetIndex (σ : Type) := σ ⊕ σ × Option σ

namespace JetIndex

variable {σ V W : Type} [Fintype σ] [AddCommMonoid V] [AddCommMonoid W] {d : σ → V → V} {ξ : σ → V}

/-- The number of derivatives in a jet: `0` for `ξ_i`, `1` for `∂_k ξ_i` and `2` for `∂_k H`. -/
@[simp] def order : JetIndex σ → ℕ
  | .inl _ => 0
  | .inr (_, some _) => 1
  | .inr (_, none) => 2

variable (d ξ) in
/-- The list of the vectors `ξ_i`, extended at the index `none` by `H = 2 ∑ ∂_i ξ_i`, for operators
`∂_k = d k`. If the `ξ_i` are the components of a vector field, `H` is twice its divergence. -/
def withDivergence : Option σ → V := Option.elim' (2 • ∑ i, d i (ξ i)) ξ

variable (d ξ) in
/-- The jets `ξ_i`, `∂_k ξ_i` and `∂_k H`, `H = 2 ∑ ∂_i ξ_i`, of vectors `ξ_i` for operators
`∂_k = d k`. -/
@[simp] def jet : JetIndex σ → V
  | .inl i => ξ i
  | .inr (k, o) => d k (withDivergence d ξ o)

omit [Fintype σ] in
theorem order_le (j : JetIndex σ) : j.order ≤ 2 := by
  obtain _ | ⟨_, _ | _⟩ := j <;> simp

section

variable {F : Type} [FunLike F V W] [AddMonoidHomClass F V W] (f : F) {d' : σ → W → W}
  (comm : ∀ k v, f (d k v) = d' k (f v))
include comm

/-- An additive map that commutes with the operators takes `H` to `H`. -/
theorem map_withDivergence (o) : f (withDivergence d ξ o) = withDivergence d' (f ∘ ξ) o := by
  cases o <;> simp [withDivergence, comm, map_nsmul, map_sum]

/-- An additive map that commutes with the operators takes jets to jets. -/
theorem map_jet (j : JetIndex σ) : f (j.jet d ξ) = j.jet d' (f ∘ ξ) := by
  cases j <;> simp [comm, map_withDivergence f comm]

end

/-- If the vectors lie in `F 0` and the operators take `F r` to `F (r + 1)`, then a jet of order `r`
lies in `F r`. -/
theorem jet_mem {S : Type} [SetLike S V] [AddSubmonoidClass S V] (F : ℕ → S) (mem : ∀ i, ξ i ∈ F 0)
    (step : ∀ k r, ∀ v ∈ F r, d k v ∈ F (r + 1)) (j : JetIndex σ) : j.jet d ξ ∈ F j.order := by
  obtain i | ⟨k, _ | i⟩ := j
  · exact mem i
  · exact step k 1 _ (nsmul_mem (sum_mem fun i _ ↦ step i 0 _ (mem i)) 2)
  · exact step k 0 _ (mem i)

end JetIndex

namespace HermitianDatum

open HermitianDatum.Meromorphic

variable {n : ℕ} {D : HermitianDatum n}

/-- The Killing form. -/
local notation "B(" x ", " y ")" => x ⬝ᵥ LieLattice.killing (toLieLattice D) (Meromorphic D) *ᵥ y

variable (D) in
/-- The automorphism `x ↦ x ∘ b` of the field of meromorphic functions, for a rational automorphism
`b` of the Lie algebra that preserves the domain. -/
abbrev ratPull (b : Matrix (Fin n) (Fin n) ℚ) : D.Meromorphic ≃ₐ[ℂ] D.Meromorphic :=
  compAut D (b.map (↑))

namespace Chart

variable (c : D.Chart) (t : Fin D.dim → D.Meromorphic)

/-- The matrix whose `i`-th column is the gradient `ξ_i` of `t_i`: the vector of `𝔭⁺_y` whose
Killing products with the basis of the chart are the partial derivatives of `t_i`. -/
def gradient : Matrix (Fin n) (Fin D.dim) D.Meromorphic :=
  c.plusBasis c.coordFun * (jacobian c.del t)ᵀ

/-- The jets of the coordinates `t`, meromorphic functions with values in `𝔤`: the gradients `ξ_i`
and the derivatives `∂_k ξ_i` and `∂_k H`, where `∂_k = ∂/∂t_k` and `H = 2 ∑ ∂_i ξ_i`. -/
def gradientJet : JetIndex (Fin D.dim) → Fin n → D.Meromorphic :=
  JetIndex.jet (fun k v ↦ c.partialDerivWrt t k ∘ v) (c.gradient t).col

/-- The matrix whose `a`-th column is the jet of `t` with index `γ a`. -/
def jetMatrix {α : Type} (γ : α → JetIndex (Fin D.dim)) : Matrix (Fin n) α D.Meromorphic :=
  of fun i a => c.gradientJet t (γ a) i

/-- The matrices of the *products* of the jets `v_a` with the indices `γ a`, for the Killing form
`B`: `B(v_a, v_b)` at `inl none`, `B(v_a, [v_o, v_b])` at `inl (some o)` and `B(∂_k v_a, v_b)` at
`inr k`. For a basis they give the metric, the bracket and the flat connection. -/
def productMatrix {α : Type} (γ : α → JetIndex (Fin D.dim)) :
    Option α ⊕ Fin D.dim → Matrix α α D.Meromorphic
  | .inl o => D.killingProducts (c.jetMatrix t γ) o
  | .inr k => ((c.jetMatrix t γ).map (c.partialDerivWrt t k))ᵀ * D.killing D.Meromorphic *
      c.jetMatrix t γ

/-- The *products of jets*: the functions `B(v, v')`, `B(v, [v', v''])` and `B(∂_k v, v')` for jets
`v`, `v'`, `v''` of `t`. They are differential invariants of `t`, like the Schwarzian derivative in
one variable. -/
def jetProducts : Set D.Meromorphic := range fun p : _ × _ × _ =>
  c.productMatrix t id p.1 p.2.1 p.2.2

variable {c t} {g : Matrix (Fin n) (Fin n) ℝ} {y : D.domain} {α : Type}
  {γ : α → JetIndex (Fin D.dim)}

/-! ### Formulas for jets and gradients -/

/-- The gradients have the degree `1` for the grading of the chart. -/
theorem col_gradient_mem_tangent (i) :
    (c.gradient t).col i ∈ Cocharacter.tangent (-c.grading c.coordFun) :=
  c.plusBasis_mulVec_mem_tangent ..

/-- A linear relation between gradients holds for their jets. Let the linear map `σ` of functions
take the derivatives in `t` to those in `t'`. If the constant matrix `A` takes the gradients of `t'`
to the images under `σ` of those of `t`, it does the same for all jets. -/
theorem mul_jetMatrix_eq_map {A : Matrix (Fin n) (Fin n) ℂ} {t'}
    (σ : D.Meromorphic →ₗ[ℂ] D.Meromorphic)
    (comm : ∀ k x, σ (c.partialDerivWrt t k x) = c.partialDerivWrt t' k (σ x))
    (gradients : A.map (algebraMap ℂ D.Meromorphic) * c.gradient t' = (c.gradient t).map σ) :
    A.map (algebraMap ℂ D.Meromorphic) * c.jetMatrix t' γ = (c.jetMatrix t γ).map σ :=
  let A' := A.map (algebraMap ℂ D.Meromorphic)
  let d (k) (v : Fin n → D.Meromorphic) := c.partialDerivWrt t' k ∘ v
  -- Both `A` and `σ` commute with the derivatives, so they take jets to jets.
  ext_col fun a ↦ calc A' *ᵥ c.gradientJet t' (γ a)
    _ = (γ a).jet d (A' * c.gradient t').col := (γ a).map_jet A'.mulVecLin (d := d)
      fun _ v ↦ (Derivation.comp_map_algebraMap_mulVec _ A v).symm
    _ = (γ a).jet d ((c.gradient t).map σ).col := by rw [gradients]
    _ = σ ∘ c.gradientJet t (γ a) :=
      ((γ a).map_jet (σ.compLeft (Fin n)) fun k v ↦ funext fun i ↦ comm k (v i)).symm

/-- The chain rule for gradients: those of `t'` are those of `t` times the transpose of
`(∂t'_i/∂t_j)`. -/
theorem gradient_eq_mul_transpose_jacobian (ht : (jacobian c.del t).det ≠ 0)
    (t' : Fin D.dim → D.Meromorphic) :
    c.gradient t' = c.gradient t * (jacobian (c.partialDerivWrt t) t')ᵀ := by
  rw [gradient, gradient, jacobian_del_eq_mul t' ht, transpose_mul, Matrix.mul_assoc]

theorem productMatrix_mem_jetProducts (o a b) : c.productMatrix t γ o a b ∈ c.jetProducts t :=
  ⟨(o.map (.map γ) id, γ a, γ b), by obtain (_ | _) | _ := o <;> rfl⟩

/-! ### Automorphisms -/

section

variable (hg : D.IsRealAut g)
include hg

/-- An automorphism `g` takes the gradients of `t ∘ g` to those of `t`, composed with `g`. -/
theorem mul_gradient_pull : (g.map (↑)).map (algebraMap ℂ D.Meromorphic) *
    c.gradient (compAut D g ∘ t) = (c.gradient t).map (compAut D g) := by
  -- The basis `E` of `𝔭⁺` has `g E Jᵀ = E ∘ g`, and the chain rule for `t ∘ g` supplies `Jᵀ`.
  have basis : (g.map (↑)).map (algebraMap ℂ D.Meromorphic) * c.plusBasis c.coordFun *
      ((c.autJacobian hg).map toMeromorphic)ᵀ = (c.plusBasis c.coordFun).map (compAut D g) := by
    have holomorphic := congrArg (·.map toMeromorphic) (c.mul_plusBasis_mul hg)
    simp only [Matrix.map_mul, ← map_plusBasis] at holomorphic
    rw [plusBasis_coordFun]
    exact holomorphic.trans (Matrix.ext fun _ _ ↦ (compAut_toMeromorphic hg _).symm)
  rw [gradient, jacobian_compAut hg, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, basis,
    gradient, Matrix.map_mul, transpose_map]

/-- **Jets are equivariant.** The matrix of an automorphism `g`, acting on the values in `𝔤`, takes
each jet of the pulled-back coordinates `t ∘ g` to the same jet of the coordinates `t`, composed
with `g`. -/
theorem mul_jetMatrix_pull (γ : α → JetIndex (Fin D.dim)) :
    (g.map (↑)).map (algebraMap ℂ D.Meromorphic) * c.jetMatrix (compAut D g ∘ t) γ =
      (c.jetMatrix t γ).map (compAut D g) :=
  mul_jetMatrix_eq_map (compAut D g).toLinearMap (compAut_partialDerivWrt hg) (mul_gradient_pull hg)

/-- The Killing products `B(v, v')`, `B(v, [v', v''])` and `B(∂_k v, v')` of jets `v`, `v'`, `v''`
are differential invariants: for an automorphism `g`, those of the coordinates `t ∘ g` are those of
`t`, composed with `g`. The index `o` selects the kind of product (`productMatrix`). -/
theorem productMatrix_pull (γ : α → JetIndex (Fin D.dim)) (o) :
    c.productMatrix (compAut D g ∘ t) γ o = (c.productMatrix t γ o).map (compAut D g) := by
  -- The constant automorphism `G` takes the jets `v'` of `t ∘ g`, their brackets and their
  -- derivatives to those of `t`, composed with `g`.
  let G := (g.map (↑)).map (algebraMap ℂ D.Meromorphic)
  have aut : D.IsAutomorphism G := (hg.toIsAutomorphism.map Complex.ofRealHom).map _
  let σ := (compAut D g).toRingHom
  let v (a) := c.gradientJet t (γ a)
  let v' (a) := c.gradientJet (compAut D g ∘ t) (γ a)
  have jets (a) : G *ᵥ v' a = σ ∘ v a := congr(($(mul_jetMatrix_pull hg γ)).col a)
  have bracket (a b) : G *ᵥ ⁅v' a, v' b⁆ = σ ∘ ⁅v a, v b⁆ := by
    rw [aut.isHom.mulVec_lie, jets, jets, D.comp_lie]
  have derivative (k a) : G *ᵥ (c.partialDerivWrt (compAut D g ∘ t) k ∘ v' a) =
      σ ∘ c.partialDerivWrt t k ∘ v a := by
    rw [← Derivation.comp_map_algebraMap_mulVec, jets]
    exact funext fun i ↦ (compAut_partialDerivWrt hg k _).symm
  -- As `G` keeps the Killing form, such vectors have the products composed with `g`.
  have pairing {x x' z z'} (hx : G *ᵥ x' = σ ∘ x) (hz : G *ᵥ z' = σ ∘ z) :
      B(x', z') = σ B(x, z) := by
    rw [← aut.isHom.mulVec_dotProduct_killing _ _ aut.isUnit, hx, hz,
      D.map_dotProduct_killing_mulVec]
  ext a b
  obtain (_ | o) | k := o <;>
    simp only [productMatrix, LieLattice.killingProducts, Matrix.mul_assoc]
  · exact pairing (jets a) (jets b)
  · exact pairing (jets a) (bracket o b)
  · exact pairing (derivative k a) (jets b)

/-- An automorphism that fixes the coordinates fixes the products of their jets. -/
theorem compAut_eq_of_mem_jetProducts (fixed : compAut D g ∘ t = t) {x} (hx : x ∈ c.jetProducts t) :
    compAut D g x = x := by
  obtain ⟨⟨o, j, j'⟩, rfl⟩ := hx
  have pull := productMatrix_pull (c := c) (t := t) hg id o
  rw [fixed] at pull
  exact (congrFun₂ pull j j').symm

end

/-! ### The jets lie in `𝔤'` -/

/-- **The jets lie in `𝔤'`**, the ideal of `𝔤` that acts nontrivially on the domain. Let the matrix
`π` commute with all brackets, as the projection onto `𝔤'` does, and fix the Hodge cocharacter
`-i y` of one point `y` of the domain. Then it fixes the jets of any meromorphic functions `t`. -/
theorem map_algebraMap_mul_jetMatrix {π} (central : π ∈ D.centroid ℂ)
    (fixes : π *ᵥ hodgeCocharacter y = hodgeCocharacter y.1) :
    π.map (algebraMap ℂ D.Meromorphic) * c.jetMatrix t γ = c.jetMatrix t γ := by
  -- It commutes with the inner automorphism that takes `y` to `y₀`, so fixes `-i y₀`.
  have base : π *ᵥ hodgeCocharacter D.base = hodgeCocharacter D.base := by
    obtain ⟨Z, -, eq⟩ := (mem_domain_iff_exists_innerAut y.2).1 base_mem_domain
    have commute : Commute (D.innerAut ℂ (Complex.ofReal ∘ Z)) π :=
      (D.commute_ad_of_mem_centroid central _).exp_left
    rw [eq, LieLattice.hodgeCocharacter_mulVec, D.map_innerAut, mulVec_mulVec, ← commute,
      ← mulVec_mulVec, fixes]
  -- As `π [x, a] = [π x, a]`, with a vector `x` it fixes the part of degree `-1` for `x`.
  set P := π.map (algebraMap ℂ D.Meromorphic)
  have keeps {x a} (fixed : P *ᵥ x = x) (mem : a ∈ Cocharacter.tangent x) : P *ᵥ a = a := by
    have bracket : ⁅P *ᵥ x, a⁆ = P *ᵥ ⁅x, a⁆ := by
      simp only [← D.ad_mulVec, mulVec_mulVec, P,
        D.ad_mulVec_of_mem_centroid (D.map_mem_centroid central _)]
    simpa [fixed, Cocharacter.mem_tangent_iff.1 mem, mulVec_neg] using bracket.symm
  -- So it fixes `𝔭⁻` and the grading `ν` of the chart, and then the gradients.
  have constant : P *ᵥ (algebraMap ℂ _ ∘ hodgeCocharacter D.base) =
      algebraMap ℂ _ ∘ hodgeCocharacter D.base := by rw [← RingHom.comp_mulVec, base]
  have fixed : P *ᵥ c.grading c.coordFun = c.grading c.coordFun := by
    rw [grading, mulVec_add, constant, keeps constant (c.mem_tangent_base_iff.2 ⟨_, rfl⟩)]
  have gradients : P * c.gradient t = c.gradient t :=
    ext_col fun i ↦ keeps (by rw [mulVec_neg, fixed]) (col_gradient_mem_tangent i)
  exact mul_jetMatrix_eq_map .id (fun _ _ ↦ rfl) gradients

end Chart

end HermitianDatum
