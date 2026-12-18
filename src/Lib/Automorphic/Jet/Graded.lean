import Lib.Automorphic.Jet.Grading
import Lib.Hermitian.SymmetricSpace.HodgeFrame
import Lib.LinearAlgebra.Rank.Basic
import Lib.Chevalley.Hodge.Faithful

/-!
# A basis of jets graded by order

This file finds, among derivatives of gradients of coordinates on a hermitian symmetric domain, a
basis of the Lie algebra that is adapted to the Hodge filtration. Here `D` is a Lie algebra `𝔤` on
`ℤⁿ` with its domain, `𝔤'` is the sum of the noncompact factors of `𝔤_ℂ`, and `t` are meromorphic
functions that are local coordinates at a point `y`. The *gradient* `ξ_i` of `t_i` is the
`𝔤'`-valued function dual to `dt_i` under the Killing form, and the *jets* are the `ξ_i`, `∂_k ξ_i`
and `∂_k H` with `H = 2 ∑ ∂_i ξ_i`, of *orders* `0`, `1`, `2`. A Chevalley lattice is graded
in *degrees* `-1`, `0`, `1` by a minuscule cocharacter `μ`; a *Hodge frame* `E` at `y` is a
homomorphism from `𝔤_ℂ` to its complex span, bijective on `𝔤'`, that takes the Hodge cocharacter
`-i y` to `μ`. The main result, `exists_isGradedByOrder`, gives jets that are a basis of `𝔤'` at
`y`, one of order at most `d + 1` for each basis vector of degree `d`. The `ξ_i` have degree `1` and
the `-∂_k H` are dual to them, so the `ξ_i` determine the part of degree `-1` of a vector, and the
`∂_k H` a vector of degree `1`. What is orthogonal to the `ξ_i`, `∂_k ξ_i` brackets into degrees `0`
and `1`, so has degree `1` (`apply_eq_zero_of_orthogonal_jets`). Conversely a jet of order `r` is
orthogonal to the degrees at least `r` (`vecMul_killing_apply_eq_zero`), so the products with such a
basis form a triangular matrix. `DeRhamPrime.Defs` asks for such jets on integral charts, and
`Display.DeRhamBundle` uses them as coordinates on the flat bundle with fibre `𝔤'`.
-/

open Matrix

noncomputable section

namespace HermitianDatum

open HermitianDatum.Meromorphic RiemannDomain.Meromorphic

variable {n m : ℕ} {D : HermitianDatum n} {c : D.Chart} {t : Fin D.dim → D.Meromorphic}
  {H : MinusculeChevalleyLattice m D.dim} {y : D.domain} {E : Matrix (Fin m) (Fin n) ℂ}
  {S : Matrix (Fin n) (Fin m) ℂ}

variable (H) in
/-- A family `β` of indices of jets, numbered like the basis of `H`, is *graded by order* if it has
the gradients at the basis vectors of degree `-1`, and jets of order at most `d + 1` at those of
degree `d`. With this numbering the degrees describe the Hodge filtration in coordinates given by
Killing products with the jets. For the upper half plane, with the gradient `ξ` of a coordinate,
such a family is `ξ`, `ξ'`, `2 ξ''` in degrees `-1`, `0`, `1`. -/
structure _root_.MinusculeChevalleyLattice.IsGradedByOrder (β : Fin m → JetIndex (Fin D.dim)) :
    Prop where
  /-- The jet at the `i`-th basis vector of degree `-1` is the `i`-th gradient. -/
  tangentRoot : ∀ i, β (H.tangentRoot i) = .inl i
  /-- The order of the `j`-th jet is at most one more than the degree of the `j`-th basis vector. -/
  order_le : ∀ j, ((β j).order : ℤ) ≤ 1 + H.degree H.μ j

/-- Let `β` be graded by order. A matrix keeps the Hodge filtration if its row `a` vanishes in the
degrees from the order of `β a` on, as the Killing products with the jet `β a` do. -/
theorem _root_.MinusculeChevalleyLattice.IsGradedByOrder.mem_triangularMod
    {β : Fin m → JetIndex (Fin D.dim)}
    (graded : H.IsGradedByOrder β) {A : Type} [CommRing A] {g : GL (Fin m) A}
    (zero : ∀ a j, (β a).order ≤ H.degree H.μ j → g.1 a j = 0) : g ∈ H.triangularMod H.μ ⊥ :=
  fun a j lt ↦ zero a j ((graded.order_le a).trans (by omega))

/-- A vector of degree `1` has nonzero coordinates only at the basis vectors of degree `1`. -/
theorem _root_.MinusculeChevalleyLattice.degree_eq_one {x a} (one : ⁅H.coweight ℂ H.μ, x⁆ = x)
    (ne : x a ≠ 0) :
    H.degree H.μ a = 1 := by
  simpa [H.coweight_lie_apply, ne] using congrFun one a

/-- A vector with parts only in degrees above `-d` is Killing-orthogonal to the basis vectors of
degree `d`. -/
theorem _root_.MinusculeChevalleyLattice.vecMul_killing_apply_eq_zero {x j}
    (pos : ∀ a, x a ≠ 0 → 0 < H.degree H.μ a + H.degree H.μ j) : (x ᵥ* H.killing ℂ) j = 0 :=
  Finset.sum_eq_zero (s := .univ) fun a _ ↦
    mul_eq_zero_of_ne_zero_imp_eq_zero fun ne ↦ H.killing_eq_zero_of_pos (pos a ne)

-- The Killing form of the split Lie algebra `H ⊗ ℂ`.
local notation "B(" x ", " z ")" => x ⬝ᵥ H.killing ℂ *ᵥ z

/-- The Killing product with a vector `z` of degree `1` involves only the coordinates of degree
`-1`. -/
theorem _root_.MinusculeChevalleyLattice.killing_eq_of_degree_one {z}
    (one : ⁅H.coweight ℂ H.μ, z⁆ = z) (x) :
    B(z, x) = (z ᵥ* H.killing ℂ) ∘ H.tangentRoot ⬝ᵥ x ∘ H.tangentRoot := by
  rw [dotProduct_mulVec, dotProduct, ← H.sum_tangentRoot fun j nonneg ↦ mul_eq_zero_of_left
    (H.vecMul_killing_apply_eq_zero fun a ne ↦ by linarith [H.degree_eq_one one ne]) _]
  rfl

-- The value at `y` of the jet `γ`, carried to `H ⊗ ℂ` by the Hodge frame `E`.
local notation "𝐮 " γ:max => E *ᵥ fun b ↦ value (c.gradientJet t γ b) y

namespace Chart.IsCoordAt

variable (ht : c.IsCoordAt t y) (hE : D.IsHodgeProjection H (hodgeCocharacter y.1) E S)
include ht hE

/-- **Gradients have degree one** in the Hodge frame `E`, as they lie in `𝔭⁺_y`. -/
theorem coweight_lie_jet (i) : ⁅H.coweight ℂ H.μ, 𝐮 (.inl i)⁆ = 𝐮 (.inl i) := by
  have mem : (fun b ↦ (c.gradientJet t (.inl i) b).value y) ∈ D.pPlus y :=
    ht.col_gradient_mem_pPlus i
  rw [← hE.mulVec_eq, ← hE.isHom.mulVec_lie, mem_pPlus.1 mem]

/-- Take the values of the jets at `y` and carry them to the split Lie algebra by the Hodge frame
`E`. The gradient `ξ_i` of the `i`-th coordinate has the Killing product `-1` with the `i`-th jet of
order two, and is orthogonal to all other jets. -/
theorem killing_gradient_jet (i γ) :
    B(𝐮 (.inl i), 𝐮 γ) = if γ = .inr (i, none) then -1 else 0 :=
  calc _ = H.killingProducts (E * (c.jetMatrix t id).map (·.value y)) none (.inl i) γ :=
        dotProduct_mulVec ..
    _ = ((c.gradient t).col i ⬝ᵥ D.killing _ *ᵥ c.gradientJet t γ).value y := by
      rw [← ht.map_value_killingProducts hE]
      exact congrArg (value · y) (mul_mul_apply ..)
    _ = (algebraMap ℂ D.Meromorphic (if γ = .inr (i, none) then -1 else 0)).value y := by
      simp [gradient_dotProduct_gradientJet ht.isUnitIn_det.ne_zero, apply_ite (algebraMap ℂ _)]
    _ = _ := value_algebraMap _

/-- **Expansion of the part of degree `-1` in dual bases.** Let `ξ_k` be the gradients of the
coordinates and `∂_k H` the jets of order two, evaluated at `y` and carried to `H ⊗ ℂ` by `E`; they
are written `𝐮 (.inl k)` and `𝐮 (.inr (k, none))`. With `B` the Killing form, each vector `x` has
the same coordinates as `-∑ B(ξ_k, x) ∂_k H` at the basis vectors of degree `-1` (`tangentRoot`). -/
theorem comp_tangentRoot_eq_sum (x) :
    x ∘ H.tangentRoot = -∑ k, B(𝐮 (.inl k), x) • 𝐮 (.inr (k, none)) ∘ H.tangentRoot := by
  -- The products with the gradients are a square matrix `P` times the part of degree `-1`.
  let P := of fun i ↦ ((𝐮 (.inl i)) ᵥ* H.killing ℂ) ∘ H.tangentRoot
  have product (z i) : (P *ᵥ z ∘ H.tangentRoot) i = B(𝐮 (.inl i), z) :=
    (H.killing_eq_of_degree_one (ht.coweight_lie_jet hE i) z).symm
  -- The `-∂_k H` are dual to the gradients, so they give a right inverse of `P`, hence a left one.
  let Q := of fun k ↦ 𝐮 (.inr (k, none)) ∘ H.tangentRoot
  have inverse : P * Qᵀ = -1 := Matrix.ext fun i k ↦ (product (𝐮 (.inr (k, none))) i).trans <| by
    simp [ht.killing_gradient_jet hE, Matrix.one_apply, neg_ite, eq_comm, -mulVec_mulVec]
  calc x ∘ H.tangentRoot = -Qᵀ *ᵥ P *ᵥ x ∘ H.tangentRoot := by
        rw [mulVec_mulVec, (mul_eq_one_comm (a := P)).1 (by simp [inverse]), one_mulVec]
    _ = -∑ k, B(𝐮 (.inl k), x) • Q k := by
        simp only [neg_mulVec, mulVec_transpose, vecMul_eq_sum, product]

/-- So a vector of `H ⊗ ℂ` that is Killing-orthogonal to the gradients has no part of degree
`-1`. -/
theorem apply_tangentRoot_eq_zero {x} (zero : ∀ i, B(𝐮 (.inl i), x) = 0) :
    ∀ a, x (H.tangentRoot a) = 0 := by
  simpa [zero, funext_iff, -mulVec_mulVec] using ht.comp_tangentRoot_eq_sum hE x

/-- Take the value at `y` of a jet `γ` of order `r`, and carry it to `H ⊗ ℂ` by the homomorphism
`E`. This vector `𝐮 γ` is Killing-orthogonal to each basis vector `j` of degree at least `r`. -/
theorem vecMul_killing_apply_eq_zero {γ j} (le : JetIndex.order γ ≤ H.degree H.μ j) :
    ((𝐮 γ) ᵥ* H.killing ℂ) j = 0 := by
  -- It is enough that a basis vector `a` at which the jet has a nonzero coordinate has degree at
  -- least `1 - r`.
  refine H.vecMul_killing_apply_eq_zero fun a ne ↦ ?_
  suffices 1 ≤ H.degree H.μ a + γ.order by omega
  obtain i | ⟨k, _ | i⟩ := γ
  · -- A gradient has degree one.
    simp [H.degree_eq_one (ht.coweight_lie_jet hE i) ne]
  · -- There is no degree below `-1`.
    grind [JetIndex.order, H.degree_cases a]
  · -- The jet `∂_k ξ_i` is orthogonal to the gradients, so it has no part of degree `-1`.
    have orthogonal (l) : B(𝐮 (.inl l), 𝐮 (.inr (k, some i))) = 0 := by
      simp [ht.killing_gradient_jet hE, -mulVec_mulVec]
    have tangent : a ∉ Set.range H.tangentRoot := by
      rintro ⟨b, rfl⟩
      exact ne (ht.apply_tangentRoot_eq_zero hE orthogonal b)
    grind [JetIndex.order, H.degree_cases a, MinusculeChevalleyLattice.mem_range_tangentRoot]

/-- A vector of degree `1` of the split Lie algebra is zero if it is Killing-orthogonal to the
images under the Hodge frame `E` of the jets of order two, the derivatives of `2 ∑ ∂_i ξ_i` (indices
`.inr (k, none)`). -/
theorem eq_zero_of_degree_one_of_orthogonal {x} (one : ⁅H.coweight ℂ H.μ, x⁆ = x)
    (zero : ∀ k, B(𝐮 (.inr (k, none)), x) = 0) : x = 0 := by
  refine H.eq_of_forall_killing_eq (H.isKilling.isUnit_killing ℂ) fun z ↦ ?_
  -- The product of `x` with `z` involves only the part of degree `-1` of `z`, so `z` may be
  -- replaced by the combination of the jets of order two that has the same part.
  have expansion : B(x, z) = -∑ k, B(𝐮 (.inl k), z) * B(x, 𝐮 (.inr (k, none))) := by
    simp [H.killing_eq_of_degree_one one, ht.comp_tangentRoot_eq_sum hE z, dotProduct_sum,
      -mulVec_mulVec]
  simpa [H.killing_comm x, zero, -mulVec_mulVec] using expansion

/-- The vector field of a bracket is minus the bracket of the vector fields, read at `y`: for the
gradients `ξ_i`, the Killing form `B` and `v`, `x` in `H ⊗ ℂ`,
`B(ξ_i, [v, x]) = ∑_l (B(∂_l ξ_i, v) B(ξ_l, x) - B(ξ_l, v) B(∂_l ξ_i, x))`. So if the field of `x`
vanishes to second order at `y`, the fields of its brackets vanish there. The jets are carried to
`H` by the Hodge frame `E`. -/
theorem killing_gradient_lie (i v x) : B(𝐮 (.inl i), ⁅v, x⁆) =
    ∑ l, (B(𝐮 (.inr (l, some i)), v) * B(𝐮 (.inl l), x) -
      B(𝐮 (.inl l), v) * B(𝐮 (.inr (l, some i)), x)) := by
  obtain ⟨v, rfl⟩ := hE.surjective v
  obtain ⟨x, rfl⟩ := hE.surjective x
  -- The jets `u j` have entries in the ring of functions regular at `y`, and so have their products
  -- `p η j` with constant vectors `η ∈ 𝔤`. The formula holds in this ring.
  let R := D.riemannDomain.regularAt y
  let u (j a) : R := ⟨_, ht.gradientJet_mem_regularAt j a⟩
  let p (η j) := u j ⬝ᵥ D.killing R *ᵥ (algebraMap ℂ R ∘ η)
  have bracket : p ⁅v, x⁆ (.inl i) =
      ∑ l, (p v (.inr (l, some i)) * p x (.inl l) - p v (.inl l) * p x (.inr (l, some i))) := by
    apply FaithfulSMul.algebraMap_injective R D.Meromorphic
    simp only [p, map_sum, map_sub, map_mul, D.map_dotProduct_killing_mulVec, D.comp_lie]
    exact col_gradient_dotProduct_lie ht.isUnitIn_det.ne_zero ..
  -- The frame `E` keeps the products with jets, so they are the values of the `p η j`.
  let ev : R →+* ℂ := (evalAt y).toRingHom
  have values (η j) : B(𝐮 j, E *ᵥ η) = ev (p η j) := by
    have constant : ev ∘ algebraMap ℂ R ∘ η = η := funext fun _ ↦ value_algebraMap _
    simpa only [p, D.map_dotProduct_killing_mulVec, constant, ← mulVec_mulVec] using!
      congr(($(ht.transpose_mul_killing_mul hE id) *ᵥ η) j)
  simp only [← hE.isHom.mulVec_lie, values, bracket, map_sum, map_sub, map_mul]

variable (noncompact : H.compactPart ℂ H.μ = ⊥)
include noncompact

/-- **The jets of order at most `d + 1` determine the part of degree `d`.** Let `j` be a basis
vector of `H` of degree `d ≠ -1`, so not a `tangentRoot`. Let a vector `x` of `H ⊗ ℂ` be
Killing-orthogonal to the images under the Hodge frame `E` of the jets of order at most `d + 1` at
`y`. Then the coordinate `j` of `x` is zero. For `d = -1` see `apply_tangentRoot_eq_zero`. -/
theorem apply_eq_zero_of_orthogonal_jets {x : Fin m → ℂ} {j} (hj : j ∉ Set.range H.tangentRoot)
    (zero : ∀ γ : JetIndex _, γ.order ≤ 1 + H.degree H.μ j → B(𝐮 γ, x) = 0) : x j = 0 := by
  -- The field of `x` vanishes to second order at `y`, so the fields of its brackets vanish there.
  -- Hence the brackets have no part of degree `-1`, and `x` has degree one.
  have nonneg : 0 ≤ H.degree H.μ j := by
    grind [H.degree_cases j, MinusculeChevalleyLattice.mem_range_tangentRoot]
  have brackets (v i) : B(𝐮 (.inl i), ⁅x, v⁆) = 0 := by
    simp [ht.killing_gradient_lie hE, zero (.inl _) (add_nonneg zero_le_one nonneg),
      zero (.inr (_, some i)) (le_add_of_nonneg_right nonneg)]
  have one : ⁅H.coweight ℂ H.μ, x⁆ = x :=
    H.coweight_lie_eq_self noncompact fun v ↦ ht.apply_tangentRoot_eq_zero hE (brackets v)
  -- If `x j ≠ 0`, then `d = 1`, and `x` is orthogonal to the jets of order two as well.
  by_contra ne
  have degree : H.degree H.μ j = 1 := H.degree_eq_one one ne
  obtain rfl : x = 0 :=
    ht.eq_zero_of_degree_one_of_orthogonal hE one fun k ↦ zero _ (by simp [degree])
  exact ne rfl

/-- Let the `t_i` be local coordinates at `y` and `E` a Hodge frame there. Choose a jet `β j` for
each basis vector `j` of `H`. This can be done so that the order of `β j` is at most one more than
the degree of `j` (`IsGradedByOrder`) and the images under `E` give a basis of the linear forms
on `H ⊗ ℂ`. -/
theorem exists_isGradedByOrder_isUnit :
    ∃ β, H.IsGradedByOrder β ∧ IsUnit (of fun j ↦ (𝐮 (β j)) ᵥ* H.killing ℂ) := by
  -- Let `M` list the forms of the gradients in degree `-1`, and the coordinates in the other
  -- degrees.
  let A := of fun γ ↦ (𝐮 γ) ᵥ* H.killing ℂ
  obtain ⟨M, tangent, other⟩ : ∃ M : Matrix (Fin m) (Fin m) ℂ,
      (∀ a, M (H.tangentRoot a) = A (.inl a)) ∧
        ∀ j ∉ Set.range H.tangentRoot, M j = Pi.single j 1 :=
    ⟨_, H.tangentRoot.injective.extend_apply _ _, Function.extend_apply' _ _⟩
  -- These forms have no common zero, as the gradients determine the part of degree `-1`.
  have det_ne : M.det ≠ 0 := exists_mulVec_eq_zero_iff.not.1 fun ⟨x, ne, zero⟩ ↦ ne <| by
    ext j
    obtain ⟨a, rfl⟩ | hj := em (j ∈ Set.range H.tangentRoot)
    · refine ht.apply_tangentRoot_eq_zero hE (fun i ↦ (dotProduct_mulVec ..).trans ?_) a
      simpa only [mulVec, tangent] using! congrFun zero (H.tangentRoot i)
    · simpa [mulVec, other j hj] using congrFun zero j
  -- The `j`-th of them is determined by the jets that are allowed at `j`.
  let allowed (j) :=
    {γ : JetIndex _ | (∀ a, H.tangentRoot a = j → γ = .inl a) ∧ γ.order ≤ 1 + H.degree H.μ j}
  have determined (j x) (zero : ∀ γ ∈ allowed j, A γ ⬝ᵥ x = 0) : M j ⬝ᵥ x = 0 := by
    obtain ⟨a, rfl⟩ | hj := em (j ∈ Set.range H.tangentRoot)
    · exact tangent a ▸ zero _ (by simp [allowed])
    · simpa [other j hj] using ht.apply_eq_zero_of_orthogonal_jets hE noncompact hj fun γ le ↦
        (dotProduct_mulVec ..).trans (zero γ ⟨fun a eq ↦ (hj ⟨a, eq⟩).elim, le⟩)
  obtain ⟨β, mem, minor⟩ := exists_forall_mem_det_ne_zero det_ne determined
  exact ⟨β, ⟨fun a ↦ (mem _).1 a rfl, fun j ↦ (mem j).2⟩, (isUnit_iff_isUnit_det _).2 minor.isUnit⟩

/-- **Existence of a basis of jets graded by order.** Let the `t_i` be local coordinates at `y`, and
let there be a Hodge frame at `y` with values in `H ⊗ ℂ`. Then there is a family `β` of jets that is
graded by order (`MinusculeChevalleyLattice.IsGradedByOrder`) and whose Gram matrix for the Killing
form has a determinant that does not vanish at `y`; so it is a basis of `𝔤'` near `y`. -/
theorem exists_isGradedByOrder : ∃ β, H.IsGradedByOrder β ∧
    (D.killingProducts (c.jetMatrix t β) none).det.value y ≠ 0 := by
  -- The Gram matrix at `y` is `Uᵀ K U`, where `Uᵀ K` is the invertible matrix of the forms.
  refine (ht.exists_isGradedByOrder_isUnit hE noncompact).imp fun β ↦ .imp_right fun unit ↦ ?_
  let U := E * (c.jetMatrix t β).map (·.value y)
  have forms : IsUnit (Uᵀ * H.killing ℂ) := unit
  have regular := D.killingProducts_mem_subring (A := (D.riemannDomain.regularAt y).toSubring)
    (U := c.jetMatrix t β) (fun i _ ↦ ht.gradientJet_mem_regularAt _ i) none
  suffices IsUnit (Uᵀ * H.killing ℂ * U) by
    rwa [(isAlgHomOn_value y).map_det regular, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
      ht.map_value_killingProducts hE]
  exact forms.mul ((isUnit_transpose U).1 (isUnit_of_mul_isUnit_left forms))

end Chart.IsCoordAt

end HermitianDatum
