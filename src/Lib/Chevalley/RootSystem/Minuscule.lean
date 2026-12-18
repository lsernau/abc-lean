import Lib.Chevalley.RootSystem.Irreducible
import Lib.Lie.Root.ChevalleyGenerators

/-!
# Minuscule representations

This file constructs a representation attached to a minuscule weight, a linear form `y` on the
coweights with the values `0` and `± 1` on all coroots. Here `H` is a Chevalley lattice (a split
semisimple Lie algebra over `ℤ` with a Chevalley basis) of dimension `n` and rank `l`, and
representations are those of its complex Lie algebra `Fin n → ℂ`.

There is a representation that has `y` as a weight and all of whose weights are conjugate to `y`
under the Weyl group (`exists_minuscule_representation`). The construction takes one basis vector
for each conjugate. The Chevalley generators (`exists_basis_h_eq_coroot`) act by matrices of zeros
and ones that add or subtract a simple root (`rootMatrix`), and their relations are checked
directly. The representations are used for Deligne's list (`Lib.Chevalley.RootSystem.Deligne`).

Reference: Bourbaki, Groupes et algèbres de Lie, ch. VIII, 1975, §7.3.
-/

open Matrix

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

/-- The commutator with `diagonal d` multiplies the entry `i j` of a matrix by `d i - d j`. -/
theorem Matrix.diagonal_lie_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (d : ι → R) (M : Matrix ι ι R) (i j : ι) : ⁅diagonal d, M⁆ i j = (d i - d j) * M i j := by
  rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {y : (Fin H.rank → ℤ) →+ ℚ}

open LieAlgebra LieSubalgebra in
variable (H) in
/-- The complex Lie algebra of `H` has a system of Chevalley generators `h`, `e`, `f` (a
`LieAlgebra.Basis`) in which the elements `h`, and the columns of the Cartan matrix, are the simple
coroots. -/
theorem exists_basis_h_eq_coroot : ∃ (𝔥 : LieSubalgebra ℂ (Fin n → ℂ)) (B : Basis (Fin H.rank) 𝔥),
    (∀ b, B.A.col b = H.coroot (H.simpleRoot b)) ∧
      ∀ b, B.h b = (H.coweight ℂ (B.A.col b)) := by
  -- Take the vectors of the simple roots and their opposites. The relations hold by weights.
  let A : Matrix (Fin H.rank) (Fin H.rank) ℤ := of fun a b ↦ H.coroot (H.simpleRoot b) a
  let h (b) := (H.coweight ℂ (A.col b))
  let v (i) : Fin n → ℂ := Pi.single i 1
  let e := v ∘ H.simpleRoot
  let f := v ∘ H.oppositeRoot ∘ H.simpleRoot
  have lie_h (b i) : ⁅h b, v i⁆ = H.degree (A.col b) i • v i :=
    (coweight_lie_single _ i).trans (Int.cast_smul_eq_zsmul ..)
  have lie_h_e (a b) : ⁅h b, e a⁆ = A a b • e a := by simp [e, lie_h]
  have lie_h_f (a b) : ⁅h b, f a⁆ = -A a b • f a := by simp [f, lie_h]
  have two (a) : A a a = 2 := by simpa using! degree_coroot_self (H := H) (i := H.simpleRoot a)
  -- The difference of two simple roots has coefficients of different signs, so it is no weight.
  have lie_e_f_ne (a b) (ne : a ≠ b) : ⁅e a, f b⁆ = 0 :=
    funext fun k ↦ single_lie_single_mem ℂ _ _ k fun (eq : _ = _) ↦ by
      simpa [eq, ne, ne.symm] using H.mul_wt_nonneg k a b
  -- The coordinates of the coroots are the columns of the Cartan matrix.
  have det_ne : A.det ≠ 0 := det_cartanMatrix_ne_zero
  have columns : LinearMap.funLeft ℂ ℂ H.ω ∘ h = (A.map (↑)).col := by
    ext
    simp [h]
  have linInd : LinearIndependent ℂ h := .of_comp _ <| columns ▸
    linearIndependent_cols_of_det_ne_zero (by simpa [← Int.cast_det])
  -- The vectors generate the Lie algebra.
  let S := lieSpan ℂ _ (Set.range e ∪ Set.range f)
  have simple (a) : e a ∈ S ∧ f a ∈ S :=
    ⟨subset_lieSpan (.inl ⟨a, rfl⟩), subset_lieSpan (.inr ⟨a, rfl⟩)⟩
  have span_ef : S = ⊤ := S.toSubmodule_eq_top.1 <|
    H.isLargeCharacteristic_of_charZero.eq_top_of_simple_mem
      (fun _ hx _ hy ↦ S.lie_mem hx hy) simple
  let B : Basis (Fin H.rank) (lieSpan ℂ _ (Set.range h)) :=
    { A, h, e, f, linInd, span_ef, lie_h_e, lie_h_f, lie_e_f_ne
      cartan_eq_lieSpan := rfl
      nondegen := .of_det_ne_zero det_ne
      sl2 a := ⟨linInd.ne_zero a, single_lie_opposite ℂ _, by simp [lie_h_e, two, two_smul],
        by simp [lie_h_f, two, two_smul]⟩
      lie_h_h _ _ := lie_eq_zero_of_mem_cartan (coweight_mem_weightSpace_zero _)
        (coweight_mem_weightSpace_zero _) }
  exact ⟨_, B, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### The representation with given weights -/

section

variable {P : Type} {x : P → (Fin H.rank → ℤ) →+ ℚ} {i j : Fin n}

open Classical in
variable (H x) in
/-- The matrix whose entry `p q` is one if `x p - x q` is the root `i`, and zero otherwise. If the
`x p` are the weights of a minuscule representation, a simple root vector acts by this matrix. -/
def rootMatrix (i : Fin n) : Matrix P P ℂ :=
  of fun p q ↦ if ∀ ν, x p ν - x q ν = H.degree ν i then 1 else 0

variable [Fintype P] [DecidableEq P]

/-- The relation `[h, e] = α(h) e`, where `h` is the diagonal matrix of the weights. -/
theorem diagonal_lie_rootMatrix (ν) :
    ⁅diagonal fun p ↦ (x p ν : ℂ), H.rootMatrix x i⁆ = H.degree ν i • H.rootMatrix x i := by
  ext p q
  by_cases step : ∀ ν, x p ν - x q ν = H.degree ν i <;>
    simp [rootMatrix, diagonal_lie_apply, step, ← Rat.cast_sub, -zsmul_eq_mul]

-- The `x p` are distinct minuscule weights, and the reflections in the roots permute them.
variable (injective : Function.Injective x) (values : ∀ p, x p ∈ H.minusculeWeights)
  (reflects : ∀ i p, ∃ q, ∀ ν, x q ν = x p (H.reflection i ν))
include injective values reflects

open Classical in
/-- The product that enters the brackets. Let the distinct minuscule weights `x p` be permuted by
the reflections. For a root `α` and a weight `β` with the indices `i` and `j`, the product of their
matrices has the entry one at `p q` if `x p - x q = α + β` and `x p` is one on the coroot of `α`,
and zero otherwise. -/
theorem rootMatrix_mul_apply (root : H.wt i ≠ 0) (p q) :
    (H.rootMatrix x i * H.rootMatrix x j) p q = if x p (H.coroot i) = 1 ∧
      ∀ ν, x p ν - x q ν = H.degree ν i + H.degree ν j then 1 else 0 := by
  -- The first step lowers the value on the coroot by two, so from `1` to `-1`. It ends at the
  -- reflection `s` of `p`.
  obtain ⟨s, hs⟩ : ∃ s, ∀ ν, x s ν = x p ν - H.degree ν i * x p (H.coroot i) := by
    simpa [reflection_apply, -zsmul_eq_mul, zsmul_eq_mul (x _ _)] using reflects i p
  have step (s') : H.rootMatrix x i p s' = if s' = s ∧ x p (H.coroot i) = 1 then 1 else 0 := by
    refine if_congr ⟨fun step ↦ ?_, by simp +contextual [hs]⟩ rfl rfl
    have drop : x p (H.coroot i) - x s' (H.coroot i) = 2 := by simp [step, degree_coroot_self root]
    have one : x p (H.coroot i) = 1 := by grind [values p i, values s' i]
    exact ⟨injective (AddMonoidHom.ext fun ν ↦ by simp [hs, one, ← step]), one⟩
  calc _ = if x p (H.coroot i) = 1 then H.rootMatrix x j s q else 0 := by
        simp [Matrix.mul_apply, step, ite_and]
    _ = _ := by
        rw [rootMatrix, of_apply, ← ite_and]
        exact if_congr (and_congr_right fun one ↦ forall_congr' fun ν ↦ by grind [hs ν]) rfl rfl

/-- The relation `[e, f] = h` for a root and its opposite. -/
theorem rootMatrix_lie_opposite (root : H.wt i ≠ 0) :
    ⁅H.rootMatrix x i, H.rootMatrix x (H.oppositeRoot i)⁆ =
      diagonal fun p ↦ (x p (H.coroot i) : ℂ) := by
  -- Both products are diagonal, with the entry one where the value on the coroot is `1`, or `-1`.
  ext p q
  rw [Ring.lie_def, Matrix.sub_apply, rootMatrix_mul_apply injective values reflects root,
    rootMatrix_mul_apply injective values reflects (by simpa)]
  obtain rfl | ne := eq_or_ne p q
  · obtain eq | eq | (eq : _ = _) := values p i <;> norm_num [coroot_oppositeRoot, eq]
  · simp [ne, sub_eq_zero, ← DFunLike.ext_iff, injective.ne ne]

/-- The relation `[e, f] = 0` for a simple root and the opposite of another. -/
theorem rootMatrix_lie_opposite_of_ne (a b) (ne : a ≠ b) :
    ⁅H.rootMatrix x (H.simpleRoot a), H.rootMatrix x (H.oppositeRoot (H.simpleRoot b))⁆ = 0 := by
  -- If the angle of two roots is not obtuse, their sum lowers the value on each coroot by at least
  -- two. So the product does not depend on the order.
  classical
  have product (i j) (root : H.wt i ≠ 0) (nonneg : 0 ≤ H.degree (H.coroot i) j) (p q) :
      (H.rootMatrix x i * H.rootMatrix x j) p q =
        if ∀ ν, x p ν - x q ν = H.degree ν i + H.degree ν j then 1 else 0 := by
    rw [rootMatrix_mul_apply injective values reflects root]
    refine if_congr (and_iff_right_of_imp fun step ↦ ?_) rfl rfl
    have drop : 2 ≤ x p (H.coroot i) - x q (H.coroot i) := by simpa [step, degree_coroot_self root]
    grind [values p i, values q i]
  -- The angle between simple roots is not acute, so `product` applies in both orders.
  have obtuse : H.coroot (H.simpleRoot a) b ≤ 0 := coroot_simpleRoot_nonpos ne
  have obtuse' : H.coroot (H.simpleRoot b) a ≤ 0 := coroot_simpleRoot_nonpos ne.symm
  ext p q
  simp [Ring.lie_def, product, coroot_oppositeRoot, obtuse, obtuse', add_comm]

/-- Let the `x p` be finitely many distinct minuscule weights, permuted by the reflections in the
roots. Then there is a complex representation with a basis of weight vectors whose weights are
exactly the `x p`. -/
theorem exists_lieHom_coweight_eq_diagonal : ∃ ρ : (Fin n → ℂ) →ₗ⁅ℂ⁆ Matrix P P ℂ,
    ∀ ν, ρ (H.coweight ℂ ν) = diagonal fun p ↦ (x p ν : ℂ) := by
  -- The Chevalley generators go to matrices that satisfy the same relations.
  obtain ⟨_, B, col_eq, h_eq⟩ := H.exists_basis_h_eq_coroot
  let η (ν) : Matrix P P ℂ := diagonal fun p ↦ x p ν
  let h (a) := η (H.coroot (H.simpleRoot a))
  let e (a) := H.rootMatrix x (H.simpleRoot a)
  let f (a) := H.rootMatrix x (H.oppositeRoot (H.simpleRoot a))
  have lie_e_f (a) : ⁅e a, f a⁆ = h a := rootMatrix_lie_opposite injective values reflects (by simp)
  have lie_h_e (a b) : ⁅h b, e a⁆ = B.A a b • e a := by
    simp [h, e, η, diagonal_lie_rootMatrix, ← col_eq]
  have lie_h_f (a b) : ⁅h b, f a⁆ = -B.A a b • f a := by
    simp [h, f, η, diagonal_lie_rootMatrix, ← col_eq]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : _ →ₗ⁅ℂ⁆ _, ∀ a, ρ (B.h a) = h a ∧ _ :=
    B.exists_lieHom_of_chevalley_relations h e f lie_e_f
      (rootMatrix_lie_opposite_of_ne injective values reflects) lie_h_e lie_h_f
  -- The defect `δ` of the formula is additive. It vanishes on the simple coroots, and a multiple of
  -- `ν` is a combination of them.
  let δ : (Fin H.rank → ℤ) →+ Matrix P P ℂ :=
    .mk' (fun ν ↦ ρ (H.coweight ℂ ν) - η ν) <| by
      simp [η, ← diagonal_add, add_sub_add_comm]
  have simple (i) : δ (B.Aᵀ i) = 0 :=
    sub_eq_zero.2 (by simpa [h_eq, h, ← col_eq] using! (hρ i).1)
  refine ⟨ρ, fun ν ↦ sub_eq_zero.1 ((smul_eq_zero_iff_right B.nondegen.det_ne_zero).1 ?_)⟩
  calc B.A.det • δ ν = δ (B.A *ᵥ cramer B.A ν) := by rw [mulVec_cramer, map_zsmul]
    _ = 0 := by simp [mulVec_eq_sum, simple, -zsmul_eq_mul]

end

/-- **Minuscule representations.** For a minuscule weight `y` there is a finite-dimensional complex
representation with a basis of weight vectors whose weights `x p` include `y` and are all minuscule
and conjugate to `y` under the Weyl group. -/
theorem exists_minuscule_representation (hy : y ∈ H.minusculeWeights) :
    ∃ (m : ℕ) (x : Fin m → (Fin H.rank → ℤ) →+ ℚ) (ρ : (Fin n → ℂ) →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ),
      y ∈ Set.range x ∧
        (∀ p, x p ∈ H.minusculeWeights ∧ ∃ w : H.weylGroup, ∀ ν, x p ν = y (w ν)) ∧
        ∀ ν, ρ (H.coweight ℂ ν) = diagonal fun p ↦ (x p ν : ℂ) := by
  -- List the distinct conjugates as `x p = y ∘ w p`. The reflections permute them.
  let conjugate (w : H.weylGroup) : (Fin H.rank → ℤ) →+ ℚ := .mk' (fun ν ↦ y (w ν)) (by simp)
  obtain ⟨m, x, range_eq⟩ := (Set.finite_range conjugate).fin_embedding
  have listed (w) : ∃ p, x p = conjugate w := range_eq.ge ⟨w, rfl⟩
  have is_conjugate (p) : ∃ w, conjugate w = x p := range_eq.le ⟨p, rfl⟩
  choose w hw using is_conjugate
  have x_eq (p ν) : x p ν = y (w p ν) := congr($(hw p) ν).symm
  have x_mem (p) : x p ∈ H.minusculeWeights := fun i ↦ by
    simpa only [x_eq, coroot_smul] using! hy (w p • i)
  have reflects (i p) : ∃ q, ∀ ν, x q ν = x p (H.reflection i ν) :=
    (listed (w p * H.reflection i)).imp fun q eq ν ↦ by simp [eq, conjugate, x_eq p]
  obtain ⟨ρ, hρ⟩ := exists_lieHom_coweight_eq_diagonal x.injective x_mem reflects
  exact ⟨m, x, ρ, listed 1, fun p ↦ ⟨x_mem p, w p, x_eq p⟩, hρ⟩

end ChevalleyLattice
