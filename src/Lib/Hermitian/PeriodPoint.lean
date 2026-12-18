import Lib.Hermitian.Automorphism.Inner

/-!
# Period points and their Cartan involutions

This file proves the basic facts on the Cartan decomposition at a point of a hermitian symmetric
domain. Let `𝔤` be a Lie algebra structure `L` on `ℤⁿ`, with Killing form `B`. For `y ∈ 𝔤_ℝ` put
`θ_y = 1 + 2 (ad y)²`. Then `y` is a *period point* if `(ad y)³ = -ad y` and the *Hodge form*
`-B(x, θ_y z)` is positive definite. In that case `θ_y` is the half-turn `exp (π ad y)`
(`innerAut_pi_smul`), so it is an automorphism of `𝔤_ℝ` with square one. Its eigenspaces are
`𝔨_y = ker (ad y)` and `𝔭_y = [y, 𝔤_ℝ]`. By the invariance of `B`, the adjoint of `ad x` for the
Hodge form is `-ad (θ_y x)` (`transpose_ad_mul_hodgeForm`). The form `B` is nondegenerate, negative
definite on `𝔨_y` and positive definite on `𝔭_y`. For `H ∈ 𝔭_y` and `x = exp (ad H) y` one has
`θ_x = exp (2 ad H) θ_y` (`cartanInvolution_innerAut_mulVec`).

The last part treats a *datum* `D`, which is `𝔤` with a base period point, and the action of
integral automorphisms on its *domain*, the connected component of that point among the period
points. The geometry of the domain (`Lib.Hermitian.SymmetricSpace`) is built on this file.

Reference: Milne, Shimura varieties and moduli, 2011, Theorems 2.1 and 2.5; Helgason, Differential
Geometry, Lie Groups, and Symmetric Spaces, 2001 edition, Chapter VIII.
-/

open Matrix

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {x y : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}

/-! ### The Cartan involution -/

theorem cartanInvolution_mulVec_eq (y v : Fin n → ℝ) :
    L.cartanInvolution y *ᵥ v = v + (2 : ℝ) • ⁅y, ⁅y, v⁆⁆ := by
  simp only [cartanInvolution, sq, add_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec, ← ad_mulVec]

/-- `θ_y` fixes the elements that commute with `y`. -/
theorem cartanInvolution_mulVec_of_lie_eq_zero (compact : ⁅y, x⁆ = 0) :
    L.cartanInvolution y *ᵥ x = x := by
  simp [cartanInvolution_mulVec_eq, compact]

theorem cartanInvolution_mulVec_self (y : Fin n → ℝ) : L.cartanInvolution y *ᵥ y = y :=
  cartanInvolution_mulVec_of_lie_eq_zero (lie_self y)

/-- `θ_y` is self-adjoint for every form for which `ad y` is skew. -/
theorem transpose_cartanInvolution_mul (skew : (L.ad ℝ y)ᵀ * β = -(β * L.ad ℝ y)) :
    (L.cartanInvolution y)ᵀ * β = β * L.cartanInvolution y := by
  simp only [cartanInvolution, two_smul, transpose_add, transpose_one, transpose_pow]
  linear_combination (norm := noncomm_ring) 2 * (L.ad ℝ y)ᵀ * skew - 2 * skew * L.ad ℝ y

/-- If `β` is a symmetric form for which `ad y` is skew, then `β(·, θ_y ·)` is symmetric. -/
theorem isSymm_mul_cartanInvolution (symm : β.IsSymm)
    (skew : (L.ad ℝ y)ᵀ * β = -(β * L.ad ℝ y)) : (β * L.cartanInvolution y).IsSymm := by
  rw [IsSymm, transpose_mul, symm.eq, transpose_cartanInvolution_mul skew]

/-- `θ_y` is an involution as soon as `(ad y)³ = -ad y`. -/
theorem cartanInvolution_mul_self_of_cube (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y) :
    L.cartanInvolution y * L.cartanInvolution y = 1 := by
  rw [cartanInvolution, two_smul]
  linear_combination (norm := noncomm_ring) 4 * L.ad ℝ y * cube

open Real NormedSpace in
open scoped Norms.Operator in
/-- If `(ad y)³ = -ad y`, then `θ_y` is the half-turn, the rotation by `π` about `y`. -/
theorem innerAut_pi_smul (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y) :
    L.innerAut ℝ (π • y) = L.cartanInvolution y := by
  -- Rodrigues' formula `R t` for the rotation by `t` solves `R' = A R`, where `A = ad y`.
  let A := L.ad ℝ y
  let R (t : ℝ) := 1 + sin t • A + (1 - cos t) • A ^ 2
  have velocity (t) : HasDerivAt R (A * R t) t :=
    ((((hasDerivAt_sin t).smul_const A).const_add 1).fun_add
      (((hasDerivAt_cos t).const_sub 1).smul_const _)).congr_deriv <| by
      simp only [R, A, mul_add, mul_one, mul_smul_comm, ← pow_succ', ← sq, cube]
      module
  -- So `exp ((π - t) A) R t` is constant. Compare `t = 0` and `t = π`.
  have constant (t) : HasDerivAt (fun t ↦ exp ((π - t) • A) * R t) 0 t :=
    (((hasDerivAt_exp_smul_const A (π - t)).comp_const_sub π t).fun_mul (velocity t)).congr_deriv
      (by noncomm_ring)
  simpa [R, A, innerAut, cartanInvolution, one_add_one_eq_two] using
    is_const_of_deriv_eq_zero (fun t ↦ (constant t).differentiableAt)
      (fun t ↦ (constant t).deriv) 0 π

/-- If `(ad y)³ = -ad y`, then **the Cartan involution** `θ_y` is an automorphism. -/
theorem isAutomorphism_cartanInvolution (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y) :
    L.IsAutomorphism (L.cartanInvolution y) :=
  innerAut_pi_smul cube ▸ isAutomorphism_innerAut _

/-- The Cartan involution of a period point has square one. -/
theorem cartanInvolution_mul_self (hy : y ∈ L.periodPoints) :
    L.cartanInvolution y * L.cartanInvolution y = 1 :=
  cartanInvolution_mul_self_of_cube hy.1

theorem cartanInvolution_mulVec_mulVec (hy : y ∈ L.periodPoints) (v : Fin n → ℝ) :
    L.cartanInvolution y *ᵥ L.cartanInvolution y *ᵥ v = v := by
  rw [mulVec_mulVec, cartanInvolution_mul_self hy, one_mulVec]

theorem cartanInvolution_mulVec_lie (hy : y ∈ L.periodPoints) (v w : Fin n → ℝ) :
    L.cartanInvolution y *ᵥ ⁅v, w⁆ =
      ⁅L.cartanInvolution y *ᵥ v, L.cartanInvolution y *ᵥ w⁆ :=
  (isAutomorphism_cartanInvolution hy.1).isHom.mulVec_lie v w

/-- Every bracket `[y, x]` lies in the tangent space `𝔭_y`, the image of `ad y`. -/
theorem lie_mem_tangent : ⁅y, x⁆ ∈ L.tangent y := ⟨x, rfl⟩

/-- For a period point `y`, the tangent space `𝔭_y` is the eigenspace of `(ad y)²` for `-1`. -/
theorem mem_tangent_iff_ad_ad_eq_neg (hy : y ∈ L.periodPoints) :
    x ∈ L.tangent y ↔ ⁅y, ⁅y, x⁆⁆ = -x := by
  refine ⟨?_, fun hx => ⟨-⁅y, x⁆, by rw [mulVecLin_apply, mulVec_neg, ad_mulVec, hx, neg_neg]⟩⟩
  rintro ⟨z, rfl⟩
  -- Apply the equation `(ad y)³ = -ad y` to `z`.
  simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, ad_mulVec, mulVecLin_apply]
    using congrArg (· *ᵥ z) hy.1

/-- The Cartan involution `θ_y` is `-1` on `𝔭_y`. -/
theorem cartanInvolution_mulVec_of_mem_tangent (hy : y ∈ L.periodPoints) (hx : x ∈ L.tangent y) :
    L.cartanInvolution y *ᵥ x = -x := by
  rw [cartanInvolution_mulVec_eq, (mem_tangent_iff_ad_ad_eq_neg hy).1 hx]
  module

/-- A matrix `g` that intertwines `ad y` and `ad x` intertwines `θ_y` and `θ_x`. For example `g` is
a homomorphism of real Lie algebras and `x = g y`. -/
theorem mul_cartanInvolution {L' : LieLattice n} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : g * L.ad ℝ y = L'.ad ℝ x * g) : g * L.cartanInvolution y = L'.cartanInvolution x * g :=
  (SemiconjBy.one_right g).add_right ((SemiconjBy.pow_right hg 2).smul_right (2 : ℝ))

/-! ### The Hodge form -/

variable (L) in
/-- The Hodge form `-B(x, θ_y z)` is also `-B(θ_y x, z)`. -/
theorem hodgeForm_eq_transpose_mul (y : Fin n → ℝ) :
    L.hodgeForm y = -((L.cartanInvolution y)ᵀ * L.killing ℝ) := by
  rw [hodgeForm, transpose_cartanInvolution_mul (L.transpose_ad_mul_killing y)]

variable (L) in
/-- The Hodge form is symmetric, whether or not `y` is a period point. -/
theorem isSymm_hodgeForm (y : Fin n → ℝ) : (L.hodgeForm y).IsSymm :=
  (isSymm_mul_cartanInvolution L.isSymm_killing (L.transpose_ad_mul_killing y)).neg

/-- The Hodge form is `-B(x, θ_y z)`. -/
theorem dotProduct_hodgeForm_mulVec (x z : Fin n → ℝ) : x ⬝ᵥ L.hodgeForm y *ᵥ z =
    -(x ⬝ᵥ L.killing ℝ *ᵥ (z + (2 : ℝ) • ⁅y, ⁅y, z⁆⁆)) := by
  rw [hodgeForm, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, cartanInvolution_mulVec_eq]

variable (L) in
/-- The square `|x|²_y = -B(x, θ_y x)` of the Hodge norm of `x` at `y`, where `B` is the Killing
form and `θ_y` the Cartan involution. It is positive definite if `y` is a period point. -/
noncomputable def hodgeNormSq (y x : Fin n → ℝ) : ℝ := x ⬝ᵥ L.hodgeForm y *ᵥ x

/-- The Hodge norm in terms of the Killing form and the Cartan involution:
`|v|²_y = -B(v, θ_y v)`. -/
theorem hodgeNormSq_eq_neg_killing_cartanInvolution (y v : Fin n → ℝ) :
    L.hodgeNormSq y v = -(v ⬝ᵥ L.killing ℝ *ᵥ L.cartanInvolution y *ᵥ v) := by
  rw [hodgeNormSq, hodgeForm, neg_mulVec, dotProduct_neg, mulVec_mulVec]

/-- If `(ad y)³ = -ad y` and `ad x` is skew for the bilinear form `β`, then the adjoint of `ad x`
for the form `-β(·, θ_y ·)` is `-ad (θ_y x)`. -/
theorem transpose_ad_mul_of_skew (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y)
    (skew : (L.ad ℝ x)ᵀ * β = -(β * L.ad ℝ x)) :
    (L.ad ℝ x)ᵀ * -(β * L.cartanInvolution y) =
      -(β * L.cartanInvolution y) * -L.ad ℝ (L.cartanInvolution y *ᵥ x) := by
  set θ := L.cartanInvolution y
  have twist : θ * L.ad ℝ (θ *ᵥ x) = L.ad ℝ x * θ := by
    rw [(isAutomorphism_cartanInvolution cube).isHom, mulVec_mulVec,
      cartanInvolution_mul_self_of_cube cube, one_mulVec]
  linear_combination (norm := noncomm_ring) -skew * θ - β * twist

/-- The trace of `ad x ∘ -ad (θ_y x)` is the square `|x|²_y` of the Hodge norm. So at a period
point the Hodge norm of `x` is the Hilbert–Schmidt norm of `ad x`. -/
theorem trace_ad_mul_neg_ad :
    (L.ad ℝ x * -L.ad ℝ (L.cartanInvolution y *ᵥ x)).trace = L.hodgeNormSq y x := by
  rw [mul_neg, trace_neg, ← L.dotProduct_killing_mulVec_eq_trace,
    hodgeNormSq_eq_neg_killing_cartanInvolution]

/-- In a Lie algebra without centre, a vector `y` with `(ad y)³ = -ad y` is a period point as soon
as `-tr (ρ x ρ (θ_y x))` is positive definite for some representation `ρ`. -/
theorem mem_periodPoints_of_trace_neg (cube : L.ad ℝ y ^ 3 = -L.ad ℝ y)
    (centre : ∀ z, L.ad ℝ z = 0 → z = 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (ρ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (lie : ∀ x z, ρ ⁅x, z⁆ = ρ x * ρ z - ρ z * ρ x)
    (neg : ∀ x ≠ 0, (ρ x * ρ (L.cartanInvolution y *ᵥ x)).trace < 0) : y ∈ L.periodPoints := by
  -- The trace form is symmetric and invariant.
  have invariant := transpose_ad_mul_traceForm lie
  have posDef : (-(traceForm ρ * L.cartanInvolution y)).PosDef := .of_dotProduct_mulVec_pos
    (isSymm_mul_cartanInvolution (isSymm_traceForm ρ) (invariant y)).neg fun x ne => by
      simpa [neg_mulVec, ← mulVec_mulVec, dotProduct_traceForm_mulVec] using neg x ne
  -- For this form `-ad (θ_y x)` is the adjoint of `ad x`.
  refine ⟨cube, .of_dotProduct_mulVec_pos (L.isSymm_hodgeForm y) fun x ne => ?_⟩
  exact (posDef.trace_mul_adjoint_pos (transpose_ad_mul_of_skew cube (invariant x))
    (mt (centre x) ne)).trans_eq
    trace_ad_mul_neg_ad

/-- An isomorphism `g` of real Lie algebras is an isometry from the Hodge form at `y` to that at
`g y`. -/
theorem IsHom.transpose_mul_hodgeForm_mul {L' : LieLattice n} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : L.IsHom L' g) (unit : IsUnit g) : gᵀ * L'.hodgeForm (g *ᵥ y) * g = L.hodgeForm y := by
  simp only [hodgeForm, ← hg.transpose_mul_killing_mul unit, mul_neg, neg_mul, mul_assoc,
    mul_cartanInvolution (hg y)]

section PeriodPoint

variable (hy : y ∈ L.periodPoints)
include hy

/-- At a period point `y`, the adjoint of `ad x` for the Hodge form is `-ad (θ_y x)`. -/
theorem transpose_ad_mul_hodgeForm (x : Fin n → ℝ) : (L.ad ℝ x)ᵀ * L.hodgeForm y =
    -(L.hodgeForm y * L.ad ℝ (L.cartanInvolution y *ᵥ x)) :=
  (transpose_ad_mul_of_skew hy.1 (L.transpose_ad_mul_killing x)).trans (mul_neg ..)

/-- For the Hodge norm at a period point, `|[x, z]|² ≤ |x|² |z|²`. -/
theorem hodgeForm_lie_le (x z : Fin n → ℝ) :
    L.hodgeNormSq y ⁅x, z⁆ ≤ L.hodgeNormSq y x * L.hodgeNormSq y z := by
  -- The Hilbert–Schmidt norm of `ad x` is the norm of `x`, and it bounds the operator norm.
  rw [← trace_ad_mul_neg_ad (x := x)]
  exact hy.2.form_mulVec_le_trace_mul hy.2.posSemidef
    (transpose_ad_mul_of_skew hy.1 (L.transpose_ad_mul_killing x)) z

/-- At a period point the Hodge form and the Killing form have the same determinant up to sign. -/
theorem abs_det_hodgeForm : |(L.hodgeForm y).det| = |((L.killing ℤ).det : ℝ)| := by
  have det_involution : |(L.cartanInvolution y).det| = 1 := by
    rw [abs_eq zero_le_one, ← mul_self_eq_one_iff, ← det_mul, cartanInvolution_mul_self hy,
      det_one]
  simp [hodgeForm, det_neg, abs_mul, det_involution, L.det_killing_eq_intCast ℝ]

/-- An isomorphism carries period points to period points. -/
theorem IsHom.mulVec_mem_periodPoints {L' : LieLattice n} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : L.IsHom L' g) (unit : IsUnit g) : g *ᵥ y ∈ L'.periodPoints := by
  have cube : L'.ad ℝ (g *ᵥ y) ^ 3 * g = -L'.ad ℝ (g *ᵥ y) * g :=
    calc _ = g * L.ad ℝ y ^ 3 := (SemiconjBy.pow_right (hg y) 3).symm
      _ = _ := by rw [hy.1, mul_neg, hg y, neg_mul]
  refine ⟨unit.mul_right_cancel cube, (IsUnit.posDef_star_left_conjugate_iff unit).mp ?_⟩
  exact (hg.transpose_mul_hodgeForm_mul unit).symm ▸ hy.2

/-! ### A Lie algebra with a period point is semisimple -/

/-- The Killing form of a Lie algebra with a period point is nondegenerate. -/
theorem isKilling_of_mem_periodPoints : L.IsKilling := fun zero =>
  hy.2.det_pos.ne' (by simpa [zero] using abs_det_hodgeForm hy)

/-- At a period point the inverse of the Gram matrix of the Hodge form is `-θ_y B⁻¹`. -/
theorem inv_hodgeForm_eq : (L.hodgeForm y)⁻¹ = -(L.cartanInvolution y * (L.killing ℝ)⁻¹) := by
  have involution : (-L.cartanInvolution y)⁻¹ = -L.cartanInvolution y :=
    inv_eq_left_inv (by simp [cartanInvolution_mul_self hy])
  rw [hodgeForm, ← mul_neg, Matrix.mul_inv_rev, involution, neg_mul]

/-! ### The Killing form on `𝔨` and `𝔭` -/

/-- The Killing form is negative definite on `𝔨_y`. -/
theorem killing_neg_of_lie_eq_zero {x : Fin n → ℝ} (hx : ⁅y, x⁆ = 0) (ne : x ≠ 0) :
    x ⬝ᵥ L.killing ℝ *ᵥ x < 0 := by
  have pos : 0 < L.hodgeNormSq y x := hy.2.dotProduct_mulVec_pos ne
  rwa [hodgeNormSq_eq_neg_killing_cartanInvolution, cartanInvolution_mulVec_of_lie_eq_zero hx,
    neg_pos] at pos

/-- The Killing form is positive definite on `𝔭_y`. -/
theorem killing_pos_of_mem_tangent {x : Fin n → ℝ} (hx : x ∈ L.tangent y) (ne : x ≠ 0) :
    0 < x ⬝ᵥ L.killing ℝ *ᵥ x := by
  have pos : 0 < L.hodgeNormSq y x := hy.2.dotProduct_mulVec_pos ne
  rwa [hodgeNormSq_eq_neg_killing_cartanInvolution, cartanInvolution_mulVec_of_mem_tangent hy hx,
    mulVec_neg, dotProduct_neg, neg_neg] at pos

/-- For any two period points `x` and `y` one has `𝔨_y ∩ 𝔭_x = 0`, as the Killing form is negative
definite on the first space and positive definite on the second. -/
theorem eq_zero_of_lie_eq_zero_of_mem_tangent {z : Fin n → ℝ} (hx : x ∈ L.periodPoints)
    (compact : ⁅y, z⁆ = 0) (noncompact : z ∈ L.tangent x) : z = 0 :=
  by_contra fun ne ↦ (killing_neg_of_lie_eq_zero hy compact ne).asymm
    (killing_pos_of_mem_tangent hx noncompact ne)

end PeriodPoint

/-- For `H` in the tangent space `𝔭_y` and `x = exp (ad H) y` one has `θ_x = exp (2 ad H) θ_y`. -/
theorem cartanInvolution_innerAut_mulVec (hy : y ∈ L.periodPoints) {H} (hH : H ∈ L.tangent y) :
    L.cartanInvolution (L.innerAut ℝ H *ᵥ y) =
      L.innerAut ℝ ((2 : ℝ) • H) * L.cartanInvolution y := by
  -- For `g = exp (ad H)` one has `θ_x = g θ_y g⁻¹` and `θ_y g⁻¹ = g θ_y`.
  set g := L.innerAut ℝ H
  calc _ = g * L.cartanInvolution y * L.innerAut ℝ (-H) := by
        rw [mul_cartanInvolution ((isAutomorphism_innerAut H).isHom y), mul_assoc,
          innerAut_mul_neg, mul_one]
    _ = g * g * L.cartanInvolution y := by
        rw [mul_assoc, (isAutomorphism_cartanInvolution hy.1).isHom.mul_innerAut,
          mulVec_neg, cartanInvolution_mulVec_of_mem_tangent hy hH, neg_neg, mul_assoc]
    _ = _ := by rw [two_smul, innerAut_add_of_commute (lie_self H)]

end LieLattice

/-! ### Points of the domain -/

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {γ : GL (Fin n) ℤ}

/-- A hermitian datum has a nondegenerate Killing form. -/
theorem isKilling (D : HermitianDatum n) : D.IsKilling :=
  LieLattice.isKilling_of_mem_periodPoints D.base_mem

/-- A point of the domain is a period point. -/
theorem mem_periodPoints (hy : y ∈ D.domain) : y ∈ D.periodPoints :=
  connectedComponentIn_subset _ _ hy

theorem base_mem_domain : D.base ∈ D.domain := mem_connectedComponentIn D.base_mem

/-- The base point, as a point of the domain. -/
abbrev basePoint (D : HermitianDatum n) : D.domain := ⟨D.base, D.base_mem_domain⟩

/-- The Hodge form at a point of the domain is positive definite. -/
theorem posDef_hodgeForm (hy : y ∈ D.domain) : (D.hodgeForm y).PosDef := (mem_periodPoints hy).2

export LieLattice (lie_mem_tangent)

/-! ### The action of integral automorphisms -/

/-- An integral automorphism of the datum preserves the bracket over every commutative ring. -/
theorem isEndomorphism_of_mem_aut (hγ : γ ∈ D.aut) (R : Type) [CommRing R] :
    D.IsEndomorphism (γ.1.map ((↑) : ℤ → R)) :=
  hγ.1.map (Int.castRingHom R)

/-- An integral automorphism of the datum maps the domain to itself. -/
theorem act_mem_domain (γ : D.aut) (hy : y ∈ D.domain) : γ • y ∈ D.domain :=
  γ.2.2.subset ⟨y, hy, rfl⟩

theorem act_mem_domain_iff (γ : D.aut) : γ • y ∈ D.domain ↔ y ∈ D.domain :=
  MulAction.mem_stabilizer_set.1 γ.2.2 y

/-- If `M` divides `M'`, the congruence subgroup of level `M'` lies in that of level `M`. -/
theorem congruenceSubgroup_anti {M M' : ℕ} (dvd : M ∣ M') :
    D.congruenceSubgroup M' ≤ D.congruenceSubgroup M :=
  MonoidHom.congruenceSubgroup_anti dvd

/-- An automorphism `γ` is an isometry from the Hodge form of `y` to that of `γ y`. -/
theorem transpose_mul_hodgeForm_act_mul (γ : D.aut) :
    (D.hodgeForm (γ • y)).gramCols γ.1.1 = D.hodgeForm y :=
  (isEndomorphism_of_mem_aut γ.2 ℝ).transpose_mul_hodgeForm_mul
    (γ.1.isUnit.map (Int.castRingHom ℝ).mapMatrix)

end HermitianDatum
