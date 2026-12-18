import Lib.Elimination.Tactic
import Lib.LinearAlgebra.Small.EntryBound
import Lib.LinearAlgebra.PositiveForm.Comparable
import Lib.Hermitian.BoundedDomain.Cayley

/-!
# Polynomial bounds for Hodge norms and automorphisms

This file compares the Hodge norm `|v|_y` at a point `y` of a hermitian symmetric domain with the
sup norm `‖v‖` on its Lie algebra `𝔤 = ℝⁿ`. Here `|v|²_y = -B(v, θ_y v)`, with `B` the Killing form
and `θ_y` the Cartan involution. Constants are terms `σ s` of a rapidly increasing sequence, a
scale, with `σ s ^ σ.dim s ≤ σ (s + 1)` for a second sequence `σ.dim`. The Lie algebra has level `s`
if `n ≤ σ.dim s` and its structure constants are at most `σ s`.

A basis of `ℤⁿ` is short at `y` if in it the Hodge form agrees with the standard form up to a given
factor (`IsShortBasis`). For the standard basis this factor is `(1 + ‖y‖)²` times a constant that
depends only on the level (`isShortBasis_one`), because the Hodge form `-B θ_y` and its inverse
`-θ_y B⁻¹` are quadratic in `y`. This gives bounds, polynomial in the norms of the points, for the
ratio of two Hodge norms (`hodgeNormsComparable_mul_one_add_norm`), for the entries of an
automorphism (`IsRealAut.abs_apply_le`) and for the Harish-Chandra coordinate
(`norm_harishChandraCoord_le`). The effective estimates on the bounded domain start from these.
-/

open Matrix Complex Filter

/-! ### Entries of `ad` and of the Killing form -/

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {σ : GrowthScale} {s : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- The rank and the structure constants of a Lie lattice have a common bound. -/
theorem exists_sizeLE (L : LieLattice n) : ∃ g, L.SizeLE g :=
  have ⟨b, le⟩ := Finite.exists_le fun ((i, j, k) : Fin n × Fin n × Fin n) ↦ (L.c i j k).natAbs
  ⟨max n b, le_max_left .., fun i j k ↦ le_max_of_le_right (le (i, j, k))⟩

/-- For every scale `σ` and all large `s`, the rank and the structure constants of a given Lie
lattice are at most `σ.dim s` in absolute value. -/
theorem eventually_sizeLE (L : LieLattice n) (σ : GrowthScale) :
    ∀ᶠ s in atTop, L.SizeLE (σ.dim s) :=
  have ⟨g, size⟩ := L.exists_sizeLE
  (eventually_ge_atTop g).mono fun _ le ↦ size.mono (GrowthScale.le_dim_of_le_add_two (by omega))

/-- The Lie lattice has level `s` in the scale `σ`: its structure constants are at most `σ s` in
absolute value, and its rank is at most `σ.dim s`. -/
structure SizeIn (L : LieLattice n) (σ : GrowthScale) (s : ℕ) : Prop extends L.SizeLE (σ s) where
  /-- The rank is at most `σ.dim s`. -/
  rank_le : n ≤ σ.dim s

theorem SizeIn.mono {t : ℕ} (size : L.SizeIn σ s) (le : s ≤ t) : L.SizeIn σ t :=
  ⟨size.toSizeLE.mono (σ.mono le), σ.le_dim_of_level_le size.rank_le le⟩

theorem SizeLE.sizeIn (size : L.SizeLE (σ.dim s)) : L.SizeIn σ s :=
  ⟨size.mono (σ.dim_le_size s), size.dim_le⟩

/-- If `σ t ≤ σ.dim (t + 1)` for all `t`, a bound `σ s` for the rank and the structure constants
gives the level `s + 1`. -/
theorem SizeLE.sizeIn_succ (size : L.SizeLE (σ s)) (hσ : σ.Absorbs id) : L.SizeIn σ (s + 1) :=
  (size.mono (hσ.le_dim_succ_of_le_size le_rfl)).sizeIn

variable (size : L.SizeLE (σ s))
include size

/-- If the rank and the structure constants are at most `σ s`, then the entries of the Killing form
are at most `σ (s + 3)` in absolute value. -/
theorem SizeLE.natAbs_killing_le (i j : Fin n) : (L.killing ℤ i j).natAbs ≤ σ (s + 3) := by
  have dim_le := size.dim_le
  calc _ = (∑ k : Fin n × Fin n, L.c i k.1 k.2 * L.c j k.2 k.1).natAbs := by
        simp [killing, trace, Matrix.mul_apply, Fintype.sum_prod_type]
    _ ≤ σ (s + 3) := by small [size.natAbs_le]

/-- If the rank and the structure constants are at most `σ s`, then the entries of the Killing form,
read in `ℝ`, are at most `σ (s + 3)` in absolute value. -/
theorem SizeLE.abs_killing_le (i j : Fin n) : |L.killing ℝ i j| ≤ σ (s + 3) :=
  Int.natAbs_le_iff_abs_cast_le.1 (size.natAbs_killing_le i j)

open scoped Matrix.Norms.Operator in
/-- If the rank and the structure constants are at most `σ s`, then the operator norm of `ad Z` for
the sup norm is at most `σ (s + 2) ‖Z‖`. -/
theorem SizeLE.norm_ad_le_growthScale (Z : Fin n → 𝕜) : ‖L.ad 𝕜 Z‖ ≤ σ (s + 2) * ‖Z‖ := by
  have dim_le := size.dim_le
  have constant_le (k i j : Fin n) : ‖(L.c k i j : 𝕜)‖ ≤ σ s := by
    rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal]
    exact Int.natAbs_le_iff_abs_cast_le.1 (size.natAbs_le k i j)
  have basis_le (k) : ‖(L.c k).map (Int.cast : ℤ → 𝕜)‖ ≤ Fintype.card (Fin n) * σ s :=
    linfty_opNorm_le_card_mul (by positivity) (constant_le k)
  grw [ad_eq_sum, norm_sum_smul_le_card_mul basis_le]
  gcongr
  small

omit size

/-- If `n ≤ σ.dim s` and the structure constants are at most `σ s`, then the entries of the inverse
of the Killing form are at most `σ (s + 6)` in absolute value. -/
theorem SizeIn.abs_inv_killing_le (size : L.SizeIn σ s) (i j : Fin n) :
    |(L.killing ℝ)⁻¹ i j| ≤ σ (s + 6) := by
  -- The Killing form is an integer matrix, so Cramer's rule bounds the inverse.
  rw [← L.map_killing (Int.castRingHom ℝ)]
  exact (abs_inv_apply_le_growthScale (by small [size.rank_le]) size.natAbs_killing_le i j).trans
    (by small)

open scoped Matrix.Norms.Operator in
/-- **The Hodge norm bounds trace forms.** Let `n ≤ σ.dim s`, and let `σ s` bound the structure
constants, the dimension of the real representation `ρ` and its matrix entries at the basis vectors.
Then `-tr (ρ x ρ (θ_y x)) ≤ σ (s + 10) |x|²_y` at each period point `y`. In use `-ρ (θ_y x)` is the
adjoint of `ρ x`, and the left side is the squared Hilbert–Schmidt norm of `ρ x`. -/
theorem SizeIn.trace_map_mul_le (size : L.SizeIn σ s) {y} (hy : y ∈ L.periodPoints)
    {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ}
    (lie : ∀ x z, ρ ⁅x, z⁆ = ρ x * ρ z - ρ z * ρ x) (card : Fintype.card κ ≤ σ s)
    (entry_le : ∀ i a b, |ρ (Pi.single i 1) a b| ≤ σ s) (x) :
    (ρ x * -ρ (L.cartanInvolution y *ᵥ x)).trace ≤ σ (s + 10) * L.hodgeNormSq y x := by
  -- With the trace form `T` and `C = B⁻¹ T`, the left side is `Q(x, C x)` for the Hodge form `Q`.
  have hL := isKilling_of_mem_periodPoints hy
  let T := traceForm ρ
  let C := (L.killing ℝ)⁻¹ * T
  have invariant := transpose_ad_mul_traceForm lie y
  have gram : L.hodgeForm y * C = -(T * L.cartanInvolution y) := by
    have := (hL.isUnit_killing ℝ).invertible
    rw [hodgeForm_eq_transpose_mul, neg_mul, mul_assoc, mul_inv_cancel_left_of_invertible,
      transpose_cartanInvolution_mul invariant]
  -- This form is symmetric, so `C` is self-adjoint. Its eigenvalues are at most its norm.
  have symm : (L.hodgeForm y * C).IsSymm :=
    gram ▸ (isSymm_mul_cartanInvolution (isSymm_traceForm ρ) invariant).neg
  have adjoint : Cᵀ * L.hodgeForm y = L.hodgeForm y * C := by
    simpa only [IsSymm, transpose_mul _ C, (L.isSymm_hodgeForm y).eq] using symm
  have T_le (i j) : |T i j| ≤ σ (s + 6) := show |∑ a, ∑ b, ρ _ a b * ρ _ b a| ≤ _ by small
  have C_le (i j) : |C i j| ≤ σ (s + 9) := show |∑ k, _ * T k j| ≤ _ by
    small [size.dim_le, size.abs_inv_killing_le]
  have eigenvalue_le (a) (ha : a ∈ spectrum ℝ C) : a ≤ σ (s + 10) := by
    grw [le_of_abs_le (spectrum.norm_le_norm_mul_of_mem ha), linfty_opNorm_one_le, mul_one,
      linfty_opNorm_le_card_mul (by positivity) C_le]
    small [size.rank_le]
  simpa [gram, T, neg_mulVec, ← dotProduct_traceForm_mulVec] using!
    hy.2.form_le_of_spectrum_le adjoint eigenvalue_le x

end LieLattice

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {x y : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ}
  {σ : GrowthScale} {s : ℕ}

/-- The real dimension of the domain is at most the dimension `n` of the Lie algebra. -/
theorem two_mul_dim_le (D : HermitianDatum n) : 2 * D.dim ≤ n :=
  (Nat.mul_div_le _ 2).trans (rank_le_width _)

/-- The complex dimension of the domain is at most the dimension `n` of the Lie algebra. -/
theorem dim_le_rank : D.dim ≤ n := by linarith [D.two_mul_dim_le]

/-! ### Short bases -/

variable {P : GL (Fin n) ℤ} {X X' κ : ℝ}

variable (D) in
/-- The columns of `P` form a short basis of `ℤⁿ` at the point `y`, with factor `X`: in this basis
the Hodge form at `y` and the standard form are each at most `X` times the other. For `X = 1` this
is an orthonormal basis. -/
structure IsShortBasis (P : GL (Fin n) ℤ) (y : Fin n → ℝ) (X : ℝ) : Prop where
  mem : y ∈ D.domain
  /-- The Gram matrix of the Hodge form in the basis `P` agrees with the identity up to `X`. -/
  isComparable : IsComparable X ((D.hodgeForm y).gramCols P.1) 1

/-- The squared Hodge norm of `P v` is the value at `v` of the Gram matrix of the columns of `P`. -/
theorem hodgeNormSq_act_eq_gramCols (v : Fin n → ℝ) :
    D.hodgeNormSq y (P • v) = v ⬝ᵥ (D.hodgeForm y).gramCols P.1 *ᵥ v := by
  rw [int_smul_def]
  exact (dotProduct_transpose_mul_mul_mulVec ..).symm

namespace IsShortBasis

variable (hP : D.IsShortBasis P y X)
include hP

theorem mono (le : X ≤ X') : D.IsShortBasis P y X' := ⟨hP.mem, hP.isComparable.mono le⟩

/-- If `P` is short at `y` and `γ` is an integral automorphism, then `γ P` is short at `γ y`, with
the same factor. -/
theorem mul (γ : D.aut) : D.IsShortBasis (γ * P) (γ • y) X :=
  ⟨act_mem_domain γ hP.mem, by
    simpa only [Units.val_mul, gramCols_mul, transpose_mul_hodgeForm_act_mul] using hP.isComparable⟩

/-- If one basis is short at `x` and at `y`, with factors `X'` and `X`, then the Hodge norms at `x`
and `y` agree up to any `κ ≥ 1` with `X' X ≤ κ²`. -/
theorem hodgeNormsComparable (hx : D.IsShortBasis P x X') (one_le : 1 ≤ κ) (le : X' * X ≤ κ ^ 2) :
    D.HodgeNormsComparable κ x y := by
  refine ⟨hx.mem, hP.mem, one_le, fun v => ?_⟩
  rw [← smul_inv_smul P (v), hodgeNormSq_act_eq_gramCols, hodgeNormSq_act_eq_gramCols]
  exact (((hx.isComparable.trans hP.isComparable.symm).mono le).le _).1

/-- The vectors of a short basis with factor `X` have squared Hodge norm at most `X`. -/
theorem hodgeNormSq_col_le (j : Fin n) : D.hodgeNormSq y ((↑) ∘ P.1.col j) ≤ X := by
  simpa [gramCols_apply] using! (hP.isComparable.le (Pi.single j 1)).1

/-- A vector with coordinates `v` in a short basis with factor `X` has squared Hodge norm at most
`X n ‖v‖²`. -/
theorem hodgeNormSq_act_le (v : Fin n → ℝ) : D.hodgeNormSq y (P • v) ≤ X * n * ‖v‖ ^ 2 := by
  grw [hodgeNormSq_act_eq_gramCols, (hP.isComparable.le v).1, one_mulVec,
    dotProduct_self_le_card_mul_norm_sq, Fintype.card_fin, mul_assoc]
  exact hP.isComparable.nonneg

/-- If `|w|²_y ≤ X'` and `X X' ≤ κ²`, then the coordinates of `w` in a basis that is short at `y`
with factor `X` are at most `κ` in absolute value. -/
theorem norm_act_inv_le {w} (hw : D.hodgeNormSq y w ≤ X') (hκ : 0 ≤ κ) (le : X * X' ≤ κ ^ 2) :
    ‖P⁻¹ • w‖ ≤ κ := by
  refine le_of_sq_le_sq ?_ hκ
  set v := P⁻¹ • w
  have sq_le : v ⬝ᵥ v ≤ X * D.hodgeNormSq y (P • v) := by
    simpa [hodgeNormSq_act_eq_gramCols] using (hP.isComparable.le v).2
  grw [pi_norm_sq_le_dotProduct, sq_le, smul_inv_smul, hw, le]
  exact hP.isComparable.nonneg

end IsShortBasis

/-- If the standard basis is short at `y` with factor `X`, then the Hodge form at `y` and the
standard form agree up to `X`. -/
theorem IsShortBasis.isComparable_one (h : D.IsShortBasis 1 y X) :
    IsComparable X (D.hodgeForm y) 1 := by
  simpa [gramCols] using h.isComparable

/-! ### The standard basis -/

section SizeIn

variable (size : D.toLieLattice.SizeIn σ s)
include size

open scoped Matrix.Norms.Operator in
/-- If `n ≤ σ.dim s` and the structure constants are at most `σ s`, then the standard basis is short
at every point `y` of the domain: the Hodge form at `y` and the standard form agree up to the factor
`σ (s + 9) (1 + ‖y‖)²`. -/
theorem isShortBasis_one (hy : y ∈ D.domain) : D.IsShortBasis 1 y (σ (s + 9) * (1 + ‖y‖) ^ 2) := by
  -- The Hodge form is `-B θ` and its inverse is `-θ B⁻¹`. The involution `θ` is quadratic in `y`.
  have rank_le := size.rank_le
  set X := σ (s + 7) * (σ (s + 4) * (1 + ‖y‖) ^ 2) with hX
  have involution : ‖D.cartanInvolution y‖ ≤ σ (s + 4) * (1 + ‖y‖) ^ 2 := calc
    _ ≤ 1 + 2 * σ (s + 2) ^ 2 * ‖y‖ ^ 2 := by
        grw [LieLattice.cartanInvolution, norm_add_le, linfty_opNorm_one_le, norm_smul,
          norm_pow_le' _ two_pos, size.norm_ad_le_growthScale, mul_pow, mul_assoc, Real.norm_two]
    _ ≤ _ := by
        grw [show (2 * σ (s + 2) ^ 2 : ℝ) ≤ σ (s + 4) by small]
        nlinarith [norm_nonneg y, σ.one_le_cast (s + 4)]
  have killing : ‖D.killing ℝ‖ ≤ σ (s + 7) :=
    (linfty_opNorm_le_card_mul (by positivity) size.abs_killing_le).trans (by small)
  have inverse : ‖(D.killing ℝ)⁻¹‖ ≤ σ (s + 7) :=
    (linfty_opNorm_le_card_mul (by positivity) size.abs_inv_killing_le).trans (by small)
  have le : ‖D.hodgeForm y‖ ≤ X := by
    grw [LieLattice.hodgeForm, norm_neg, norm_mul_le, killing, involution]
  have inv_le : ‖(D.hodgeForm y)⁻¹‖ ≤ X := by
    grw [D.inv_hodgeForm_eq (mem_periodPoints hy), norm_neg, norm_mul_le, inverse,
      involution, mul_comm]
  have entry_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ ≤ X) (i) : A i i ≤ X :=
    le_of_abs_le ((norm_apply_le_linfty_opNorm A i i).trans hA)
  have trace_le : Fintype.card (Fin n) * X ≤ σ (s + 9) * (1 + ‖y‖) ^ 2 := by
    simp only [hX, ← mul_assoc]
    gcongr
    small
  refine ⟨hy, ?_⟩
  simpa [gramCols] using (posDef_hodgeForm hy).isComparable_one_of_diag_le_of_inv_diag_le
    (entry_le le) (entry_le inv_le) trace_le (by bound [σ.one_le_cast (s + 9)])

/-- If `n ≤ σ.dim s` and the structure constants are at most `σ s`, then the standard basis is short
with factor `σ (s + 10)` at the points of the domain of sup norm at most `σ s`. -/
theorem isShortBasis_one_of_mem_domainNormLE (hy : y ∈ D.domainNormLE (σ s)) :
    D.IsShortBasis 1 y (σ (s + 10)) :=
  (isShortBasis_one size hy.1).mono (by small [hy.2])

/-! ### Distances, automorphisms and coordinates -/

/-- If `n ≤ σ.dim s` and the structure constants are at most `σ s`, then a bound
`|v|²_y ≤ n κ²` for the Hodge norm gives the bound `‖v‖ ≤ σ (s + 9) (1 + ‖y‖) κ`. -/
theorem norm_le_of_hodgeNormSq_le (hy : y ∈ D.domain) {v : Fin n → ℝ} (hκ : 0 ≤ κ)
    (le : D.hodgeNormSq y v ≤ n * κ ^ 2) : ‖v‖ ≤ σ (s + 9) * (1 + ‖y‖) * κ := by
  have product : σ (s + 9) * (1 + ‖y‖) ^ 2 * (n * κ ^ 2) ≤ (σ (s + 9) * (1 + ‖y‖) * κ) ^ 2 := by
    grw [show (n : ℝ) ≤ σ (s + 9) by small [size.rank_le]]
    exact le_of_eq (by ring)
  simpa using (isShortBasis_one size hy).norm_act_inv_le le (by positivity) product

/-- If `n ≤ σ.dim s` and the structure constants are at most `σ s`, then the Hodge norms at any two
points `x`, `y` of the domain agree up to the factor `σ (s + 9) (1 + ‖x‖) (1 + ‖y‖)`. -/
theorem hodgeNormsComparable_mul_one_add_norm (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    D.HodgeNormsComparable (σ (s + 9) * (1 + ‖x‖) * (1 + ‖y‖)) x y :=
  (isShortBasis_one size hy).hodgeNormsComparable (isShortBasis_one size hx)
    (by bound [σ.one_le_cast (s + 9)]) (le_of_eq (by ring))

/-- If `n ≤ σ.dim s` and the structure constants are at most `σ s`, then points `x`, `y` whose Hodge
norms agree up to `κ` satisfy `‖y‖ ≤ σ (s + 9) (1 + ‖x‖) κ`. -/
theorem HodgeNormsComparable.norm_right_le_mul_one_add_norm_left
    (h : D.HodgeNormsComparable κ x y) : ‖y‖ ≤ σ (s + 9) * (1 + ‖x‖) * κ := by
  apply norm_le_of_hodgeNormSq_le size h.mem h.pos.le
  grw [h.le, hodgeNormSq_self_le_rank h.mem_right, mul_comm]

/-- If `n ≤ σ.dim s` and the structure constants are at most `σ s`, then the entries of an
automorphism `g` of the domain are at most `σ (s + 9) (1 + ‖y‖) (1 + ‖g y‖)` in absolute value, for
any point `y` of the domain. -/
theorem IsRealAut.abs_apply_le (hg : D.IsRealAut g) (hy : y ∈ D.domain) (i j : Fin n) :
    |g i j| ≤ σ (s + 9) * ((1 + ‖y‖) * (1 + ‖g *ᵥ y‖)) := by
  -- The map `g` is an isometry from the Hodge norm at `y` to that at `g y`.
  have short : D.hodgeNormSq (g *ᵥ y) (g *ᵥ Pi.single j 1) ≤ σ (s + 9) * (1 + ‖y‖) ^ 2 := by
    rw [hg.hodgeNormSq_mulVec]
    simpa [LieLattice.hodgeNormSq] using
      ((isShortBasis_one size hy).isComparable_one.le (Pi.single j 1)).1
  -- The standard basis is also short at `g y`, and this bounds the column `g eⱼ`.
  refine (norm_le_pi_norm (g.col j) i).trans ?_
  simpa using (isShortBasis_one size (hg.mapsTo hy)).norm_act_inv_le short (by positivity)
    (le_of_eq (by ring))

/-- On `𝔭⁻_y`, the `-i`-eigenspace of `ad y`, the coordinates are bounded by the spectral norm,
whose open unit ball is Harish-Chandra's bounded model of the domain. If `n ≤ σ.dim s` and the
structure constants are at most `σ s`, then the sup norm of `Z ∈ 𝔭⁻_y` is at most
`σ (s + 9) (1 + ‖y‖)` times its spectral norm. -/
theorem norm_le_mul_spectralNorm (hy : y ∈ D.domain) {Z} (hZ : Z ∈ D.pMinus y) :
    ‖Z‖ ≤ σ (s + 9) * (1 + ‖y‖) * D.spectralNorm y Z := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  -- Rotate the coordinate `i` onto the positive real axis. The spectral norm bounds the Hodge norm
  -- of the real part, and this bounds its sup norm.
  obtain ⟨c, hc : ‖c‖ = 1, rotate : ‖Z i‖ = c * Z i⟩ := exists_norm_eq_mul_self (Z i)
  have short : D.hodgeNormSq y (re ∘ (c • Z)) ≤ n * D.spectralNorm y Z ^ 2 := by
    simpa only [map_smul_eq_mul, hc, one_mul] using hodgeNormSq_re_le hy (Submodule.smul_mem _ c hZ)
  calc ‖Z i‖ = ‖(re ∘ (c • Z)) i‖ := by simp [← rotate]
    _ ≤ ‖re ∘ (c • Z)‖ := norm_le_pi_norm _ i
    _ ≤ _ := norm_le_of_hodgeNormSq_le size hy (apply_nonneg ..) short

/-- If `n ≤ σ.dim s` and the structure constants are at most `σ s`, then the Harish-Chandra
coordinate centred at `y` has sup norm at most `σ (s + 9) (1 + ‖y‖)` on the whole domain. -/
theorem norm_harishChandraCoord_le (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    ‖D.harishChandraCoord y x‖ ≤ σ (s + 9) * (1 + ‖y‖) := by
  grw [norm_le_mul_spectralNorm size hy (harishChandraCoord_mem_pMinus hx hy),
    spectralNorm_harishChandraCoord_lt_one hx hy, mul_one]

end SizeIn

/-- The Harish-Chandra coordinate centred at `y` is bounded on the domain. -/
theorem exists_norm_harishChandraCoord_le (hy : y ∈ D.domain) :
    ∃ C ≥ 0, ∀ x ∈ D.domain, ‖D.harishChandraCoord y x‖ ≤ C :=
  have ⟨_, size⟩ := (D.eventually_sizeLE .slowest).exists
  ⟨_, by positivity, fun _ hx => norm_harishChandraCoord_le size.sizeIn hx hy⟩

end HermitianDatum
