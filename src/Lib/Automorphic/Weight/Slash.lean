import Lib.Hermitian.Slice.Basic
import Lib.Hermitian.ArithmeticGroup.FreeAction
import Lib.Hermitian.BoundedDomain.Bounds
import Lib.Hermitian.BoundedDomain.Automorphy

/-!
# The slash action and functions of weight `k`

This file defines the transformation law of automorphic forms on a hermitian symmetric domain. The
datum `D` is a Lie algebra structure on `ℤⁿ` with a base point. Its domain lies in the real Lie
algebra `ℝⁿ`, and automorphisms act on it by matrices. With the canonical automorphy factor
`j(g, y)`, the slash action is `(f ∣ g)(y) = f(g y) / j(g, y) ^ k`, and `f` has weight `k` for `Γ`
if `f ∣ γ = f` on the domain for all `γ ∈ Γ` (`HasWeight`).

By the cocycle relation for `j` this is a right action (`slash_slash`). It preserves holomorphy and
polynomial growth in `‖y‖` (`slash_mem_moderateGrowth`). The Petersson norm is
`|f(y)| K(y) ^ (k / 2)`, for the canonical kernel `K` on the diagonal; that of `f ∣ g` at `y` equals
that of `f` at `g y` (`peterssonNorm_slash`). Automorphic forms and Poincaré series are built on
these notions.
-/

open Matrix Complex

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The slash operator of weight `k` of a real automorphism `g`:
`(f ∣ g)(y) = f(g y) / j(g, y) ^ k`, where `j` is the canonical automorphy factor. -/
def slash (k : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : ℂ :=
  f (g *ᵥ y) / D.automorphyFactor (g.map ofReal) y ^ k

/-- The function `f` has weight `k` for `Γ`: `f ∣ γ = f` on the domain for all `γ ∈ Γ`, that is,
`f(γ y) = j(γ, y) ^ k f(y)`. Neither holomorphy nor a growth condition is required. -/
def HasWeight (Γ : Subgroup D.aut) (k : ℕ) (f : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ γ ∈ Γ, Set.EqOn (D.slash k (D.realMatrix γ) f) f D.domain

/-- The pointwise Petersson norm `|f(y)| K(y) ^ (k / 2)` in weight `k`, where `K` is the canonical
kernel on the diagonal; its root `√K` is `kernelMetric`, equal to `1 - |z|²` on the unit disc. It is
`Γ`-invariant if `f` has weight `k` for `Γ`. For a vector of functions it is the largest norm of an
entry. -/
def peterssonNorm {E : Type} [NormedAddCommGroup E] (k : ℕ) (f : (Fin n → ℝ) → E)
    (y : Fin n → ℝ) : ℝ :=
  ‖f y‖ * D.kernelMetric y ^ k

variable {D} {Γ Λ : Subgroup D.aut} {k l : ℕ} {f f' : (Fin n → ℝ) → ℂ}
  {g g' : Matrix (Fin n) (Fin n) ℝ} {γ : D.aut} {y : Fin n → ℝ}

/-! ### The slash action -/

/-- The automorphy factor of a real automorphism has no zero on the domain. -/
theorem IsRealAut.automorphyFactor_ne_zero (hg : D.IsRealAut g) (hy : y ∈ D.domain) :
    D.automorphyFactor (g.map ofReal) y ≠ 0 :=
  (hg.isTranslate hy).automorphyFactor_ne_zero

/-- The function `f ∣ g` is the product of `j(g, ·) ^ (-k)` and `f ∘ g`. -/
theorem slash_eq_mul (k : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℂ) :
    D.slash k g f = (D.automorphyFactor (g.map ofReal))⁻¹ ^ k * f ∘ g.mulVec := by
  ext y
  simp [slash, div_eq_inv_mul]

/-- The slash by the identity does not change the values on the domain. -/
theorem slash_one (hy : y ∈ D.domain) : D.slash k 1 f y = f y := by
  simp [slash, automorphyFactor_one hy]

/-- The slash `f ∣ g` vanishes at `y` if `f` vanishes at `g y`. -/
theorem slash_eq_zero (zero : f (g *ᵥ y) = 0) : D.slash k g f y = 0 := by
  rw [slash, zero, zero_div]

/-- The slash operator respects differences. -/
theorem slash_sub : D.slash k g (f - f') y = D.slash k g f y - D.slash k g f' y := sub_div ..

/-- The slash operator is multiplicative, and the weights of the factors add up. -/
theorem slash_mul_slash (g : Matrix (Fin n) (Fin n) ℝ) :
    D.slash (k + l) g (f * f') = D.slash k g f * D.slash l g f' := by
  ext y
  simp only [slash, Pi.mul_apply, pow_add, mul_div_mul_comm]

/-- Let `F` be homogeneous of degree `j` for the weights `d_i`. The slash of `F(θ)` in weight `k j`
is the value of `F` at the slashes of the `θ_i` in the weights `k d_i`. -/
theorem slash_eval {κ : Type*} {θ : (Fin n → ℝ) → κ → ℂ} {F : MvPolynomial κ ℂ} {d j}
    (hF : F.IsWeightedHomogeneous d j) (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    D.slash (k * j) g (fun y => MvPolynomial.eval (θ y) F) y =
      MvPolynomial.eval (fun i => D.slash (k * d i) g (θ · i) y) F := by
  simp only [slash, div_eq_inv_mul, pow_mul, ← inv_pow]
  exact (hF.aeval_weightedSMul _ _).symm

/-- The slash action is a right action: `(f ∣ g) ∣ g' = f ∣ (g g')` on the domain, for a real
automorphism `g'`. -/
theorem slash_slash (hg' : D.IsRealAut g') (hy : y ∈ D.domain) :
    D.slash k g' (D.slash k g f) y = D.slash k (g * g') f y := by
  simp only [slash, hg'.automorphyFactor_mul hy, mulVec_mulVec, mul_pow, div_div]

/-- The slash by an involution is an involution. -/
theorem slash_slash_self (hg : D.IsRealAut g) (sq : g * g = 1) (hy : y ∈ D.domain) :
    D.slash k g (D.slash k g f) y = f y := by
  rw [slash_slash hg hy, sq, slash_one hy]

/-- If two functions agree on the domain, so do their slashes by a real automorphism. -/
theorem IsRealAut.eqOn_slash (hg : D.IsRealAut g) (eq : Set.EqOn f f' D.domain) :
    Set.EqOn (D.slash k g f) (D.slash k g f') D.domain := fun y hy => by
  rw [slash, slash, eq (hg.mapsTo hy)]

/-- The slash of a holomorphic function by a real automorphism is holomorphic. -/
theorem IsHolomorphic.slash (hf : D.IsHolomorphic f) (hg : D.IsRealAut g) :
    D.IsHolomorphic (D.slash k g f) := by
  rw [slash_eq_mul]
  exact (SetLike.pow_mem_graded k hg.inv_automorphyFactor_mem_growthLE).1.mul
    (hf.comp_mulVec hg.toIsMorphism)

/-- The slash by a real automorphism keeps the exponent of growth, as `j(g, y)⁻¹` is bounded. -/
theorem IsRealAut.slash_mem_growthLE {a} (hg : D.IsRealAut g) (hf : f ∈ D.growthLE a) :
    D.slash k g f ∈ D.growthLE a := by
  simpa [slash_eq_mul, -inv_pow] using!
    SetLike.mul_mem_graded (SetLike.pow_mem_graded k hg.inv_automorphyFactor_mem_growthLE)
      (hg.comp_mem_growthLE hf)

/-- The slash by a real automorphism preserves the functions of moderate growth, that is, the
holomorphic functions of polynomial growth in `‖y‖`. -/
theorem slash_mem_moderateGrowth (hf : f ∈ D.moderateGrowth) (hg : D.IsRealAut g) :
    D.slash k g f ∈ D.moderateGrowth :=
  mem_moderateGrowth_iff_exists_growthLE.2 <|
    (mem_moderateGrowth_iff_exists_growthLE.1 hf).imp fun _ => hg.slash_mem_growthLE

/-! ### Functions of weight `k` -/

/-- A sum of two functions of weight `k` has weight `k`. -/
theorem HasWeight.add (hf : D.HasWeight Γ k f) (hf' : D.HasWeight Γ k f') :
    D.HasWeight Γ k (f + f') := fun γ hγ y hy => by
  rw [Pi.add_apply, ← hf γ hγ hy, ← hf' γ hγ hy]
  exact add_div ..

/-- A product of functions of weights `k` and `l` has weight `k + l`. -/
theorem HasWeight.mul (hf : D.HasWeight Γ k f) (hf' : D.HasWeight Γ l f') :
    D.HasWeight Γ (k + l) (f * f') := fun γ hγ y hy => by
  rw [slash_mul_slash, Pi.mul_apply, hf γ hγ hy, hf' γ hγ hy, Pi.mul_apply]

/-- A constant multiple of a function of weight `k` has weight `k`. -/
theorem HasWeight.smul (hf : D.HasWeight Γ k f) (a : ℂ) : D.HasWeight Γ k (a • f) :=
  fun γ hγ _ hy => (mul_div_assoc ..).trans congr(a * $(hf γ hγ hy))

/-- For a group of automorphisms, having weight `k` depends only on the values on the domain. -/
theorem HasWeight.congr (hf : D.HasWeight Γ k f) (eq : Set.EqOn f f' D.domain) :
    D.HasWeight Γ k f' := fun γ hγ =>
  ((isRealAut_coe γ).eqOn_slash eq).symm.trans ((hf γ hγ).trans eq)

/-- A function of weight `k` satisfies `f(γ y) = j(γ, y) ^ k f(y)`. -/
theorem HasWeight.apply_act (hf : D.HasWeight Γ k f) (hγ : γ ∈ Γ)
    (hy : y ∈ D.domain) : f (γ • y) = D.automorphyFactor (γ.1.1.map (↑)) y ^ k * f y := by
  have ne := (isTranslate_act γ hy).automorphyFactor_ne_zero
  simp [← hf γ hγ hy, HermitianDatum.slash, aut_smul_def, Function.comp_def, mul_div_cancel₀, ne]

/-- If `f` has weight `k` for `Λ`, then `f ∣ g` depends, on the domain, only on the coset `Λ g`. -/
theorem HasWeight.slash_mul (hf : D.HasWeight Λ k f) (hγ : γ ∈ Λ) (hg : D.IsRealAut g)
    (hy : y ∈ D.domain) : D.slash k (D.realMatrix γ * g) f y = D.slash k g f y :=
  (slash_slash hg hy).symm.trans (hg.eqOn_slash (hf γ hγ) hy)

/-! ### The Petersson norm -/

theorem peterssonNorm_nonneg {E : Type} [NormedAddCommGroup E] {f : _ → E} :
    0 ≤ D.peterssonNorm k f y := by
  unfold peterssonNorm
  positivity

/-- At a point of the domain the Petersson norm of `f` is positive if and only if `f` is not
zero there. -/
theorem peterssonNorm_pos_iff (hy : y ∈ D.domain) : 0 < D.peterssonNorm k f y ↔ f y ≠ 0 :=
  (mul_pos_iff_of_pos_right (by positivity [kernelMetric_pos hy])).trans norm_pos_iff

/-- The Petersson norm of a holomorphic function is continuous on the domain. -/
theorem IsHolomorphic.continuousOn_peterssonNorm (hf : D.IsHolomorphic f) (k : ℕ) :
    ContinuousOn (D.peterssonNorm k f) D.domain :=
  hf.continuousOn.norm.mul (continuousOn_kernelMetric.pow k)

/-- The Petersson norm is multiplicative, and the weights of the factors add up. -/
theorem peterssonNorm_mul :
    D.peterssonNorm (k + l) (f * f') y = D.peterssonNorm k f y * D.peterssonNorm l f' y := by
  simp only [peterssonNorm, Pi.mul_apply, norm_mul]
  ring

/-- The Petersson norm of `f ^ l` in the weight `k l` is the power `l` of that of `f`. -/
theorem peterssonNorm_pow : D.peterssonNorm (k * l) (f ^ l) y = D.peterssonNorm k f y ^ l := by
  simp [peterssonNorm, mul_pow, pow_mul]

/-- The Petersson norms of `f` and `f'` differ by at most that of `f - f'`. -/
theorem abs_peterssonNorm_sub_le :
    |D.peterssonNorm k f y - D.peterssonNorm k f' y| ≤ D.peterssonNorm k (f - f') y := by
  simp only [peterssonNorm, Pi.sub_apply, ← sub_mul, abs_mul]
  grw [abs_norm_sub_norm_le, abs_of_nonneg (by positivity)]

/-- The triangle inequality for a linear combination. -/
theorem peterssonNorm_sum_smul_le {ι : Type} [Fintype ι] (c : ι → ℂ) (F : ι → _ → ℂ) :
    D.peterssonNorm k (∑ i, c i • F i) y ≤ ∑ i, ‖c i‖ * D.peterssonNorm k (F i) y := by
  grw [peterssonNorm, Finset.sum_apply, norm_sum_le]
  simp [peterssonNorm, Finset.sum_mul, mul_assoc]

/-- For a real automorphism `g`, the Petersson norm of `f ∣ g` at `y` is that of `f` at `g y`. -/
theorem peterssonNorm_slash (hg : D.IsRealAut g) (hy : y ∈ D.domain) :
    D.peterssonNorm k (D.slash k g f) y = D.peterssonNorm k f (g *ᵥ y) := by
  simp only [peterssonNorm, slash, ← hg.kernelMetric_mul_norm_automorphyFactor hy, norm_div,
    norm_pow, mul_pow]
  field_simp [norm_ne_zero_iff.2 (hg.automorphyFactor_ne_zero hy)]

/-- The Petersson norm of a function of weight `k` for `Γ` is invariant under `Γ`. -/
theorem HasWeight.peterssonNorm_act (hf : D.HasWeight Γ k f) (hγ : γ ∈ Γ)
    (hy : y ∈ D.domain) : D.peterssonNorm k f (γ • y) = D.peterssonNorm k f y :=
  calc D.peterssonNorm k f (γ • y) = D.peterssonNorm k (D.slash k (D.realMatrix γ) f) y :=
        (peterssonNorm_slash (isRealAut_coe γ) hy).symm
    _ = D.peterssonNorm k f y := by rw [peterssonNorm, hf γ hγ hy, peterssonNorm]

/-- On the domain the Petersson norm is at most the absolute value, as the kernel is at most `1`. -/
theorem peterssonNorm_le_norm (hy : y ∈ D.domain) : D.peterssonNorm k f y ≤ ‖f y‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) (kernelMetric_le_one hy))

/-- If the metric `√K` is at least `1 / C` at `y`, then `|f(y)|` is at most `C ^ k` times the
Petersson norm of `f` at `y`. -/
theorem norm_le_pow_mul_peterssonNorm {C : ℝ} (one_le : 1 ≤ C * D.kernelMetric y) :
    ‖f y‖ ≤ C ^ k * D.peterssonNorm k f y :=
  calc ‖f y‖ ≤ ‖f y‖ * (C * D.kernelMetric y) ^ k :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ one_le)
    _ = C ^ k * D.peterssonNorm k f y := by
        rw [peterssonNorm]
        ring

/-- If the Hodge norms at `y` and at the base point agree up to the factor `κ`, then `|(f ∣ g)(y)|`
is at most `κ ^ (n k)` times the Petersson norm of `f` at `g y`. -/
theorem IsRealAut.norm_slash_le {κ} (hg : D.IsRealAut g) (near : D.HodgeNormsComparable κ D.base y)
    (f) : ‖D.slash k g f y‖ ≤ κ ^ (n * k) * D.peterssonNorm k f (g *ᵥ y) := by
  rw [← peterssonNorm_slash hg near.mem_right, pow_mul]
  exact norm_le_pow_mul_peterssonNorm near.one_le_pow_mul_kernelMetric

/-- If the Petersson norm of `f` grows at most like `‖y‖ ^ a` on a part `S` of the domain, then `f`
grows at most like `‖y‖ ^ (n k + a)` there, since the metric `√K` decays at most like
`‖y‖ ^ (-n)`. -/
theorem isBigO_of_peterssonNorm_le {S a} (subset : S ⊆ D.domain) {M : ℝ}
    (bound : ∀ y ∈ S, D.peterssonNorm k f y ≤ M * (1 + ‖y‖) ^ a) :
    f =O[.principal S] fun y => (1 + ‖y‖) ^ (n * k + a) := by
  obtain ⟨C, hC, decay⟩ := D.exists_one_le_mul_kernelMetric
  refine Asymptotics.isBigO_principal.2 ⟨C ^ k * M, fun y hy => ?_⟩
  grw [norm_le_pow_mul_peterssonNorm (k := k) (decay y (subset hy)), bound y hy,
    Real.norm_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

end HermitianDatum
