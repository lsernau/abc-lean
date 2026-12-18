import Lib.Automorphic.Wronskian.Chart
import Lib.Complex.SiegelCount
import Lib.Group.Transversal
import Lib.Hermitian.ArithmeticGroup.Commensurator
import Lib.Polynomial.Roots.PowerSum

/-!
# Automorphic forms on a hermitian symmetric domain

This file defines automorphic forms of scalar weight and the operations that produce forms from
forms. The datum `D` is a Lie algebra on `ℤⁿ` with a period point; its hermitian symmetric domain
`D.domain` lies in `ℝⁿ`, and `Γ` is a group of integral automorphisms. An *automorphic form*, or
*form*, of weight `k` (`automorphicForms`) is a holomorphic function of polynomial growth in `‖y‖`
with `f(γ y) = j(γ, y) ^ k f(y)` for `γ ∈ Γ`, where `j` is the canonical automorphy factor. It is
bounded (`boundedForms`) if its invariant (Petersson) norm is bounded; for `Γ` of finite index and
positive weight these are the cusp forms. Forms are functions on all of `ℝⁿ`; `restrict` restricts
them to the domain.

Forms make a graded ring (`mul_mem_automorphicForms`). Their translates by rational automorphisms
(`IsRealAut.slash_mem_automorphicForms_conjInto`) are forms, and so are the elementary symmetric
functions of the translates of a form for a subgroup of finite index
(`esymm_slash_mem_automorphicForms`). The Poincaré series and the Baily–Borel embedding build on
this file.

Reference: Borel, Automorphic forms on reductive groups, 2007, 3.1; Baily, Borel 1966.
-/

open Matrix Complex Filter Asymptotics

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The *automorphic forms* of weight `k` for `Γ`: the functions that are holomorphic on the domain,
bounded there by a polynomial in `‖y‖`, and satisfy `f(γ y) = j(γ, y) ^ k f(y)` for all `γ ∈ Γ`.
Their values off the domain are arbitrary. -/
def automorphicForms (Γ : Subgroup D.aut) (k : ℕ) : Submodule ℂ ((Fin n → ℝ) → ℂ) where
  carrier := {f | f ∈ D.moderateGrowth ∧ D.HasWeight Γ k f}
  add_mem' := fun ⟨hf, weight⟩ ⟨hf', weight'⟩ => ⟨add_mem hf hf', weight.add weight'⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ => zero_div _⟩
  smul_mem' := fun a _ ⟨hf, weight⟩ => ⟨D.moderateGrowth.smul_mem hf a, weight.smul a⟩

variable {D} in
/-- A holomorphic function of bounded Petersson norm on a part `S` of the domain has polynomial
growth there. -/
theorem isPolyBounded_of_mem_bounded {S k} {f : (Fin n → ℝ) → ℂ} (subset : S ⊆ D.domain)
    (hf : f ∈ ChartedSet.bounded S D.harishChandraCoord D.kernelMetric k) :
    IsPolyBounded (𝓟 S) f id :=
  have ⟨C, (le_C : ∀ y ∈ S, D.peterssonNorm k f y ≤ C)⟩ := hf.2
  ⟨_, isBigO_of_peterssonNorm_le (a := 0) subset (by simpa)⟩

/-- The holomorphic functions of weight `k` for `Γ` whose Petersson norm is bounded on the domain.
They have polynomial growth, so they are forms. For an arithmetic group and `k > 0` these are the
cusp forms; for `k = 0` they include the constants. -/
def boundedForms (Γ : Subgroup D.aut) (k : ℕ) : Submodule ℂ ((Fin n → ℝ) → ℂ) :=
  .copy (D.automorphicForms Γ k ⊓ ChartedSet.bounded D.domain D.harishChandraCoord D.kernelMetric k)
    {f | D.IsHolomorphic f ∧ D.HasWeight Γ k f ∧
      ∃ C, ∀ y ∈ D.domain, D.peterssonNorm k f y ≤ C} <|
    Set.ext fun f => ⟨fun ⟨hf, weight, C, bound⟩ =>
      have moderate : f ∈ D.moderateGrowth :=
        ⟨hf, isPolyBounded_of_mem_bounded subset_rfl ⟨hf, C, bound⟩⟩
      ⟨⟨moderate, weight⟩, hf, C, bound⟩,
    fun ⟨⟨_, weight⟩, hf, bounded⟩ => ⟨hf, weight, bounded⟩⟩

/-- Restriction to the domain of a function on the real Lie algebra, as a homomorphism of
algebras. -/
def restrict : ((Fin n → ℝ) → ℂ) →ₐ[ℂ] D.domain → ℂ :=
  AlgHom.pi fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1

variable {D} {Γ Λ : Subgroup D.aut} {k l : ℕ} {f f' : (Fin n → ℝ) → ℂ}
  {g : Matrix (Fin n) (Fin n) ℝ} {γ : D.aut} {y : Fin n → ℝ}

/-- A form is holomorphic on the domain. -/
theorem isHolomorphic_of_mem_automorphicForms (hf : f ∈ D.automorphicForms Γ k) :
    D.IsHolomorphic f :=
  hf.1.1

/-- A bounded form has polynomial growth, so it is a form. -/
theorem boundedForms_le_automorphicForms : D.boundedForms Γ k ≤ D.automorphicForms Γ k :=
  (Submodule.copy_eq ..).le.trans inf_le_left

/-- A form for a group is a form for every subgroup. -/
theorem automorphicForms_anti (le : Λ ≤ Γ) : D.automorphicForms Γ k ≤ D.automorphicForms Λ k :=
  fun _ ⟨moderate, weight⟩ => ⟨moderate, fun γ hγ => weight γ (le hγ)⟩

/-- A bounded form for a group is a bounded form for every subgroup. -/
theorem boundedForms_anti (le : Λ ≤ Γ) : D.boundedForms Γ k ≤ D.boundedForms Λ k :=
  fun _ ⟨holomorphic, weight, bounded⟩ => ⟨holomorphic, fun γ hγ => weight γ (le hγ), bounded⟩

/-- A function that agrees on the domain with a bounded form is a bounded form of the same
weight. -/
theorem mem_boundedForms_of_eqOn (hf : f ∈ D.boundedForms Γ k)
    (eq : Set.EqOn f f' D.domain) : f' ∈ D.boundedForms Γ k :=
  have ⟨holomorphic, weight, C, bound⟩ := hf
  ⟨holomorphic.congr eq, weight.congr eq, C, fun y hy => by
    simpa only [peterssonNorm, eq hy] using bound y hy⟩

/-- The translate `f ∣ α`, by a rational automorphism, of a form for `Λ` is a form of the same
weight for `D.aut ∩ α⁻¹ Λ α`. -/
theorem IsRealAut.slash_mem_automorphicForms_conjInto {α : GL _ ℚ} (hα : D.IsRealAut (α.1.map (↑)))
    (hf : f ∈ D.automorphicForms Λ k) :
    D.slash k (α.1.map (↑)) f ∈ D.automorphicForms (conjInto α Λ) k := by
  refine ⟨slash_mem_moderateGrowth hf.1 hα, fun δ hδ y hy => ?_⟩
  -- If `α δ = γ α` with `γ ∈ Λ`, then `(f ∣ α) ∣ δ = (f ∣ γ) ∣ α = f ∣ α`.
  obtain ⟨γ, hγ, conj⟩ := mem_conjInto.1 hδ
  have eq : α.1.map ((↑) : ℚ → ℝ) * δ.1.1.map (↑) = γ.1.1.map (↑) * α.1.map (↑) := by
    simpa [map_mul_ratCast, Function.comp_def] using congr(($conj).1.map ((↑) : ℚ → ℝ)).symm
  rw [slash_slash (isRealAut_coe δ) hy, eq, hf.2.slash_mul hγ hα hy]

/-- The translate `f ∣ α`, by a rational automorphism, of a bounded form for `Λ` is a bounded form
for `D.aut ∩ α⁻¹ Λ α`. -/
theorem IsRealAut.slash_mem_boundedForms_conjInto {α : GL _ ℚ} (hα : D.IsRealAut (α.1.map (↑)))
    (hf : f ∈ D.boundedForms Λ k) :
    D.slash k (α.1.map (↑)) f ∈ D.boundedForms (conjInto α Λ) k :=
  have ⟨C, bound⟩ := hf.2.2
  ⟨hf.1.slash hα, (hα.slash_mem_automorphicForms_conjInto (boundedForms_le_automorphicForms hf)).2,
    C, fun _ hy => (peterssonNorm_slash hα hy).trans_le (bound _ (hα.mapsTo hy))⟩

/-- The translates of a bounded form for a normal subgroup `Λ` by integral automorphisms are bounded
forms for `Λ`. -/
theorem slash_mem_boundedForms [Λ.Normal] (hf : f ∈ D.boundedForms Λ k) (γ : D.aut) :
    D.slash k (D.realMatrix γ) f ∈ D.boundedForms Λ k :=
  have real : D.IsRealAut (γ.1.toRat.1.map (↑)) := toRat_mem_rationalGroup_iff.2 γ.2
  boundedForms_anti (le_conjInto_toRat γ) (real.slash_mem_boundedForms_conjInto hf)

/-! ### The graded rings of forms and of bounded forms -/

/-- The constant `1` is a form of weight zero. -/
theorem one_mem_automorphicForms : 1 ∈ D.automorphicForms Γ 0 :=
  ⟨one_mem _, fun _ _ _ _ => div_one _⟩

/-- The product of forms of weights `k` and `l` is a form of weight `k + l`. -/
theorem mul_mem_automorphicForms (hf : f ∈ D.automorphicForms Γ k)
    (hf' : f' ∈ D.automorphicForms Γ l) :
    f * f' ∈ D.automorphicForms Γ (k + l) :=
  ⟨mul_mem hf.1 hf'.1, hf.2.mul hf'.2⟩

/-- The product of bounded forms of weights `k` and `l` is a bounded form of weight `k + l`. -/
theorem mul_mem_boundedForms (hf : f ∈ D.boundedForms Γ k) (hf' : f' ∈ D.boundedForms Γ l) :
    f * f' ∈ D.boundedForms Γ (k + l) := by
  rw [boundedForms, Submodule.copy_eq] at *
  exact ⟨mul_mem_automorphicForms hf.1 hf'.1, SetLike.mul_mem_graded hf.2 hf'.2⟩

/-- The forms for `Γ` are graded by the weight: `1` has weight zero, and weights add in products. -/
instance gradedMonoid_automorphicForms : SetLike.GradedMonoid (D.automorphicForms Γ) where
  one_mem := one_mem_automorphicForms
  mul_mem _ _ _ _ := mul_mem_automorphicForms

/-- The bounded forms for `Γ` are graded by the weight: `1` is bounded of weight zero, and a product
of bounded forms is bounded, of the sum of the weights. -/
instance gradedMonoid_boundedForms : SetLike.GradedMonoid (D.boundedForms Γ) where
  one_mem := ⟨D.moderateGrowth.one_mem.1, one_mem_automorphicForms.2, 1, by simp [peterssonNorm]⟩
  mul_mem _ _ _ _ := mul_mem_boundedForms

/-- The `m`-th power of a bounded form of weight `k` is a bounded form of weight `k m`. -/
theorem pow_mem_boundedForms (hf : f ∈ D.boundedForms Γ k) (m : ℕ) :
    f ^ m ∈ D.boundedForms Γ (k * m) :=
  mul_comm m k ▸ SetLike.pow_mem_graded m hf

/-- A homogeneous polynomial of degree `j` in forms of weight `k` is a form of weight `k j`. -/
theorem eval_mem_automorphicForms {κ : Type*} {θ : (Fin n → ℝ) → κ → ℂ}
    (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ k)
    {P : MvPolynomial κ ℂ} {j : ℕ} (hP : P.IsHomogeneous j) :
    (fun y => MvPolynomial.eval (θ y) P) ∈ D.automorphicForms Γ (k * j) :=
  mul_comm j k ▸ hP.eval_mem_graded hθ

/-! ### Symmetric functions of translates -/

section Transversal

variable {T : Finset Γ} (hT : Subgroup.IsComplement (Λ.subgroupOf Γ : Set Γ) T)
  (hf : f ∈ D.automorphicForms Λ k)
include hT hf

/-- Let `f` be a form of weight `k` for `Λ`, and let `T` represent the right cosets of `Λ ∩ Γ` in
`Γ`. The `i`-th elementary symmetric function of the translates of `f` by `T` is a form of weight
`k i` for `Γ`. -/
theorem esymm_slash_mem_automorphicForms (i : ℕ) :
    (T.val.map fun t : Γ => D.slash k (D.realMatrix t) f).esymm i ∈ D.automorphicForms Γ
      (k * i) := by
  -- Index the translates by the type `T`, on which permutations act.
  let F (t : T) := D.slash k (D.realMatrix t.1) f
  rw [← Multiset.attach_map_val']
  change (Finset.univ.val.map F).esymm i ∈ _
  rw [Finset.esymm_map_val]
  refine ⟨sum_mem fun S _ => prod_mem fun t _ =>
    slash_mem_moderateGrowth hf.1 (isRealAut_coe t.1.1),
    fun γ hγ y hy => ?_⟩
  -- The slash by `γ` permutes the translates, and it is additive and multiplicative.
  obtain ⟨τ, coset⟩ := hT.exists_perm ⟨γ, hγ⟩
  have permute (t : T) : D.slash k (D.realMatrix γ) (F t) y = F (τ t) y := by
    -- As `t γ = (t γ (τ t)⁻¹) (τ t)`, with the first factor in `Λ`.
    simp only [F, slash_slash (isRealAut_coe γ) hy,
      ← hf.2.slash_mul (coset t) (isRealAut_coe (τ t).1.1) hy, ← map_mul_intCast]
    simp [-coe_units_inv]
  have product (S : Finset T) (hS : S.card = i) :
      D.slash (k * i) (D.realMatrix γ) (∏ t ∈ S, F t) y = ∏ t ∈ S, F (τ t) y := by
    simp [← permute, slash.eq_1 D _ (γ.1.1.map _), hS, pow_mul]
  -- So it permutes the products over the subsets with `i` elements.
  simp only [slash.eq_1 D (k * i), Finset.sum_apply, Finset.sum_div]
  refine Finset.sum_equiv τ.finsetCongr (by simp [-Finset.univ_eq_attach]) fun S hS => ?_
  exact (product S (Finset.mem_powersetCard_univ.1 hS)).trans (by simp)

/-- The trace to `Γ` of a form for `Λ`, the sum of its translates by representatives of the right
cosets of `Λ ∩ Γ`, is a form for `Γ`. -/
theorem sum_slash_mem_automorphicForms :
    ∑ t ∈ T, D.slash k (D.realMatrix t) f ∈ D.automorphicForms Γ k := by
  simpa [Finset.esymm_map_val, Finset.powersetCard_one] using
    esymm_slash_mem_automorphicForms hT hf 1

end Transversal

/-! ### Comparison of Petersson norms -/

/-- The Petersson norm of a bounded form is `O(1)` on the domain. -/
theorem isBigO_one_of_mem_boundedForms (hf : f ∈ D.boundedForms Γ k) :
    D.peterssonNorm k f =O[𝓟 D.domain] fun _ => (1 : ℝ) :=
  isBigO_principal.2 <| hf.2.2.imp fun C le y hy => by
    simpa [abs_of_nonneg peterssonNorm_nonneg] using le y hy

/-- Let the Petersson norm of `f` in weight `l` be `O` of the `r`-th power of that of `θ` in weight
`k`, on the domain. Let `f'` be a bounded form of weight `l'`, with `l + l' = k r`. Then
`f f' = O(‖θ‖ ^ r)` on the domain, for the plain norm `‖θ y‖` of the values. -/
theorem mul_isBigO_norm_pow {E : Type} [NormedAddCommGroup E] {θ : _ → E} {r l' : ℕ}
    (fast : D.peterssonNorm l f =O[𝓟 D.domain] (D.peterssonNorm k θ · ^ r))
    (hf' : f' ∈ D.boundedForms Γ l') (weight : l + l' = k * r) :
    (f * f') =O[𝓟 D.domain] (‖θ ·‖ ^ r) := by
  -- Divide the bound in the Petersson norms by `K`, which has no zero on the domain; the powers of
  -- the metric cancel as the weights agree.
  let K (y) : ℝ := D.kernelMetric y ^ (k * r)
  have ne {y} (hy : y ∈ D.domain) : K y ≠ 0 := by positivity [kernelMetric_pos hy]
  refine .of_norm_left ?_
  calc _ =ᶠ[𝓟 D.domain] fun y ↦ D.peterssonNorm l f y * D.peterssonNorm l' f' y * (K y)⁻¹ :=
        fun y hy ↦ by simp [← peterssonNorm_mul, weight, peterssonNorm.eq_1 D (k * r), K, ne hy]
    _ =O[𝓟 D.domain] fun y ↦ D.peterssonNorm k θ y ^ r * 1 * (K y)⁻¹ :=
        (fast.mul (isBigO_one_of_mem_boundedForms hf')).mul (isBigO_refl _ _)
    _ =ᶠ[𝓟 D.domain] (‖θ ·‖ ^ r) := fun y hy ↦ by simp [peterssonNorm, mul_pow, ← pow_mul, K, ne hy]

end HermitianDatum
