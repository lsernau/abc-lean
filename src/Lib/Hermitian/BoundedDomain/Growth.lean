import Lib.Analysis.PolyBounded
import Lib.Hermitian.BoundedDomain.Holomorphic
import Lib.LinearAlgebra.Determinant.Bounds

/-!
# Holomorphic functions of moderate growth

This file defines the algebra of holomorphic functions of polynomial growth on a hermitian symmetric
domain. The domain of `D : HermitianDatum n` is a subset of the real Lie algebra `𝔤_ℝ = ℝⁿ`, so each
of its points `y` has a norm `‖y‖`. A holomorphic function on the domain has *moderate growth* if it
is bounded by a polynomial in `‖y‖` (`moderateGrowth`); `growthLE a` fixes the degree.

The pull-back of a function of moderate growth by a morphism of data has moderate growth
(`IsMorphism.comp_mem_moderateGrowth`). Every entire function of the Harish-Chandra coordinate is
bounded (`comp_harishChandraCoord_mem_growthLE`), since that coordinate embeds the domain as a
bounded subset of a complex vector space. These facts are used from `BoundedDomain.Automorphy` on,
for automorphy factors and the growth condition on automorphic forms.
-/

open Asymptotics Matrix Filter

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The algebra of *functions of moderate growth*: those that are holomorphic on the domain and
`O((1 + ‖y‖) ^ N)` there for some `N`. The values outside the domain are arbitrary. -/
def moderateGrowth : Subalgebra ℂ ((Fin n → ℝ) → ℂ) where
  carrier := {f | D.IsHolomorphic f ∧ IsPolyBounded (𝓟 D.domain) f id}
  mul_mem' := fun ⟨hf, growth⟩ ⟨hg, growth'⟩ => ⟨hf.mul hg, growth.mul growth'⟩
  add_mem' := fun ⟨hf, growth⟩ ⟨hg, growth'⟩ => ⟨hf.add hg, growth.add growth'⟩
  algebraMap_mem' a := ⟨ChartedSet.isHolomorphic_const a, isPolyBounded_const a⟩

variable {D} {f f' : (Fin n → ℝ) → ℂ} {a : ℕ}

/-- A function that agrees on the domain with a function of moderate growth has moderate growth. -/
theorem mem_moderateGrowth_of_eqOn (hf : f ∈ D.moderateGrowth) (eq : Set.EqOn f' f D.domain) :
    f' ∈ D.moderateGrowth :=
  ⟨hf.1.congr eq.symm, hf.2.congr eq.symm⟩

/-- If `α` is a morphism from `D` to `D'` and `f` has moderate growth for `D'`, then `f ∘ α` has
moderate growth for `D`. -/
theorem IsMorphism.comp_mem_moderateGrowth {m : ℕ} {D' : HermitianDatum m}
    {α : Matrix (Fin m) (Fin n) ℝ}
    (hα : D.IsMorphism D' α) {f : (Fin m → ℝ) → ℂ} (hf : f ∈ D'.moderateGrowth) :
    f ∘ α.mulVec ∈ D.moderateGrowth :=
  ⟨hf.1.comp_mulVec hα, hf.2.comp_tendsto hα.mapsTo.tendsto α.mulVecLin.isPolyBounded⟩

/-! ### Exponents of growth -/

variable (D) in
/-- The space of holomorphic functions on the domain that are `O((1 + ‖y‖) ^ a)` there. -/
def growthLE (a : ℕ) : Submodule ℂ ((Fin n → ℝ) → ℂ) where
  carrier := {f | D.IsHolomorphic f ∧ f =O[𝓟 D.domain] fun y ↦ (1 + ‖y‖) ^ a}
  add_mem' := fun ⟨hf, growth⟩ ⟨hg, growth'⟩ ↦ ⟨hf.add hg, growth.add growth'⟩
  zero_mem' := ⟨ChartedSet.isHolomorphic_const 0, isBigO_zero ..⟩
  smul_mem' c _ := fun ⟨hf, growth⟩ ↦
    ⟨(ChartedSet.isHolomorphic_const c).mul hf, growth.const_smul_left c⟩

instance : SetLike.GradedMonoid D.growthLE where
  one_mem := ⟨ChartedSet.isHolomorphic_const 1, .of_norm_le (by simp)⟩
  mul_mem _ _ _ _ hf hg := ⟨hf.1.mul hg.1, by simpa only [pow_add] using! hf.2.mul hg.2⟩

/-- An explicit bound on the domain gives the exponent of growth. -/
theorem mem_growthLE_of_le (hf : D.IsHolomorphic f) (C : ℝ)
    (le : ∀ y ∈ D.domain, ‖f y‖ ≤ C * (1 + ‖y‖) ^ a) : f ∈ D.growthLE a :=
  ⟨hf, .of_bound C (by simpa [abs_of_nonneg, add_nonneg])⟩

/-- The exponent of growth gives an explicit bound on the domain. -/
theorem exists_nonneg_norm_le_of_mem_growthLE (hf : f ∈ D.growthLE a) :
    ∃ C ≥ 0, ∀ y ∈ D.domain, ‖f y‖ ≤ C * (1 + ‖y‖) ^ a := by
  simpa [isBigOWith_principal, abs_of_nonneg, add_nonneg] using hf.2.exists_nonneg

theorem growthLE_mono : Monotone D.growthLE := fun _ _ le _ hf ↦
  ⟨hf.1, hf.2.trans (.pow_of_le_right (.of_forall (by simp)) le)⟩

/-- A function has moderate growth, that is, is holomorphic of polynomial growth, if and only if it
lies in `growthLE a` for some exponent `a`. -/
theorem mem_moderateGrowth_iff_exists_growthLE : f ∈ D.moderateGrowth ↔ ∃ a, f ∈ D.growthLE a :=
  exists_and_left.symm

theorem mem_moderateGrowth_of_mem_growthLE (hf : f ∈ D.growthLE a) : f ∈ D.moderateGrowth :=
  mem_moderateGrowth_iff_exists_growthLE.2 ⟨a, hf⟩

/-- The exponent of growth depends only on the values on the domain. -/
theorem mem_growthLE_of_eqOn (hf : f ∈ D.growthLE a) (eq : Set.EqOn f f' D.domain) :
    f' ∈ D.growthLE a :=
  ⟨hf.1.congr eq, hf.2.congr' eq .rfl⟩

/-- A morphism of data keeps the order of growth. -/
theorem IsMorphism.comp_mem_growthLE {n'} {D' : HermitianDatum n'}
    {α : Matrix (Fin n') (Fin n) ℝ} (hα : D.IsMorphism D' α) {a f} (hf : f ∈ D'.growthLE a) :
    f ∘ α.mulVec ∈ D.growthLE a := by
  -- A linear map increases `1 + ‖y‖` by at most a bounded factor.
  have linear : (fun y ↦ 1 + ‖α *ᵥ y‖) =O[𝓟 D.domain] fun y ↦ 1 + ‖y‖ := by
    simpa using (isBigO_refl (fun _ ↦ (1 : ℝ)) _).add_add
      (α.mulVecLin.toContinuousLinearMap.isBigO_id _).norm_norm
  exact ⟨hf.1.comp_mulVec hα, (hf.2.comp_tendsto hα.mapsTo.tendsto).trans (linear.pow a)⟩

/-! ### Functions of the Harish-Chandra coordinate -/

/-- An entire function of the coordinates of a chart is holomorphic and bounded on the domain. -/
theorem Chart.comp_coord_mem_growthLE (c : D.Chart) {A : (Fin D.dim → ℂ) → ℂ}
    (hA : AnalyticOnNhd ℂ A Set.univ) : A ∘ c.coord ∈ D.growthLE 0 := by
  obtain ⟨C, bound⟩ := c.isBounded_target.isCompact_closure.exists_bound_of_continuousOn
    hA.continuous.continuousOn
  exact mem_growthLE_of_le (c.isHolomorphic_comp_coord (hA.mono (Set.subset_univ _))) C
    fun y hy ↦ by simpa using bound _ (subset_closure (c.coord_mem hy))

/-- An entire function of the Harish-Chandra coordinate at the base point is holomorphic and bounded
on the domain. -/
theorem comp_harishChandraCoord_mem_growthLE {F : (Fin n → ℂ) → ℂ} (hF : ∀ Z, AnalyticAt ℂ F Z) :
    F ∘ D.harishChandraCoord D.base ∈ D.growthLE 0 := by
  let c := D.fixedChart
  refine mem_growthLE_of_eqOn (c.comp_coord_mem_growthLE (A := F ∘ c.basis.mulVec) fun v _ ↦ ?_)
    fun y hy ↦ by simp [c.basis_mulVec_harishChandraCoord hy]
  exact (hF _).comp (c.basis.mulVecLin.toContinuousLinearMap.analyticAt v)

/-- The coordinate functions of a chart, that is, the components of the Harish-Chandra coordinate in
a basis of `𝔭⁻`, are holomorphic and bounded. -/
theorem Chart.coord_mem_growthLE (c : D.Chart) (i : Fin D.dim) : (c.coord · i) ∈ D.growthLE 0 :=
  c.comp_coord_mem_growthLE (A := (· i)) fun _ _ ↦ analyticAt_pi_iff.1 analyticAt_id i

end HermitianDatum
