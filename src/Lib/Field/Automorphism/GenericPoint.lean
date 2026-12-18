import Lib.Complex.Variety.ZeroLocus
import Lib.Elimination.Ideal.Relation
import Lib.Projective.Cone.Proportional

/-!
# Generic complex points

This file shows that almost every complex point, for Lebesgue measure, is generic over a countable
subfield `K` of `ℂ`, and that the conjugates of a point are Zariski dense in its locus. A tuple `x`
specializes to `y` over `K` (`SpecializesOver`) if every polynomial over `K` that vanishes at `x`
vanishes at `y`.

For a countable family `f` of analytic functions on `ℝ ^ n` and almost every `z`, the value `f z`
specializes to all other values of `f` (`ae_specializesOver`). Indeed there are only countably many
polynomials over `K`, and a nonzero analytic function vanishes only on a null set. In particular
the coordinates of almost every point are algebraically independent over `K`
(`ae_algebraicIndependent`). If two finite families of this kind have conjugate images in projective
space, almost any two of their points are conjugate (`ae_exists_proportional_algEquiv_comp`). This
is used for abelian varieties given by theta functions (`Lib.Theta.HeightComparison.IsogenyMatrix`).

A complex polynomial that vanishes at all conjugates of `x` over `K` vanishes at all
specializations, by Artin's lemma (`SpecializesOver.aeval_eq_zero_of_forall_conjugate`). If `K` is
algebraically closed, these polynomials form a prime ideal (`isPrime_vanishingIdeal_conjugates`).
-/

open MeasureTheory MvPolynomial Set

variable (K : Type) {ι β : Type} [Field K] [Countable K] [Algebra K ℂ] [Fintype ι] [Countable β]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Almost every value of a real analytic map is a generic point of its image over a countable
subfield `K` of `ℂ`, also after an automorphism `σ` of `ℂ` is applied. That is, for a countable
family `f` of analytic functions and almost every `z`, each polynomial over `K` that vanishes at
`σ (f z)` vanishes at `σ (f y)` for all `y`. -/
theorem ae_specializesOver {f : β → E → ℂ} (hf : ∀ i z, AnalyticAt ℝ (f i) z) (σ : ℂ ≃+* ℂ) :
    ∀ᵐ z, ∀ y, SpecializesOver K (σ <| f · z) (σ <| f · y) := by
  -- Up to `σ` the value of a polynomial `q` is a function `g q` built from constants and the `f i`
  -- by sums and products, so it is analytic.
  let g (q : MvPolynomial β K) (z) := σ.symm (q.aeval (σ <| f · z))
  have analytic (q z) : AnalyticAt ℝ (g q) z := by
    induction q using induction_on <;>
      simp_all [g, analyticAt_const, AnalyticAt.fun_add, AnalyticAt.fun_mul]
  -- If it is zero at a generic point, it is zero everywhere.
  filter_upwards [ae_all_iff.2 fun q ↦ SeveralVariables.ae_eq_zero_of_apply_eq_zero (analytic q)]
    with z generic y q zero
  simpa [g] using congrFun (generic q (by simp [g, zero])) y

variable (ι) in
/-- The coordinates of almost every point of `ℂ ^ ι` are algebraically independent over the
countable field `K`. -/
theorem ae_algebraicIndependent : ∀ᵐ z : ι → ℂ, AlgebraicIndependent K z := by
  -- Almost every `z` specializes to all points, so a relation `q` of `z` vanishes everywhere.
  have coordinate (i) (z : ι → ℂ) : AnalyticAt ℝ (· i) z := (analyticAt_pi_iff.1 analyticAt_id) i
  filter_upwards [ae_specializesOver K coordinate (.refl ℂ)] with z
    (generic : ∀ y, SpecializesOver K z y)
  refine algebraicIndependent_iff.2 fun q zero ↦ ?_
  have vanishes : q.map (algebraMap K ℂ) = 0 :=
    MvPolynomial.funext fun y ↦ by simpa [aeval_def] using generic y q zero
  rwa [map_eq_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)] at vanishes

/-! ### Generic points in projective space -/

/-- **Generic points of conjugate images are conjugate.** Let `f` and `f'` be real analytic maps
from the real vector space `E` to `ℂ ^ ι`, read as maps to projective space: proportional vectors
give the same point. Let the automorphism `σ` of `ℂ` take the image of `f` onto that of `f'`
(`total`). For almost all `y` and `y'`, some automorphism `ρ` over the countable field `K` takes the
point `f y` to a point `f z` that `σ` takes to `f' y'`. -/
theorem ae_exists_proportional_algEquiv_comp {f f' : E → ι → ℂ}
    (hf : ∀ z, AnalyticAt ℝ f z) (hf' : ∀ z, AnalyticAt ℝ f' z)
    {σ : ℂ ≃+* ℂ} (total : Relator.BiTotal fun y y' ↦ Proportional (f' y') (σ ∘ f y)) :
    ∀ᵐ y, ∀ᵐ y', ∃ z, Proportional (f' y') (σ ∘ f z) ∧
      ∃ ρ : Gal(ℂ/K), Proportional (f z) (ρ ∘ f y) := by
  -- Pass to the affine cones. Up to `τ`, almost every value `g y` has a multiple `x` that
  -- specializes to all multiples of all values, for the map `(y, t) ↦ t g(y)` is analytic.
  have generic {g : E → ι → ℂ} (hg : ∀ z, AnalyticAt ℝ g z) (τ : ℂ ≃+* ℂ) :
      ∀ᵐ y, ∃ x, Proportional (g y) x ∧
        ∀ z x', Proportional (g z) x' → SpecializesOver K (τ ∘ x) (τ ∘ x') := by
    have analytic (i q) : AnalyticAt ℝ (fun q : E × ℂ ↦ q.2 * g q.1 i) q :=
      analyticAt_snd.mul ((analyticAt_pi_iff.1 (hg _) i).comp analyticAt_fst)
    have : (volume : Measure (E × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_specializesOver K analytic τ)] with y hy
    obtain ⟨t, ne, special⟩ := ((volume.ae_ne 0).and hy).exists
    refine ⟨t • g y, ⟨t, ne, rfl⟩, ?_⟩
    rintro z _ ⟨s, -, rfl⟩
    exact special (z, s)
  -- Take such multiples `x` of `f y` and `x'` of `f' y'`. The automorphism `σ` takes the cone of
  -- `f` onto that of `f'`, so `x` and `σ⁻¹ x'` specialize to each other and are conjugate.
  filter_upwards [generic hf (.refl ℂ)] with y ⟨x, at_y, forth⟩
  filter_upwards [generic hf' σ.symm] with y' ⟨x', at_y', back⟩
  obtain ⟨z', rel'⟩ := total.1 y
  obtain ⟨z, rel⟩ := total.2 y'
  have at_z : Proportional (f z) (σ.symm ∘ x') := by
    simpa [Function.comp_def] using! (rel.symm.trans at_y').map σ.symm
  have down : SpecializesOver K (σ.symm ∘ x') x := by
    simpa [Function.comp_def] using! back z' _ (rel'.trans (at_y.map σ))
  obtain ⟨ρ, eq : ρ ∘ x = σ.symm ∘ x'⟩ := (forth z _ at_z).exists_algEquiv_comp_eq down
  exact ⟨z, rel, ρ, at_z.trans (eq ▸ (at_y.map ρ).symm)⟩

/-! ### Conjugates of a point -/

omit [Countable K] [Countable β]

variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower K ℂ R] {x : β → ℂ}
  {y : β → R} {F : MvPolynomial β ℂ}

/-- **Galois descent of an inequation.** Let the complex polynomial `F` be nonzero at a point `y` of
a complex algebra. There is a polynomial `G` over `K`, with monomials among those of `F` and nonzero
at `y`, such that `G(x) = 0` whenever `F` vanishes at all conjugates over `K` of a complex point
`x`. -/
theorem MvPolynomial.exists_aeval_ne_zero_forall_conjugate_imp (ne : aeval y F ≠ 0) :
    ∃ G : MvPolynomial β K, G.support ⊆ F.support ∧ aeval y G ≠ 0 ∧
      ∀ x : β → ℂ, (∀ τ : Gal(ℂ/K), eval (τ ∘ x) F = 0) → aeval x G = 0 := by
  -- Let `φ` take a number to the family of its conjugates. By Artin's lemma a basis of `ℂ` over `K`
  -- goes to independent families, so `F` descends along `φ`.
  let φ : ℂ →ₐ[K] Gal(ℂ/K) → ℂ := .pi fun τ ↦ τ
  obtain ⟨G, support, G_ne, descends⟩ := exists_aeval_ne_zero_of_linearIndependent K φ
    (FixedPoints.linearIndependent_smul (Module.Basis.ofVectorSpace K ℂ).linearIndependent) ne
  refine ⟨G, support, G_ne, fun x root ↦ descends x (_root_.funext fun τ ↦ ?_)⟩
  -- The conjugate of `F` under `τ` vanishes at `x`, as `F` vanishes at `τ⁻¹ x`.
  simpa [φ, eval_eq, eval₂_eq] using congrArg τ (root τ.symm)

variable {K}

/-- **Conjugates are dense in the locus.** A complex polynomial that vanishes at all conjugates of
`x` over `K` vanishes at each specialization of `x` over `K` in a complex algebra. -/
theorem SpecializesOver.aeval_eq_zero_of_forall_conjugate (h : SpecializesOver K x y)
    (root : ∀ τ : Gal(ℂ/K), eval (τ ∘ x) F = 0) : F.aeval y = 0 := by
  by_contra ne
  obtain ⟨G, -, G_ne, zero⟩ := exists_aeval_ne_zero_forall_conjugate_imp K ne
  exact G_ne (h G (zero x root))

open Algebra.TensorProduct in
/-- The conjugates of a point over an algebraically closed field have an irreducible Zariski closure
over `ℂ`. -/
theorem isPrime_vanishingIdeal_conjugates [IsAlgClosed K] :
    (vanishingIdeal ℂ (range fun τ : Gal(ℂ/K) ↦ τ ∘ x)).IsPrime := by
  -- They have the equations of the point `ξ = 1 ⊗ x` of the domain `ℂ ⊗ ℂ`.
  let ξ : β → TensorProduct K ℂ ℂ := includeRight (R := K) (A := ℂ) ∘ x
  have forth : SpecializesOver K x ξ := .algHom_comp x _
  have back (τ : Gal(ℂ/K)) : SpecializesOver ℂ ξ (τ ∘ x) := by
    simpa [ξ, Function.comp_def] using
      SpecializesOver.algHom_comp ξ (productLeftAlgHom (.id ℂ ℂ) τ.toAlgHom)
  convert RingHom.ker_isPrime (aeval (R := ℂ) ξ)
  exact Ideal.ext fun F ↦
    forall_mem_range.trans ⟨forth.aeval_eq_zero_of_forall_conjugate, fun zero τ ↦ back τ F zero⟩
