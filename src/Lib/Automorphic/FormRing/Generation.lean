import Lib.Automorphic.BailyBorel.Embedding
import Lib.CommAlg.Submodule.Pow

/-!
# Forms that are bounded by given forms

Let `Γ` be an arithmetic group acting on a hermitian symmetric domain of dimension `N = D.dim`, and
`θ` finitely many forms of weight `w`; all forms in this file have a bounded Petersson norm
(`boundedForms`). The graded ring of forms has the forms of weight
`w j` in degree `j`.

The cone over `θ` is dense in its Zariski closure (`zeroLocus_subset_closure`): it is
covered by linear projections of the cone over a model.
A form `f` of degree `j` with `f = O(‖θ‖ ^ j)` is integral over `ℂ[θ]`
(`isIntegral_monomial`), because the bound passes to the Zariski closure of the cone.
`Tower.Invariants` and `New.Shimura.SmallForms` build on this.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10; as stated in Milne, Shimura varieties and moduli, 2011, Thm 4.2, and Introduction to
Shimura varieties, Thm 3.12.
-/

open Asymptotics Filter Matrix MvPolynomial Set

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {w j : ℕ} {κ : Type}
  {θ : (Fin n → ℝ) → κ → ℂ}

section

variable [Γ.FiniteIndex] [Fintype κ] (hθ : ∀ i, (θ · i) ∈ D.boundedForms Γ w) {x : κ → ℂ}
include hθ

/-- **Density of the cone.** The cone over finitely many bounded forms of one weight is dense in its
Zariski closure, for the usual topology. -/
theorem zeroLocus_subset_closure :
    zeroLocus ℂ (vanishingIdeal ℂ (coneOver θ D.domain)) ⊆ closure (coneOver θ D.domain) := by
  -- Pass to level three. Take generators `g` of a large weight `u` and `η` of weight `w + u`.
  replace hθ (i) := boundedForms_anti (inf_le_left (b := D.congruenceSubgroup 3)) (hθ i)
  obtain ⟨u, generators⟩ := exists_generatesForms (inf_le_right : Γ ⊓ D.congruenceSubgroup 3 ≤ _)
  obtain ⟨_, g, hg⟩ := generators u le_rfl
  obtain ⟨_, η, hη⟩ := generators (w + u) le_add_self
  -- The cone of the model `P` with coordinates `η` is dense in its Zariski closure, since it fills
  -- the part of this closure off a hypersurface `L = 0`.
  let P := hη.generatesFormsLocally.toModel
  have base : P.θ D.base ∈ P.cone := ⟨_, base_mem_domain, .rfl⟩
  obtain ⟨L, L_ne, fills⟩ := P.toQuasiProjectiveModel.locallyClosed _ base
  have prime : (vanishingIdeal ℂ P.cone).IsPrime := P.isImmersed_cone.isPrime_vanishingIdeal
  have notMem : L ∉ vanishingIdeal ℂ P.cone := fun mem ↦ L_ne (mem _ base)
  have dense : zeroLocus ℂ (vanishingIdeal ℂ P.cone) ⊆ closure P.cone :=
    (MvPolynomial.zeroLocus_subset_closure notMem).trans <|
      closure_mono fun u ⟨mem, off⟩ ↦ fills u mem off
  -- The `g_l` have no common zero. The cusp forms `θ_i g_l` have the weight of `η`, so they are
  -- linear forms in `η`.
  exact zeroLocus_subset_closure_coneOver_of_linear prime dense (fun _ ↦ hg.ne_zero) fun l i ↦
    hη.exists_eq_sum (mul_mem_boundedForms (hθ i) (hg.mem_boundedForms l))

/-- If the members `θ ∘ T` of a family bound the member `θ_b`, then `x b = 0` at the points `x` of
the Zariski closure of the cone with `x ∘ T = 0`: the bound passes to the closure. -/
theorem eq_zero_of_mem_zeroLocus {ι : Type} [Fintype ι] {T : ι → κ} {b : κ}
    (bound : (θ · b) =O[𝓟 D.domain] (θ · ∘ T))
    (mem : x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver θ D.domain))) (zero : x ∘ T = 0) :
    x b = 0 := by
  obtain ⟨C, le : ∀ y ∈ D.domain, ‖θ y b‖ ≤ C * ‖θ y ∘ T‖⟩ := isBigO_principal.1 bound
  suffices x ∈ {x : κ → ℂ | ‖x b‖ ≤ C * ‖x ∘ T‖} by simpa [zero] using this
  refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop))
    (zeroLocus_subset_closure hθ mem)
  rintro _ ⟨y, hy, s, -, rfl⟩
  change ‖s * θ y b‖ ≤ C * ‖s • θ y ∘ T‖
  grw [norm_mul, le y hy, norm_smul, mul_left_comm]

end

variable [Γ.FiniteIndex] [Fintype κ]

/-- Let `z = (f, θ)` be finitely many bounded forms of one weight with `f = O(‖θ‖)`. Then `z`
satisfies a homogeneous equation that fails at `(1, 0)`. -/
theorem exists_eval_eq_zero_of_isBigO {z : _ → Option κ → ℂ}
    (hz : ∀ o, (z · o) ∈ D.boundedForms Γ w)
    (bound : (z · none) =O[𝓟 D.domain] (z · ∘ some)) : ∃ d, ∃ F : MvPolynomial (Option κ) ℂ,
    F.IsHomogeneous d ∧ (∀ y ∈ D.domain, eval (z y) F = 0) ∧ eval (·.elim 1 0) F ≠ 0 := by
  -- The bound holds on the Zariski closure of the cone over `z`, so `v = (1, 0)` is not on it.
  let v : Option κ → ℂ := (·.elim 1 0)
  have off : v ∉ zeroLocus ℂ (vanishingIdeal ℂ (coneOver z D.domain)) := fun closure =>
    have zero : v none = 0 := eq_zero_of_mem_zeroLocus hz bound closure rfl
    one_ne_zero zero
  simpa only [mem_zeroLocus_vanishingIdeal_coneOver_iff, not_forall, exists_prop] using off

/-- **Dominated forms are integral.** Let `θ_i` be finitely many bounded forms of weight `w` and `f`
one of weight `w j`. If `f = O(‖θ‖ ^ j)`, then `f X ^ j` is integral over the `θ_i X`: the form `f`
satisfies a monic homogeneous equation over `ℂ[θ]`. -/
theorem isIntegral_monomial [Nonempty κ] (hθ : ∀ i, (θ · i) ∈ D.boundedForms Γ w) {f}
    (hf : f ∈ D.boundedForms Γ (w * j)) (bound : f =O[𝓟 D.domain] (‖θ ·‖ ^ j)) :
    IsIntegral (Algebra.adjoin ℂ (range (Polynomial.monomial 1 ∘ D.holomorphicComponent θ)))
      (Polynomial.monomial j (D.toHolomorphic f)) := by
  -- The forms `z = (f, θ ^ j)` satisfy a homogeneous equation `F` that fails at `(1, 0)`.
  let z (y) (o : Option κ) := o.elim (f y) (θ y · ^ j)
  obtain ⟨d, F, hF : F.IsHomogeneous d, root : ∀ y ∈ D.domain, eval (z y) F = 0,
      ne : eval (·.elim 1 0) F ≠ 0⟩ := exists_eval_eq_zero_of_isBigO (z := z)
    (Option.rec hf fun i => pow_mem_boundedForms (hθ i) j)
    (by simpa only [← pi_norm_pow, isBigO_norm_right] using! bound)
  -- It also holds for `x = (f X ^ j, (θ X) ^ j)`, which has the value `s ^ j z(y)` at `(y, s)`.
  let x (o : Option κ) := o.elim (Polynomial.monomial j (D.toHolomorphic f))
    fun i ↦ Polynomial.monomial 1 (D.holomorphicComponent θ i) ^ j
  have value (p o) : evalAtCone p (x o) = p.2 ^ j * z p.1 o := by
    cases o <;> simp [x, z, holomorphicComponent, toHolomorphic_apply hf.1,
      toHolomorphic_apply (hθ _).1]
  have relation : aeval x F = 0 := ext_evalAtCone fun p ↦ calc
    evalAtCone p (aeval x F) = eval ((p.2 ^ j : ℂ) • z p.1) F := by
      simp [comp_aeval_apply, value, Pi.smul_def]
    _ = (p.2 ^ j) ^ d * eval (z p.1) F := hF.eval_smul ..
    _ = _ := by simp [root _ p.1.2]
  -- As `F(1, 0) ≠ 0`, this equation is monic in `f X ^ j`, up to a constant.
  exact hF.isIntegral_of_eval_ne_zero ne relation
    fun i ↦ pow_mem (Algebra.subset_adjoin (mem_range_self i)) j

end HermitianDatum
