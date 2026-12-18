import Lib.Hermitian.Adele.Denominator
import Lib.Hermitian.Automorphism.RealApproximation
import Lib.Automorphic.FormRing.Defs
import Lib.Hermitian.ArithmeticGroup.BorelDensity
import Lib.Optimal.ArithmeticQuotient.Recenter

/-!
# The action of rational automorphisms on the cone over the domain

This file lets the rational automorphisms of a hermitian symmetric domain act on functions of all
weights at once, so that Hecke translation of forms becomes a ring automorphism. The *cone* is
`D.domain × ℂˣ`, the dual of the line bundle of weight `k` without its zero section; `g` acts by
`(y, s) ↦ (g y, s / j(g, y) ^ k)`, with `j` the automorphy factor (`coneAct`). A polynomial
`∑ f_j X ^ j` with holomorphic coefficients is the function `(y, s) ↦ ∑ f_j(y) s ^ j` on the cone,
and `g` acts on its `j`-th coefficient by the slash operator of `g⁻¹` in weight `k j` (`heckeHom`).

If `F` is a form of weight `k j` for a group `Λ`, then `Λ` fixes `F X ^ j`
(`heckeHom_monomial_eq_self`). By real approximation, a holomorphic function that vanishes on an
orbit of the rational automorphisms is zero (`eq_zero_of_eq_zero_on_orbit`).
`Tower.Ring` uses both to study the ring of forms of all congruence levels.
-/

open Matrix Polynomial

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {k j M N : ℕ} {F : D.holomorphic} {p : D.holomorphic[X]}
  {Λ Λ' : Subgroup D.aut}

/-! ### The slash operator on holomorphic functions -/

@[simp] theorem IsRealAut.slashHom_one (one : D.IsRealAut 1) (f : D.holomorphic) :
    one.slashHom k f = f := by
  ext y
  simp [IsRealAut.slashHom_apply, automorphyFactor_one y.2]

/-- The slash operators of weight `k` form a right action: `(f ∣ g) ∣ g' = f ∣ (g g')`. -/
theorem IsRealAut.slashHom_slashHom {g g' : Matrix (Fin n) (Fin n) ℝ} (hg : D.IsRealAut g)
    (hg' : D.IsRealAut g') (f : D.holomorphic) :
    hg'.slashHom k (hg.slashHom k f) = (hg.mul hg').slashHom k f := by
  ext y
  simp only [slashHom_apply, IsMorphism.onDomain, hg'.automorphyFactor_mul y.2, mulVec_mulVec,
    mul_pow, div_div]

/-- A form for a group is a form for each of its subgroups. -/
theorem formSpace_anti (le : Λ ≤ Λ') : D.formSpace Λ' k ≤ D.formSpace Λ k :=
  fun _ ⟨f, hf, eq⟩ => ⟨f, automorphicForms_anti le hf, eq⟩

/-- If `F` is a form of weight `k` for `Λ` and `g` is a rational automorphism, then `F ∣ g` is a
form of weight `k` for every subgroup `Λ'` of `g⁻¹ Λ g`. -/
theorem IsRealAut.slashHom_mem_formSpace {g : GL _ ℚ} (hg : D.IsRealAut (g.1.map (↑)))
    (le : Λ' ≤ conjInto g Λ) (hF : F ∈ D.formSpace Λ k) :
    IsRealAut.slashHom hg k F ∈ D.formSpace Λ' k := by
  obtain ⟨f, hf, eq⟩ := hF
  refine ⟨_, automorphicForms_anti le (hg.slash_mem_automorphicForms_conjInto hf),
    funext fun y => ?_⟩
  rw [IsRealAut.slashHom_apply hg, ← eq]
  rfl

/-- If `F` is a form of level `M` and `g` is a rational automorphism with `N g` and `N g⁻¹`
integral, then `F ∣ g` is a form of the same weight and of level `M N ^ 2`. -/
theorem IsHecke.slashHom_mem_formSpace {g} (hg : D.IsHecke N g)
    (hF : F ∈ D.formSpace (D.congruenceSubgroup M) k) :
    hg.mem.slashHom k F ∈ D.formSpace (D.congruenceSubgroup (M * N ^ 2)) k :=
  hg.mem.slashHom_mem_formSpace (hg.congruenceSubgroup_le_conjInto M) hF

/-- The translates of a form for a normal subgroup `Λ` by integral automorphisms are forms for
`Λ`. -/
theorem slashHom_coe_mem_formSpace [Λ.Normal] (hF : F ∈ D.formSpace Λ k) (γ : D.aut) :
    (isRealAut_coe γ).slashHom k F ∈ D.formSpace Λ k :=
  IsRealAut.slashHom_mem_formSpace (toRat_mem_rationalGroup_iff.2 γ.2) (le_conjInto_toRat γ) hF

/-! ### The action on the cone -/

/-- The action `(y, s) ↦ (g y, s / j(g, y) ^ k)` of a rational automorphism on the cone
`D.domain × ℂˣ`. If `f` has weight `k` under `g`, then `s f(y)` is invariant. -/
def coneAct (k : ℕ) (g : D.rationalGroup) (z : D.domain × ℂˣ) : D.domain × ℂˣ :=
  (g.2.onDomain z.1, z.2 / .mk0 _ (IsRealAut.automorphyFactor_ne_zero g.2 z.1.2) ^ k)

/-- Compose the coefficients of `p` with a real automorphism `g` and divide the variable by the
`k`-th power of the automorphy factor. This applies to the `j`-th coefficient the slash operator of
weight `k j`. -/
theorem IsRealAut.coeff_aeval_map_pullback {g} (hg : D.IsRealAut g) :
    (aeval (C (hg.slashHom k 1) * X) (mapAlgHom hg.pullback p)).coeff j =
      hg.slashHom (k * j) (p.coeff j) := by
  simp [← comp_eq_aeval, slashHom, pow_mul, mul_comm (hg.pullback _), -map_pow]

/-- The action `p ↦ p ∘ g⁻¹` of the rational automorphisms on the polynomials with holomorphic
coefficients, regarded as functions on the cone. On the `j`-th coefficient it is the slash operator
of `g⁻¹` in weight `k j`. -/
def heckeHom (k : ℕ) : D.rationalGroup →* D.holomorphic[X] →ₐ[ℂ] D.holomorphic[X] where
  toFun g := ((aeval (C (IsRealAut.slashHom g⁻¹.2 k 1) * X)).restrictScalars ℂ).comp
    (mapAlgHom g⁻¹.2.pullback)
  map_one' := AlgHom.ext fun p => by
    ext j : 2
    simpa using IsRealAut.coeff_aeval_map_pullback (k := k) (p := p) isRealAut_one
  map_mul' g g' := AlgHom.ext fun p => by
    ext j : 2
    simp [IsRealAut.coeff_aeval_map_pullback, IsRealAut.slashHom_slashHom, map_mul_ratCast,
      -coe_mapAlgHom]

/-- The inverse of `g` acts on the `j`-th coefficient by the slash operator of `g` in weight `k
j`. -/
theorem coeff_heckeHom (g : D.rationalGroup) :
    (heckeHom k g⁻¹ p).coeff j = IsRealAut.slashHom g.2 (k * j) (p.coeff j) := by
  simpa only [inv_inv] using!
    IsRealAut.coeff_aeval_map_pullback (k := k) (j := j) (p := p) g⁻¹⁻¹.2

/-- The inverse of `g` sends `F X ^ j` to `(F ∣ g) X ^ j`, with the slash operator of weight `k
j`. -/
theorem heckeHom_monomial (g : D.rationalGroup) :
    heckeHom k g⁻¹ (monomial j F) = monomial j (IsRealAut.slashHom g.2 (k * j) F) := by
  ext i : 2
  by_cases eq : j = i <;> simp [coeff_heckeHom, eq]

/-- As a function on the cone, the image of `p` under `g⁻¹` is `z ↦ p (g z)`. -/
theorem evalAtCone_heckeHom (g : D.rationalGroup) (z : D.domain × ℂˣ) :
    evalAtCone z (heckeHom k g⁻¹ p) = evalAtCone (coneAct k g z) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial j F =>
    rw [heckeHom_monomial, evalAtCone_monomial, IsRealAut.slashHom_apply g.2]
    simp [coneAct, div_pow, pow_mul, div_mul_eq_mul_div, mul_div_assoc]

/-- If `F` is a form of weight `k j` for `Λ`, each element of `Λ` fixes `F X ^ j`. -/
theorem heckeHom_monomial_eq_self (hF : F ∈ D.formSpace Λ (k * j)) {γ} (hγ : γ ∈ Λ) :
    heckeHom k (autToRational γ) (monomial j F) = monomial j F := by
  rw [← inv_inv γ, map_inv, heckeHom_monomial]
  convert congrArg (monomial j) ((mem_formSpace_iff.1 hF).2 _ (inv_mem hγ))
  congr 1

attribute [irreducible] heckeHom

/-- A holomorphic function that vanishes at all translates of a point `x` by rational automorphisms
is zero. -/
theorem eq_zero_of_eq_zero_on_orbit (x : D.domain)
    (zero : ∀ g : D.rationalGroup, F.1 (g.2.onDomain x) = 0) : F = 0 :=
  -- By real approximation these translates are dense.
  Subtype.ext <| (denseRange_ratAct x).equalizer (RiemannDomain.continuous_holomorphic F)
    continuous_zero (funext zero)

end HermitianDatum
