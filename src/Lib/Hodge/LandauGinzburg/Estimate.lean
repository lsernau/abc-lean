import Lib.Analysis.Fourier.Regularity
import Lib.Hodge.LandauGinzburg.Form
import Lib.Hodge.LandauGinzburg.Operators

/-!
# Ellipticity of `∂̄ + dF ∧`

This file shows that `D_G + D_G'*` is elliptic on Schwartz forms on `ℂⁿ`, uniformly for `G` and `G'`
close to `F` (`exists_isElliptic`). Here `D_G = ∂̄ + dG ∧`, and the form `F` of degree `k + 2`
defines a smooth projective hypersurface. This fact replaces compactness in the Hodge theory of
`Lib.Hodge.LandauGinzburg.HodgeMetric`.

Move a point `z = (x, η)` of phase space to the origin (`SchwartzL2.recentre`): then `x_i` becomes
`x_i + x_i(z)` and `∂/∂x̄_i` becomes `∂/∂x̄_i + π i η_i`. Choose `t` with `(t, t x, t ^ (k + 1) η)`
on the unit sphere. By homogeneity `t ^ (k + 1) D_F` becomes its symbol at `(t x, t ^ (k + 1) η)`,
plus `t` times a bounded family of operators (`boundedFamilies.symbolPairs`). The symbol of
`D_G + D_G'*` has a scalar square `s`, and `t² + s` has no zero on the sphere.

Reference: Fan, Schrödinger equations, deformation theory and tt*-geometry, arXiv 1107.1290,
Theorems 2.40, 2.42; Shubin, Pseudodifferential Operators and Spectral Theory, 2001, §25.
-/

open MvPolynomial Asymptotics SchwartzL2 Filter Topology Complex Metric boundedFamilies
open scoped Real ComplexOrder

namespace LandauGinzburg.SchwartzForm

variable {n k : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "𝒜" => Adjointable (SchwartzForm n)
local notation "𝑚" p:max => mul (polynomialFun p)

/-! ### The symbol -/

/-- The coefficients of the one-form `dF(x) + π i ∑ η_i dx̄_i` at the point `z = (x, η)` of phase
space. -/
noncomputable def symbolCoeff (F : Form ℂ n k) (z : E × E) : Fin n ⊕ Fin n → ℂ :=
  Sum.elim (eval z.1 <| pderiv · F.poly) (π * I * z.2 ·)

@[fun_prop] theorem continuous_symbolCoeff :
    Continuous fun p : Form ℂ n k × E × E ↦ symbolCoeff p.1 p.2 := continuous_pi fun s ↦ by
  cases s <;> simp [symbolCoeff, Form.poly_apply, pderiv_monomial, eval_monomial] <;> fun_prop

/-- At `z = (x, η)` the derivative `∂/∂x̄_i` becomes `∂/∂x̄_i + π i η_i`. -/
theorem recentre_wirtingerDeriv (i : Fin n) (z : E × E) :
    recentre z (wirtingerDeriv (.inr i)) = wirtingerDeriv (.inr i) + (π * I * z.2 i) • (1 : 𝒜) := by
  rw [← re_add_im (z.2 i)]
  simp [wirtingerDeriv, recentre_deriv, PiLp.inner_apply, apply_ite re, -re_add_im]
  module

/-- Let the hypersurface `F = 0` be smooth, and let `G`, `G'` be close to `F`. Then
`t² + ⟪dG'(x), dG(x)⟫ + π² ‖η‖²` has no zero on the unit sphere of the triples `(t, x, η)` in
`ℝ × ℂⁿ × ℂⁿ`. This is the ellipticity of the symbol of `D_G + D_G'*`. -/
theorem eventually_sq_add_dotProduct_ne_zero {F : Form ℂ n (k + 2)} (hF : F.IsSmooth) :
    ∀ᶠ p in 𝓝 (F, F), ∀ w ∈ sphere (0 : ℝ × E × E) 1,
      w.1 ^ 2 + symbolCoeff p.1 w.2 ⬝ᵥ star (symbolCoeff p.2 w.2) ≠ 0 := by
  -- The sphere is compact, so it is enough to treat `G = G' = F`. Both terms are then nonnegative,
  -- so both vanish if their sum does.
  refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun ⟨t, x, η⟩ hw ↦
    ContinuousAt.eventually_ne (by fun_prop) fun zero ↦ ne_of_mem_sphere hw one_ne_zero ?_
  obtain ⟨rfl, symbol_zero⟩ : t = 0 ∧ symbolCoeff F (x, η) = 0 := by
    simpa using
      (add_eq_zero_iff_of_nonneg (mod_cast sq_nonneg t) (dotProduct_self_star_nonneg _)).1 zero
  obtain ⟨critical, η_zero⟩ : (∀ i, eval x (pderiv i F.poly) = 0) ∧ ∀ i, η i = 0 := by
    simpa [symbolCoeff, funext_iff] using symbol_zero
  simpa [PiLp.ext_iff, η_zero] using congrFun (eq_zero_of_eval_pderiv hF critical)

/-! ### Scaling to the unit sphere -/

theorem exists_mem_sphere (z : E × E) : ∃ t : ℝ, (t, t • z.1, t ^ (k + 1) • z.2) ∈ sphere 0 1 := by
  -- The norm is continuous in `t`, zero at `t = 0` and at least one at `t = 1`.
  let N (t : ℝ) := ‖(t, t • z.1, t ^ (k + 1) • z.2)‖
  have between : 1 ∈ Set.Icc (N 0) (N 1) := by simp [N]
  simpa [N] using intermediate_value_univ (f := N) 0 1 (by fun_prop) between

variable (k) in
/-- A number `t` such that `(t, t x, t ^ (k + 1) η)` has norm one. Its inverse measures the size of
`z = (x, η)`, with `x` of weight `1` and `η` of weight `k + 1`. -/
noncomputable def scale (z : E × E) : ℝ := (exists_mem_sphere (k := k) z).choose

local notation "t" => scale (n := n) k
local notation "ω" z:max => (t z • Prod.fst z, t z ^ (k + 1) • Prod.snd z)

theorem scale_mem_sphere (z : E × E) : (t z, ω z) ∈ sphere 0 1 := (exists_mem_sphere z).choose_spec

/-! ### Families of forms

The forms `G j` depend continuously on a parameter `j` in a compact space. Functions and operators
are indexed by the pairs `q = (j, z)` of a parameter and a point of phase space. -/

variable {κ : Type} [TopologicalSpace κ] [CompactSpace κ] {G : κ → Form ℂ n (k + 2)}

local notation "τ" => fun q : κ × E × E ↦ (t (Prod.snd q) : ℂ)

variable (k) in
/-- A continuous function of the parameter and a point of the sphere gives a bounded function of the
parameter and a point of phase space. -/
theorem boundedAtFilter {β : Type} [SeminormedAddCommGroup β] (f : κ → ℝ × E × E → β)
    (hf : ContinuousOn f.uncurry (.univ ×ˢ sphere 0 1) :=
      by exact Continuous.continuousOn (by fun_prop)) :
    BoundedAtFilter ⊤ fun q : κ × E × E ↦ f q.1 (t q.2, ω q.2) :=
  have ⟨C, le⟩ := (isCompact_univ.prod (isCompact_sphere ..)).exists_bound_of_continuousOn hf
  isBigO_of_le' _
    (c := C) fun q ↦ by simpa using le _ (Set.mk_mem_prod trivial (scale_mem_sphere q.2))

theorem boundedAtFilter_scale : BoundedAtFilter ⊤ τ := boundedAtFilter k fun _ w ↦ (w.1 : ℂ)

/-! Write `Y ∼ σ` if the family of operators `Y` has the symbol `σ`: it is `σ + t R`, with `σ` and
`R` bounded. -/

local notation "𝔖" =>
  symbolPairs 𝒜 (boundedAtFilter_scale (κ := κ) (n := n) (k := k)) fun _ ↦ conj_ofReal _
local notation:50 Y " ∼ " σ:50 => Membership.mem 𝔖 (Y, σ)

/-- **The symbol of a polynomial.** Let the coefficients of the polynomial `P j` be continuous
functions of the parameter `j`, and let `t` scale the point `z = (x, η)` of phase space to the unit
sphere (`scale`). Conjugate multiplication by the function `y ↦ P j (t y)` with the shift to `z`
(`recentre`), which gives multiplication by `y ↦ P j (t x + t y)`. Its symbol is the number
`P j (t x)`: the two differ by `t` times a bounded family of operators. -/
theorem recentre_mul_mem_symbolPairs (p : MvPolynomial (Fin n) C(κ, ℂ)) :
    let P (j) := p.map (ContinuousMap.evalAlgHom ℂ ℂ j : _ →+* ℂ)
    (fun (j, z) ↦ recentre z (𝑚 (bind₁ ((t z : ℂ) • X) (P j)))) ∼
      fun (j, z) ↦ eval (ω z).1 (P j) • 1 := by
  -- Symbols add and multiply. So it is enough to treat the coefficients and `t y_i`. The shift
  -- turns `t y_i` into `t x_i + t y_i`: the bounded symbol `t x_i` plus `t` times `y_i`.
  have shifted (i) (z : E × E) : recentre z (𝑚 (X i)) = z.1 i • (1 : 𝒜) + 𝑚 (X i) :=
    (recentre_mul z (g := z.1 i • 1 + polynomialFun (X i)) (by simp)).trans (by simp)
  have coordinate (i) : (τ • fun (_, z) ↦ recentre z (𝑚 (X i))) ∼ fun (_, z) ↦ (ω z).1 i • 1 := by
    refine ⟨smul_mem (boundedAtFilter k fun _ (_, x, _) ↦ x i) (one_mem _),
      _, const_mem (𝑚 (X i)), funext fun (_, z) ↦ ?_⟩
    show (t z : ℂ) • recentre z (𝑚 (X i)) = (ω z).1 i • 1 + (t z : ℂ) • 𝑚 (X i)
    simp [shifted, smul_smul, -Complex.coe_smul]
  induction p using MvPolynomial.induction_on with
  | C a =>
    -- The operator is the scalar `a j`. It is bounded, so it is its own symbol.
    simp only [map_C]
    simpa [C_eq_smul_one] using!
      self_mem_symbolPairs (smul_mem (boundedAtFilter k fun j _ ↦ a j) (one_mem _))
  | add p p' hp hp' => simpa [add_smul] using! add_mem hp hp'
  | mul_X p i hp =>
    -- Both the operator and the symbol of `p X_i` are products of those of `p` and `X_i`.
    simpa [Pi.mul_def, smul_smul, mul_comm (eval₂ _ _ p), -Complex.coe_smul] using!
      mul_mem hp (coordinate i)

attribute [local simp] Prod.fst_sum Prod.snd_sum Finset.smul_sum in
/-- **The symbol of `∂̄ + dG ∧`.** Let the forms `G j` of degree `k + 2` depend continuously on `j`.
Let `t` scale the point `z = (x, η)` of phase space to `ω z = (t x, t ^ (k + 1) η)` (`scale`); `τ`
is `t` as a function of `(j, z)`. The conjugate of `t ^ (k + 1) (∂̄ + dG ∧)` with the shift to `z`
(`recentre`) has as its symbol the exterior multiplication by
`dG(t x) + π i t ^ (k + 1) ∑ η_i dx̄_i`. -/
theorem recentre_twistedDbar_mem_symbolPairs (hG : Continuous G) :
    (τ ^ (k + 1) • fun (j, z) ↦ recentre z (twistedDbar (G j).poly)) ∼
      fun (j, z) ↦ wedge ⬝ᵥ (symbolCoeff (G j) (ω z) · • 1) := by
  -- It is enough to find the symbols of the coefficients `∂_i G` and `∂/∂x̄_i`: multiply them by
  -- `dx_i ∧` and `dx̄_i ∧`, which the shift fixes, and add.
  let A (j) := Sum.elim (fun i ↦ 𝑚 (pderiv i (G j).poly)) (wirtingerDeriv <| .inr ·)
  suffices coeff : ∀ s, (τ ^ (k + 1) • fun (j, z) ↦ recentre z (A j s)) ∼
      fun (j, z) ↦ symbolCoeff (G j) (ω z) s • 1 by
    have shifted (j z) :
        recentre z (twistedDbar (G j).poly) = ∑ s, wedge s * recentre z (A j s) := by
      simp [A, twistedDbar, dotProduct, recentre_postcomp]
    convert sum_mem fun s (_ : s ∈ Finset.univ) ↦
      mul_mem (self_mem_symbolPairs (const_mem (wedge s))) (coeff s) using 1
    simp [Prod.ext_iff, funext_iff, shifted, dotProduct]
  rintro (i | i)
  · -- `∂_i G` is a form of degree `k + 1`, so `t ^ (k + 1) ∂_i G (y) = ∂_i G (t y)`. Its
    -- coefficients are continuous in the parameter.
    have scaled (j) (c : ℂ) :
        bind₁ (c • X) (pderiv i (G j).poly) = c ^ (k + 1) • pderiv i (G j).poly := by
      simpa [smul_eq_C_mul, Pi.smul_def] using
        (G j).isHomogeneous_poly.pderiv.aeval_smul_eq_pow_mul (C c) X
    let family : Form C(κ, ℂ) n (k + 2) := fun α ↦ ⟨(G · α), by fun_prop⟩
    have member (j) : (pderiv i family.poly).map (ContinuousMap.evalAlgHom ℂ ℂ j : _ →+* ℂ) =
        pderiv i (G j).poly := by
      rw [← pderiv_map, Form.map_poly]
      rfl
    simpa only [member, scaled, map_smul] using! recentre_mul_mem_symbolPairs (pderiv i family.poly)
  · -- Here `t ^ (k + 1) (∂/∂x̄_i + π i η_i)` is `π i t ^ (k + 1) η_i` plus `t` times
    -- `t ^ k ∂/∂x̄_i`.
    refine ⟨smul_mem (boundedAtFilter k fun _ (_, _, η) ↦ π * I * η i) (one_mem _), _,
      smul_mem (boundedAtFilter k fun _ w ↦ (w.1 : ℂ) ^ k) (const_mem (wirtingerDeriv (.inr i))),
      funext fun q ↦ ?_⟩
    simp [A, symbolCoeff, recentre_wirtingerDeriv, -Complex.coe_smul]
    module

/-! ### Ellipticity -/

/-- **Ellipticity.** For `G`, `G'` close to a smooth form `F` of degree at least `2`, the operators
`D_G + D_G'*` are elliptic, uniformly in `G` and `G'`, where `D_G = ∂̄ + dG ∧`. -/
theorem exists_isElliptic {F : Form ℂ n (k + 2)} (hF : F.IsSmooth) : ∃ N ∈ 𝓝 (F, F),
    IsElliptic (N.domRestrict fun p ↦ twistedDbar p.1.poly + star (twistedDbar p.2.poly)) := by
  -- Let `s` be the square of the symbol. Take a compact neighbourhood `N` on which `t² + s` has no
  -- zero, as a space of parameters for `G` and `G'`.
  obtain ⟨N, hN, ne, compact⟩ := local_compact_nhds (eventually_sq_add_dotProduct_ne_zero hF)
  have := isCompact_iff_compactSpace.1 compact
  let G (j : N) := j.1.1
  let G' (j : N) := j.1.2
  let c (q : N × E × E) : ℂ := t q.2
  let Y (q : N × E × E) :=
    recentre q.2 (twistedDbar (G q.1).poly + star (twistedDbar (G' q.1).poly))
  -- The symbol of `D_G` is exterior multiplication by a constant one-form.
  let σ (G : N → Form ℂ n (k + 2)) (q : N × E × E) : 𝒜 :=
    wedge ⬝ᵥ (symbolCoeff (G q.1) (ω q.2) · • 1)
  have symbol : (c ^ (k + 1) • Y, σ G + star (σ G')) ∈
      symbolPairs 𝒜 (boundedAtFilter_scale (k := k)) (by simp) := by
    -- Add the pair for `D_G` and the adjoint of the pair for `D_G'`.
    have left := recentre_twistedDbar_mem_symbolPairs (G := G) (by fun_prop)
    have right := recentre_twistedDbar_mem_symbolPairs (G := G') (by fun_prop)
    convert add_mem left (star_mem right) using 1
    simp [Prod.ext_iff, funext_iff, c, Y, σ, map_star]
  -- By the Clifford relation the square of the symbol is the number `s`.
  let s (j) (z : E × E) : ℂ := symbolCoeff (G j) z ⬝ᵥ star (symbolCoeff (G' j) z)
  have square : (σ G + star (σ G')) ^ 2 = (fun q : N × E × E ↦ s q.1 (ω q.2)) • 1 := by
    refine funext fun _ ↦ (wedge_dotProduct_add_star_sq ?_ ?_).trans ?_
    · simp [Commute.smul_right]
    · simp [Commute.smul_right]
    · simp [s, dotProduct, smul_smul, add_smul, Finset.sum_smul, mul_comm]
  -- The inverse `p` of `t² + s` is bounded on the sphere.
  let p (j) (w : ℝ × E × E) := (w.1 ^ 2 + s j w.2)⁻¹
  have inverse : BoundedAtFilter ⊤ fun q : N × E × E ↦ p q.1 (t q.2, ω q.2) :=
    boundedAtFilter k p (.inv₀ (Continuous.continuousOn (by fun_prop)) fun w hw ↦ ne w.1.2 _ hw.2)
  have cancel (q : N × E × E) : p q.1 (t q.2, ω q.2) * (t q.2 ^ 2 + s q.1 (ω q.2)) = 1 :=
    inv_mul_cancel₀ (ne q.1.2 _ (scale_mem_sphere q.2))
  -- The function `t ^ (k + 1) ‖z‖` is bounded, as `t ^ (k + 1) z = (t ^ k (t x), t ^ (k + 1) η)`.
  have norm_eq (z : E × E) : ‖(t z ^ (k + 1) * ‖z‖ : ℂ)‖ = ‖(t z ^ k • (ω z).1, (ω z).2)‖ := by
    simp [smul_smul, ← pow_succ, ← Prod.smul_mk, norm_smul, -Prod.norm_mk]
  have bounded : BoundedAtFilter ⊤ (c ^ (k + 1) * fun q ↦ (‖q.2‖ : ℂ)) :=
    .trans (isBigO_of_le _ fun q ↦ (norm_eq q.2).le)
      (boundedAtFilter k fun _ w ↦ (w.1 ^ k • w.2.1, w.2.2))
  exact ⟨N, hN, exists_parametrix symbol square inverse (funext cancel) bounded⟩

end LandauGinzburg.SchwartzForm
