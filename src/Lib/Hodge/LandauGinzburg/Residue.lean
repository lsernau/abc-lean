import Lib.Analysis.Fourier.WavePacket
import Lib.Hodge.LandauGinzburg.Form
import Lib.Hodge.LandauGinzburg.Operators
import Lib.Projective.Hypersurface.Orbit

/-!
# The action of polynomials on the cohomology of `∂̄ + dF ∧`

This file decides which homogeneous polynomials of degree `d` act as zero on the cohomology of
`D = ∂̄ + dF ∧`. Here `F` is homogeneous of degree `d ≥ 2` and defines a smooth projective
hypersurface, `D` acts on differential forms on `ℂⁿ` with Schwartz coefficients, `ι_i` is the
contraction with `∂/∂x_i`, and `dx = dx_1 ∧ ⋯ ∧ dx_n`.

Multiplication by `ξ` is zero on cohomology if and only if `ξ` is tangent to the `GL_n`-orbit of
`F`, that is, `ξ = ∑ ℓ_i ∂_i F` with linear `ℓ_i` (`forall_mul_mem_range_iff_mem_orbitTangent`). One
direction is the homotopy `∂_i F = D ι_i + ι_i D`. It also removes a compact set without critical
points from the support of `D u`, keeping the coefficient of `dx` in `u` at the origin
(`exists_tsupport_twistedDbar_subset`), so a cut-off of `dx` can be corrected to a closed form `u`.
If `ξ u` is exact, the lowest terms at the origin of the coefficients of `dx` give the `ℓ_i`. This
determines the null vectors of the Hodge metric in `Lib.Hodge.LandauGinzburg.HodgeMetric`.

Reference: Li, Wen, L²-Hodge theory of Landau–Ginzburg models, 2019, Theorems 2.34, 2.40; Fan,
Schrödinger equations, deformation theory and tt*-geometry, arXiv 1107.1290, Theorem 2.63.
-/

open Function MvPolynomial SchwartzMap SchwartzL2 Fermion
open scoped InnerProductSpace Topology

open ContDiff Manifold in
/-- Near a point where it is not zero, a function of temperate growth has an inverse of temperate
growth. -/
theorem temperate.exists_eventually_mul_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : temperate E) {x : E} (ne : f.1 x ≠ 0) :
    ∃ σ : temperate E, ∀ᶠ y in 𝓝 x, f.1 y * σ.1 y = 1 := by
  -- Divide by `f` a bump function `ρ` at `x` whose support contains no zero of `f`.
  have hf : ContDiff ℝ ∞ f.1 := f.2.1
  have near : ∀ᶠ y in 𝓝 x, f.1 y ≠ 0 := hf.continuous.continuousAt.eventually_ne ne
  obtain ⟨ρ, -, support⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.1 near
  have smooth : ContDiff ℝ ∞ fun y ↦ ρ y • (f.1 y)⁻¹ := by
    refine ContMDiff.contDiff (contMDiff_of_tsupport fun y hy ↦ ?_)
    have ne : f.1 y ≠ 0 := support (tsupport_smul_subset_left _ _ hy)
    exact ρ.contMDiffAt.smul (hf.contDiffAt.inv ne).contMDiffAt
  refine ⟨⟨_, ρ.hasCompactSupport.smul_right.hasTemperateGrowth smooth⟩, ?_⟩
  filter_upwards [ρ.eventuallyEq_one, near] with y one ne
  simp [one, ne]

variable {n d : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin n)

/-- Let `F` and `ξ` be complex forms of the same positive degree. If `ξ a = ∑ bᵢ ∂ᵢ F` on `ℂⁿ` for
complex functions `a` and `bᵢ` that are differentiable over `ℝ`, then `a(0) ξ` is tangent to the
`GL_n`-orbit of `F`. -/
theorem MvPolynomial.Form.smul_mem_orbitTangent_of_mul_eq_sum {F ξ : Form ℂ n (d + 1)} {a : E → ℂ}
    {b : Fin n → E → ℂ} (ha : Differentiable ℝ a) (hb : ∀ i, Differentiable ℝ (b i))
    (eq : ∀ y : E, eval y ξ.poly * a y = ∑ i, eval y (pderiv i F.poly) * b i y) :
    a 0 • ξ ∈ F.orbitTangent := by
  -- Compare the terms of degree `d + 1` at the origin. On the line through `y`, `t ^ d` cancels.
  have line (y : E) : (fun t : ℝ ↦ t • (eval y ξ.poly * a (t • y))) =
      fun t ↦ ∑ i, eval y (pderiv i F.poly) * b i (t • y) := by
    have := ha.continuous
    have := fun i ↦ (hb i).continuous
    refine Continuous.ext_on (dense_compl_singleton 0) (by fun_prop) (by fun_prop)
      fun t (ht : t ≠ 0) ↦ ?_
    simpa [← Complex.coe_smul, ξ.isHomogeneous_poly.eval_smul, pow_succ, mul_assoc, ht,
      F.isHomogeneous_poly.pderiv.eval_smul, ← Finset.mul_sum] using eq (t • y)
  -- Differentiate at `t = 0`.
  have slope (y : E) :
      eval y ξ.poly * a 0 = ∑ i, eval y (pderiv i F.poly) * fderiv ℝ (b i) 0 y := by
    have along {c : E → ℂ} (hc : Differentiable ℝ c) :
        HasDerivAt (fun t : ℝ ↦ c (t • y)) (fderiv ℝ c 0 y) 0 := by
      simpa [HasLineDerivAt] using (hc 0).hasFDerivAt.hasLineDerivAt y
    have left := (hasDerivAt_id' 0).fun_smul ((along ha).const_mul (eval y ξ.poly))
    rw [line] at left
    simpa using left.unique (.fun_sum fun i _ ↦ (along (hb i)).const_mul _)
  -- So `a(0) ξ = ∑ (Z x)ᵢ ∂ᵢ F` for the Jacobian matrix `Z` of `b` on `ℝⁿ`. It suffices to check
  -- this identity of polynomials at real points `x`.
  let Z : Matrix _ _ ℂ := .of fun i j ↦ fderiv ℝ (b i) 0 (.single j 1)
  refine ⟨Z, poly_injective <| funext_set _
    (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx ↦ ?_⟩
  choose r hr using fun j ↦ hx j trivial
  let y : E := ∑ j, r j • .single j 1
  have real : y.ofLp = x := _root_.funext (by simp [y, Pi.single_apply, hr])
  have linear (i) : eval x (Z.toMvPolynomial i) = fderiv ℝ (b i) 0 y := by
    simp [Z, y, Matrix.toMvPolynomial, eval_monomial, hr, mul_comm]
  rw [poly_infinitesimalAction]
  simpa [linear, real, mul_comm] using (slope y).symm

namespace LandauGinzburg.SchwartzForm

/-- Multiplication by `∂_i F` is homotopic to zero: it equals `D ι_i + ι_i D`, where `ι_i` is the
contraction with `∂/∂x_i`. -/
theorem twistedDbar_mul_star_wedge_add (F) (i : Fin n) :
    twistedDbar F * star (wedge (.inl i)) + star (wedge (.inl i)) * twistedDbar F =
      mul (polynomialFun (pderiv i F)) :=
  wedge_dotProduct_mul_star_wedge_add (.inl i) <| by
    rintro (_ | _) _ <;> simp [commute_postcomp_mul, commute_postcomp_wirtingerDeriv]

/-- If `ξ` lies in the ideal generated by the partial derivatives of `F` and `u` is `D`-closed, then
`ξ u` is `D`-exact. -/
theorem mul_mem_range {F ξ} {u : SchwartzForm n} (mem : ξ ∈ Ideal.span (Set.range (pderiv · F)))
    (closed : twistedDbar F u = 0) : mul (polynomialFun ξ) u ∈ Set.range (twistedDbar F) := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 mem
  use ∑ i, mul (polynomialFun (a i)) (star (wedge (.inl i)) u)
  simp [← twistedDbar_mul_star_wedge_add, closed, (commute_twistedDbar_mul F _).apply_apply]

/-- The basis index of `dx = dx_1 ∧ ⋯ ∧ dx_n`: every `dx_i` occurs and no `dx̄_i`. So `val u x dx`
is the coefficient of `dx` in the form `u` at the point `x`. -/
local notation "dx" => Sum.isLeft

@[simp] theorem val_star_wedge_dx (x : E) (i u) : val (star (wedge (.inl i)) u) x dx = 0 := by
  simp [← map_star, Matrix.mulVec, dotProduct, ladderOperator]

/-- The coefficient of `dx` in `D w` is that in `dF ∧ w = ∑ ∂_i F dx_i ∧ w`. -/
theorem val_twistedDbar_dx (x : E) (F w) :
    val (twistedDbar F w) x dx = ∑ i, eval x (pderiv i F) * val (wedge (.inl i) w) x dx := by
  -- The terms of `∂̄ w` contain a factor `dx̄_i`, so their coefficient of `dx` is zero.
  simp [twistedDbar, dotProduct, Matrix.mulVec, ladderOperator, Function.eq_update_iff]

/-- **Shrinking the support of `D u` near a point where `∂_i F` is not zero.** Such a point has a
neighbourhood `U` with the following property, where `D = ∂̄ + dF ∧`. Every form `u` can be replaced
by a form `u'`, with the same coefficient of `dx` at the origin, such that `U` is removed from the
support of `D u`. -/
theorem exists_mem_nhds_tsupport_twistedDbar_subset {F} {i : Fin n} {z : E}
    (ne : eval z (pderiv i F) ≠ 0) :
    ∃ U ∈ 𝓝 z, ∀ u : SchwartzForm n, ∃ u' : SchwartzForm n, val u' 0 dx = val u 0 dx ∧
      tsupport (val (twistedDbar F u')) ⊆ tsupport (val (twistedDbar F u)) \ U := by
  -- Let `σ` be inverse to `f = ∂_i F` near the points of `U`. The homotopy gives a form `v` with
  -- `D v = f D u`. Take `u' = u - σ v`.
  let f := polynomialFun (pderiv i F)
  obtain ⟨σ, inverse⟩ := temperate.exists_eventually_mul_eq_one f (x := z) (by simpa [f])
  refine ⟨{x | ∀ᶠ y in 𝓝 x, f.1 y * σ.1 y = 1}, inverse.eventually_nhds, fun u ↦ ?_⟩
  set w := twistedDbar F u
  let v := star (wedge (.inl i)) w
  have closed : twistedDbar F w = 0 := congr($(twistedDbar_mul_self F) u)
  have homotopy : twistedDbar F v = mul f w := by
    simp [f, v, ← twistedDbar_mul_star_wedge_add, closed]
  -- Where `D u` vanishes, so do `σ v` and `D (σ v)`.
  have outside (x) (w_zero : val w =ᶠ[𝓝 x] 0) : val (twistedDbar F (u - mul σ v)) =ᶠ[𝓝 x] 0 := by
    have zero : val (mul σ v) =ᶠ[𝓝 x] 0 := w_zero.mono (by simp +contextual [v, star_wedge])
    simpa using w_zero.sub (val_twistedDbar_eventuallyEq_zero F zero)
  -- Where `f σ = 1`, the form `(1 - f σ) v` vanishes, and so does its differential `f D u'`.
  have inside (x) (one : ∀ᶠ y in 𝓝 x, f.1 y * σ.1 y = 1) :
      val (twistedDbar F (u - mul σ v)) =ᶠ[𝓝 x] 0 := by
    have zero : val (mul (1 - f * σ) v) =ᶠ[𝓝 x] 0 := one.mono (by simp +contextual [smul_smul])
    have eq : twistedDbar F (mul (1 - f * σ) v) = mul f (twistedDbar F (u - mul σ v)) := by
      simp [f, w, homotopy, (commute_twistedDbar_mul F _).apply_apply]
    filter_upwards [one, val_twistedDbar_eventuallyEq_zero F zero] with y one zero
    simpa [eq, left_ne_zero_of_mul_eq_one one, -map_sub] using zero
  exact ⟨u - mul σ v, by simp [v], by grind [notMem_tsupport_iff_eventuallyEq]⟩

/-- **Shrinking the support of `D u` away from the critical points.** Let `C` be a compact set
without critical points of `F`, and `D = ∂̄ + dF ∧`. Every form `u` can be replaced by a form `u'`,
with the same coefficient of `dx` at the origin, such that `C` is removed from the support of
`D u`. -/
theorem exists_tsupport_twistedDbar_subset {F} {C : Set E} (compact : IsCompact C)
    (regular : ∀ x ∈ C, ∃ i, eval x (pderiv i F) ≠ 0) :
    ∀ u : SchwartzForm n, ∃ u' : SchwartzForm n, val u' 0 dx = val u 0 dx ∧
      tsupport (val (twistedDbar F u')) ⊆ tsupport (val (twistedDbar F u)) \ C := by
  -- At each point of `C` some `∂_i F` is not zero. Treat finitely many such neighbourhoods one
  -- after the other.
  refine compact.induction_on ?empty ?mono ?union ?near
  case empty => exact fun u ↦ ⟨u, by simp⟩
  case mono =>
    intro U V le hV u
    obtain ⟨u', same, subset⟩ := hV u
    exact ⟨u', same, subset.trans (Set.sdiff_subset_sdiff_right le)⟩
  case union =>
    intro U V hU hV u
    obtain ⟨u', same, subset⟩ := hU u
    obtain ⟨u'', same', subset'⟩ := hV u'
    exact ⟨u'', same'.trans same, by grind⟩
  case near =>
    intro x hx
    obtain ⟨i, ne⟩ := regular x hx
    obtain ⟨U, near, hU⟩ := exists_mem_nhds_tsupport_twistedDbar_subset ne
    exact ⟨U, nhdsWithin_le_nhds near, hU⟩

variable {F : Form ℂ n (d + 2)} (hF : F.IsSmooth)
include hF

/-- For `F` smooth of degree at least `2` there is a Schwartz form that is closed for
`D = ∂̄ + dF ∧` and whose coefficient of `dx = dx_1 ∧ ⋯ ∧ dx_n` does not vanish at the origin. It
stands for the class of `dx`, which generates the cohomology but does not decay. -/
theorem exists_closed_val_dx_ne_zero :
    ∃ u : SchwartzForm n, val u 0 dx ≠ 0 ∧ twistedDbar F.poly u = 0 := by
  -- Let `u = χ dx` for a bump function `χ`. The form `D u = ∂̄χ ∧ dx` vanishes where `dχ` does.
  let χ : ContDiffBump (0 : E) := default
  let top := EuclideanSpace.single (𝕜 := ℂ) (dx : Fin n ⊕ Fin n → Bool) 1
  let u : SchwartzForm n := bump χ top
  have wedge_top (x i) : val (wedge (.inl i) u) x = 0 :=
    PiLp.ext (by simp [u, val_bump, top, ladderOperator])
  have subset : tsupport (val (twistedDbar F.poly u)) ⊆ tsupport (fderiv ℝ χ) :=
    closure_mono fun x ↦ mt fun constant ↦ val_twistedDbar_eq_zero _
      (by simp [u, val_bump, constant,
        fderiv_smul_const (χ.contDiff.differentiable one_ne_zero x)])
      (wedge_top x)
  -- The support of `dχ` avoids the origin, which is the only critical point.
  have regular (x) (mem : x ∈ tsupport (fderiv ℝ χ)) : ∃ i, eval x (pderiv i F.poly) ≠ 0 := by
    by_contra! critical
    obtain rfl : x = 0 := PiLp.ext (congrFun (eq_zero_of_eval_pderiv hF critical))
    exact notMem_tsupport_iff_eventuallyEq.2 (by simpa using χ.eventuallyEq_one.fderiv) mem
  -- So `u` can be made closed there.
  obtain ⟨u', same, closed⟩ : ∃ u' : SchwartzForm n, val u' 0 dx = val u 0 dx ∧
      tsupport (val (twistedDbar F.poly u')) ⊆
        tsupport (val (twistedDbar F.poly u)) \ tsupport (fderiv ℝ χ) :=
    exists_tsupport_twistedDbar_subset (χ.hasCompactSupport.fderiv ℝ) regular u
  refine ⟨u', ?_, by simpa [Set.sdiff_eq_empty.2 subset, tsupport_eq_empty_iff] using closed⟩
  rw [same]
  simp [u, val_bump, top, χ.eventuallyEq_one.eq_of_nhds]

/-- **The Jacobian ring acts faithfully in the degree of `F`.** Let `F` be smooth of degree at least
`2`, and `ξ` homogeneous of the same degree. Multiplication by `ξ` sends all `D`-closed forms to
`D`-exact forms if and only if `ξ` is tangent to the `GL_n`-orbit of `F`. -/
theorem forall_mul_mem_range_iff_mem_orbitTangent {ξ : Form ℂ n (d + 2)} :
    (∀ u, twistedDbar F.poly u = 0 →
      mul (polynomialFun ξ.poly) u ∈ Set.range (twistedDbar F.poly)) ↔ ξ ∈ F.orbitTangent := by
  constructor
  · intro trivial
    obtain ⟨u, ne, closed⟩ := exists_closed_val_dx_ne_zero hF
    obtain ⟨w, exact⟩ := trivial u closed
    -- Compare the coefficients of `dx` in `ξ u = D w`.
    have smooth (v : SchwartzForm n) : Differentiable ℝ (val v · dx) :=
      (differentiable_piLp 2).1 (val v).differentiable _
    have coefficient (y : E) : eval y ξ.poly * val u y dx =
        ∑ i, eval y (pderiv i F.poly) * val (wedge (.inl i) w) y dx := by
      rw [← val_twistedDbar_dx, exact]
      simp
    exact (F.orbitTangent.smul_mem_iff ne).1
      (Form.smul_mem_orbitTangent_of_mul_eq_sum (smooth _) (fun _ ↦ smooth _) coefficient)
  · rintro ⟨Z, rfl⟩ u
    exact mul_mem_range <| Ideal.mem_span_range_iff_exists_fun.2
      ⟨_, (Form.poly_infinitesimalAction Z).symm⟩

end LandauGinzburg.SchwartzForm
