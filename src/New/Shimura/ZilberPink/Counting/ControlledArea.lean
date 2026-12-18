import Lib.Analysis.Integral.AreaFormula
import Lib.Analysis.Normed.Auerbach
import Lib.Khovanskii.Rolle

/-!
# Counting solutions on an average fibre by the area formula

This is the first file of `Counting`, the point count in the Pila–Zannier proof of Zilber–Pink (step
16 of the overview, *Large orbits*; the main theorem is in `ZilberPink.Main`). The count uses no
o-minimality, because the bounds must be effective, depend on `V` through its degree only, and be
powers of `log T` for complexity `T`. A reader who accepts such a form of the theorems of
Peterzil–Starchenko and Pila–Wilkie needs only the main statements of `TameOnSiegelSet` and
`Incidence`. A *Khovanskii chain* is a family of real functions, like a Pfaffian chain, whose
polynomial systems have few *regular* solutions, those with invertible Jacobian
(`Lib.Khovanskii.Basic`). Definable sets are replaced by *tame limits*, sets approximated by images
of zero sets in chains (`Lib.Khovanskii.LimitSet`). The folder counts optimal points in such sets
(main theorem in `Incidence`) and shows that the uniformising map of a Shimura variety gives such
sets (main theorem in `TameOnSiegelSet`). Read `ControlledArea` and `LinearSystem`, which enlarge
chains; `FirstCrossing`, `SubspaceApproximation`, `Hypersurface`, `SemiRational`, `TameMap` and
`Incidence`, the count; then `MovingForm`, `ControlledSolution`, `MovingChart`, `CuspParameter`,
`QuotientsOfForms`, `TameNearCusp` and `TameOnSiegelSet`.

This file lets `LinearSystem` adjoin a period matrix `G x` to a chain. It solves a linear system
`dG = G Ω`, which need not be triangular, so Khovanskii's theorem on Pfaffian chains does not apply.
Nor can every such solution be adjoined: a rotation matrix is one, and `sin t = 0` has infinitely
many regular solutions. Instead, add unknown matrices `P`, `u` and put `Φ = G x * P`. On a fibre
`Φ = n`, with `n` near `1`, the equation `u * P = n` forces `u = G x`. So a system in `x` and `G x`
becomes a system in `x` and `u`, with as many solutions on every fibre, and it is enough to bound
their number on one fibre. Main result
(`HasPolyFibers.exists_forall_encard_regularFiber_le`): if the fibres of `Φ` have polynomial tangent
spaces, `Φ` is controlled near `o` (`IsControlled`) and `df` is polynomial, then for some `y` near
`o` all systems `Φ = y`, `f = t` have few regular solutions, because this is so on average over `y`.
Rolle's argument replaces the equations of `f`, one at a time, by polynomial ones whose right sides
are averaged too. The area formula then turns the mean into the integral of a Jacobian, which
control bounds by Jacobians of polynomial maps.

## Bounds

Bounds are terms of a growth scale `σ` (`GrowthScale`): `σ s` bounds degrees and counts, `σ.dim s`
dimensions, and `σ s ^ σ.dim s ≤ σ (s + 1)`, `2 σ.dim s ≤ σ.dim (s + 1)`. In
`IsKhovanskiiChain 𝒢 d c` differentiation raises degrees by at most the *degree* `d`, and systems of
degree `σ u ≥ d` in at most `σ.dim u` variables have at most `σ (u + c)` regular solutions; `c` is
the *format*. For data at most `X`,
with dimensions and format at most `n`, take `s = n` in the scale `slowest.polySameDim X`, where
`σ.dim s = 2 ^ (s + 1)` and `σ s = (X + 2) ^ (σ.dim s ^ s)`. Then `σ (s + c + 30)` is at most
a power of `X + 2` whose exponent depends only on `n`. The hypothesis `σ.DimAbsorbs f` says that
`x ≤ σ.dim s` gives `f x ≤ σ.dim (s + 1)`. It enlarges only the exponents: `𝒮.polySameDim X` has
it for `f = (2 ^ ·)`, and each of its terms is polynomial in `X`.

## Glossary

* `IsPoly 𝒢 d f`, `HasPolyDeriv 𝒢 d f`: `f`, or `df`, is a polynomial of degree at most `d` in `𝒢`
  and the coordinates.
* `HasPolyFibers 𝒢 d Φ`: the kernel of `dΦ` at `x` is that of a matrix polynomial in `𝒢` and `x`, as
  for `Φ (a, u) = exp (-a) u` with `du - u da`.
* `IsControlled`: a map `g ∘ ψ` with `ψ` polynomial, where `ψ` and `dg` are bounded wherever the
  value is near a given point.
* `IsApproxCombination`: a vector is, up to `O(2 ^ (-κ))`, a bounded combination of `κ + 1` vectors.
* `timeScale`: zero and the powers of two by which time is rescaled in a Taylor expansion.
* *share* (`IsShare K`): a subfamily that holds at least the proportion `1 / K` of a finite family.
* `IsConfinedTo`: each curve on which the parameter of a point moves runs in one of given sets.
* `IsTameOn`: the pairs `(x, c θ x)` over a set (`tautologicalLines`) are a tame limit.
* `CutsOutSubdomain`: a subspace of a rational subalgebra with a subdomain of small dimension.
* `movingForm`: a sum `(F, T)` of forms, with values a matrix `F` and numbers `T₀, T₁, …`, whose
  coefficients depend on the *depths* `t`, which are like `Im τ`.
* `IsUnipotentExp`: a homomorphism `t ↦ exp (∑ t_j N_j)` whose series stops after the square.
* `CuspChart`: the data that describe points near a cusp by `t` and the *ratios* `w_i = T_i / T₀`.
* `point`: the point of given depths and ratios; its *foot* is its translate back to depth zero.
* `frame`, `connection`: the matrix `G = F / T₀` and its logarithmic derivative `G⁻¹ dG`.
* `boundedFactor`: the matrix `C` near `1` such that `G` is a unipotent translation times `C`.
* `quotient`, `quotientFamily`: a form of weight `k d` divided by `T₀ ^ d`; all these, with
  degree `d`.
* `cuspParam`: depths and ratios as functions of free real parameters.
-/

open Set Function MeasureTheory Module Metric Filter
open scoped ENNReal

namespace Khovanskii

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Φ : E → V} {𝒢 : FunctionFamily E} {d e n D N : ℕ} {o : V}

/-- The map `Φ : E → V` is *controlled* near `o`, with bound `d`: it factors as `g ∘ ψ` through a
space of dimension at most `d`, with `ψ` a polynomial of degree at most `d` in `𝒢`,
and wherever `Φ x` is within `1 / 2` of `o`, both `ψ x` and the derivative of `g` there
have norm at most `d`. Then minors of `dψ` bound the Jacobian of `Φ`. A polynomial map of degree
at most `d ≥ dim V` is controlled near zero, with `g = id`. The case that matters is
`Φ (x, P) = G x * P` near `o = 1`, for a period matrix `G` near a cusp and a variable matrix `P`
(`ControlledSolution`). -/
inductive IsControlled (𝒢 : FunctionFamily E) (d : ℕ) (o : V) (Φ : E → V) : Prop
  /-- A factorisation `Φ = g ∘ ψ` through `F` with these bounds controls `Φ`. -/
  | comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (ψ : E → F) (g : F → V) (dim : finrank ℝ F ≤ d) (poly : IsPoly 𝒢 d ψ)
    (eq : Φ = g ∘ ψ) (near : ∀ x, Φ x ∈ ball o 2⁻¹ →
      ‖ψ x‖ ≤ d ∧ ∃ M : F →L[ℝ] V, ‖M‖ ≤ d ∧ HasFDerivAt g M (ψ x))

theorem IsControlled.mono (control : IsControlled 𝒢 d o Φ) (le : d ≤ e) :
    IsControlled 𝒢 e o Φ := by
  obtain ⟨ψ, g, dim, poly, eq, near⟩ := control
  refine .comp ψ g (by omega) (poly.mono le) eq fun x mem => ?_
  grw [← le]
  exact near x mem

/-- Control is preserved by pull-back along a linear map. -/
theorem IsControlled.comap {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (control : IsControlled 𝒢 d o Φ) (π : X →L[ℝ] E) :
    IsControlled (comap π 𝒢) d o fun x => Φ (π x) := by
  obtain ⟨ψ, g, dim, poly, rfl, near⟩ := control
  exact .comp (ψ ∘ π) g dim (poly.comap π) rfl fun x => near (π x)

/-- If `Φ` is controlled near `o` with bound `d` and `h` is a polynomial of degree at most `e > d`,
then the pair `(Φ, h)` is controlled near `(o, 1 / 2)` with bound `e`. -/
theorem IsControlled.prodMk (control : IsControlled 𝒢 d o Φ) {h : E → ℝ} (hh : IsPoly 𝒢 e h)
    (lt : d < e) : IsControlled 𝒢 e (o, 2⁻¹) fun x => (Φ x, h x) := by
  -- If `Φ = g ∘ ψ`, then the pair is `g × id` of the pair `(ψ, h)`.
  obtain ⟨ψ, g, dim, poly, eq, near⟩ := control
  have one_le : (1 : ℝ) ≤ e := mod_cast Nat.one_le_of_lt lt
  refine .comp (fun x => (ψ x, h x)) (Prod.map g id) (dim := by simpa using dim.trans_lt lt)
    ((poly.mono lt.le).prodMk hh) (eq ▸ rfl) fun x mem => ?_
  obtain ⟨leaf, level⟩ : Φ x ∈ ball o 2⁻¹ ∧ h x ∈ ball 2⁻¹ 2⁻¹ := (ball_prod_same ..).ge mem
  obtain ⟨ψ_le, M, M_le, deriv⟩ := near x leaf
  have h_le : ‖h x‖ ≤ e := (norm_lt_of_mem_ball level).le.trans (one_le.trans_eq' (by norm_num))
  -- The derivative of `g × id` is `M × id`.
  have product (v : _ × ℝ) : ‖(M v.1, v.2)‖ ≤ e * ‖v‖ :=
    max_le (by grw [M.le_opNorm, M_le, norm_fst_le, lt]) (by grw [← one_le, norm_snd_le v, one_mul])
  have norm_le : ‖M.prodMap (.id ℝ ℝ)‖ ≤ e :=
    ContinuousLinearMap.opNorm_le_bound _ e.cast_nonneg product
  exact ⟨max_le (by grw [ψ_le, lt]) h_le, _, norm_le, deriv.prodMap (_, h x) (hasFDerivAt_id _)⟩

variable [FiniteDimensional ℝ V]

variable (V d) in
/-- A bound of Cauchy–Binet type. There are `(dim F) ^ dim V` linear maps `T j : F → V` of norm at
most `d dim V` with `|det (M ∘ Q)| ≤ ∑ j, |det (T j ∘ Q)|` for all linear `Q : V → F` and all `M :
F → V` of norm at most `d`. -/
theorem exists_abs_det_comp_le_sum_abs_det_comp (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ T : (Fin (finrank ℝ V) → Fin (finrank ℝ F)) → F →L[ℝ] V, (∀ j, ‖T j‖ ≤ finrank ℝ V * d) ∧
      ∀ (Q : V →L[ℝ] F) (M : F →L[ℝ] V), ‖M‖ ≤ d → |(M ∘L Q).det| ≤ ∑ j, |(T j ∘L Q).det| := by
  -- In Auerbach bases, each coordinate of `T j` is `d` times a coordinate on `F`.
  obtain ⟨b, norm_b, coord_b⟩ := exists_basis_norm_repr_le (𝕜 := ℝ) (E := V) rfl
  obtain ⟨c, norm_c, coord_c⟩ := exists_basis_norm_repr_le (𝕜 := ℝ) (E := F) rfl
  let T (j : Fin (finrank ℝ V) → _) : F →L[ℝ] V :=
    (∑ a, ((d : ℝ) • c.coord (j a)).smulRight (b a)).toContinuousLinearMap
  have T_le (j) : ‖T j‖ ≤ finrank ℝ V * d := (T j).opNorm_le_bound (by positivity) fun v => by
    have term (a) : ‖(d * c.repr v (j a)) • b a‖ ≤ d * ‖v‖ := by
      grw [norm_smul, norm_mul, norm_b, coord_c, Real.norm_of_nonneg (by positivity), mul_one]
    simpa [T, mul_assoc] using norm_sum_le_of_le .univ fun a _ => term a
  refine ⟨T, T_le, fun Q M le => ?_⟩
  -- By the Cauchy–Binet formula, `det (N ∘ Q)` is a combination of the maximal minors `Δ j` of
  -- `Q`. For `N = M` the coefficients are products of numbers at most `d`.
  let Δ (j : _ → _) := ((Q.toLinearMap.toMatrix b c).submatrix j id).det
  have expand (N : F →L[ℝ] V) : (N ∘L Q).det = ∑ j, (∏ a, b.repr (N (c (j a))) a) * Δ j := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, ← Matrix.det_transpose]
    simp [LinearMap.toMatrix_comp b c b, Matrix.det_mul_eq_sum, LinearMap.toMatrix_apply c, Δ,
      ← Matrix.transpose_submatrix]
  have coeff_eq (j a v) : b.repr (T j v) a = d * c.repr v (j a) := by
    simp [T, Finsupp.single_apply]
  have coeff_le (a l) : |b.repr (M (c l)) a| ≤ d := by
    grw [← Real.norm_eq_abs, coord_b, M.le_opNorm, le, norm_c, mul_one]
  calc |(M ∘L Q).det| = |∑ j : _ → _, (∏ a, b.repr (M (c (j a))) a) * Δ j| := by rw [expand]
    _ ≤ ∑ j : _ → _, (∏ _a : Fin (finrank ℝ V), (d : ℝ)) * |Δ j| := by
        grw [Finset.abs_sum_le_sum_abs]
        gcongr with j
        grw [abs_mul, Finset.abs_prod, coeff_le]
    _ = ∑ j, |(T j ∘L Q).det| := by
        -- For `N = T j` only the minor `Δ j` occurs.
        simp [expand, coeff_eq, Finsupp.single_apply, Finset.prod_ite_zero, ← funext_iff]

variable [FiniteDimensional ℝ E]

section Area

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
  (hΦ : Differentiable ℝ Φ)
include hΦ

/-- **Area formula.** The integral over `S` of the number of regular preimages under `Φ` is the
integral of the absolute Jacobian determinant over the preimage of `S`. The isomorphism `e`
identifies source and target, so that the determinant is defined. -/
theorem setLIntegral_encard_regularFiber_eq {S : Set V} (hS : MeasurableSet S) (e : V ≃L[ℝ] E) :
    ∫⁻ y in S, (regularFiber Φ y).encard ∂μ =
      ∫⁻ x in Φ ∘ e ⁻¹' S, .ofReal |(fderiv ℝ (Φ ∘ e) x).det| ∂μ := by
  have smooth : Differentiable ℝ (Φ ∘ e) := hΦ.comp e.differentiable
  have preimage : MeasurableSet (Φ ∘ e ⁻¹' S) := smooth.continuous.measurable hS
  calc _ = ∫⁻ y, (Φ ∘ e ⁻¹' S ∩ Φ ∘ e ⁻¹' {y}).encard ∂μ := by
        -- By Sard's theorem almost every fibre consists of regular points.
        rw [← lintegral_indicator hS]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_forall_bijective_fderiv μ hΦ e.toLinearEquiv.finrank_eq.symm] with y hy
        have fibre : Φ ∘ e ⁻¹' S ∩ Φ ∘ e ⁻¹' {y} =
            e ⁻¹' {x ∈ regularFiber Φ y | y ∈ S} := by grind [regularFiber]
        rw [fibre, encard_preimage_of_bijective e.bijective]
        by_cases mem : y ∈ S <;> simp [mem]
    _ = _ := by
        simpa only [mul_one, ENNReal.tsum_set_one] using
          (lintegral_tsum_fiber μ (G := fun _ => 1) (fun x _ => smooth x) measurable_const
            preimage.nullMeasurableSet).2

/-- **Comparison of areas.** Let `Φ` be a differentiable map between spaces of dimension `n`,
controlled near `o` with bound `D`. Let systems of degree `D` have at most `N` regular
solutions. Then the mean number of regular preimages under `Φ`, over the ball of radius
`1 / 2` about `o`, is at most `N (2 D³ n) ^ n`. -/
theorem IsControlled.setLIntegral_encard_regularFiber_le (control : IsControlled 𝒢 D o Φ)
    (h𝒢 : IsNoetherianChain 𝒢 d) (dim_E : finrank ℝ E = n) (dim_V : finrank ℝ V = n)
    (few : ∀ H : E → E, IsPoly 𝒢 D H → ∀ y, (regularFiber H y).encard ≤ N) :
    ∫⁻ y in ball o 2⁻¹, (regularFiber Φ y).encard ∂μ ≤
      (N * (2 * D ^ 3 * n) ^ n : ℕ) * μ (ball o 2⁻¹) := by
  -- The Jacobian of `Φ` is at most the sum of those of at most `D ^ n` maps `T j ∘ ψ`, with
  -- values in a ball `B` that is `2 D² n` times as wide.
  obtain @⟨F, _, _, _, ψ, g, dim_F, poly, eq, near⟩ := control
  let e : V ≃L[ℝ] E := .ofFinrankEq (by omega)
  obtain ⟨T, T_le, det_le⟩ := exists_abs_det_comp_le_sum_abs_det_comp V D F
  let B := closedBall (0 : V) (2 * D ^ 2 * n * 2⁻¹)
  let S := Φ ∘ e ⁻¹' ball o 2⁻¹
  let J (f : E → V) (x) := ENNReal.ofReal |(fderiv ℝ (f ∘ e) x).det|
  have maps (j) : S ⊆ (T j ∘ ψ) ∘ e ⁻¹' B := fun x hx => show T j (ψ (e x)) ∈ B by
    grw [mem_closedBall_zero_iff, (T j).le_opNorm, T_le, (near _ hx).1, dim_V]
    linarith
  have jacobian_le (x) (hx : x ∈ S) : J Φ x ≤ ∑ j, J (T j ∘ ψ) x := by
    obtain ⟨-, M, M_le, deriv⟩ := near _ hx
    obtain ⟨Q, inner⟩ := (h𝒢.differentiable poly).comp e.differentiable x
    calc _ = .ofReal |(M ∘L Q).det| := by simp only [J, eq, comp_assoc, (deriv.comp x inner).fderiv]
      _ ≤ ∑ j, .ofReal |(T j ∘L Q).det| := by
          grw [det_le Q M M_le, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      _ = ∑ j, J (T j ∘ ψ) x := by
        simp [J, comp_assoc, ((T _).hasFDerivAt.comp x inner).fderiv]
  -- These maps are polynomial, so their areas are small.
  have linear (j) : IsPoly 𝒢 D (T j ∘ ψ) := poly.map (T j).toLinearMap
  have measurable (j) : Measurable (J (T j ∘ ψ)) :=
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)).abs.ennreal_ofReal
  have count_le (j y) : (regularFiber (T j ∘ ψ) y).encard ≤ N := by
    rw [← regularFiber_comp e.toLinearEquiv]
    exact few _ ((linear j).map e.toLinearMap) _
  have area_le (j) : ∫⁻ x in S, J (T j ∘ ψ) x ∂μ ≤ N * μ B := by
    grw [lintegral_mono_set (maps j), ← setLIntegral_encard_regularFiber_eq μ
      (h𝒢.differentiable (linear j)) measurableSet_closedBall, count_le, setLIntegral_const,
      ENat.toENNReal_coe]
  have scale : μ B = (2 * D ^ 2 * n) ^ n * μ (ball o 2⁻¹) := by
    rw [μ.addHaar_closedBall _ (by positivity), μ.addHaar_ball_of_pos o (by positivity),
      ← mul_assoc, mul_pow, ENNReal.ofReal_mul (by positivity), dim_V]
    norm_cast
  calc _ = ∫⁻ x in S, J Φ x ∂μ := setLIntegral_encard_regularFiber_eq μ hΦ measurableSet_ball e
    _ ≤ ∑ j, ∫⁻ x in S, J (T j ∘ ψ) x ∂μ := by
        simpa (disch := fun_prop) only [lintegral_finsetSum] using
          setLIntegral_mono (by fun_prop) jacobian_le
    _ ≤ finrank ℝ F ^ n * (N * μ B) := by
        grw [area_le]
        simp [dim_V]
    _ ≤ _ := by
        grw [scale, dim_F]
        push_cast
        exact le_of_eq (by ring)

end Area

/-! ### The average fibre

From here on `Φ` maps to `W`, and `V` is the target of the further equations `f`. -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {Φ : E → W}
  {f : E → V} {o : W}

variable (Φ f) in
/-- The largest number of regular solutions of a system `Φ = y`, `f = t`, as `t` varies. This is the
function of `y` that is averaged. -/
noncomputable def maxRegularCount (y : W) : ℝ≥0∞ :=
  ⨆ t, (regularFiber (fun x => (Φ x, f x)) (y, t)).encard

/-- The largest number of regular solutions is measurable, as it is lower semicontinuous. -/
theorem measurable_maxRegularCount [MeasurableSpace W] [BorelSpace W] (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 1 f) : Measurable (maxRegularCount Φ f) :=
  (lowerSemicontinuous_iSup fun _ =>
    (lowerSemicontinuous_encard_regularFiber (hΦ.prodMk hf)).comp (by fun_prop)).measurable

-- Both `df` and the tangent spaces of the fibres of `Φ` have degree `d` in a Noetherian chain of
-- degree `d` on a space of dimension `n`. The map `Φ` is controlled near `o` with bound `d`, and
-- systems of degree `D` have at most `N` regular solutions.
variable (hΦ : HasPolyFibers 𝒢 d Φ) (h𝒢 : IsNoetherianChain 𝒢 d) (hf : HasPolyDeriv 𝒢 d f)
  (control : IsControlled 𝒢 d o Φ) (dim_E : finrank ℝ E = n)
  (few : ∀ H : E → E, IsPoly 𝒢 D H → ∀ y, (regularFiber H y).encard ≤ N)
include hΦ h𝒢 hf control dim_E few

/-- **Few regular solutions on average.** Let `f` have `k` components and `Φ` have `n - k`. Then the
mean, over `y` within `1 / 2` of `o`, of the largest number of regular solutions of a system
`Φ = y`, `f = t` is at most `N (2 D³ n) ^ n`, provided that `D ≥ (2 n + 3) ^ k (d + 1)`:
replacing one equation by Rolle's argument multiplies the degree by `2 n + 3`. -/
theorem HasPolyFibers.setLIntegral_maxRegularCount_le [MeasurableSpace W] [BorelSpace W]
    (μ : Measure W) [μ.IsAddHaarMeasure] {k} (degree : (2 * n + 3) ^ k * (d + 1) ≤ D)
    (dim_V : finrank ℝ V = k) (dim_W : finrank ℝ W + k = n) :
    ∫⁻ y in ball o 2⁻¹, maxRegularCount Φ f y ∂μ ≤
      (N * (2 * D ^ 3 * n) ^ n : ℕ) * μ (ball o 2⁻¹) := by
  -- Induction on `k`. Rolle's argument replaces one equation of `f` by a polynomial equation with a
  -- generic right side, which joins `Φ`. For `k = 0` the comparison of areas applies.
  induction k generalizing V W d with
  | zero =>
    have : Subsingleton V := finrank_zero_iff.1 dim_V
    let : Unique V := uniqueOfSubsingleton 0
    simp only [maxRegularCount, ← regularFiber_comp (V := W × V) .prodUnique, ciSup_unique]
    exact (control.mono (by grind)).setLIntegral_encard_regularFiber_le μ hΦ.differentiable h𝒢
      dim_E dim_W few
  | succ k ih =>
    -- Split `f` into `k` components `f₁` and a last one. On the fibres of `(Φ, f₁)`, which are
    -- curves, replace the last one by polynomials `h r`.
    let e : V ≃L[ℝ] (Fin k → ℝ) × ℝ := .ofFinrankEq (by simpa)
    let f₁ (x) := (e (f x)).1
    have hf₁ : HasPolyDeriv 𝒢 d f₁ := hf.map (.fst .. ∘L e.toContinuousLinearMap)
    have curves : HasPolyFibers 𝒢 d fun x => (Φ x, f₁ x) := hΦ.prodMk (hf₁.hasPolyFibers h𝒢)
    obtain ⟨h, poly, rolle⟩ := curves.exists_encard_regularFiber_le_liminf h𝒢
      (by simp [dim_E, ← dim_W, add_assoc]) (hf.map (.snd .. ∘L e.toContinuousLinearMap))
    let count (r) := maxRegularCount (fun x => (Φ x, h r x)) f₁
    have traded (y t) : (regularFiber (fun x => (Φ x, f x)) (y, t)).encard ≤
        liminf (fun r => ∫⁻ η in Ioo 0 1, count r (y, η)) atTop := by
      -- Regroup the equations before and after the replacement.
      rw [← regularFiber_comp (.prodCongr (.refl ℝ W) e.toLinearEquiv ≪≫ₗ
        (LinearEquiv.prodAssoc ..).symm)]
      refine (rolle (y, (e t).1) (e t).2).trans <| liminf_le_liminf <| .of_forall fun r =>
        lintegral_mono fun η => le_iSup_of_le (e t).1 ?_
      rw [regularFiber_swap]
    -- Induction applies to the map `(Φ, h r)` and the equations `f₁`, with a larger degree `d'`.
    rw [dim_E] at poly
    let d' := 2 * (d + n * d) + 2 + d
    have le : d ≤ d' := le_add_self
    replace degree : (2 * n + 3) ^ k * (d' + 1) ≤ D := by
      grw [← degree, pow_succ, mul_assoc, show d' + 1 ≤ (2 * n + 3) * (d + 1) by grind]
    have fibers (r) : HasPolyFibers 𝒢 d' fun x => (Φ x, h r x) :=
      (hΦ.mono le).prodMk (((poly r).hasPolyDeriv h𝒢).hasPolyFibers h𝒢)
    have controlled (r) : IsControlled 𝒢 d' (o, 2⁻¹) fun x => (Φ x, h r x) :=
      control.prodMk ((poly r).mono le_self_add) (by omega)
    have mean (r) : ∫⁻ z in ball (o, 2⁻¹) 2⁻¹, count r z ∂μ.prod volume ≤ _ :=
      ih (fibers r) (h𝒢.mono le) (hf₁.mono le) (controlled r) (μ.prod volume) degree
        (dim_V := by simp) (dim_W := by simpa [add_right_comm, add_assoc] using dim_W)
    -- The pairs `(y, η)` fill a ball. Integrate, by Fatou's lemma and Tonelli's theorem.
    have box : ball (o, (2⁻¹ : ℝ)) 2⁻¹ = ball o 2⁻¹ ×ˢ Ioo 0 1 := by
      norm_num [← ball_prod_same, Real.ball_eq_Ioo]
    have measurable (r) : Measurable (count r) :=
      measurable_maxRegularCount (fibers r).contDiff (hf₁.contDiff h𝒢)
    calc _ ≤ ∫⁻ y in ball o 2⁻¹, liminf (fun r => ∫⁻ η in Ioo 0 1, count r (y, η)) atTop ∂μ :=
          lintegral_mono fun y => iSup_le (traded y)
      _ ≤ liminf (fun r => ∫⁻ y in ball o 2⁻¹, (∫⁻ η in Ioo 0 1, count r (y, η)) ∂μ) atTop :=
          lintegral_liminf_le fun r => (measurable r).lintegral_prod_right'
      _ = liminf (fun r => ∫⁻ z in ball (o, 2⁻¹) 2⁻¹, count r z ∂μ.prod volume) atTop := by
          simp only [box, setLIntegral_prod _ (measurable _).aemeasurable]
      _ ≤ _ := liminf_le_of_frequently_le' (.of_forall fun r => (mean r).trans (by simp [box]))

/-- **Some fibre of `Φ` contains few solutions.** Let `Φ` and `f` have `n` components in all. If
`D ≥ (2 n + 3) ^ n (d + 1)`, then for some `y` within `1 / 2` of `o` every system `Φ = y`, `f = t`
has at most `N (2 D³ n) ^ n` regular solutions. Here `Φ` is controlled with bound `d`, and
`N` bounds the regular solutions of polynomial systems of degree `D`. -/
theorem HasPolyFibers.exists_forall_encard_regularFiber_le
    (square : finrank ℝ W + finrank ℝ V = n) (degree : (2 * n + 3) ^ n * (d + 1) ≤ D) :
    ∃ y ∈ ball o 2⁻¹, ∀ t, (regularFiber (fun x => (Φ x, f x)) (y, t)).encard ≤
      (N * (2 * D ^ 3 * n) ^ n : ℕ) := by
  -- Take a fibre on which the largest number of solutions is at most its mean.
  borelize W
  let μ : Measure W := .addHaar
  obtain ⟨y, near, le_mean⟩ := exists_le_setLAverage (measure_ball_pos μ o (r := 2⁻¹) (by simp)).ne'
    measure_ball_ne_top (measurable_maxRegularCount hΦ.1 (hf.contDiff h𝒢)).aemeasurable
  have mean := hΦ.setLIntegral_maxRegularCount_le h𝒢 hf control dim_E few μ
    (degree := by grw [← degree, show finrank ℝ V ≤ n by omega]) rfl square
  rw [setLAverage_eq] at le_mean
  exact ⟨y, near, fun t => mod_cast iSup_le_iff.1 (le_mean.trans (ENNReal.div_le_of_le_mul mean)) t⟩

end Khovanskii
