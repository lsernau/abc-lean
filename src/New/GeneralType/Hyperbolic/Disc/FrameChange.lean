import Lib.Complex.Disc.DirichletPeak
import New.GeneralType.Hyperbolic.Disc.Division

/-!
# A change of fields raises the disc functional

This file proves one of the two estimates by which `LowerBound` bounds the disc functional `G` of a
hyperbolic variety from above. A *field* is a row of coefficients in the generating vector fields of
a `LogVectorFieldModel` of dimension `n`, and a *frame* is a matrix of `n` fields. The *components*
of a field are the coordinates of its vector in the `∂/∂ξ_j` (`components`); `values y` gives them
times `y 0 ^ (e + 3)`. For a disc `X` and `d n` holomorphic fields `f`,
`G = |X'(0)|² + log |J|² / (n d) - mean cost` (`Disc.Functional`). Here `J` is the
determinant of the Taylor coefficients of order below `d` of the components (`jets`), and the *cost*
is the least *price* `φ + ℓ - 1` over the metrics of a supersolution `W`, with the weight `φ` and
the mean squared length `e^φ ℓ` of the fields.

Main result (`exists_discFunctional_add_le`): let `τ` be at most the curvature `ρ` of a metric `b`
that gives the cost. Then other fields along `X` raise `G` by almost `α (mean τ - 1)`, where `α > 0`
depends only on `W`. The step is needed because only the densest metrics of `W` are known to have
`ρ < 1`, and `b` is the cheapest one. Split `f` into `d` holomorphic frames `c` (`Disc.Division`);
then `G` is the mean over `c` of `|X'(0)|² + log |det c(0)|² / n - mean price`, with the price for
`b` of `c` plus suitable relations, fields with the vector zero. Each frame is treated alone.

*One point `z` of the circle.* A *multiple* of `c` has the components of `T * c`, for a constant
matrix `T`; its `gain` is `log |det T|² / n` minus its price. If `ρ ≥ 1`, a metric `a` is denser
than `b` by the factor `e^{n α (ρ - 1)}`. The density is the largest `|det p|² e^{-n price}`, so the
`T` that takes `c(z)` to a best frame `p` for `a` (orthogonal fields of squared length `e^φ`) has a
gain above `α (ρ - 1)` minus the price of `c` for `b`. If the vectors of `c(z)` are dependent, take
a `T` of large determinant that fixes them. If `ρ < 1`, take `T = 1`.

*The whole circle.* One `T` serves only on an arc. So take `D` matrices `T_j`, one for each `D`-th
root of unity `ζ_j`, and the `D n` holomorphic fields `k_j T_j c`, where the polynomial `k_j` of
degree below `D` peaks at `ζ_j` (`dirichletPeak`). Their price at `z` is the average of the prices
of the `T_j c` with the weights `|k_j(z)|² / D`, which for large `D` see only the `ζ_j` near `z`.
Nothing is lost in `J`: a unitary matrix takes `1, z, …, z^{D-1}` to the `k_j`, and the jets of the
`z^l c` are block triangular, so `|J| = ∏ |det (T_j c(0))|`. As each weight has the mean `1 / D`,
the new `G` is at least `|X'(0)|² + log |det c(0)|² / n` plus about the mean of the gains. For
`n = 1`, `D = 2` the fields `t₀ (1 + z) c / √2` and `t₁ (1 - z) c / √2` have `|J| = |t₀ t₁ c(0)²|`,
and their mean squared length is that of `t₀ c` at `z = 1` and that of `t₁ c` at `z = -1`.
-/

open SeveralVariables Filter Topology Metric MeasureTheory Matrix

/-- A singular matrix is fixed by left multiplication with matrices of any given determinant. -/
theorem Matrix.exists_mul_eq_self_of_det_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (singular : A.det = 0) (r : ℂ) : ∃ T : Matrix (Fin n) (Fin n) ℂ, T * A = A ∧ T.det = r := by
  -- Add a multiple of a relation `u` between the rows to one row of the unit matrix.
  obtain ⟨u, ne, kernel : u ᵥ* A = 0⟩ := exists_vecMul_eq_zero_iff.2 singular
  obtain ⟨i, hi : u i ≠ 0⟩ := Function.ne_iff.1 ne
  refine ⟨1 + vecMulVec (Pi.single i ((r - 1) / u i)) u, ?_, ?_⟩
  · simp [Matrix.add_mul, vecMulVec_mul, kernel]
  · simp [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, mul_div_cancel₀, hi]

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} {C : LogVectorFieldModel M}
  {W : C.Supersolution} {x : M.Point} {y : C.AmbientSpace} {X : ℂ → C.AmbientSpace}

/-! ### Better frames at one point -/

variable (y) in
/-- Replace a frame `p` at `y` by the *multiple* `T p + v R`, where `o = (T, v)`, the matrix `T` is
invertible, and the rows of `R = relation y` are fields with the vector zero. The *gain* is
`log |det T|² / n` minus the price of the multiple for the metric `a`, an upper bound for the
logarithm of the mean squared length of its fields. For a holomorphic frame `p` along a disc and a
constant `o`, the disc functional of the multiple is the mean of the largest gain plus terms that do
not depend on `o`. -/
noncomputable def VectorFieldMetric.gain (a : C.VectorFieldMetric) (p : C.Frame)
    (o : GL (Fin n) ℂ × C.Frame) :=
  2 * Real.log ‖o.1.val.det‖ / n - a.price y (o.1.val * p + o.2 * C.relation y)

variable [NeZero n]

/-- Let the matrix `q` of the metric `a` be invertible, and let `e^{n r} |det p|²` be less than its
density (the inverse volume form) at `y`, where `det p` is the determinant of `p * values y`.
Then some multiple `g = T p + v R` of `p`, given by `o = (T, v)`, has a `gain` above `r`: the
number `log |det T|² / n` exceeds the `price` of `g` (a bound for the logarithm of the mean squared
length) by more than `r`. -/
theorem VectorFieldMetric.exists_lt_gain {a : C.VectorFieldMetric} (ha : IsUnit a.basis) {r}
    {p : C.Frame} (lt : Real.exp (n * r) * ‖(p * C.values y).det‖ ^ 2 < a.density y) :
    ∃ o, r < a.gain y p o := by
  set V := C.values y
  -- Find a frame `g` with the values of some `T p`, where `det T` is large.
  obtain ⟨T, g, values, large⟩ : ∃ (T : Matrix (Fin n) (Fin n) ℂ) (g : C.Frame),
      T * (p * V) = g * V ∧ Real.exp (n * (r + a.price y g)) < ‖T.det‖ ^ 2 := by
    by_cases singular : (p * V).det = 0
    · -- Dependent fields are stretched at no cost, by a matrix `T` that fixes their values.
      obtain ⟨t, large⟩ := NormedField.exists_lt_norm ℂ √(Real.exp (n * (r + a.price y p)))
      obtain ⟨T, fixes, rfl⟩ := exists_mul_eq_self_of_det_eq_zero singular t
      exact ⟨T, p, fixes, Real.lt_sq_of_sqrt_lt large⟩
    · -- Independent fields go to a frame `g` that attains the density.
      obtain ⟨g, densest⟩ := (isGreatest_density (y := y) ha).1
      obtain ⟨T, values⟩ : ∃ T, T * (p * V) = g * V :=
        ⟨_, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit singular)⟩
      use T, g, values
      rwa [← densest, ← values, det_mul, norm_mul, mul_pow, mul_div_right_comm,
        mul_lt_mul_iff_left₀ (by positivity), lt_div_iff₀ (Real.exp_pos _), ← Real.exp_add,
        ← mul_add] at lt
  have pos : 0 < ‖T.det‖ ^ 2 := (Real.exp_pos _).trans large
  replace large : r < 2 * Real.log ‖T.det‖ / n - a.price y g := by
    simpa [lt_sub_iff_add_lt, lt_div_iff₀', NeZero.pos] using (Real.lt_log_iff_exp_lt pos).2 large
  -- The point `y` lies in the chart `0`. There `g - T p`, whose values are zero, is `v R` for the
  -- multiple `v` of itself below, so that `g = T p + v R`.
  have chart : y 0 ≠ 0 := fun off ↦ by simp [V, density, values_eq_zero off] at lt
  have zero : (g - T * p) * V = 0 := by rw [Matrix.sub_mul, Matrix.mul_assoc, values, sub_self]
  use (.mkOfDetNeZero T (by simpa using pos.ne'), (y 0 ^ (C.e + 3))⁻¹ • (g - T * p))
  simpa [gain, relation, Matrix.mul_sub, ← Matrix.mul_assoc, V, zero, chart] using large

/-- **The pointwise step.** There is an `α > 0` such that for each metric `b` in `W`, with the
curvature `ρ` at a point `y` of the cone, some metric `a` in `W` measures lengths as smaller by the
factor `e^{α (ρ - 1)}`. Namely, let `s` be the `price` for `b` (a bound for the logarithm of the
mean squared length) of a frame `p + u R` with the vectors of `p`. Then for some `o = (T, v)` the
number `log |det T|² / n` minus the price for `a` of `T p + v R` (the `gain`) exceeds
`α (ρ - 1) - s`. -/
theorem Supersolution.exists_lt_gain (W : C.Supersolution) :
    ∃ α > 0, ∀ b ∈ W.members, ∀ y ∈ C.cone, ∃ a ∈ W.members, ∀ p u : C.Frame, ∃ o,
      α * (b.curvature y - 1) - b.price y (p + u * C.relation y) < a.gain y p o := by
  obtain ⟨α, hα, room⟩ := W.exists_exp_mul_density_lt
  refine ⟨α, hα, fun b hb y hy ↦ ?_⟩
  obtain small | ⟨a, ha, denser⟩ := room b hb y hy
  · -- For `ρ < 1` change nothing.
    refine ⟨b, hb, fun p u ↦ ⟨(1, u), ?_⟩⟩
    have negative : α * (b.curvature y - 1) < 0 := mul_neg_of_pos_of_neg hα (sub_neg.2 small)
    exact (sub_lt_sub_right negative _).trans_eq (by simp [VectorFieldMetric.gain])
  · -- Otherwise some member is denser than `b` by the factor `e^{n α (ρ - 1)}`.
    refine ⟨a, ha, fun p u ↦ a.exists_lt_gain (W.isUnit a ha) ?_⟩
    set g := p + u * C.relation y
    have values : p * C.values y = g * C.values y := by
      simp [g, Matrix.add_mul, Matrix.mul_assoc, relation_mul_values hy]
    have le_density : ‖(g * C.values y).det‖ ^ 2 / Real.exp (n * b.price y g) ≤ b.density y :=
      (b.isGreatest_density (W.isUnit b hb)).2 ⟨g, rfl⟩
    grw [values, mul_sub (n : ℝ), Real.exp_sub, div_mul_eq_mul_div, mul_div_assoc, le_density,
      denser]

/-! ### Gluing along the circle -/

omit [NeZero n] in
/-- The multiples of a holomorphic frame along a disc are holomorphic. -/
theorem IsDiscThrough.analyticOnNhd_mul_add (hX : C.IsDiscThrough x X)
    (c : C.FieldsOnDisc (Fin n)) (T : Matrix (Fin n) (Fin n) ℂ) (v : C.Frame) (i) :
    AnalyticOnNhd ℂ (fun z ↦ (T * c z + v * C.relation (X z)) i) (closedBall 0 1) := fun z hz ↦
  (analyticAt_const.vecMul (c.analyticOnNhd · z hz)).add
    ((hX.analyticOnNhd z hz).relation analyticAt_const)

omit [NeZero n] in
/-- The gain of a multiple of a holomorphic frame is continuous along the boundary of a disc. -/
theorem IsDiscThrough.continuous_gain (hX : C.IsDiscThrough x X) (c : C.FieldsOnDisc (Fin n))
    (a : C.VectorFieldMetric) (o) : Continuous fun z : Circle ↦ a.gain (X z) (c z) o :=
  have rows := continuous_pi fun i ↦ (hX.analyticOnNhd_mul_add c o.1 o.2 i).continuous_circle
  continuous_const.sub <|
    a.continuous_price (hX.mem_cone · |>.1) hX.analyticOnNhd.continuous_circle rows

namespace FieldsOnDisc

omit [NeZero n] in
/-- **Gluing.** Take a holomorphic frame `c` along the disc `X`, independent at the centre, and `D`
of its multiples `T c + v R` (see `gain`), given by `o j = (T, v)`. Let `k_j` be the polynomial that
peaks at the `j`-th root of unity (`dirichletPeak`), and let `S` bound the disc functional at `X`
for all admissible fields. Then `|X'(0)|² + log |det c(0)|² / n + mean γ ≤ S` for a continuous `γ`
that, in each metric of `W`, is at least the average of the gains of the multiples, with the weights
`|k_j|² / D` (`peakWeight`). In the proof this sum is the disc functional of the `D n` fields
obtained by multiplying the multiple `j` by `k_j`. -/
theorem exists_sum_peakWeight_mul_gain_le (hX : C.IsDiscThrough x X) {S : ℝ}
    (le : ∀ D (g : C.FieldsOnDisc (Fin n × Fin D)), g.IsAdmissible x X → g.discFunctional W X ≤ S)
    {c : C.FieldsOnDisc (Fin n)} (ne : (c 0 * C.components (X 0)).det ≠ 0)
    {D} (hD : 0 < D) (o : Fin D → _) :
    ∃ γ, Continuous γ ∧ normSq (C.velocity X) +
        2 * Real.log ‖(c 0 * C.components (X 0)).det‖ / n + ∫ z, γ z ≤ S ∧
      ∀ z, ∀ a ∈ W.members, ∑ j, peakWeight j z * a.gain (X z) (c z) (o j) ≤ γ z := by
  -- The fields `g` are the multiples `m j` times the `k_j`. Take for `γ` the average `β` of the
  -- numbers `δ j = log |det T j|² / n`, minus the cost of `g`.
  let T (j) := (o j).1.val
  let m (j z) := T j * c z + (o j).2 * C.relation (X z)
  let g : C.FieldsOnDisc (Fin n × Fin D) :=
    { toFun z := of fun (i, j) ↦ dirichletPeak j z • m j z i
      analyticOnNhd a z hz := ((differentiable_dirichletPeak _).analyticAt z).smul
        (hX.analyticOnNhd_mul_add c _ _ _ z hz) }
  have cost := g.continuous_cost W hX
  let δ (j) := 2 * Real.log ‖(T j).det‖ / n
  let β (z) := ∑ j, peakWeight j z * δ j
  have hβ : Continuous β := by fun_prop
  refine ⟨fun z : Circle ↦ β z - W.cost (X z) (g z), by fun_prop, ?_, fun z a ha ↦ ?_⟩
  · -- The multiples have the components `T j * σ z`, so the determinant of the jets is a product.
    let σ (z) := c z * C.components (X z)
    have jets : ‖(g.jets X).det‖ = ∏ j, ‖(T j * σ 0).det‖ := by
      refine norm_det_jetMatrix_eq_prod (σ := σ)
        (hX.analyticAt_components <| c.analyticOnNhd ·) _ ?_
      filter_upwards [closedBall_mem_nhds 0 one_pos] with z hz i j
      -- The rows of the relation `R` have zero components.
      have multiple : m j z * C.components (X z) = T j * σ z := by
        simp [m, σ, Matrix.add_mul, Matrix.mul_assoc, relation_mul_components (hX.mem z hz).1]
      rw [← multiple]
      exact smul_vecMul (dirichletPeak j z) (m j z i) _
    have factor (j) : ‖(T j * σ 0).det‖ ≠ 0 := by simp [σ, T, (o j).1.det_ne_zero, ne]
    have independent : (g.jets X).det ≠ 0 :=
      norm_ne_zero_iff.1 (jets.trans_ne (Finset.prod_ne_zero_iff.2 fun j _ ↦ factor j))
    -- Take logarithms: each factor gives `δ j` and the term of the frame `c`, and `logJetDet`
    -- is the average over the `D` factors.
    have log_factor (j) :
        2 * Real.log ‖(T j * σ 0).det‖ / n = δ j + 2 * Real.log ‖(σ 0).det‖ / n := by
      simp [Real.log_mul, δ, σ, T, (o j).1.det_ne_zero, ne, mul_add, add_div]
    have log_jets : g.logJetDet X = 2 * Real.log ‖(σ 0).det‖ / n + (∑ j, δ j) / D := by
      rw [logJetDet, jets, Real.log_prod fun j _ ↦ factor j, ← div_div, Finset.mul_sum,
        Finset.sum_div]
      simp [log_factor, Finset.sum_add_distrib, -det_mul]
      field [hD.ne']
    -- Each weight has the mean `1 / D`, so the last term is the mean of `β`.
    have mean : ∫ z, β z = (∑ j, δ j) / D := by
      rw [integral_finsetSum _ fun j _ ↦ Continuous.integrable_circle (by fun_prop)]
      simp [integral_mul_const, integral_peakWeight, Finset.sum_div, inv_mul_eq_div]
    -- So the sum in question is the functional of `g`, which `S` bounds.
    calc _ = g.discFunctional W X := by
          rw [discFunctional, log_jets, integral_sub hβ.integrable_circle cost.integrable_circle,
            mean]
          ring
      _ ≤ S := le D g ⟨hX, hD, independent⟩
  · -- The prices are averaged.
    have price : a.price (X z) (g z) = ∑ j, peakWeight j z * a.price (X z) (m j z) :=
      a.price_eq_sum (fun _ _ ↦ rfl) (sum_peakWeight hD.ne' z)
    calc _ = β z - a.price (X z) (g z) := by
          simp only [price, VectorFieldMetric.gain, β, δ, T, m, mul_sub, Finset.sum_sub_distrib]
      _ ≤ β z - W.cost (X z) (g z) := by grw [W.cost_le ha]

variable (W) in
/-- **Large curvature leaves room below the supremum.** Let `X` be an admissible disc for the fields
`f`, and let `S` bound the disc functional `G` at `X` for all fields. On the circle let the
continuous function `τ` be at most the curvature of a metric at which the cost of `f`, a minimum, is
attained. Then `G + α (mean τ - 1) ≤ S`, since other fields raise `G` by almost that much. Here
`α > 0` depends only on the supersolution. -/
theorem exists_discFunctional_add_le : ∃ α > 0,
    ∀ {d} {f : C.FieldsOnDisc (Fin n × Fin d)} {x X S τ}, f.IsAdmissible x X →
    (∀ D (g : C.FieldsOnDisc (Fin n × Fin D)), g.IsAdmissible x X → g.discFunctional W X ≤ S) →
    f.IsCurvatureMinorant W X τ → f.discFunctional W X + α * ((∫ z, τ z) - 1) ≤ S := by
  obtain ⟨α, hα, pointwise⟩ := W.exists_lt_gain
  refine ⟨α, hα, fun {d f x X S τ} hX le hτ ↦ ?_⟩
  -- Split `f` into frames `c l`. Let `F o z a` be the total gain of a choice `o` of multiples.
  obtain ⟨c, hc⟩ := f.exists_splitsInto hX.toIsDiscThrough
  let F (o : Fin d → _) (z : Circle) (a : W.members) := ∑ l, a.1.gain (X z) (c l z) (o l)
  have hF (o) : Continuous (F o) := continuous_pi fun a ↦ continuous_finsetSum _ fun l _ ↦
    hX.continuous_gain (c l) a (o l)
  -- At each point some choice has a total gain above `β z`. Take a metric `b` that gives the cost;
  -- it is the mean of the prices of the frames `c l + u l R`.
  have hd : (0 : ℝ) < d := mod_cast hX.d_pos
  let β (z : Circle) := d * (α * (τ z - 1) - W.cost (X z) (f z))
  have exceeds (z) : ∃ o a, β z < F o z a := by
    set y := X z
    obtain ⟨b, hb, cheapest, τ_le⟩ := hτ.exists_le_curvature z
    obtain ⟨a, ha, better⟩ := pointwise b hb y (hX.mem_cone z)
    obtain ⟨u, sum⟩ := hc.exists_sum_price_eq hX.d_pos z
    let p (l) := c l z + u l * C.relation y
    choose o (lt : ∀ l, α * (b.curvature y - 1) - b.price y (p l) < a.gain y (c l z) (o l)) using
      fun l ↦ better (c l z) (u l)
    use o, ⟨a, ha⟩
    calc β z ≤ d * (α * (b.curvature y - 1) - b.price y (f z)) := by
          grw [← τ_le, ← cheapest]
      _ = ∑ l, (α * (b.curvature y - 1) - b.price y (p l)) := by
          rw [Finset.sum_sub_distrib, sum, mul_sub (d : ℝ), Fin.sum_const, nsmul_eq_mul]
      _ < _ := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hX.d_pos⟩, Finset.mem_univ _⟩ fun l _ ↦ lt l
  -- Glue finitely many choices `o j`, for each frame `l`; this gives functions `γ l`. Their sum
  -- lies above the averaged total gain, so its mean bounds the mean of `β`.
  have cost := f.continuous_cost W hX.toIsDiscThrough
  have minorant := hτ.continuous
  let A := normSq (C.velocity X)
  let δ (l) := 2 * Real.log ‖(c l 0 * C.components (X 0)).det‖ / n
  have jets : ∑ l, δ l = d * f.logJetDet X := by
    rw [← Finset.sum_div, hc.sum_log_eq hX, logJetDet]
    field
  have total : ∫ z, β z ≤ d * (S - (A + f.logJetDet X)) := by
    refine integral_le_of_sum_peakWeight_mul_le hF (by fun_prop) exceeds fun D hD o ↦ ?_
    choose γ hγ (mean : ∀ l, A + δ l + ∫ z, γ l z ≤ S) above using fun l ↦
      exists_sum_peakWeight_mul_gain_le hX.toIsDiscThrough le (hc.det_ne_zero hX l) hD (o · l)
    refine ⟨fun z ↦ ∑ l, γ l z, by fun_prop, ?_, fun z a ↦ ?_⟩
    · calc ∫ z, ∑ l, γ l z ≤ ∑ l, (S - (A + δ l)) := by
            grw [integral_finsetSum _ fun l _ ↦ (hγ l).integrable_circle,
              fun l ↦ le_sub_iff_add_le'.2 (mean l)]
        _ = d * (S - (A + f.logJetDet X)) := by
            simp [Finset.sum_add_distrib, jets, mul_sub, mul_add]
    · -- The average of `F (o j) z a` is a sum over the frames `l`, and `γ l z` bounds term `l`.
      simp only [F, Finset.mul_sum]
      grw [Finset.sum_comm, above _ z a a.2]
  have mean : ∫ z, β z = d * (α * ((∫ z, τ z) - 1) - ∫ z : Circle, W.cost (X z) (f z)) := by
    rw [integral_const_mul, integral_sub (by fun_prop) cost.integrable_circle]
    simp (disch := fun_prop) [integral_const_mul, integral_sub]
  -- Compare `mean` with `total` and cancel `d`.
  rw [discFunctional]
  linarith [le_of_mul_le_mul_left (mean.ge.trans total) hd]

end FieldsOnDisc

end Hyperbolic.LogVectorFieldModel
