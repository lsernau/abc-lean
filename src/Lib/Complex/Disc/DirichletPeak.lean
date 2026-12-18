import Lib.Complex.Disc.Jet
import Lib.Complex.Plurisubharmonic.Average
import Lib.Complex.HermitianNorm

/-!
# Polynomials that peak at the roots of unity

This file gives a partition of unity on the unit circle by the squared moduli of polynomials, for
patching holomorphic matrix functions on the unit disc. It comes from the orthonormal basis `k_j`,
`j < D`, of the polynomials of degree less than `D` whose coefficients are the rows of the discrete
Fourier matrix (`dirichletPeak`, Dirichlet kernels). On the circle the Fejér kernels `|k_j|²`
give weights `w_j = |k_j|² / D` (`peakWeight`) of sum one, and for large `D` the weight `w_j` peaks
near the root of unity `ζ_j = exp (2 π i j / D)`. A *mixture* of functions `F_j` on the circle is
the sum `∑ w_j F_j`.

Let `F o a` and `b` be continuous real functions on the circle such that at each point some `F o a`
exceeds `b`. Then for suitable `D` and `o j` the largest, over `a`, of the mixtures of the
`F (o j) a` has a mean that is at least nearly that of `b` (`integral_le_of_sum_peakWeight_mul_le`).
This follows from a discrete form of Fejér's theorem for step functions and Fatou's lemma.
Let `σ` be a holomorphic square matrix and let
the `T_j` be constant. For the blocks of rows `k_j T_j σ`, the Taylor coefficients at `0` of order
less than `D` have a determinant of modulus `∏ |det (T_j σ(0))|` (`norm_det_jetMatrix_eq_prod`).
Both results are used in `New.GeneralType.Hyperbolic.Disc.FrameChange`: on the circle the Gram
matrix of such rows is `D` times a mixture.
-/

open Filter MeasureTheory Metric Topology Matrix Kronecker

namespace SeveralVariables

variable {D : ℕ}

/-! ### The peaks and their weights -/

/-- The root of unity `ζ_j = exp (2 π i j / D)`; these points divide the circle into `D` equal
arcs. -/
noncomputable def divisionPoint (j : Fin D) : Circle := .exp (2 * Real.pi / D) ^ j.val

variable (D) in
/-- The matrix of the discrete Fourier transform, with the entries `exp (-2 π i j l / D) / √D`. -/
noncomputable def fourierMatrix : Matrix (Fin D) (Fin D) ℂ :=
  of fun j (l : Fin D) ↦ (divisionPoint j : ℂ)⁻¹ ^ l.val / √D

/-- The matrix of the discrete Fourier transform is unitary. -/
theorem fourierMatrix_mem_unitaryGroup : fourierMatrix D ∈ unitaryGroup (Fin D) ℂ := by
  -- The product of two rows is a geometric sum whose ratio `w` is a root of unity.
  refine mem_unitaryGroup_iff.2 (Matrix.ext fun i j : Fin D ↦ ?_)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / D)
  have primitive : IsPrimitiveRoot ζ D := Complex.isPrimitiveRoot_exp D i.pos.ne'
  have node (l : Fin D) : ζ ^ l.val = divisionPoint l := by
    simp [ζ, divisionPoint, div_mul_eq_mul_div]
  let w := ζ ^ j.val / ζ ^ i.val
  have entry : (fourierMatrix D * star (fourierMatrix D)) i j = (∑ l ∈ .range D, w ^ l) / D := by
    simp [Matrix.mul_apply, fourierMatrix, w, node, Finset.sum_range, Finset.sum_div, div_pow,
      div_mul_div_comm, ← Complex.ofReal_mul, ← Circle.coe_inv_eq_conj,
      inv_mul_eq_div]
  obtain rfl | ne := eq_or_ne i j
  · simp [entry, w, node, i.pos.ne']
  have root : w ^ D = 1 := by simp [w, div_pow, pow_right_comm ζ _ D, primitive.pow_eq_one]
  have w_ne : w ≠ 1 := fun eq ↦ ne (Fin.ext (primitive.pow_inj j.2 i.2 (eq_of_div_eq_one eq)).symm)
  simp [entry, geom_sum_eq w_ne, root, ne]

variable (j : Fin D)

/-- The polynomial `k_j(z) = ∑ (z / ζ) ^ l / √D`, with the sum over `l < D` and
`ζ = exp (2 π i j / D)`. It is a Dirichlet kernel: it is `√D` at `ζ` and vanishes at the other
`D`-th roots of unity. -/
noncomputable def dirichletPeak (z : ℂ) : ℂ := ∑ l, fourierMatrix D j l * z ^ l.val

/-- The function `|k_j|² / D` on the circle, where `k_j = dirichletPeak j`. It is the Fejér kernel
centred at `ζ_j`, divided by `D`. These `D` weights form a partition of unity on the circle. -/
noncomputable def peakWeight (z : Circle) : ℝ := ‖dirichletPeak j z‖ ^ 2 / D

@[fun_prop]
theorem differentiable_dirichletPeak : Differentiable ℂ (dirichletPeak j) := by
  unfold dirichletPeak
  fun_prop

@[fun_prop]
theorem continuous_peakWeight : Continuous (peakWeight j) :=
  have := (differentiable_dirichletPeak j).continuous
  .div_const (by fun_prop) _

theorem peakWeight_nonneg (z) : 0 ≤ peakWeight j z := div_nonneg (sq_nonneg _) D.cast_nonneg

/-- The weight `j` is the rotation by `ζ_j` of the function `|∑ z ^ l|² / D²` on the circle, with
the sum over `l < D`. -/
theorem peakWeight_eq (z) : peakWeight j z =
    ‖∑ l ∈ .range D, ((z / divisionPoint j : Circle) : ℂ) ^ l‖ ^ 2 / D ^ 2 := by
  simp [peakWeight, dirichletPeak, fourierMatrix, Finset.sum_range, div_eq_inv_mul (z : ℂ), mul_pow,
    div_mul_eq_mul_div, ← Finset.sum_div, div_pow, div_div, ← sq]

/-- At each point of the circle the weights add up to one. -/
theorem sum_peakWeight (hD : D ≠ 0) (z) : ∑ j : Fin D, peakWeight j z = 1 := by
  -- The Fourier matrix is unitary, so it preserves the length of the vector `v` of the powers.
  let v (l : Fin D) : ℂ := z ^ l.val
  calc ∑ j : Fin D, peakWeight j z = normSq (fourierMatrix D *ᵥ v) / D := (Finset.sum_div ..).symm
    _ = normSq v / D := by rw [normSq_mulVec fourierMatrix_mem_unitaryGroup]
    _ = 1 := by simp [normSq, v, hD]

/-- Each of the `D` functions `|k_j|² / D` has the mean `1 / D` over the circle. -/
theorem integral_peakWeight : ∫ z, peakWeight j z = 1 / D := by
  -- The means are equal, and they add up to one.
  have same (i : Fin D) : ∫ z, peakWeight i z = ∫ z, peakWeight j z := by
    simp only [peakWeight_eq,
      integral_div_right_eq_self fun z : Circle ↦ ‖∑ l ∈ .range D, (z : ℂ) ^ l‖ ^ 2 / D ^ 2]
  have sum : ∑ i : Fin D, ∫ z, peakWeight i z = 1 := by
    simp [← integral_finsetSum _ fun i _ ↦ (continuous_peakWeight i).integrable_circle,
      sum_peakWeight j.pos.ne']
  exact eq_one_div_of_mul_eq_one_right (by simpa [same] using sum)

/-- At distance at least `δ > 0` from `ζ_j` the weight `j` is at most `(2 / δ)² / D²`. -/
theorem peakWeight_le {z δ} (hδ : 0 < δ) (far : δ ≤ dist z (divisionPoint j)) :
    peakWeight j z ≤ (2 / δ) ^ 2 / D ^ 2 := by
  set w : ℂ := ↑(z / divisionPoint j)
  have numerator : ‖w ^ D - 1‖ ≤ 2 := (norm_sub_le ..).trans (by norm_num [w])
  have denominator : δ ≤ ‖w - 1‖ := by simpa [w, div_sub_one, ← dist_eq_norm] using! far
  grw [peakWeight_eq, geom_sum_eq (sub_ne_zero.1 (norm_pos_iff.1 (hδ.trans_le denominator))),
    norm_div, numerator, ← denominator]

/-! ### Mixtures of finitely many choices -/

variable {O : Type*}

/-- **Fejér's theorem** for step functions, in a discrete form. If a bounded function `F` on the
circle is constant near `z`, then the means of its values at the points `ζ_j`, with the weights
`peakWeight j z`, tend to `F z`. -/
theorem tendsto_sum_peakWeight_mul {F : Circle → ℝ} {M} (bounded : ∀ w, |F w| ≤ M) {z}
    (constant : ∀ᶠ w in 𝓝 z, F w = F z) :
    Tendsto (fun D ↦ ∑ j : Fin D, peakWeight j z * F (divisionPoint j)) atTop (𝓝 (F z)) := by
  -- Each of the `D` terms of the error is at most `B / D²`.
  obtain ⟨δ, hδ, same⟩ := Metric.eventually_nhds_iff.1 constant
  let B := (2 / δ) ^ 2 * (|M| + |M|)
  have term {D : ℕ} (j : Fin D) : ‖peakWeight j z * (F (divisionPoint j) - F z)‖ ≤ B / D ^ 2 := by
    obtain near | far := lt_or_ge (dist z (divisionPoint j)) δ
    · rw [same (mem_ball'.2 near), sub_self, mul_zero, norm_zero]
      positivity
    · grw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (peakWeight_nonneg j z), peakWeight_le j hδ far,
        abs_sub, bounded, bounded, le_abs_self M, div_mul_eq_mul_div]
  refine tendsto_sub_nhds_zero_iff.1
    (squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat B))
  filter_upwards [eventually_ne_atTop 0] with D hD
  calc _ = ‖∑ j : Fin D, peakWeight j z * (F (divisionPoint j) - F z)‖ := by
        simp [mul_sub, ← Finset.sum_mul, sum_peakWeight hD]
    _ ≤ ∑ _ : Fin D, B / D ^ 2 := norm_sum_le_of_le _ fun j _ ↦ term j
    _ = B / D := by simp [field]

/-- Let open sets `G o` cover the circle. Then there is a step function `e` with `z ∈ G (e z)` for
all `z`: it takes finitely many values and is constant near almost every point. -/
theorem exists_finite_range_mem {G : O → Set Circle} (hG : ∀ o, IsOpen (G o))
    (cover : ∀ z, ∃ o, z ∈ G o) : ∃ e : Circle → O, (Set.range e).Finite ∧
      (∀ z, z ∈ G (e z)) ∧ ∀ᵐ z, ∀ᶠ w in 𝓝 z, e w = e z := by
  -- Finitely many arcs `A i`, each inside some `G (o i)`, cover the circle. Choose an arc through
  -- `z` in a way that depends only on the set `through z` of these arcs.
  choose o mem using cover
  have arc (z) : ∃ A ∈ 𝓝 z, A ⊆ G (o z) ∧ volume (frontier A) = 0 := by
    obtain ⟨ρ, hρ, subset⟩ := isOpen_iff.1 (hG _) z (mem z)
    obtain ⟨r, hr, null⟩ := exists_null_frontier_thickening volume {z} hρ
    exact ⟨_, ball_mem_nhds z hr.1, (ball_subset_ball hr.2.le).trans subset, by simpa using null⟩
  choose A nhds subset null using arc
  obtain ⟨I, arcs⟩ := CompactSpace.elim_nhds_subcover A nhds
  let through (z) := {i : I | z ∈ A i}
  have nonempty (z) : (through z).Nonempty := by
    simpa [through, Set.Nonempty] using arcs.ge (Set.mem_univ z)
  have := (nonempty 1).to_type
  let choice (s : Set I) := o (Classical.epsilon (· ∈ s)).1
  refine ⟨choice ∘ through, (Set.finite_range choice).subset (Set.range_comp_subset_range ..),
    fun z ↦ subset _ (Classical.epsilon_spec (nonempty z)), ?_⟩
  -- Almost no point is an end of an arc, and near the others this set is constant.
  filter_upwards [eventually_all.2 fun i : I ↦ compl_mem_ae_iff.2 (null i)] with z off
  have same (i : I) : ∀ᶠ w in 𝓝 z, w ∈ A i ↔ z ∈ A i := by
    obtain inside | outside := compl_frontier_eq_union_interior.le (off i)
    · simpa [interior_subset inside] using mem_interior_iff_mem_nhds.1 inside
    · filter_upwards [mem_interior_iff_mem_nhds.1 outside] with w hw
        using iff_of_false hw (interior_subset outside)
  exact (eventually_all.2 same).mono fun w same ↦ congrArg choice (Set.ext same)

/-- **Fatou's lemma**, for continuous functions on the circle. Let the `g D` have a common lower
bound and means at most `S`. If at almost every point `b ≤ g D` for large `D`, then the mean of `b`
is at most `S`. -/
theorem integral_le_of_ae_eventually_le {b : Circle → ℝ} {g : ℕ → Circle → ℝ} (hb : Continuous b)
    (hg : ∀ D, Continuous (g D)) {M S} (low : ∀ D z, M ≤ g D z) (mean : ∀ D, ∫ z, g D z ≤ S)
    (le : ∀ᵐ z, ∀ᶠ D in atTop, b z ≤ g D z) : ∫ z, b z ≤ S := by
  -- The minimum of `b` and `g D` is dominated and tends to `b` almost everywhere.
  have means : Tendsto (fun D ↦ ∫ z, min (b z) (g D z)) atTop (𝓝 (∫ z, b z)) :=
    tendsto_integral_of_dominated_convergence (|b ·| + |M|)
      (fun D ↦ (hb.min (hg D)).aestronglyMeasurable) (by fun_prop)
      (fun D ↦ .of_forall fun z ↦ by grind [low D z, Real.norm_eq_abs])
      (le.mono fun z le ↦ tendsto_const_nhds.congr' (le.mono fun D le ↦ (min_eq_left le).symm))
  exact le_of_tendsto' means fun D ↦ (mean D).trans' <|
    integral_mono (hb.min (hg D)).integrable_circle (hg D).integrable_circle fun z ↦ min_le_right ..

/-- Let `F o · a` and `b` be continuous real functions on the circle, with finitely many indices
`a`, and at each point let one of the former exceed `b`. For indices `o j`, `j < D`, average the
`F (o j) · a` with the Fejér kernels centred at the points `ζ_j` as weights (`peakWeight`). For
suitable `D` and `o j` the largest of these averages has a mean that is at least nearly that of `b`.
Precisely, if for each `D > 0` and each choice of the `o j` one continuous function of mean at most
`S` lies above the averages for all `a`, then the mean of `b` is at most `S`. -/
theorem integral_le_of_sum_peakWeight_mul_le {A : Type*} [Fintype A] {F : O → Circle → A → ℝ}
    (hF : ∀ o, Continuous (F o)) {b} (hb : Continuous b) (exceeds : ∀ z, ∃ o a, b z < F o z a) {S}
    (above : ∀ D > 0, ∀ o : Fin D → O, ∃ g, Continuous g ∧ ∫ z, g z ≤ S ∧
      ∀ z a, ∑ j, peakWeight j z * F (o j) z a ≤ g z) : ∫ z, b z ≤ S := by
  -- Choose by a step function `e`. Let `M` bound the chosen functions.
  have isOpen (o) : IsOpen (⋃ a, {z | b z < F o z a}) :=
    isOpen_iUnion fun a ↦ isOpen_lt hb (by fun_prop)
  obtain ⟨e, finite, mem, constant⟩ := exists_finite_range_mem isOpen (by simpa)
  choose a lt using fun z ↦ Set.mem_iUnion.1 (mem z)
  have compact := finite.isCompact_biUnion fun o _ ↦ isCompact_range (hF o)
  obtain ⟨M, F_le⟩ : ∃ M, ∀ w z, |F (e w) z (a z)| ≤ M := compact.isBounded.exists_norm_le.imp
    fun M le w z ↦ (norm_le_pi_norm ..).trans (le _ (Set.mem_biUnion ⟨w, rfl⟩ ⟨z, rfl⟩))
  -- The mixtures `μ D` lie below functions `g D` and above `-M`, and they tend to
  -- `F (e z) z (a z) > b z` almost everywhere.
  let μ (D z) := ∑ j : Fin D, peakWeight j z * F (e (divisionPoint j)) z (a z)
  choose g hg mean above using fun D ↦ above (D + 1) D.succ_pos fun j ↦ e (divisionPoint j)
  have low (D z) : -M ≤ μ (D + 1) z := (convex_Ici _).sum_mem (fun j _ ↦ peakWeight_nonneg j z)
    (sum_peakWeight D.succ_ne_zero z) fun j _ ↦ neg_le_of_abs_le (F_le ..)
  refine integral_le_of_ae_eventually_le hb hg (fun D z ↦ (low D z).trans (above D z _)) mean ?_
  filter_upwards [constant] with z constant
  have mixtures : Tendsto (μ · z) atTop (𝓝 (F (e z) z (a z))) :=
    tendsto_sum_peakWeight_mul (F := fun w ↦ F (e w) z (a z)) (F_le · z)
      (constant.mono fun w eq ↦ by rw [eq])
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (mixtures.eventually_const_le (lt z))]
    with D le using le.trans (above D z _)

/-! ### Rows multiplied by peaks -/

/-- Let the square matrix `σ z` be holomorphic at `z = 0`, and let `T j`, `j < D`, be constant
matrices. Let `s z` consist of the `D` blocks of rows `k_j(z) T j σ z`, where
`k_j = dirichletPeak j`. Then the Taylor coefficients of `s` of order less than `D` have a
determinant of modulus `∏ |det (T j σ 0)|`. -/
theorem norm_det_jetMatrix_eq_prod {κ : Type*} [Fintype κ] [DecidableEq κ] {σ : ℂ → Matrix κ κ ℂ}
    (hσ : ∀ i j, AnalyticAt ℂ (σ · i j) 0) (T : Fin D → Matrix κ κ ℂ) {s}
    (eq : ∀ᶠ z in 𝓝 0, ∀ i j, s z (i, j) = dirichletPeak j z • (T j * σ z) i) :
    ‖(jetMatrix D s).det‖ = ∏ j, ‖(T j * σ 0).det‖ := by
  -- The rows arise from the rows `z ^ l σ z i` of `τ` by a constant matrix. The unitary `U` turns
  -- the powers of `z` into the peaks, and a block diagonal matrix applies the `T j`.
  let τ (z : ℂ) : Matrix (κ × Fin D) κ ℂ := of fun (i, l) ↦ z ^ l.val • σ z i
  let U := (1 : Matrix κ κ ℂ) ⊗ₖ fourierMatrix D
  have factors : ∀ᶠ z in 𝓝 0, s z = blockDiagonal T * U * τ z := eq.mono fun z eq ↦ by
    ext ⟨i, j⟩ p
    calc s z (i, j) p = ∑ a, ∑ l, T j i a * fourierMatrix D j l * (z ^ l.val * σ z a p) := by
          simp [eq, dirichletPeak, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc,
            mul_left_comm]
      _ = _ := by
          simp [U, τ, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply,
            Matrix.one_apply]
  have det_U : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary
    (det_of_mem_unitary (kronecker_mem_unitary (one_mem _) fourierMatrix_mem_unitaryGroup))
  have powers : (jetMatrix D τ).det = ∏ _ : Fin D, (σ 0).det :=
    det_jetMatrix_eq_prod (fun _ ↦ hσ) (.of_forall fun _ _ _ ↦ rfl)
  rw [jetMatrix_eq_mul factors fun _ _ ↦ (analyticAt_id.pow _).mul (hσ ..), det_mul, powers]
  simp [det_U, Finset.prod_mul_distrib]

end SeveralVariables
