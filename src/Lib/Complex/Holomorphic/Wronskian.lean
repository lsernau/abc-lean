import Lib.Complex.Holomorphic.LeftInverse
import Lib.Complex.Holomorphic.Cauchy
import Lib.LinearAlgebra.Determinant.Block
import Lib.LinearAlgebra.Determinant.Bounds

/-!
# Wronskians and Schwarz's lemma for volumes

This file develops the Wronskian in several complex variables and proves a Schwarz lemma with it.
The *Wronskian* of `N + 1` functions on `ℂ^N` is the determinant of their values and first partial
derivatives (`wronskianAt`). Multiplying the functions by `a` and substituting a map `φ` multiplies
it by `a ^ (N + 1) det φ'` (`wronskianAt_mul_comp`), as the matrix is multiplied by a block
triangular one. Cauchy's estimate bounds its rows, hence its size and, as the determinant is
multilinear, its variation (`norm_wronskianAt_le`, `norm_wronskianAt_sub_le`).

Main result (`exists_norm_le_of_pow_le_wronskianAt`): let `u` be a holomorphic map from a ball to
`ℂ^ι`, and at each point let `‖u‖ ^ ((N + 1) w + 1) ≤ C |W| ^ w` for the Wronskian `W` of some
`N + 1` coordinates of `u`. Then `‖u‖` at the centre has a bound that does not depend on `u`.
The hypothesis stands for a negative upper bound on the Ricci curvature of the volume form
`‖u‖ ^ (2 / w)`. As in Landau's proof of Bloch's theorem, apply Cauchy's estimate on a ball where
`‖u‖` is comparable to its value at the centre; Hofer's lemma gives the ball. The file is used for
automorphic forms (`Lib.Automorphic.Wronskian.Chart`), and the main result, with a weight
(`exists_norm_apply_le_of_mul_pow_le_wronskianAt`), bounds deformations of
their Hecke translates (`New.Shimura.SmallForms.Deformation.Family`).

Reference: Kobayashi, Hyperbolic Complex Spaces, 1998; Landau, 1929.
-/

open Matrix Filter Topology Metric

variable {N : ℕ} {f g : Fin (N + 1) → (Fin N → ℂ) → ℂ}
  {φ : (Fin N → ℂ) → Fin N → ℂ} {z : Fin N → ℂ}

/-- The first jets `(f_l, ∂_1 f_l, …, ∂_N f_l)` at `z` of functions `f_l` on `ℂ^N`, the rows of
their Wronskians. -/
noncomputable def firstJetsAt {ι : Type} (f : ι → (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) (l : ι) :
    Fin (N + 1) → ℂ :=
  Fin.cons (f l z) fun p ↦ fderiv ℂ (f l) z (Pi.single p 1)

variable (f z) in
/-- The Wronskian `det (f_l, ∂_1 f_l, …, ∂_N f_l)` at `z` of `N + 1` functions on `ℂ^N`. For
`N = 1` it is `f_0 f_1' - f_0' f_1`. If the `f_l` are holomorphic, it is nonzero exactly where
they do not all vanish and `(f_0 : … : f_N)` is a local isomorphism to projective space. -/
noncomputable def wronskianAt : ℂ := (of (firstJetsAt f z)).det

/-- The Wronskian at `z` depends only on the germs of the functions at `z`. -/
theorem wronskianAt_congr (eq : ∀ l, f l =ᶠ[𝓝 z] g l) : wronskianAt f z = wronskianAt g z := by
  unfold wronskianAt firstJetsAt
  simp only [(eq _).eq_of_nhds, (eq _).fderiv_eq]

/-- **Chain rule.** Let `a` and `φ` be analytic at `z`, and the `f_l` analytic at `φ z`. The
Wronskian of the functions `a · (f_l ∘ φ)` at `z` is `a(z) ^ (N + 1) det φ'(z)` times that of the
`f_l` at `φ z`. -/
theorem wronskianAt_mul_comp {a} (ha : AnalyticAt ℂ a z) (hf : ∀ l, AnalyticAt ℂ (f l) (φ z))
    (hφ : AnalyticAt ℂ φ z) : wronskianAt (fun l x ↦ a x * f l (φ x)) z =
      a z ^ (N + 1) * (fderiv ℂ φ z).det * wronskianAt f (φ z) := by
  -- The values gain the factor `a`. The gradients are multiplied by `a J`, with `J` the Jacobian
  -- matrix of `φ`, and gain multiples of the values, which do not change the determinant.
  let J := (fderiv ℂ φ z).toLinearMap.toMatrix'
  let grad (h : (Fin N → ℂ) → ℂ) (x) (p : Fin N) := fderiv ℂ h x (Pi.single p 1)
  have chain (l) : grad (f l ∘ φ) z = grad (f l) (φ z) ᵥ* J := by
    ext p
    -- Expand the vector `∂_p φ`, column `p` of `J`, in the standard basis.
    simpa [grad, J, fderiv_comp z (hf l).differentiableAt hφ.differentiableAt, vecMul, dotProduct,
      mul_comm] using! congrArg (fderiv ℂ (f l) (φ z)) (pi_eq_sum_univ' (J.col p))
  have product (l) : grad (a * f l ∘ φ) z = f l (φ z) • grad a z + a z • grad (f l ∘ φ) z := by
    ext p
    simp [grad, fderiv_mul ha.differentiableAt ((hf l).comp hφ).differentiableAt, add_comm]
  have jets : firstJetsAt (fun l ↦ a * f l ∘ φ) z = fun l ↦ Fin.cons (f l (φ z) * a z)
      (f l (φ z) • grad a z + grad (f l) (φ z) ᵥ* (a z • J)) := by
    funext l
    rw [vecMul_smul, ← chain, ← product, mul_comm]
    rfl
  calc wronskianAt (fun l ↦ a * f l ∘ φ) z
      = wronskianAt f (φ z) * (a z * (a z • J).det) := by
        rw [wronskianAt, jets, det_of_cons_smul_add_vecMul]
        rfl
    _ = a z ^ (N + 1) * (fderiv ℂ φ z).det * wronskianAt f (φ z) := by
        rw [det_smul, Fintype.card_fin, LinearMap.det_toMatrix']
        ring

/-- A common factor `a` of the `N + 1` functions comes out of the Wronskian as `a ^ (N + 1)`. -/
theorem wronskianAt_mul {a} (ha : AnalyticAt ℂ a z) (hf : ∀ l, AnalyticAt ℂ (f l) z) :
    wronskianAt (fun l x ↦ a x * f l x) z = a z ^ (N + 1) * wronskianAt f z := by
  simpa [ContinuousLinearMap.det] using wronskianAt_mul_comp (φ := id) ha hf analyticAt_id

/-- The Jacobian determinant of an analytic map is analytic. -/
theorem AnalyticAt.det_fderiv (hφ : AnalyticAt ℂ φ z) :
    AnalyticAt ℂ (fun x ↦ (fderiv ℂ φ x).det) z := by
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  exact analyticAt_det fun p q ↦ analyticAt_pi_iff.1 (hφ.fderiv_apply (Pi.single q 1)) p

/-- A complex determinant of size `n` is at most `n!` times the product of the largest entries of
the rows. -/
theorem Matrix.norm_det_le {κ : Type*} [Fintype κ] [DecidableEq κ] (A : κ → κ → ℂ) :
    ‖(of A).det‖ ≤ (Fintype.card κ).factorial * ∏ l, ‖A l‖ := by
  let w := NormedField.toAbsoluteValue ℂ
  simpa [w.arch_eq_one Complex.norm_two] using! w.apply_det_le (A := of A)
    fun l p ↦ (norm_le_pi_norm (A l) p).trans_eq (mul_one _).symm

section Cauchy

variable {d M ε : ℝ} (pos : 0 < d) (hf : ∀ l, DifferentiableOn ℂ (f l) (ball z d))
include pos hf

/-- **Cauchy's estimate** for jets. If holomorphic functions `f_l` are at most `M` on a ball of
radius `d` about `z`, their values and partial derivatives at `z` are at most `M (1 + 1 / d)`. -/
theorem norm_firstJetsAt_le (le : ∀ l, ∀ x ∈ ball z d, ‖f l x‖ ≤ M) :
    ‖firstJetsAt f z‖ ≤ M * (1 + d⁻¹) := by
  refine (pi_norm_le_iff_of_nonempty _).2 fun l ↦ ?_
  have value : ‖f l z‖ ≤ M := le l z (mem_ball_self pos)
  have cauchy : ‖fderiv ℂ (f l) z‖ ≤ M * d⁻¹ :=
    SeveralVariables.norm_fderiv_le_of_forall_mem_ball_norm_le pos (hf l) (le l)
  grw [mul_one_add, ← cauchy, ← value]
  simp [pi_norm_le_iff_of_nonempty, firstJetsAt, Fin.forall_fin_succ, le_add_of_nonneg_of_le,
    ContinuousLinearMap.unit_le_opNorm, Pi.norm_single]

/-- **Cauchy's estimate.** If holomorphic functions `f_l` are at most `M` on a ball of radius `d`
about `z`, their Wronskian at `z` is at most `(N + 1)! (M (1 + 1 / d)) ^ (N + 1)`. -/
theorem norm_wronskianAt_le (le : ∀ l, ∀ x ∈ ball z d, ‖f l x‖ ≤ M) :
    ‖wronskianAt f z‖ ≤ (N + 1).factorial * (M * (1 + d⁻¹)) ^ (N + 1) := by
  grw [wronskianAt, norm_det_le, norm_le_pi_norm, norm_firstJetsAt_le pos hf le]
  simp

/-- Let holomorphic functions `f_l` and `g_l` be at most `M` on a ball of radius `d`, and let `f_l`
be within `ε` of `g_l`. Their Wronskians at the centre differ by at most
`(N + 1)! (N + 1) M ^ N ε (1 + 1 / d) ^ (N + 1)`. -/
theorem norm_wronskianAt_sub_le (hg : ∀ l, DifferentiableOn ℂ (g l) (ball z d))
    (f_le : ∀ l, ∀ x ∈ ball z d, ‖f l x‖ ≤ M) (g_le : ∀ l, ∀ x ∈ ball z d, ‖g l x‖ ≤ M)
    (sub_le : ∀ l, ∀ x ∈ ball z d, ‖f l x - g l x‖ ≤ ε) :
    ‖wronskianAt f z - wronskianAt g z‖ ≤
      (N + 1).factorial * (N + 1) * (M * (1 + d⁻¹)) ^ N * (ε * (1 + d⁻¹)) := by
  -- The determinant is a multilinear map of the rows, of norm at most `(N + 1)!`, and the rows
  -- depend linearly on the functions.
  have nonneg : 0 ≤ M := (norm_nonneg _).trans (f_le 0 z (mem_ball_self pos))
  have sub : firstJetsAt f z - firstJetsAt g z = firstJetsAt (fun l ↦ f l - g l) z := by
    have near := ball_mem_nhds z pos
    simp [firstJetsAt, funext_iff, Fin.forall_fin_succ,
      fderiv_sub ((hf _).differentiableAt near) ((hg _).differentiableAt near)]
  calc _ ≤ (N + 1).factorial * (N + 1) * max ‖firstJetsAt f z‖ ‖firstJetsAt g z‖ ^ N *
          ‖firstJetsAt f z - firstJetsAt g z‖ := by
        simpa using! detRowAlternating.norm_image_sub_le_of_bound (Nat.cast_nonneg _) norm_det_le
          (firstJetsAt f z) (firstJetsAt g z)
    _ ≤ _ := by
        -- Cauchy's estimate for the jets of `f`, `g` and `f - g`:
        grw [sub, norm_firstJetsAt_le pos hf f_le, norm_firstJetsAt_le pos hg g_le, max_self,
          norm_firstJetsAt_le pos (fun l ↦ (hf l).sub (hg l)) sub_le]

end Cauchy

/-- **Schwarz's lemma for volumes.** Let `u` be holomorphic on the closed ball of radius `R` about
`x` in `ℂ^N`. At each point let `‖u‖ ^ ((N + 1) w + 1) ≤ C |W| ^ w` for the Wronskian `W` of some
`N + 1` coordinates of `u`, which may depend on the point. Then `‖u x‖ ≤ B`, where `B` does not
depend on `u` and `x`. -/
theorem exists_norm_le_of_pow_le_wronskianAt (N : ℕ) {w : ℕ} {R : ℝ} (hw : 0 < w) (hR : 0 < R)
    (C : ℝ) : ∃ B, ∀ {ι : Type} [Fintype ι] {u : (Fin N → ℂ) → ι → ℂ} {x},
    DifferentiableOn ℂ u (closedBall x R) →
    (∀ y ∈ closedBall x R, ∃ I : _ → ι,
      ‖u y‖ ^ ((N + 1) * w + 1) ≤ C * ‖wronskianAt (fun l z ↦ u z (I l)) y‖ ^ w) →
    ‖u x‖ ≤ B := by
  -- Apply Hofer's lemma to `φ = ‖u‖ ^ (1 / m)` on the closed ball. It gives a point `y` near `x`
  -- and a radius `d` with `ε φ(x) ≤ d φ(y)`, such that `φ` at most doubles on the ball of radius
  -- `d` about `y`.
  let m := (N + 1) * w
  let ε := R / 3
  have hε : 0 < ε := by positivity
  let K : ℝ := (N + 1).factorial * (2 ^ m * (ε + 1)) ^ (N + 1)
  refine ⟨|C| * K ^ w / ε ^ m, fun {ι _ u x} hu curvature ↦ ?_⟩
  let φ (z : closedBall x R) := ‖u z‖ ^ (m : ℝ)⁻¹
  have root (z) : φ z ^ m = ‖u z‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity)
  have mem : x ∈ closedBall x R := mem_closedBall_self hR.le
  obtain ⟨d, pos, y, d_le, near : dist y.1 x ≤ _, gain, doubling⟩ :=
    hofer (ϕ := φ) ⟨x, mem⟩ ε hε
      (hu.continuousOn.domRestrict.norm.rpow_const fun _ ↦ .inr (by positivity))
      fun _ ↦ by positivity
  have inside : ball y.1 d ⊆ closedBall x R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by grind))
  -- So it is enough to bound `d ^ m ‖u y‖`.
  suffices d ^ m * ‖u y‖ ≤ |C| * K ^ w by
    grw [le_div_iff₀' (by positivity), ← this, ← root, ← root ⟨x, mem⟩, ← mul_pow, gain, mul_pow]
  obtain zero | ne := eq_or_ne (u y) 0
  · simpa [zero] using by positivity
  -- Cauchy's estimate bounds the Wronskian `W` of the hypothesis at `y`.
  have bounded (z) (hz : z ∈ ball y.1 d) : ‖u z‖ ≤ 2 ^ m * ‖u y‖ := by
    grw [← root ⟨z, inside hz⟩, doubling ⟨z, inside hz⟩ (mem_ball'.1 hz).le, mul_pow, root]
  obtain ⟨I, le⟩ := curvature y y.2
  set W := ‖wronskianAt (fun l z ↦ u z (I l)) y‖
  have cauchy : W ≤ K * (‖u y‖ / d) ^ (N + 1) := calc
    W ≤ (N + 1).factorial * (2 ^ m * ‖u y‖ * (1 + d⁻¹)) ^ (N + 1) :=
        norm_wronskianAt_le pos (fun l ↦ (differentiableOn_pi.1 hu (I l)).mono inside)
          fun l z hz ↦ (norm_le_pi_norm ..).trans (bounded z hz)
    _ = (N + 1).factorial * (2 ^ m * (d + 1) * (‖u y‖ / d)) ^ (N + 1) := by field_simp
    _ ≤ _ := by grw [mul_pow, ← mul_assoc, show d + 1 ≤ ε + 1 by linarith]
  -- Put this into the hypothesis, and cancel `(‖u y‖ / d) ^ m`.
  refine le_of_mul_le_mul_right (a := (‖u y‖ / d) ^ m) ?_ (by positivity)
  calc d ^ m * ‖u y‖ * (‖u y‖ / d) ^ m
      = ‖u y‖ ^ (m + 1) := by simp [div_pow, pow_succ, field]
    _ ≤ |C| * (K * (‖u y‖ / d) ^ (N + 1)) ^ w := by grw [le, le_abs_self C, cauchy]
    _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc]

/-- **Schwarz's lemma for volumes, with a weight.** Let `x` be holomorphic on the closed ball of
radius `R` about `z` in `ℂ^N`, and fix a coordinate `x_i`. At each point let
`|x_i| ‖x‖ ^ ((N + 1) w + 1) ≤ C |W| ^ w` for the Wronskian `W` of some `N + 1` coordinates of `x`.
Then `|x_i(z)| ≤ B`, where `B` does not depend on `x`, `i` and `z`. -/
theorem exists_norm_apply_le_of_mul_pow_le_wronskianAt (N : ℕ) {w : ℕ} {R : ℝ} (hw : 0 < w)
    (hR : 0 < R) (C : ℝ) : ∃ B ≥ 0, ∀ {ι : Type} [Fintype ι] {x : (Fin N → ℂ) → ι → ℂ} {z i},
    AnalyticOnNhd ℂ x (closedBall z R) →
    (∀ y ∈ closedBall z R, ∃ I : _ → ι,
      ‖x y i‖ * ‖x y‖ ^ ((N + 1) * w + 1) ≤ C * ‖wronskianAt (fun l z ↦ x z (I l)) y‖ ^ w) →
    ‖x z i‖ ≤ B := by
  -- Bound the vector `u = x_i • x`, which has the entry `x_i ^ 2`.
  obtain ⟨B, schwarz⟩ := exists_norm_le_of_pow_le_wronskianAt N hw hR C
  refine ⟨√B, B.sqrt_nonneg, fun {ι _ x z i} hx curvature ↦ Real.le_sqrt_of_sq_le ?_⟩
  let u (y) := x y i • x y
  suffices ‖u z‖ ≤ B from le_trans (by simpa [u, sq] using norm_le_pi_norm (u z) i) this
  have coord := analyticOnNhd_pi_iff.1 hx
  refine schwarz ((coord i).smul hx).differentiableOn fun y hy ↦ (curvature y hy).imp fun I le ↦ ?_
  -- The `u_(I l)` have the Wronskian `x_i ^ (N + 1) W`.
  set m := (N + 1) * w
  set W := wronskianAt (fun l z ↦ x z (I l)) y
  have wronskian : wronskianAt (fun l z ↦ u z (I l)) y = x y i ^ (N + 1) * W :=
    wronskianAt_mul (coord i y hy) fun l ↦ coord _ y hy
  calc ‖u y‖ ^ (m + 1) = ‖x y i‖ ^ m * (‖x y i‖ * ‖x y‖ ^ (m + 1)) := by
        rw [norm_smul]
        ring
    _ ≤ ‖x y i‖ ^ m * (C * ‖W‖ ^ w) := by gcongr
    _ = C * ‖wronskianAt (fun l z ↦ u z (I l)) y‖ ^ w := by
        rw [wronskian, norm_mul, norm_pow]
        ring
