import Lib.Theta.SiegelSpace.Reduction
import Lib.Theta.Identities.Level
import Lib.Theta.Torus.Product

/-!
# Theta functions as limits of theta nulls

This file writes the theta functions of a period matrix `τ` as limits of theta nulls (values at
zero) in higher dimension, so that results on theta nulls apply to them. The rows `(a, b)` of a real
matrix `x` give points `z = a τ + b`, and `w` has one entry in the upper half plane for each row.
The bordered period matrix `τ.border x w` has `τ` in one corner, the points `z` as further rows and
columns, and `(a zᵀ + z aᵀ) / 2 + diag w` in the opposite corner. Theta series read it through its
quadratic form (`dotProduct_border_mulVec`).

Add `i t` to the last diagonal entries of any period matrix, and let `t → ∞`. In a rescaled theta
null whose characteristic has last entries of absolute value less than `1 / 2`, only the terms
whose index has last entries zero survive (`tendsto_theta_cusp`). For a bordered matrix, and a
characteristic whose second half is zero in the added coordinates, their sum is an explicit factor
times a theta function of `τ` at a combination of the points (`tsum_thetaTerm_border`). If the
sizes, `x` and `Re w` are bounded and `Im w` is large, bordering preserves weak reduction of the
polarization form `Q`, the bound `|Q(m, eᵢ)| ≤ C Q(m, m)` for integer vectors `m`, with a larger `C`
(`isWeaklyReduced_border`). The file is used for theta coordinates on families of abelian varieties.

Reference: Shimura, *On certain reciprocity-laws for theta functions and modular forms*, 1978,
introduction, §6 (Fourier–Jacobi coefficients); Igusa, *Theta Functions*, 1972 (limits of nulls).
-/

open Matrix Complex Filter Topology
open scoped Real UpperHalfPlane

noncomputable section

namespace SiegelSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (τ : SiegelSpace ι)
  (x : Matrix κ (ι ⊕ ι) ℝ) (w : κ → ℍ) {σ : GrowthScale} {s : ℕ}

/-! ### The bordered matrix -/

/-- The real symplectic shear `(P 0; C P⁻ᵀ)` with `P = (1 aᵀ; 0 1)` and
`C = (0 bᵀ; b (b aᵀ - a bᵀ) / 2 + diag c)`, for `x = (a, b)`. For `c = Re w` its inverse takes the
direct sum of `τ` and `diag (i Im w)` to the bordered period matrix `τ.border x w`. -/
def borderShear (c : κ → ℝ) : symplecticGroup (ι ⊕ κ) ℝ :=
  let a := x.toCols₁
  let b := x.toCols₂
  let C := fromBlocks 0 bᵀ b ((2⁻¹ : ℝ) • (b * aᵀ - a * bᵀ) + diagonal c)
  ⟨fromBlocks (fromBlocks 1 aᵀ 0 1) 0 C (fromBlocks 1 0 (-a) 1), by
    -- The matrix `Pᵀ C` is symmetric, as its corner is `(a bᵀ + b aᵀ) / 2 + diag c`.
    simp [C, SymplecticGroup.fromBlocks_mem_iff, fromBlocks_transpose, fromBlocks_multiply]
    module⟩

/-- The bordered period matrix: the image of the direct sum of `τ` and `diag (i Im w)` under the
inverse of `borderShear`. For `x = (a, b)` it has the blocks `τ`, `z = a τ + b` and
`(a zᵀ + z aᵀ) / 2 + diag w`. As `Im w → ∞`, its theta nulls degenerate to theta functions of
`τ`. -/
def border : SiegelSpace (ι ⊕ κ) :=
  (borderShear x fun o => (w o).re)⁻¹ • τ.prod (imDiagonal _ fun o => (w o).im_pos)

/-- The quadratic form of the bordered period matrix at `v = (u, k)`. For `x = (a, b)`, `α = aᵀ k`
and `β = bᵀ k` it is `(u + α)·τ (u + α) + 2 u·β + α·β + ∑ wₒ kₒ²`. -/
theorem dotProduct_border_mulVec (v : ι ⊕ κ → ℂ) :
    let u := v ∘ .inl
    let k := v ∘ .inr
    let α := k ᵥ* x.toCols₁.map ofReal
    let β := k ᵥ* x.toCols₂.map ofReal
    v ⬝ᵥ (τ.border x w).val *ᵥ v =
      (u + α) ⬝ᵥ τ.val *ᵥ (u + α) + 2 * u ⬝ᵥ β + α ⬝ᵥ β + ∑ o, w o * k o ^ 2 := by
  -- The matrix is `Pᵀ ((τ ⊕ i Im w) P + C)`, for the blocks `P`, `C` of the shear.
  intro u k α β
  let a := x.toCols₁.map ofReal
  let b := x.toCols₂.map ofReal
  let W := diagonal fun o => (w o : ℂ)
  have corner : (imDiagonal _ fun o => (w o).im_pos).val =
      W - (diagonal fun o => (w o).re).map ofReal := by
    simp [W, imDiagonal, Complex.ext_iff]
  have blocks : (τ.border x w).val = (fromBlocks 1 aᵀ 0 1)ᵀ *
      fromBlocks τ.val (τ.val * aᵀ + bᵀ) b ((2⁻¹ : ℝ) • (b * aᵀ - a * bᵀ) + W) := by
    rw [border, val_inv_smul _ rfl]
    simp [a, b, prod, corner, fromBlocks_map, fromBlocks_multiply, fromBlocks_add, transpose_map,
      Matrix.map_add, Matrix.map_sub, Matrix.map_smul, map_ofReal_mul, add_comm, -diagonal_map]
  -- Apply the two factors to `v`. Then use `k·b u = β·u` and `k·b α = k·a β`.
  calc _ = Sum.elim (u + α) k ⬝ᵥ
        Sum.elim (τ.val *ᵥ (u + α) + β) (b *ᵥ u + (2⁻¹ : ℝ) • (b *ᵥ α - a *ᵥ β) + W *ᵥ k) := by
        rw [blocks, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp [fromBlocks_mulVec, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, ← mulVec_mulVec,
          mulVec_transpose, add_assoc, a, b, u, k, α, β]
    _ = (u + α) ⬝ᵥ τ.val *ᵥ (u + α) + 2 * u ⬝ᵥ β + α ⬝ᵥ β + k ⬝ᵥ W *ᵥ k := by
        simp [sumElim_dotProduct_sumElim, dotProduct_mulVec k, dotProduct_comm (k ᵥ* b), a, b, α, β]
        ring
    _ = _ := by simp [W, dotProduct, mulVec_diagonal, sq, mul_left_comm]

variable {τ x w} in
/-- **Bordering preserves weak reduction.** The bordered period matrix `τ.border x w` extends `τ` by
the points given by the rows of `x`, with the entries `w o` of the upper half plane in the corner.
Let the polarization form `Q` of `τ` be weakly reduced with a constant `σ s` from the scale `σ`,
that is, `|Q(m, eᵢ)| ≤ σ s · Q(m, m)` for all integer vectors `m`. Let `σ s` also bound the genus,
the number of rows and the entries of `x` and `Re w`, and let each `Im (w o)` be at least `1` and at
least every diagonal entry of `Q`. Then the polarization form of the bordered period matrix is
weakly reduced with the constant `σ (s + 8)`. -/
theorem isWeaklyReduced_border (card : Fintype.card ι ≤ σ s) (hx : ∀ o i, |x o i| ≤ σ s)
    (card' : Fintype.card κ ≤ σ s) (hτ : τ.polarizationForm.IsWeaklyReduced (σ s))
    (re_le : ∀ o, |(w o).re| ≤ σ s) (one_le : ∀ o, 1 ≤ (w o).im)
    (diag_le : ∀ i o, τ.polarizationForm i i ≤ (w o).im) :
    (τ.border x w).polarizationForm.IsWeaklyReduced (σ (s + 8)) := by
  -- The form is `gᵀ B g`, where the shear `g` is unipotent for the blocks `Im w`, `Q`, `(Im w)⁻¹`
  -- of `B`.
  let y (o) := (w o).im
  have pos (o) : 0 < y o := (w o).im_pos
  let g := (borderShear x fun o => (w o).re).1
  let B := (τ.prod (imDiagonal y pos)).polarizationForm
  have B_eq : B = pairBlocks (τ.polarizationForm, diagonal (Sum.elim y y⁻¹)) := by
    rw [← polarizationForm_imDiagonal pos, ← polarizationForm_prod]
  have hB : B.IsWeaklyReduced (σ s) := by
    rw [B_eq]
    refine (hτ.fromBlocks_zero ((IsWeaklyReduced.diagonal ?_).mono (σ.one_le_cast s))).submatrix _
    simp [pos]
  -- Number these blocks `0`, `1`, `2`.
  let r : _ → ℕ := pair (1 : ι ⊕ ι → ℕ) (Sum.elim (0 : κ → ℕ) 2)
  have block : ∀ i j, r i ≠ r j → B i j = 0 := by simp [r, B_eq, pair, directSum_apply]
  have gap : ∀ i j, r j < r i → B i i * B⁻¹ j j ≤ 1 := by
    -- As `B` is symplectic, these products are `Q i i / Im w` and `1 / (Im w Im w')`.
    have inverse (i) : B⁻¹ i i = B i.swap i.swap := inv_polarizationForm_apply_self _ i
    simp only [inverse]
    simpa [r, B_eq, pair, directSum_apply, y, diag_le, UpperHalfPlane.im_pos, mul_inv_le_iff₀,
      inv_mul_le_iff₀] using fun o o' => (inv_le_one_of_one_le₀ (one_le o)).trans (one_le o')
  have unipotent : ∀ i j, r i ≤ r j → g i j = (1 : Matrix _ _ ℝ) i j := by
    simp [g, r, pair, borderShear, Matrix.one_apply]
  -- With `x = (a, b)`, each entry of `g` is zero, one, or an entry of `± x` or of the corner
  -- `(b aᵀ - a bᵀ) / 2 + diag (Re w)`.
  have entry_le (i j) : |g i j| ≤ σ (s + 5) := by
    have half : |(2⁻¹ : ℝ)| ≤ σ s := by grw [← σ.one_le_cast s, abs_inv, abs_two, two_inv_lt_one]
    obtain (i | i) | i | i := i <;> obtain (j | j) | j | j := j <;>
      simp [g, borderShear, Matrix.mul_apply, Matrix.one_apply, diagonal_apply] <;>
      (try split_ifs) <;> small
  rw [border, polarizationForm_inv_smul]
  exact (hB.transpose_mul_mul block gap unipotent entry_le).mono (by small)

/-! ### Its theta nulls -/

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Theta nulls at a cusp.** Let `τ₀` tend to `τ'` and `t` to infinity, and let `τ₁` arise from
`τ₀` by adding `i t` to the last diagonal entries (`above` says this for the quadratic forms). Let
the last entries `k o` of the first half of a characteristic `c` satisfy `|k o| < 1 / 2`. Then
`exp (π t k·k)` times the theta null of `τ₁` with characteristic `c` tends to the sum of the terms
of index `(n, 0)` in the theta series of `τ'`, its leading Fourier–Jacobi coefficient. -/
theorem tendsto_theta_cusp {α : Type} {l : Filter α} {τ' : SiegelSpace (ι ⊕ κ)}
    {τ₀ τ₁ : α → SiegelSpace (ι ⊕ κ)} {t : α → ℝ} (near : Tendsto τ₀ l (𝓝 τ'))
    (high : Tendsto t l atTop)
    (above : ∀ y u, u ⬝ᵥ (τ₁ y).val *ᵥ u = u ⬝ᵥ (τ₀ y).val *ᵥ u + t y * I * ∑ o, u (.inr o) ^ 2)
    {c : (ι ⊕ κ) ⊕ ι ⊕ κ → ℝ} (small : ∀ o, |c (.inl (.inr o))| < 2⁻¹) :
    Tendsto (fun y => exp (π * t y * ∑ o, c (.inl (.inr o)) ^ 2) * (τ₁ y).theta c 0) l
      (𝓝 (∑' n, τ'.thetaTerm c 0 (Sum.elim n 0))) := by
  -- The scaled term of index `n = (n', m)` is `q n = exp (-π t ∑ d)` times the term at `τ₀`, where
  -- `d = (m + k)² - k²` is positive where `m` is not zero.
  let k (o) := c (.inl (.inr o))
  let term (τ : SiegelSpace (ι ⊕ κ)) := τ.thetaTerm c 0
  let d (n : ι ⊕ κ → ℤ) (o) : ℝ := (n (.inr o) + k o) ^ 2 - k o ^ 2
  let q (n y) := Real.exp (-(π * (∑ o, d n o) * t y))
  have scaled (y n) : exp (π * t y * ∑ o, k o ^ 2) * term (τ₁ y) n = q n y * term (τ₀ y) n := by
    simp only [term, thetaTerm, above, q, d, k, ofReal_exp, ← exp_add, Finset.sum_sub_distrib]
    congr 1
    push_cast
    linear_combination π * t y * (∑ o, (n (.inr o) + k o : ℂ) ^ 2) * I_sq
  have d_pos {n o} (ne : n (.inr o) ≠ 0) : 0 < d n o := by
    have one_le : (1 : ℝ) ≤ |(n (.inr o) : ℝ)| := mod_cast Int.one_le_abs ne
    exact sub_pos.2
      (sq_lt_sq.2 (by linarith [abs_sub_abs_le_abs_add (n (.inr o) : ℝ) (k o), small o]))
  have d_nonneg (n o) : 0 ≤ d n o :=
    (eq_or_ne (n (.inr o)) 0).elim (by simp +contextual [d]) (d_pos · |>.le)
  have decay (n) : Tendsto (q n) l (𝓝 (if ∀ o, n (.inr o) = 0 then 1 else 0)) := by
    split_ifs with zero
    · simp [q, d, zero, tendsto_const_nhds]
    obtain ⟨o, ne⟩ := not_forall.1 zero
    have pos : 0 < ∑ o, d n o := Fintype.sum_pos (Pi.lt_def.2 ⟨d_nonneg n, o, d_pos ne⟩)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (high.const_mul_atTop (by positivity))
  -- One majorant serves near `τ'`, so the series converges term by term.
  obtain ⟨M, summable, majorant⟩ := exists_summable_majorant_thetaTerm 1 (x := fun _ => c)
    (z := fun _ => 0) (continuousAt_id' τ') continuousAt_const continuousAt_const
  have dominated : ∀ᶠ y in l, ∀ n, ‖q n y * term (τ₀ y) n‖ ≤ M n := by
    filter_upwards [near.eventually majorant, high.eventually_ge_atTop 0] with y le ht n
    have q_le : ‖(q n y : ℂ)‖ ≤ 1 := by
      simpa [q, -ofReal_exp] using by positivity [Fintype.sum_nonneg (d_nonneg n)]
    grw [norm_mul, q_le, ← le n, weightedTerm, map_one, one_mul, one_mul]
  have continuous (n) : Continuous (term · n) := by
    simp only [term, thetaTerm]
    fun_prop
  have limit : Tendsto (fun y => ∑' n, q n y * term (τ₀ y) n) l
      (𝓝 (∑' n, (if ∀ o, n (.inr o) = 0 then 1 else 0 : ℝ) * term τ' n)) :=
    tendsto_tsum_of_dominated_convergence summable
      (fun n => (decay n).ofReal.mul (((continuous n).tendsto _).comp near)) dominated
  -- Only the indices `(n, 0)` survive.
  have injective :
      Function.Injective (Sum.elim · (0 : κ → ℤ) : (ι → ℤ) → _) := fun _ _ eq => congr($eq ∘ .inl)
  rw [← injective.tsum_eq fun n hn => ⟨n ∘ .inl, by simp_all [funext_iff]⟩] at limit
  simpa [theta, ← tsum_mul_left, ← scaled] using limit

/-- **The leading Fourier–Jacobi coefficient of a bordered matrix.** Extend the first half of the
characteristic `c` by `k`, and the second by zero. The terms of index `(n, 0)` in the theta null add
up to `exp (π i ∑ wₒ kₒ²)` times the unitary theta function at the point `∑ kₒ xₒ`. -/
theorem tsum_thetaTerm_border (c : ι ⊕ ι → ℝ) (k : κ → ℝ) :
    ∑' n, (τ.border x w).thetaTerm (pair c (Sum.elim k 0)) 0 (Sum.elim n 0) =
      exp (π * I * ∑ o, w o * (k o : ℂ) ^ 2) * τ.unitaryTheta c (k ᵥ* x) := by
  -- Let `c = (c₁, c₂)` and `∑ kₒ xₒ = (α, β)`. The unitary theta function is the phase
  -- `exp (π i (c₁·β - c₂·α))` times the theta null with the characteristic `(c₁ + α, c₂ + β)`.
  simp only [unitaryTheta_eq_symplecticPhase_mul_theta, symplecticPhase, theta, ← tsum_mul_left,
    thetaTerm, ← exp_add, dotProduct_border_mulVec]
  -- Compare the exponents of index `n`, with `u = n + c₁`. Both have the terms `∑ wₒ kₒ²` and
  -- `(u + α)·τ (u + α)`. The others agree by bilinearity: `2 u·β + α·β + 2 u·c₂ - c₁·c₂` equals
  -- `(c₁·β - c₂·α) + 2 (u + α)·(c₂ + β) - (c₁ + α)·(c₂ + β)`. Expand all in coordinates.
  refine tsum_congr fun n => congrArg exp ?_
  simp [pair, ↓bilinForm_neg_J, dotProduct, mulVec, vecMul, Finset.sum_add_distrib, add_mul,
    mul_add, mul_comm (c (.inr _) : ℂ)]
  ring

end SiegelSpace
