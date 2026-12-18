import Lib.Hermitian.BoundedDomain.Automorphy
import Lib.Hermitian.SymmetricSpace.HodgeBound

/-!
# The canonical kernel on a polydisc

This file computes the canonical kernel `k` of a hermitian symmetric domain in `𝔤_ℝ = ℝⁿ`, a
constant over the Bergman kernel, and compares it with the distance from the base point `y₀`. On the
unit disc `√k(y, y) = 1 - |z|²`.

In a polydisc at `x` (`Polydisc`), a product of half planes with weights `a_j`, the point `(i c_j)`
is the image of `x` under an imaginary translation `exp (i ad N)`, which multiplies the volume of a
frame by `∏ c_j ^ a_j` (`Polydisc.isTranslate_point`). For a polydisc at `y₀`, comparing `N` with
`N / 2` gives `√k(y, y) = ∏ (1 - |z_j|²) ^ a_j` (`Polydisc.kernelMetric_point`). So `√k(y, y) ≤ 1`;
the Hodge norms at `y₀` and `y` agree up to the factor `4 / √k(y, y)`; and if they agree up to `κ`,
then `κⁿ √k(y, y) ≥ 1`. These bounds serve Poincaré series and Schwarz's lemma. Translations along a
subalgebra `U` normalised by `x` keep the slice, the part of the domain in `x + U ⊗ ℝ`.

Reference: Satake, Algebraic Structures of Symmetric Domains, 1980, ch. II, §5 (for the kernel).
-/

open Matrix Complex

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {x y N N' : Fin n → ℝ} {κ : ℝ}

/-! ### Imaginary translations -/

variable (D N) in
/-- The complex automorphism `exp (i ad N)`, for a real vector `N`. For a suitable nilpotent `N` it
is the map `w ↦ w + i` of the upper half plane. -/
abbrev imaginaryTranslation : Matrix (Fin n) (Fin n) ℂ := D.innerAut ℂ (I • ofReal ∘ N)

/-- If `N` and `N'` commute, the imaginary translation by `N + N'` is the product of those by `N`
and by `N'`. -/
theorem imaginaryTranslation_add (commute : ⁅N, N'⁆ = 0) :
    D.imaginaryTranslation (N + N') = D.imaginaryTranslation N * D.imaginaryTranslation N' := by
  rw [← D.innerAut_add_of_commute (by simp [← D.ofReal_comp_lie, commute])]
  exact congrArg (D.innerAut ℂ) (funext (by simp [mul_add]))

/-- If `y = exp (ad Z) · x`, then `x = exp (-ad Z) · y`. -/
theorem IsTranslate.neg {Z} (h : D.IsTranslate (D.innerAut ℂ Z) x y) :
    D.IsTranslate (D.innerAut ℂ (-Z)) y x :=
  ⟨h.mem_left, by simp [h.2, ← Submodule.map_comp, ← mulVecLin_mul, D.innerAut_neg_mul], h.1⟩

/-- If `y = exp (i ad N) · x` with `N ∈ U ⊗ ℝ` for a rational subalgebra `U` normalised by `y`, then
`x` lies in the slice of `U` through `y`. -/
theorem IsNormalisedSubalgebra.mem_slice_of_imaginaryTranslation {U}
    (hU : D.IsNormalisedSubalgebra U y) (hN : N ∈ U.realSpan)
    (h : D.IsTranslate (D.imaginaryTranslation N) x y) : x ∈ D.slice U y :=
  hU.mem_slice_of_isTranslate
    (neg_mem (Submodule.smul_mem _ I (Submodule.ofReal_mem_piBaseChange_iff.2 hN))) h.neg

namespace Polydisc

variable (P : D.Polydisc x) {c c' : P.ι → ℝ}

variable (c) in
/-- The product `∏ c_j ^ a_j`, with the weights `a_j` of the polydisc. It is the factor by which
the translation from the centre to the point `(i c_j)` multiplies volumes (`isTranslate_point`). -/
def volumeFactor : ℝ := ∏ j, c j ^ P.weight j

theorem volumeFactor_pos (hc : ∀ j, 0 < c j) : 0 < P.volumeFactor c :=
  Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hc j) _

/-- If `0 < c_j ≤ q c'_j` with `q ≥ 1`, then `∏ c_j ^ a_j ≤ q ^ n ∏ c'_j ^ a_j`, as the weights
add up to at most `n`. -/
theorem volumeFactor_le_pow_mul {q : ℝ} (hq : 1 ≤ q)
    (le : ∀ j, c j ∈ Set.Ioc 0 (q * c' j)) : P.volumeFactor c ≤ q ^ n * P.volumeFactor c' :=
  have pos (j) : 0 < c' j := pos_of_mul_pos_right ((le j).1.trans_le (le j).2) (by positivity)
  calc _ ≤ ∏ j, (q * c' j) ^ P.weight j :=
        Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (le j).1.le _)
          fun j _ => Real.rpow_le_rpow (le j).1.le (le j).2 (by linarith [P.one_le_weight j])
    _ = q ^ (∑ j, P.weight j) * P.volumeFactor c' := by
        simp only [Real.mul_rpow (zero_le_one.trans hq) (pos _).le, Finset.prod_mul_distrib,
          Real.rpow_sum_of_pos (one_pos.trans_le hq), volumeFactor]
    _ ≤ _ := by
        have nonneg := (P.volumeFactor_pos pos).le
        grw [P.sum_weight_le, Real.rpow_natCast]

/-- If all `c_j` are at least one, then `∏ c_j ^ a_j` is at least `1` and each `c_j`, as the weights
are at least one. -/
theorem one_le_volumeFactor (hc : ∀ j, 1 ≤ c j) :
    1 ≤ P.volumeFactor c ∧ ∀ i, c i ≤ P.volumeFactor c := by
  have le (j) : c j ≤ c j ^ P.weight j := Real.self_le_rpow_of_one_le (hc j) (P.one_le_weight j)
  have one_le (j) : 1 ≤ c j ^ P.weight j := (hc j).trans (le j)
  refine ⟨Finset.one_le_prod₀ fun j _ => one_le j, fun i => (le i).trans ?_⟩
  simpa using! Finset.prod_mono_set_of_one_le₀ one_le (Finset.subset_univ {i})

/-- **A translation is a product of two dilations**, in each half plane of a polydisc at `x`. Let
`t_j = log c_j` and `M = ∑ t_j e j`, where `e j` generates the translations of the `j`-th half
plane, and let `T = [M, x]` (`flatVector`). The map `w ↦ w + i (c_j - 1)` is the dilation
`exp (ad (i M - T))` by `1 / c_j` about `i`, followed by the dilation `exp (ad T)` by `c_j` about
`0`. -/
theorem imaginaryTranslation_eq_mul (hc : ∀ j, 0 < c j) {t} (ht : t = fun j => (c j).log) :
    D.imaginaryTranslation (P.combination (c - 1)) = (D.innerAut ℝ (P.flatVector t)).map ofReal *
      D.innerAut ℂ (I • ofReal ∘ P.combination t - ofReal ∘ P.flatVector t) := by
  set T := P.flatVector t
  set M := P.combination t
  set ξ := I • ofReal ∘ M - ofReal ∘ T
  -- The translation `e` by `i`, with the generator `W = ∑ e j`, takes `-T` to `ξ`.
  let W := P.combination 1
  let e := D.imaginaryTranslation W
  have bracket : ⁅W, T⁆ = -M := by simp [← lie_skew W, T, W, M, P.flatVector_lie_combination]
  have commute : ⁅W, M⁆ = 0 := P.combination_lie_combination ..
  have conj : e *ᵥ (-ofReal ∘ T) = ξ := by
    rw [D.innerAut_mulVec_of_lie_lie_eq_zero] <;>
      simp [ξ, ← D.ofReal_comp_lie, bracket, commute, neg_add_eq_sub]
  -- The dilation `g` takes `W` to `∑ c_j e j`. Compare both sides after multiplying by `e`.
  let g := (D.innerAut ℝ T).map ofReal
  have hom : D.IsEndomorphism g := (D.isRealAut_innerAut T).isHom.map ofRealHom
  have scales : D.innerAut ℝ T *ᵥ W = P.combination (c - 1) + W := by
    simpa [T, W, ht] using (P.innerAut_mulVec_combination hc).1
  have aut : D.IsAutomorphism e := D.isAutomorphism_innerAut _
  refine aut.isUnit.mul_right_cancel ?_
  calc _ = D.imaginaryTranslation (P.combination (c - 1) + W) * g * D.innerAut ℂ (-ofReal ∘ T) := by
        rw [← imaginaryTranslation_add (P.combination_lie_combination ..)]
        simp only [g, D.map_innerAut, mul_assoc, D.innerAut_mul_neg, mul_one, W]
    _ = g * e * D.innerAut ℂ (-ofReal ∘ T) := by
        rw [hom.mul_innerAut, mulVec_smul, ← ofReal_comp_mulVec, scales]
    _ = g * D.innerAut ℂ ξ * e := by
        rw [mul_assoc, aut.isHom.mul_innerAut, conj, mul_assoc]

/-- **Translations in a polydisc** at `x`, with the generators `e j` and the weights `a_j`. The map
`g = exp (i ad N)` with `N = ∑ (c_j - 1) e j`, acting on the compact dual, takes `x` to the point
`(i c_j)`. It multiplies the volume `√k(x, x)` of the frame `E_x` of `𝔭⁺_x` by `∏ c_j ^ a_j`. -/
theorem isTranslate_point (hc : ∀ j, 0 < c j) (hN : N = P.combination (c - 1)) :
    D.IsTranslate (D.imaginaryTranslation N) x (P.point c) ∧
      D.frameVolume (D.imaginaryTranslation N * D.hodgeFrame x) =
        D.kernelMetric x * P.volumeFactor c := by
  -- The translation is `exp (ad ξ)`, which fixes `x`, followed by a real map, which keeps volumes.
  rw [hN, P.imaginaryTranslation_eq_mul hc rfl]
  set t := fun j => (c j).log
  set M := P.combination t
  set ξ := I • ofReal ∘ M - ofReal ∘ P.flatVector t
  have real := D.isRealAut_innerAut (P.flatVector t)
  -- The vector `ξ = (ad μ + 1) (i M)`, where `μ = -i x`, lies in `F⁰_x`.
  have mem : ξ ∈ D.hodgeFiltration x := ⟨I • ofReal ∘ M, by
    simp [ξ, M, flatVector, hodgeCocharacter_apply, smul_smul, D.ofReal_comp_lie, sub_eq_add_neg,
      add_comm]⟩
  obtain ⟨fixes, factor⟩ := isTranslate_innerAut_self P.mem mem
  -- Its factor has the modulus `exp (B(x, M) / 2)`.
  have killing (v) : ofReal ∘ v ⬝ᵥ D.killing ℂ *ᵥ ofReal ∘ x = (v ⬝ᵥ D.killing ℝ *ᵥ x : ℝ) :=
    (D.map_dotProduct_killing_mulVec v x ofRealHom).symm
  have value : (ξ ⬝ᵥ D.killing ℂ *ᵥ hodgeCocharacter x / 2).re = ∑ j, t j * P.weight j := by
    simp [ξ, hodgeCocharacter_apply, mulVec_neg, mulVec_smul, killing, M, D.killing_comm _ x,
      P.killing_combination]
  refine ⟨fixes.trans (real.isTranslate P.mem), ?_⟩
  calc _ = D.kernelMetric x * ‖D.automorphyFactor (D.innerAut ℂ ξ) x‖ := by
        rw [Matrix.mul_assoc, real.frameVolume_mul, fixes.frameVolume_mul]
    _ = D.kernelMetric x * P.volumeFactor c := by
        simp only [factor, norm_exp, value, Real.exp_sum, volumeFactor, t,
          Real.rpow_def_of_pos (hc _)]

end Polydisc

/-! ### The kernel and the distance from the base point -/

/-- The translation `g = exp (i ad N)` is self-adjoint for the hermitian Killing form. So the factor
`j(g², y₀)` has as its modulus the squared volume of `g T`, for the frame `T` at the base point. -/
theorem norm_automorphyFactor_imaginaryTranslation_add_self :
    ‖D.automorphyFactor (D.imaginaryTranslation (N + N)) D.base‖ =
      D.frameVolume (D.imaginaryTranslation N * D.hodgeFrame D.base) ^ 2 := by
  rw [imaginaryTranslation_add (lie_self N)]
  set g := D.imaginaryTranslation N
  -- The adjoint of `ad ν` is `ad (-ν̄)`, so `ad (i N)` and its exponential `g` are self-adjoint.
  have adjoint : gᴴ * D.killing ℂ = D.killing ℂ * g := by
    have real : -star (I • ofReal ∘ N) = I • ofReal ∘ N := by simp [Pi.star_def, funext_iff]
    simpa only [exp_conjTranspose, real] using!
      (mul_exp_eq_exp_mul (D.conjTranspose_ad_mul_killing (I • ofReal ∘ N)).symm).symm
  -- Hence the matrix that defines `j(g², y₀)` is the Gram matrix of `g T`.
  let T := D.baseFrame
  have gram : Tᴴ * D.killing ℂ * (g * g * T) = (g * T)ᴴ * D.killing ℂ * (g * T) := by
    rw [conjTranspose_mul, Matrix.mul_assoc _ gᴴ, adjoint]
    simp only [Matrix.mul_assoc]
  rw [frameVolume, ← NNReal.coe_pow, NNReal.sq_sqrt, automorphyFactor, coframe, hodgeFrame_base,
    gram, coe_nnNorm]

/-- **The kernel on a polydisc** at the base point: at `y = (i c_j)` one has
`√k(y, y) = ∏ (1 - τ_j²) ^ a_j`, where `τ = (c - 1) / (c + 1)` is the coordinate in the disc and
`1 / (1 - τ²) = ((1 + c) / 2)² / c`. -/
theorem Polydisc.kernelMetric_point (P : D.Polydisc D.base) {c} (hc : ∀ j, 0 < c j) :
    D.kernelMetric (P.point c) = (P.volumeFactor fun j => ((1 + c j) / 2) ^ 2 / c j)⁻¹ := by
  -- Half of the translation to `(i c_j)` leads to the point `(i m_j)`, `m_j = (1 + c_j) / 2`.
  let m (j) := (1 + c j) / 2
  have hm (j) : 0 < m j := by positivity [hc j]
  let N := P.combination (m - 1)
  have double : N + N = P.combination (c - 1) := by
    rw [← map_add]
    exact congrArg _ (funext fun j => show m j - 1 + (m j - 1) = c j - 1 by ring)
  -- The volume for the whole translation is `√k(y, y)` times the squared volume for the half.
  obtain ⟨up, volume⟩ := P.isTranslate_point hc double
  have whole : D.kernelMetric (P.point c) * P.volumeFactor m ^ 2 = P.volumeFactor c := by
    simpa only [up.frameVolume_mul, (P.isTranslate_point hm (N := N) rfl).2,
      norm_automorphyFactor_imaginaryTranslation_add_self, kernelMetric_base, NNReal.coe_one,
      one_mul] using volume
  calc _ = P.volumeFactor c / P.volumeFactor m ^ 2 :=
        eq_div_of_mul_eq (by positivity [P.volumeFactor_pos hm]) whole
    _ = (P.volumeFactor fun j => m j ^ 2 / c j)⁻¹ := by
        simp only [volumeFactor, sq, Real.div_rpow (mul_self_nonneg _) (hc _).le, inv_div,
          Real.mul_rpow (hm _).le (hm _).le, Finset.prod_div_distrib, Finset.prod_mul_distrib]

/-- At the point `y = (i c_j)`, `c_j > 1`, of a polydisc at the base point, the root `√k(y, y)` of
the canonical kernel (`kernelMetric`) is at most `1` and at most each `4 / c_j`. So it decays as `y`
moves out. -/
theorem Polydisc.kernelMetric_point_le (P : D.Polydisc D.base) {c} (hc : ∀ j, 1 < c j) :
    (D.kernelMetric (P.point c) : ℝ) ≤ 1 ∧ ∀ j, c j ≤ 4 / D.kernelMetric (P.point c) := by
  -- Each factor `((1 + c_j) / 2)² / c_j` of `1 / √k` is at least `1` and at least `c_j / 4`.
  have pos (j) : 0 < c j := one_pos.trans (hc j)
  rw [P.kernelMetric_point pos, div_inv_eq_mul]
  have large (j) : 1 ≤ ((1 + c j) / 2) ^ 2 / c j :=
    (one_le_div (pos j)).2 (by linarith [sq_nonneg (1 - c j)])
  have ⟨one_le, factor_le⟩ := P.one_le_volumeFactor large
  refine ⟨inv_le_one_of_one_le₀ one_le, fun j => ?_⟩
  calc c j ≤ 4 * (((1 + c j) / 2) ^ 2 / c j) := by
        rw [← mul_div_assoc, le_div_iff₀ (pos j)]
        linarith [pos j]
    _ ≤ _ := by grw [factor_le j]

theorem kernelMetric_le_one (hy : y ∈ D.domain) : (D.kernelMetric y : ℝ) ≤ 1 := by
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hy base_mem_domain
  exact (P.kernelMetric_point_le hc).1

/-- **The kernel decays with the distance**: the Hodge norms at the base point and at `y` agree up
to the factor `4 / √k(y, y)`. -/
theorem hodgeNormsComparable_div_kernelMetric (hy : y ∈ D.domain) :
    D.HodgeNormsComparable (4 / D.kernelMetric y) D.base y := by
  have one_le : 1 ≤ 4 / (D.kernelMetric y : ℝ) :=
    (one_le_div (NNReal.coe_pos.2 (kernelMetric_pos hy))).2 (by linarith [kernelMetric_le_one hy])
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hy base_mem_domain
  exact (P.hodgeNormsComparable_point_iff_le hc one_le).2 (P.kernelMetric_point_le hc).2

/-- If the Hodge norms at the base point and at `y` agree up to the factor `κ`, then `√k(y, y)` is
at least `κ ^ (-n)`. -/
theorem HodgeNormsComparable.one_le_pow_mul_kernelMetric (h : D.HodgeNormsComparable κ D.base y) :
    1 ≤ κ ^ n * D.kernelMetric y := by
  -- At `y = (i c_j)` one has `1 / √k = ∏ f_j ^ a_j` with `f_j ≤ c_j ≤ κ`, so `1 / √k ≤ κ ^ n`.
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point h.mem_right h.mem
  have pos (j) : 0 < c j := one_pos.trans (hc j)
  let f (j) := ((1 + c j) / 2) ^ 2 / c j
  have f_pos (j) : 0 < f j := by positivity [pos j]
  have f_le (j) : f j ≤ κ :=
    calc _ ≤ c j := (div_le_iff₀ (pos j)).2 (by nlinarith [hc j])
      _ ≤ κ := (P.hodgeNormsComparable_point_iff_le hc h.one_le).1 h j
  have product : P.volumeFactor f ≤ κ ^ n := by
    simpa [Polydisc.volumeFactor] using
      P.volumeFactor_le_pow_mul (c' := 1) h.one_le (by simp [f_pos, f_le])
  have kernel : D.kernelMetric (P.point c) = (P.volumeFactor f)⁻¹ := P.kernelMetric_point pos
  rwa [kernel, le_mul_inv_iff₀ (P.volumeFactor_pos f_pos), one_mul]

end HermitianDatum
