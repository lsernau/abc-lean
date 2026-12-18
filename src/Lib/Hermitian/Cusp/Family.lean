import Lib.Hermitian.Cusp.Positive
import Lib.Hermitian.BoundedDomain.Kernel
import Lib.Hermitian.Automorphism.RationalGroup

/-!
# Cusps and their unipotent groups

This file studies the translations `exp (∑ z_j ad N_j)` of a hermitian symmetric domain along a
cusp, which generalise `w ↦ w + z` on the upper half plane. Here `D` is a hermitian datum (a Lie
algebra `𝔤` on `ℤⁿ` with such a domain), with Killing form `B`. A cusp (`Cusp`) is given by linearly
independent integral `N_j` with `B(N_j, ·) ≥ 0` on the domain that have degree two for a grading of
`𝔤_ℝ` in the degrees from `-2` to `2`, and so commute.

For `Im z_j ≥ 0` the translation maps the domain into itself (`Cusp.exists_isTranslate`), and for
`z_j ∈ 2 M ℤ` it lies in the congruence subgroup of level `M`. A ray `z = i s t`, `t_j ≥ 0`, lies in
a polydisc, where it has the coordinates `i (1 + s l_j)` (`Cusp.isTranslate_point`). These factors
also tell how the translation changes the invariant metric on automorphic forms
(`Cusp.kernelMetric_mul_norm_automorphyFactor`). This is used in `Lib.Automorphic.Cusp.Growth`.

Reference: Viviani, *A tour on Hermitian symmetric manifolds*, 2013, Thm 4.10, Cor. 4.15 (after Ash,
Mumford, Rapoport, Tai, *Smooth Compactifications of Locally Symmetric Varieties*, 1975, ch. III).
-/

open Matrix Complex Filter

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

/-- A cusp, given by linearly independent nonnegative integral elements `N j` of the top degree of a
five-term grading. They commute and generate a rational nilpotent cone, along which the domain goes
to infinity. For the upper half plane, `m = 1` and `N` is a nilpotent element that generates the
translations `w ↦ w + z`. -/
@[ext]
structure Cusp (D : HermitianDatum n) where
  /-- The number of generators. -/
  m : ℕ
  /-- The generators of the cusp. -/
  N : Fin m → Fin n → ℤ
  /-- Each `B(N j, ·)` is nonnegative on the domain. -/
  mem_nonnegCone : ∀ j, (↑) ∘ N j ∈ D.nonnegCone
  /-- The generators have degree two for one grading of `𝔤_ℝ` in the degrees from `-2` to `2`. -/
  exists_grading : ∃ H : Fin n → ℝ, D.IsBoundedGrading 2 H ∧ ∀ j, (↑) ∘ N j ∈ D.degreePart H 2
  linearIndependent : LinearIndependent ℝ fun j => ((↑) ∘ N j : Fin n → ℝ)

namespace Cusp

variable (c : D.Cusp) {R : Type} [CommRing R]

/-- The number of generators of a cusp is at most the rank of the lattice. -/
theorem card_le : c.m ≤ n := by simpa using c.linearIndependent.fintype_card_le_finrank

/-- The linear combination `∑ z_j N_j` of the generators of a cusp, over any ring. -/
def combination : (Fin c.m → R) →ₗ[R] Fin n → R :=
  Fintype.linearCombination R fun j => (↑) ∘ c.N j

theorem combination_apply (z : Fin c.m → R) : c.combination z = ∑ j, z j • (↑) ∘ c.N j := rfl

section Grading

variable {𝕜 : Type} [RCLike 𝕜]

variable (𝕜) in
/-- Over `ℝ` and over `ℂ`, all combinations of the generators of a cusp have degree two for one
grading in the degrees from `-2` to `2`. -/
theorem exists_combination_mem_degreePart : ∃ H : Fin n → 𝕜,
    D.IsBoundedGrading 2 H ∧ ∀ z, c.combination z ∈ D.degreePart H 2 := by
  obtain ⟨H, grading, mem⟩ := c.exists_grading
  let φ := algebraMap ℝ 𝕜
  have degree (j) : (↑) ∘ c.N j ∈ D.degreePart (φ ∘ H) 2 := by
    simpa [Function.comp_def] using (D.comp_mem_degrees_iff φ).2 (mem j)
  exact ⟨_, grading.comp φ, fun z =>
    c.combination_apply z ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (degree j)⟩

/-- Any two combinations of the generators of a cusp commute. -/
theorem combination_lie_combination (z z' : Fin c.m → 𝕜) :
    ⁅c.combination z, c.combination z'⁆ = 0 :=
  have ⟨_, grading, mem⟩ := c.exists_combination_mem_degreePart 𝕜
  grading.lie_eq_zero (mem z) (mem z')

/-- Every combination `N` of the generators of a cusp has `(ad N)³ = 0`, so the series of
`exp (ad N)` stops after the square. -/
theorem innerAut_combination (z : Fin c.m → 𝕜) :
    D.innerAut 𝕜 (c.combination z) =
      1 + D.ad 𝕜 (c.combination z) + (2⁻¹ : 𝕜) • D.ad 𝕜 (c.combination z) ^ 2 :=
  have ⟨_, grading, mem⟩ := c.exists_combination_mem_degreePart 𝕜
  grading.innerAut_eq (mem z)

end Grading

/-! ### The unipotent group -/

/-- The translation `exp (∑ z_j ad N_j)` along a cusp, as a homomorphism from `ℂᵐ` to the matrices
on `𝔤_ℂ`. On the upper half plane it is `w ↦ w + z`. -/
def translation : AddChar (Fin c.m → ℂ) (Matrix (Fin n) (Fin n) ℂ) where
  toFun z := D.innerAut ℂ (c.combination z)
  map_zero_eq_one' := by simp [LieLattice.innerAut_zero]
  map_add_eq_mul' z z' := by
    rw [map_add, D.innerAut_add_of_commute (c.combination_lie_combination z z')]

open scoped Matrix.Norms.Operator in
/-- The translation by `z` is a holomorphic function of `z`. -/
theorem analyticAt_translation (z : Fin c.m → ℂ) : AnalyticAt ℂ c.translation z :=
  (D.analyticAt_innerAut _).comp (c.combination.toContinuousLinearMap.analyticAt z)

open scoped Matrix.Norms.Operator in
/-- The operator norm of the translation `exp (ad N)` grows at most quadratically in `ad N`. -/
theorem norm_translation_le (z : Fin c.m → ℂ) :
    ‖c.translation z‖ ≤ (‖D.ad ℂ (c.combination z)‖ + 1) ^ 2 := by
  set Z := D.ad ℂ (c.combination z)
  calc _ = ‖1 + Z + (2⁻¹ : ℂ) • Z ^ 2‖ := congrArg _ (c.innerAut_combination z)
    _ ≤ 1 + ‖Z‖ + 2⁻¹ * ‖Z‖ ^ 2 := by
        grw [norm_add₃_le, norm_smul, norm_pow_le' _ two_pos, linfty_opNorm_one_le]
        simp
    _ ≤ _ := by nlinarith [norm_nonneg Z]

/-- The inverse of the translation by `z` is the translation by `-z`. -/
theorem inv_translation (z : Fin c.m → ℂ) : (c.translation z)⁻¹ = c.translation (-z) :=
  inv_eq_right_inv (by simp [← AddChar.map_add_eq_mul])

/-- The translation by a real vector `r` is the complexification of the real inner automorphism
`exp (∑ r_j ad N_j)`. -/
theorem translation_ofReal (r : Fin c.m → ℝ) :
    c.translation (fun j => r j) = (D.innerAut ℝ (c.combination r)).map ofReal :=
  (congrArg (D.innerAut ℂ) (funext fun i => by simp [combination_apply])).trans
    (D.map_innerAut _).symm

/-- For real `t`, the translation by `i t` is `exp (i ad N)` with `N = ∑ t_j N_j`. -/
theorem translation_I_mul (t : Fin c.m → ℝ) :
    c.translation (fun j => I * t j) = D.imaginaryTranslation (c.combination t) :=
  congrArg (D.innerAut ℂ) (funext fun i => by simp [combination_apply, Finset.mul_sum, mul_assoc])

/-- The region of the cusp over `K`: the points `exp (i ∑ t_j ad N_j) · x` of the domain with
`x ∈ K` and all `t_j ≥ 0`. In the upper half plane it is the vertical strip above `K`. -/
def region (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧
    ∃ x ∈ K, D.IsTranslate (c.translation fun j => I * t j) x y}

/-- The translation by `z` is that by `i Im z`, followed by a real automorphism. -/
theorem exists_translation_eq_mul {z : Fin c.m → ℂ} {t : Fin c.m → ℝ} (ht : ∀ j, (z j).im = t j) :
    ∃ σ, D.IsRealAut σ ∧ c.translation z = σ.map ofReal * c.translation fun j => I * t j := by
  have sum : z = (fun j => ((z j).re : ℂ)) + fun j => I * t j :=
    funext (by simp [Complex.ext_iff, ht])
  exact ⟨_, isRealAut_innerAut _, by rw [← c.translation_ofReal, ← AddChar.map_add_eq_mul, ← sum]⟩

/-- For an integral combination `N` of the generators there are integral matrices `A` and `B` with
`exp (2 t ad N) = 1 + t A + t² B` for all real `t`. The factor two clears the denominator of the
quadratic term. -/
theorem exists_innerAut_eq_quadratic (b : Fin c.m → ℤ) : ∃ A B : Matrix (Fin n) (Fin n) ℤ, ∀ t : ℝ,
    D.innerAut ℝ (c.combination fun j => 2 * t * b j) = 1 + t • A.map (↑) + t ^ 2 • B.map (↑) := by
  let A := D.ad ℤ (c.combination b)
  refine ⟨2 • A, 2 • (A * A), fun t => ?_⟩
  have ad_eq : D.ad ℝ (c.combination fun j => 2 * t * b j) = (2 * t) • A.map (↑) := by
    rw [D.map_intCast_ad, ← map_smul]
    congr 1 with i
    simp [combination_apply, Finset.mul_sum, mul_assoc]
  simp only [innerAut_combination, ad_eq, sq, smul_mul_smul_comm, map_intCast_nsmul_eq_smul,
    map_mul_intCast]
  module

/-- For integers `b_j`, the translation by `2 M b` is an element of the principal congruence
subgroup of level `M`. -/
theorem exists_mem_congruenceSubgroup_eq_translation (M : ℕ) (b : Fin c.m → ℤ) :
    ∃ γ ∈ D.congruenceSubgroup M, γ.1.1.map (↑) = c.translation fun j => 2 * M * b j := by
  -- The real automorphism `g = 1 + M A + M² B` is `1 + M (A + M B)`, so congruent to `1` mod `M`.
  obtain ⟨A, B, series⟩ := c.exists_innerAut_eq_quadratic b
  let g := D.innerAut ℝ (c.combination fun j => 2 * M * b j)
  have congruent : g = 1 + (M : ℝ) • (A + M • B).map (↑) :=
    calc g = 1 + (M : ℝ) • A.map (↑) + (M : ℝ) ^ 2 • B.map (↑) := series M
      _ = _ := by
        rw [Matrix.map_add _ Int.cast_add, map_intCast_nsmul_eq_smul]
        module
  obtain ⟨γ, hγ, eq : g = γ.1.1.map (↑)⟩ :=
    (isRealAut_innerAut _).exists_mem_congruenceSubgroup congruent
  have complexified : c.translation (fun j => 2 * M * b j) = g.map ofReal := by
    simpa using c.translation_ofReal fun j => 2 * M * b j
  exact ⟨γ, hγ, by simpa [eq] using! complexified.symm⟩

/-- Adding even integers to the parameters of a translate moves it by an integral automorphism. -/
theorem exists_isTranslate_act (b : Fin c.m → ℤ) : ∃ γ : D.aut, ∀ {z x y},
    D.IsTranslate (c.translation z) x y →
      D.IsTranslate (c.translation fun j => 2 * b j + z j) x (γ • y) := by
  obtain ⟨γ, -, eq⟩ := c.exists_mem_congruenceSubgroup_eq_translation 1 b
  refine ⟨γ, fun {z x y} translate => ?_⟩
  simpa [eq, ← AddChar.map_add_eq_mul, Pi.add_def] using
    translate.trans (isTranslate_act γ translate.1)

/-! ### Rays -/

variable {x y : Fin n → ℝ} {z : Fin c.m → ℂ} {t : Fin c.m → ℝ}

section Polydisc

variable {c} {P : D.Polydisc x} {l : P.ι → ℝ} (eq : c.combination t = P.combination l)
  (pos : ∀ j, 0 < 1 + l j)
include eq pos

/-- Let `∑ t_j N_j` be `∑ l_j e j` in a polydisc at `x`. The translation by `i t` takes `x` to the
point `(i (1 + l_j))`, if these factors are positive. -/
theorem isTranslate_point : D.IsTranslate (c.translation (I * t ·)) x (P.point (1 + l ·)) :=
  c.translation_I_mul t ▸ (P.isTranslate_point pos (by simpa [Pi.sub_def] using eq)).1

/-- Let `∑ t_j N_j = ∑ l_j e j` with all `1 + l_j > 0`, for the generators `e j` of a polydisc at
`x` with the weights `a_j`. A translation `g` by `z` with `Im z = t` multiplies the volume of the
frame `E_x` of `𝔭⁺_x` by `∏ (1 + l_j) ^ a_j`. The volume is `√k(x, x)` before and
`√k(y, y) |j(g, x)|` afterwards, where `y = g x`, `k` is the canonical kernel and `j` the factor of
automorphy. -/
theorem kernelMetric_mul_norm_automorphyFactor (h : D.IsTranslate (c.translation z) x y)
    (ht : ∀ j, (z j).im = t j) : D.kernelMetric y * ‖D.automorphyFactor (c.translation z) x‖ =
      D.kernelMetric x * P.volumeFactor (1 + l ·) := by
  -- Real automorphisms keep volumes, so only the translation by `i t` counts.
  obtain ⟨σ, hσ, factors⟩ := c.exists_translation_eq_mul ht
  rw [← h.frameVolume_mul, factors, Matrix.mul_assoc, hσ.frameVolume_mul, c.translation_I_mul]
  exact (P.isTranslate_point pos (by simpa [Pi.sub_def] using eq)).2

omit pos in
/-- Let `t ≠ 0`, and let `∑ t_j N_j = ∑ l_j e j` with all `l_j > 0`, for the generators `e j` of a
polydisc with the weights `a_j`. Then `∏ (1 + s l_j) ^ a_j`, the factor by which the translation by
`i s t` multiplies volumes, tends to infinity with `s`. -/
theorem tendsto_volumeFactor_smul (hl : ∀ j, 0 < l j) (ne : t ≠ 0) :
    Tendsto (fun s : ℝ => P.volumeFactor (1 + s * l ·)) atTop atTop := by
  -- The polydisc has a factor, as the `N_j` are independent. The product is at least this factor.
  obtain ⟨j⟩ : Nonempty P.ι := by
    contrapose! ne
    exact c.linearIndependent.fintypeLinearCombination_injective
      (eq.trans (by simp [Subsingleton.elim l 0]))
  have linear : Tendsto (fun s => 1 + s * l j) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const (hl j))
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun s hs => ?_) linear
  exact (P.one_le_volumeFactor (c := (1 + s * l ·)) fun j => by bound [hl j]).2 j

end Polydisc

variable (hx : x ∈ D.domain)
include hx

/-- **Rays lie in polydiscs.** Let `t_j ≥ 0` and `N = ∑ t_j N_j`. Then `N = ∑ l_j e j` for a
polydisc at `x` and numbers `l_j > 0`. -/
theorem exists_polydisc (ht : ∀ j, 0 ≤ t j) :
    ∃ (P : D.Polydisc x) (l : P.ι → ℝ), c.combination t = P.combination l ∧ ∀ j, 0 < l j :=
  have ⟨_, _, degree⟩ := c.exists_combination_mem_degreePart ℝ
  have nonneg : c.combination t ∈ D.nonnegCone :=
    c.combination_apply t ▸ sum_mem fun j _ => D.nonnegCone.smul_mem (ht j) (c.mem_nonnegCone j)
  exists_eq_combination nonneg (D.killing_eq_zero_of_mem_degrees (degree t) (degree t)) hx

omit hx in
/-- If all `Im z_j ≥ 0`, the translation `exp (∑ z_j ad N_j)` maps the domain into itself. -/
theorem exists_isTranslate (z : Fin c.m → ℂ) (hz : ∀ j, 0 ≤ (z j).im) (x : Fin n → ℝ)
    (hx : x ∈ D.domain) : ∃ y, D.IsTranslate (c.translation z) x y := by
  -- Translate by `i Im z`, and then apply a real automorphism `σ`.
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc hx hz
  have up : D.IsTranslate (c.translation fun j => I * (z j).im) x (P.point (1 + l ·)) :=
    isTranslate_point eq fun j => by positivity [hl j]
  obtain ⟨σ, hσ, factors⟩ := c.exists_translation_eq_mul (z := z) fun _ => rfl
  exact ⟨_, factors ▸ up.trans (hσ.isTranslate up.1)⟩

omit hx in
/-- A translation `g` by `z` with all `Im z_j ≥ 0` does not decrease volumes: for `y = g x` we have
`√k(x, x) ≤ √k(y, y) |j(g, x)|`. -/
theorem kernelMetric_le_mul_norm_automorphyFactor (hz : ∀ j, 0 ≤ (z j).im)
    (h : D.IsTranslate (c.translation z) x y) :
    D.kernelMetric x ≤ D.kernelMetric y * ‖D.automorphyFactor (c.translation z) x‖ := by
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc h.mem_left hz
  -- In a polydisc the volume is multiplied by `∏ (1 + l_j) ^ a_j ≥ 1`.
  have one_le : 1 ≤ P.volumeFactor (1 + l ·) := (P.one_le_volumeFactor fun j => by bound [hl j]).1
  rw [kernelMetric_mul_norm_automorphyFactor eq (fun j => by positivity [hl j]) h fun _ => rfl]
  exact le_mul_of_one_le_right (by positivity) one_le

variable (ht : ∀ j, 0 ≤ t j) (short : D.hodgeNormSq x (c.combination t) ≤ 1)
include ht short

/-- Let `x` be a point of the domain, let `t_j ≥ 0`, and let `∑ t_j N_j` have Hodge norm at most one
at `x`. Then the translation `g` by `-i t` takes `x` to a point `y` of the domain, the Hodge norms
at `x` and `y` agree up to the factor two (`HodgeNormsComparable`), and
`√k(x, x) ≤ 2 ^ n |j(g, x)|`. Here `√k` is the metric on forms of weight one (`kernelMetric`), `j`
is `automorphyFactor`, and `n` is the dimension of `𝔤`. -/
theorem exists_isTranslate_neg :
    ∃ y, D.IsTranslate (c.translation fun j => -(I * t j)) x y ∧ D.HodgeNormsComparable 2 x y ∧
      D.kernelMetric x ≤ 2 ^ n * ‖D.automorphyFactor (c.translation fun j => -(I * t j)) x‖ := by
  -- As `0 < l_j ≤ 1 / 2`, the factors `1 - l_j` lie between `1 / 2` and `1`.
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc hx ht
  have mem (j) : 1 - l j ∈ Set.Icc 2⁻¹ 2 := by
    have le : l j ≤ 1 / 2 := P.le_half_of_hodgeNormSq_le zero_le_one (by simpa [← eq]) j
    constructor <;> linarith [hl j]
  have pos (j) : 0 < 1 - l j := (mem j).1.trans_lt' (by norm_num)
  replace eq : c.combination (-t) = P.combination (-l) := by simp [eq]
  have down : D.IsTranslate (c.translation fun j => -(I * t j)) x (P.point (1 - l ·)) := by
    simpa using! isTranslate_point eq pos
  refine ⟨_, down, (P.hodgeNormsComparable_point_iff pos one_le_two).2 mem, ?_⟩
  -- So the volume shrinks at most by the factor `2 ^ n`, and the kernel at `y` is at most one.
  have shrink : 1 ≤ 2 ^ n * P.volumeFactor (1 + (-l) ·) := by
    simpa [Polydisc.volumeFactor] using P.volumeFactor_le_pow_mul (c := 1) one_le_two fun j => by
      simpa [inv_le_iff_one_le_mul₀'] using! (mem j).1
  calc (D.kernelMetric x : ℝ) ≤ 2 ^ n * (D.kernelMetric x * P.volumeFactor (1 + (-l) ·)) := by
        grw [mul_left_comm, ← shrink, mul_one]
    _ ≤ _ := by
        grw [← kernelMetric_mul_norm_automorphyFactor eq pos down (by simp),
          kernelMetric_le_one down.1, one_mul]

/-- Let `t_j ≥ 0`, and let `∑ t_j N_j` have Hodge norm at most one at `x`. The translation by `z`
carries `x` into the domain if all `Im z_j ≥ -t_j`. -/
theorem exists_isTranslate_of_neg_le_im (hz : ∀ j, -t j ≤ (z j).im) :
    ∃ y, D.IsTranslate (c.translation z) x y := by
  -- Go down by `t` to a point `p`, and from there up.
  obtain ⟨p, down, -⟩ := c.exists_isTranslate_neg hx ht short
  obtain ⟨y, up⟩ := c.exists_isTranslate (fun j => z j + I * t j)
    (by simpa [neg_le_iff_add_nonneg] using hz) p down.1
  exact ⟨y, by simpa [← AddChar.map_add_eq_mul, Pi.add_def] using down.trans up⟩

end Cusp

end HermitianDatum
