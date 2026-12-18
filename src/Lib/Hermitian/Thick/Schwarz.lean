import Lib.Automorphic.Series.Poincare
import Lib.Complex.SiegelCount
import Lib.Hermitian.Automorphism.RealApproximation

/-!
# Schwarz's lemma on a hermitian domain

This file bounds holomorphic functions on a hermitian symmetric domain by restricting them to discs.
The Lie algebra is `ℝⁿ`, and `x` is within `κ` of `y` if the Hodge norms at the two points agree up
to the factor `κ` (`HodgeNormsComparable`). The slice of a rational subalgebra `U` through a point
`y` that normalises it is the intersection of the domain with `y + U ⊗ ℝ`. The Petersson norm of
weight `k` is `|f(y)| K(y, y) ^ (k / 2)`, with `K` the canonical kernel.

A point of the slice near `y` lies on a holomorphic disc in the slice with centre `y` that stays
near `y` (`HodgeNormsComparable.exists_disc`). On it `√K` is nearly the modulus of a holomorphic
function (`exists_norm_mem_Icc_kernelMetric`). So Schwarz's lemma bounds the Petersson norm near
a zero of high order (`HodgeNormsComparable.peterssonNorm_le_of_vanishesToOrder`) and by its value
at a near point (`IsNormalisedSubalgebra.peterssonNorm_le_add`), with constants that
depend on the domain only through `n`. They are used to bound the dimensions of spaces of
automorphic forms. The file also shows that points near a thick point, one with no very short
nonzero integral vector, are thick, and it treats the points where the norm is comparable with its
supremum (`IsLargeAt`).

Reference: Schwarz's lemma for automorphic forms, as in Siegel's dimension argument; compare Baily,
Borel, Compactification of arithmetic quotients of bounded symmetric domains, 1966.
-/

open Matrix Complex Filter Topology Asymptotics SeveralVariables

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {x y : Fin n → ℝ} {κ r : ℝ}
  {U : Submodule ℚ (Fin n → ℚ)}

/-- If the nonzero integral vectors have squared Hodge norm at least `1 / Z` at `x`, and `y` is
within `κ` of `x`, then they have squared Hodge norm at least `1 / Z'` at `y`, for every
`Z' ≥ Z κ²`. -/
theorem IsThick.of_hodgeNormsComparable {Z Z' : ℝ} (hx : D.IsThick Z x)
    (h : D.HodgeNormsComparable κ x y) (mul_le : Z * κ ^ 2 ≤ Z') : D.IsThick Z' y := by
  refine .mono ⟨h.mem_right, one_le_mul_of_one_le_of_one_le hx.one_le (one_le_pow₀ h.one_le),
    fun a ha => (hx.le a ha).trans ?_⟩ mul_le
  grw [h.le, mul_assoc]
  exact hx.pos.le

/-! ### Discs -/

/-- Let `y` normalise the rational subalgebra `U`, and let `x` be a point of the slice of `U`
through `y` within `κ` of `y`. If `(κ - 1) / (κ + 1) ≤ r (κ' - 1) / (κ' + 1)`, there is a
holomorphic map `β` from the unit disc to the points of the slice within `κ'` of `y`, with `β 0 = y`
and `β r = x`. -/
theorem HodgeNormsComparable.exists_disc (near : D.HodgeNormsComparable κ y x)
    (hU : D.IsNormalisedSubalgebra U y) (hx : x ∈ D.slice U y) {κ' : ℝ} (pos : 0 < r)
    (one_le : 1 ≤ κ') (le : (κ - 1) / (κ + 1) ≤ r * ((κ' - 1) / (κ' + 1))) :
    ∃ β, ChartedSet.IsHolomorphicMap (D.slice U y) D.harishChandraCoord β (Metric.ball (0 : ℂ) 1) ∧
      β 0 = y ∧ β r = x ∧ ∀ w ∈ Metric.ball (0 : ℂ) 1, D.HodgeNormsComparable κ' y (β w) := by
  -- Take the linear disc through `x`. The points within `κ'` form a ball of the spectral norm.
  rw [← slice_periodDomain] at hx ⊢
  obtain ⟨β, holomorphic, centre, through, inside⟩ :=
    (isNormalisedSubalgebra_periodDomain_iff.2 hU).exists_disc hx pos (by bound) <|
      ((hodgeNormsComparable_iff_spectralNorm_le hx.1 hU.mem near.one_le).1 near).trans le
  exact ⟨β, holomorphic, centre, through, fun w hw => (hodgeNormsComparable_iff_spectralNorm_le
    (holomorphic.mapsTo hw).1 hU.mem one_le).2 (inside w hw).2⟩

/-! ### Petersson norms -/

variable {f : (Fin n → ℝ) → ℂ} {k : ℕ}

/-- Near a given point `y` the metric `√K` is nearly the absolute value of a holomorphic function
`e`: within `κ` of `y` the two agree up to the factor `κ ^ n`. Here `n` is the dimension of the Lie
algebra. -/
theorem exists_norm_mem_Icc_kernelMetric (hy : y ∈ D.domain) :
    ∃ e, D.IsHolomorphic e ∧ ∀ {κ x}, D.HodgeNormsComparable κ y x →
      ‖e x‖ ∈ Set.Icc (D.kernelMetric x : ℝ) (κ ^ n * D.kernelMetric x) := by
  -- Let `g` take `y` to the base point. Its factor of automorphy has the modulus `√K(x) / √K(g x)`,
  -- and `κ⁻ⁿ ≤ √K(g x) ≤ 1`.
  obtain ⟨g, hg, -, centre⟩ := exists_isRealAut_mulVec_eq hy base_mem_domain
  refine ⟨_, (automorphyFactor_mem_growthLE (g.map ofReal)).1, fun near => ?_⟩
  have moved := centre ▸ near.mulVec hg
  rw [← hg.kernelMetric_mul_norm_automorphyFactor near.mem_right, ← mul_assoc]
  exact ⟨mul_le_of_le_one_left (norm_nonneg _) (kernelMetric_le_one moved.mem_right),
    le_mul_of_one_le_left (norm_nonneg _) moved.one_le_pow_mul_kernelMetric⟩

/-- **Schwarz's lemma.** Let `y` normalise the subalgebra `U` of the Lie algebra of dimension `n`.
Work on the subdomain `y + U ⊗ ℝ`, and call two points within `κ` if their Hodge norms agree up to
that factor; let `2 κ ≤ 2 ^ E`. Let the Petersson norm in weight `k` of the holomorphic function `f`
be at most `B` within `2 κ` of `y`. If `f` vanishes at `y` to order `t ≥ 2 κ (E n k + l)`, then the
norm is at most `B / 2 ^ l` at each point `x` within `κ` of `y`. -/
theorem HodgeNormsComparable.peterssonNorm_le_of_vanishesToOrder {κ E l t : ℕ} {B}
    (near : D.HodgeNormsComparable κ y x) (hU : D.IsNormalisedSubalgebra U y) (hx : x ∈ D.slice U y)
    (hf : ChartedSet.IsHolomorphic (D.slice U y) D.harishChandraCoord f) (hκ : 2 * κ ≤ 2 ^ E)
    (bound : ∀ z ∈ D.slice U y, D.HodgeNormsComparable (2 * κ) y z → D.peterssonNorm k f z ≤ B)
    (le : 2 * κ * (E * n * k + l) ≤ t) (order : VanishesToOrder f y t (𝓝[D.slice U y] y)) :
    D.peterssonNorm k f x ≤ B / 2 ^ l := by
  -- Write `x = β r` for a disc `β` with centre `y` whose points are within `2 κ` of `y`.
  obtain ⟨r, half, radii, radius⟩ := exists_ratio_radii_pow_le_half (mod_cast near.pos) le_rfl
  obtain ⟨β, hβ, rfl : β 0 = y, rfl : β r = x, close⟩ :=
    near.exists_disc hU hx (by positivity) (by linarith [near.one_le]) radii
  -- On the disc the modulus of some holomorphic `e` lies between `√K` and `2 ^ (E n) √K`.
  obtain ⟨e, he, bounds⟩ := exists_norm_mem_Icc_kernelMetric hU.mem
  have analytic : AnalyticOnNhd ℂ (e ∘ β) (Metric.ball 0 1) :=
    he.analyticOnNhd_comp (hβ.mono_right (Set.sep_subset ..))
  have frame (w) (hw : w ∈ Metric.ball 0 1) :
      ‖e (β w)‖ ∈ Set.Icc (D.kernelMetric (β w) : ℝ) (2 ^ (E * n) * D.kernelMetric (β w)) := by
    simpa [pow_mul] using bounds ((close w hw).mono (mod_cast hκ : (2 * κ : ℝ) ≤ 2 ^ E))
  exact hβ.norm_le_of_vanishesToOrder (μ := D.kernelMetric) analytic frame radius hf
    (fun w hw => bound _ (hβ.mapsTo hw) (close w hw)) le order

/-- **The Petersson norm changes little between near points.** Work on the subdomain `y + U ⊗ ℝ`,
and call two points within `κ` if their Hodge norms agree up to that factor. Let `f` be holomorphic
on the whole domain, with Petersson norm `|f| ≤ B` in weight `k` at the points within `1 + 1 / L` of
`y`, where `L > n k`. Let `A ≥ 1` and `R ≥ 24 A L`. Then `|f|(y) ≤ 3 |f|(x) + B / (2 A)` for all `x`
within `1 + 1 / R` of `y`. -/
theorem IsNormalisedSubalgebra.peterssonNorm_le_add (hU : D.IsNormalisedSubalgebra U y)
    (hf : D.IsHolomorphic f) {L : ℕ} {A B R : ℝ} (hL : n * k < L) (hA : 1 ≤ A)
    (hR : 24 * A * L ≤ R) (bound : ∀ z ∈ D.slice U y,
      D.HodgeNormsComparable (1 + (L : ℝ)⁻¹) y z → D.peterssonNorm k f z ≤ B)
    (hx : x ∈ D.slice U y) (near : D.HodgeNormsComparable (1 + R⁻¹) y x) :
    D.peterssonNorm k f y ≤ 3 * D.peterssonNorm k f x + B / (2 * A) := by
  -- Join `y` to `x` by a disc `β` within `ρ` of `y`, with `x = β r` near to the centre.
  set N := D.peterssonNorm k f
  set ρ : ℝ := 1 + (L : ℝ)⁻¹ with hρ
  set r := (12 * A)⁻¹ with hr
  have one_le : 1 ≤ ρ := by bound
  have radius : (1 + R⁻¹ - 1) / (1 + R⁻¹ + 1) ≤ r * ((ρ - 1) / (ρ + 1)) := by
    have : (1 : ℝ) ≤ L := mod_cast by omega
    have : 0 < R := hR.trans_lt' (by positivity)
    simp [hρ, hr, field]
    nlinarith
  obtain ⟨β, hβ, rfl, rfl, inside⟩ := near.exists_disc hU hx (by positivity) one_le radius
  -- On the disc `G = f e ^ k` has `N ≤ |G| ≤ 3 N`. By Schwarz's lemma it changes little.
  obtain ⟨e, he, bounds⟩ := exists_norm_mem_Icc_kernelMetric hU.mem
  let G (w) := f (β w) * e (β w) ^ k
  have euler : ρ ^ (n * k) ≤ 3 := by grw [hL, Real.one_add_inv_pow_le_exp, Real.exp_one_lt_three]
  have G_le (w) (hw : w ∈ Metric.ball 0 1) : ‖G w‖ ≤ 3 * N (β w) := by
    grw [norm_mul, norm_pow, (bounds (inside w hw)).2, mul_pow, ← pow_mul, euler, mul_left_comm]
    rfl
  have analytic : AnalyticOnNhd ℂ G (Metric.ball 0 1) :=
    have into := hβ.mono_right (Set.sep_subset ..)
    (hf.analyticOnNhd_comp into).mul ((he.analyticOnNhd_comp into).pow k)
  have norm_r : ‖(r : ℂ) - 0‖ = r := by rw [sub_zero, Complex.norm_of_nonneg (by positivity)]
  have mem : (r : ℂ) ∈ Metric.ball 0 1 :=
    mem_ball_iff_norm.2 (norm_r.trans_lt (inv_lt_one_of_one_lt₀ (by linarith)))
  have schwarz := calc ‖G r - G 0‖
    _ ≤ 2 * (3 * B) / 1 * ‖(r : ℂ) - 0‖ :=
      norm_sub_le_of_forall_mem_ball_norm_le analytic.differentiableOn
        (fun w hw => by grw [G_le w hw, bound _ (hβ.mapsTo hw) (inside w hw)]) mem
    _ = B / (2 * A) := by
      rw [norm_r, hr]
      field
  have centre : N (β 0) ≤ ‖G 0‖ := by
    grw [norm_mul, norm_pow, ← (bounds (.refl hU.mem)).1]
    rfl
  linarith [norm_le_insert (G r) (G 0), G_le r mem]

/-! ### Points where a function is large -/

variable (D) in
/-- The function `f` of weight `k` is *large* at `x`, up to the factor `A`: everywhere on the domain
its Petersson norm is less than `A` times that at `x`. So `f` is not zero at `x`. Such points
replace a point of maximum, which need not exist. -/
def IsLargeAt (k : ℕ) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (A : ℝ) : Prop :=
  ∀ y ∈ D.domain, D.peterssonNorm k f y < A * D.peterssonNorm k f x

/-- Where a function is large its Petersson norm is positive. -/
theorem IsLargeAt.pos {A} (large : D.IsLargeAt k f x A) : 0 < D.peterssonNorm k f x :=
  peterssonNorm_nonneg.lt_of_ne' <|
    right_ne_zero_of_mul (peterssonNorm_nonneg.trans_lt (large _ base_mem_domain)).ne'

/-- Where a function is large it is not zero. -/
theorem IsLargeAt.ne_zero {A} (large : D.IsLargeAt k f x A) : f x ≠ 0 :=
  norm_ne_zero_iff.1 (left_ne_zero_of_mul large.pos.ne')

/-- If `f` is large at `x` up to the factor `A`, and the bound `A |f|(x)` is at most `B |f|(y)`,
then `f` is large at `y` up to the factor `B`. -/
theorem IsLargeAt.of_le {A B} (large : D.IsLargeAt k f x A)
    (le : A * D.peterssonNorm k f x ≤ B * D.peterssonNorm k f y) : D.IsLargeAt k f y B :=
  fun z hz ↦ (large z hz).trans_le le

/-- The factor may be increased. -/
theorem IsLargeAt.mono {A B} (large : D.IsLargeAt k f x A) (le : A ≤ B) : D.IsLargeAt k f x B :=
  large.of_le (mul_le_mul_of_nonneg_right le peterssonNorm_nonneg)

/-- Being large at a point of the domain depends only on the values on the domain. -/
theorem IsLargeAt.congr {g A} (large : D.IsLargeAt k f x A) (hx : x ∈ D.domain)
    (eq : D.domain.EqOn f g) : D.IsLargeAt k g x A :=
  fun y hy ↦ by simpa only [peterssonNorm, eq hx, eq hy] using large y hy

/-- The translate `f ∣ g` is large at `x` if and only if `f` is large at `g x`. -/
theorem IsRealAut.isLargeAt_slash_iff {g A} (hg : D.IsRealAut g) (hx : x ∈ D.domain) :
    D.IsLargeAt k (D.slash k g f) x A ↔ D.IsLargeAt k f (g *ᵥ x) A := by
  conv_rhs => rw [IsLargeAt, ← hg.image_domain, Set.forall_mem_image]
  simp +contextual [IsLargeAt, peterssonNorm_slash hg, hx]

/-- **A combination is large where only its largest term remains.** Let the functions `F a` have
Petersson norm less than `B`, and at `x` the norm `1` for `a = q` and `0` otherwise. A nonzero
combination whose largest coefficient is that of `F q` is large at `x` (`IsLargeAt`), up to the
factor `B` times the number of terms. -/
theorem isLargeAt_sum {β : Type} [Fintype β] [DecidableEq β] {F : β → _} {c : β → ℂ} {q B}
    (ne : c ≠ 0) (largest : ‖c q‖ = ‖c‖) (lt : ∀ a, ∀ y ∈ D.domain, D.peterssonNorm k (F a) y < B)
    (node : ∀ a, D.peterssonNorm k (F a) x = if q = a then 1 else 0) :
    D.IsLargeAt k (∑ a, c a • F a) x (Fintype.card β * B) := by
  -- At `x` only the term of `q` is left.
  have one : ‖F q x‖ * D.kernelMetric x ^ k = 1 := by simpa using! node q
  have others (a) (ne : a ≠ q) : F a x = 0 := by
    simpa [peterssonNorm, ne.symm, right_ne_zero_of_mul_eq_one one] using node a
  have value : D.peterssonNorm k (∑ a, c a • F a) x = ‖c‖ := by
    rw [peterssonNorm, Finset.sum_apply, Fintype.sum_eq_single q (by simp +contextual [others])]
    simp [mul_assoc, one, largest]
  intro y hy
  calc _ ≤ ∑ a, ‖c‖ * D.peterssonNorm k (F a) y := by
        grw [peterssonNorm_sum_smul_le, norm_le_pi_norm c]
        exact peterssonNorm_nonneg
    _ < ∑ _ : β, ‖c‖ * B := Finset.sum_lt_sum_of_nonempty ⟨q, Finset.mem_univ q⟩ fun a _ ↦
        mul_lt_mul_of_pos_left (lt a y hy) (norm_pos_iff.2 ne)
    _ = _ := by simp [value, mul_assoc, mul_comm B]

end HermitianDatum
