import Theorems.Roth

/-!
# Fractions near a root of a polynomial

Two estimates behind Thue's theorem in `Theorems.Thue`. A point at which a complex polynomial is
small is close to one of its roots, provided the roots are simple. By Roth's theorem, a fraction
`x / y` is much farther than `1 / |y| ^ 3` from a complex algebraic number that is not rational.
-/

open Filter Polynomial

namespace Theorems.Bridge

/-- For a complex polynomial `f` of degree `d > 0`, every point `z` has a root `α` of `f` with
`|f' α| |z - α| ≤ 2 ^ (d - 1) |f z|`. -/
theorem exists_isRoot_norm_derivative_mul_le {f : ℂ[X]} (degree_pos : 0 < f.natDegree) (z : ℂ) :
    ∃ α, f.IsRoot α ∧
      ‖f.derivative.eval α‖ * ‖z - α‖ ≤ 2 ^ (f.natDegree - 1) * ‖f.eval z‖ := by
  -- Take the root `α` nearest to `z`. Any root is at most twice as far from `α` as from `z`.
  have ne_zero : f ≠ 0 := ne_zero_of_natDegree_gt degree_pos
  obtain ⟨α, root, nearest⟩ := Set.exists_min_image {α | f.IsRoot α} (‖z - ·‖)
    (finite_setOfPred_isRoot ne_zero)
    (Complex.exists_root (natDegree_pos_iff_degree_pos.mp degree_pos))
  refine ⟨α, root, ?_⟩
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr root
  have g_ne_zero : g ≠ 0 := right_ne_zero_of_mul ne_zero
  have splits := IsAlgClosed.splits g
  have norm_eval (w : ℂ) : ‖g.eval w‖ = ‖g.leadingCoeff‖ * (g.roots.map (‖w - ·‖)).prod := by
    simp [splits.eval_eq_prod_roots]
  have twice (β : ℂ) (hβ : β ∈ g.roots) : ‖α - β‖ ≤ 2 * ‖z - β‖ := by
    have farther : ‖z - α‖ ≤ ‖z - β‖ := nearest β (by simp [(isRoot_of_mem_roots hβ).eq_zero])
    linarith [norm_sub_le_norm_sub_add_norm_sub α z β, norm_sub_rev α z]
  have cofactor_le : ‖g.eval α‖ ≤ 2 ^ g.natDegree * ‖g.eval z‖ :=
    calc ‖g.eval α‖ ≤ ‖g.leadingCoeff‖ * (g.roots.map (2 * ‖z - ·‖)).prod := by
          grw [norm_eval, Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) twice]
      _ = 2 ^ g.natDegree * ‖g.eval z‖ := by
          simp [norm_eval, Multiset.prod_map_mul, splits.natDegree_eq_card_roots, mul_left_comm]
  calc _ = ‖g.eval α‖ * ‖z - α‖ := by simp
    _ ≤ 2 ^ g.natDegree * ‖g.eval z‖ * ‖z - α‖ := by gcongr
    _ = _ := by
      simp [natDegree_mul (X_sub_C_ne_zero α) g_ne_zero]
      ring

/-- Roth's lower bound for a complex algebraic number that is not rational. -/
theorem roth_lower_bound_complex {α : ℂ} (algebraic : IsAlgebraic ℚ α) (ne_rat : ∀ q : ℚ, α ≠ q)
    {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, c / (q.den : ℝ) ^ (2 + ε) ≤ ‖q - α‖ := by
  by_cases real : α.im = 0
  · lift α to ℝ using real
    have irrational : Irrational α := fun ⟨q, hq⟩ ↦ ne_rat q (by simp [← hq])
    obtain ⟨c, c_pos, far⟩ := roth_lower_bound
      ((isAlgebraic_algebraMap_iff Complex.ofReal_injective).mp algebraic) irrational hε
    refine ⟨c, c_pos, fun q ↦ (far q).le.trans_eq ?_⟩
    rw [abs_sub_comm, ← Real.norm_eq_abs, ← Complex.norm_real]
    simp
  · refine ⟨|α.im|, abs_pos.mpr real, fun q ↦ ?_⟩
    calc |α.im| / (q.den : ℝ) ^ (2 + ε) ≤ |α.im| :=
          div_le_self (abs_nonneg _) (Real.one_le_rpow (mod_cast q.pos) (by positivity))
      _ ≤ ‖q - α‖ := by simpa using Complex.abs_im_le_norm (q - α)

/-- For a complex algebraic number `α` that is not rational, `|y| ^ 3 |x / y - α|` tends to infinity
with the integer `y`, uniformly in the integer `x`. -/
theorem eventually_lt_pow_three_mul_norm_div_sub {α : ℂ} (algebraic : IsAlgebraic ℚ α)
    (ne_rat : ∀ q : ℚ, α ≠ q) (C : ℝ) :
    ∀ᶠ y : ℤ in cofinite, ∀ x : ℤ, C < |(y : ℝ)| ^ 3 * ‖x / y - α‖ := by
  -- Roth's theorem with the exponent `5 / 2` gives the lower bound `c √|y|`.
  obtain ⟨c, c_pos, far⟩ := roth_lower_bound_complex algebraic ne_rat one_half_pos
  have abs_tendsto : Tendsto (fun y : ℤ ↦ |(y : ℝ)|) cofinite atTop :=
    tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite
  have root_tendsto : Tendsto (fun y : ℤ ↦ c * |(y : ℝ)| ^ (1 / 2 : ℝ)) cofinite atTop :=
    ((tendsto_rpow_atTop one_half_pos).comp abs_tendsto).const_mul_atTop c_pos
  filter_upwards [root_tendsto.eventually_gt_atTop C, eventually_cofinite_ne 0] with y large hy x
  have abs_pos : 0 < |(y : ℝ)| := by positivity
  have den_le : ((x / y : ℚ).den : ℝ) ≤ |(y : ℝ)| := by
    have den_dvd : ((x / y : ℚ).den : ℤ) ∣ y := Rat.divInt_eq_div x y ▸ Rat.den_dvd x y
    exact_mod_cast Int.le_abs_of_dvd hy den_dvd
  calc C < c * |(y : ℝ)| ^ (1 / 2 : ℝ) := large
    _ = |(y : ℝ)| ^ 3 * (c / |(y : ℝ)| ^ (2 + 1 / 2 : ℝ)) := by
      rw [mul_div_left_comm, ← Real.rpow_natCast, ← Real.rpow_sub abs_pos]
      norm_num
    _ ≤ |(y : ℝ)| ^ 3 * (c / ((x / y : ℚ).den : ℝ) ^ (2 + 1 / 2 : ℝ)) := by gcongr
    _ ≤ |(y : ℝ)| ^ 3 * ‖x / y - α‖ := by
      gcongr
      simpa using far (x / y)

/-- For a rational polynomial `f` that is irreducible of degree `d ≥ 3`, `|y| ^ d |f (x / y)|` tends
to infinity with the integer `y`, uniformly in the integer `x`. -/
theorem eventually_lt_pow_mul_norm_aeval_div {f : ℚ[X]} (three_le : 3 ≤ f.natDegree)
    (irreducible : Irreducible f) (C : ℝ) :
    ∀ᶠ y : ℤ in cofinite, ∀ x : ℤ, C < |(y : ℝ)| ^ f.natDegree * ‖aeval (x / y : ℂ) f‖ := by
  -- For large `y` the fraction `x / y` is far from all roots, which are simple and not rational.
  have far : ∀ α ∈ f.rootSet ℂ, ∀ᶠ y : ℤ in cofinite, ∀ x : ℤ,
      2 ^ (f.natDegree - 1) * C < ‖aeval α f.derivative‖ * (|(y : ℝ)| ^ 3 * ‖x / y - α‖) := by
    intro α hα
    have root : aeval α f = 0 := aeval_eq_zero_of_mem_rootSet hα
    have simple : 0 < ‖aeval α f.derivative‖ :=
      norm_pos_iff.mpr (irreducible.separable.aeval_derivative_ne_zero root)
    have ne_rat (q : ℚ) : α ≠ q := by
      rintro rfl
      refine irreducible.not_isRoot_of_natDegree_ne_one (by omega) (x := q) ?_
      exact (aeval_algebraMap_eq_zero_iff ℂ q f).mp root
    simpa only [div_lt_iff₀' simple] using eventually_lt_pow_three_mul_norm_div_sub
      ⟨f, irreducible.ne_zero, root⟩ ne_rat (2 ^ (f.natDegree - 1) * C / ‖aeval α f.derivative‖)
  filter_upwards [(f.rootSet_finite ℂ).eventually_all.mpr far, eventually_cofinite_ne 0]
    with y far hy x
  obtain ⟨α, root, near⟩ : ∃ α : ℂ, aeval α f = 0 ∧
      ‖aeval α f.derivative‖ * ‖x / y - α‖ ≤ 2 ^ (f.natDegree - 1) * ‖aeval (x / y : ℂ) f‖ := by
    simpa [derivative_map, eval_map_algebraMap] using exists_isRoot_norm_derivative_mul_le
      (f := f.map (algebraMap ℚ ℂ)) (by rw [natDegree_map]; omega) (x / y)
  have one_le : 1 ≤ |(y : ℝ)| := mod_cast Int.one_le_abs hy
  refine lt_of_mul_lt_mul_left (a := 2 ^ (f.natDegree - 1)) ?_ (by positivity)
  calc 2 ^ (f.natDegree - 1) * C < ‖aeval α f.derivative‖ * (|(y : ℝ)| ^ 3 * ‖x / y - α‖) :=
        far α (mem_rootSet.mpr ⟨irreducible.ne_zero, root⟩) x
    _ = |(y : ℝ)| ^ 3 * (‖aeval α f.derivative‖ * ‖x / y - α‖) := by ring
    _ ≤ |(y : ℝ)| ^ f.natDegree * (2 ^ (f.natDegree - 1) * ‖aeval (x / y : ℂ) f‖) := by
      grw [near, pow_le_pow_right₀ one_le three_le]
    _ = _ := by ring

end Theorems.Bridge
