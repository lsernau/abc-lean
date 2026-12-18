import Lib.Modular.Expansions.LevelOne

/-!
# The `q`-expansion and the size of `j`

This file derives the basic facts on the modular invariant `j = E₄ ^ 3 / Δ` from its expansion
`q⁻¹ + ⋯` over `ℤ`. Here `q = exp (2 π i τ)`, and expansions are written as Laurent series in
`q_N = exp (2 π i τ / N)` for a level `N`. A holomorphic `SL(2, ℤ)`-invariant function on `ℍ` that
is meromorphic at `∞` is a polynomial in `j`, with coefficients in any additive group that contains
its polar coefficients and constant term (`exists_eq_aeval_jFunction`). For the proof, subtract
powers of `j` until no pole is left; an invariant function without pole is constant. Further,
`max 1 |j|` has the size of `1 / |Δ|` for `Im τ ≥ 1 / 2` (`norm_discriminant_mul_pow_le`,
`inv_norm_discriminant_le`). The results are used for the functions of level `N` in
`Lib.Modular.Functions.Basic` and for the size of Hecke points in `Lib.Modular.Hecke.Height`.

Reference: Serre, A Course in Arithmetic, 1973, ch. VII; Lang, Elliptic Functions, 1973, ch. 3, 4.
-/

open UpperHalfPlane ModularForm Polynomial Real LaurentSeries
open ModularGroup (sl_moeb)
open scoped MatrixGroups Manifold Modular

namespace Modular

variable (N : ℕ) [NeZero N]

/-- The modular invariant `j` together with its Laurent expansion in `q_N = exp (2 π i τ / N)`. -/
noncomputable def jFunction : QSeriesFunction N := levelOneMonomial N 3 0 (-1)

@[simp] theorem coe_jFunction : jFunction N = jInvariant := by
  simp [funext_iff, jFunction, jInvariant, div_eq_mul_inv]

/-- The expansion of `j` has the leading term `q⁻¹ = q_N ^ (-N)`. -/
theorem startsWith_jFunction : StartsWith (jFunction N).series (-N) 1 := by
  simpa [jFunction] using startsWith_levelOneMonomial N 3 0 (-1)

/-- For every constant `z`, the expansion of `j - z` has the leading term `q_N ^ (-N)`. -/
theorem startsWith_jFunction_sub (z : ℂ) :
    StartsWith (jFunction N - algebraMap ℂ _ z).series (-N) 1 := by
  have ne {m : ℤ} (hm : m ≤ -N) : m ≠ 0 := by grind [NeZero.pos N]
  have start := startsWith_jFunction N
  exact ⟨le_orderTop_iff.2 fun m hm => by simp [ne hm.le, start.eq_zero m hm],
    by simp [start.coeff_eq, NeZero.ne]⟩

variable {N} in
/-- As `j` has integer coefficients, those of `c j ^ k` lie in every additive group that contains
`c`. -/
theorem coeff_smul_jFunction_pow_mem {S : AddSubgroup ℂ} {c : ℂ} (hc : c ∈ S) (k : ℕ) (n : ℤ) :
    (c • jFunction N ^ k).series.coeff n ∈ S := by
  have integral : (jFunction N).series ^ k ∈ coeffSubring ⊥ :=
    pow_mem (levelOneMonomial_mem_coeffSubring ⊥) k
  obtain ⟨m, hm⟩ := Subring.mem_bot.1 (integral n)
  simpa [← hm, mul_comm c] using zsmul_mem hc m

/-! ### Invariant functions -/

variable {N} {f : QSeriesFunction N}

section Invariant

variable (hf : ∀ (g : SL(2, ℤ)) τ, f (g • τ) = f τ)
include hf

/-- An `SL(2, ℤ)`-invariant function without pole at `∞` is constant. -/
theorem exists_eq_algebraMap_of_zero_le_orderTop (pole_le : 0 ≤ f.series.orderTop) :
    ∃ c, f = algebraMap ℂ _ c := by
  -- Its largest value on `Im z ≥ 1 / 2` is its largest value on `ℍ`, so it is constant.
  obtain ⟨u, -, largest⟩ := f.hasQExpansion.exists_norm_le pole_le ⟨⟨0, 1 / 2⟩, one_half_pos⟩
  have isMaxOn : IsMaxOn (norm ∘ f) .univ u := fun z _ => by
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_one_half_le_im_smul z
    simpa only [hf] using! largest _ hγ
  exact ⟨f u, QSeriesFunction.ext fun z =>
    f.mdifferentiable.mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_univ
      isOpen_univ trivial isMaxOn trivial⟩

/-- **Liouville's theorem for quotients.** Let `f` and `h` be `SL(2, ℤ)`-invariant. At `∞` let `h`
have order at most `n`, so that `h ≠ 0`, and `f` order at least `n`. If `f` vanishes on `ℍ` at least
to the order of `h`, then `f` is a constant multiple of `h`. -/
theorem exists_eq_smul_of_orderAt_le {h : QSeriesFunction N} {n : ℤ}
    (hh : ∀ (g : SL(2, ℤ)) τ, h (g • τ) = h τ)
    (h_le : h.series.orderTop ≤ n) (le_f : n ≤ f.series.orderTop)
    (le_order : ∀ τ, orderAt h τ ≤ orderAt f τ) : ∃ c : ℂ, f = c • h := by
  -- The quotient `K` is holomorphic, invariant and without pole, so it is constant.
  have ne : h.series ≠ 0 := fun zero => by simp [zero] at h_le
  obtain ⟨K, rfl⟩ := exists_eq_mul_left_of_dvd (QSeriesFunction.dvd_of_orderAt_le ne le_order)
  have invariant (γ : SL(2, ℤ)) : (fun τ => K (γ • τ)) = K :=
    h.hasQExpansion.mul_right_cancel ne (K.mdifferentiable.comp_smul γ) K.mdifferentiable <|
      funext fun τ => by simpa only [map_mul, Pi.mul_apply, hh] using hf γ τ
  have no_pole : 0 ≤ K.series.orderTop := by
    grw [← WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := n)), zero_add, ← h_le]
    rwa [map_mul, HahnSeries.orderTop_mul] at le_f
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_zero_le_orderTop (congrFun <| invariant ·) no_pole
  exact ⟨c, (Algebra.smul_def ..).symm⟩

/-- An `SL(2, ℤ)`-invariant function with a `q`-expansion and without zeros on `ℍ` is constant. -/
theorem exists_eq_algebraMap_of_ne_zero (ne_zero : ∀ τ, f τ ≠ 0) : ∃ c, f = algebraMap ℂ _ c := by
  -- If the function has a pole at `∞`, then `1` is a constant multiple of it.
  obtain nonneg | nonpos := le_total 0 f.series.orderTop
  · exact exists_eq_algebraMap_of_zero_le_orderTop hf nonneg
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, 1 = c • f := exists_eq_smul_of_orderAt_le (by simp) hf nonpos
      (by simp) fun τ => by simp [orderAt_of_ne_zero (ne_zero τ)]
    exact ⟨c⁻¹, QSeriesFunction.ext fun τ => eq_inv_of_mul_eq_one_right congr($hc τ).symm⟩

variable {S : AddSubgroup ℂ}

/-- **The `q`-expansion principle in level one.** An `SL(2, ℤ)`-invariant function with a pole of
order at most `A` in `q_N` is a polynomial of degree at most `A / N` in `j`. If the coefficients of
its expansion in the degrees `n ≤ 0` lie in an additive group `S`, so do those of the polynomial. -/
theorem exists_eq_aeval_jFunction {A : ℕ} (pole_le : (-A : ℤ) ≤ f.series.orderTop)
    (mem : ∀ n ≤ 0, f.series.coeff n ∈ S) :
    ∃ P : ℂ[X], P.natDegree ≤ A / N ∧ (∀ n, P.coeff n ∈ S) ∧ f = P.aeval (jFunction N) := by
  induction A generalizing f with
  | zero =>
    -- Without a pole the function is constant.
    obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_zero_le_orderTop hf pole_le
    have c_mem : c ∈ S := by simpa using mem 0 le_rfl
    exact ⟨C c, by simp, by simp [coeff_C, ite_mem, c_mem], by simp⟩
  | succ A ih =>
    -- Remove the term `c q_N ^ (-(A + 1))` by `c j ^ k`. As `f` is a series in `q`, either
    -- `A + 1 = k N` or `c = 0`.
    set c := f.series.coeff (-(A + 1 : ℕ))
    set k := (A + 1) / N
    have c_mem : c ∈ S := mem _ (by omega)
    have leading : StartsWith (c • jFunction N ^ k).series (-(A + 1 : ℕ)) c := by
      by_cases dvd : N ∣ A + 1
      · rw [← Nat.div_mul_cancel dvd]
        simpa [k] using ((startsWith_jFunction N).pow k).smul c
      · have zero : c = 0 :=
          f.hasQExpansion.coeff_eq_zero_of_not_dvd (hf _) (dvd_neg.not.2 (mod_cast dvd))
        simpa [zero] using startsWith_single _ (0 : ℂ)
    obtain ⟨P, degree_le, P_mem, eq⟩ := ih (f := f - c • jFunction N ^ k)
      (by simp [hf, jInvariant_smul, -sl_moeb])
      (by simpa using StartsWith.le_orderTop_sub (k := -A) ⟨pole_le, rfl⟩ leading) fun n hn => by
      simpa using sub_mem (mem n hn) (coeff_smul_jFunction_pow_mem c_mem k n)
    refine ⟨P + c • X ^ k, ?_, fun n => ?_, by simp [← eq]⟩
    · compute_degree!
      grw [degree_le, A.le_succ]
    · simpa using add_mem (P_mem n) (ite_mem.2 ⟨fun _ => c_mem, fun _ => zero_mem S⟩)

/-- If the coefficients of an `SL(2, ℤ)`-invariant function in the degrees `n ≤ 0` lie in an
additive group `S`, then all its coefficients lie in `S`. -/
theorem coeff_mem_of_forall_nonpos (mem : ∀ n ≤ 0, f.series.coeff n ∈ S)
    (n : ℤ) : f.series.coeff n ∈ S := by
  obtain ⟨A, pole_le⟩ := exists_neg_le_orderTop f.series
  obtain ⟨P, -, P_mem, rfl⟩ := exists_eq_aeval_jFunction hf pole_le mem
  simp only [aeval_eq_sum_range, map_sum, HahnSeries.coeff_sum]
  exact sum_mem fun k _ => coeff_smul_jFunction_pow_mem (P_mem k) k n

end Invariant

/-- The function `j` takes every complex value. -/
theorem jInvariant_surjective : Function.Surjective jInvariant := fun z ↦ by
  -- Otherwise `j - z` has no zero, so is constant. But it has a pole.
  by_contra! omits
  obtain ⟨c, hc⟩ : ∃ c, jFunction 1 - algebraMap ℂ _ z = algebraMap ℂ _ c :=
    exists_eq_algebraMap_of_ne_zero (by simp [jInvariant_smul, -sl_moeb]) (by simpa [sub_eq_zero])
  simpa [hc] using (startsWith_jFunction_sub 1 z).coeff_eq

/-- Every orbit of `SL(2, ℤ)` reaches the height `3 / 4`, a lower bound for `Im τ` on the
fundamental domain. -/
theorem exists_three_div_four_le_im_smul (τ : ℍ) : ∃ γ : SL(2, ℤ), 3 / 4 ≤ (γ • τ).im :=
  (ModularGroup.exists_smul_mem_fd τ).imp fun γ mem ↦ by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd mem, (γ • τ).im_pos]

/-- Every complex number is a value `j τ` with `Im τ ≥ 3 / 4`. -/
theorem exists_eq_jInvariant_and_le_im (z : ℂ) : ∃ τ, z = jInvariant τ ∧ 3 / 4 ≤ τ.im := by
  obtain ⟨τ, rfl⟩ := jInvariant_surjective z
  obtain ⟨γ, high⟩ := exists_three_div_four_le_im_smul τ
  exact ⟨γ • τ, (jInvariant_smul ..).symm, high⟩

/-! ### The size -/

variable {τ : ℍ}

/-- For `Im τ ≥ 1 / 2` the forms `Δ` and `Δ j = E₄ ^ 3` have absolute value at most `e ^ 27`. -/
theorem norm_discriminant_mul_pow_le (hτ : 1 / 2 ≤ τ.im) (i : Fin 2) :
    ‖discriminant τ * jInvariant τ ^ i.1‖ ≤ exp 27 := by
  fin_cases i
  · simpa using (norm_discriminant_mem hτ).2.trans (one_le_exp (by norm_num))
  · grw [pow_one, mul_comm, jInvariant_mul_discriminant, norm_pow, norm_E₄_le hτ]
    norm_num [← exp_nat_mul]

/-- For `Im τ ≥ 1 / 2` one has `1 / |Δ τ| ≤ e ^ 37 max 1 |j τ|`. The constant is not sharp. -/
theorem inv_norm_discriminant_le (hτ : 1 / 2 ≤ τ.im) :
    ‖discriminant τ‖⁻¹ ≤ exp (log⁺ ‖jInvariant τ‖ + 37) := by
  -- By Bernoulli's inequality `1 ≤ |E₄| ^ 3 + 3 |E₄ - 1|`. Here `|E₄| ^ 3 = |j| |Δ|`, and
  -- `E₄ - 1 = O(q)` is at most a multiple of `|Δ| ≥ |q| / 20`.
  have bernoulli : 1 + 3 * (‖E₄ τ‖ - 1) ≤ ‖E₄ τ‖ ^ 3 :=
    mod_cast one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (norm_nonneg _)) 3
  have cube : ‖E₄ τ‖ ^ 3 = ‖jInvariant τ‖ * ‖discriminant τ‖ := by
    rw [← norm_mul, jInvariant_mul_discriminant, norm_pow]
  have close : ‖E₄ τ - 1‖ ≤ 20 ^ 4 * ‖discriminant τ‖ := by
    grw [norm_eisenstein_sub_one_le qExpansion_E₄_coeff hτ, ← (norm_discriminant_mem hτ).1]
    norm_num [Nat.factorial]
    linarith [norm_nonneg (Function.Periodic.qParam 1 τ)]
  calc _ ≤ ‖jInvariant τ‖ + 3 * 20 ^ 4 := by
        rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (discriminant_ne_zero τ))]
        linarith [norm_le_insert (E₄ τ) 1, norm_one (α := ℂ)]
    _ ≤ max 1 ‖jInvariant τ‖ * 20 ^ 5 := by
        linarith [le_max_left 1 ‖jInvariant τ‖, le_max_right 1 ‖jInvariant τ‖]
    _ ≤ _ := by
        grw [posLog_eq_log_max_one (norm_nonneg _), exp_add, exp_log (by positivity),
          twenty_le_exp_three, ← exp_nat_mul]
        gcongr
        norm_num

/-- A nonzero point `c τ + d` of the lattice of `τ` has absolute value at least `min 1 (Im τ)`. -/
theorem le_norm_intCast_mul_add {c d : ℤ} (ne : c * (τ : ℂ) + d ≠ 0) {y : ℝ} (le_one : y ≤ 1)
    (hτ : y ≤ τ.im) : y ≤ ‖c * (τ : ℂ) + d‖ := by
  have one_le {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := mod_cast Int.one_le_abs hk
  obtain rfl | hc := eq_or_ne c 0
  · simpa using le_one.trans (one_le (by simpa using ne))
  · grw [← Complex.abs_im_le_norm, hτ]
    simpa [abs_mul, abs_of_pos, τ.im_pos] using one_le hc

end Modular
