import Lib.LinearAlgebra.Denominator.Basic

/-!
# Integer relations near a real relation

This file turns an infinite linear relation with real weights into finite relations with rational or
integer weights. The `v i` are vectors of a rational vector space `D`, the weights `w i` are
positive reals, and the relation says that `∑ w i * l (v i)` converges unconditionally to zero for
every linear form `l` on `D`.

Then on every large enough finite set of indices there is an exact relation with rational weights
within a factor two of the `w i` (`eventually_exists_sum_smul_eq_zero`). Convergence forces the
`v i` to span a space of finite dimension, so the error from truncating and rounding can be absorbed
in the weights of a basis. The version modulo a subgroup, with natural weights
(`exists_sum_nsmul_mem_of_hasSum`), gives the multiplicities in a relation among Hecke
correspondences (`New.Corollaries.Serre.Abel.HeckeRelation`).
-/

open Filter Submodule

variable {ι D : Type*} [AddCommGroup D] [Module ℚ D] {v : ι → D} {w : ι → ℝ}

/-- **Rational relations near a real one.** Let `w i > 0` and `∑ w i * l (v i) = 0` for every
`ℚ`-linear form `l`. Then for every large enough finite set `s` there are rationals `a i` with
`w i / 2 < a i < 2 w i` on `s` and `∑ i ∈ s, a i • v i = 0`. The error of rounding is absorbed in
the weights of a basis, as in Bruinier, *Borcherds products with prescribed divisor* (2017), proof
of Proposition 3.1. -/
theorem eventually_exists_sum_smul_eq_zero (hw : ∀ i, 0 < w i)
    (relation : ∀ l : Module.Dual ℚ D, HasSum (fun i => w i * l (v i)) 0) :
    ∀ᶠ s : Finset ι in atTop, ∃ a : ι → ℚ,
      (∀ i ∈ s, (a i : ℝ) ∈ Set.Ioo (w i / 2) (2 * w i)) ∧ ∑ i ∈ s, a i • v i = 0 := by
  -- Take a basis among the `v k`. A linear form can take arbitrary values on it, so convergence
  -- forces it to be finite.
  classical
  obtain ⟨I, -, -, spans, indep⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℚ v) (Set.empty_subset Set.univ)
  have extend (u : ι → ℚ) : ∃ l : Module.Dual ℚ D, ∀ k ∈ I, l (v k) = u k := by
    let basis := Module.Basis.span indep.linearIndependent
    obtain ⟨l, hl⟩ := (basis.constr ℚ (u ·)).exists_extend
    exact ⟨l, fun k hk => by simp [← basis.constr_basis ℚ (u ·) ⟨k, hk⟩, ← hl, basis]⟩
  have finite : I.Finite := by
    obtain ⟨l, hl⟩ := extend fun k => ⌈(w k)⁻¹⌉
    have small : ∀ᶠ k in cofinite, w k * l (v k) < 1 :=
      (relation l).summable.tendsto_cofinite_zero.eventually_lt_const zero_lt_one
    exact (eventually_cofinite.1 small).subset fun k hk => by
      simpa [hl k hk, ← inv_le_iff_one_le_mul₀' (hw k)] using Int.le_ceil (w k)⁻¹
  lift I to Finset ι using finite
  -- The forms `l k` are the coordinates in this basis, extended by zero for `k ∉ I`.
  choose l hl using fun k => extend (Pi.single k 1)
  have coordinates (i) :
      (∀ k ∉ I, l k (v i) = 0) ∧ ∀ s ≥ I, ∑ k ∈ s, l k (v i) • v k = v i := by
    obtain ⟨a, eq⟩ := (mem_span_image_finset_iff_exists_fun' ℚ).1 (spans ⟨i, trivial, rfl⟩)
    simp +contextual [← eq, hl, Pi.single_apply]
  -- Correct weights `u` by the coordinates of `∑ i ∈ s, u i • v i`. For `u = w` these tend to zero.
  let corrected (s : Finset ι) (u : ι → ℝ) (k) := u k - ∑ i ∈ s, u i * l k (v i)
  have small : ∀ᶠ s in atTop, ∀ k ∈ I, corrected s w k ∈ Set.Ioo (w k / 2) (2 * w k) :=
    I.eventually_all.2 fun k _ => (Tendsto.const_sub (w k) (relation (l k))).eventually_mem
      (Ioo_mem_nhds (by simp [hw k]) (by simp [hw k]))
  filter_upwards [small, eventually_ge_atTop I] with s mem subset
  -- So the corrections are small for all `u` near `w`. Take a rational `u`.
  have near : ∀ᶠ u in nhds w, ∀ k ∈ s, corrected s u k ∈ Set.Ioo (w k / 2) (2 * w k) := by
    refine s.eventually_all.2 fun k _ =>
      ContinuousAt.eventually_mem (by fun_prop) (isOpen_Ioo.mem_nhds ?_)
    by_cases basic : k ∈ I
    · exact mem k basic
    · simp [corrected, (coordinates _).1 k basic, hw k]
  obtain ⟨u, u_mem⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds near
  refine ⟨fun k => u k - ∑ i ∈ s, u i * l k (v i), by simpa [corrected] using u_mem, ?_⟩
  calc _ = ∑ k ∈ s, u k • v k - ∑ i ∈ s, u i • ∑ k ∈ s, l k (v i) • v k := by
        simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, mul_smul]
        rw [Finset.sum_comm]
    _ = 0 := by simp [(coordinates _).2 s subset]

/-- **Integer relations near a real one.** Let `w i > 0` and `∑ w i * l (v i) = 0` for every linear
form `l` that vanishes on the subgroup `V`, and let `s₀` be a finite set of indices. Then there are
natural numbers `d > 0` and `b i`, almost all zero, with `∑ b i • v i ∈ V`, such that `b i / d` is
at most `2 w i` for all `i`, and at least `w i / 2` on `s₀`. -/
theorem exists_sum_nsmul_mem_of_hasSum {V : AddSubgroup D} (hw : ∀ i, 0 < w i)
    (relation : ∀ l : Module.Dual ℚ D, (∀ x ∈ V, l x = 0) → HasSum (fun i => w i * l (v i)) 0)
    (s₀ : Finset ι) : ∃ d : ℕ, 0 < d ∧ ∃ b : ι →₀ ℕ, (∀ i ∈ s₀, d * (w i / 2) ≤ b i) ∧
      (∀ i, b i ≤ d * (2 * w i)) ∧ (b.sum fun i k => k • v i) ∈ V := by
  -- Round the relation in the quotient by the span `W` of `V`.
  classical
  let W := span ℚ (V : Set D)
  have kills (l : Module.Dual ℚ (D ⧸ W)) (x) (hx : x ∈ V) : l (W.mkQ x) = 0 := by
    simp [(Quotient.mk_eq_zero W).2 (subset_span hx)]
  obtain ⟨s, subset, a, a_mem, sum_eq⟩ := ((eventually_ge_atTop s₀).and <|
    eventually_exists_sum_smul_eq_zero (v := fun i => W.mkQ (v i)) hw
      fun l => relation (l ∘ₗ W.mkQ) (kills l)).exists
  have exact : ∑ i ∈ s, a i • v i ∈ W :=
    (Quotient.mk_eq_zero W).1 (by simpa only [← map_smul, ← map_sum] using! sum_eq)
  -- Clear the denominators of the sum and of the weights.
  obtain ⟨t, t_pos, multiple⟩ : ∃ t > (0 : ℤ), t • ∑ i ∈ s, a i • v i ∈ V := by
    simpa [Submonoid.smul_def, ← mem_toAddSubgroup, span_int_eq] using
      multiple_mem_span_of_mem_localization_span (Submonoid.pos ℤ) ℚ _ _ exact
  lift t to ℕ using t_pos.le
  norm_cast at t_pos multiple
  let d := (∏ i ∈ s, (a i).den) * t
  have d_pos : 0 < d := by positivity
  have natural (i) (hi : i ∈ s) : ∃ b : ℕ, b = d * a i := by
    obtain ⟨z, eq⟩ : ∃ z : ℤ, z = d * a i :=
      Rat.den_dvd_iff_exists_intCast_eq.1 ((Finset.dvd_prod_of_mem _ hi).mul_right t)
    have pos : 0 < a i := Rat.cast_pos.1 ((half_pos (hw i)).trans (a_mem i hi).1)
    exact ⟨z.natAbs, by simp [eq, abs_of_pos pos]⟩
  choose! b hb using natural
  have b_eq (i) (hi : i ∈ s) : (b i : ℝ) = d * a i := mod_cast hb i hi
  refine ⟨d, d_pos, .indicator s fun i _ => b i, fun i hi => ?_, fun i => ?_, ?_⟩
  · simpa [subset hi, b_eq, d_pos] using (a_mem i (subset hi)).1.le
  · by_cases hi : i ∈ s
    · simpa [hi, b_eq, d_pos] using (a_mem i hi).2.le
    · simp [hi, d_pos, (hw i).le]
  · have sum_b : ∑ i ∈ s, b i • v i = d • ∑ i ∈ s, a i • v i := by
      simp +contextual only [← Nat.cast_smul_eq_nsmul ℚ, hb, mul_smul, Finset.smul_sum]
    rw [Finsupp.sum_indicator_index _ (by simp), sum_b, mul_smul]
    exact nsmul_mem multiple _
