import Lib.Recurrence.SmallSum

/-!
# The dominant part of a power sum

This file studies the terms of largest growth in a power sum `∑ Qᵢ(m) βᵢ ^ m`, which govern its
sign. The sum is mostly *small* (`IsSmallPowerSum`): real, non-degenerate, and with algebraic data
whose degrees and heights are bounded at the level `t` of a scale of bounds `τ`. The *dominant*
roots are those of the largest modulus `R`, and the *dominant degree* `e` is the largest degree of
their `Qᵢ`. The *dominant part* is `Re ∑ Qᵢ(x) βᵢ ^ m` over these roots, a polynomial in a real
variable `x`, and its *leading term* `dominantLead β Q m` is the coefficient of `x ^ e`.

Division by `R ^ m` turns the dominant part into a small power sum whose roots `zᵢ` lie on the unit
circle and are all dominant (`IsSmallPowerSum.exists_circle`); `(z ·)` is the family of the `zᵢ` as
complex numbers. For such a sum and `x ≥ 1` the dominant part differs from `x ^ e` times its leading
term by at most an explicit multiple of `x ^ (e - 1)` (`IsSmallPowerSum.abs_dominantPart_sub_le`).
If the leading term is never negative and `e > 0`, then `1` is a root
(`IsSmallPowerSum.exists_eq_one`), by a special case of Pringsheim's theorem
(`exists_eq_one_of_sum_nonneg`). The sign theorems in `Lib.Recurrence.StableClass` and
`New.Corollaries.PowerSum.Recurrence` use these facts.

Reference: Ouaknine–Worrell, On the positivity problem for simple LRS, 2014, Prop. 2 (Pringsheim;
Bell–Gerhold 2007).
-/

open Polynomial ComplexConjugate Size

namespace Recurrence

variable {s t : ℕ} {β : Fin s → ℂ} {z : Fin s → Circle} {Q : Fin s → ℂ[X]} {τ : GrowthScale}

theorem mem_dominantIndices {i : Fin s} : i ∈ dominantIndices β ↔ ‖β i‖ = dominantModulus β := by
  simp [dominantIndices]

/-- The modulus of each root is at most the dominant modulus. -/
theorem norm_le_dominantModulus (β : Fin s → ℂ) (i : Fin s) : ‖β i‖ ≤ dominantModulus β :=
  norm_le_pi_norm β i

theorem dominantIndices_nonempty (hs : 0 < s) (β : Fin s → ℂ) : (dominantIndices β).Nonempty := by
  -- The sup norm of a nonempty finite family is attained.
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨i, largest : ‖β i‖ = dominantModulus β⟩ := (IsGreatest.pi_norm β).1
  exact ⟨i, mem_dominantIndices.2 largest⟩

theorem dominantModulus_coe (hs : 0 < s) : dominantModulus (z ·) = 1 := by
  obtain ⟨i, hi⟩ := dominantIndices_nonempty hs (z ·)
  simp [← mem_dominantIndices.1 hi]

/-- If all roots lie on the unit circle, then all are dominant. -/
theorem dominantIndices_coe : dominantIndices (z ·) = .univ :=
  Finset.eq_univ_of_forall fun i => by simp [mem_dominantIndices, dominantModulus_coe i.pos]

/-- Let `L` commute with complex conjugation, as a coefficient or the value at a real point do. Then
the sum `∑ L(Qᵢ) βᵢ ^ m` over the dominant roots of a small power sum is real. -/
theorem IsSmallPowerSum.im_sum (h : IsSmallPowerSum τ t β Q) {L : ℂ[X] → ℂ}
    (hL : ∀ P, L (P.map conj) = conj (L P)) (m : ℕ) :
    (∑ i ∈ dominantIndices β, L (Q i) * β i ^ m).im = 0 := by
  obtain ⟨κ, involutive, root_conj, coeff_conj⟩ := h.exists_conj
  rw [← Complex.conj_eq_iff_im, map_sum]
  exact Finset.sum_bijective κ (Function.Involutive.bijective involutive)
    (by simp [mem_dominantIndices, root_conj]) (by simp [root_conj, coeff_conj, hL])

theorem natDegree_le_dominantDegree (Q : Fin s → ℂ[X]) {i : Fin s} (hi : i ∈ dominantIndices β) :
    (Q i).natDegree ≤ dominantDegree β Q :=
  Finset.le_sup (f := fun i => (Q i).natDegree) hi

/-- The number of dominant roots, each counted `deg Qᵢ + 1` times, is at most the order of the
sum. -/
theorem dominantCount_le (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) :
    dominantCount β Q ≤ ∑ i, ((Q i).natDegree + 1) :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The dominant part expanded in powers of `x`, with the power of the dominant degree set apart. -/
theorem dominantPart_eq (x : ℝ) (m : ℕ) : dominantPart β Q x m =
    x ^ dominantDegree β Q * dominantLead β Q m +
    ∑ l ∈ .range (dominantDegree β Q), x ^ l *
      (∑ i ∈ dominantIndices β, (Q i).coeff l * β i ^ m).re := by
  refine .trans ?_ (Finset.sum_range_succ_comm ..)
  simp only [← Complex.re_ofReal_mul, ← Complex.re_sum, Finset.mul_sum, Finset.sum_comm (γ := ℕ)]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i hi => ?_)
  simp [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_dominantDegree Q hi)),
    Finset.mul_sum, mul_comm, mul_left_comm]

/-- A power sum is not oscillating if and only if its leading term is never negative. -/
theorem not_isOscillatingClass : ¬IsOscillatingClass β Q ↔ ∀ m, 0 ≤ dominantLead β Q m := by
  simp [IsOscillatingClass]

/-- **Reduction to the unit circle.** Let `∑ Qᵢ(m) βᵢ ^ m` be nonempty, real and non-degenerate,
with degrees and heights bounded by `τ t` (`IsSmallPowerSum`). Write its roots of largest modulus as
`R zᵢ` with `|zᵢ| = 1`, and let `Pᵢ` be their polynomials. Then `∑ Pᵢ(m) zᵢ ^ m` is again a small
power sum, with the bound `τ (t + 32)`; the shift pays for taking `|βᵢ|` and dividing by it. The two
dominant parts differ by the factor `R ^ m > 0`, so one has a shape for which the sign is decided
(`IsTameClass`) if and only if the other has. -/
theorem IsSmallPowerSum.exists_circle (h : IsSmallPowerSum τ t β Q) (hs : 0 < s) :
    ∃ (d : ℕ) (z : Fin d → Circle) (P : Fin d → ℂ[X]), IsSmallPowerSum τ (t + 32) (z ·) P ∧
      (IsTameClass β Q ↔ IsTameClass (z ·) P) ∧
      ∃ R > 0, ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = R ^ m * dominantPart (z ·) P x m := by
  -- Number the dominant roots by `e`, and take `R ^ m` out of each sum over them.
  set R := dominantModulus β
  have R_pos : 0 < R :=
    (norm_pos_iff.2 (h.root_ne_zero ⟨0, hs⟩)).trans_le (norm_le_dominantModulus β _)
  obtain ⟨d, e, indices_eq⟩ := (dominantIndices β).exists_eq_map_univ
  have norm_eq (i) : ‖β (e i)‖ = R := mem_dominantIndices.1 (by simp [indices_eq])
  obtain ⟨z, root_eq⟩ : ∃ z : Fin d → Circle, ∀ i, β (e i) = R * z i :=
    ⟨fun i => .exp (β (e i)).arg, fun i => norm_eq i ▸ (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  let P (i) := Q (e i)
  have sum_eq (L : ℂ[X] → ℂ) (m : ℕ) : ∑ i ∈ dominantIndices β, L (Q i) * β i ^ m =
      ↑(R ^ m) * ∑ i ∈ dominantIndices (z ·), L (P i) * z i ^ m := by
    simp [P, indices_eq, dominantIndices_coe, root_eq, mul_pow, Finset.mul_sum, mul_left_comm]
  have part_eq (x m) : dominantPart β Q x m = R ^ m * dominantPart (z ·) P x m :=
    (congrArg _ (sum_eq (eval ↑x) m)).trans (Complex.re_ofReal_mul ..)
  have degree_eq : dominantDegree β Q = dominantDegree (z ·) P := by
    simp [P, dominantDegree, indices_eq, dominantIndices_coe, Function.comp_def]
  have count_eq : dominantCount β Q = dominantCount (z ·) P := by
    simp [P, dominantCount, indices_eq, dominantIndices_coe]
  have lead_eq (m) : dominantLead β Q m = R ^ m * dominantLead (z ·) P m := by
    rw [dominantLead, sum_eq (·.coeff _), Complex.re_ofReal_mul, degree_eq, dominantLead]
  refine ⟨d, z, P, ?small, ?tame, R, R_pos, part_eq⟩
  case small => exact
    { root_ne_zero i := (z i).coe_ne_zero
      coeff_ne_zero i := h.coeff_ne_zero _
      conj_eq m := by
        have real : R ^ m * (expPolySum (z · : Fin d → ℂ) P m).im = 0 := by
          rw [← h.im_sum (L := eval ↑m) (by simp) m, sum_eq (eval ↑m), Complex.im_ofReal_mul,
            dominantIndices_coe, expPolySum]
        simpa [Complex.conj_eq_iff_im, R_pos.ne'] using real
      eq_of_isOfFinOrder_div i j finite := e.injective <| h.eq_of_isOfFinOrder_div _ _ <| by
        rwa [root_eq, root_eq, mul_div_mul_left _ _ (mod_cast R_pos.ne')]
      order_le := by
        grw [← dominantIndices_coe (z := z), ← dominantCount, ← count_eq, dominantCount_le]
        small [h.order_le]
      root_mem i := mem_smallPolyRoots_of_mul_eq (s := t + 22)
        (mem_smallPolyRoots_of_le (h.root_mem (e i)) le_self_add)
        (norm_eq i ▸ norm_mem_smallPolyRoots (by simp) (h.root_mem (e i))) (mod_cast R_pos.ne')
        (root_eq i).symm
      coeff_mem i l := mem_smallPolyRoots_of_le (h.coeff_mem _ l) le_self_add }
  case tame =>
    -- The cases of tameness do not change when the positive factor `R ^ m` is cancelled.
    obtain ⟨i, -⟩ : (Finset.univ : Finset (Fin d)).Nonempty := by
      simpa [indices_eq] using dominantIndices_nonempty hs β
    have stable : IsStableClass β Q ↔ IsStableClass (z ·) P := by
      simp [IsStableClass, part_eq, R_pos]
    have oscillating : IsOscillatingClass β Q ↔ IsOscillatingClass (z ·) P :=
      not_iff_not.1 (by simp [not_isOscillatingClass, lead_eq, R_pos])
    have critical : IsCriticalClass 7 β Q ↔ IsCriticalClass 7 (z ·) P := by
      simp [IsCriticalClass, R, part_eq, dominantModulus_coe i.pos, R_pos.ne']
    rw [IsTameClass, stable, oscillating, critical, count_eq, IsTameClass]

/-- Let the power sum be small of level `t`, and let `qᵢ` be the coefficient of `X ^ l` in `Qᵢ`. If
`‖wᵢ‖ ≤ c` for all `i`, with `c ≥ 0`, then `|Re ∑ qᵢ wᵢ| ≤ 2 ^ τ (t + 3) * c`. -/
theorem IsSmallPowerSum.abs_re_sum_le (h : IsSmallPowerSum τ t β Q) (l : ℕ) {w : Fin s → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ i, ‖w i‖ ≤ c) : |(∑ i, (Q i).coeff l * w i).re| ≤ 2 ^ τ (t + 3) * c :=
  have few : s * (2 ^ τ t * 2) ≤ 2 ^ τ (t + 3) := by small [h.card_le]
  calc _ ≤ ∑ _i : Fin s, 2 ^ (τ t + 1) * c := (Complex.abs_re_le_norm _).trans <|
        norm_sum_le_of_le _ fun i _ => by
          grw [norm_mul, hw, norm_le_of_mem_smallPolyRoots (h.coeff_mem ..)]
    _ = (s * (2 ^ τ t * 2) : ℕ) * c := by simp [pow_succ, mul_assoc]
    _ ≤ _ := by grw [few, Nat.cast_pow, Nat.cast_ofNat]

/-- Let the power sum be small of level `t`, with roots on the unit circle, and let `e` be the
dominant degree. For `x ≥ 1`, the dominant part differs from `x ^ e` times its leading term by at
most `x ^ e * 2 ^ τ (t + 4) / x`. -/
theorem IsSmallPowerSum.abs_dominantPart_sub_le (h : IsSmallPowerSum τ t (z ·) Q) {x : ℝ}
    (hx : 1 ≤ x) (m : ℕ) :
    |dominantPart (z ·) Q x m - x ^ dominantDegree (z ·) Q * dominantLead (z ·) Q m| ≤
      x ^ dominantDegree (z ·) Q * (2 ^ τ (t + 4) / x) := by
  set e := dominantDegree (z ·) Q
  have term_le (l) (hl : l ∈ Finset.range e) :
      |x ^ l * (∑ i, (Q i).coeff l * z i ^ m).re| ≤ x ^ e / x * 2 ^ τ (t + 3) := by
    have pow_le : x ^ l ≤ x ^ e / x :=
      (le_div_iff₀ (by positivity)).2 (pow_le_pow_right₀ hx (Finset.mem_range.1 hl))
    grw [abs_mul, abs_of_nonneg (by positivity), pow_le, h.abs_re_sum_le l zero_le_one (by simp),
      mul_one]
  have few : e * 2 ^ τ (t + 3) ≤ 2 ^ τ (t + 4) := by
    small [show e ≤ τ.dim t from Finset.sup_le fun i _ => (h.natDegree_lt i).le]
  calc _ ≤ e • (x ^ e / x * 2 ^ τ (t + 3)) := by
        grw [dominantPart_eq, add_sub_cancel_left, dominantIndices_coe, Finset.abs_sum_le_sum_abs,
          Finset.sum_le_card_nsmul _ _ _ term_le, Finset.card_range]
    _ = x ^ e * ((e * 2 ^ τ (t + 3) : ℕ) / x) := by simp [field]
    _ ≤ _ := by grw [few, Nat.cast_pow, Nat.cast_ofNat]

open Filter Topology ComplexOrder

open Classical in
/-- The mean of the first terms of `∑ aᵢ zᵢ ^ m`, with the `zᵢ` on the unit circle, tends to the
sum of the `aᵢ` with `zᵢ = 1`. -/
theorem tendsto_mean_sum_mul_pow {ι : Type*} [Fintype ι] (z : ι → Circle) (a : ι → ℂ) :
    Tendsto (fun M : ℕ => (∑ m ∈ .range M, ∑ i, a i * z i ^ m) / M) atTop
      (𝓝 (∑ i with z i = 1, a i)) := by
  -- Treat each root apart. For `z i ≠ 1` the geometric sums are bounded.
  simp_rw [Finset.sum_comm (γ := ℕ), ← Finset.mul_sum, Finset.sum_div, Finset.sum_filter]
  refine tendsto_finsetSum _ fun i _ => ?_
  split_ifs with eq
  · exact tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono (by simp +contextual [eq]))
  · refine squeeze_zero_norm (fun M : ℕ => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (‖a i‖ * (2 / ‖(z i : ℂ) - 1‖)))
    grw [geom_sum_eq (mt Circle.coe_eq_one.1 eq), norm_div, norm_mul, norm_div,
      norm_sub_le (_ ^ M)]
    simp [one_add_one_eq_two]

/-- **Pringsheim's theorem for finite sums of powers.** Let the `zᵢ` be distinct points of the unit
circle, and let some `aⱼ` be nonzero. If `∑ aᵢ zᵢ ^ m` is real and non-negative for all `m`, then
one of the `zᵢ` is `1`, and its coefficient has positive real part. -/
theorem exists_eq_one_of_sum_nonneg {ι : Type*} [Fintype ι] {z : ι → Circle} {a : ι → ℂ} {j : ι}
    (injective : z.Injective) (ne : a j ≠ 0) (nonneg : ∀ m : ℕ, 0 ≤ ∑ i, a i * z i ^ m) :
    ∃ i, z i = 1 ∧ 0 < (a i).re := by
  -- The mean of the sum divided by `w ^ m` tends to the coefficient of `w`. As the sum is not
  -- negative, the mean is largest for `w = 1`; compare with `w = z j`.
  classical
  -- Division by `zⱼ ^ m` keeps the absolute value of the sum, and moves the root `zⱼ` to `1`.
  have norm_le (m : ℕ) :
      ‖∑ i, a i * (z i / z j : Circle) ^ m‖ ≤ (∑ i, a i * z i ^ m).re := by
    rw [Complex.re_eq_norm.2 (nonneg m)]
    simp [div_pow, ← mul_div_assoc, ← Finset.sum_div]
  by_contra! nonpos
  refine (norm_pos_iff.2 ne).not_ge ?_
  calc ‖a j‖ = ‖∑ i with z i / z j = 1, a i‖ := by
        simp [div_eq_one, injective.eq_iff, Finset.filter_eq' _ j]
    _ ≤ (∑ i with z i = 1, a i).re :=
        le_of_tendsto_of_tendsto' (tendsto_mean_sum_mul_pow (z · / z j) a).norm
          ((Complex.continuous_re.tendsto _).comp (tendsto_mean_sum_mul_pow z a)) fun M => by
          grw [norm_div, norm_sum_le, norm_le]
          simp
    _ ≤ 0 := (Complex.re_sum ..).trans_le (Finset.sum_nonpos (by simpa using nonpos))

/-- Let a small power sum with roots on the unit circle have positive degree `e` and be not
oscillating, that is, let its leading term be non-negative at every `m`. Then `1` is one of the
roots `zᵢ`, and the coefficient of `X ^ e` in `Qᵢ` has positive real part. -/
theorem IsSmallPowerSum.exists_eq_one (h : IsSmallPowerSum τ t (z ·) Q)
    (ne : dominantDegree (z ·) Q ≠ 0) (not_oscillating : ¬IsOscillatingClass (z ·) Q) :
    ∃ i, z i = 1 ∧ 0 < ((Q i).coeff (dominantDegree (z ·) Q)).re := by
  -- Apply Pringsheim's theorem to the leading term.
  obtain ⟨j, hj, le⟩ : ∃ j ∈ dominantIndices (z ·), dominantDegree (z ·) Q ≤ (Q j).natDegree :=
    (Finset.le_sup_iff (Nat.pos_of_ne_zero ne)).1 le_rfl
  have coeff_ne : (Q j).coeff (dominantDegree (z ·) Q) ≠ 0 := by
    simp [le.antisymm (natDegree_le_dominantDegree Q hj), h.coeff_ne_zero]
  have nonneg (m : ℕ) : 0 ≤ ∑ i, (Q i).coeff (dominantDegree (z ·) Q) * z i ^ m := by
    rw [← dominantIndices_coe (z := z)]
    exact ⟨not_isOscillatingClass.1 not_oscillating m,
      (h.im_sum (L := (·.coeff _)) (by simp) m).symm⟩
  exact exists_eq_one_of_sum_nonneg (.of_comp h.injective) coeff_ne nonneg

/-- A power sum of dominant degree zero is *stable* (its dominant part is non-negative for all `m`
and all large `x`) or *oscillating* (the leading term is negative at some `m`). -/
theorem isStableClass_or_isOscillatingClass (degree_eq : dominantDegree β Q = 0) :
    IsStableClass β Q ∨ IsOscillatingClass β Q := by
  refine or_iff_not_imp_right.2 fun not_oscillating => ⟨0, fun x _ m => ?_⟩
  simpa [dominantPart_eq, degree_eq] using not_isOscillatingClass.1 not_oscillating m

end Recurrence
