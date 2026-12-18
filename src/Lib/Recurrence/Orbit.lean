import Lib.Elimination.Derivation.Tangent
import Lib.Elimination.Root.Sign
import Lib.Height.MultiplicativeRelations
import Lib.GeometryOfNumbers.Kronecker

/-!
# The orbit of an algebraic point of a torus

This file studies the powers `z ^ m` of a point `z = (zᵢ)` of a torus, a product of unit circles,
whose coordinates are algebraic. An integer polynomial has *size* `g` if its degree and logarithmic
height are at most `g`. Sizes are taken from a fast-growing sequence `τ` (`GrowthScale`): the `zᵢ`,
at most `τ.dim s` in number, are roots of nonzero polynomials of size `τ s`. For a set `S` of
numbers, a root of a nonzero polynomial of such size in `X` and `S` is called a *small root over
`S`* (`smallPolyRoots`). A *relation* of `z` is an integer vector `c` with `∏ zᵢ ^ cᵢ = 1`.

By Kronecker's theorem and Liouville's inequality, an explicit interval beyond `τ s` contains an
`m` with `z ^ m` near any given power of `z` (`exists_mem_Icc_norm_pow_sub_le`). The infimum of a
real sequence `∑ aᵢ zᵢ ^ m` is a small root over the `aᵢ` (`iInf_re_sum_mem_smallPolyRoots`): it is
a critical value on the closure of the orbit, and small relations cut out the tangent space of the
closure (Masser). `Lib.Recurrence.StableClass` uses both results to find the sign of a recurrence
sequence.

Reference: Ouaknine–Worrell, arXiv 1309.1914, Thm 3.1 (Masser), Prop. 3.5.
-/

open NumberField Module Size Real Circle

namespace Recurrence

variable {τ : GrowthScale} {s : ℕ}

/-! ### One algebraic rotation -/

/-- **Liouville's inequality at `1`.** Let `w` be a root of a nonzero integer polynomial of
degree and logarithmic height at most `τ s`. If `w` is within `2 π / 2 ^ τ (s + 14)` of `1`, then
`w = 1`. -/
theorem eq_one_of_norm_sub_one_le {w : ℂ} (hw : w ∈ smallPolyRoots (τ s) ∅)
    (near : ‖w - 1‖ ≤ 2 * π / 2 ^ τ (s + 14)) : w = 1 := by
  have level_le : (8 * 2 ^ τ (s + 13) : ℝ) ≤ 2 ^ τ (s + 14) := mod_cast (by small)
  have close : ‖w - 1‖ < (2 ^ τ (s + 13))⁻¹ :=
    calc _ < (2 * 4 / (8 * 2 ^ τ (s + 13)) : ℝ) := by grw [near, ← level_le, pi_lt_four]
      _ = _ := by field
  exact sub_eq_zero.1 <| by_contra fun ne =>
    close.not_gt (inv_lt_norm_of_mem_smallPolyRoots
      (sub_mem_smallPolyRoots hw one_mem_smallPolyRoots) ne)

/-- The powers of an algebraic rotation turn every complex number into a narrow sector about the
positive real axis. Let `l` be a point of the unit circle, algebraic of size `N = τ s` and not a
root of unity. Then there is `x ≤ 2 ^ τ (s + 44)` such that every `w` satisfies
`(x + N) |Im (w l ^ m)| ≤ 7 Re (w l ^ m)` for some `m` with `N ≤ m ≤ x`. The constant is a little
more than `2 π`. -/
theorem exists_mul_abs_im_le_re_of_not_isOfFinOrder {l : Circle}
    (hl : (l : ℂ) ∈ smallPolyRoots (τ s) ∅) (infinite : ¬IsOfFinOrder (l : ℂ)) :
    ∃ x : ℕ, x ≤ 2 ^ τ (s + 44) ∧
      ∀ w : ℂ, ∃ m ≤ x, τ s ≤ m ∧ (x + τ s) * |(w * l ^ m).im| ≤ 7 * (w * l ^ m).re := by
  -- By Dirichlet's theorem a power `l ^ q` is very near `1`. It is not `1`, so `q` is large by
  -- Liouville's inequality.
  obtain ⟨q, pos, q_le, returns, turn⟩ := l.exists_norm_pow_sub_one_le (τ (s + 43)).two_pow_pos
  have large : τ (s + 7) < q := not_le.1 fun le =>
    have power_mem : (l : ℂ) ^ q ∈ smallPolyRoots (τ (s + 29)) ∅ := by small
    have torsion : (l : ℂ) ^ q = 1 := eq_one_of_norm_sub_one_le power_mem (mod_cast returns)
    infinite (isOfFinOrder_iff_pow_eq_one.2 ⟨q, pos, torsion⟩)
  -- Take the window from `N` to `N + q`. For some `m < q` we have `w l ^ (N + m) = ‖w‖ ζ` with `ζ`
  -- within `2 π / q` of `1`.
  set N := τ s
  refine ⟨N + q, by small, fun w => ?_⟩
  obtain ⟨m, m_lt, close⟩ := turn (Circle.exp w.arg * l ^ N)
  set ζ : ℂ := ↑(Circle.exp w.arg * l ^ N) * l ^ m with hζ
  have turned : w * l ^ (N + m) = ‖w‖ * ζ := by simp [hζ, pow_add, ← mul_assoc]
  have chord_le : (q + 2 * N + 7) * ‖ζ - 1‖ ≤ 7 := by
    have le_q : (18 * N + 63 : ℝ) ≤ q := mod_cast large.le.trans' (by small)
    grw [close, pi_lt_d2, ← mul_div_assoc, div_le_iff₀ (mod_cast pos)]
    linarith
  -- The chord bounds both `|Im ζ|` and `1 - Re ζ`.
  have im_le : |ζ.im| ≤ ‖ζ - 1‖ := by simpa using (ζ - 1).abs_im_le_norm
  have re_le : |ζ.re - 1| ≤ ‖ζ - 1‖ := (ζ - 1).abs_re_le_norm
  refine ⟨N + m, by omega, le_self_add, ?_⟩
  calc _ = ‖w‖ * ((q + 2 * N) * |ζ.im|) := by
        simp [turned]
        ring
    _ ≤ ‖w‖ * (7 * ζ.re) := by
        gcongr _ * ?_
        grw [im_le]
        linarith [neg_le_of_abs_le re_le]
    _ = _ := by rw [turned, Complex.re_ofReal_mul, mul_left_comm]

/-! ### Density of the orbit -/

variable {ι : Type} [Fintype ι] {z : ι → Circle} (card_le : Fintype.card ι ≤ τ.dim s)
  (hz : ∀ i, (z i : ℂ) ∈ smallPolyRoots (τ s) ∅)
include card_le hz

/-- **Effective density of the orbit.** Let the `zᵢ`, at most `τ.dim s` in number, be algebraic of
degree and logarithmic height at most `τ s`. For every `k`, the interval `[τ s, 2 ^ τ (s + 80)]`
contains an `m` with `|zᵢ ^ k - zᵢ ^ m| ≤ 1 / τ s` for all `i`. The length is exponential because
Liouville's inequality is used. -/
theorem exists_mem_Icc_norm_pow_sub_le (k : ℕ) :
    ∃ m : ℕ, τ s ≤ m ∧ m ≤ 2 ^ τ (s + 80) ∧ ∀ i, ‖(z i : ℂ) ^ k - z i ^ m‖ ≤ 1 / τ s := by
  -- A short vector that is a relation of `z` up to `2 π / X` is one, by Liouville's inequality.
  let R := τ (s + 8)
  let X := 2 ^ τ (s + 45)
  have gap (l : ι → ℤ) (short : ∀ i, (l i).natAbs ≤ R)
      (near : ‖∏ i, (z i : ℂ) ^ l i - 1‖ ≤ 2 * π / X) : ∏ i, (z i : ℂ) ^ l i = 1 := by
    have mem : ∏ i, (z i : ℂ) ^ l i ∈ smallPolyRoots (τ (s + 31)) ∅ :=
      prod_mem_smallPolyRoots (by small) fun i _ => zpow_mem_smallPolyRoots (s := s + 8)
        (mem_smallPolyRoots_of_le (hz i) le_self_add) (short i)
    exact eq_one_of_norm_sub_one_le mem (mod_cast near)
  -- So `z ^ j` is near `1` for some `j` within `W = C X` of `τ s + W - k`.
  let C := (Fintype.card ι + 1) ^ 3
  let W := C * X
  obtain ⟨j, close, near⟩ : ∃ j : ℤ, |τ s + W - k - j| ≤ W ∧
      ∀ i, ‖(z i : ℂ) ^ j - 1‖ ≤ 2 * π * (C / R) := by
    simpa [W, C] using Circle.exists_norm_zpow_sub_one_le (τ.one_le _) (by positivity) gap
      (τ s + W - k)
  -- Then `m = k + j` lies in `[τ s, τ s + 2 W]`.
  rw [abs_le] at close
  obtain ⟨m, hm, le_m, m_le⟩ : ∃ m : ℕ, m = k + j ∧ τ s ≤ m ∧ m ≤ τ s + 2 * W :=
    ⟨(k + j).toNat, by omega, by omega, by omega⟩
  have short : τ s + 2 * W ≤ 2 ^ τ (s + 80) := by unfold W X C; small
  have precise : 8 * C * τ s ≤ R := by unfold C; small
  refine ⟨m, le_m, m_le.trans short, fun i => ?_⟩
  calc ‖(z i : ℂ) ^ k - z i ^ m‖ = ‖(z i : ℂ) ^ k * (1 - z i ^ j)‖ := by
        simp [← zpow_natCast, hm, zpow_add₀, mul_one_sub]
    _ = ‖(z i : ℂ) ^ j - 1‖ := by simp [norm_sub_rev]
    _ ≤ 2 * π * (C / R) := near i
    _ ≤ 8 * C / R := by
        grw [pi_le_four]
        exact le_of_eq (by ring)
    _ ≤ 1 / τ s := by
        rw [div_le_div_iff₀ (τ.cast_pos _) (τ.cast_pos _), one_mul]
        exact mod_cast precise

/-! ### The infimum of a real power sum -/

/-- **Small relations span all relations over `ℚ`** (a weak form of Masser's theorem, which gives
small generators over `ℤ`). Let the `zᵢ`, at most `τ.dim s` in number, be
algebraic of degree and logarithmic height at most `τ s`. A vector that is orthogonal to the
multiplicative relations `c` of `z` (`∏ zᵢ ^ cᵢ = 1`) with entries at most `τ (s + 12)` is
orthogonal to all of them. -/
theorem sum_mul_eq_zero_of_small_relations {t : ι → ℂ}
    (ht : ∀ c : ι → ℤ, ∏ i, (z i : ℂ) ^ c i = 1 → (∀ i, (c i).natAbs ≤ τ (s + 12)) →
      ∑ i, c i * t i = 0) {c : ι → ℤ} (hc : ∏ i, (z i : ℂ) ^ c i = 1) : ∑ i, c i * t i = 0 := by
  -- The coordinates have small height and generate a number field of small degree.
  obtain ⟨_, finrank_le⟩ := finrank_adjoin_range_le (k := ℚ) (Set.empty_subset _) card_le hz
  have height_le (i) : absLogHeight₁ (z i : ℂ) ≤ τ (s + 1) :=
    (absLogHeight₁_le_of_mem_smallPolyRoots_empty (hz i)).trans (by small)
  exact dotProduct_eq_zero_of_small_relations (by small) finrank_le
    (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (by simp) height_le ht hc

omit hz in
open MvPolynomial in
/-- Relations may be differentiated logarithmically. Let `x` have at most `τ.dim s` coordinates, all
nonzero, and let each polynomial over `ℤ[S]` of degree and logarithmic height at most `τ (s + 5)`
that vanishes at `x` have the derivative zero in the direction `v` (`relationTangentSpace`). If
`∏ xᵢ ^ cᵢ = 1` with `|cᵢ| ≤ τ s`, then `∑ cᵢ vᵢ / xᵢ = 0`. -/
theorem sum_mul_div_eq_zero_of_mem_relationTangentSpace {x v : ι → ℂ} {S : Set ℂ}
    (tangent : v ∈ relationTangentSpace (τ (s + 5)) x S) (ne : ∀ i, x i ≠ 0) {c : ι → ℤ}
    (le : ∀ i, (c i).natAbs ≤ τ s) (hc : ∏ i, x i ^ c i = 1) : ∑ i, c i * (v i / x i) = 0 := by
  -- The logarithmic derivative of a monomial is the product of its exponent with `v / x`.
  let M (e : ι → ℕ) : MvPolynomial ι ℂ := ∏ i, X i ^ e i
  have derivative (e) : derivAlong x v (M e) = (∑ i, e i * (v i / x i)) * eval x (M e) := by
    lift e to ι →₀ ℕ using Set.toFinite _
    have euler (i) : X i * pderiv i (M e) = e i • M e := by
      simpa [monomial_eq, Finsupp.prod_fintype, -pderiv_monomial] using
        X_mul_pderiv_monomial (i := i) (m := e) (r := (1 : ℂ))
    simpa [derivAlong_apply, Finset.sum_mul, ← mul_assoc, ne, mul_comm (_ / _) (e _ : ℂ)] using
      congr(∑ i, v i / x i * eval x $(euler i))
  -- Write `c = e - e'`, and differentiate the difference of the two monomials.
  obtain ⟨e, e', e_le, e'_le, rfl⟩ : ∃ e e' : ι → ℕ, (∀ i, e i ≤ τ s) ∧ (∀ i, e' i ≤ τ s) ∧
      c = fun i => (e i - e' i : ℤ) :=
    ⟨fun i => (c i).toNat, fun i => (-c i).toNat, by grind, by grind, by simp⟩
  have value_ne : eval x (M e') ≠ 0 := by simp [M, Finset.prod_eq_zero_iff, ne]
  have value : eval x (M e) = eval x (M e') :=
    (div_eq_one_iff_eq value_ne).1 (by simpa [M, zpow_sub₀, ne] using hc)
  have kept : derivAlong x v (M e - M e') = 0 := tangent _ (by unfold M; small) (by simp [value])
  simpa [derivative, value, value_ne, sub_mul, sub_eq_zero] using kept

open MvPolynomial in
/-- **The infimum of a real power sum has bounded degree and height.** Let the `zᵢ`, at most
`τ.dim s` in number, be algebraic of degree and logarithmic height at most `τ s`. Let the `aᵢ` be
roots of nonzero polynomials over `ℤ[S]` of degree and logarithmic height at most `τ s`, and let
`∑ aᵢ zᵢ ^ m` be real for all `m`. Its infimum is such a root, with the bound `τ (s + 40)`, because
it is a critical value. -/
theorem iInf_re_sum_mem_smallPolyRoots {a : ι → ℂ} (real : ∀ m : ℕ, (∑ i, a i * z i ^ m).im = 0)
    {S : Set ℂ} (ha : ∀ i, a i ∈ smallPolyRoots (τ s) S) :
    ↑(⨅ m : ℕ, (∑ i, a i * z i ^ m).re) ∈ smallPolyRoots (τ (s + 40)) S := by
  -- The infimum is the value of `∑ aᵢ wᵢ` at a point `y` of the closure of the orbit.
  have continuous : Continuous fun w : ι → Circle => (∑ i, a i * w i).re := by fun_prop
  obtain ⟨y, hy, value, least⟩ := isClosed_closure.isCompact.exists_sInf_image_eq_and_le
    (Set.range_nonempty fun m : ℕ => z ^ m).closure continuous.continuousOn
  rw [iInf_re_sum_eq_sInf, value,
    Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (im_sum_eq_zero real hy))]
  -- We may adjoin the `aᵢ` to `S`. By Sard's lemma, it is enough that the form `P` does not move
  -- along any vector `v` that is tangent to the small equations of `y`.
  let P : MvPolynomial ι ℂ := ∑ i, C (a i) * X i
  suffices eval (y · : ι → ℂ) P ∈ smallPolyRoots (τ (s + 30)) (S ∪ .range a) from
    mem_smallPolyRoots_trans_range (by small) (by simpa [P] using this) (by small)
  refine eval_mem_smallPolyRoots_of_critical (s := s + 16) (by small) (by small) fun v tangent => ?_
  -- Let it move `yᵢ` with the speed `yᵢ uᵢ`. It keeps the small relations, so `u` is orthogonal to
  -- all relations.
  let u (i) := v i / y i
  have orthogonal (c : ι → ℤ) : ∏ i, (z i : ℂ) ^ c i = 1 → ∑ i, c i * u i = 0 :=
    sum_mul_eq_zero_of_small_relations card_le hz fun c hc le =>
      sum_mul_div_eq_zero_of_mem_relationTangentSpace (by small) tangent (y · |>.coe_ne_zero) le
        (Circle.mem_closure_range_pow_iff.1 hy c hc)
  -- The real and the imaginary part of `u` are directions in the closure, so the form does not
  -- move.
  have critical (L : ℂ →+ ℝ) : ∑ i, a i * y i * L (u i) = 0 :=
    sum_mul_eq_zero_of_isMinOn real hy least fun c hc => by
      simpa [← zsmul_eq_mul] using congrArg L (orthogonal c hc)
  calc derivAlong (y · : ι → ℂ) v P = ∑ i, a i * y i * u i := by
        simp [P, derivAlong_mul, u, mul_assoc, mul_div_cancel₀]
    _ = 0 := by
        simpa [Finset.sum_mul, ← Finset.sum_add_distrib, mul_assoc, ← mul_add] using
          congr($(critical Complex.reAddGroupHom) + $(critical Complex.imAddGroupHom) * .I)

end Recurrence
