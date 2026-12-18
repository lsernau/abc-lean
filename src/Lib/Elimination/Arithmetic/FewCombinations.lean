import Lib.Elimination.Ball
import Lib.NumberField.Place.Basic

/-!
# Few sums bound a family of polynomials at all places

This file bounds many integer polynomials by a few sums of them, at all points and absolute values
at once. It is a quantitative variant, with more combinations, of Kronecker's theorem that the
common zeros of polynomials in `n` variables are those of `n + 1` combinations of them.

Let `S` be a set of `n` elements of a commutative ring `R`. An element has
*size* `g` over `S` if it is the value at `S` of an integer polynomial of degree at most `g` and
`ℓ¹`-norm at most `2 ^ g` (`smallPolyValues`). A *point* is a homomorphism from `R` to a field.

Given `k ≤ 2 ^ g` elements `x p` of size `g`, there are `m = O(n ^ 2 + g)` subset sums `y i` such
that `|x p| ≤ K max |y i|` at every point and for every absolute value
(`exists_sums_forall_abs_le`). Here `K = 2 ^ ((m + 3) k)` if the absolute value is archimedean, and
`K = 1` if not. The `x p` are taken one at a time, and each `y i` either stays or becomes
`y i + x p`; a relation found by the box principle tells which.
`New.Vojta.TangentLifting.SlowFamilies` uses the result for the derivatives of many polynomials.

Reference: Perron, Beweis und Verschärfung eines Satzes von Kronecker, Math. Ann. 118 (1941/42),
441–448 (for Kronecker's theorem).
-/

open Finset

namespace Size

variable {R P : Type} [CommRing R] {S : Set R} {m g n : ℕ}

/-! ### Choosing one member from each of many pairs -/

/-- Take `m > 0` pairs `u i` in a field, and form the products of one member `u i (β i)` of each
pair. Let two sums of such products be equal, and let the product for the choice `b` occur in only
one of them. Then for some `i` the member `u i (b i)` is at most the other member of its pair in the
absolute value `w`, up to the factor `2 ^ (m + 1)` if `w` is archimedean (then `w.arch` is `1`,
and else `0`). -/
theorem exists_abs_le_of_sum_prod_eq [NeZero m] {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    {u : Fin m → Bool → F} {A B : Finset (Fin m → Bool)} {b} (hA : b ∈ A) (hB : b ∉ B)
    (eq : ∑ β ∈ A, ∏ i, u i (β i) = ∑ β ∈ B, ∏ i, u i (β i)) :
    ∃ i, w (u i (b i)) ≤ (2 ^ (m + 1)) ^ w.arch * w (u i !b i) := by
  -- The product `M b` is a difference of two sums of other products. Let `M c` be the largest one.
  let M (β : Fin m → Bool) := ∏ i, u i (β i)
  obtain ⟨c, other, largest⟩ :=
    (univ.erase b).exists_max_image (w <| M ·) ⟨(!b ·), by simp [funext_iff]⟩
  have sum_le {T : Finset _} (hT : b ∉ T) : w (T.sum M) ≤ (2 ^ m) ^ w.arch * w (M c) := by
    grw [w.sum_le_card_pow_arch_mul (w.nonneg _) fun β hβ ↦ largest β (by grind), T.card_le_univ]
    simp
  have product_le : w (M b) ≤ (2 ^ (m + 1)) ^ w.arch * w (M c) :=
    calc _ = w (B.sum M - (A.erase b).sum M) := by simp [M, ← eq, hA]
      _ ≤ _ := w.sub_le_two_pow_arch_mul (sum_le hB) (sum_le (notMem_erase b A))
      _ = _ := by ring
  -- If the claim fails, each factor of `M c` is at most that of `M b`, and the factor `j` is far
  -- smaller.
  by_contra! large
  obtain ⟨j, ne⟩ := Function.ne_iff.1 (ne_of_mem_erase other)
  have pos (i) : 0 < w (u i (b i)) := (large i).trans_le' (by positivity)
  have le (i) : w (u i (c i)) ≤ w (u i (b i)) := by
    obtain same | opposite := Bool.eq_or_eq_not (c i) (b i)
    · rw [same]
    · grw [opposite, ← large i, ← le_mul_of_one_le_left (w.nonneg _) (by bound)]
  refine product_le.not_gt ?_
  rw [map_prod, map_prod, ← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j),
    ← mul_assoc]
  exact mul_lt_mul_of_nonneg_of_pos (by simpa [Bool.eq_not_of_ne ne] using large j)
    (prod_le_prod₀ (by simp) fun i _ ↦ le i) (by positivity) (prod_pos fun i _ ↦ pos i)

/-- Take `m` pairs `u i` of values at a finite set `S` of integer polynomials of degree at most `g`
and `ℓ¹`-norm at most `2 ^ g`. Let `(m (g + 1) + 2) ^ (#S + 1) < 2 ^ m`, as the box principle needs.
Then one can choose a member `u i (c i)` of each pair with this property. For each homomorphism `χ`
to a field with an absolute value `w`, there is a pair whose other member is at most the chosen one,
times `2 ^ (m + 1)` if `w` is archimedean. -/
theorem exists_choice_forall_abs_le (hS : S.Finite)
    (many : (m * (g + 1) + 2) ^ (S.ncard + 1) < 2 ^ m) {u : Fin m → Bool → R}
    (size : ∀ i c, u i c ∈ smallPolyValues g S) :
    ∃ c : Fin m → Bool, ∀ ⦃F : Type⦄ [Field F] (w : AbsoluteValue F ℝ) (χ : R →+* F),
      ∃ i, w (χ (u i !c i)) ≤ (2 ^ (m + 1)) ^ w.arch * w (χ (u i (c i))) := by
  -- There are `2 ^ 2 ^ m` sums of products of one member from each pair. They have size `G`.
  have : NeZero m := ⟨by rintro rfl; simp at many⟩
  let f (A : Finset (Fin m → Bool)) := ∑ β ∈ A, ∏ i, u i (β i)
  let G := m + m * g
  have f_mem (A) : f A ∈ smallPolyValues G S :=
    sum_mem_smallPolyValues_add (by simpa using A.card_le_univ) fun β _ ↦ by
      simpa using prod_mem_smallPolyValues_mul (I := univ) fun i _ ↦ size i (β i)
  -- There are fewer elements of this size, so two sums are equal.
  obtain ⟨finite, count⟩ := ncard_smallPolyValues_le (g := G) hS
  have few := calc (G + 2) * (G + 1) ^ S.ncard
    _ ≤ (m * (g + 1) + 2) ^ (S.ncard + 1) := by rw [pow_succ']; gcongr <;> lia
    _ < 2 ^ m := many
  obtain ⟨A, -, B, -, ne, eq⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to (s := .univ)
    (by simpa using count.trans_lt (Nat.pow_lt_pow_right one_lt_two few)) (fun A _ ↦ f_mem A) finite
  -- Take a product that occurs in only one of them, and choose the members that it leaves out.
  obtain ⟨A, B, b, hA, hB, eq⟩ : ∃ A B b, b ∈ A ∧ b ∉ B ∧ f A = f B := by grind
  refine ⟨fun i ↦ !b i, fun F _ w χ ↦ ?_⟩
  simpa using exists_abs_le_of_sum_prod_eq w (u := fun i c ↦ χ (u i c)) hA hB
    (by simpa [f] using congr(χ $eq))

/-! ### A theorem of Kronecker type -/

/-- If `50 (n + 1) ^ 2 ≤ m` and `g ≤ 8 m`, then `(m (g + 1) + 2) ^ (n + 1) < 2 ^ m`. This is the
hypothesis of `exists_choice_forall_abs_le` for `m` pairs of size `g` over `n` elements. -/
theorem mul_add_two_pow_lt_two_pow (few : 50 * (n + 1) ^ 2 ≤ m) (hg : g ≤ 8 * m) :
    (m * (g + 1) + 2) ^ (n + 1) < 2 ^ m := by
  -- Multiply by `k ^ k` for `k = 4 (n + 1)`, and use `(m + 1) ^ k ≤ k ^ k * 2 ^ m`.
  let k := 4 * (n + 1)
  have base_le : m * (g + 1) + 2 ≤ (3 * m) ^ 2 := by nlinarith [show 50 ≤ m by lia]
  have mul_base_lt := calc k ^ 4 * (m * (g + 1) + 2)
    _ ≤ (3 * k ^ 2 * m) ^ 2 := by nlinarith
    _ ≤ (m * m) ^ 2 := by grw [show 3 * k ^ 2 ≤ m by lia]
    _ < (m + 1) ^ 4 := by lia
  -- Raise this to the power `n + 1`.
  have mul_pow_lt : k ^ k * (m * (g + 1) + 2) ^ (n + 1) < (m + 1) ^ k := by
    rw [pow_mul, pow_mul, ← mul_pow]
    gcongr
  exact Nat.lt_of_mul_lt_mul_left (mul_pow_lt.trans_le (m.add_one_pow_le_pow_self_mul_two_pow k))

/-- **A theorem of Kronecker type, with bounds at all places.** Let the `x p` be values at a finite
set `S` of integer polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`, and let `J` be a
set of at most `2 ^ g` indices. Let `m` be at least `50 (#S + 1) ^ 2` and `g / 4`. Then there are
`m` sums of the `x p` over subsets of `J` with this property. If the sums
are at most `ρ` under a homomorphism `χ` to a field with an absolute value `w`, then all `x p` with
`p ∈ J` are at most `ρ`, times `2 ^ ((m + 3) #J)` if `w` is archimedean. -/
theorem exists_sums_forall_abs_le (hS : S.Finite) (few : 50 * (S.ncard + 1) ^ 2 ≤ m)
    (hg : g ≤ 4 * m) {x : P → R} (size : ∀ p, x p ∈ smallPolyValues g S) (J : Finset P)
    (card : #J ≤ 2 ^ g) :
    ∃ A : Fin m → Finset P, (∀ i, A i ⊆ J) ∧
      ∀ ⦃F : Type⦄ [Field F] (w : AbsoluteValue F ℝ) (χ : R →+* F) {ρ},
        (∀ i, w (χ (∑ q ∈ A i, x q)) ≤ ρ) →
        ∀ p ∈ J, w (χ (x p)) ≤ (2 ^ ((m + 3) * #J)) ^ w.arch * ρ := by
  -- Add the elements one at a time. Let the sums over the `A i` suffice for `J`, and let `p ∉ J`.
  classical
  induction J using Finset.induction with
  | empty => exact ⟨fun _ ↦ ∅, by simp, by simp⟩
  | insert p J notMem ih =>
  obtain ⟨A, subset, bound⟩ := ih (by grw [subset_insert p J, card])
  -- Choose one from each pair of sums, with `p` and without it.
  let A' (i) (c : Bool) := if c then insert p (A i) else A i
  have subset' (i c) : A' i c ⊆ insert p J := by grind
  let u (i c) := ∑ q ∈ A' i c, x q
  have u_mem (i c) : u i c ∈ smallPolyValues (g + g) S :=
    sum_mem_smallPolyValues_add (by grw [subset', card]) fun q _ ↦ size q
  have u_true (i) : u i true = x p + u i false := sum_insert fun mem ↦ notMem (subset i mem)
  obtain ⟨c, choice⟩ :=
    exists_choice_forall_abs_le hS (mul_add_two_pow_lt_two_pow few (by omega)) u_mem
  refine ⟨fun i ↦ A' i (c i), fun i ↦ subset' i _, ?_⟩
  intro F _ w χ ρ small
  -- Where the chosen sums are small, both sums of some pair are. So is their difference `x p`.
  obtain ⟨j, other⟩ := choice w χ
  have hρ : 0 ≤ ρ := (w.nonneg _).trans (small j)
  have chosen (i k) : w (χ (u i (c i))) ≤ (2 ^ k) ^ w.arch * ρ :=
    (small i).trans (le_mul_of_one_le_left hρ (by bound))
  have new : w (χ (x p)) ≤ (2 ^ (m + 2)) ^ w.arch * ρ :=
    calc _ = w (χ (u j !c j) - χ (u j (c j))) := by cases c j <;> simp [u_true]
      _ ≤ _ := w.sub_le_two_pow_arch_mul (by grw [other, small]) (chosen j _)
      _ = _ := by rw [← mul_assoc, ← mul_pow, ← pow_succ']
  -- Hence the old sums are small, and they bound the old elements.
  have old (i) : w (χ (u i false)) ≤ (2 ^ (m + 3)) ^ w.arch * ρ := by
    cases eq : c i
    · exact eq ▸ chosen i _
    · simpa [eq, u_true, ← mul_assoc, ← mul_pow, ← pow_succ'] using
        w.sub_le_two_pow_arch_mul (chosen i _) new
  rw [card_insert_of_notMem notMem, forall_mem_insert]
  refine ⟨?_, fun q hq ↦ (bound w χ old q hq).trans_eq (by ring)⟩
  grw [new, show m + 2 ≤ (m + 3) * (#J + 1) by lia]
  exact one_le_two

end Size
