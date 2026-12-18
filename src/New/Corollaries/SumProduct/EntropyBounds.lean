import New.Corollaries.SumProduct.Refinement

/-!
# Sum–product theorem: entropy bounds for the variation of `log |c|`

This file is part (ii) of the sum–product theorem (plan in `Main`): if the point `(b, a c)`
nearly determines `log |c|`, then `log |c|` hardly varies. Take a random triple `(a, b, c)` of a
refinement (`Refinement`) of largest potential, and let `W = (b, a c, class, piece)`. By (i), `W`
*hides* every event about `c`, or about `a` within its class: given `W`, it keeps a share `1 / k` of
its entropy. Main result (`Refinement.spread_lt`): let `f = log |·|_w` at a place `w`. If
`f c` is within `t > 0` of a function `Γ` of `W` outside an event of probability
`exp (-(9 k) ^ 4) / (36 k ^ 2)`, then two values of `f c` in one piece differ by less than
`200 k ^ 2 t` in the mean (the `spread`). In `SumProduct.Main`, `Γ` comes from part (iii).

Let `F`, `G` be the deviations of `f c`, `f a` from their medians. Then `𝔼 |F| = ∫ p(τ) dτ`, where
`p(τ)` is the probability that `τ` lies between `0` and `F` (a *crossing*). As `W` hides this event,
`Γ` often gets it wrong. So, unless `p(τ)` is tiny, `F` is within `t` of `τ` with probability
`≫ p(τ)`, and these `τ` add `O(t)` to the integral. The rare crossings add at most `𝔼 |F| / 4`,
because `W` gives `F + G`, and `F`, `G` are independent.
-/

open Finset Real NumberField MeasureTheory
open scoped BigOperators Interval

namespace SumProduct

variable {Ω β : Type} {s : Finset Ω} {W : Ω → β} {F G : Ω → ℝ} {S Γ : β → ℝ}
  {k : ℕ} {x t : ℝ}

/-! Below, `Ι a b` is the half-open interval between `a` and `b`, in either order. -/

variable (F) in
/-- `F` crosses the threshold `τ` at `ω`: `τ` lies in the half-open interval between `0` and `F ω`.
The probability of a crossing integrates over `τ` to `𝔼 |F|`. If `0` is a median of `F`, every
crossing has probability at most `1 / 2`. -/
abbrev Crosses (τ : ℝ) (ω : Ω) : Prop := τ ∈ Ι 0 (F ω)

/-- **An inequality of Cheeger type.** Let the event `E` keep a share `1 / k` of its entropy
given `W` (`W` *hides* `E`), and let `P(E) ≤ exp (-x)` with `x ≥ 1 / 2`. From the value of `W`
either give up (`T`) or make a guess `g` whether `E` holds, and let every guess be right outside the
event `D`. Then `P(E) ≤ 18 k ^ 2 (P(T) / x + P(D))`. For empty `T` this is like an isoperimetric
inequality: `D` plays the boundary of `E`, and it cannot be much smaller than `E`. -/
theorem HidesEntropy.cheeger {E D : Ω → Prop} (h : HidesEntropy s W E k) (T g : β → Prop)
    (hx : 2⁻¹ ≤ x) (rare : s.prob E ≤ exp (-x))
    (right : ∀ ω ∈ s, ¬T (W ω) → ¬D ω → (E ω ↔ g (W ω))) :
    s.prob E ≤ 18 * k ^ 2 * (s.prob (T <| W ·) / x + s.prob D) := by
  -- With `p = P(E)` and `l = -log p` the entropy is at least `l p`. Bound the entropy given `W` by
  -- Gibbs' inequality, with the odds `p / (4 k)` for `D`.
  obtain ⟨T_nonneg, D_nonneg⟩ : 0 ≤ s.prob (T <| W ·) ∧ 0 ≤ s.prob D := ⟨prob_nonneg, prob_nonneg⟩
  obtain zero | pos := (prob_nonneg (s := s) (E := E)).eq_or_lt
  · exact zero.ge.trans (by positivity)
  set p := s.prob E
  let l := -log p
  have le_l : x ≤ l := le_neg.2 ((log_le_iff_le_exp pos).2 rare)
  have l_pos : 0 < l := by linarith
  -- On `E` the surprisal is `l`.
  have lower : l * p ≤ s.entropy E :=
    mul_prob_le_expect (fun _ _ ↦ surprisal_nonneg _) fun ω _ hE ↦ by simp [surprisal, hE, l, p]
  -- As `p > 0`, the set `s` is not empty, and `0 < l p ≤ H(E) ≤ k H(E | W)` gives `k ≠ 0`.
  have hs : s.Nonempty := by
    by_contra! empty
    simp [p, empty, prob] at pos
  have hk : (1 : ℝ) ≤ k := mod_cast Nat.pos_of_ne_zero fun zero ↦
    (lower.trans h).not_gt (by simp [zero, l_pos, pos])
  -- The logarithm of the odds is `log (4 k) + l ≤ 4 k + l`, and `1 / 2 ≤ l`, `1 ≤ k`.
  have log_le : log (4 * k / p) ≤ 9 * k * l := by
    rw [log_div (by positivity) pos.ne']
    nlinarith [log_le_self (by positivity : (0 : ℝ) ≤ 4 * k)]
  have one_le : 1 ≤ 4 * k / p := (one_le_div pos).2 (prob_le_one.trans (by linarith))
  have le := calc l * p
      _ ≤ k * s.condEntropy E W := lower.trans h
      _ ≤ k * (s.prob (T <| W ·) + ((4 * k / p)⁻¹ + 9 * k * l * s.prob D)) := by
        grw [condEntropy_le_prob_add_of_guess hs T g right one_le, log_le]
      _ = l * (k / l * s.prob (T <| W ·) + p / (4 * l) + 9 * k ^ 2 * s.prob D) := by
        field_simp
        ring
      _ ≤ l * (9 * k ^ 2 / x * s.prob (T <| W ·) + p / (4 * 2⁻¹) + 9 * k ^ 2 * s.prob D) := by
        -- Use `x ≤ l` with `k ≤ 9 k ^ 2`, and `1 / 2 ≤ l`.
        gcongr <;> nlinarith
  -- Cancel `l`, move `p / 2` to the left and double.
  linear_combination 2 * le_of_mul_le_mul_left le l_pos

section Crossings

variable (h : ∀ τ, HidesEntropy s W (Crosses F τ) k) {τ : ℝ}
include h

/-- Let `W` hide the crossings of a variable `F` of median `0`. Then `F` crosses `τ` at most
`18 k ^ 2` times as often as `τ` lies between `F` and any function `Γ` of `W`. -/
theorem prob_crosses_le (median : s.prob (Crosses F τ) ≤ 2⁻¹) (Γ : β → ℝ) :
    s.prob (Crosses F τ) ≤ 18 * k ^ 2 * s.prob fun ω ↦ τ ∈ Ι (Γ (W ω)) (F ω) := by
  -- Apply `cheeger` with `x = 1 / 2`. Guess that `F` crosses if `Γ` does, and never give up.
  -- The guess is right unless the threshold separates `F` from `Γ`.
  have rare : s.prob (Crosses F τ) ≤ exp (-2⁻¹) := by linarith [add_one_le_exp (-2⁻¹)]
  have right (ω) : τ ∉ Ι (Γ (W ω)) (F ω) → (Crosses F τ ω ↔ Crosses Γ τ (W ω)) := by
    grind [Set.mem_uIoc]
  have le : s.prob (Crosses F τ) ≤
      18 * k ^ 2 * (s.prob (fun _ ↦ False) / 2⁻¹ + s.prob fun ω ↦ τ ∈ Ι (Γ (W ω)) (F ω)) :=
    (h τ).cheeger (T := fun _ ↦ False) (g := Crosses Γ τ) le_rfl rare fun ω _ _ ↦ right ω
  simpa [prob_eq_zero_iff.2] using le

/-- **An inequality of Poincaré type.** Let `W` hide the crossings of `F`. Then the mean distance of
`F` from its median `0` is at most `18 k ^ 2` times its mean distance from any function `Γ` of
`W`. -/
theorem expect_abs_le_mul_expect_abs_sub
    (median : ∀ τ, s.prob (Crosses F τ) ≤ 2⁻¹) (Γ : β → ℝ) :
    𝔼 ω ∈ s, |F ω| ≤ 18 * k ^ 2 * 𝔼 ω ∈ s, |F ω - Γ (W ω)| := by
  simpa [integral_const_mul, integral_prob_mem_uIoc] using
    integral_mono (μ := volume) (by fun_prop) (by fun_prop) fun τ ↦ prob_crosses_le h (median τ) Γ

variable (sum : ∀ ω ∈ s, G ω + F ω = S (W ω)) (independent : ∀ u u' : ℝ → Prop,
  s.prob (fun ω ↦ u (G ω) ∧ u' (F ω)) = s.prob (u <| G ·) * s.prob (u' <| F ·))
include sum independent

/-- **Rare crossings.** If `F` seldom crosses a threshold, then `2 (G + F)` or `-2 G` crosses it far
more often. Let the crossings of `F` keep a share `1 / k` of their entropy given `W`, and let
`G + F` be a function of `W`, where `G` is independent of `F`. If `F` crosses `τ` (that is, `τ` lies
between `0` and `F`) with probability `p ≤ exp (-x)`, where `x ≥ 1 / 2`, then `p` is at most
`18 k ^ 2 / x` times the sum of the probabilities that `2 (G + F)` and `-2 G` cross `τ`. -/
theorem prob_crosses_le_of_le_exp_neg (hx : 2⁻¹ ≤ x) (rare : s.prob (Crosses F τ) ≤ exp (-x)) :
    s.prob (Crosses F τ) ≤ 18 * k ^ 2 / x *
      (s.prob (Crosses (fun ω ↦ 2 * (G ω + F ω)) τ) + s.prob (Crosses (-2 * G ·) τ)) := by
  -- Give up if twice the sum crosses, and otherwise guess that `F` does not cross. If the guess is
  -- wrong, then `-2 G` crosses too, independently of `F`.
  let T := Crosses (2 * S ·) τ
  let Both (ω : Ω) := Crosses (-2 * G ·) τ ω ∧ Crosses F τ ω
  have right (ω) (hω : ω ∈ s) : ¬T (W ω) → ¬Both ω → (Crosses F τ ω ↔ False) := by
    -- `F` is the mean of `2 (G + F)` and `-2 G`, so one of them lies beyond `F` as seen from `0`.
    grind [Set.mem_uIoc]
  have T_eq : s.prob (T <| W ·) = s.prob (Crosses (fun ω ↦ 2 * (G ω + F ω)) τ) :=
    prob_congr (by grind)
  have both_le := calc s.prob Both
      _ = s.prob (Crosses (-2 * G ·) τ) * s.prob (Crosses F τ) :=
        independent (Crosses (-2 * ·) τ) (Crosses id τ)
      _ ≤ s.prob (Crosses (-2 * G ·) τ) / x := by
        -- The second factor is at most `exp (-x) ≤ 1 / x`.
        grw [rare, exp_neg, ← add_one_le_exp, ← le_add_of_nonneg_right zero_le_one, div_eq_mul_inv]
        all_goals exact prob_nonneg
  calc s.prob (Crosses F τ) ≤ 18 * k ^ 2 * (s.prob (T <| W ·) / x + s.prob Both) :=
        (h τ).cheeger T (fun _ ↦ False) hx rare right
    _ ≤ 18 * k ^ 2 * (s.prob (T <| W ·) / x + s.prob (Crosses (-2 * G ·) τ) / x) := by gcongr
    _ = _ := by
        rw [T_eq]
        ring

/-- A variable `F` of median `0` that `W` hides and yet nearly determines has small mean deviation:
`W` can fix `F` to within `t` and leave its crossings uncertain only if `F` varies by no more
than a multiple of `t`. Let `G` be independent of `F` with `𝔼 |G| ≤ 18 k ^ 2 𝔼 |F|` (as from
`expect_abs_le_mul_expect_abs_sub`), and let `W` determine `G + F`. Suppose that `F` is within `t`
of a function `Γ` of `W` outside an event of probability at most `exp (-(9 k) ^ 4) / (36 k ^ 2)`,
where `t > 0` and `k ≥ 1`.
Then `𝔼 |F| < 100 k ^ 2 t`. A crossing of probability below `exp (-(9 k) ^ 4)` counts as rare;
against the others that event is negligible. -/
theorem expect_abs_lt_of_approx (hs : s.Nonempty) (hk : (1 : ℝ) ≤ k) (t_pos : 0 < t)
    (median : ∀ τ, s.prob (Crosses F τ) ≤ 2⁻¹)
    (G_le : 𝔼 ω ∈ s, |G ω| ≤ 18 * k ^ 2 * 𝔼 ω ∈ s, |F ω|)
    (seldom : 36 * k ^ 2 * s.prob (fun ω ↦ t < |F ω - Γ (W ω)|) ≤ exp (-(9 * k) ^ 4)) :
    𝔼 ω ∈ s, |F ω| < 100 * k ^ 2 * t := by
  -- Call a probability below `exp (-x)` rare; `x` is large enough for the bound `l / 4` at the end.
  set D := fun ω ↦ t < |F ω - Γ (W ω)|
  set x : ℝ := (9 * k) ^ 4 with x_eq
  have le_x : 2⁻¹ ≤ x := (one_le_pow₀ (by linarith)).trans' (by norm_num)
  -- A threshold that `F` often crosses is often within `t` of `F`. One that it rarely crosses is
  -- crossed far more often by `2 (G + F)` or `-2 G`.
  let near (τ : ℝ) := s.prob fun ω ↦ τ ∈ Ι (F ω - t) (F ω + t)
  let large (τ : ℝ) := s.prob (Crosses (fun ω ↦ 2 * (G ω + F ω)) τ) + s.prob (Crosses (-2 * G ·) τ)
  have le (τ : ℝ) : s.prob (Crosses F τ) ≤ 36 * k ^ 2 * near τ + 18 * k ^ 2 / x * large τ := by
    obtain ⟨near_nonneg, large_nonneg⟩ : 0 ≤ near τ ∧ 0 ≤ large τ :=
      ⟨prob_nonneg, add_nonneg prob_nonneg prob_nonneg⟩
    obtain often | rare := le_total (exp (-x)) (s.prob (Crosses F τ))
    · have p_le : s.prob (Crosses F τ) ≤ 18 * k ^ 2 * (near τ + s.prob D) := by
        grw [← prob_or_le]
        refine (prob_crosses_le h (median τ) Γ).trans ?_
        gcongr
        exact prob_mono (by grind [Set.mem_uIoc])
      exact le_add_of_le_of_nonneg (by linarith) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (prob_crosses_le_of_le_exp_neg h sum independent le_x rare)
  -- Integrate over the thresholds. Rare crossings make up at most a quarter of the mean `l` of
  -- `|F|`.
  set l := 𝔼 ω ∈ s, |F ω|
  have l_nonneg : 0 ≤ l := by positivity
  have large_le := calc ∫ τ, large τ
      _ = 2 * 𝔼 ω ∈ s, |G ω + F ω| + 2 * 𝔼 ω ∈ s, |G ω| := by
        simp (disch := fun_prop) [large, integral_add, integral_prob_mem_uIoc, mul_expect]
      _ ≤ 74 * k ^ 2 * l := by
        grw [abs_add_le, expect_add_distrib, G_le]
        nlinarith [one_le_pow₀ hk (n := 2)]
  have l_le := calc l
      _ ≤ 36 * k ^ 2 * (t + t) + 18 * k ^ 2 / x * ∫ τ, large τ := by
        simpa (disch := fun_prop) [near, integral_add, integral_const_mul, integral_prob_mem_uIoc,
          expect_const hs, abs_of_pos (add_pos t_pos t_pos)]
          using integral_mono (μ := volume) (by fun_prop) (by fun_prop) le
      _ ≤ 72 * k ^ 2 * t + l / 4 := by
        grw [large_le, x_eq]
        field_simp
        nlinarith [l_nonneg]
  linarith [mul_pos (pow_pos (one_pos.trans_le hk) 2) t_pos]

end Crossings

namespace Refinement

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {A B C : Finset K}
  {σ : Refinement A B C} {w : Place K}

variable (σ w) in
/-- The spread measures how much `|c|_w` varies at the place `w`: it is the mean of
`|log |c / c'|_w|`, where `(a, b, c)` is uniform in `σ.triples` and `(a', b', c')` is uniform among
the kept triples in the same part (piece) of the partition `σ.pieces`. -/
noncomputable def spread : ℝ := 𝔼 ω ∈ σ.triples, 𝔼 ω' ∈ σ.piece ω, |log (w.abs (ω.c / ω'.c))|

/-- **If `(b, a c)` nearly determines `log |c|`, then `log |c|` hardly varies.** Take a random
triple `(a, b, c)` of a refinement `σ` of largest potential, with `a` and `c` not zero. Let
`W = σ.pieceAndPoint`, that is `(b, a c)` with the parts of the two partitions. Suppose that
`log |c|_w` is within `t` of a function `Γ` of `W` outside an event of probability at most
`exp (-(9 k) ^ 4) / (36 k ^ 2)`, where `t > 0` and `k ≥ 1`. Then the spread is below
`200 k ^ 2 t`. -/
theorem spread_lt {Γ : Finset (Triple K) × K × K × Finset K → ℝ} {m : ℕ} (hA : 0 ∉ A)
    (hC : 0 ∉ σ.slopes) (hk : (1 : ℝ) ≤ k) (h : IsMaxOn (potential k m) Set.univ σ) (t_pos : 0 < t)
    (seldom : 36 * k ^ 2 * σ.triples.prob
      (fun ω ↦ t < |log (w.abs ω.c) - Γ (σ.pieceAndPoint ω)|) ≤ exp (-(9 * k) ^ 4)) :
    σ.spread w < 200 * k ^ 2 * t := by
  -- Let `f = log |·|_w`. Take the distance of `f c` from its median, and of `f a` from the median
  -- of `f` on the class of `a`. Piece and point hide both and determine their sum `S`.
  let f (x : K) := log (w.abs x)
  let μ := σ.triples.quantile (f ·.c) 2
  let F (c : K) := μ - f c
  let G (a : K) := (σ.classes.part a).quantile f 2 - f a
  let S : Finset (Triple K) × K × K × Finset K → ℝ := fun (_, _, ac, X) ↦
    X.quantile f 2 + μ - f ac
  have sum (ω) (hω : ω ∈ σ.triples) : G ω.a + F ω.c = S (σ.pieceAndPoint ω) := by
    have additive : f (ω.a * ω.c) = f ω.a + f ω.c := by
      simp only [f, map_mul]
      rw [log_mul] <;> grind [w.abs.eq_zero]
    simp only [F, G, S, pieceAndPoint, point]
    linarith
  -- In each class the sum differs from `G` by `F`.
  have class_le (ω) (hω : ω ∈ σ.triples) :
      𝔼 χ ∈ σ.classFibre ω, |G χ.a| ≤ 18 * k ^ 2 * 𝔼 χ ∈ σ.classFibre ω, |F χ.c| := by
    -- In the class fibre `a` is uniform on its class `X`.
    set X := σ.classes.part ω.a
    have mem : ω.a ∈ A := (mem_product.1 hω).1
    have median (τ : ℝ) := calc (σ.classFibre ω).prob (Crosses G τ ·.a)
        _ = X.prob (Crosses G τ) := by
          rw [σ.classFibre_eq_product hω, prob_product_fst σ.nonempty.snd]
        _ = X.prob fun a ↦ τ ∈ Ι 0 (X.quantile f 2 - f a) := prob_congr fun a ha ↦ by
          simp only [Crosses, G, X, σ.classes.part_eq_of_mem (σ.classes.part_mem.2 mem) ha]
        _ ≤ 2⁻¹ := prob_mem_uIoc_le ⟨_, σ.classes.mem_part mem⟩ τ
    refine (expect_abs_le_mul_expect_abs_sub
      (fun τ ↦ hidesEntropy_classFibre h (Crosses G τ)) median S).trans_eq ?_
    congr! 2 with χ hχ
    simp [← sum χ (fibre_subset ω hχ)]
  have G_le : 𝔼 ω ∈ σ.triples, |G ω.a| ≤ 18 * k ^ 2 * 𝔼 ω ∈ σ.triples, |F ω.c| := by
    simpa [← mul_expect, expect_expect_fibre] using expect_le_expect class_le
  -- `G` depends on `a` alone and `F` on `c` alone, so they are independent.
  have independent (u u' : ℝ → Prop) : σ.triples.prob (fun ω ↦ u (G ω.a) ∧ u' (F ω.c)) =
      σ.triples.prob (u <| G ·.a) * σ.triples.prob (u' <| F ·.c) :=
    prob_product_and (u <| G ·) fun y : K × K ↦ u' (F y.2)
  have F_lt : 𝔼 ω ∈ σ.triples, |F ω.c| < 100 * k ^ 2 * t :=
    expect_abs_lt_of_approx (fun τ ↦ hidesEntropy_slope h (Crosses F τ)) sum independent
      σ.nonempty hk t_pos (median := prob_mem_uIoc_le σ.nonempty) G_le (Γ := (μ - Γ ·))
      (by simpa [F, abs_sub_comm] using seldom)
  calc σ.spread w ≤ 𝔼 ω ∈ σ.triples, 𝔼 ω' ∈ σ.piece ω, (|F ω.c| + |F ω'.c|) :=
        expect_le_expect fun ω hω ↦ expect_le_expect fun ω' hω' ↦ by
          have eq : f (ω.c / ω'.c) = F ω'.c - F ω.c := by
            simp only [F, f, map_div₀]
            rw [log_div] <;> grind [w.abs.eq_zero, mem_fibre]
          exact (congrArg abs eq).trans_le (by grw [abs_sub, add_comm])
    _ < 200 * k ^ 2 * t := by
        simp +contextual only [expect_add_distrib, expect_expect_fibre,
          fibre_nonempty, expect_const]
        linarith

end Refinement

end SumProduct
