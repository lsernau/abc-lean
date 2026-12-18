import Lib.CurveFamily.CartierNef

/-!
# Products of short forms: the slope inequality and the growth of the Hodge degrees

This file bounds the Hodge degrees `dₙ` of a family of curves in characteristic `p` from below. The
family is a function field `F` of genus `g ≥ 2` over the algebraic closure of `k(t)`, `k = k̄`, with
a coordinate `x` of degree less than `p`. A form of weight `n` is a regular `n`-canonical form; it
has length at most `q` if its norm is at most `max 1 |t| ^ q` at every place (`shortForms`). The
successive minima `μ n i` of the lengths (`hodgeMinimum`) add up to `-dₙ`, and they are not positive
for `n ≥ 2`. So quotients have nonnegative degree (`kollar_semipositivity`).

Let short forms span `V` in weight `l` and `W` in weight `a`. Clifford's theorem and the pencil
trick bound the dimension of `V ^ m` times the forms of weight `l + 2` (`mul_lt_finrank_pow_mul`),
and Hopf's lemma brings in the factor `W`;
so they bound a minimum by `m μ l j + μ a i` (`hodgeMinimum_add_le`). Add up over the pairs
`(j, i)`. For `l = 1` this is an inequality between three degrees (`mul_hodgeDegree_add_le`), which
gives `4 (g - 1) λ ≤ g κ` with Mumford's formula. For `l ≥ 2` and large `n` it shows that `dₙ` is at
least `n² dₗ / (l + 2)²`, and so is the degree of a quotient by a space of bounded dimension
(`le_hodgeDegree_sub_degree`). Both are used in `New.Curves.CanonicalClass`.

Reference: Xiao, Fibered algebraic surfaces with low slope, 1987; Cornalba–Harris, Divisor classes
associated to families of stable varieties…, 1988; for semipositivity, Kollár, Projectivity of
complete moduli, 1990, Thm 4.3.
-/

open IntermediateField Module Real Submodule GeometricField

namespace Curve

variable {k F : Type} [Field k] [Field F] [Algebra (Ω k) F] [IsFunctionField (Ω k) F] {x : F}
  {a i j l m n κ : ℕ}

variable (k x n) in
/-- The successive minima of the direct image of `ωⁿ`, numbered from zero: the infimum of the `q`
for which the regular forms `φ (dx)ⁿ` of length at most `q` span more than `j` dimensions. -/
noncomputable abbrev hodgeMinimum : ℕ → ℝ :=
  successiveMinimum (canonicalNorm ·.abs x n) (pluricanonical (Ω k) x n)

variable [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
  [IsTame (Ω k) x] (hx : Transcendental (Ω k) x) (hg : 2 ≤ genus (Ω k) F)
include p hx hg

local notation "K" => Ω k
local notation "r" n:arg => finrank K (pluricanonical K x n)
local notation "B" => shortForms k x
local notation "μ" => hodgeMinimum k x
local notation "d" => hodgeDegree k x

omit hg in
/-- **Minkowski's theorem** for the Hodge bundles: the minima add up to minus the degree. -/
theorem sum_hodgeMinimum : ∑ j ∈ .range (r n), μ n j = -d n :=
  (isAdelic_canonicalNorms hx).sum_successiveMinimum p

/-- In characteristic `p` all successive minima in the weights `n ≥ 2` are at most zero. -/
theorem hodgeMinimum_nonpos (hn : 2 ≤ n) (hj : j < r n) : μ n j ≤ 0 :=
  le_of_forall_gt_imp_ge_of_dense fun _ pos ↦ (isAdelic_canonicalNorms hx).successiveMinimum_le
    (hj.trans_le (finrank_mono (le_span_shortForms hx p hg hn pos)))

/-- **Minima of products.** Write `r n` for the dimension of the forms of weight `n` and `μ n i` for
their successive minima. In the weight `n = l m + (l + 2) + a`, products with `m` factors of weight
`l` and one of weight `a` give `i + s < r n` and `μ n (i + s) ≤ m μ l j + μ a i` for all
`s ≤ m (j + min j g)`, where `g` is the genus. -/
theorem hodgeMinimum_add_le {s : ℕ} (weight : l * m + (l + 2) + a = n) (hj : j < r l) (hi : i < r a)
    (hs : s ≤ m * (j + min j (genus K F))) : i + s < r n ∧ μ n (i + s) ≤ m * μ l j + μ a i := by
  -- Multiply a space `U` of more than `s` dimensions with a space `W` of more than `i`.
  have adelic {c} := isAdelic_canonicalNorms (n := c) hx
  have products (ε) (hε : 0 < ε) :
      i + s < (B n (m * (μ l j + ε) + ε + (μ a i + ε))).finrank K := by
    let V := span K (B l (μ l j + ε))
    let U := V ^ m * pluricanonical K x (l + 2)
    let W := span K (B a (μ a i + ε))
    have hU : s < finrank K U := hs.trans_lt (mul_lt_finrank_pow_mul hx.diff_ne_zero hg
      span_shortVectors_le (adelic.lt_finrank hj (by simpa)) m)
    have hW : i < finrank K W := adelic.lt_finrank hi (by simpa)
    have product : finrank K U + finrank K W ≤ finrank K ↥(U * W) + 1 :=
      finrank_add_finrank_le_finrank_mul_add_one hU.pos hW.pos
    -- Lengths add in products, and the forms of length `ε` span in the weight `l + 2`.
    have short : U ≤ span K (B (l * m + (l + 2)) (m * (μ l j + ε) + ε)) := by
      grw [← span_shortForms_mul_le hx, ← pow_subset_shortForms hx, ← span_pow,
        ← le_span_shortForms hx p hg le_add_self hε]
    subst weight
    calc i + s < finrank K ↥(U * W) := by omega
      _ ≤ _ := finrank_mono (by grw [short, span_shortForms_mul_le hx])
  refine ⟨(products 1 one_pos).trans_le (finrank_mono span_shortVectors_le), ?_⟩
  simpa using le_apply_zero fun ε hε ↦ adelic.successiveMinimum_le (products ε hε)

/-- **The sum of the minima of products.** Write `r n` for the dimension of the forms of weight `n`,
`μ n i` for their successive minima and `d n` for the Hodge degree. In the weight
`n = l m + (l + 2) + a` the minima, without the first `κ`, add up to at most `r l` times the sum of
the `R` minima `μ a κ, …`, less `R m d l`. These `R` minima must exist, and `R` must be small:
`R ≤ m` always suffices, and `R ≤ 2 m` does if `l = 1`. -/
theorem sum_hodgeMinimum_le {R : ℕ} (weight : l * m + (l + 2) + a = n) (room : κ + R ≤ r a)
    (step : ∀ j < r l, R * j ≤ m * (j + min j (genus K F))) :
    ∑ i ∈ .Ico κ (r n), μ n i ≤ r l * ∑ i ∈ .range R, μ a (κ + i) - R * m * d l := by
  -- Add up the bounds for the minima number `κ + i + R j`, over `i < R` and `j < r l`. These
  -- numbers are distinct, and the other minima are not positive (nonnegative in the dual order).
  let e (z : Fin (r l) × Fin R) : ℕ := κ + z.2 + R * z.1
  have bound (z) : e z < r n ∧ μ n (e z) ≤ m * μ l z.1 + μ a (κ + z.2) :=
    hodgeMinimum_add_le p hx hg weight z.1.2 (by omega) (step _ z.1.2)
  have injective : e.Injective := fun _ _ eq ↦ finProdFinEquiv.injective <|
    Fin.ext (by simpa [e, add_assoc] using eq)
  have subset : Finset.univ.image e ⊆ .Ico κ (r n) :=
    Finset.image_subset_iff.2 fun z _ ↦ Finset.mem_Ico.2 ⟨by grind, (bound z).1⟩
  calc ∑ i ∈ .Ico κ (r n), μ n i
      ≤ ∑ z : Fin (r l) × Fin R, (m * μ l z.1 + μ a (κ + z.2)) :=
        Finset.sum_le_sum_of_injOn (N := ℝᵒᵈ) e injective.injOn subset (fun z _ ↦ (bound z).2)
          fun i hi _ ↦ hodgeMinimum_nonpos p hx hg (by omega) (Finset.mem_Ico.1 hi).2
    _ = r l * ∑ i ∈ .range R, μ a (κ + i) + R * m * ∑ j ∈ .range (r l), μ l j := by
      simp [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_range, ← Finset.mul_sum,
        add_comm, mul_assoc, mul_left_comm]
    _ = _ := by rw [sum_hodgeMinimum p hx, mul_neg, ← sub_eq_add_neg]

/-- An inequality between three Hodge degrees whose leading term for `a → ∞` is the slope inequality
of Xiao and Cornalba–Harris. In characteristic `p` and genus `g ≥ 2`,
`g dₐ + (2 a - 1) a (g - 1)² d₁ ≤ dₙ` for `a ≥ 2` and `n = 3 + a g`. -/
theorem mul_hodgeDegree_add_le (ha : 2 ≤ a) :
    genus K F * d a + (2 * a - 1) * a * (genus K F - 1) ^ 2 * d 1 ≤ d (3 + a * genus K F) := by
  -- Take `m = a (g - 1)` factors of weight one, and all `r a ≤ 2 m` minima in weight `a`.
  set g := genus K F
  obtain ⟨m, hm⟩ : ∃ m, m + a = a * g := ⟨a * g - a, Nat.sub_add_cancel (by nlinarith)⟩
  have rank_one : r 1 = g := finrank_pluricanonical_one hx.diff_ne_zero
  have rank : (r a : ℤ) = (2 * a - 1) * (g - 1) := finrank_pluricanonical hx.diff_ne_zero hg ha
  have step (j) (hj : j < r 1) : r a * j ≤ m * (j + min j g) := by
    rw [min_eq_left (by omega), ← two_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right j (by nlinarith)
  have le : -d (3 + a * g) ≤ r 1 * -d a - r a * m * d 1 := by
    simpa only [← Finset.range_eq_Ico, zero_add, sum_hodgeMinimum p hx] using
      sum_hodgeMinimum_le p hx hg (n := 3 + a * g) (by omega) (zero_add _).le step
  rify at rank hm
  rw [rank, rank_one, eq_sub_of_add_eq hm] at le
  linarith

/-- **Kollár's semipositivity theorem**, for a smooth generic fibre of genus at least two and in
characteristic `p > [F : K(x)]`, so only for gonality less than `p`. Quotients of the direct image
of `ωⁿ`, `n ≥ 2`, have nonnegative degree: each subspace `V` has degree at most `dₙ`. All finite
base changes are covered, since the constants are `k(t)^alg`. -/
theorem kollar_semipositivity (hn : 2 ≤ n) {V : Submodule K F} [Module.Finite K V]
    (le : V ≤ pluricanonical K x n) : degree (canonicalNorm ·.abs x n) V ≤ d n := by
  have nonpos : ∑ j ∈ .Ico (finrank K V) (r n), μ n j ≤ 0 :=
    Finset.sum_nonpos fun _ hj ↦ hodgeMinimum_nonpos p hx hg hn (Finset.mem_Ico.1 hj).2
  exact ((isAdelic_canonicalNorms hx).degree_le_degree_add_sum p le).trans
    (add_le_of_nonpos_right nonpos)

/-- The direct image of `ωⁿ`, `n ≥ 2`, has nonnegative degree. -/
theorem hodgeDegree_nonneg (hn : 2 ≤ n) : 0 ≤ d n :=
  (degree_bot _).ge.trans (kollar_semipositivity p hx hg hn bot_le)

/-- **The degree in one weight bounds the degrees in all large weights from below.** Let `l ≥ 2`,
and let `n ≥ (dim V + 2 l + 5) (l + 2)` for a space `V` of forms of weight `n`. Then the quotient by
`V` has degree at least `(n / (l + 2))² dₗ`. -/
theorem le_hodgeDegree_sub_degree (hl : 2 ≤ l) {V : Submodule K F} [Module.Finite K V]
    (le : V ≤ pluricanonical K x n) (large : (finrank K V + 2 * l + 5) * (l + 2) ≤ n) :
    (n / (l + 2)) ^ 2 * d l ≤ d n - degree (canonicalNorm ·.abs x n) V := by
  -- The degree of `V` is at most `d n` plus the sum of the minima without the first
  -- `κ = dim V`. Products of forms of the weights `l` and `a` bound this sum by `-m² d l`.
  set κ := finrank K V
  have quotient : degree (canonicalNorm ·.abs x n) V ≤ d n + ∑ i ∈ .Ico κ (r n), μ n i :=
    (isAdelic_canonicalNorms hx).degree_le_degree_add_sum p le
  -- Let `m` be the integer above `n / (l + 2)`. As it is large, there is room for `m` factors of
  -- weight `l`, and for a last factor of weight `a ≥ κ + m + 2`.
  let m := n / (l + 2) + 1
  have lower : n < m * (l + 2) := (Nat.div_lt_iff_lt_mul (by omega)).1 (lt_add_one _)
  have m_large : κ + 2 * l + 5 < m := by nlinarith
  obtain ⟨a, le_a, weight⟩ : ∃ a ≥ κ + m + 2, l * m + (l + 2) + a = n :=
    ⟨n - (l * m + (l + 2)), by grind [Nat.div_mul_le_self n (l + 2)]⟩
  have room : κ + m ≤ r a := by
    -- By Riemann–Roch `r a ≥ 2 a - 1`, as the genus is at least two.
    have rank : (r a : ℤ) = (2 * a - 1) * (genus K F - 1) :=
      finrank_pluricanonical hx.diff_ne_zero hg (by omega)
    nlinarith only [rank, hg, le_a]
  have nonpos : ∑ i ∈ .range m, μ a (κ + i) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ hodgeMinimum_nonpos p hx hg (by omega) (by grind)
  have products :
      ∑ i ∈ .Ico κ (r n), μ n i ≤ r l * ∑ i ∈ .range m, μ a (κ + i) - m * m * d l :=
    sum_hodgeMinimum_le p hx hg weight room fun _ _ ↦ Nat.mul_le_mul_left m le_self_add
  calc (n / (l + 2)) ^ 2 * d l ≤ m ^ 2 * d l := by
        gcongr
        · exact hodgeDegree_nonneg p hx hg hl
        · exact (div_le_iff₀ (by positivity)).2 (mod_cast lower.le)
    _ ≤ d n - degree (canonicalNorm ·.abs x n) V := by
        grw [quotient, products, nonpos]
        simp [sq]

end Curve
