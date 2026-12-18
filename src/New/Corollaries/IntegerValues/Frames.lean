import New.Corollaries.IntegerValues.Derivations
import Lib.Valuation.Derivation.LogDual

/-!
# Frames: arithmetic derivations that imitate logarithmic vector fields

This file gives derivations of `Hyperrat L` at any point, for the theorem on few integer values
(`Main`). The box of `Derivations` needs a typical number and gives one derivation; here no typical
number is needed, and there are as many independent derivations as the point has independent
coordinates. As in `Derivations`, `Hyperrat L` is the field of the families of rationals of height
`O(L)` modulo an ultrafilter, `growthRate` imitates `e ^ degree`, and the low numbers, of height
`o(L)`, are the constants.

Main result (`exists_isFrame`): if `r = card σ` coordinates of a point `y` are algebraically
independent over the low numbers, there is a *frame* of `r` derivations `δ b` over them (`IsFrame`):
they make no new poles, and the `r × r` determinants of the `δ b (y l) / y l` have growth rate
(`growthRate`) at most one and are not all zero. The model is `x ∂/∂x`, `y ∂/∂y` on the torus. Idea:
by the short tangent theorem, `r` coordinates of a rational point satisfy an equation of bounded
degree and small height, or the point has `r` independent tangent vectors of small total log length.
At the terms `point y i` of `y` the first case fails, and the vectors are the terms of derivations.
With `r = 1`, `Rigid` shows that what no such derivation moves is low; `RationalValues.LogForms`
evaluates `r`-forms.
-/

open MvPolynomial Filter Set NumberField IsDedekindDomain Hyperrat LogTangent FieldCount Asymptotics
open FunctionField Real Size
open scoped Nat

namespace BinaryValues

variable {ι κ σ ν : Type} [Fintype κ] [Fintype σ] [Fintype ν] {U : Ultrafilter ι} {L : U.Scale}
  {y : κ → Hyperrat L} {c : ν → Hyperrat L}

/-! ### Short vectors at a rational point

A vector `ξ`, to be thought of as `δ x / x`, is *short* of log length `ℓ` at the rational point `x`
(`(logTangentNorm x).IsShort ℓ ξ`) if all `|ξ l| ≤ exp ℓ`, and at each prime `ξ` is integral up to a
simple pole in the direction `(ord (x l))ₗ`. The model is `f′ / f`, whose residue is the order of
`f`. For the vector `v = δ x` itself, `IsShort x ℓ v` means that `ξ = v / x` is short.
-/

section Short

variable [DecidableEq σ] {x : κ → ℚ} {ξ : σ → κ → ℚ} {ℓ : σ → ℝ}
  (short : ∀ b, (logTangentNorm x).IsShort (ℓ b) (ξ b)) (I : σ → κ)
include short

/-- Each determinant of the coordinates is at most `(card σ)!` times the product of the lengths
`exp (ℓ b)`. -/
theorem abs_det_le :
    |((Matrix.of fun i b ↦ ξ b (I i)).det : ℝ)| ≤ exp (∑ b, ℓ b) * (Fintype.card σ)! := by
  -- This is the Leibniz bound at the infinite place `w` of `ℚ`.
  let w := Place.infinite Rat.infinitePlace
  have entry_le (i b) : w.abs (ξ b (I i)) ≤ 1 * exp (ℓ b) := by
    simpa [w] using (abs_le_logTangentNorm (l := I i) rfl).trans (short b w)
  calc _ = w.abs (Matrix.of fun i b ↦ ξ b (I i)).det := by simp [w]
    _ ≤ (Fintype.card σ)! ^ w.arch * ((∏ _, 1) * ∏ b, exp (ℓ b)) := w.abs.apply_det_le entry_le
    _ = _ := by simp [w, exp_sum, mul_comm]

omit [DecidableEq σ] in
/-- Let the nonzero vectors `ξ b` be short of log length `ℓ b` at the point `x`, and let `H` be the
sum of the heights of the coordinates of `x`. Then each `ℓ b` is at most `∑ ℓ + 2 (card σ) H`, since
the product formula makes every log length at least `-2 H`. -/
theorem le_sum_of_isShort (ne : ∀ b, ξ b ≠ 0) (b : σ) :
    ℓ b ≤ ∑ b, ℓ b + Fintype.card σ * (2 * ∑ l, absLogHeight₁ (x l)) := by
  have lower (b) : -(2 * ∑ l, absLogHeight₁ (x l)) ≤ ℓ b := by
    obtain ⟨l, ne⟩ := Function.ne_iff.1 (ne b)
    -- The form `ξ ↦ ξ l` has height at most `2 h(x l)`, and its value at `ξ b` is not zero.
    have product_formula : 0 ≤ 2 * absLogHeight₁ (x l) + ℓ b :=
      (isFormOfHeightLE_proj x l).add_nonneg (short b).meanLogDistLE Submodule.mem_top ne
    linarith [Finset.single_le_sum (fun l _ ↦ absLogHeight₁_nonneg (x l)) (Finset.mem_univ l)]
  grw [← Finset.card_univ, ← Finset.add_le_sum_add_card_mul (fun b _ ↦ lower b) (Finset.mem_univ b)]
  linarith [sum_absLogHeight₁_nonneg x]

end Short

/-! ### Relations of small height -/

/-- **Linear independence passes to the terms.** Let the families `x m` of rationals represent
numbers `w m` that are linearly independent over the low numbers, the families of height `o(L)`, and
let `S` be finite. Then for some `η > 0` and almost all indices `i` (along `U`) the rationals
`x m i`, `m ∈ S`, have no linear relation with coefficients of height at most `η Lᵢ`. -/
theorem exists_eventually_eq_zero_of_linearIndependent {μ : Type} {w : μ → Hyperrat L}
    {x : μ → ι → ℚ} (hx : ∀ m, x m = (w m).1) (free : LinearIndependent (smallHeightField L) w)
    (S : Finset μ) : ∃ η > 0, ∀ᶠ i in U, ∀ a : μ → ℚ,
      (∀ m, absLogHeight₁ (a m) ≤ η * L.1 i) → ∑ m ∈ S, a m * x m i = 0 → ∀ m ∈ S, a m = 0 := by
  -- Otherwise there are relations `a i` of height `o(L)`. Their coefficients represent low numbers.
  by_contra! relations
  obtain ⟨η, small, relations⟩ := L.exists_isLittleO fun η pos _ ↦ relations η pos
  obtain ⟨a, height_le : ∀ᶠ i in U, ∀ m, absLogHeight₁ (a i m) ≤ η i * L.1 i,
      root : ∀ᶠ i in U, ∑ m ∈ S, a i m * x m i = 0, ne : ∀ᶠ i in U, ∃ m ∈ S, a i m ≠ 0⟩ := by
    simpa only [eventually_and] using relations.choice
  choose c (hc : ∀ m, (a · m) = (c m).1.1) using fun m ↦ exists_smallHeightField_of_isLittleO
    ((absLogHeight₁_isBigO (height_le.mono fun _ ↦ (· m))).trans_isLittleO small)
  -- These give a relation between the `w m`, so they vanish, and so do almost all `a i`.
  have relation : ∑ m ∈ S, c m • w m = 0 :=
    (Hyperrat.eq_zero_iff (coe_sum fun m ↦ coe_mul (hc m) (hx m))).2 root
  have trivial : ∀ m ∈ S, c m = 0 := linearIndependent_iff'.1 free S c relation
  have zero : ∀ᶠ i in U, ∀ m ∈ S, a i m = 0 :=
    S.eventually_all.2 fun m hm ↦ (Hyperrat.eq_zero_iff (hc m)).1 (by simp [trivial m hm])
  obtain ⟨i, zero, m, hm, ne⟩ := (zero.and ne).exists
  exact ne (zero m hm)

/-- Let the tuple `t` of families of rationals be algebraically independent over the low numbers,
the families of height `o(L)`. Then for some `η > 0` and almost all indices `i` (along `U`) the
rational point `point t i` lies on no hypersurface of degree at most `d` and height at most
`η Lᵢ`. -/
theorem exists_eventually_not_hasBoundedHeightRelation {t : σ → Hyperrat L}
    (free : AlgebraicIndependent (smallHeightField L) t) (d : ℕ) :
    ∃ η > 0, ∀ᶠ i in U, ¬ HasBoundedHeightRelation d (η * L.1 i) (point t i) := by
  -- An equation is a linear relation between the monomials of degree at most `d`.
  let S := (Finsupp.finite_of_degree_le (σ := σ) d).toFinset
  have terms (m : σ →₀ ℕ) : (fun i ↦ m.prod (point t i · ^ ·)) = (m.prod (t · ^ ·)).1 := by
    simpa [aeval_monomial] using coe_aeval (z := t) (fun _ ↦ coe_term) (monomial m (1 : ℚ))
  obtain ⟨η, pos, trivial⟩ := exists_eventually_eq_zero_of_linearIndependent terms
    (algebraicIndependent_iff_linearIndependent_monomials.1 free) S
  refine ⟨η, pos, trivial.mono fun i trivial ⟨P, ne, degree_le, height_le, root⟩ ↦ ?_⟩
  have subset : P.support ⊆ S :=
    fun m hm ↦ (Finite.mem_toFinset _).2 ((le_totalDegree hm).trans degree_le)
  rw [eval_eq, Finset.sum_subset subset (by simp +contextual)] at root
  have zero : ∀ m ∈ S, P.coeff m = 0 := trivial _ height_le root
  obtain ⟨m, hm⟩ := support_nonempty.2 ne
  exact mem_support_iff.1 hm (zero m (subset hm))

/-! ### Tangent vectors at the terms -/

/-- **Short tangent vectors at the terms.** Let `y ∘ e` be algebraically independent over the low
numbers (the families of height `o(L)`), let the `c j` be finitely many families of integers of size
`exp (o(L))`, and `g, ε > 0`. For almost all `i` the rational point `x = point y i`, a term of `y`,
has `card σ` short vectors `v b`, with independent `v b / x`, whose log lengths add up to at most
`ε L`. They are tangent to the hypersurfaces through `x` whose equations are integer polynomials of
degree at most `g` and `ℓ¹`-norm at most `2 ^ g` in the coordinates and the terms of `c`;
these terms are constants and are not moved. So `y₁ = c₀ y₀ ^ 2` asks `v₁ / x₁ = 2 v₀ / x₀`, once
`g ≥ 3`. -/
theorem eventually_hasShortFamily (e : σ ↪ κ)
    (free : AlgebraicIndependent (smallHeightField L) (y ∘ e))
    (low : ∀ j, c j ∈ integers L ⊓ growthRate.integer) {g : ℕ} (g_pos : 0 < g) {ε : ℝ}
    (pos : 0 < ε) :
    ∀ᶠ i in U, HasShortFamily σ (point y i)
      (relationTangentSpace g (point y i) (range (point c i))) (ε * L.1 i) := by
  -- Apply `hasBoundedHeightRelation_or_hasShortFamily` to the term, with `J = ε L`. Its constants
  -- `B`, `d`, `Q` are chosen in this order. Let `B` exceed the dimension, and let the heights be at
  -- most `B J`. The degree `d` is doubly exponential in `B`.
  obtain ⟨n, height_le⟩ := exists_absLogHeight₁_le y
  obtain ⟨B, card_lt, n_le⟩ : ∃ B : ℕ, Fintype.card κ < B ∧ n ≤ B * ε :=
    ((eventually_gt_atTop _).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop _)).exists
  obtain ⟨d, le_d⟩ : ∃ d, 2 ^ 2 ^ ((8 * B) ^ 20 * (g + 1)) ≤ d := ⟨_, le_rfl⟩
  -- There is no relation of degree `d` up to a height `η L ≥ J / Q`.
  obtain ⟨η, η_pos, generic⟩ := exists_eventually_not_hasBoundedHeightRelation free d
  obtain ⟨Q, two_le, lt_η⟩ : ∃ Q : ℕ, 2 ≤ Q ∧ ε / Q < η := ((eventually_ge_atTop 2).and
    ((tendsto_const_div_atTop_nhds_zero_nat ε).eventually_lt_const η_pos)).exists
  -- The theorem allows integers up to `exp Λ` in the equations of the hypersurfaces, if `Λ` and a
  -- constant error term are small against `J`. A small multiple `Λ = θ L` of `L` bounds both the
  -- logarithms of the terms of `c` and the error term.
  obtain ⟨θ, θ_pos, small⟩ : ∃ θ > 0, Q ^ d * 2 * θ < B * ε :=
    exists_pos_mul_lt (by positivity [card_lt.pos]) _
  filter_upwards [height_le, generic, L.eventually_pos,
    eventually_isIntegral_and_abs_lt_exp low θ_pos,
    (L.2.const_mul_atTop θ_pos).eventually_ge_atTop (degreeDiscrError ℚ d)]
    with i height_le generic L_pos terms error_le
  set Λ := θ * L.1 i
  have constants : range (point c i) ⊆ algebraMap (𝓞 ℚ) ℚ '' Subring.logHouseBall ⊤ Λ := by
    rintro _ ⟨j, rfl⟩
    have house_le : house (point c i j) ≤ exp Λ :=
      house_le_iff_forall_infinitePlace.2 (by simpa using! (terms j).2.le)
    exact ⟨⟨_, (terms j).1⟩, ⟨trivial, house_le⟩, rfl⟩
  let J := ε * L.1 i
  have heights (l) : absLogHeight₁ (point y i l) ≤ B * J := by
    grw [height_le, n_le, mul_assoc]
  have large :=
    calc Q ^ d * (Λ + degreeDiscrError ℚ d) ≤ Q ^ d * (Λ + Λ) := by grw [error_le]
      _ = Q ^ d * 2 * θ * L.1 i := by ring
      _ ≤ B * J := by grw [small, mul_assoc]
  -- The first case of the theorem fails, as `J / Q ≤ η L`.
  have no_relation : ¬ HasBoundedHeightRelation d (J / Q) (point y i ∘ e) := fun relation ↦
    generic (relation.mono le_rfl (by grw [mul_div_right_comm, lt_η]))
  exact (hasBoundedHeightRelation_or_hasShortFamily
    (by positivity) constants e card_lt.le heights g_pos
    (Growth.le_tower 2 g) le_d two_le large).resolve_left no_relation

/-! ### Frames -/

variable [DecidableEq σ]

variable (y) in
/-- A frame at `y`, the arithmetic analogue of `r = card σ` independent logarithmic vector fields.
For a choice `I` of `r` coordinates, `logJacobian δ (y ∘ I)` is `det (δ b (y (I i)) / y (I i))`, the
value of `dlog (y (I 1)) ∧ ⋯ ∧ dlog (y (I r))` on the `δ b`. These values have no pole at infinity
and are not all zero. The model for `r = 1` is `d/dT` at `y = (T, T - 1)`, with the values `1 / T`
and `1 / (T - 1)`. -/
structure IsFrame (δ : σ → Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L)) : Prop where
  /-- The poles of `δ b (y l)` are among those of `y l`: a subring with the integers and `y l`
  contains it. -/
  apply_mem : ∀ b l R, integers L ≤ R → y l ∈ R → δ b (y l) ∈ R
  /-- The derivations are linearly independent on `y`. -/
  exists_ne_zero : ∃ I, logJacobian δ (y ∘ I) ≠ 0
  /-- The determinants have no pole at infinity: their terms are at most `exp (o(L))`. -/
  growthRate_le : ∀ I, growthRate (logJacobian δ (y ∘ I)) ≤ 1

/-- **Existence of logarithmic vector fields.** Let `r = card σ` coordinates `y ∘ e` of the point
`y` be algebraically independent over the numbers of height `o(L)`. Then there are `r` derivations
`δ b` over these numbers that form a frame at `y` (`IsFrame`): each `δ b (y l)` lies in every
subring that contains the integers and `y l`, and the `r × r` minors of the matrix of the
`δ b (y l) / y l` are not all zero and at most `exp (o(L))` in absolute value. -/
theorem exists_isFrame (e : σ ↪ κ) (free : AlgebraicIndependent (smallHeightField L) (y ∘ e)) :
    ∃ δ : σ → Derivation _ _ _, IsFrame y δ := by
  -- The terms have tangent vectors `v i b` of log lengths `ℓ i b` with a sum `o(L)`.
  obtain ⟨g, pos, n, c, low, derivation⟩ := exists_forall_exists_derivation y
  let tangents (i) := relationTangentSpace g (point y i) (range (point c i))
  obtain ⟨ε, small, terms : ∀ᶠ i in U, HasShortFamily σ (point y i) (tangents i) (ε i * L.1 i)⟩ :=
    L.exists_isLittleO fun _ ε_pos _ ↦ eventually_hasShortFamily e free low pos ε_pos
  -- Choose them for all `i` at once. Each clause then holds for almost all `i`.
  simp only [HasShortFamily, Filter.skolem, forall_and, eventually_and] at terms
  obtain ⟨v, ℓ, independent : ∀ᶠ i in U, LinearIndependent ℚ (v i · / point y i),
    ⟨tangent : ∀ᶠ i in U, ∀ b, v i b ∈ tangents i,
      short : ∀ᶠ i in U, ∀ b, IsShort (point y i) (ℓ i b) (v i b)⟩,
    sum_le : ∀ᶠ i in U, ∑ b, ℓ i b ≤ ε i * L.1 i⟩ := terms
  -- Each norm is at most `exp B = exp (O(L))`. So they come from derivations `δ b`.
  let B (i) := ε i * L.1 i + Fintype.card σ * (2 * ∑ l, absLogHeight₁ (point y i l))
  have bounded : B =O[U] L.1 := small.isBigO.add <|
    .const_mul_left (.const_mul_left (.fun_sum fun l _ ↦ term_isBigO (y l)) _) _
  have slow (b) : ∀ᶠ i in U,
      IsSlowLogTangent g (range (point c i)) (fun _ ↦ -B i) (point y i) (v i b) := by
    filter_upwards [tangent, short, independent, sum_le] with i tangent short independent sum_le
    refine IsShort.isSlowLogTangent ((short b).mono ?_) (tangent b) pos
    grw [le_sum_of_isShort short independent.ne_zero b, sum_le]
  have lift (b) : ∃ δ : Derivation (smallHeightField L) _ _,
      (∀ l, IsDivisibleLikeDeriv (y l) (δ (y l))) ∧ ∀ l, (v · b l) = (δ (y l)).1 :=
    derivation (v · b) (fun i _ ↦ -B i) (fun _ ↦ bounded.neg_left) (slow b)
  choose δ divisible entry_eq using lift
  -- The determinants are the classes of those of the short quotients `v i b / x`.
  have det_eq (I : σ → κ) : (fun i ↦ (Matrix.of fun a b ↦ (v i b / point y i) (I a)).det) =
      (logJacobian δ (y ∘ I)).1 :=
    coe_det fun a b ↦ coe_div (entry_eq b (I a)) coe_term
  have exists_ne_zero : ∃ I, logJacobian δ (y ∘ I) ≠ 0 := by
    -- For almost all `i` some determinant is not zero, and there are finitely many `I`.
    simp only [ne_zero_iff (det_eq _), ← U.eventually_exists_iff]
    filter_upwards [independent] with i independent
    obtain ⟨I, ne⟩ := linearIndependent_iff_exists_det_ne_zero.1 independent
    exact ⟨I, by rwa [← Matrix.det_transpose]⟩
  have size_le (I) : growthRate (logJacobian δ (y ∘ I)) ≤ 1 := by
    refine growthRate_le_one (det_eq I) (small.add (L.const_isLittleO (log (Fintype.card σ)!))) ?_
    filter_upwards [short, sum_le] with i short sum_le
    grw [abs_det_le short, sum_le, exp_add, exp_log (by positivity)]
  exact ⟨δ, fun b l _ ↦ (divisible b l).mem, exists_ne_zero, size_le⟩

end BinaryValues
