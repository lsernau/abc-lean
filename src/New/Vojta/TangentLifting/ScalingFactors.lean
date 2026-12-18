import Lib.Elimination.Arithmetic.HeightBound
import Lib.Height.Linear
import Lib.NumberField.Approximation.Scale
import Lib.NumberField.Place.LocalError
import New.Vojta.TangentLifting.SlowFamilies

/-!
# Scaling factors, and few polynomials that serve all places

This file reduces the hypothesis of the one-variable step of the tangent lifting theorem to a
condition on a few integer polynomials, the same at all places. Let `w` be a place of a number field
`F`, let `P i` be polynomials in `X` over `ℤ[V]`, and `ψ = z + ε u` a point over the dual numbers. A
number `s + ε s′` with `s ≠ 0` is *slow* if `|s′ / s - c ord(s)| ≤ r`, for given `c` and `r` with
`|π c| ≤ r`, `π` a uniformiser (`IsSlow`). The `P i` at `ψ` have a *slow evaluation* at `y ∈ F` if
evaluation at `y` can be changed by a multiple of `ε` so that products of the `P i`, scaled to
values at most one, have small `ε`-parts (`HasSlowEvaluation`).

Main result (`exists_hasSlowEvaluation`): for some `S ⊆ ℤ[V]` of bounded cardinality, degree and
height, if the values of `S` at `ψ` are slow with the bound `r`, then the `P i` have a slow
evaluation with the bound `exp (m w) r`. The average of `m` over the places is at most a given
fraction `δ` of the height of the point, plus a constant, as `m w` is a share of the local height of
the values (`followsFromSlow_hasSlowEvaluation`). The idea: scale the `P i` by monomials in
a few numbers, and let `S` control the minors of the coefficient matrix of the products in each
multidegree (`SlowFamilies`). A number for each `P i` gives `δ = 0` but exponentially many
multidegrees (`exists_hasSlowEvaluation_of_card`). The powers `q ^ j`, `|j| ≤ N`, of one number,
with one more number for the values `0`, give polynomially many, and miss `log |P i|` by a fraction
`1 / N` of the local height (`isScaledByMonomials_progression`). Bounds are terms `σ s` of a
fast-growing sequence in which an algebraic operation costs a few steps (`GrowthScale`). `Main` and
`RootVelocity.Main` use the results.
-/

open NumberField Size Real Set TrivSqZeroExt DualNumber

variable {F ι V : Type} [Field F] [NumberField F] {σ : GrowthScale} {s : ℕ} {δ : ℝ}

/-! ### Fractions of the height -/

variable (σ s δ) in
/-- The real number `δ` is allowed as the fraction of the height in the tangent lifting theorem,
where lifting a tangent vector to a point `z` multiplies its norm at `w` by `exp (m w)`, and `m` has
average at most `n δ (h(z) + 1)` plus a constant over the places, for `n` new coordinates.
Let the scale `σ` have the bounds
`σ t` for degrees and heights and `σ.dim t` for exponents (`GrowthScale`). The condition is that
`δ ≥ 1 / σ s`, or that `δ = 0` and `σ t ≤ σ.dim (t + 1)` for all `t` (`σ.Absorbs id`, as for towers
of twos of growing height). For `δ ≥ 1 / σ s` any scale `σ` serves, and one long geometric
progression scales all values; the foliations and the short basis theorem use this case. For `δ = 0`
each value is scaled by a number of its own, and the count of values is an exponent in the bounds,
whence the condition on `σ`. The height bound by logarithmic tensors
(`GeneralType.BigPairs.LogTensorBound`) uses this case, as it has no bound for the heights of the
added coordinates. -/
def GrowthScale.IsAdmissibleHeightFraction : Prop := (σ s : ℝ)⁻¹ ≤ δ ∨ δ = 0 ∧ σ.Absorbs id

theorem GrowthScale.IsAdmissibleHeightFraction.mono (h : σ.IsAdmissibleHeightFraction s δ) {t : ℕ}
    (le : s ≤ t) : σ.IsAdmissibleHeightFraction t δ :=
  h.imp_left (inv_anti₀ (one_pos.trans_le (σ.one_le_cast s)) (cast_le (σ.mono le))).trans

theorem GrowthScale.IsAdmissibleHeightFraction.nonneg (h : σ.IsAdmissibleHeightFraction s δ) :
    0 ≤ δ :=
  h.elim (le_trans (by positivity)) (·.1.ge)

namespace Vojta.TangentLift

open Polynomial

variable [Fintype V] [Fintype ι]

/-! ### Scaling factors -/

/-- The numbers `v i` are *scaled to size `M` by monomials* at the place `w`, where `e (i, k)` are
the exponent vectors allowed for `v i`: for any scalars `a i` with `|a i v i| ≤ 1` there are numbers
`t` such that each `i` has a monomial `T = t ^ e (i, k)` with `|a i| ≤ |T|` and `|T v i| ≤ M`. So
the monomials can replace the scalars at the cost of a factor `M`. For example, with one number
`t i = a i` for each `i` this holds for `M = 1`. -/
def IsScaledByMonomials {κ ω : Type} [Fintype ω] (w : Place F) (e : ι × κ → ω → ℕ) (M : ℝ)
    (v : ι → F) : Prop :=
  ∀ a : ι → F, (∀ i, w.abs (a i * v i) ≤ 1) → ∃ t : ω → F, ∀ i, ∃ k,
    let T := ∏ o, t o ^ e (i, k) o
    w.abs (a i) ≤ w.abs T ∧ w.abs (T * v i) ≤ M

/-- **Monomials in three numbers scale all numbers.** Let `|log |v i|| ≤ μ` at the place `w` (with
`log 0 = 0`) and `N > 0`. Then monomials in three numbers, with exponents at most `N`, scale the
`v i` to size `exp (μ / N)`, times `exp 1` at infinity (`IsScaledByMonomials`): if `|a i v i| ≤ 1`,
each `i` has such a monomial `T` with `|a i| ≤ |T|` and `|T v i|` at most that size. In the proof
the numbers are `q` and `q⁻¹`, where `-log |q|` is just above `μ / N`, and the largest `a i`, which
serves the `v i = 0`. -/
theorem isScaledByMonomials_progression (w : Place F) {μ : ℝ} {N : ℕ} (pos : 0 < N) {v : ι → F}
    (log_le : ∀ i, |log (w.abs (v i))| ≤ μ) :
    IsScaledByMonomials w (fun (k : ι × (Fin 3 → Fin (N + 1))) o ↦ k.2 o)
      (exp (μ / N + w.arch)) v := by
  intro a integral
  obtain ⟨q, grid⟩ := w.exists_forall_abs_mem_Icc μ pos
  obtain ⟨o, largest⟩ := Finite.exists_max fun o : Option ι ↦ w.abs (o.elim 0 a)
  refine ⟨![q, q.val⁻¹, o.elim 0 a], fun i ↦ ?_⟩
  simp only [Fin.prod_univ_three]
  obtain zero | ne := eq_or_ne (v i) 0
  · -- The third number is the largest of the `a i`.
    exact ⟨![0, 0, ⟨1, by omega⟩], by simpa using largest i, by simp [zero, exp_nonneg]⟩
  -- A nonzero `v i` is brought just above one by a power of `q` or of `q⁻¹`.
  obtain ⟨k, k_le, lower, upper⟩ := grid _ ne (log_le i)
  have le : w.abs (a i) ≤ w.abs (q ^ k) :=
    le_of_mul_le_mul_right (by simpa only [map_mul] using (integral i).trans lower) (w.abs.pos ne)
  obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨![⟨j, by omega⟩, 0, 0], by simpa using le, by simpa using upper⟩
  · exact ⟨![0, ⟨j, by omega⟩, 0], by simpa using le, by simpa using upper⟩

omit [Fintype V] in
/-- **Slow minors give a slow evaluation.** For `b ∈ F` write `b̃ = b + ε c ord(b) b`
(`withLogDeriv`). List each polynomial `p i` over `F[ε]` once for each `k : κ`, as
`x t (i, k) = T̃ • p i` for the monomial `T = t ^ e (i, k)` in numbers `t`. For all `t` let the
products of the `x t k` have degree at most `D`, and for each scale `η` of the added monomials let
their coefficient matrix have slow maximal minors with the bound `r` (`IsSlow`), as in
`exists_dual_isSlow`. Let these monomials scale the values of the `p i` at `y` to size `M ≥ 1`
(`IsScaledByMonomials`). Then evaluation at `y` can be changed by a multiple of `ε` so that the
products of the `p i`, scaled to be at most one at `y`, have `ε`-parts at most `M ^ #ι r` at a prime
and `M ^ #ι (D + 1) r` at infinity (`HasSlowEvaluation`). -/
theorem IsScaledByMonomials.hasSlowEvaluation {κ ω : Type} [Finite κ] [Fintype ω] {w : Place F}
    {c y : F} {r M : ℝ} {D : ℕ} {p : ι → F[ε][X]} {e : ι × κ → ω → ℕ}
    (scales : IsScaledByMonomials w e M fun i ↦ ((p i).eval (inl y)).fst) (hM : 1 ≤ M)
    {x : (ω → F) → ι × κ → F[ε][X]}
    (hx : ∀ t k, x t k = withLogDeriv w c (∏ o, t o ^ e k o) • p k.1)
    (degree : ∀ t (I : Finset _), (I.prod (x t)).natDegree ≤ D) (minors : ∀ t η, IsSlow w c r
      (range (coeffMatrix D (Finset.prod · (x t)) (withLogDeriv w c η)).maximalMinor)) :
    HasSlowEvaluation w c (M ^ Fintype.card ι * ((D + 1 : ℕ) ^ w.arch * r)) y p := by
  -- Given scalars `a i`, take the numbers `t` and their monomials `T`. Evaluation at `y` lifts to a
  -- linear form `φ` with slow values on the products.
  intro a integral
  obtain ⟨t, scaled⟩ := scales a integral
  let T (k) := ∏ o, t o ^ e k o
  obtain ⟨φ, position,
      moves : IsSlow w c ((D + 1 : ℕ) ^ w.arch * r) (range fun I : Finset _ ↦ φ (I.prod (x t)))⟩ :=
    exists_dual_isSlow (degree t) ⟨∅, Finset.prod_empty⟩ (minors t) (inl y)
  -- Each `p i` has a place `f i` in the list with `|a i| ≤ |T (f i)|` and a value at most `M`. Some
  -- form `φ'` has small velocities on the products of the members at the set `K` of these places.
  choose α le bounded using scaled
  let f : ι ↪ ι × κ := ⟨fun i ↦ (i, α i), fun _ _ eq ↦ congr(($eq).1)⟩
  let K := Finset.univ.map f
  have values : ∀ k ∈ K, w.abs ((x t k).eval (inl y)).fst ≤ M := by simpa [K, hx] using! bounded
  obtain ⟨φ', agree, velocity⟩ := exists_dual_abs_snd_prod_le position moves hM values
  refine ⟨φ', agree, fun I ↦ ?_⟩
  -- The scalars differ by the factors `μ i = a i / T (f i)`, of absolute value at most one.
  let μ (i) := a i / T (f i)
  have μ_le (i) : w.abs (μ i) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ (le i) (w.abs.nonneg _)
  have prod_le : w.abs (I.prod μ) ≤ 1 := by
    simpa using Finset.prod_le_one₀ (by simp) fun i _ ↦ μ_le i
  have split (i) : μ i * T (f i) = a i :=
    div_mul_cancel_of_imp fun zero ↦ by simpa using! (le i).trans_eq (congrArg _ zero)
  have factor (i) : withLogDeriv w c (a i) • p i = withLogDeriv w c (μ i) • x t (f i) := by
    rw [hx, ← mul_smul, ← map_mul, split]
    rfl
  let ρ := (D + 1 : ℕ) ^ w.arch * r
  calc w.abs (φ' (∏ i ∈ I, withLogDeriv w c (a i) • p i)).snd
    _ = w.abs (φ' (withLogDeriv w c (I.prod μ) • (I.map f).prod (x t))).snd := by
        simp [factor, Finset.prod_smul]
    _ ≤ M ^ K.card * ρ := velocity _ (Finset.map_subset_map.2 I.subset_univ) _ prod_le
    _ = M ^ Fintype.card ι * ρ := by simp [K]

variable {P : ι → (MvPolynomial V ℤ)[X]}

/-- **Polynomials that few monomials scale have a slow evaluation.** This is the common form of the
next two theorems. The polynomials `P i`, in `X` and the variables `V`, have degree at most `d` in
`X` and size `g` (degree at most `g`, `ℓ¹`-norm at most `2 ^ g`). Each is listed once for each index
`k`, with an exponent vector `e (i, k) : ω → ℕ`; in each coordinate the exponents of the whole list
add up to at most `E ≥ 1`. The list has at most `u` members, so products of them have degree at most
`u d`. Let `b` bound `(u d + 1) (u (g + 1) + u d + 1)`, which bounds the size and the binary
logarithm of the number of the minors of their coefficient matrix, and `200 (#V + 1) ^ 2` (see
`exists_isSlow`). Then `((u d + 1) E + 1) ^ (#ω + 1) b` polynomials of size `2 b` have this
property at all places of all number fields (`FollowsFromSlow`). At a point `ψ` over `F[ε]` let the
value `s + ε s′` of each be slow with the pole `c` and the bound `r` (`IsSlow`; if `s ≠ 0` and
`|π c| ≤ r` for a uniformiser `π`, this says `|s′ / s - c ord(s)| ≤ r`). Let monomials with the
exponents `e` scale the values of the `P i` at `y` modulo `ε` to size `M ≥ 1`
(`IsScaledByMonomials`). Then the `P i` have a slow evaluation at `y` with the bound `M ^ #ι r`,
times `exp (2 ^ (4 b))` at infinity (`HasSlowEvaluation`). -/
theorem exists_hasSlowEvaluation_of_exponents {κ ω : Type} [Fintype κ] [Fintype ω]
    {g d E b u : ℕ} (hu : Fintype.card (ι × κ) ≤ u)
    (size : ∀ i, P i ∈ smallUnivariatePolys g (range .X)) (degree : ∀ i, (P i).natDegree ≤ d)
    {e : ι × κ → ω → ℕ} (one_le : 1 ≤ E) (sum_le : ∀ o, ∑ k, e k o ≤ E)
    (few : 200 * (Fintype.card V + 1) ^ 2 ≤ b)
    (hb : (u * d + 1) * (u * (g + 1) + (u * d + 1)) ≤ b) :
    FollowsFromSlow (((u * d + 1) * E + 1) ^ (Fintype.card ω + 1) * b) (2 * b)
      fun _ _ _ w c r ψ ↦ ∀ y, ∀ M ≥ 1,
        IsScaledByMonomials w e M (fun i ↦ ((P i).eval₂ ψ (inl y)).fst) →
        HasSlowEvaluation w c
          (M ^ Fintype.card ι * exp (2 ^ (4 * b) * w.arch) * r) y (map ψ ∘ P) := by
  -- The columns of the coefficient matrix `A` are the products of listed polynomials, and the
  -- monomials `X ^ j`. Each column has an exponent vector `W`: a product has the sum of those of
  -- its factors, and `X ^ j` is scaled by one more number `η`, with the index `none`.
  classical
  set D := u * d
  let A := coeffMatrix D (fun I : Finset (ι × κ) ↦ ∏ k ∈ I, P k.1) 1
  let W : Finset (ι × κ) ⊕ Fin (D + 1) → Option ω → ℕ
    | .inl I, some o => ∑ k ∈ I, e k o
    | .inr _, none => 1
    | _, _ => 0
  have product (I : Finset (ι × κ)) : ∏ k ∈ I, P k.1 ∈ smallUnivariatePolys (u * g) (range .X) :=
    smallPolyValues_mono (by grw [I.card_le_univ, hu]) le_rfl
      (prod_mem_smallPolyValues_mul fun k _ ↦ size k.1)
  have entry (i) : ∀ j, A i j ∈ smallPolyValues (u * g) (range .X)
    | .inl I => polynomial_coeff_mem_smallPolyValues (product I) i
    | .inr j => ite_mem.2 ⟨fun _ ↦ one_mem_smallPolyValues, fun _ ↦ zero_mem_smallPolyValues⟩
  have W_le : ∀ j o, W j o ≤ E
    | .inl I, some o => (Finset.sum_le_sum_of_subset I.subset_univ).trans (sum_le o)
    | .inr _, none => one_le
    | .inl _, none | .inr _, some _ => E.zero_le
  -- Few polynomials make the minors slow, as there are at most `2 ^ b`.
  have choices := calc Fintype.card (Finset (ι × κ) ⊕ Fin (D + 1)) ^ (D + 1)
    _ ≤ (2 ^ u + (D + 1)) ^ (D + 1) := by grw [← hu]; simp
    _ ≤ (2 ^ u * 2 ^ (D + 1)) ^ (D + 1) :=
        Nat.pow_le_pow_left (by nlinarith [(D + 1).lt_two_pow_self, u.one_le_two_pow]) _
    _ = 2 ^ ((D + 1) * (u + (D + 1))) := by rw [← pow_add, ← pow_mul']
    _ ≤ 2 ^ b := Nat.pow_le_pow_right two_pos (by lia)
  refine (exists_isSlow_scaled_maximalMinor entry W_le few (hb := by lia) choices).mono
    (by simp) le_rfl ?_
  -- Let the monomials in numbers `t` scale the polynomials to `x t k`. The entry of the scaled
  -- coefficient matrix in the column `j` is that of `A` times the monomial with the exponents
  -- `W j`.
  intro F _ _ w c r ψ slow y M hM scales
  let x (t : ω → F) (k) := withLogDeriv w c (∏ o, t o ^ e k o) • (P k.1).map ψ
  have columns (t η) : coeffMatrix D (Finset.prod · (x t)) (withLogDeriv w c η) = .of fun i j ↦
      withLogDeriv w c (∏ o, Option.elim o η t ^ W j o) * ψ (A i j) := by
    ext1 i (I | j)
    · -- In a product the monomials multiply, so their exponents add.
      simp [A, W, x, coeffMatrix, Finset.prod_smul, ← Polynomial.map_prod,
        ← Finset.prod_pow_eq_pow_sum, Finset.prod_comm (t := .univ (α := ω))]
    · -- The column of `X ^ j` is `η` times a unit vector.
      simp [A, W, coeffMatrix, Matrix.diagonal_apply, Matrix.one_apply]
  -- So its minors are slow, and the `P i` have a slow evaluation.
  let L := exp (2 ^ (3 * b) * w.arch)
  have minors (t η) : IsSlow w c (L * r)
      (range (coeffMatrix D (Finset.prod · (x t)) (withLogDeriv w c η)).maximalMinor) :=
    columns t η ▸ slow _
  have products (t) (I : Finset (ι × κ)) : (I.prod (x t)).natDegree ≤ D := by
    grw [natDegree_prod_le, natDegree_smul_le, natDegree_map_le, degree, Finset.sum_const,
      I.card_le_univ, hu, smul_eq_mul]
  have evaluation : HasSlowEvaluation w c (M ^ Fintype.card ι * ((D + 1 : ℕ) ^ w.arch * (L * r)))
      y (map ψ ∘ P) :=
    IsScaledByMonomials.hasSlowEvaluation (by simpa [eval_map] using scales) hM
      (fun _ _ ↦ rfl) products minors
  -- The number `D + 1` of rows adds little to the loss at infinity.
  have exponent_le := calc D + 1 + 2 ^ (3 * b)
    _ ≤ 2 ^ (3 * b) + 2 ^ (3 * b) := by grw [(D + 1).lt_two_pow_self, show D + 1 ≤ 3 * b by lia]
    _ ≤ 2 ^ (4 * b) := by grw [← mul_two, ← pow_succ, show 3 * b + 1 ≤ 4 * b by lia]
  have loss : (D + 1 : ℕ) ^ w.arch * L ≤ exp (2 ^ (4 * b) * w.arch) := by
    grw [w.natCast_pow_arch_le, ← exp_add, ← add_mul]
    gcongr
    exact mod_cast exponent_le
  simp only [← mul_assoc] at evaluation
  exact evaluation.mul_le (by positivity) (by grw [mul_assoc, loss])

/-- **Slow evaluation without loss of height, for a short list.** Let `u` polynomials `P i` have
size `g` in `X` and the variables `V` (degree at most `g`, `ℓ¹`-norm at most `2 ^ g`), and degree at
most `d` in `X`. Let `b` bound `200 (#V + 1) ^ 2` and `(u d + 1) (u (g + 1) + u d + 1)`, the latter
for the minors of the coefficient matrix of their products. Then `(u d + 2) ^ (u + 1) b`
polynomials of size `2 b` in `V` have this property at all places of all number fields
(`FollowsFromSlow`). At a point `ψ` over `F[ε]` let the value of each be slow with the bound `r`
(`IsSlow`). Then the `P i` have a slow evaluation at each `y` with the bound `r`, times
`exp (2 ^ (4 b))` at infinity (`HasSlowEvaluation`). The number `u` of the `P i` is an exponent in
the number of polynomials, so it must be small. No local height of the values enters the bound
(compare `followsFromSlow_hasSlowEvaluation`). The model for a slow value `s + ε s′` is
`|s′ / s - c ord(s)| ≤ r`. A slow evaluation changes evaluation at `y` by a multiple of `ε` so that
products of the `P i`, scaled to be at most one at `y`, have small `ε`-parts. -/
theorem exists_hasSlowEvaluation_of_card {u g d b : ℕ} (hu : Fintype.card ι = u)
    (size : ∀ i, P i ∈ smallUnivariatePolys g (range .X)) (degree : ∀ i, (P i).natDegree ≤ d)
    (few : 200 * (Fintype.card V + 1) ^ 2 ≤ b)
    (hb : (u * d + 1) * (u * (g + 1) + (u * d + 1)) ≤ b) :
    FollowsFromSlow ((u * d + 2) ^ (u + 1) * b) (2 * b) fun _ _ _ w c r ψ ↦
      ∀ y, HasSlowEvaluation w c (exp (2 ^ (4 * b) * w.arch) * r) y (map ψ ∘ P) := by
  -- Give each `P i` a scaling factor of its own: the scalar `a i` that scales it.
  classical
  let E (k : ι × Unit) : ι → ℕ := Pi.single k.1 1
  refine (exists_hasSlowEvaluation_of_exponents (by simp [hu]) size degree (e := E) le_rfl
    (by simp [E, Fintype.sum_prod_type]) few hb).mono (by simp [hu]) le_rfl
    fun F _ _ w c r ψ slow y ↦ ?_
  -- The one monomial of `P i` is `a i` itself, so the values are scaled to size `1`.
  have scales : IsScaledByMonomials w E 1 fun i ↦ ((P i).eval₂ ψ (inl y)).fst :=
    fun a integral ↦ ⟨a, fun i ↦ by simpa [E, Pi.single_apply] using integral i⟩
  simpa only [one_pow, one_mul] using slow y 1 le_rfl scales

/-- **Few polynomials make evaluation slow, up to a share of the local height.** Let `σ` be a
fast-growing sequence of bounds (`GrowthScale`); size `g` means degree at most `g` and `ℓ¹`-norm at
most `2 ^ g`. Let `P i` be at most `σ s` polynomials of size `σ s` in `X` and at most `σ s`
variables `V`, and let `δ ≥ 1 / σ s`, or `δ = 0` if `σ.Absorbs id` (`IsAdmissibleHeightFraction`).
Put `B = σ (s + 28)`, where `28` steps of the scale pay for the products, minors and counts in the
proof. Then `B` polynomials of size `B` in `V` have this property at all places `w` of all number
fields `F` (`FollowsFromSlow`). Let their values at a point `ψ` over `F[ε]` be slow with the bound
`r` (`IsSlow`). Then evaluation at any `y ∈ F` can be changed by a multiple of `ε` so that products
of the `P i`, scaled to be at most one at `y`, have `ε`-parts at most `exp (δ τ / A) r`, times
`exp (2 ^ B)` at infinity (`HasSlowEvaluation`). Here `τ = ∑ |log |v i|_w|` is the local height of
the values `v i` of the `P i` at `y` modulo `ε`, and `A = σ (s + 2)` bounds the ratio of its mean to
the height of the point plus one (`exists_hasSlowEvaluation`). -/
theorem followsFromSlow_hasSlowEvaluation (card : Fintype.card ι ≤ σ s)
    (card_V : Fintype.card V ≤ σ s)
    (size : ∀ i, P i ∈ smallUnivariatePolys (σ s) (range .X))
    (hδ : σ.IsAdmissibleHeightFraction s δ) :
    let B := σ (s + 28)
    FollowsFromSlow B B fun _ _ _ w c r ψ ↦ ∀ y,
      let τ := torusLocalHeight (fun i ↦ ((P i).eval₂ ψ (inl y)).fst) w
      HasSlowEvaluation w c (exp (δ / σ (s + 2) * τ + 2 ^ B * w.arch) * r) y (map ψ ∘ P) := by
  -- In both cases the minors have size `b`. For each multidegree `b` sums make them slow. Counts
  -- cost a constant loss at infinity.
  classical
  intro B
  have degree (i) : (P i).natDegree ≤ σ s := natDegree_le_of_mem_smallPolyValues (size i)
  let b := σ (s + 13)
  have few : 200 * (Fintype.card V + 1) ^ 2 ≤ b := by small
  have size_le : 2 * b ≤ B := by small
  let n := Fintype.card ι
  have constant_le : (n + 2 ^ (4 * b) : ℝ) ≤ 2 ^ B := mod_cast by small
  obtain share | ⟨rfl, absorbs⟩ := hδ
  case inr =>
    -- If `δ = 0`, each polynomial has a scaling factor of its own. The scale absorbs the exponent.
    have count : (n * σ s + 2) ^ (n + 1) * b ≤ B := by small
    have follows : FollowsFromSlow ((n * σ s + 2) ^ (n + 1) * b) (2 * b) fun _ _ _ w c r ψ ↦
        ∀ y, HasSlowEvaluation w c (exp (2 ^ (4 * b) * w.arch) * r) y (map ψ ∘ P) :=
      exists_hasSlowEvaluation_of_card rfl size degree few (hb := by small)
    refine follows.mono count size_le fun F _ _ w c r ψ evaluation y ↦
      (evaluation y).mul_le (exp_pos _) ?_
    grw [zero_div, zero_mul, zero_add, le_of_add_le_of_nonneg_right constant_le n.cast_nonneg]
  -- Else scale the values of the `P i` by the powers `q ^ j`, `|j| ≤ N`. They are monomials in
  -- three numbers with exponents at most `N`. List each polynomial once for each such monomial;
  -- then the minors have few multidegrees.
  let A := σ (s + 2)
  let N := σ s * σ s * A
  let κ := ι × (Fin 3 → Fin (N + 1))
  let u := σ (s + 9)
  let E := σ (s + 10)
  have card_κ : Fintype.card κ ≤ u := by simpa [κ] using by small
  have exponents (o) : ∑ k : κ, (k.2 o).val ≤ E :=
    σ.sum_le card_κ fun k _ ↦ (k.2 o).is_le.trans (by small)
  have minors : (u * σ s + 1) * (u * (σ s + 1) + (u * σ s + 1)) ≤ b := by small
  have count : ((u * σ s + 1) * E + 1) ^ (Fintype.card (Fin 3) + 1) * b ≤ B := by small
  have follows :=
    exists_hasSlowEvaluation_of_exponents card_κ size degree (σ.one_le _) exponents few minors
  refine follows.mono count size_le fun F _ _ w c r ψ slow y ↦ ?_
  -- The mesh of the logarithms of the powers is `τ / N`, so they scale the values to size `M`.
  intro τ
  have τ_nonneg : 0 ≤ τ := torusLocalHeight_nonneg ..
  let M := exp (τ / N + w.arch)
  have evaluation :
      HasSlowEvaluation w c (M ^ n * exp (2 ^ (4 * b) * w.arch) * r) y (map ψ ∘ P) :=
    slow y M (one_le_exp (by positivity)) (isScaledByMonomials_progression w
      (by positivity [σ.one_le s, σ.one_le (s + 2)]) (abs_log_le_torusLocalHeight _ w))
  -- Each of the `n` polynomials loses a factor `M`, and `n` meshes are at most `δ τ / A`.
  have meshes := calc n * (τ / N)
    _ ≤ σ s * (τ / N) := by grw [show n ≤ σ s from card]
    _ = (σ s : ℝ)⁻¹ / A * τ := by simp [N, field]
    _ ≤ δ / A * τ := by grw [share]
  refine evaluation.mul_le (by positivity) ?_
  calc M ^ n * exp (2 ^ (4 * b) * w.arch)
    _ = exp (n * (τ / N) + (n + 2 ^ (4 * b)) * w.arch) := by
        rw [← exp_nat_mul, ← exp_add]
        ring_nf
    _ ≤ exp (δ / A * τ + 2 ^ B * w.arch) := by grw [meshes, constant_le]

/-- **Few polynomials serve all places.** Let `σ` be a fast-growing sequence of bounds
(`GrowthScale`); size `g` means degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Let `P i` be at
most `σ s` polynomials of size `σ s` in `X` and at most `σ s` variables `V`, and let `δ ≥ 1 / σ s`,
or `δ = 0` if `σ.Absorbs id` (`IsAdmissibleHeightFraction`). Give `X` and the variables the values
`z (e none)` and `z (e (some j))`, coordinates of a point `z` of height `h(z)`. Put
`B = σ (s + 28)`, where `28` steps of the scale pay for the products, minors and counts in the
proof. There are a set `S` of at most `B` polynomials of size `B` in `V` and a finitely supported
function `m ≥ 0` on the places with average (weighted by local degrees, as in the product formula)
at most `δ (h(z) + 1) + 2 ^ B` (`IsEffectiveOfDegreeLE`) that have this property. Let the point `ψ`
over `F[ε]` give the variables these values modulo `ε`, and let the value of each member of `S` at
`ψ` be slow at `w` with the bound `r` (`IsSlow`). Then the `P i` have a slow evaluation at
`z (e none)` with the bound `exp (m w) r` (`HasSlowEvaluation`). -/
theorem exists_hasSlowEvaluation {ρ : Type} [Fintype ρ] (card : Fintype.card ι ≤ σ s)
    (z : ρ → F) (e : Option V → ρ) (card_V : Fintype.card V ≤ σ s)
    (size : ∀ i, P i ∈ smallUnivariatePolys (σ s) (range .X))
    (hδ : σ.IsAdmissibleHeightFraction s δ) :
    let B := σ (s + 28)
    ∃ S : Finset (MvPolynomial V ℤ), S.card ≤ B ∧ (∀ Q ∈ S, PolySizeLE B Q) ∧
      ∃ m : Place F → ℝ, IsEffectiveOfDegreeLE (δ * (affineAbsLogHeight z + 1) + 2 ^ B) m ∧
      ∀ (w : Place F) (c : F) (r : ℝ) (ψ : MvPolynomial V ℤ →+* F[ε]),
        (∀ Q, (ψ Q).fst = Q.aeval (z ∘ e ∘ some)) →
        (∀ Q ∈ S, IsSlow w c r {ψ Q}) →
        HasSlowEvaluation w c (exp (m w) * r) (z (e none)) (map ψ ∘ P) := by
  -- The loss is the share `δ / A` of the local height of the values `v` of the `P i` at `z`.
  intro B
  let A := σ (s + 2)
  obtain ⟨S, card_S : S.card ≤ B, size_S : ∀ Q ∈ S, PolySizeLE B Q, slow⟩ :=
    followsFromSlow_hasSlowEvaluation card card_V size hδ
  let v (i) := (P i).eval₂ (MvPolynomial.aeval (R := ℤ) (z ∘ e ∘ some)).toRingHom (z (e none))
  let m (w : Place F) := δ / A * torusLocalHeight v w + 2 ^ B * w.arch
  -- Each `v i` has height at most `σ s h`, so their local height has mean at most `A h`.
  set h := affineAbsLogHeight z + 1
  have nonneg : 0 ≤ h := by positivity [affineAbsLogHeight_nonneg z]
  have value_mem (i) : v i ∈ smallPolyValues (σ s) (range z) := by
    refine map_mem_smallPolyValues (eval₂RingHom ..) ?_ (size i)
    rintro _ (rfl | ⟨_, ⟨j, rfl⟩, rfl⟩) <;> simp
  have height_le (i) : absLogHeight₁ (v i) ≤ σ s * h :=
    (absLogHeight₁_le_affineAbsLogHeight v i).trans
      (affineAbsLogHeight_le_of_mem_smallPolyValues value_mem)
  have mean_le := calc 2 * ∑ i, absLogHeight₁ (v i)
    _ ≤ 2 * Fintype.card ι * σ s * h := by
      grw [height_le]
      simp [mul_assoc]
    _ ≤ A * h := mul_le_mul_of_nonneg_right (by small) nonneg
  have share_nonneg : 0 ≤ δ / A := by positivity [hδ.nonneg]
  have cost : IsEffectiveOfDegreeLE (δ / A * (2 * ∑ i, absLogHeight₁ (v i)) + 2 ^ B * 1) m :=
    ((isEffectiveOfDegreeLE_torusLocalHeight v).const_mul share_nonneg).add
      (isEffectiveOfDegreeLE_arch.const_mul (by positivity))
  have loss : IsEffectiveOfDegreeLE (δ * h + 2 ^ B) m :=
    cost.mono (by grw [mean_le, ← mul_assoc, div_mul_cancel₀ _ (σ.cast_pos _).ne', mul_one])
  -- At a point `ψ` above `z` the values modulo `ε` are the `v i`.
  refine ⟨S, card_S, size_S, m, loss, fun w c r ψ hψ base ↦ ?_⟩
  have value (i) : ((P i).eval₂ ψ (inl (z (e none)))).fst = v i := by
    simp [v, hψ, eval₂_eq_sum_range, fst_sum]
  simpa only [value] using slow w c r ψ base (z (e none))

end Vojta.TangentLift
