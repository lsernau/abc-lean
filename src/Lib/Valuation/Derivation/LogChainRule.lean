import Lib.Elimination.Ideal.Cramer
import Lib.Valuation.Basic
import Lib.Valuation.Polynomial.TaylorRelation

/-!
# The chain rule for logarithmic derivatives at a valuation ring

This file proves an inductive step towards local uniformisation. Let `O` be a valuation ring of a
field `K`, let `y ∈ K`, and let `S ⊆ K[X]` be closed under derivatives. For a derivation `δ` that
annihilates all coefficients, the logarithmic derivative `ξ(a) = δ a / a` obeys the chain rule
`ξ(A(y)) = δ y · A'(y) / A(y)`. So if `Q ∈ S` has the shortest *Newton step* `|Q(y) / Q'(y)|`, then
the one equation `ξ(Q(y)) = 0` forces all `ξ(A(y)) = 0`, even modulo an `O`-module. If `y` is a
simple root of `Q`, then no equation is needed.

The main result (`IsLogDerivationUpTo.factorial_smul_eq_zero`) needs no derivation. Let `ξ` be
any map from `K` to an `O`-module such that vanishing sums of products of at most `d + 2` given
functions may be differentiated by Leibniz's rule (`IsLogDerivationUpTo`). Let `ξ` vanish on a set
`G` over which the linear relations between signed sums of products of at most `d + 1` members of
`S` are defined, as by Cramer's rule. If the degrees are at most `d` and `ξ(Q(y)) = 0`, then `d!`
annihilates `ξ(A(y))`. The proof has two steps. Each relation between products may be
differentiated at `y`, if its terms have values in `O`.
And Taylor's formulas give such a relation between `A`, `Q` and their
derivatives that involves only `A` and `Q` to first order (`Polynomial.exists_taylor_relation`).

A set `Z` is a *logarithmic frame* for a set `G` if the equations `ξ(a) = 0` for `a ∈ Z` force
`ξ = 0` on `G` (`IsLogFrame`). So if `O` contains `ℚ`, adjoining the `A(y)` to a set `G` over which
the linear relations are defined adds only the function `Q(y)` to a frame
(`IsLogFrame.insert_eval`). `Lib.Resolution.Toric` obtains local coordinates from a frame, and
`Lib.Valuation.Derivation.Algebraic` bounds derivations on algebraic extensions.

Reference: Zariski, Local uniformization on algebraic varieties, 1940; compare Tevelev,
Compactifications of subvarieties of tori, 2007, Definition 1.3 and Theorem 1.4.
-/

open Polynomial Set Size
open scoped Nat

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {G : Set K} {O : ValuationSubring K}
  {U : Set K} {N N' : ℕ} {Z : Set K} {M : Type*} [AddCommGroup M] [Module O M] {ξ : K → M}

/-! ### Logarithmic derivations up to a degree, and logarithmic frames -/

variable (O U N ξ) in
/-- The map `ξ` is a *logarithmic derivation up to degree `N`* on `U`: a vanishing sum of products
of at most `N` members of `U` may be differentiated, if a product is given the sum of the `ξ a` over
its factors as logarithmic derivative. The multisets `s i` list the factors in a relation
`∑ ∏ s i = 0`, which is scaled by `g` so that its terms `t i` lie in `O`. The model is
`ξ a = δ a / a` for a derivation `δ`. -/
def IsLogDerivationUpTo : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (s : ι → Multiset K) (g : K) (t : ι → O),
    (∀ i, (s i).card ≤ N ∧ ∀ a ∈ s i, a ∈ U) → (∀ i, t i = g * (s i).prod) →
      ∑ i, t i = 0 → ∑ i, t i • ((s i).map ξ).sum = 0

theorem IsLogDerivationUpTo.mono (hξ : IsLogDerivationUpTo O U N ξ) (subset : G ⊆ U)
    (le : N' ≤ N) : IsLogDerivationUpTo O G N' ξ :=
  fun _ _ s g t short ↦ hξ s g t fun i ↦
    ⟨(short i).1.trans le, fun a ha ↦ subset ((short i).2 a ha)⟩

variable (k O U N Z) in
/-- The set `Z` is a *logarithmic frame* for `U` over `k` at `O`: every logarithmic derivation `ξ`
up to degree `N` on `U` vanishes on `U` if it vanishes on `k` and on `Z`. The model is a system of
coordinates in which the members of `U` are monomials times units. Frames of `trdeg K` functions
imitate Tevelev's condition that the subvariety of the torus defined by `U` is schön. -/
def IsLogFrame : Prop :=
  ∀ ⦃M : Type⦄ [AddCommGroup M] [Module O M] ⦃ξ : K → M⦄, IsLogDerivationUpTo O U N ξ →
    (∀ a ∈ range (algebraMap k K), ξ a = 0) → (∀ a ∈ Z, ξ a = 0) → ∀ a ∈ U, ξ a = 0

variable {S : Set K[X]} {y : K} {d n : ℕ}

open TrivSqZeroExt DualNumber in
/-- Let `Φ(Z) = ∑ τ I ∏_{l ∈ I} Z l` be a chain rule for the polynomials `ℓ 0, …, ℓ (n + 1)` at `y`
with the factor `f` (`IsChainRule`): its gradient at the values `ℓ l (y)` is `(f, *, 0, …, 0)`. At
these values the terms of `Φ` that contain `Z r`, whose sum is `Z r ∂Φ/∂Z r`, add up to `f ℓ 0 (y)`
for `r = 0` and to zero for `r > 1`. The case `r = 1` is left out as the entry `*` is free. -/
theorem _root_.Polynomial.IsChainRule.sum_filter_mem {ℓ : Fin (n + 2) → K[X]} {f : K}
    {τ : Finset (Fin (n + 2)) → K} (chain : IsChainRule ℓ y f τ) {r} (ne : r ≠ 1) :
    ∑ I with r ∈ I, τ I * ∏ l ∈ I, (ℓ l).eval y =
      if r = 0 then f * (ℓ 0).eval y else 0 := by
  -- Move the `r`-th value `t` to `t (1 + ε)` and read off the coefficient of `ε`.
  let Z (l) : K[ε] := (ℓ l).eval y • if l = r then 1 + ε else 1
  have product (I : Finset _) :
      (∏ l ∈ I, Z l).snd = if r ∈ I then ∏ l ∈ I, (ℓ l).eval y else 0 := by
    rw [Finset.prod_smul, Finset.prod_ite_eq']
    split_ifs <;> simp
  calc _ = (∑ I, τ I • ∏ l ∈ I, Z l).snd := by simp [snd_sum, product, Finset.sum_filter]
    _ = f * (Z 0).snd := chain.gradient Z (by simp [Z, apply_ite]) (by simp [Z, ne.symm])
    _ = _ := by split_ifs with zero <;> simp [Z, zero, eq_comm]

/-! ### The chain rule

In this section the linear relations between short signed sums (`smallPolyValues`) of products of
at most `d + 1` members of `S` are defined over `G`, as by Cramer's rule
(`HasSmallLinearRelations`). A term of a relation between products has at most `d + 2` factors,
its coefficient included. -/

variable (rule : HasSmallLinearRelations (2 ^ (d + 1)) G (smallPolyValues (d + 1) S))
include rule

namespace IsLogDerivationUpTo

variable (hξ : IsLogDerivationUpTo O (G ∪ eval y '' S) (d + 2) ξ) (base : ∀ a ∈ G, ξ a = 0)
include hξ base

omit rule in
/-- Let `ξ` be a logarithmic derivation up to degree `d + 2` on `G` and the values of `S` at `y`
(`IsLogDerivationUpTo`), and let it vanish on `G`. Take an identity `∑ Δ I ∏_{r ∈ I} P r = 0`
between at most `d + 1` members of `S`, with coefficients in `G`. If `a` times the values of its
terms at `y` are members `e I` of `O`, then `∑ e I ∑_{r ∈ I} ξ(P r (y)) = 0`. -/
theorem differentiate_identity_of_mem (few : n ≤ d + 1) {P : Fin n → K[X]} (mem : ∀ r, P r ∈ S)
    {Δ : Finset (Fin n) → K} (Δ_mem : ∀ I, Δ I ∈ G)
    (identity : ∑ I, Δ I • ∏ r ∈ I, P r = 0) {a : K} {e : Finset (Fin n) → O}
    (value : ∀ I, e I = a * (Δ I * ∏ r ∈ I, (P r).eval y)) :
    ∑ I, e I • ∑ r ∈ I, ξ ((P r).eval y) = 0 := by
  -- Count the coefficients `Δ I` as factors, on which `ξ` vanishes.
  let s (I) := Δ I ::ₘ I.val.map fun r ↦ (P r).eval y
  have factors (I) : (s I).card ≤ d + 2 ∧ ∀ a ∈ s I, a ∈ G ∪ eval y '' S := by
    simp [s, Δ_mem, (card_finset_fin_le I).trans few, mem_image_of_mem _ (mem _), -mem_image]
  have sum : ∑ I, e I = 0 := Subtype.ext <| by
    simpa [value, eval_finsetSum, eval_prod, Finset.mul_sum] using congr(a * eval y $identity)
  have leibniz : ∑ I, e I • ((s I).map ξ).sum = 0 := hξ s a e factors (by simp [s, value]) sum
  simpa [s, base _ (Δ_mem _)] using leibniz

/-- **Identities between polynomials may be differentiated.** Let `S` be a set of polynomials over
the field `K` such that each linear relation between signed sums of products of at most `d + 1`
members is a combination of relations with coefficients in the set `G ⊆ K`.
Let `ξ` imitate `a ↦ δ a / a` on `G`
and on the values of `S` at `y` (`IsLogDerivationUpTo`), and let it vanish on `G`. Take an identity
`∑ c I ∏_{r ∈ I} P r = 0` in `K[X]` between at most `d + 1` members, with any coefficients in `K`.
If the values `t I` of its terms at `y` lie in the valuation ring `O`, then
`∑ t I ∑_{r ∈ I} ξ(P r (y)) = 0`. -/
theorem differentiate_identity (few : n ≤ d + 1) {P : Fin n → K[X]} (mem : ∀ r, P r ∈ S)
    {c : Finset (Fin n) → K} (identity : ∑ I, c I • ∏ r ∈ I, P r = 0) {t : Finset (Fin n) → O}
    (value : ∀ I, c I * ∏ r ∈ I, (P r).eval y = t I) :
    ∑ I, t I • ∑ r ∈ I, ξ ((P r).eval y) = 0 := by
  -- Induct on the set of terms. If their values `c * x` are not all zero, some identity `Δ` over
  -- `G` has only terms of `c` and a nonzero value. Let its term `J` have the largest value.
  induction eq : Function.support c using WellFoundedLT.induction generalizing c t with
  | ind _ fewer => ?_
  let Φ := Fintype.linearCombination K (∏ r ∈ ·, P r)
  let x (I : Finset _) := ∏ r ∈ I, (P r).eval y
  obtain zero | ne := eq_or_ne (c * x) 0
  · simp [show t = 0 from funext fun I ↦ Subtype.ext ((value I).symm.trans (congrFun zero I))]
  have small (I) : Φ (Pi.basisFun K _ I) ∈ smallPolyValues (d + 1) S := by
    simpa [Φ] using smallPolyValues_mono (by simpa using (card_finset_fin_le I).trans few) le_rfl
      (prod_mem_smallPolyValues_mul fun r _ ↦ mem_smallPolyValues_self le_rfl (mem r))
  have spanned := rule.mem_span_small_ker_of_map_eq_zero _ Φ
    (by grw [Finset.card_le_univ, ← few]; simp) (fun I _ ↦ small I) identity
  obtain ⟨Δ, ⟨Δ_mem : ∀ I, Δ I ∈ G, support, relation : Φ Δ = 0⟩, Δ_ne : Δ * x ≠ 0⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span spanned (.mulRight K x) ne
  replace support (I) : c I = 0 → Δ I = 0 := by simpa [not_imp_not] using @support I
  obtain ⟨J, J_ne, largest⟩ := exists_ne_zero_forall_map_le O.valuation Δ_ne
  -- The multiple `a • Δ` with the same term `J` as `c` has values `e` in `O`, so it may be
  -- differentiated.
  let a := c J / Δ J
  have same : a * Δ J = c J := div_mul_cancel₀ _ (left_ne_zero_of_mul J_ne)
  have integral (I) : O.valuation (a * (Δ * x) I) ≤ 1 :=
    calc _ ≤ O.valuation (a * (Δ * x) J) := by grw [map_mul, map_mul, largest]
      _ = O.valuation (t J) := by rw [Pi.mul_apply, ← mul_assoc, same, value]
      _ ≤ 1 := O.valuation_le_one _
  let e (I) : O := ⟨_, O.mem_of_valuation_le_one _ (integral I)⟩
  have multiple : ∑ I, e I • ∑ r ∈ I, ξ ((P r).eval y) = 0 :=
    hξ.differentiate_identity_of_mem base few mem Δ_mem relation fun _ ↦ rfl
  -- The difference `c - a • Δ` has lost the term `J`, so it may be differentiated too.
  have lt : (c - a • Δ).support ⊂ c.support :=
    ⟨fun I ↦ mt fun zero ↦ by simp [zero, support I zero],
      fun le ↦ le (mt (support J) (left_ne_zero_of_mul J_ne)) (by simp [same])⟩
  have identity' : Φ (c - a • Δ) = 0 := by simpa [relation] using! identity
  have rest : ∑ I, (t - e) I • ∑ r ∈ I, ξ ((P r).eval y) = 0 :=
    fewer _ (eq ▸ lt) identity' (by simp [e, x, sub_mul, value, mul_assoc]) rfl
  simpa [sub_smul, multiple] using rest

/-- **The shortest Newton step controls all logarithmic derivatives.** Let each linear relation
between signed sums of products of at most `d + 1` members of `S` be a combination of relations
with coefficients in `G`. Let `ξ` imitate `a ↦ δ a / a` on `G` and on the values of `S` at `y`
(`IsLogDerivationUpTo`), and let it vanish on `G`. Let `S` be closed under derivatives, let
`A, Q ∈ S` have degree at most `d`, and let the Newton step `|Q(y) / Q'(y)|` of `Q` be at most that
of `A`. If `ξ(Q(y)) = 0`, then `d!` annihilates `ξ(A(y))`. For `ξ a = δ a / a`, where `δ`
annihilates the coefficients of `A` and `Q`, this follows from the chain rule. -/
theorem factorial_smul_eq_zero (closed : S.MapsTo derivative S) {A Q : K[X]} (hA : A ∈ S)
    (hQ : Q ∈ S) (A_le : A.natDegree ≤ d) (Q_le : Q.natDegree ≤ d)
    (slope : Q.derivative.eval y ≠ 0) (shorter :
      O.valuation (A.derivative.eval y * Q.eval y) ≤ O.valuation (A.eval y * Q.derivative.eval y))
    (vanishes : ξ (Q.eval y) = 0) : (d ! : O) • ξ (A.eval y) = 0 := by
  obtain wild | tame := eq_or_ne (d ! : K) 0
  · simp [show (d ! : O) = 0 from Subtype.ext (by simpa)]
  obtain zero | ne := eq_or_ne (A.eval y) 0
  · simp [zero, base 0 rule.zero_mem]
  -- Take the Taylor relation `∑ τ I ∏_{r ∈ I} ℓ r = 0`. Here `ℓ r = c r • P (k r)` is a multiple of
  -- a derivative of `A` or `Q`; `ℓ 0 = A / A(y)`, and `ℓ 1` is a multiple of `Q`.
  let P (l : Fin 2 × Fin d) := derivative^[l.2] (![A, Q] l.1)
  have mem : ∀ l, P l ∈ S := by simp [P, closed.iterate _ hA, closed.iterate _ hQ]
  obtain ⟨n, lt : n < d, k, c, τ, taylor : IsTaylorRelation d y _ ![A, Q] _ k c τ⟩ :=
    exists_taylor_relation (A := ![A, Q]) (a := (A.eval y)⁻¹) tame (by simp [A_le, Q_le])
      (by simp [ne]) slope shorter
  -- The values `a I` of its terms at `y` lie in `O`, so it may be differentiated.
  let t (r) := c r * (P (k r)).eval y
  have first : t 0 = 1 := by simp [t, P, taylor.first, ne]
  let a (I : Finset _) : O := ⟨τ I * ∏ r ∈ I, t r, mul_mem
    (smallPolyValues_subset_subring (by exact O.mem_of_valuation_le_one) (taylor.small I))
    (prod_mem fun r _ ↦ O.mem_of_valuation_le_one _ (taylor.integral r))⟩
  let velocity (r) := ξ ((P (k r)).eval y)
  have derivative : ∑ I, a I • ∑ r ∈ I, velocity r = 0 :=
    hξ.differentiate_identity rule base (by omega) (P := P ∘ k) (fun _ ↦ mem _)
      (c := fun I ↦ τ I * ∏ r ∈ I, c r)
      (identity := by simpa [Finset.prod_smul, mul_smul] using! taylor.relation)
      (value := by simp [a, t, Finset.prod_mul_distrib, mul_assoc])
  -- There `velocity r` has as coefficient the sum of the terms that contain `ℓ r`.
  have weight (r) (ne : r ≠ 1) : ∑ I with r ∈ I, a I = if r = 0 then (d ! : O) else 0 := by
    have terms : ∑ I with r ∈ I, τ I * ∏ l ∈ I, t l = if r = 0 then d ! * t 0 else 0 := by
      simpa only [eval_smul, smul_eq_mul] using taylor.sum_filter_mem ne
    ext
    split_ifs at terms ⊢ <;> simpa [a, first] using terms
  -- The multiple of `Q` does not move. So `d!` annihilates the velocity of `A`.
  have still : velocity 1 = 0 := by simp [velocity, P, taylor.second, vanishes]
  calc (d ! : O) • ξ (A.eval y)
    _ = ∑ r, (∑ I with r ∈ I, a I) • velocity r := by
        simp [↓Fin.sum_univ_succ, weight, still, Fin.succ_succ_ne_one, velocity, P, taylor.first]
    _ = ∑ I, a I • ∑ r ∈ I, velocity r := by
        simp only [Finset.smul_sum, Finset.sum_smul]
        exact Finset.sum_comm' (by simp)
    _ = 0 := derivative

end IsLogDerivationUpTo

/-- **Adjoining values of polynomials.** Let the set `S` of polynomials of degree at most `d` be
closed under derivatives, and let the linear relations between signed sums of products of at most
`d + 1 < N` members be defined over `G` (`HasSmallLinearRelations`).
Let `Z` be a logarithmic frame for `G` at a
valuation ring over `ℚ`, and let `Q ∈ S` have the shortest Newton step `|Q(y) / Q'(y)|` at `y`. Then
`Z` with `Q(y)` is a frame for `G` together with the values of `S` at `y`. -/
theorem IsLogFrame.insert_eval [CharZero K] (frame : IsLogFrame k O G N Z)
    (length : d + 1 < N) (hO : O.IsOver ℚ) (closed : S.MapsTo derivative S)
    (degree : ∀ P ∈ S, P.natDegree ≤ d) {Q : K[X]} (hQ : Q ∈ S) (slope : Q.derivative.eval y ≠ 0)
    (shortest : ∀ A ∈ S, O.valuation (A.derivative.eval y * Q.eval y) ≤
      O.valuation (A.eval y * Q.derivative.eval y)) :
    IsLogFrame k O (G ∪ eval y '' S) N (insert (Q.eval y) Z) := by
  intro M _ _ ξ hξ constants rests
  rw [forall_mem_insert] at rests
  have base : ∀ a ∈ G, ξ a = 0 := frame (hξ.mono subset_union_left le_rfl) constants rests.2
  rintro a (ha | ⟨A, hA, rfl⟩)
  · exact base a ha
  have chain : (d ! : O) • ξ (A.eval y) = 0 :=
    (hξ.mono subset_rfl length).factorial_smul_eq_zero rule base closed hA hQ (degree A hA)
      (degree Q hQ) slope (shortest A hA) rests.1
  have unit : IsUnit (d ! : O) := (O.valuation_eq_one_iff _).2 <| by
    simpa using hO.valuation_algebraMap (c := d !) (by positivity)
  exact unit.smul_eq_zero.1 chain

end FunctionField
