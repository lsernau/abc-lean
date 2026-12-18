import New.Curves.CanonicalClass.BranchPairing
import New.Curves.CanonicalClass.Cover.Basic
import New.Curves.CanonicalClass.NodeValue.StableModel
import Lib.GeometricField.PlaceSum

/-!
# Log tangent vectors at the branch values, and local Kodaira–Spencer bounds

This file defines the local terms of the canonical class inequality. For a semistable family that is
not isotrivial, in characteristic zero, over a base of genus `q` with `s` singular fibres, the
classical bound is `ω² ≤ (2 g - 2) (2 q - 2 + s)`;
the version of `FunctionField.KappaBound` bounds `ω²` by a sum over the places of the terms defined
here. Let `F / k` be a function field of genus `g`, `k = k̄` with an absolute value `v`, and let
distinct `b i` include the finite branch values of `x : F`. A *log tangent vector* `u a` gives each
`b i` a velocity `u a i`, like `db/dt`; over a number field only the span of several imitates
`db/dt`. Its *slopes* are the `(u a i - u a j) / (b i - b j)`, and its Kodaira–Spencer class sends
`η (dx)²` to `⟨u a, η⟩ = ∑ u a i · Res η dx` (residues above `b i`).

A *local Kodaira–Spencer bound*, or *local bound* (`LocalKodairaSpencerBound`), has the *term*
`(2 g - 2) (3 δ + β) + 3 r ∑ 1 / mⱼ`. Here `δ` measures how far the matrix of slopes is from rank
one (`rankOneErrors`), and `exp β` bounds the classes up to a further pole of size `exp r` that
comes from nodes of thickness `mⱼ r`. The infimum of the terms is the *local term* (`localTerm`).
Two results are proved here, for a nonarchimedean `v`: a combination of the `u a` with integral
coefficients in which no poles cancel stands for all of them up to `exp δ`
(`exists_abs_sub_mul_le`), and if `x` is tame, `|(deg x)!| = 1`, a bound for the slopes gives a
local bound (`exists_localKodairaSpencerBound_of_slope_le`).
-/

open Module Real Curve

noncomputable section

namespace CanonicalClass

variable {k F : Type} {ι κ : Type*} [Field k] {v : AbsoluteValue k ℝ} {S : ι → κ → k} {δ : ℝ}

/-! ### Rank-one errors -/

variable (v S) in
/-- The rank-one errors of a matrix `S` at `v`: the `δ ≥ 0` such that the minors of size two are at
most `exp δ` times any bound `B ≥ 1` for the entries; for a general matrix they are as large as
`B²`. For example the matrix `!![1/π, 1/π; 1/π, 1/π + 1]` has a simple pole of rank one and the
determinant `1/π`, so `0` is an error. In use the rows are the slopes of log tangent vectors. A
small error lets one combination of the rows stand for all of them (`exists_abs_sub_mul_le`). -/
def rankOneErrors : Set ℝ :=
  {δ ≥ 0 | ∀ B ≥ 1, (∀ a q, v (S a q) ≤ B) →
    ∀ a a' q q', v (S a q * S a' q' - S a q' * S a' q) ≤ exp δ * B}

/-- For a nonarchimedean `v`, a logarithmic bound `δ ≥ 0` for all entries is a rank-one error. -/
theorem mem_rankOneErrors (hv : IsNonarchimedean v) (hδ : 0 ≤ δ) (le : ∀ a q, v (S a q) ≤ exp δ) :
    δ ∈ rankOneErrors v S :=
  ⟨hδ, fun _ _ le' a _ _ _ ↦ by apply hv.abs_sub_le <;> grw [map_mul, le a, le']⟩

/-- **One row stands for all.** Let `v` be nonarchimedean, and let the matrix `S` have rank one up
to `exp δ` (`rankOneErrors`). Let `t = ∑ h a • S a` be an integral combination of the rows in which
no poles cancel: `|S a q| ≤ max (1, |t q|)` for all `a` and `q` (`general`), as holds for general
constants `h a`. Then each row is a multiple of `t` up to entries of size at most `exp δ`.
`FunctionField.PairingDegrees` pairs forms by the class of one log tangent vector only, and uses
this to treat the others as errors. -/
theorem exists_abs_sub_mul_le [Fintype ι] [Finite κ] [Nonempty κ] (hδ : δ ∈ rankOneErrors v S)
    (hv : IsNonarchimedean v) {h : ι → k} (h_le : ∀ a, v (h a) ≤ 1) {t : κ → k}
    (t_eq : t = ∑ a, h a • S a) (general : ∀ q a, v (S a q) ≤ max 1 (v (t q))) (a) :
    ∃ r, ∀ q, v (S a q - r * t q) ≤ exp δ := by
  -- Let `t` be largest at `q₀`.
  obtain ⟨q₀, largest⟩ := Finite.exists_max fun q ↦ v (t q)
  obtain integral | one_lt := le_or_gt (v (t q₀)) 1
  · refine ⟨0, fun q ↦ ?_⟩
    grw [zero_mul, sub_zero, general, largest, integral, max_self, ← one_le_exp hδ.1]
  -- If `t` has a pole, match the entries at `q₀`. Minors remain.
  have le (a q) : v (S a q) ≤ v (t q₀) := (general q a).trans (max_le one_lt.le (largest q))
  refine ⟨S a q₀ / t q₀, fun q ↦ le_of_mul_le_mul_right ?_ (one_pos.trans one_lt)⟩
  calc _ = v (S a q * t q₀ - S a q₀ * t q) := by
        rw [← map_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ (v.pos_iff.1 (by positivity))]
    _ = v (∑ a', h a' * (S a q * S a' q₀ - S a q₀ * S a' q)) := by
      simp [t_eq, Finset.mul_sum, mul_sub, mul_left_comm]
    _ ≤ _ := hv.abs_sum_le_of_forall_le (by positivity) fun a' _ ↦ by
      grw [map_mul, h_le, one_mul, hδ.2 _ one_lt.le le]

/-! ### Local Kodaira–Spencer bounds

From here on the curve is a cover `C` (`BranchedCover`) of genus `g` with `N + 2` numbers `b i`. -/

namespace BranchedCover

variable [IsAlgClosed k] [Field F] [Algebra k F] [IsFunctionField k F] {N g : ℕ}
  {C : BranchedCover k F N g} {u : ι → Fin (N + 2) → k}

open IntermediateField in
variable (C) in
/-- If `x` is tame at `v`, that is `|(deg x)!| = 1`, the curve has a stable model at `v`. -/
theorem exists_isStable (hv : IsNonarchimedean v) (tame : v (finrank k⟮C.x⟯ F).factorial = 1) :
    ∃ M : Model (v.valuationSubring hv) F, M.IsStable ∅ :=
  exists_isStable_of_tame ∅ (by grind [C.two_le_genus]) C.transcendental
    (v.valuation_eq_one_iff.2 tame)

variable (C u) in
/-- A *local Kodaira–Spencer bound* at `v` for the log tangent vectors `u a`: estimates for their
poles, which give a term (`LocalKodairaSpencerBound.term`) of the upper bound for `ω²`
(`degreeGE_localTerm` in `FunctionField.KappaBound`). The matrix of slopes has rank one up to
`exp δ`. On a stable model there are at most `6 g` nodes `X Y = c`, of thicknesses
`-log |c| ≥ m j * r` with `m j ≥ 1`, such that each integral quadratic differential `η` has
  `|⟨u a, η⟩| ≤ exp β`, or `|⟨u a, η⟩| ≤ exp (β + r) |η (Q)|` at a point `Q` deep above a node.

For example, take a stable family over a disc, `u = db/dt` and `|t - t₀| = exp (-1)`; then `δ = 0`.
At a smooth fibre `β = r = 0` and the term is `0`. At a singular fibre the class has a simple pole,
so `β = 1`, `r = 0` serve, with the term `2 g - 2`. If the only node is `X Y = (t - t₀) ^ m`, the
residue is a multiple of the value at the node, so `β = 0`, `r = 1` serve, with the term `3 / m`. In
between take `β = 1 - α`, `r = α` and the ratio `m / α`; the best `α` gives the invariant `τ` of
`NumberField.ReductionWeight`. -/
structure LocalKodairaSpencerBound (v : AbsoluteValue k ℝ) where
  /-- The rank-one error of the slopes. -/
  δ : ℝ
  /-- The logarithm of the bound for the classes away from the nodes. -/
  β : ℝ
  /-- The logarithm of the size of the further pole at the nodes. -/
  r : ℝ
  /-- The indices of the nodes. -/
  J : Type
  [fintype : Fintype J]
  /-- The `j`-th node `X Y = c` has a thickness `-log |c|` of at least `m j * r`. -/
  m : J → ℝ
  nonarch : IsNonarchimedean v
  /-- The stable model at `v`. -/
  M : Model (v.valuationSubring nonarch) F
  stable : M.IsStable ∅
  rank_one : δ ∈ rankOneErrors v (slope C.b ∘ u)
  β_nonneg : 0 ≤ β
  r_nonneg : 0 ≤ r
  /-- The nodes are thick enough to carry the pole. -/
  one_le (j) : 1 ≤ m j
  /-- There are at most `6 g` nodes, as on each stable model (`IsStable.ncard_nodes_le`). -/
  few : Fintype.card J ≤ 6 * g
  /-- Each pairing `⟨u a, η⟩` with an integral quadratic differential is at most `exp β`, or at most
  `exp (β + r)` times the value of `η` at a place of one of the deep pairs, of depths `m j * r / 2`.
  The example of such a pair is `X = Y = ±√c` above a node. -/
  bounded : M.BoundedByDeepPairs C.x (branchPairing C.x C.b ∘ u) β (β + r) (m · * r / 2)

namespace LocalKodairaSpencerBound

variable (B : C.LocalKodairaSpencerBound u v)

instance : Fintype B.J := B.fintype

/-- The term `(2 g - 2) (3 δ + β) + 3 r ∑ 1 / m` of a local bound, the sum being over its nodes; for
a node of thickness `T = m r` the summand is `3 r² / T`. It bounds what the place contributes to the
upper bound for `ω²`. The shape comes from the proof modulo a large prime `p`
(`FunctionField.PairingDegrees`): three determinants, whose logarithms have a total degree of about
`p² ω² / 3` or more, are bounded at a place. The two of the obstruction to lifting Frobenius have
at most `(2 g - 2) p` rows together, with entries about `exp (p δ)`. That of the `p`-th power of a
Kodaira–Spencer class has at most `(2 g - 2) p / 3` rows, each costing `exp (p β)`, and the nodes
add `p² r ∑ 1 / m`. Divide by `p² / 3`. -/
def term : ℝ := (2 * g - 2) * (3 * B.δ + B.β) + 3 * B.r * ∑ j, 1 / B.m j

theorem sum_one_div_nonneg : 0 ≤ ∑ j, 1 / B.m j :=
  Finset.sum_nonneg fun j _ ↦ by positivity [B.one_le j]

theorem term_nonneg : 0 ≤ B.term := by
  unfold term
  positivity [two_mul_sub_two_nonneg C.two_le, B.rank_one.1, B.β_nonneg, B.r_nonneg,
    B.sum_one_div_nonneg]

end LocalKodairaSpencerBound

variable (C u) in
/-- The *local term*, what the place `v` contributes to the upper bound for `ω²`: the infimum of the
numbers `B.term` over all estimates `B` for the poles of the `u a` at `v`
(`LocalKodairaSpencerBound`). For `u = db/dt` in a stable family over a disc it is `0` at a smooth
fibre and at most `2 g - 2` at a singular one. -/
def localTerm (v : AbsoluteValue k ℝ) : ℝ := ⨅ B : C.LocalKodairaSpencerBound u v, B.term

theorem localTerm_le (B : C.LocalKodairaSpencerBound u v) : C.localTerm u v ≤ B.term :=
  ciInf_le ⟨0, Set.forall_mem_range.2 LocalKodairaSpencerBound.term_nonneg⟩ B

open IntermediateField in
/-- Let `v` be nonarchimedean and `x` tame at `v`, that is `|(deg x)!| = 1`. If `δ` is a rank-one
error and all slopes are at most `exp β`, `β ≥ 0`, then there is a local bound of term
`(2 g - 2) (3 δ + β)`. The proof takes one without nodes: the pairings with integral forms are at
most the largest slope. -/
theorem exists_localKodairaSpencerBound_of_slope_le {β : ℝ}
    (hδ : δ ∈ rankOneErrors v (slope C.b ∘ u))
    (hβ : 0 ≤ β) (hv : IsNonarchimedean v) (tame : v (finrank k⟮C.x⟯ F).factorial = 1)
    (slope_le : ∀ a q, v (slope C.b (u a) q) ≤ exp β) :
    ∃ B : C.LocalKodairaSpencerBound u v, B.term = (2 * g - 2) * (3 * δ + β) := by
  obtain ⟨M, stable⟩ := C.exists_isStable hv tame
  have small (a) (η) (hη : η ∈ canonicalBall (v.valuationSubring hv) C.x 2) :
      v (branchPairing C.x C.b (u a) η) ≤ exp β :=
    C.isBranchSet.abs_branchPairing_le_of_slope_le hv tame hη (slope_le a)
  let B : C.LocalKodairaSpencerBound u v :=
    { δ, β, r := 0, J := Empty, m := nofun, nonarch := hv, M, stable
      rank_one := hδ
      β_nonneg := hβ
      r_nonneg := le_rfl
      one_le := nofun
      few := by simp
      bounded := ⟨nofun, nofun, fun a η hη ↦ .inl (small a η hη)⟩ }
  exact ⟨B, by simp [LocalKodairaSpencerBound.term, B]⟩

open IntermediateField in
/-- A nonarchimedean place at which `x` is tame has a local bound, since the finitely many slopes
are bounded. -/
theorem nonempty_localKodairaSpencerBound [Finite ι] (hv : IsNonarchimedean v)
    (tame : v (finrank k⟮C.x⟯ F).factorial = 1) : Nonempty (C.LocalKodairaSpencerBound u v) :=
  have ⟨M, le⟩ := Finite.exists_le fun q : ι × _ ↦ v (slope C.b (u q.1) q.2)
  have le (a q) : v (slope C.b (u a) q) ≤ exp (log⁺ M) := (le (a, q)).trans (le_exp_posLog M)
  (exists_localKodairaSpencerBound_of_slope_le (mem_rankOneErrors hv posLog_nonneg le)
    posLog_nonneg hv tame le).nonempty

end BranchedCover

end CanonicalClass
