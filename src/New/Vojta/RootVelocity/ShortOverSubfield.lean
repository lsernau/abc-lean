import New.Vojta.TangentVectors.Defs

/-!
# Tangent vectors that are short over a subfield

This file defines vectors over `F` that are short over a subfield `k` (`IsShortOver`), the notion
that links step 11 of the overview (`Derivations.Main`) to the log Jacobian bound
(`Inequality.Determinant`). `RootVelocity.Main` has the plan of the folder and constructs them. A
vector `u` at a point `x` over `F` is measured by the norm `logTangentNorm x w ξ` of `ξ = u / x`. At
infinity it is the maximum norm. At a prime `w` with uniformiser `π_w` it is the least `ρ` with
`|ξ l - c * ord (x l)| ≤ ρ` for some `c` with `|π_w c| ≤ ρ`. The vector is *short* of length `ℓ`
(`IsShort`) if this is at most `1` at primes and `exp ℓ` at infinity.

Let `w` lie above `q = w.under k` with ramification index `e`. The absolute value `w.abs` extends
`q.abs`, and `step w = -log |π_w|` (`valueGroupStep`; `w.arch` is `1` at infinity and `0` at
primes). Take a short vector with entries in `k`, with the pole `c ord_q`, `|c| ≤ |π_q|⁻¹`. As `e`
divides `[F : k]!`, we have `[F : k]! c ord_q = c' ord_w` with `|c'| ≤ |c|`
(`exists_mul_ord_algebraMap_eq`), so after this scaling the norm at `w` is at most
`|π_w / π_q| = |π_w| ^ (1 - e) = exp (step q - step w)`. At each prime such vectors are multiples of
one vector, that of the orders, modulo integral vectors. `IsShortOver` asks these two
properties of vectors over `F`. The model is `π_q = s = y ^ 2`, `π_w = y`: the derivation `∂/∂s` has
`dlog y = 1 / (2 y ^ 2)`, of norm `|π_w|⁻¹`. Entries are at most `|π_q|⁻¹` (`abs_div_le`), and
proportional polar parts have wedge zero, so a determinant has at most the pole `π_q⁻¹`
(`abs_det_le`).
-/

open NumberField IsDedekindDomain Real LogTangent Module
open scoped Nat

variable {k F ι τ : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Fintype ι]

/-- Let `w` lie above the place `q` of `k`, and let `d ≥ [F : k]`. Then `d! ord_q = m ord_w` on `k`
for some `m` with `|m|_w ≤ 1`, as the index of ramification divides the factorial. At an infinite
place the orders are zero, and `m = 0` will do. -/
theorem NumberField.Place.exists_mul_ord_algebraMap_eq (w : Place F) {d : ℕ}
    (hd : finrank k F ≤ d) :
    ∃ m : F, w.abs m ≤ 1 ∧ ∀ a : k, m * w.ord (algebraMap k F a) = d ! * (w.under k).ord a := by
  obtain w | p := w
  · exact ⟨0, by simp [Place.ord]⟩
  let e := p.asIdeal.ramificationIdx (𝓞 k)
  obtain ⟨m, eq⟩ : e ∣ d ! :=
    Nat.dvd_factorial (Ideal.ramificationIdx_pos ..) (p.ramificationIdx_le_finrank.trans hd)
  exact ⟨m, by simpa using (Place.finite p).abs.natCast_le_pow_arch m,
    by simp [eq, e, Place.ord, p.ord_algebraMap, mul_left_comm, mul_assoc]⟩

namespace Vojta

variable (k) in
/-- The tangent vectors `u a` at the point `x` over `F` are short over `k`, of logarithmic lengths
`ℓ a`. Compared with `IsShort`, the bound `1` for the norm at a prime `w` above `q` is weakened to
`|π_w / π_q|_w`, so the `u a / x` may have poles as deep as `π_q⁻¹`; and these poles all point in
one direction. The model is a family of derivations `δ` of a function field whose `δ x / x` have at
most simple poles, extended to a ramified cover. For `k = F` it is `IsShort`
(`isShortOver_self`). -/
structure IsShortOver (ℓ : τ → ℝ) (x : ι → F) (u : τ → ι → F) : Prop where
  /-- The norm is at most `exp (ℓ a)` at an infinite place, and at most `exp (step q - step w)` at a
  prime `w` above `q`; this is `1` if `w` is unramified over `k`. -/
  logTangentNorm_le (w : Place F) (a) : logTangentNorm x w (u a / x) ≤ exp
    ((w.under k).valueGroupStep - w.valueGroupStep + w.arch * ℓ a)
  /-- At each prime of `F` the vectors `u a / x` are multiples of one vector `ξ` modulo integral
  vectors. No bound on `r` or `ξ` is needed, as `abs_div_le` bounds the entries. -/
  rank_one (p) : ∃ (r : τ → F) (ξ : ι → F), ∀ a l,
  (Place.finite p).abs (u a l / x l - r a * ξ l) ≤ 1

variable {ℓ ℓ' : τ → ℝ} {x : ι → F} {u : τ → ι → F}

/-- A family of short vectors (`IsShort`) is short over the field `F` of the point: their poles at a
prime all point in the direction of the orders of the `x l`. -/
theorem isShortOver_self (short : ∀ a, IsShort x (ℓ a) (u a)) : IsShortOver F ℓ x u where
  logTangentNorm_le w a := by simpa [w.under_self] using short a w
  rank_one p := by
    choose r _ integral using fun a ↦ logTangentNorm_le_iff.1 (short a (.finite p))
    exact ⟨r, fun l ↦ (Place.finite p).ord (x l), by simpa using integral⟩

namespace IsShortOver

variable (h : IsShortOver k ℓ x u)
include h

theorem mono (le : ℓ ≤ ℓ') : IsShortOver k ℓ' x u :=
  { h with logTangentNorm_le w a := by grw [h.logTangentNorm_le, le a] }

/-- Each `u a l / x l` has at `w` at most a simple pole of the prime of `k` below `w`, and absolute
value at most `exp (ℓ a)` at an infinite place. -/
theorem abs_div_le (w : Place F) (a : τ) (l : ι) :
    w.abs (u a l / x l) ≤ exp ((w.under k).valueGroupStep + w.arch * ℓ a) := by
  grw [← Pi.div_apply, abs_le_exp_valueGroupStep_mul_logTangentNorm (x := x), h.logTangentNorm_le,
    ← exp_add, ← add_assoc, add_sub_cancel]

/-- The pole of `u a l / x l` is smaller by a uniformiser of `w` where `x l` is a unit: its absolute
value is at most `exp |log |x l||` times the bound for the norm. -/
theorem abs_div_le_exp_abs_log (w : Place F) (a : τ) (l : ι) : w.abs (u a l / x l) ≤
    exp (|log (w.abs (x l))| + ((w.under k).valueGroupStep - w.valueGroupStep + w.arch * ℓ a)) := by
  grw [← Pi.div_apply, abs_le_exp_abs_log_mul_logTangentNorm (x := x), h.logTangentNorm_le,
    ← exp_add]

/-- **A pole of rank one counts once in a determinant.** At a prime, a bound `B ≥ 1` for the entries
of a square submatrix of `u a l / x l` also bounds its determinant. -/
theorem abs_det_le {κ : Type} [Fintype κ] [DecidableEq κ] (p) (a : κ → τ) (l : κ → ι) {B : ℝ}
    (one_le : 1 ≤ B) (le : ∀ i j, (Place.finite p).abs (u (a i) (l j) / x (l j)) ≤ B) :
    (Place.finite p).abs (Matrix.of fun i j ↦ u (a i) (l j) / x (l j)).det ≤ B :=
  have ⟨_, _, integral⟩ := h.rank_one p
  (Place.isNonarchimedean_abs_finite p).apply_det_le_of_sub_mul one_le (fun _ _ ↦ integral ..) le

end IsShortOver

end Vojta
