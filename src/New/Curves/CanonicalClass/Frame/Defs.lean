import Lib.NumberField.Place.AbsoluteValue
import New.Curves.CanonicalClass.LogTangent

/-!
# Small velocity families: a substitute for `db/dt` over a number field

Over `ℂ(t)` the bound for `ω²` of a curve is a sum of local terms formed from `db/dt`, where the
`b i` are the branch values of a map to the line. The folder `Frame` supplies what replaces `db/dt`
over a number field `F`, on the way to the arithmetic Bogomolov–Miyaoka–Yau inequality and
`Theorems.shafarevich_effective`. This file lists the properties needed, and the main file
`Frame.Existence` obtains them from arithmetic derivations.

Let the `b i` lie in a field `k`, in use an algebraic closure of `F`. A *log tangent vector* `u`
gives each `b i` a velocity `u i`, and its *slopes* are the `(u i - u j) / (b i - b j)`. If the
`b i` are power series in `t`, the slope of `db/dt` is `ord (b i - b j) / t` plus an integral term.
A *small velocity family* (`IsSmallVelocityFamily`) is a Galois equivariant family of log tangent
vectors, not necessarily independent, that imitates this with each prime `p` for `t`. Its slopes are
bounded at the complex embeddings. Above `p` they are at most `p`, form a matrix of rank at most one
up to integral entries, and nearly agree for pairs at equal distance (`HasRankOnePole`).
`NumberField.LocalBound` turns these properties into local terms.
-/

open Real Curve

namespace CanonicalClass

variable {k σ τ : Type} [Field k]

/-- At `v` the slopes `(u a i - u a j) / (b i - b j)` of the log tangent vectors `u a` behave like
the logarithmic derivatives of the differences `b i - b j` at a simple pole of size `B`. In the
model `D a (b i - b j) / (b i - b j) = ord (b i - b j) * D a π / π + integral`, for derivations
`D a` and a uniformiser `π`, the polar part is a product and depends only on the distance
`|b i - b j|`. -/
structure HasRankOnePole (v : AbsoluteValue k ℝ) (B : ℝ) (b : σ → k) (u : τ → σ → k) : Prop where
  /-- All slopes have absolute value at most `B`. -/
  slope_le : ∀ a q, v (slope b (u a) q) ≤ B
  /-- Up to integral terms, the matrix of the slopes (a row for each `a`, a column for each pair)
  has rank at most one: each bound `B' ≥ 1` for its entries also bounds its minors of size two, in
  place of the trivial bound `B'²`. -/
  rank_one : 0 ∈ rankOneErrors v (slope b ∘ u)
  /-- The slopes of two pairs at the same distance have the same leading polar part: they differ by
  less than `B`. This strict inequality gives the strict bound `abs_branchPairing_lt`. -/
  slope_sub_lt : ∀ a (q q' : σ × σ), v (b q.1 - b q.2) = v (b q'.1 - b q'.2) →
    v (slope b (u a) q - slope b (u a) q') < B

/-- A *small velocity family*: a family of log tangent vectors `u a` at the tuple `b` that is Galois
equivariant and whose slopes are small: at most `exp Λ` at infinity, with a simple pole of rank one
above each prime. The values `D a (b i)` of suitable arithmetic derivations are such a family
(`Frame.Existence`). It replaces the velocity `db/dt` of the function field case. -/
structure IsSmallVelocityFamily (Λ : ℝ) (b : σ → k) (u : τ → σ → k) : Prop where
  /-- An endomorphism of `k` that maps `b i` to `b j` maps `u a i` to `u a j`. -/
  equivariant (γ : k →+* k) (i j : σ) : γ (b i) = b j → ∀ a, γ (u a i) = u a j
  /-- At each complex embedding the slopes are at most `exp Λ`. -/
  infinite : ∀ (φ : k →+* ℂ) a q, ‖φ (slope b (u a) q)‖ ≤ exp Λ
  /-- Above each prime `p` the slopes have a pole of rank one and of size at most `p = 1 / |p|`. -/
  finite {v : AbsoluteValue k ℝ} {p : ℕ} : v.IsPadic p → HasRankOnePole v p b u

end CanonicalClass
