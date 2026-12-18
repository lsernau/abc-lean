import Mathlib

/-!
# Hyperbolic subsets of complex projective space

A subset of `ℙ^(N-1)(ℂ)` is given by a set `S` of nonzero vectors of `ℂ^N` that is closed under
nonzero scalars, its punctured cone. Holomorphic maps to projective space from `ℂ` or from a disc
are given by holomorphic homogeneous coordinates without common zero; every such map has them. The
file defines hyperbolicity in the sense of Brody (`IsBrodyHyperbolic`) and, through chains of
holomorphic discs (`KobayashiChain`), in the sense of Kobayashi modulo a subset
(`IsHyperbolicModulo`).

Reference: Kobayashi, Hyperbolic Complex Spaces, 1998, §§3.1, 3.2, 3.6.
-/

open Metric

variable {N : ℕ}

/-- The subset of projective space with punctured cone `S` is *Brody hyperbolic*: every entire curve
in it is constant. That is, all values of an entire map `ℂ → S` lie on one line. The notion is
meant for `0 ∉ S`: a cone that contains its vertex and another point does not satisfy it. -/
def IsBrodyHyperbolic (S : Set (Fin N → ℂ)) : Prop :=
  ∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ∈ S) → ∀ z w, ∃ c : ℂ, f z = c • f w

/-- `KobayashiChain S L p q` says that a chain of holomorphic discs in `S` leads from the projective
point `p` to the projective point `q` with total length `L`. Each disc is entered at its centre and
left at a point `a`, and counts with the Poincaré distance `log ((1 + ‖a‖) / (1 - ‖a‖))` from `0` to
`a` (curvature `-1`). The infimum of the lengths, `∞` if there is no chain, is Kobayashi's
pseudodistance on the subset of projective space with punctured cone `S`. -/
inductive KobayashiChain (S : Set (Fin N → ℂ)) : ℝ → (Fin N → ℂ) → (Fin N → ℂ) → Prop
  /-- The empty chain leads from a point to itself, with any homogeneous coordinates. -/
  | refl (p : Fin N → ℂ) (c : ℂ) : c ≠ 0 → KobayashiChain S 0 p (c • p)
  /-- A chain that ends at the centre of a disc `X` in `S` goes on to any point `X a` of it. -/
  | step (L : ℝ) (p : Fin N → ℂ) (X : ℂ → Fin N → ℂ) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → KobayashiChain S L p (X 0) →
        KobayashiChain S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

/-- The subset of projective space with punctured cone `S` is *Kobayashi hyperbolic modulo* `Δ`: two
points at Kobayashi pseudodistance zero are equal, or both lie in `Δ`. Like `S`, the set `Δ` is
given by its cone of vectors. For empty `Δ` this is Kobayashi hyperbolicity. The notion is meant
for `0 ∉ S`: a cone that contains its vertex and another point satisfies it only if it lies in
`Δ`. -/
def IsHyperbolicModulo (S Δ : Set (Fin N → ℂ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, KobayashiChain S L p q) →
    (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)
