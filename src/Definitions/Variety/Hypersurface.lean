import Mathlib

/-!
# Smooth hypersurfaces and good reduction

A form `F` in `n` variables defines a hypersurface `F = 0` in `ℙ^(n-1)`. This file says when it is
smooth over the ring of coefficients (`MvPolynomial.IsSmoothForm`), and when a hypersurface over a
number field has good reduction at a prime (`MvPolynomial.HasGoodReduction`). For a matrix `g`,
`aeval g.toMvPolynomial F` is the form `x ↦ F (g x)`.

Used by the theorems on hypersurfaces in `Theorems.ShafarevichVarieties`. These count forms up to
linear changes of variables, so the notions are stated for the form and not for its ideal, as in
`ProjectiveIdeal.HasSmoothReduction`.
-/

open NumberField IsDedekindDomain

namespace MvPolynomial

/-- The Jacobian criterion for the hypersurface `F = 0` over a ring `A`: over every field `k` that
`A` maps to, `F` and its partial derivatives have no common zero but `0`. For a form `F` this says
that every fibre of `F = 0` over `Spec A` is a smooth hypersurface; for a discrete valuation ring
these are the generic and the special fibre. With at least one variable, it makes `F` nonzero over
each `k`.
Junk values: with no variables every `F` counts as smooth; for a polynomial that is not a form the
condition has no meaning as smoothness of a projective hypersurface. -/
def IsSmoothForm {A : Type} [CommRing A] {n : ℕ} (F : MvPolynomial (Fin n) A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin n → k),
    eval₂ φ x F = 0 → (∀ i, eval₂ φ x (pderiv i F) = 0) → x = 0

/-- The hypersurface `F = 0` over a number field `K` has good reduction at the prime `v`, as an
embedded hypersurface (which asks more than an abstract smooth model): after scaling and an
invertible linear change of variables over `K`, the form has coefficients in the valuation ring of
`v` and is smooth over it. In particular `F = 0` is smooth over `K`.
Junk values: with no variables every `F` has good reduction; for a polynomial that is not a form the
condition has no geometric meaning. -/
def HasGoodReduction {K : Type} [Field K] [NumberField K] {n : ℕ} (F : MvPolynomial (Fin n) K)
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ (a : Kˣ) (g : GL (Fin n) K) (F₀ : MvPolynomial (Fin n) (v.valuation K).valuationSubring),
    map (v.valuation K).valuationSubring.subtype F₀ = a • aeval g.val.toMvPolynomial F ∧
      F₀.IsSmoothForm

end MvPolynomial
