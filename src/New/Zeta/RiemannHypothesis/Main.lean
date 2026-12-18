import Lib.NumberField.Place.ValuationRing
import New.Zeta.RiemannHypothesis.ErrorTerms

/-!
# The Riemann hypothesis for Dedekind zeta functions

This file draws the main consequence of the step *Castelnuovo–Severi for primes*: for
every number field `K` the nontrivial zeros of `ζ_K` have the real part `1 / 2`
(`NumberField.riemannHypothesis`). Embed `K` in a Galois number field `L ∋ √-1`, as
`exists_castelnuovoSeveri` requires. Let `e_σ(u)` be the error, divided by `e^(u / 2)`, in a
smoothed count near `eᵘ` of the powers of primes `p > Q` with Frobenius element `σ ∈ Gal(L/ℚ)`
(`primeError`). For some `Q` and `C` the inequality gives `e_σ(u) ≤ C u` for all `σ` and `u > 0`
(`hasOneSidedPrimeBound`, in `ErrorTerms`). The rest is `RiemannHypothesis.of_hasOneSidedPrimeBound`
in `Lib.LFunction.Artin.OneSidedBound`:

* Upper bounds suffice (Bombieri). The numbers `|e_σ(u)| ≤ 2 C u - e_σ(u)` have a mean of at most
  `2 C u` less the error for Riemann's `ζ`, which has no zero in `|s - 3 / 2| ≤ 1`. So by Landau's
  lemma the Laplace transform of each `e^(u / 2) e_σ(u)` converges for `re s > 1 / 2`.
* Average against the permutation character on the cosets of `Gal(L/K)`, whose L-function is
  `ζ_K`. The transform is `-ŵ f' / f` with `f = (s - 1) ζ_K`, up to a function holomorphic for
  `re s > 0` that absorbs the Euler factors at `p ≤ Q`. The Mellin transform `ŵ` of the smoothing
  has no zero with `0 < re s < 1`, so `ζ_K` has none with `1 / 2 < re s < 1`. It has none with
  `re s ≥ 1` either (Mertens, `entireZeta_ne_zero`). The functional equation reflects this.

`Theorems.Riemann`, `New.Period.SplitPrimes.FrobeniusDensity` and
`New.Zeta.Artin.Positivity` use the theorem.
-/

/-- **The extended Riemann hypothesis.** For a number field `K`, every zero of the completed zeta
function `ξ = dedekindXi K` has the real part `1 / 2`; this is the definition of
`NumberField.RiemannHypothesis K` (`Lib.LFunction.Dedekind.Zeros`), which is not Mathlib's statement
for `ζ`. Here `ξ` is the entire function that for `re s > 1` is
`s (s - 1) |discr K| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂ ζ_K(s)`; its zeros are the nontrivial zeros
of `ζ_K`, those with `0 < re s < 1`. -/
theorem NumberField.riemannHypothesis (K : Type) [Field K] [NumberField K] :
    RiemannHypothesis K := by
  obtain ⟨L, _, _, _, _, ⟨i⟩⟩ := exists_isGalois_isSquare K
  obtain ⟨q, hq, Q, hQ, bound⟩ := ExplicitFormula.exists_hasLadderBound L
  exact .of_hasOneSidedPrimeBound i (bound.hasOneSidedPrimeBound hq hQ)
