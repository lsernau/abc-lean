import New.Period.Denominator.Torus.Existence
import New.Period.Denominator.Parabolic.ModulusBound
import New.Shimura.GaloisOrbit.Descent

/-!
# The denominator of the derived Mumford–Tate algebra

This file completes the period bound, the main part of step 16 of the overview, *Large orbits*:
`New.Period.Main` reduces that step to points of small height, which are treated here. A point `y`
of the domain is a vector of `𝔤_ℝ = ℝⁿ`, the derivative of its Hodge circle; `mt` is its
Mumford–Tate algebra and `N` the denominator of the Killing projection onto `U = [mt, mt]`. For
isogenous elliptic curves without complex multiplication `U ⊆ 𝔰𝔩₂ ⊕ 𝔰𝔩₂` is the graph of the
isogeny, and a bound for `N` is an isogeny estimate as by Masser and Wüstholz. *Small* means at most
`τ (s + c)` for a numeral `c`. One step in `s` allows a power with an exponent set by the scale
(`GrowthScale`). For the scale in use (`GrowthScale.polySameDim`) this is polynomial in `τ s`, the
bound for the degree and height of `y`.

Main result (`IsBoundedQuasiSplit.max_den_derivedMumfordTateAlgebra_den_stabilizer_le`): let `𝔤` be
quasi-split at all primes, let the tower be canonical, of deep level and with constants bounded by
the term `σ s` of a fast scale (`IsSmall`), and let `τ` have the exponents of `σ`. If `y` lies in
the Siegel set of the standard basis (`siegelSet`) with a small constant and has small degree and
height, then `N` and the denominator of the centraliser `Z(mt)` are small. So is the *complexity* of
`y`, the denominator of the normaliser `U + Z(mt)` of `mt` (`IsBoundedQuasiSplit.complexity_le`).
1. `U` lies in a semisimple algebra `M` of small denominator, its *envelope*, and `Z(mt)` is small
   (`SmallEnvelope.Main`).
2. Modulo a prime that does not divide `N`, the point `y` is isogenous to one fixed by a small
   rational torus, which gives a Cartan subalgebra of `M` at all other primes (`Torus.Existence`).
3. Consider the numbers `W`, prime to that prime, modulo which a proper parabolic subalgebra holds
   the Galois orbit of a grading, as on `X₀(W)` (`IsParabolicDatum`, `IsModulus`). If all of them
   are small, so is `N` (`Parabolic.PreservedParabolic`).
4. Such a `W` is small (`Parabolic.ModulusBound`).

The steps are not independent: step 1 uses lifts of the kind in step 2 and the tool of step 3
(`Envelope.OrbitNearParabolic`). Steps 1 and 4 are transcendence arguments: the two translates lemma
(`Translates`) limits the number of lattices, that is, of Hecke translates of `y`, in which the
Galois conjugates of a matrix made from the torus are nearly integral. The steps assume the
logarithms of both denominators small (`HasCrudeDenominator`), which is no restriction.
-/

open Matrix Submodule

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

variable (hT : T.IsBoundedQuasiSplit σ τ s) (hy : T.DegreeHeightLE k y (τ s))
  (reduced : y ∈ D.siegelSet 1 (τ s))
include hT hy reduced

/-- **The period bound.** Let `𝔤` be quasi-split at all primes, let the tower be canonical, of deep
level and with constants bounded by `σ s`, where `σ` absorbs `ack 7` (`IsSmall`), and let
`τ.dim = σ.dim` (`hT`). Let `y` lie in the Siegel set of the standard basis, with constant, degree
and height at most `τ s`. Then the denominators of the Killing projections onto `[mt, mt]` and onto
`Z(mt)` are at most `τ (s + 3 · 10¹⁴ + 100)`; the offset is not sharp. -/
theorem IsBoundedQuasiSplit.max_den_derivedMumfordTateAlgebra_den_stabilizer_le :
    max (D.den (D.derivedMumfordTateAlgebra y)) (D.den (D.stabilizer y)) ≤
      τ (s + 3 * 10 ^ 14 + 100) := by
  -- A bound for the maximum by a polynomial in its logarithm suffices. So pass to a scale `ρ` above
  -- this logarithm, in which the standing assumptions hold. This costs the `100` steps:
  -- given `max ≤ 2 ^ ρ s` (`den_le`), both denominators are to be at most `ρ (s + 3 · 10¹⁴)`.
  refine GrowthScale.le_of_forall_card_divisors_le_imp_le hT.dimAbsorbs_ack_four
    fun ρ dim_eq (le : τ s ≤ ρ s) den_le _ ↦ ?_
  have crude : T.HasCrudeDenominator y σ ρ s k :=
    { isBoundedQuasiSplit := { hT with dim_eq := dim_eq.trans hT.dim_eq }
      degreeHeightLE := hy.mono le
      mem_siegelSet_one := siegelSet_mono (mod_cast le) reduced
      den_stabilizer_le := le_of_max_le_right den_le
      den_le := le_of_max_le_left den_le }
  -- The denominator of `Z(mt)` is at most `ρ (s + 12 · 10¹³)`.
  refine max_le ?_ (crude.den_stabilizer_le_size.trans (ρ.mono (by omega)))
  -- Steps 1 and 2: take an envelope `M` of size `ρ (s + 2 · 10¹⁴)` and a lift `Λ` adapted to it, at
  -- a level `t ≤ s + 2 · 10¹⁴ + 10¹¹`.
  obtain ⟨M, V, enveloped⟩ := crude.exists_hasSmallEnvelope
  obtain ⟨Λ⟩ := enveloped.nonempty_adaptedLift
  -- Steps 3 and 4: the moduli are at most `ρ (t + 10¹² + 100)`; three steps more bound the
  -- denominator.
  calc D.den (D.derivedMumfordTateAlgebra y) ≤ ρ _ :=
        Λ.den_le_of_forall_modulus_le (by omega) (·.modulus_le)
    _ ≤ ρ (s + 3 * 10 ^ 14) := ρ.mono (by omega)

/-- **Small height gives small complexity.** Let `𝔤` be quasi-split at all primes, let the tower be
small for `σ s` (`IsSmall`), and let `τ.dim = σ.dim` (`hT`). Let `y` lie in the Siegel set of the
standard basis, with constant, degree and height at most `τ s`. Then the normaliser of `mt`, which
cuts out the least special subdomain through `y`, has denominator at most `τ (s + 5 · 10¹⁴)`. The
offset is a round number above those of the lemmas used. -/
theorem IsBoundedQuasiSplit.complexity_le : D.complexity y ≤ τ (s + 5 * 10 ^ 14) := by
  -- Both `[mt, mt]` and `Z(mt)` have small denominators, so small bases. Their sum is the
  -- normaliser of `mt`.
  have den_le := hT.max_den_derivedMumfordTateAlgebra_den_stabilizer_le hy reduced
  have mt := isNormalisedSubalgebra_mumfordTateAlgebra hy.mem
  have derived := hT.spanSizeLE_of_den_le reduced mt.bracket (le_of_max_le_left den_le)
  have central := hT.spanSizeLE_of_den_le reduced mt.centralizer (le_of_max_le_right den_le)
  have spanned := derived.sup central
  rw [← normalizer_mumfordTateAlgebra hy.mem] at spanned
  exact (D.den_le_of_spanSizeLE (hT.sizeLE_dim.mono (τ.dim_mono (by omega)))
    spanned).trans (τ.mono (by omega))

end HermitianDatum.CongruenceTower
