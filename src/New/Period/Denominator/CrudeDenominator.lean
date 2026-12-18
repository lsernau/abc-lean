import New.Period.Denominator.SmallEnvelope.Stabilizer
import New.Period.GaloisImage.HodgeTate.Main
import New.Period.AlgebraicPoint.InnerMarking
import New.Period.AlgebraicPoint.Continuity
import New.Period.GaloisImage.Envelope
import New.Period.Translates.Components.Local

/-!
# Standing assumptions of the period bound

This folder proves the *period bound*, on which large Galois orbits rest (`New.Period.Main`): if a
point `y` of a Siegel set has small degree and height, then `U = [mt, mt]`, for its Mumford–Tate
algebra `mt`, has a small denominator `N`. For two isogenous elliptic curves without complex
multiplication `U` is the graph of the isogeny in `𝔰𝔩₂ ⊕ 𝔰𝔩₂` and `N` measures its degree, so this
is an isogeny estimate like that of Masser and Wüstholz. The theorem is in `Denominator.Main`; the
steps, in reading order, are these.
1. The subfolders `Envelope` and `SmallEnvelope`: `U` lies in a semisimple algebra `M` of small
   denominator. The definitions are in `GaloisImage.Hull` and `GaloisImage.Envelope`. This step
   already uses a toral lift and the count of step 4, and `Envelope.OrbitNearParabolic` (a pole
   gives a parabolic subalgebra) serves steps 1 and 3.
2. `Torus`: modulo a prime `p` the point is isogenous to one that a small rational torus fixes. It
   gives a Cartan subalgebra of `M` at all `l ≠ p` at once, so that these primes can be compared.
3. `Parabolic.PreservedParabolic`: if `N` were large, the Galois orbit of a grading would lie in a
   parabolic subalgebra modulo a large number `W`, as on `X₀(W)`.
4. `Parabolic.ModulusBound`: a count of Hecke translates (`Translates`) rules this out.

This file states the standing assumptions (`HasCrudeDenominator`). They include that `log N` is
small. This costs nothing: call *small* what is polynomial in `X = max (degree, height, log N)`. The
folder then gives `N ≤ X ^ c`, and `log N` is `O(N ^ ε)`, so it drops out (`Denominator.Main`). In
the whole folder `D` is a Lie algebra `𝔤` on `ℤⁿ` with its hermitian symmetric domain in `𝔤_ℝ`, `T`
a tower of models of the congruence quotients, `y` a point over a number field `k`, and `𝔲 = U_ℂ`.

## Glossary

* *denominator* of a rational subspace `V` (`D.den V`): the least positive integer that clears the
  matrix of the Killing-orthogonal projection onto `V`.
* *scales* (`GrowthScale`): `σ s` bounds the constants of the tower, `τ s` what depends on the
  point, and `τ.dim s = σ.dim s` exponents, with `τ s ^ τ.dim s ≤ τ (s + 1)`. In use `τ s` is
  `(X + σ.dim 0) ^ (σ.dim s) ^ s` (`σ.polySameDim X`), a polynomial in a bound `X` for the degree
  and height of `y`. The offsets `c` in `τ (s + c)` only count steps and are not sharp.
* `T.IsBoundedQuasiSplit σ τ s`: `𝔤` is quasi-split at all primes, `T` is canonical of deep level
  with constants at most `σ s`, and `τ.dim = σ.dim`.
* *small*: at most some `τ (s + c)`; *crude*: at most some `2 ^ τ (s + c)`, a term of the scale
  `τ.expSameDim`.
* `Z(V)` is the centraliser of `V` in `𝔤`, never a centre. `Z(mt)` is `D.stabilizer y`, the rational
  vectors that commute with `y` (`mem_stabilizer_iff`).
* *hull* (`IsHull`): a rational semisimple `E ⊇ U` with `Z(E) = Z(U)` and a condition on compact
  factors; *envelope* (`IsEnvelope`): a hull in which no inner automorphism but `1` fixes `U`.
* *grading*: an element `h` such that `ad h` is diagonalisable with integer eigenvalues, its
  *degrees*; the derivative of a cocharacter (`cocharacters`). The degrees `≥ 0` form a parabolic
  subalgebra. It is *short* if the degrees are among `-1, 0, 1` (a minuscule cocharacter).
* *place* (`PadicPlace`): an isomorphism `ℂ ≃ ℂ_l`, by which `l`-adic data are read in `𝔤_ℂ`.
* *Galois image* (`galoisImage`): the automorphisms `u` of `𝔤 ⊗ 𝔸_f` by which Galois acts on the
  level structures at `y`. At a place `v` they act by `v.actionAt u`, with logarithm
  `T.logAt v u`.
* *derived Galois algebra* (`derivedGaloisLieAlgebra`): the semisimple part of the Lie algebra of
  the `l`-adic Galois image, read in `𝔲`.
* *regular* (`IsRegularIn`): said of a semisimple element of that Lie algebra whose minimal
  polynomial has the largest degree, such as the logarithm of a suitable Frobenius element.
* `D.kerAd X` is the centraliser of `X`, `adLieSpan V (ℂ ∙ a)` the ideal of `V` through `a`, and
  `D.elementaryGroup V` the group of inner automorphisms of a semisimple `V`.
-/

open Matrix Submodule

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

variable (T y) in
/-- **Standing assumptions of the period bound.** The point `y` is defined over `k`, lies in a
Siegel set and has small degree and height. The denominator `N` of the projection onto `[mt, mt]`
is *crude*, that is, only known to be at most `2 ^ τ s`,
and the folder improves this to some `τ (s + c)`. The last two conditions are no restriction. Let
`P` be the larger of `N` and the denominator of `Z(mt)`. They hold for each scale that starts above
`log₂ P`, and a bound for `P` by a polynomial in `log₂ P` and `τ s` gives one in `τ s` alone
(`IsBoundedQuasiSplit.max_den_derivedMumfordTateAlgebra_den_stabilizer_le`). -/
structure HasCrudeDenominator (σ τ : GrowthScale) (s : ℕ) (k : IntermediateField ℚ ℂ) : Prop where
  /-- The constants of the tower are at most `σ s`, and `𝔤` is quasi-split at all primes. -/
  isBoundedQuasiSplit : T.IsBoundedQuasiSplit σ τ s
  /-- The point is defined over `k`, with degree and height at most `τ s`. -/
  degreeHeightLE : T.DegreeHeightLE k y (τ s)
  /-- The point lies in the Siegel set of the standard basis with the constant `τ s`. -/
  mem_siegelSet_one : y ∈ D.siegelSet 1 (τ s)
  /-- The projection onto the centraliser `Z(mt)` of `mt` has a denominator at most `2 ^ τ s`. -/
  den_stabilizer_le : D.den (D.stabilizer y) ≤ 2 ^ τ s
  /-- The projection onto `[mt, mt]` has a denominator at most `2 ^ τ s`. -/
  den_le : D.den (D.derivedMumfordTateAlgebra y) ≤ 2 ^ τ s

/-- As `y` lies in a Siegel set, a subalgebra of crude denominator that it normalises is spanned by
integer vectors of crude size: their entries are at most `2 ^ τ (s + 31)`. -/
theorem HasCrudeDenominator.spanSizeLE_of_den_le (h : T.HasCrudeDenominator y σ τ s k) {V}
    (hV : D.IsNormalisedSubalgebra V y) (den : D.den V ≤ 2 ^ τ s) :
    V.SpanSizeLE (τ.expSameDim (s + 31)) :=
  hV.spanSizeLE_of_mem_siegelSet_one h.isBoundedQuasiSplit.sizeLE_dim.dim_le
    (siegelSet_mono (mod_cast τ.le_two_pow_of_le (τ.mono s.le_succ)) h.mem_siegelSet_one)
    (den.trans (τ.expSameDim.mono s.le_succ))

/-- The assumptions persist at a later and larger term `τ' t` of any growth scale with the same
exponents. -/
theorem HasCrudeDenominator.of_le {τ' t} (h : T.HasCrudeDenominator y σ τ s k)
    (dim_eq : τ'.dim = τ.dim)
    (later : s ≤ t) (le : τ s ≤ τ' t) : T.HasCrudeDenominator y σ τ' t k :=
  ⟨{ h.isBoundedQuasiSplit.mono later with dim_eq := dim_eq.trans h.isBoundedQuasiSplit.dim_eq },
    h.degreeHeightLE.mono le, siegelSet_mono (mod_cast le) h.mem_siegelSet_one,
    h.den_stabilizer_le.trans (by gcongr), h.den_le.trans (by gcongr)⟩

/-- The assumptions persist at a later term of the same scale. -/
theorem HasCrudeDenominator.mono {t} (h : T.HasCrudeDenominator y σ τ s k) (le : s ≤ t) :
    T.HasCrudeDenominator y σ τ t k :=
  h.of_le rfl le (τ.mono le)

/-- On a bounded quasi-split tower (`IsSmall`) a point over a number field satisfies
`HasCrudeDenominator` for all large terms `σ t`, with `τ = σ`. This serves where sizes do not
matter. -/
theorem IsDefinedOver.eventually_hasCrudeDenominator (hy : T.IsDefinedOver k y)
    (hT : T.IsSmall σ s) : ∀ᶠ t in .atTop, T.HasCrudeDenominator y σ σ t k := by
  -- If `σ r` bounds the point and the lattice, the point lies in a Siegel set of level `r + 21`.
  obtain ⟨r, norm_le, size⟩ := ((σ.eventually_le ‖y‖).and (D.eventually_sizeLE σ)).exists
  have reduced : y ∈ D.siegelSet 1 (σ (r + 21)) :=
    domainNormLE_subset_siegelSet_one size.sizeIn ⟨hy.mem, norm_le⟩
  filter_upwards [hT.eventually_isBoundedQuasiSplit hy, Filter.eventually_ge_atTop (r + 21),
    σ.eventually_le (D.den (D.stabilizer y)),
    σ.eventually_le (D.den (D.derivedMumfordTateAlgebra y))]
    with t ⟨bounded, point⟩ le central derived
  exact ⟨bounded, point, siegelSet_mono (mod_cast σ.mono le) reduced,
    σ.le_two_pow_of_le (mod_cast central), σ.le_two_pow_of_le (mod_cast derived)⟩

end HermitianDatum.CongruenceTower


