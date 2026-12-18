# abc, Riemann, Vojta and related theorems, in Lean 4

Research artifact. Not maintained and not accepting contributions.

The proof is by Alpöge et al., with Claude. The simplification is by Luke Sernau, with Claude.
The Lean text and its comments were written by Claude (AI).

This is a shorter, readable rewriting of the Lean proofs in the release of Alpöge et al. (<https://math.mit.edu/~drew/alpoge-anon-claude/>). It states the results in standard form and proves them in one tree on Mathlib, from the axioms `propext`, `Classical.choice` and `Quot.sound` only. The theorems, the idea and the chain of steps are the release's.

## Theorems
Each file gives the standard form first, where there is one, in Mathlib's terms wherever Mathlib has them, and then the stronger forms. [Statements.lean](Statements.lean) lists them without proofs, except the by-products and examples.

| | |
|---|---|
| **Zeta and L-functions** | |
| [Riemann](src/Theorems/Riemann.lean) | the Riemann hypothesis (Mathlib's `RiemannHypothesis`), and for Dirichlet L-functions and Dedekind zeta functions |
| [Artin](src/Theorems/Artin.lean) | the conjectures of Artin, Dedekind and Brauer; the Riemann hypothesis for Artin L-functions |
| **abc and its consequences** | |
| [Abc](src/Theorems/Abc.lean) | the abc conjecture, with an explicit constant |
| [AbcNumberField](src/Theorems/AbcNumberField.lean) | abc over number fields of bounded degree, explicit; weaker forms in all degrees; the unit equation |
| [AbcManyTerms](src/Theorems/AbcManyTerms.lean) | an abc inequality for many terms |
| [Szpiro](src/Theorems/Szpiro.lean) | Szpiro's conjecture over ℚ and number fields; Frey's height conjecture over ℚ |
| [Fermat](src/Theorems/Fermat.lean) | Fermat–Catalan; Fermat's last theorem for large exponents; finitely many counterexamples to Beal |
| [PerfectPowers](src/Theorems/PerfectPowers.lean) | Pillai's conjecture, the weak Hall conjecture |
| [PrimeFactors](src/Theorems/PrimeFactors.lean) | Erdős–Woods; infinitely many non-Wieferich primes; finitely many solutions of Brocard's problem |
| [FourTerm](src/Theorems/FourTerm.lean) | rational points on diagonal surfaces of degree 7 or at least 9 |
| **Diophantine approximation** | |
| [Roth](src/Theorems/Roth.lean) | the theorems of Roth and Ridout, with explicit thresholds |
| [Subspace](src/Theorems/Subspace.lean) | the subspace theorem of Schmidt and Schlickewei, with explicit bounds |
| [Thue](src/Theorems/Thue.lean) | Thue's theorem |
| **Rational points on curves** | |
| [Mordell](src/Theorems/Mordell.lean) | Mordell's conjecture, effective and uniform |
| [Siegel](src/Theorems/Siegel.lean) | Siegel's theorem for plane curves, effective |
| [Shafarevich](src/Theorems/Shafarevich.lean) | Shafarevich's conjecture for curves, effective |
| [SharpMordell](src/Theorems/SharpMordell.lean) | Vojta's 1 + ε height inequality on curves in bounded degree, uniform in the curve |
| [BogomolovMiyaokaYau](src/Theorems/BogomolovMiyaokaYau.lean) | inequalities of arithmetic Bogomolov–Miyaoka–Yau type; Szpiro in higher genus |
| **Rational points on varieties** | |
| [Vojta](src/Theorems/Vojta.lean) | Vojta's conjecture for points of bounded degree, also truncated and explicit |
| [BombieriLang](src/Theorems/BombieriLang.lean) | the Bombieri–Lang conjecture, weak and strong, with height bounds |
| [UniformBombieriLang](src/Theorems/UniformBombieriLang.lean) | uniform Bombieri–Lang |
| [LangVojta](src/Theorems/LangVojta.lean) | the Lang–Vojta conjecture; hyperbolic implies general type; Lang's conjecture on points of hyperbolic varieties |
| [ShafarevichVarieties](src/Theorems/ShafarevichVarieties.lean) | Shafarevich for hypersurfaces and for embedded varieties of general type |
| **Abelian and Shimura varieties** | |
| [Faltings](src/Theorems/Faltings.lean) | Faltings' theorem on subvarieties of abelian varieties, effective; Mordell–Lang for finitely generated groups of algebraic points |
| [GroupsWithLogForms](src/Theorems/GroupsWithLogForms.lean) | height bounds of Faltings–Vojta type on groups with logarithmic forms |
| [FaltingsHeight](src/Theorems/FaltingsHeight.lean) | the height conjecture, for the stable height and the radical of the conductor |
| [Torsion](src/Theorems/Torsion.lean) | the torsion conjecture, with an explicit bound |
| [SerreUniformity](src/Theorems/SerreUniformity.lean) | Serre's uniformity question, for large primes |
| [LangSilverman](src/Theorems/LangSilverman.lean) | the Lang–Silverman conjecture; the height gap |
| [ZilberPink](src/Theorems/ZilberPink.lean) | Zilber–Pink and André–Oort for pure and mixed Shimura varieties, effective and with heights |
| **Applications** | |
| [NumberFields](src/Theorems/NumberFields.lean) | torsion in class groups, counts of number fields, Malle's upper bound over ℚ |
| [SumProduct](src/Theorems/SumProduct.lean) | the Erdős–Szemerédi conjecture |
| [PolynomialMaps](src/Theorems/PolynomialMaps.lean) | the Fueter–Pólya conjecture; an injective polynomial on ℚ × ℚ |
| [Skolem](src/Theorems/Skolem.lean) | decidability of Skolem's problem; Skolem–Mahler–Lech, explicit (integer recurrences) |
| [Positivity](src/Theorems/Positivity.lean) | decidability of positivity for simple recurrences and some others |
| **By-products** | |
| [MumfordTate](src/New/Extras/MumfordTate.lean) | part of Mumford–Tate outside abelian type |
| [ArithmeticQuotients](src/New/Extras/ArithmeticQuotients.lean) | models of arithmetic quotients, in weak forms |
| **Tests and examples** | |
| [Sanity](src/Theorems/Sanity.lean) | tests of the definitions |
| [Examples](src/Theorems/Examples.lean) | short uses of the theorems |

## Check it
Install [elan](https://github.com/leanprover/elan); the project pins Lean v4.36.0 and Mathlib.
```
lake exe cache get     # Mathlib
lake build             # about an hour on 12 cores, 16 GB of memory, 25 GB of disk
```
`lake build` includes `Check.lean`, which fails unless each theorem has its stated type and uses only the three axioms (for the by-products, whose statements use definitions from the proof, it checks the axioms alone). `lake comparator --paranoid` checks the theorems, not the by-products, from outside, with further checkers (Linux with `bwrap`, about 3 hours). One theorem alone takes under 2 CPU hours: `lake build Theorems.Abc` or `lake build Theorems.Riemann`.

The only `sorry`s are in `Challenge.lean`, which lists the theorems without proofs for `lake comparator`; nothing imports it.

## Use it
In `lakefile.toml`, with the same `lean-toolchain`:
```toml
[[require]]
name = "Arithmetic"
git = "https://github.com/lsernau/abc-lean"
rev = "main"
```
Then import the one file you need; only its imports are built.
```lean
import Theorems.Riemann
example : RiemannHypothesis := Theorems.riemannHypothesis
#print axioms Theorems.riemannHypothesis
```

## Layout
| | |
|---|---|
| [src/Theorems](src/Theorems) | the theorems; `Bridge` holds the longer derivations |
| [src/Definitions](src/Definitions) | the notions that the statements need and Mathlib lacks; imports only Mathlib |
| [src/New](src/New) | the argument |
| [src/Lib](src/Lib) | general results, nearly all known or routine, that Mathlib lacks |

## Overview
Over function fields, abc, Roth and, for curves, Vojta start from derivatives and the product formula. Here Witt coordinates at one large prime act as derivatives, and a height like Arakelov's on a space of filtrations that read p-adic digits supplies the product formula. For Riemann the same height bounds sums over primes, by an inequality like Castelnuovo–Severi's in Weil's proof for curves. The space is not constructed explicitly: it exists by a diagonal argument on planar tensor networks, duality and ultralimits.

The comments refer to these steps. The head of each file below explains its step.

| step | | file |
|---|---|---|
| | Basics | [Foundations/RankModule/Premodule](src/New/Foundations/RankModule/Premodule.lean) |
| 1 | Seed | [Seed/Main](src/New/Seed/Main.lean) |
| 2 | Geodesic functional | [Model/Geodesic/Main](src/New/Model/Geodesic/Main.lean) |
| 3 | Gaussian model | [Model/Gaussian/Main](src/New/Model/Gaussian/Main.lean) |
| 4 | Adelic model | [Model/Adelic/Main](src/New/Model/Adelic/Main.lean) |
| 5 | Digits | [ModP/SpectralMeasure/Main](src/New/ModP/SpectralMeasure/Main.lean) |
| 6(a) | Lift | [Lift/FullNorm/Main](src/New/Lift/FullNorm/Main.lean) |
| 6(b) | Fraction height bound | [WittVanishing/FractionHeight/Basic](src/New/WittVanishing/FractionHeight/Basic.lean) |
| 7 | Castelnuovo–Severi for primes | [Zeta/CastelnuovoSeveri](src/New/Zeta/CastelnuovoSeveri.lean) |
| 8 | Witt vanishing theorem | [WittVanishing/Main](src/New/WittVanishing/Main.lean) |
| 9 | Short tangent theorem | [Vojta/TangentVectors/Main](src/New/Vojta/TangentVectors/Main.lean) |
| 10 | Short basis theorem | [Vojta/ShortBasis/Main](src/New/Vojta/ShortBasis/Main.lean) |
| 11 | Arithmetic derivations | [Vojta/Derivations/Main](src/New/Vojta/Derivations/Main.lean) |
| 12 | Log Jacobian bound | [Vojta/Inequality/LogJacobianBound](src/New/Vojta/Inequality/LogJacobianBound.lean) |
| 13 | Log tensor bound, general type bound | [GeneralType/BigPairs/LogTensorBound](src/New/GeneralType/BigPairs/LogTensorBound.lean), [GeneralType/BigPairs/Main](src/New/GeneralType/BigPairs/Main.lean) |
| 14 | Theta bound | [Abelian/ThetaBound/Main](src/New/Abelian/ThetaBound/Main.lean), [Abelian/ThetaBound/Szpiro](src/New/Abelian/ThetaBound/Szpiro.lean) |
| 15 | Dichotomy | [Shimura/GaloisOrbit/Families/Main](src/New/Shimura/GaloisOrbit/Families/Main.lean) |
| 16 | Large orbits | [Period/Main](src/New/Period/Main.lean) |
| | Tool: hyperbolic implies big | [GeneralType/Hyperbolic/Theorem](src/New/GeneralType/Hyperbolic/Theorem.lean) |

Riemann follows from steps 1–5, 6(a) and 7, in [Zeta/RiemannHypothesis/Main](src/New/Zeta/RiemannHypothesis/Main.lean); abc over ℚ from steps 1–6 and 8, in [Vojta/Abc/SlopeOne](src/New/Vojta/Abc/SlopeOne.lean).

## Limits
The checks show that Lean accepts proofs of the stated theorems. The objects in `src/Definitions` are defined by hand (Shimura varieties, Faltings height, general type), and agreement with the textbook definitions is not proved. The statements are not those of the release word for word: repetitions, weaker constants and side clauses are left out. Comments and citations are not checked by Lean, and no person has read the proof in full. No priority is claimed for any step.

## License
Copyright 2026 Anthropic PBC. Licensed under the Apache License 2.0, except where noted. See [LICENSE](LICENSE), [NOTICE](NOTICE) and [ATTRIBUTION.md](ATTRIBUTION.md).
