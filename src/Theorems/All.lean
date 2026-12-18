import Theorems.Abc
import Theorems.AbcNumberField
import Theorems.AbcManyTerms
import Theorems.Fermat
import Theorems.PerfectPowers
import Theorems.PrimeFactors
import Theorems.FourTerm
import Theorems.SumProduct
import Theorems.Szpiro
import Theorems.Riemann
import Theorems.Artin
import Theorems.NumberFields
import Theorems.Roth
import Theorems.Thue
import Theorems.Subspace
import Theorems.Skolem
import Theorems.Positivity
import Theorems.PolynomialMaps
import Theorems.Mordell
import Theorems.SharpMordell
import Theorems.Siegel
import Theorems.Shafarevich
import Theorems.BogomolovMiyaokaYau
import Theorems.Vojta
import Theorems.BombieriLang
import Theorems.UniformBombieriLang
import Theorems.LangVojta
import Theorems.ShafarevichVarieties
import Theorems.Faltings
import Theorems.GroupsWithLogForms
import Theorems.Torsion
import Theorems.SerreUniformity
import Theorems.FaltingsHeight
import Theorems.LangSilverman
import Theorems.ZilberPink
import Theorems.Sanity
import Theorems.Examples

/-!
# The theorems

This file imports all theorems, in a suggested reading order. Each file treats one topic. It states
the standard form of a theorem or conjecture first, if there is one, and then stronger forms:
`_explicit` writes out a constant, `_effective` gives a computable bound, mostly for the heights in
a finiteness theorem, and `_uniform` gives one bound for a whole class of objects at once. The
statements use only Mathlib and the notions in `Definitions`. Where only a weaker form of a
conjecture is proved, the docstring says what is not claimed. Longer derivations are in
`Theorems/Bridge`. `Theorems.Sanity` tests the definitions, and `Theorems.Examples` shows
some uses.
-/
