import New.Period.Defs
import Lib.Hermitian.IntegralModel.Order

/-!
# The transfer of vanishing across an isogeny

This file defines the one property of an isogeny modulo `p` that the interpolation determinant
behind the period bound (the folder `Translates`) uses. A point `y` of a Shimura variety is compared
with a point `x`, fixed by a rational torus, whose reduction is isogenous to that of `y` (the folder
`ToralLift` finds it). The property (`TransfersVanishing`) is a Schwarz lemma: a `p`-integral
modular form that vanishes to high order at certain Hecke images of `x` is divisible by a high power
of `p` at `y`.
`PointModP.IsIsogenous.transfersVanishing`, in `Display.Transfer`, proves it for lifts of isogenous
points at a large split prime of good reduction.

Example. Let `E → E'` be an isogeny of degree `p ^ j` of ordinary elliptic curves over `𝔽̄_p`, `y` a
lift of `E` to the Witt vectors and `x` the canonical lift of `E'`. The canonical lift of `E` is a
Hecke image of `x` of denominator `p ^ j` and is congruent to `y` modulo `p`. So an integral
function of level prime to `p` with a zero of order `m` there is divisible by `p ^ m` at `y`.

Here `D` is a datum and `T` a tower of models of its congruence quotients (`New.Period.Defs`), and
`v` is a place of `ℂ` over `p`. The group `T.K` of integral automorphisms of `𝔤 ⊗ 𝔸_f` that are `1`
modulo the level `T.M` contains the *markings*, by which Galois acts on level structures.

## Glossary

* *component away from `p`* (`FiniteAdele.away`): an adelic matrix with its `p`-component replaced
  by `1`. It records the action on level structures prime to `p`.
* *lowest level*: the elements of `T.K`.
* *symmetry* (`CongruenceTower.Symmetry`): an automorphism of the ring of modular forms of all
  levels, with an adelic matrix. It is a Hecke map times a *deck map*, one that fixes the
  coordinates and the field of definition of the lowest model but may move other algebraic numbers.
* *neighbour* of `x`: its image under a symmetry of bounded denominator that equals, away from `p`,
  the automorphism `w` by which the isogeny matches level structures. It is a complex point, not a
  vertex of a building.
* The words of the folder `ToralLift` are explained where they are defined: *point over `𝔽_p`*
  (`PrimeFieldPoint`), *self-isogeny* (`IsSelfIsogeny`), *rational lift* (`RationalLift`) and *toral
  lift* (`ToralLift`).
-/

open Matrix

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {p : ℕ} [Fact p.Prime]

namespace CongruenceTower

variable (T : D.CongruenceTower) [T.IsCanonical] (v : PadicPlace p)

/-- **Transfer of vanishing from `x` to `y`**, a Schwarz lemma across an isogeny modulo `p`. The
automorphism `w` of `𝔤 ⊗ 𝔸_f` stands for the action of the isogeny on level structures. The
*neighbours* of `x` are the `χ x`, for the symmetries `χ` whose adelic matrix `g` equals `w` away
from `p` and has `b g`, `b g⁻¹` integral. The condition: an integral form `F` of degree `i` and any
level that vanishes to order `b (i + a)` at all neighbours has `|F(y)| ≤ |p| ^ a |y| ^ i` at the
place `v` (`IsDivisibleAt`), with `|y|` the largest absolute value of a coordinate of `y`.

In the code `Point.ofCone (y, 1)` is evaluation of forms at `y`, and the function of `χ⁻¹ • F`
vanishing at `x` is `F` vanishing at `χ x`.

One point is not enough, because a form whose level is divisible by `p` is measured by the symmetric
functions of its conjugates under inertia at `v`, and inertia is trivial away from `p` but moves
`p`-power roots of unity. The order grows with `i` because translating a form of degree `i` by the
isogeny brings in a power of `p` proportional to `i` as denominator. One number `b` serves both as
the denominator and as the factor lost in the order, as only a bound for each matters. -/
def TransfersVanishing (b : ℕ) (w : GL (Fin n) FiniteAdele) (x y : D.domain) : Prop :=
  ∀ i a : ℕ, ∀ F ∈ T.allIntegralForms v, IsHomogeneous i F →
    (∀ χ : T.Symmetry, FiniteAdele.HasDenominator b χ.adelicMatrix →
      FiniteAdele.away p χ.adelicMatrix = FiniteAdele.away p w →
        formToHolomorphic (χ⁻¹ • F) ∈ D.vanishingIdeal x (b * (i + a))) →
    (Point.ofCone (y, 1)).IsDivisibleAt p v.ring a i F

namespace TransfersVanishing

open FiniteAdele

variable {T v} {b d : ℕ} {a : GL (Fin n) FiniteAdele} {x y : D.domain}
  (transfers : T.TransfersVanishing v b a x y)
include transfers

/-- If zeros transfer from `x` to `y`, then `x` has a neighbour. Otherwise the form `1` would vanish
at all neighbours, and so be divisible by `p` at `y`. -/
theorem exists_neighbour : ∃ χ : T.Symmetry, HasDenominator b χ.adelicMatrix ∧
    FiniteAdele.away p χ.adelicMatrix = FiniteAdele.away p a := by
  by_contra! none
  have divisible : (Point.ofCone (y, 1)).IsDivisibleAt p v.ring 1 0 (1 : T.formRing) :=
    transfers 0 1 1 (one_mem _) isHomogeneous_one fun χ den eq ↦ absurd eq (none χ den)
  exact v.valuation_natCast_lt_one.not_ge (by simpa [Point.IsDivisibleAt] using divisible)

/-- Let zeros transfer from `x` to `y` with the matrix `a` and the constant `b`. Let `a = ι β` away
from `p`, with `ι` a symmetry and `β` a Hecke map of denominator `d`. Then zeros transfer from `β x`
to `y` with the matrix of `ι` and, as the constant, any positive multiple `N` of `b d`. -/
theorem ratAct {ι : T.Symmetry} {β : D.rationalGroup} (hβ : D.IsHecke d β)
    (eq : FiniteAdele.away p (ι * .hecke T β).adelicMatrix = FiniteAdele.away p a) {N : ℕ}
    (dvd : b * d ∣ N) (pos : 0 < N) :
    T.TransfersVanishing v N ι.adelicMatrix ⟨β.1 • x.1, ratAct_mem_domain β.2 x.2⟩ y := by
  refine fun i k F integral hF vanishes ↦ transfers i k F integral hF fun χ den χ_eq ↦ ?_
  -- A neighbour `χ x` of `x` is the neighbour `χ' β x` of `β x`.
  let χ' := χ * .hecke T β⁻¹
  have χ'_eq : FiniteAdele.away p χ'.adelicMatrix = FiniteAdele.away p ι.adelicMatrix := by
    simp [χ', χ_eq, ← eq]
  have order : formToHolomorphic (χ'⁻¹ • F) ∈ D.vanishingIdeal _ (b * (i + k)) :=
    Ideal.pow_le_pow_right (by grw [Nat.le_of_dvd pos (dvd_of_mul_right_dvd dvd)])
      (vanishes χ' ((den.mul hβ.inv.hasDenominator).of_dvd dvd pos) χ'_eq)
  -- The order passes from `χ'⁻¹ F` at `β x` to `χ⁻¹ F = β⁻¹ χ'⁻¹ F` at `x`.
  have back : χ⁻¹ • F = β⁻¹ • χ'⁻¹ • F := by simp [χ', mul_smul, Symmetry.hecke_smul]
  rw [back, (hF.smul _).formToHolomorphic_inv_smul]
  exact (IsRealAut.slashHom_mem_vanishingIdeal β.2).2 order

end TransfersVanishing

end CongruenceTower

end HermitianDatum
