import New.Period.IntegralModel.Frobenius.Rigidity

/-!
# A lift of Frobenius on the ordinary locus

This file sums up the results of the folder `Frobenius`, which are forms of known theorems under
stronger hypotheses. `T` is the tower of congruence covers of a Shimura variety, `v` a place over a
large prime `p` of good reduction that splits a CM base point and its data (`SplitPrime`), `μ` the
Hodge cocharacter, `Λ` the valuation ring of the field of definition at `v`, and `c` an affine chart
of the integral model of all levels prime to `p`. A point of `c` is a ring map `x` from its ring to
a `p`-adically complete, `p`-torsion free ring `A`; it is *ordinary* if a substitute for the Hasse
invariant (`IsFrobeniusStep.exists_isDenseAway`) is a unit there.
Beyond a splitting of the group and of `μ`, `SplitPrime` asks
for `ζ ∈ ℚ_p`, large characteristic, a bound on the Hilbert function over `ℚ(ζ)`, translates of
the base point that detect divisibility by `p`, and torus Hecke maps; and
`GoodReduction` asks that all translates of integral points be integral. Such primes are found only
for quasi-split data of deep level, where `ℤ_p` holds all small algebraic numbers
(`IsSmall.exists_splitPrime`).

* The levels prime to `p` are formally étale over affine space (`AffineChart.formallyEtale`).
* One Hecke map of type `μ(p)`, `frobeniusStep`, maps the ring of `c` to `ordinaryRing`, the
  analogue of the functions on the component of `X₀(p)` that carries the canonical subgroup. The
  file `Ordinary` shows that modulo each power of `p` this ring consists of the fractions
  `a / G ^ k`, with `a` in the ring of `c` and `G` the substitute
  (`IsFrobeniusStep.exists_isDenseAway`), and that the map is the `p`-th power modulo `p`
  (`IsFrobeniusStep.dvd_frobenius_sub_pow`). So a point `x` has at most one extension `y` to
  `ordinaryRing`. If it has one, then `x` is ordinary, and the image `Φ(y)`, like `E / C` on a
  modular curve, is `x ^ p` modulo `p`.
* At a point of the chart over a valuation ring, `Φ` is the action of each symmetry that is trivial
  away from `p` and leads to the parent (`IsExtremalNeighbour.exists_comp_eq`), such as a Frobenius
  element at the canonical lift of the generic ordinary point.

No group schemes or crystals are used: `Φ` is the branch of the Hecke correspondence at `p` whose
Jacobian determinant is most divisible by `p`. The number of branches bounds this divisibility
(`IntegralModel.Different`, `ExtremalNeighbour`). At the generic point modulo `p` one branch attains
the bound (`GenericPoint`), its differential vanishes modulo `p` (`MaximalDifferent`,
`Differential`), and it reduces to Frobenius (`HasseForm`, `Congruence`, `CanonicalLift`); it
extends over the ordinary locus (`Ordinary`, `Rigidity`). The files are named in reading order.
Only adjoint groups and such primes occur, and neither the model nor the substitute is compared with
Deligne's canonical model or the `μ`-ordinary Hasse invariant. Used in `Display` and `Crystalline`.

Reference: Madapusi, Youcis, On canonicity for integral models of Shimura varieties with
hyperspecial level, 2026, Thm 7.4.5(3), Lemma 7.4.10, Thm 7.4.21, Rem 7.4.7, Rem 7.4.13; modular
curves: Katz, p-adic properties of modular schemes and modular forms, 1973, Thm 3.1 (Lubin), r = 1;
étale tower: Klevdal, Patrikis, Compatibility of canonical l-adic local systems on adjoint Shimura
varieties, 2023, Thm 1.3.
-/

noncomputable section

namespace HermitianDatum.CongruenceTower.SplitPrime

open MvPolynomial

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
    [Fact p.Prime]
  {v : PadicPlace p} [T.GoodReduction v] (e : T.SplitPrime v) {Ω : Type} [Field Ω]
  {O : ValuationSubring Ω} {ξ : T.Point Ω}
  {β : T.Symmetry} {c : T.AffineChart v (T.inertiaGroup p)}

/-- A chosen symmetry of the tower (a Hecke map times an automorphism over the lowest level) that
lifts Frobenius on the ordinary locus (`IsFrobeniusStep`). Its components away from `p` are trivial,
and its component at `p` lies in the double coset of `μ(p)` under `G(ℤ_p)`.
It imitates the map `(E, C) ↦ E / C` of modular curves. -/
def frobeniusStep : T.Symmetry := e.exists_isFrobeniusStep.choose

/-- The chosen symmetry lifts Frobenius on the functions of all levels prime to `p`. -/
theorem isFrobeniusStep : e.IsFrobeniusStep e.frobeniusStep (T.inertiaGroup p) :=
  e.exists_isFrobeniusStep.choose_spec

/-- The `q`-adic component of the chosen symmetry is `1` for every prime `q ≠ p`. -/
theorem away_frobeniusStep : e.frobeniusStep.away p = 1 :=
  have ⟨_, lift⟩ := e.isFrobeniusStep.exists_isCanonicalLift
  lift.away_eq_one

local notation "𝓑" => ordinaryRing e (frobeniusStep e) c
local notation "ι" => toOrdinaryRing e (frobeniusStep e) c

local notation "Φ" => IsFrobeniusStep.frobenius c (isFrobeniusStep e)

variable {e} in
/-- **A symmetry that leads to the parent agrees with `frobeniusStep` on the chart.** Let `ξ` be a
point of the tower over a field `Ω` with the valuation ring `O`, integral over `v`
(`IsIntegralOver`, part of `parent`), and `o` the base vertex, the coset
of `1` modulo `G(ℤ_p)`. Let `β` be trivial away from `p`, and `β o` a *parent* of `o` at `ξ`: a
Hecke neighbour of type `μ(p)` with the Jacobian of a lift of Frobenius (`IsExtremalNeighbour`; it
imitates the quotient by the canonical subgroup). Let `x`, from the ring of a chart to `O`, give the
values of the functions at `ξ` (`IsAbove`). Then `x` extends to a point `y` of `ordinaryRing` whose
image `y ∘ Φ` under the lift of Frobenius `frobeniusStep` gives the values at the translate
`ξ β`. -/
theorem IsExtremalNeighbour.exists_comp_eq
    (parent : e.IsExtremalNeighbour O ξ (β • e.baseVertex) e.baseVertex) (away : β.away p = 1)
    {x : c.ring →+* O} (values : ξ.IsAbove x) :
    ∃ y : 𝓑 →+* O, y.comp ι = x ∧ (ξ.translate β).IsAbove (y.comp Φ) := by
  -- The image lies under `ξ κ φ`, for the step `φ`. The quotient `δ` of `β` by `κ φ` fixes `o` and
  -- is trivial away from `p`. So it lies in the inertia group, which fixes the ring of the chart.
  let φ := e.frobeniusStep
  obtain ⟨κ, hκ : κ ∈ T.inertiaGroup p, vertex : (κ * φ) • e.baseVertex = β • e.baseVertex, y,
      eq : y.comp ι = x, above : (ξ.translate (κ * φ)).IsAbove (y.comp Φ)⟩ :=
    e.isFrobeniusStep.exists_extension_of_isExtremalNeighbour values parent
  let δ := (κ * φ)⁻¹ * β
  have fixes : δ • e.baseVertex = e.baseVertex := by rw [mul_smul, ← vertex, inv_smul_smul]
  have inertia : δ ∈ T.inertiaGroup p := mem_inertiaGroup_of_mem_integralGroup
    (e.smul_baseVertex_eq_iff_mem_integralGroup.1 fixes)
    (by simp [δ, φ, hκ.2, away, e.away_frobeniusStep])
  have translate_eq : ξ.translate β = (ξ.translate (κ * φ)).translate δ := by
    rw [← Point.translate_mul, mul_inv_cancel_left]
  rw [translate_eq]
  exact ⟨y, eq, c.isAbove_translate above inertia⟩

end HermitianDatum.CongruenceTower.SplitPrime
