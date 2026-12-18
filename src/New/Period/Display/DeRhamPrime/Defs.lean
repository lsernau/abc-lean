import Lib.Automorphic.Jet.Graded
import Lib.Chevalley.Hodge.DirectFactor
import Lib.Chevalley.Hodge.Faithful
import Lib.Chevalley.Building.PadicGroup
import Lib.Hermitian.Adele.Away
import Lib.Hermitian.SymmetricSpace.HodgeFrame
import New.Period.IntegralModel.PrimeToPHecke
import New.Period.TransfersVanishing
import Lib.Chevalley.Torus.TorusLattice
import Lib.Padic.Display.Basic
import Lib.Padic.Place.Split

/-!
# De Rham primes

The folder `Display` does for a Shimura variety modulo `p`, with no moduli interpretation, what
Dieudonné theory does for abelian varieties. A *display* is the matrix of Frobenius on the crystal
of a point modulo `p`, in a basis adapted to the Hodge filtration: `u μ(p)` with `u` integral and
invertible and `μ` the Hodge cocharacter (`MinusculeChevalleyLattice.IsDisplay`). For an elliptic
curve it is `u diag(1, p)`, acting on `𝔰𝔩₂` by conjugation; `u = 1` is ordinary, and the swap of the
two basis vectors is supersingular. The folder has two main results: a point of small degree and
height reduces to a point over `𝔽_p` at suitable places (`Display.HasReductionAt`, which defines
`HasReductionAt`), and between lifts of isogenous points, zeros of a form at Hecke translates of one
make it `p`-adically small at the other (`Transfer`). The line
of argument: a lift of Frobenius by a Hecke map (`IntegralModel`) acts on the de Rham bundle and
gives each point modulo `p` an isocrystal; by the crystalline comparison its lattices come from
isogenous points; and an isogeny lifts over a ball of Hodge filtrations, which gives a `p`-adic
Schwarz lemma. Read this file, `DeRhamBundle`, `Link` (*framed points*, with a basis of the fibre,
and their Hecke translates), `FrobeniusStructure`, `Inner`, `HodgePart`, `Points` (isogenies modulo
`p`), `Line`, `Spreading`, `CanonicalSubgroup`, `FrobeniusIsogeny`; after the folder `Crystalline`,
`Display.IsogenyClass` and `Transfer`; then `Basis`, `SplitPoint` and `Existence` in `DeRhamPrime`;
and, after `ToralLift.SelfIsogeny`, `Display.HasReductionAt`.

This file defines the primes at which the theory is carried out. Here `D`
is a Lie algebra `𝔤` on `ℤⁿ` with a base point of its hermitian symmetric domain `X`, `T` is the
tower of congruence covers of a quotient of `X`, with projective coordinates `θ` on the lowest
model, and `v` is a `p`-adic place of `ℂ`. Let `𝔤'`, of dimension `m`, be the sum of the noncompact
factors of `𝔤_ℂ`. The *de Rham bundle* is the flat bundle with fibre `𝔤'`, the adjoint analogue of
the de Rham cohomology of a family of abelian varieties. It is described by *jets*, the gradients
of the affine coordinates and some of their derivatives, and by their *products* `B(v, v')`,
`B(v, [v', v''])` and `B(∂_k v, v')`, which are functions on the variety.

A *de Rham prime* (`DeRhamPrime`) is a large prime of good reduction at which `𝔤` and `𝔤'` split
over `ℤ_p`, some jets are an integral basis of the bundle near each interior point of the special
fibre (`JetChart`), and the fibre at the base point is defined and split over `ℤ_p`
(`IsSplitAt`). `DeRhamPrime.Existence` constructs such primes, and `Display.DeRhamBundle` builds the
bundle on a chart from them. The conditions are known.

Reference: the hypotheses match Bakker, Shankar, Tsimerman, Finiteness of function field-valued
points on exceptional Shimura varieties, 2025 (arXiv 2511.18206), Conditions 4.1.
-/

open Matrix

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p}

variable (T v) in
/-- An affine chart of the integral model of all levels prime to `p`, with jets that are a basis of
the integral de Rham bundle on it: their Killing products are regular functions on the chart, and
their Gram determinant is the equation of its complement. The jets are numbered like the basis of
`H`, by their order. It imitates an open part of a modular curve on which `ω` and `∇ω` are a basis
of de Rham cohomology. -/
structure JetChart [T.GoodReduction v] (H : MinusculeChevalleyLattice m D.dim) extends
    T.AffineChart v (T.inertiaGroup p) where
  /-- The indices of the jets that form the basis. -/
  β : Fin m → JetIndex (Fin D.dim)
  isGradedByOrder : H.IsGradedByOrder β
  /-- The products of the jets `v_a` of the basis, as polynomials over `Λ` in the `θ / θ (J 0)`:
  `B(v_a, v_b)` at `inl none`, `B(v_a, [v_k, v_b])` at `inl (some k)` and `B(∂_i v_a, v_b)` at
  `inr i`. -/
  products : Option (Fin m) ⊕ Fin D.dim → Matrix (Fin m) (Fin m) (J.chartRing v)
  /-- These functions are the products of the jets on the domain. -/
  val_products : ∀ o a b, FunctionField.val (products o a b).1 =
    D.fixedChart.productMatrix (D.affineCoord (T.baseModel.θ · ∘ J)) β o a b
  /-- The chart is the set where the Gram determinant of the basis does not vanish. -/
  δ_eq : δ = (products (.inl none)).det

/-- A chart is determined by finitely many choices: its coordinates and its jets. These give the
products, and so the Gram determinant, which is the equation of the complement of the chart. -/
theorem JetChart.injective [T.GoodReduction v] {H : MinusculeChevalleyLattice m D.dim} :
    Function.Injective fun c : T.JetChart v H ↦ (⇑c.J, c.β) := by
  rintro ⟨⟨J, δ, _, _⟩, β, _, f, eq, gram⟩ ⟨⟨J', δ', _, _⟩, β', _, f', eq', gram'⟩ same
  obtain ⟨coords, rfl : β = β'⟩ := Prod.mk.inj same
  obtain rfl : J = J' := Model.WronskianChart.ext coords
  -- The products are determined by their values on the domain.
  obtain rfl : f = f' := by
    ext o a b : 2
    exact Subtype.ext (FunctionField.val.injective ((eq o a b).trans (eq' o a b).symm))
  obtain rfl : δ = δ' := gram.trans gram'.symm
  rfl

/-- There are finitely many charts. -/
instance [T.GoodReduction v] {H : MinusculeChevalleyLattice m D.dim} : Finite (T.JetChart v H) :=
  .of_injective _ JetChart.injective

section

variable [T.GoodReduction v] {H : MinusculeChevalleyLattice m D.dim} (c : T.JetChart v H)

/-- The Killing products of the jets of the basis (`products`, indexed by `o` as there), as members
of the ring of the chart, which has all levels prime to `p`. -/
def JetChart.killingProducts (o : Option (Fin m) ⊕ Fin D.dim) : Matrix (Fin m) (Fin m) c.ring :=
  (c.products o).map c.ofChartRing

/-- The Gram matrix of the basis of jets for the Killing form. -/
abbrev JetChart.gram : Matrix (Fin m) (Fin m) c.ring := c.killingProducts (.inl none)

/-- The structure constants of `𝔤'` in the basis that is dual to the jets for the Killing form, as
functions on the chart. -/
def JetChart.table : StructureConstants m c.ring :=
  fun k ↦ (∑ l, c.gram⁻¹ l k • c.killingProducts (.inl l)) * c.gram⁻¹

variable (T v H) in
/-- The point `y` of the domain is *split* at `v`: all ratios of its coordinates lie in `ℤ_p`, and
the fibre of the de Rham bundle at `y`, with the lattice that the jets span and its Hodge
filtration, comes from
the split Lie algebra `H ⊗ ℤ_p`. It imitates a CM point at a prime that splits completely in its
field of definition; such points reduce to points over `𝔽_p`. -/
structure IsSplitAt (y : D.domain) : Prop where
  /-- All ratios `θ_i / θ_j` of the coordinates of `y` lie in `ℤ_p`. -/
  hasRatiosIn : HasRatiosIn v.padicInt (T.baseModel.θ y)
  /-- On each chart `c` that has values `x` at `y`, some invertible matrix over `ℤ_p` that respects
  the Hodge filtration is an isomorphism of Lie algebras from the fibre to `H ⊗ ℂ`. -/
  exists_smul_table_eq : ∀ (c : T.JetChart v H) {x : c.ring →+* ℂ},
    (Point.ofCone (y, 1)).IsAbove x →
    ∃ Q ∈ H.triangularMod H.μ (⊥ : Ideal ℤ_[p]),
      Q.map (v.ofPadic.comp PadicInt.Coe.ringHom) • c.table.map x = H.table ℂ

end

variable (T v) in
/-- A **de Rham prime**: a large prime of good reduction at which `𝔤 ⊗ ℤ_p` is split
(`SplitPrime`) and the de Rham bundle, of rank `m`, extends to the integral model with a split
fibre. It is the standing hypothesis for displays and isogenies modulo `p`. It imitates a large
prime that splits completely in the field of definition of a CM point. -/
structure DeRhamPrime [T.GoodReduction v] (m : ℕ) extends T.SplitPrime v where
  /-- The split form of `𝔤'` over `ℤ`, with its Hodge cocharacter. -/
  hodge : MinusculeChevalleyLattice m D.dim
  /-- It has no compact factors: only zero commutes with all vectors of nonzero degree. -/
  noncompact : hodge.compactPart ℂ hodge.μ = ⊥
  /-- The projection of the split form of `𝔤` onto it, over `ℤ_p`. -/
  proj : Matrix (Fin m) (Fin n) ℤ_[p]
  /-- Its inclusion in the split form of `𝔤`, over `ℤ_p`. -/
  incl : Matrix (Fin n) (Fin m) ℤ_[p]
  /-- These make it a direct factor of the split form of `𝔤`, with the same grading. -/
  isHodgeProjection :
    toMinusculeChevalleyLattice.IsHodgeProjection hodge
      (toMinusculeChevalleyLattice.coweight ℤ_[p] μ) proj incl
  /-- For each point `y` of the domain, some isomorphism from `𝔤'` to `hodge ⊗ ℂ` takes the Hodge
  cocharacter of `y` to `μ`. -/
  exists_hodgeFrame :
    ∀ y : D.domain, ∃ E S, D.IsHodgeProjection hodge (hodgeCocharacter y.1) E S
  /-- Every point over `v` that reduces off the boundary lies above an integral point of a chart
  with a basis of jets. -/
  exists_isAbove : ∀ ⦃Ω : Type⦄ [Field Ω] ⦃O : ValuationSubring Ω⦄ ⦃η : T.Point Ω⦄,
    η.IsIntegralOver v O → ∃ (c : T.JetChart v hodge) (x : c.ring →+* O), η.IsAbove x
  /-- The base point is split at `v`. -/
  isSplitAt : T.IsSplitAt v hodge D.basePoint
  /-- The prime is so large that exponentials and the Killing form of `hodge` have no denominators
  at `p`. -/
  characteristicBound_lt : hodge.characteristicBound < p
  /-- The prime is large against the dimension of `𝔤` and the weight of the coordinates, so that
  the constant in `Display.Transfer` is a power of `p`. -/
  weight_lt : 4 * n ^ 2 * T.weight < p

namespace DeRhamPrime

variable [T.GoodReduction v] (e : T.DeRhamPrime v m)

/-- The positive integers up to the characteristic bound of the split form are units of `ℤ_p`. -/
theorem isLargeCharacteristic_hodge : e.hodge.IsLargeCharacteristic ℤ_[p] :=
  ChevalleyLattice.isLargeCharacteristic_of_lt _ e.characteristicBound_lt

/-- The positive integers up to the characteristic bound of the split form are units of the Witt
vectors of the residue field of `v`. -/
theorem isLargeCharacteristic_witt : e.hodge.IsLargeCharacteristic v.Witt :=
  ChevalleyLattice.isLargeCharacteristic_of_lt _ e.characteristicBound_lt

/-- The split form of `𝔤'` has no compact factors. -/
theorem compactPart_hodge : e.hodge.compactPart ℚ_[p] e.hodge.μ = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx ↦ by
    simpa [e.noncompact, funext_iff] using ChevalleyLattice.comp_mem_compactPart v.ofPadic hx

include e in
/-- A de Rham prime is greater than `15`, as the characteristic bound is at least `16`. So the
ideals that occur, such as `(√p)`, have nilpotent divided powers, and displays in the identity
component have period frames, also for filtrations near the Hodge filtration
(`IsDisplay.exists_isPeriodFrame`). -/
theorem lt_prime : 15 < p := by
  grind [e.characteristicBound_lt, ChevalleyLattice.characteristicBound]

include e in
/-- A de Rham prime is odd. -/
theorem ne_two : p ≠ 2 := by grind [e.lt_prime]

end DeRhamPrime

end HermitianDatum.CongruenceTower
