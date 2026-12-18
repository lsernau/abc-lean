import Lib.Hermitian.Slice.SpecialPoint
import Lib.Optimal.UniformBounds
import New.Period.Main
import New.Shimura.CanonicalTower.Theta
import New.Shimura.ZilberPink.OptimalPoints

/-!
# Zilber–Pink for pure Shimura varieties

This is the main file of the folder: it proves the
Zilber–Pink conjecture in the form that `V` has finitely many optimal subvarieties, with effective
bounds, for a quasi-projective model `P` of a connected pure Shimura variety `Γ \ X`, with `Γ`
congruent to `1` modulo `3`. A subvariety
`W ⊆ V` is *optimal* if every larger one in `V` has larger defect `dim ⟨W⟩ - dim W`, where `⟨W⟩` is
the special closure. The plan is that of Pila–Zannier. As in Habegger–Pila and Daw–Ren the question
is reduced to optimal points, here by linear sections. Those of complexity at most `T` number
`(log T) ^ O(1)` (`hasFewOptimalPoints`); but one of large complexity has many conjugates over the
field of `P` and `V`, all optimal (`Model.SizeLE.complexity_le` in `New.Period.Main`). There an
inequality of Szpiro type bounds the height of the point, unless an induction on its Mumford–Tate
algebra applies, and the Riemann hypothesis for number fields gives small primes with a prescribed
power of Frobenius, at which to reduce it (`Period.SplitPrimes.FrobeniusDensity`,
`Period.GaloisImage.Frobenius`).
The file has three main results, on the way to `Theorems.ZilberPink`. The first
compares the two bounds. It gives Pink's form of the conjecture with heights (`hasSmallHulls`), and
the other two follow from that form, on `P` and on its powers. Pink's form speaks of one point and
the numbers over which it is algebraic, not of `V`. So it applies again after `V` is cut down, and
on a high power of `P` the coefficients of `V` are too few to matter.
* `encard_isOptimal_le_of_finrank_le`: degree and field of definition of `V` bound the number,
  degrees and complexity of its optimal subvarieties, if Galois orbits are large over the base
  field, as they are over `ℚ` (`hasLargeGaloisOrbits`).
* `hasEquationsOfSize_of_isOptimal`: if `V` has small equations, so have its optimal subvarieties.
* `familySizeLE_isOptimal`, the last: for any complex coefficients the degree of `V` bounds number
  and degrees.

The data of `P` (Lie algebra, index of `Γ`, growth and equations of the coordinates) are at most
`σ s` (`Model.SizeLE`), a term of a growth scale `σ`. *Small* means at most `σ (s + c)` with `c`
absolute; margins such as `10 ^ 9` are crude. The scale *absorbs* `f` if `x ≤ σ r` gives
`f x ≤ σ.dim (r + 1) ≤ σ (r + 1)`; so `σ r = σ.dim r = ack 9 r` absorbs the Ackermann row `ack 8`.
The first result needs `σ` to absorb `ack 8`; the other two need `ack 11`, and also
equations and inequations of size `σ s` for the image of `P`.
Read `Counting` (the point count without o-minimality; plan and terms in `ControlledArea`),
`Geometry`, `OptimalPoints`, `New.Period`, then this file.

## Terms

* `IsCutOut K δ V`: `V` is the zero set of polynomials of degree at most `δ` with coefficients in
  `K`; `K = univ` allows all complex numbers.
* `FamilySizeLE g 𝒲 T`: the family `𝒲` has at most `g` members, each with equations of size `g`
  (`T = ∅`) or of degree `g` (`T = univ`).
* *size* `g` (`HasEquationsOfSize`): the equations have degree at most `g`, and their coefficients
  are roots of nonzero integer polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`.
* *hull* `⟨p⟩`: the special closure of a point, the least special subvariety through it.
* *complexity* of a special subvariety: the least denominator of the projection onto a subalgebra
  that defines it. That of a point (`complexity`) is the denominator for the normaliser of its
  Mumford–Tate algebra, which defines its hull.
* `specialGeometry`, `specialComplexity`: the special subvarieties with their hulls, and their
  complexity.
* `HasSmallHulls`: Pink's form with heights. `HasSparseGaps`: the consequence that cuts `V` down,
  explained at `hasSparseGaps`.
* `IsSquare`: what the argument on powers needs of `P × P`.
* `IsLocallyClosedOfSize`, `IsCutOutOfSize` (in `Equations`): given by integer polynomials of
  bounded degree and coefficients in the coordinates and one algebraic number.
-/

open Growth IntermediateField Matrix Set

namespace HermitianDatum.Model

variable {n : ℕ} {D : HermitianDatum n} (P : D.Model)

/-- The Segre product `P × P` has the properties (`IsSquare`) that let `hasSparseGaps` descend
to `P` from its powers. The content is that the fibres of hulls over the two factors do not grow
under specialisation. If `⟨(x, y)⟩` contains `(p, q)`, then
`dim ⟨(p, q)⟩ - dim ⟨p⟩ ≤ dim ⟨(x, y)⟩ - dim ⟨x⟩`, and
`dim ⟨(p, q)⟩ - dim ⟨q⟩ ≤ dim ⟨(x, y)⟩ - dim ⟨y⟩`. -/
theorem isSquare : P.specialGeometry.IsSquare (P.prod P).specialGeometry Fin.append where
  pair_mem hp hq := append_mem_domain_prod.2 ⟨hp, hq⟩
  segre := by simpa using! (RefinesCoords.refl P.ne_zero).prod (.refl P.ne_zero)
  dim_hull_le {p q x y} _ _ (hx : x ∈ D.domain) (hy : y ∈ D.domain) mem := by
    -- The pair `(p, q)` is a translate of a point `v = (w, w')` on the branch through `(x, y)`.
    obtain ⟨_, ⟨⟨γ, γ'⟩, -, rfl⟩, v, hv, eq⟩ := mem
    obtain ⟨w, hw, w', hw', rfl⟩ := domain_prod.subset hv.1
    obtain ⟨rfl, rfl⟩ : p = γ • w ∧ q = γ' • w' :=
      Fin.append_inj.1 (eq.symm.trans (prodAut_smul_append ..))
    -- Automorphisms keep the dimension of hulls, so `p` and `q` can be replaced by `w` and `w'`.
    have hz : Fin.append x y ∈ (D.prod D).domain := append_mem_domain_prod.2 ⟨hx, hy⟩
    rw [← eq, (P.prod P).hullDim_smul _ hv.1, P.hullDim_smul γ hw, P.hullDim_smul γ' hw']
    -- The two inequalities hold as both projections are morphisms of data.
    constructor
    · simpa [map_submatrix_one_mulVec, Function.comp_def] using
        isMorphism_fst.hullDim_add_le (P.prod P) P hz hv
    · simpa [map_submatrix_one_mulVec, Function.comp_def, -Fin.natAdd_eq_addNat] using
        isMorphism_snd.hullDim_add_le (P.prod P) P hz hv

namespace SizeLE

variable {P} {σ : GrowthScale} {s : ℕ} {V : Set (Fin n → ℝ)}

section

variable (R : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 8))
include R hσ

/-- **Large Galois orbits.** If the data of `P` have size `σ s` and `σ` absorbs `ack 8`, the hull of
a point of degree at most `d` over `ℚ` has complexity at most `(d + 2) ^ σ (s + 10 ^ 9)`. This
follows from
`Model.SizeLE.complexity_le`, which bounds the denominator of the normaliser of the Mumford–Tate
algebra. -/
theorem hasLargeGaloisOrbits :
    P.specialComplexity.HasLargeGaloisOrbits ℚ fun d => (d + 2) ^ σ (s + 10 ^ 9) := by
  -- The point is rational over a field `k` of degree at most `d`. The normaliser cuts out its hull.
  rintro d y hy ⟨k, _, k_le, ratio_mem⟩
  have den : D.den (D.mumfordTateAlgebra y).normalizer ≤ (d + 2) ^ σ (s + 10 ^ 9) :=
    (R.complexity_le hσ hy ratio_mem).trans (pow_le_pow (by omega) (by omega) (σ.mono (by omega)))
  refine ⟨_, den, Submodule.isSubalgebra_normalizer, ?_⟩
  rw [subdomain_normalizer_mumfordTateAlgebra hy]
  exact ⟨⟨y, hy, mem_realSpan_mumfordTateAlgebra⟩, rfl⟩

open QuasiProjectiveModel.SpecialStructure in
/-- **Effective Zilber–Pink over a field `K`.** Let the data of `P` have size `σ s`, and let `σ`
absorb `ack 8`. Let `K ⊆ ℂ` contain the algebraic numbers of size
`σ (s + 10 ^ 9)` and have degree at most `d` over a countable field `k`, such as `ℚ` or `ℚ(t)`, over
which Galois orbits are large with the exponent `σ (s + 10 ^ 9)`. Let `V` be cut out by polynomials
of degree at most `δ` over `K`, and put `ω = (δ + log₂ d + 2) ^ σ (s + 10 ^ 9 + 27)`. Then `V` has
at most `ω` optimal subvarieties. Those of dimension at most `m` lie in a set of dimension at most
`m` that is cut out in degree `ω` over `K`. Their special closures have complexity at most
`(δ + d + 2) ^ σ (s + 10 ^ 9 + 26)`. -/
theorem encard_isOptimal_le_of_finrank_le {k : Type} [Field k] [Algebra k ℂ] [Countable k]
    (orbits : P.specialComplexity.HasLargeGaloisOrbits k fun e => (e + 2) ^ σ (s + 10 ^ 9))
    {δ d : ℕ} {K : IntermediateField k ℂ} [FiniteDimensional k K] (hK : Module.finrank k K ≤ d)
    (small : Size.smallPolyRoots (σ (s + 10 ^ 9)) ∅ ⊆ (K : Set ℂ))
    (hV : P.toQuasiProjectiveModel.IsCutOut K δ V) :
    let Q := P.toQuasiProjectiveModel
    let Optimal := Q.IsOptimal (D.IsSpecialSubvariety P.Γ) V
    let ω := σ.exp (δ + Nat.log 2 d + 2) (s + 10 ^ 9 + 27)
    ({W | Optimal W}.encard ≤ ω ∧
      ∀ m, ∃ Z, Q.IsCutOut K ω Z ∧ Q.dim Z ≤ m ∧ ∀ W, Optimal W → Q.dim W ≤ m → W ⊆ Z) ∧
      ∀ W S, Optimal W → Zariski.IsSpecialClosure (D.IsSpecialSubvariety P.Γ) W S →
        P.specialComplexity.AtMost S ((δ + d + 2) ^ σ (s + 10 ^ 9 + 26)) := by
  let r := s + 10 ^ 9
  let cx := P.specialComplexity
  have defined : P.specialGeometry.IsDefinedOver K.toSubfield := R.isDefinedOver hσ small
  have : Countable K.toSubfield := (Module.finBasis k K).equivFun.injective.countable
  -- Optimal points are few and orbits over `K` are large, with the exponent `σ r`.
  have count : cx.HasFewOptimalPoints (σ r) := R.hasFewOptimalPoints (hσ.of_ack_le (by norm_num))
  have large : cx.HasLargeGaloisOrbits K fun e => (d * e + 2) ^ σ r := orbits.of_finrank_le hK
  have card : Fintype.card P.κ ≤ σ r := (R.of_le (by omega)).card_le
  have bounds := encard_isOptimal_le_and_exists_isCutOut defined hV count large card
  exact ⟨bounds, fun _ _ => complexityLE_of_isOptimal defined hV count large⟩

/-- Let the data of `P` have size `σ s`, and let `σ` absorb `ack 8`. If `V` has equations of size
`σ (s + 10 ^ 9)`, then the special closure `S` of an optimal subvariety `W` of `V` has equations of
size `σ (s + 10 ^ 10)`. -/
theorem hasEquationsOfSize_of_isSpecialClosure {W S}
    (hV : P.toQuasiProjectiveModel.HasEquationsOfSize (σ (s + 10 ^ 9)) V)
    (hW : P.toQuasiProjectiveModel.IsOptimal (D.IsSpecialSubvariety P.Γ) V W)
    (closure : Zariski.IsSpecialClosure (D.IsSpecialSubvariety P.Γ) W S) :
    P.toQuasiProjectiveModel.HasEquationsOfSize (σ (s + 10 ^ 10)) S := by
  -- The set `V` is cut out over a number field `K` of small degree that contains the small numbers.
  set t := s + 10 ^ 9
  obtain ⟨K, ⟨degree : Module.finrank ℚ K ≤ σ.dim (t + 20), -⟩, roots_subset⟩ :=
    IntermediateField.exists_isSmallNumberField_smallPolyRoots_subset hσ.id_of_ack t
  have cut : P.toQuasiProjectiveModel.IsCutOut K (σ t) V := hV.mono roots_subset le_rfl
  -- So `S` has small complexity: it is the orbit of a subalgebra `U` of small denominator.
  have simple : P.specialComplexity.AtMost S ((σ t + σ.dim (t + 20) + 2) ^ σ (t + 26)) :=
    (R.encard_isOptimal_le_of_finrank_le hσ (R.hasLargeGaloisOrbits hσ) degree roots_subset cut).2
      W S hW closure
  obtain ⟨U, den, hU, nonempty, rfl⟩ := simple
  replace den : D.den U ≤ σ (t + 100) := den.trans (by small)
  -- Such an orbit has small equations.
  have small : P.toQuasiProjectiveModel.HasEquationsOfSize (σ (t + 100 + 10 ^ 5))
      (Zariski.orbit P.Γ (D.subdomain U)) :=
    (R.of_le (by omega)).hasEquationsOfSize_orbit hU den (hσ.of_ack_le (by norm_num)) nonempty
  exact small.of_le (σ.mono (by omega))

end

/-- **Pink's form with heights** (`HasSmallHulls`), on which `hasEquationsOfSize_of_isOptimal` and
`familySizeLE_isOptimal` rest. Let the data of `P` have size `g₀ ≤ g`, and let the ratios of the
coordinates of `p` be algebraic over a finite set `E` of complex numbers, by integer equations of
degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Let `τ` be the transcendence degree of `E` over
`ℚ`. Then `p` lies on a set `S` with equations of size `ack 10 (10 ^ 19 * (g + 1))` whose points
`q` have `dim ⟨q⟩ ≤ dim ⟨p⟩ + #E - τ`, where `⟨q⟩` is the least special subvariety through `q`.

Pink's conjecture says that if `V` lies in no proper special subvariety, its points on special
subvarieties of codimension larger than `dim V` are not Zariski dense in `V`. If `V` has small
equations, such a point `p` is algebraic over `#E = dim V` numbers, so `dim ⟨q⟩ < dim X` on `S`.
Thus `V ⊄ S`, and there are finitely many `S` of bounded size. For a curve in a product of two
modular curves the `p` are the CM points, and this is the André–Oort statement. -/
theorem hasSmallHulls {g₀} (R : P.SizeLE g₀) : P.specialGeometry.HasSmallHulls g₀ := by
  -- For `S` take the special closure of an optimal subvariety of a set with small equations.
  -- Work in the scale `ρ = ack 10`, at the level `g`.
  intro g hg p E hp root
  let Q := P.toQuasiProjectiveModel
  let G := P.specialGeometry
  let ρ := GrowthScale.ackermann 9 (by norm_num)
  have hρ : ρ.Absorbs (ack 8) := (GrowthScale.absorbs_ackermann _).of_ack_le (by norm_num)
  have le : g ≤ ρ g := ρ.strictMono.le_apply
  replace R : P.SizeLE (ρ g) := R.mono (hg.trans le)
  have defined : G.IsDefinedOver (algebraicClosure ℚ ℂ).toSubfield :=
    R.isDefinedOver hρ Size.smallPolyRoots_subset_algebraicClosure
  -- The point `p` lies in the hull of a generic point `q` of an optimal subvariety `W` of a small
  -- set `V`, and this hull has small dimension.
  obtain ⟨V, W, q, _,
      hV : Q.HasEquationsOfSize (ρ (g + 40)) V,
      hW : Q.IsOptimal G.Special V W,
      generic : Q.IsGenericPoint _ W q _,
      mem : p ∈ G.hull q,
      E', -, dim_le : G.hullDim q + E'.corank ≤ G.hullDim p + E.corank⟩ :=
    G.exists_isOptimal_of_mem_smallPolyRoots hρ.id_of_ack defined R.card_le hp
      (root.mono (Size.smallPolyRoots_mono le subset_rfl))
  -- It is the special closure of `W`, so has small equations.
  have small : Q.HasEquationsOfSize (ρ (g + 10 ^ 10)) (G.hull q) :=
    R.hasEquationsOfSize_of_isSpecialClosure hρ (hV.of_le (ρ.mono (by omega))) hW
      (defined.isSpecialClosure_hull generic)
  have level_le : g + 10 ^ 10 ≤ 10 ^ 19 * (g + 1) := by omega
  -- It contains the hull of each of its points `z`.
  refine ⟨G.hull q, small.of_le (ρ.mono level_le), mem, fun z hz => ?_⟩
  calc G.hullDim z
    _ ≤ G.hullDim q := G.hullDim_le (G.special_hull generic.mem_carrier) hz
    _ ≤ G.hullDim p + E.corank := le_of_add_le_left dim_le

/-! ### Varieties with arbitrary complex coefficients -/

/-- A point `p` of `V` has *gap* `j` if `dim ⟨V⟩ - dim ⟨p⟩` is at least `j` plus the number of new
algebraic relations among the numbers over which `p` is written (`HasGap` in
`Lib.Optimal.UniformBounds`); generic points of optimal subvarieties `W ≠ V` have gap one. Such
points are *sparse* from the bound `g` on (`HasSparseGaps`) if they lie on a set that does not
contain `V` and whose degree is small in every scale that bounds `g` and absorbs `ack 10`. They are
so for `g = σ (s + 100 * e)` if `P` has size `σ s`, `σ` absorbs `id`, `j ≤ σ s` and `2 ^ e * j`
exceeds the number of constants `T`, by Pink's form (`hasSmallHulls`) on the Segre product of
`2 ^ e` copies of `P`, where gaps add up. From this `familySizeLE_isOptimal` gets bounds that are
independent of heights. -/
theorem hasSparseGaps (R : P.SizeLE (σ s)) (hσ : σ.Absorbs id) {e j} {T : Finset ℂ} (hj : j ≤ σ s)
    (lt : T.card < 2 ^ e * j) : P.specialGeometry.HasSparseGaps univ j T (σ (s + 100 * e)) := by
  induction e generalizing n D s j with
  | zero => exact R.hasSmallHulls.hasSparseGaps R.card_le hj (by simpa using lt)
  | succ e ih =>
    -- The Segre square, of size `σ (s + 100)`, takes the place of `P`.
    rw [show s + 100 * (e + 1) = s + 100 + 100 * e by ring]
    exact P.isSquare.hasSparseGaps (ih (R.prod hσ R) (by small) (by rwa [← mul_assoc]))

/-- **Zilber–Pink with heights.** Let the equations and inequations of the image have size `σ s`
too. If `V` has equations of size `σ s`, then `σ (s + 21)` bounds the number of its optimal
subvarieties and the size of their equations. The proof cuts `V` with sets given by `hasSmallHulls`,
at most `dim V + 1` times. It counts in the slower scale `ρ x = ack 11 x`, which absorbs the bound
`ack 10` of `hasSmallHulls`, so each cut costs `500` steps. As `σ` absorbs `ack 11`, `x ≤ σ u` gives
`ρ x ≤ σ (u + 1)`; so all these steps fit into a few steps of `σ`. -/
theorem hasEquationsOfSize_of_isOptimal (R : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 11))
    (image : P.toQuasiProjectiveModel.SizeLE (σ s))
    (hV : P.toQuasiProjectiveModel.HasEquationsOfSize (σ s) V) :
    P.toQuasiProjectiveModel.FamilySizeLE (σ (s + 21))
      {W | P.toQuasiProjectiveModel.IsOptimal (D.IsSpecialSubvariety P.Γ) V W} :=
  P.specialGeometry.hasEquationsOfSize_of_isOptimal hσ image R.hasSmallHulls hV

/-- **Effective Zilber–Pink, uniformly in the coefficients.** Let the model and the equations and
inequations of its image have size `σ s`, and let `V` be cut out by polynomials of degree at most
`σ s` with arbitrary complex coefficients. Then `V` has at most `σ (s + 21)` optimal subvarieties,
each cut out in degree `σ (s + 21)`. The scale `σ` absorbs `ack 11`, as in
`hasEquationsOfSize_of_isOptimal`. -/
theorem familySizeLE_isOptimal (R : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 11))
    (image : P.toQuasiProjectiveModel.SizeLE (σ s))
    (hV : P.toQuasiProjectiveModel.IsCutOut univ (σ s) V) :
    P.toQuasiProjectiveModel.FamilySizeLE (σ (s + 21))
      {W | P.toQuasiProjectiveModel.IsOptimal (D.IsSpecialSubvariety P.Γ) V W} univ := by
  -- It is enough that for each finite set `T` of constants the points of gap one are sparse, with
  -- the bound `ack 10 (σ s + 100 #T)`. Count in the scale `ρ` whose term at level `x` is
  -- `ack 10 x`.
  refine P.specialGeometry.familySizeLE_isOptimal_of_hasSparseGaps hσ
    (image.mono le_rfl (subset_univ _)) (fun T _ => ?_)
    (QuasiProjectiveModel.hasEquationsOfSize_univ_iff.2 hV)
  let ρ := GrowthScale.ackermann 9 (by norm_num)
  show P.specialGeometry.HasSparseGaps univ 1 T (ρ (σ s + 100 * T.card))
  have size : P.SizeLE (ρ (σ s)) := R.mono ρ.strictMono.le_apply
  have absorbs : ρ.Absorbs id := (GrowthScale.absorbs_ackermann _).id_of_ack
  -- Square `P` `#T` times, at `100` levels each: the gap doubles each time, so it ends above `#T`.
  have gap_gt : T.card < 2 ^ T.card * 1 := by simpa using Nat.lt_two_pow_self
  exact size.hasSparseGaps absorbs (ρ.one_le _) gap_gt

end SizeLE

end HermitianDatum.Model
