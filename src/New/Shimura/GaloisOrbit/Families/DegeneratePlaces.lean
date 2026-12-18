import New.Shimura.GaloisOrbit.Families.GaloisDegeneration
import New.Shimura.GaloisOrbit.Families.MonomialCurves
import New.Shimura.GaloisOrbit.Families.VanishingFunction

/-!
# The mass of the degenerate places of a pair

This file counts the ramified primes for the height bound of `Families.Main`. Let `x false`,
`x true` be points over a number field `k` of a quotient `Γ\Pt` (`UniformizedModel`), in an affine
chart `C` (`PairChart`). A `p`-adic place of `ℂ` is *degenerate* if the first point reduces into
this chart and inertia carries it to the second, in one of two cases: a point and a different
conjugate, congruent off the boundary at a ramified prime (`C.diagonal = true`), and a point, taken
twice or with a conjugate, that reduces into the boundary, as to a cusp. Sets of places are measured
by their *mass* (`OutsideFewPlaces`), which is `log p` for all places above `p`; only those where
`k` is little ramified count. The pair moves in a family `R` over a variety `𝓜`, finite over affine
space with coordinates `𝓜.t` off a discriminant. A cover `Λ` of `Γ\Pt`, such as a level structure,
has good reduction off an integer `Λ.N`.

Main result, `outsideFewPlaces_not_isDegenerateAt_of_isResolvedAt`: let `𝓜` have small dimension,
degree and height, and let the pair be generic on `𝓜` up to a far larger size `Z`. If the first
point has no Galois degeneration, the degenerate places at which a monomial curve resolves `𝓜`
(`IsResolvedAt`) have mass at most `ε H`, for a bound `H ≥ Z` on heights. The pair spreads out to a
family (`Families.SpreadingOut`). By `Families.MonomialCurves` we may assume that a monomial
curve with given exponents passes through the pair at a uniformiser, as `(3 T, 5 T²)` passes through
`(3 p, 5 p²)`. Values at the pair are then sums of Puiseux series in `X`, `T = X ^ e`, on which the
rotations `X ↦ ζ X` act as inertia. So an element of `Γ` that matches the level structures at
`X = 0` acts as a Galois conjugation: the series *glue conjugates* (`GluesConjugates`). Few series
do (`Families.GaloisDegeneration`), and an auxiliary function that vanishes along them
(`Families.VanishingFunction`) bounds the mass, by the product formula.
-/

open MvPolynomial NumberField Size Ramification Set AffineBranch LaurentSeries IntermediateField
open Pointwise

namespace UniformizedModel

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {σ : GrowthScale} {r t d X Z : ℕ} {k : IntermediateField ℚ ℂ} {w : ValuationSubring ℂ}

variable {x : Bool → Pt}

namespace PairChart

variable {C : M.PairChart x} {Λ Λ' : M.Cover}

variable (C w) in
/-- The pair degenerates at the valuation ring `w` of `ℂ`: inertia makes the two points congruent,
off the boundary in a diagonal chart and on it in a boundary chart. For a point and a different
conjugate such `w` lie over primes that ramify in their field; for a point taken twice they are the
places where it meets the boundary inside the chart. -/
structure IsDegenerateAt : Prop where
  /-- The first point reduces into the affine chart. -/
  inChart : InChart (M.θ (x false)) C.i₀ w
  /-- An element of the inertia group carries the first point to the second. -/
  exists_inertia : ∃ τ ∈ w.inertia (ℂ ≃+* ℂ), M.IsConjugate τ (x false) (x true)
  /-- The first point reduces off the boundary if and only if the chart is diagonal. -/
  diagonal_iff : C.diagonal ↔ IsOffZeroLocus M.boundary (M.θ (x false)) w

/-- At a degenerate place the two points are congruent, as inertia keeps residues. -/
theorem IsDegenerateAt.valuation_sub_lt_one (hw : C.IsDegenerateAt w) (o) :
    w.valuation (M.ratio C.i₀ (x true) o - M.ratio C.i₀ (x false) o) < 1 := by
  obtain ⟨τ, inertial, conjugate⟩ := hw.exists_inertia
  rw [← conjugate.comp_ratio]
  exact inertial _ (hw.inChart.2 o)

/-- At a degenerate place both points reduce into the chart, as they are congruent. -/
theorem IsDegenerateAt.integral (hw : C.IsDegenerateAt w) : ∀ i, C.affinePoint x i ∈ w
  | (_, none) => isIntegral_iff_forall_mem_valuationSubring.1 M.isIntegral_ζ _ (intCast_mem _)
  | (false, some i) => hw.inChart.2 i
  | (true, some i) => show M.ratio C.i₀ (x true) i ∈ w by
    -- Add the first coordinate to the difference.
    have difference : M.ratio C.i₀ (x true) i - M.ratio C.i₀ (x false) i ∈ w :=
      w.mem_of_valuation_le_one _ (hw.valuation_sub_lt_one i).le
    simpa [ratio] using add_mem difference (hw.inChart.2 i)

namespace FamilyThroughPair

section Place

variable {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜}
  {𝔮 : R.GenericMember} {e : ℕ} {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {g : M.Γ}
  {b : Fin d → ℕ} {N : IntermediateField 𝓜.baseField ℂ}

/-! ### At one place

Here `v` is a `p`-adic place, `𝓜.place` specialises the generic pair to the given one, `𝔮` is a
generic member of the family, and `N` is a field over `ℚ(𝓜.t)` that contains the function field of
`Λ` at `𝔮` (not the integer `Λ.N`). The branch `β` (`PadicBranch`) expands the functions in `N`
along a monomial curve, as series `β.χ` in `X`, and sums them `v`-adically at an `e`-th root `s` of
a uniformiser of `k`, after the coefficient of `X ^ n` is specialised and divided by `s ^ n`
(`PadicBranch.series`). A function is *summable* if these quotients are unramified integers and the
sum is its value at the pair. Inertia over `k` fixes the
quotients and permutes the `e`-th roots of the uniformiser transitively, so each
rotation of `X` acts on the values as an inertia element (`PadicBranch.exists_inertia_sum_eq`). For
`N = ℚ(√t)` at `t = p` the rotation `X ↦ -X` takes `√p` to `-√p`. -/

/-- Let the coordinates of the generic pair be units or zero in a ring `A` without unramified covers
(`IsRingOfGerms`), and let the cover `Λ` have good reduction at `v`. Then `Λ` is unramified over
`A`, so `A` contains its coordinates. -/
theorem range_coverCoordinates_subset {A}
    (germs : IsRingOfGerms v.ring 𝓜.place.toSpecialization N A)
    (units : range 𝓜.ξ ⊆ A.unitsOrZero) (unit : v.ring.valuation (Λ.N : ℕ) = 1)
    (le : 𝔮.functionField Λ ≤ N) : range (R.coverCoordinates Λ 𝔮) ⊆ A :=
  have modulus : ((Λ.N : ℕ) : ℂ)⁻¹ ∈ A := (germs.natCast_mem unit).2
  have cover : IsUnramified A (range (R.coverCoordinates Λ 𝔮)) :=
    𝔮.isUnramified_coverCoordinates Λ (.of_subset fun _ ha ↦ (units ha).1)
      (fun i ↦ subset_integralOver (units ⟨i, rfl⟩).2) modulus
  germs.subset_of_isUnramified cover (adjoin_le_iff.1 le)

variable [NeZero e] [NumberField k] {β : PadicBranch v e 𝓜.place k b N}
  {c : (Bool × Option M.κ) ⊕ Bool × Λ.Index → N}
  (unit : v.ring.valuation (Λ.N : ℕ) = 1) (hw : C.IsDegenerateAt v.ring)
  (rational : ∀ i, C.affinePoint x i ∈ k)
  (value : ∀ i, 𝓜.place.toSpecialization (c i) = R.coverCoordinates Λ R.basePoint i)
include unit hw rational value

/-- **An identification in the limit is a Galois conjugation.** Let the cover `Λ` have good
reduction at `v` (`unit`), let the pair be defined over `k` (`rational`) and degenerate at `v`
(`hw`: the first point reduces into the
chart, and inertia carries it to the second), and let the coordinates of the pair on `Λ` be the
`v`-adic sums of series without a pole. Off the boundary: if the series at the first point and at
`g` times the second have equal constant terms, then `x false` and `g • x true` are conjugate on
`Λ`. On the boundary: if `g` acts on the series at the first point as a rotation `X ↦ ζ X`, then
`x false` and `g • x false` are conjugate on `Λ`. -/
theorem exists_isConjugate_of_glues (summable : ∀ i, ↑(c i) ∈ β.summable)
    (regular : ∀ i, 0 ≤ (β.χ (c i)).orderTop) (glues : Λ.Glues e (β.χ ∘ c) g C.diagonal) :
    ∃ τ, Λ.IsConjugate τ (x false) (g • x C.diagonal) := by
  -- The element `g` permutes the functions `f j a` by `π`.
  let π := (Λ.twist g).1
  let f (j a) := c (.inr (j, a))
  have f_value (j a) : Λ.value C.i₀ (x j) a = 𝓜.place.toSpecialization (f j a) :=
    R.point_base j ▸ (value (.inr (j, a))).symm
  cases diagonal : C.diagonal <;> rw [diagonal] at glues
  case true =>
    -- The difference `z` of two glued series has no constant term, so its sum vanishes at the
    -- place.
    have congruent (a) :
        v.ring.valuation (Λ.value C.i₀ (x false) a - Λ.value C.i₀ (g • x true) a) < 1 := by
      let z := f false a - f true (π a)
      have vanishes : 1 ≤ (β.χ z).orderTop := by
        simpa [z] using!
          StartsWith.le_orderTop_sub (k := 1) ⟨regular _, glues a⟩ ⟨regular _, rfl⟩
      calc _ = v.ring.valuation (𝓜.place.toSpecialization z) := by
            simp [z, f, π, Λ.value_smul, f_value,
              𝓜.place.toSpecialization.map_sub (summable _).1 (summable _).1]
        _ ≤ v.ring.valuation β.s := by
            simpa using β.valuation_le (sub_mem (summable _) (summable _)) vanishes
        _ < 1 := β.valuation_mem_Ioo.2
    -- An inertia element `τ` carries the first point to the second. The series have no pole, so
    -- their sums are integral, and `τ⁻¹` keeps their residues.
    obtain ⟨τ, inertial, conjugate⟩ := hw.exists_inertia
    have close (a) :
        v.ring.valuation (τ.symm (Λ.value C.i₀ (g • x true) a) - Λ.value C.i₀ (x false) a) < 1 := by
      have value_mem : Λ.value C.i₀ (g • x true) a ∈ v.ring := by
        rw [Λ.value_smul, f_value, ← v.ring.valuation_le_one_iff]
        simpa using β.valuation_le (m := 0) (summable _) (regular _)
      simpa using Valuation.map_sub_lt _ (inv_mem inertial _ value_mem) (congruent a)
    -- The cover separates the points above a point that reduces off the boundary.
    have back := Λ.isConjugate_of_valuation_sub_lt_one (conjugate.smul g).symm (C.θ_ne_zero false)
      (hw.diagonal_iff.1 diagonal) unit close
    exact ⟨τ, back.symm⟩
  case false =>
    -- The rotation acts on the values at the pair as an inertia element `τ`, which fixes the pair.
    obtain ⟨ζ, hζ, glued⟩ : ∃ ζ : ℂˣ, ζ ^ e = 1 ∧
        ∀ a, rescale ζ (β.χ (f false (π a))) = β.χ (f false a) := glues
    obtain ⟨τ, acts⟩ := β.exists_inertia_sum_eq hζ
    have moves (a) : τ.1 (Λ.value C.i₀ (g • x false) a) = Λ.value C.i₀ (x false) a := by
      rw [Λ.value_smul, f_value, f_value, acts _ _ (summable _) (summable _) (glued a)]
    have ne := C.θ_ne_zero false
    have fixes : M.IsConjugate τ.1 (x false) (x false) :=
      isConjugate_of_map_ratio ne (τ.1.commutes ⟨_, rational (false, none)⟩)
        fun i ↦ τ.1.commutes ⟨_, rational (false, some i)⟩
    exact ⟨_, (Λ.isConjugate_of_map_value (fixes.symm.smul g).symm ne moves).symm⟩

/-- **Degeneration at a prime is seen on Puiseux series.** Let the cover `Λ` have good reduction at
a place `v` whose inertia group carries the first point of the pair to the second, and let the first
be integral at `v` in the chart and reduce off the boundary exactly if the chart is diagonal
(`IsDegenerateAt`). Let the pair be defined over `k`.
Let `c` list the coordinates on `Λ` of a generic member `𝔮` of the family, and
let their values be those of the pair. Let them be summable (their values are the sums of their
series), with the inverses of the `𝓜.ξ i` and of their differences. Then no coordinate has a pole.
At `X = 0` the two points are equal, on the boundary exactly if their reductions are. An element of
`Γ` that identifies their lifts to `Λ` in the limit acts as a Galois conjugation. -/
theorem gluesConjugates_of_mem_summable (summable : ∀ i, ↑(c i) ∈ β.summable)
    (apart : range 𝓜.ξ ∪ (range 𝓜.ξ - range 𝓜.ξ) ⊆ β.summable.unitsOrZero)
    (c_eq : ∀ i, c i = R.coverCoordinates Λ 𝔮 i) : C.GluesConjugates e Λ (β.χ ∘ c) := by
  -- Let `ξ` list the coordinates on the model.
  obtain ⟨units, differences⟩ := union_subset_iff.1 apart
  have ⟨chart, _, interior⟩ := hw
  let ξ (i) := c (.inl i)
  have ξ_eq (i) : ↑(ξ i) = R.coord 𝔮 i := c_eq (.inl i)
  have ξ_mem (i) : ↑(ξ i) ∈ range 𝓜.ξ := ⟨i, by rw [ξ_eq, 𝔮.coord_eq]⟩
  -- The `ξ i` have no pole, and the constant term vanishes exactly if the value vanishes at the
  -- place. All coordinates are integral over `ξ`, so they have no pole either.
  have ξ_value (i) : C.affinePoint x i = 𝓜.place.toSpecialization (ξ i) := by
    simp [ξ, value, coverCoordinates, coord, R.point_base]
  have constant (i) : 0 ≤ (β.χ (ξ i)).orderTop ∧
      ((β.χ (ξ i)).coeff 0 = 0 ↔ v.ring.valuation (C.affinePoint x i) < 1) := by
    rw [ξ_value]
    exact β.zero_le_orderTop_and_coeff_zero_eq_zero_iff (units (ξ_mem i))
      (ξ_value i ▸ hw.integral i)
  have regular (i) : 0 ≤ (β.χ (c i)).orderTop :=
    zero_le_orderTop_of_mem_integralOver (constant · |>.1)
      (by simpa only [ξ_eq, c_eq] using! (R.isIntegralOfGrowth_coverCoordinates Λ 𝔮 i).isIntegral)
  -- The two points are congruent. So the differences `z` of their coordinates vanish at the place,
  -- and have no constant term.
  have meet (o) : (β.χ (ξ (true, some o))).coeff 0 = (β.χ (ξ (false, some o))).coeff 0 := by
    let z := ξ (true, some o) - ξ (false, some o)
    have close : v.ring.valuation (𝓜.place.toSpecialization z) < 1 := by
      rw [AddSubgroupClass.coe_sub, 𝓜.place.toSpecialization.map_sub (summable _).1 (summable _).1,
        ← ξ_value, ← ξ_value]
      exact hw.valuation_sub_lt_one o
    obtain ⟨-, zero_iff⟩ := β.zero_le_orderTop_and_coeff_zero_eq_zero_iff (c := z)
      (differences (sub_mem_sub (ξ_mem _) (ξ_mem _))) (v.ring.mem_of_valuation_le_one _ close.le)
    simpa [z, sub_eq_zero] using zero_iff.2 close
  -- A coordinate of the first point is largest exactly if its constant term is not zero. So the
  -- point reduces off the boundary exactly if its constant terms lie off it.
  have largest (o) : InChart (M.θ (x false)) o v.ring ↔ (β.χ (ξ (false, some o))).coeff 0 ≠ 0 :=
    chart.inChart_iff.trans (constant (false, some o)).2.not.symm
  exact
    { regular
      degenerates.eq := funext fun o ↦ (meet o).symm
      degenerates.diagonal_iff := by
        simpa only [IsOffZeroLocus, largest, inChart_univ] using! interior
      -- An element `g` that glues series without a pole acts as a Galois conjugation.
      exists_isConjugate g glues :=
        exists_isConjugate_of_glues unit hw rational value summable regular glues }

omit value in
/-- **Vanishing along gluing branches makes the value divisible.** Let the cover `Λ` have good
reduction at a place `v` where the pair, defined over `k`, degenerates (`IsDegenerateAt`). Let `β`
expand the functions of a field `N` above that of `Λ` in Puiseux series with
`t i ↦ t i * (X ^ e) ^ b i`. Let `A ∋ t i` be a normal ring with no unramified cover inside `N`
(`IsRingOfGerms`), whose values are the sums of their series along `β`, and in which the `𝓜.ξ i` and
their differences are units or zero. Let the generic member `𝔮` specialise to the pair on `Λ`. If a
function `f` on `Λ` is integral over `ℤ[t]` and vanishes to order `m` in `X ^ e` along all such
expansions that imitate a degenerate prime (`GluesConjugates`), its value is divisible by `ϖ ^ m` at
`v`, for a uniformiser `ϖ` of `k`: its valuation is at most `|ϖ| ^ m`, where `|ϖ|` is
`uniformizerSize v k`. -/
theorem valuation_le_of_le_orderTop_of_gluesConjugates {A}
    (germs : IsRingOfGerms v.ring 𝓜.place.toSpecialization N A) (sums : A ≤ β.summable)
    (base : range 𝓜.t ⊆ A) (apart : range 𝓜.ξ ∪ (range 𝓜.ξ - range 𝓜.ξ) ⊆ A.unitsOrZero)
    (le_N : 𝔮.functionField Λ ≤ N)
    (value : ∀ i, 𝓜.place.toSpecialization (R.coverCoordinates Λ 𝔮 i) =
      R.coverCoordinates Λ R.basePoint i)
    {f : 𝔮.functionField Λ} {m : ℕ}
    (vanishes : ∀ φ, IsPuiseuxBranch e b 𝓜.t φ → C.GluesConjugates e Λ (φ ∘ 𝔮.generator Λ) →
      (e * m : ℤ) ≤ (φ f).orderTop)
    (integral : ↑f ∈ integralOver ℤ (range 𝓜.t)) :
    v.ring.valuation (𝓜.place.toSpecialization f) ≤ uniformizerSize v k ^ m := by
  -- The coordinates on `Λ` are germs, so the branch `φ` that `β` induces glues conjugates.
  have generators : range (R.coverCoordinates Λ 𝔮) ⊆ A :=
    range_coverCoordinates_subset germs (subset_union_left.trans apart) unit le_N
  let i := IntermediateField.inclusion le_N
  let φ := β.χ.comp i.toRingHom
  have glues : C.GluesConjugates e Λ (φ ∘ 𝔮.generator Λ) :=
    gluesConjugates_of_mem_summable unit hw rational value
      (summable := fun j ↦ sums (generators ⟨j, rfl⟩))
      (apart := fun _ ha ↦ (apart ha).imp (sums ·) (sums ·)) (c_eq := fun _ ↦ rfl)
  -- Hence the series of `f`, as an element `z` of `N`, vanishes to the given order.
  let z := i f
  have order : (e * m : ℤ) ≤ (β.χ z).orderTop := vanishes φ (β.isPuiseuxBranch.comp i) glues
  -- As `z` is integral and rational over `A`, it lies in `A`. Its value is the sum of its series at
  -- the root `s` of the uniformiser.
  have field : ↑z ∈ adjoin ℚ (A : Set ℂ) :=
    adjoin.mono _ _ _ (union_subset base generators) ((adjoin_adjoin_left ..).le f.2)
  have germ : ↑z ∈ A := germs.mem_of_mem_integralOver field
    (integralOver_le (base.trans subset_integralOver) integral)
  calc _ ≤ v.ring.valuation β.s ^ (e * m : ℤ) := β.valuation_le (sums germ) order
    _ = _ := by simp [zpow_mul, ← β.uniformizer.valuation_pow]

end Place

end FamilyThroughPair

/-! ### The mass of the degenerate places

Bounds are terms of a fast growing sequence `σ`, with exponents `σ.dim` and indices `r ≪ t`; the gap
leaves room for spreading out, the bound on monodromy and Siegel's lemma. The pair is defined over
`k`, lies on a variety `𝓜` of dimension `d ≤ σ.dim r`, of degree and logarithmic height up to `σ r`,
and satisfies no equation of degree and logarithmic height `σ t ≤ H` beyond those of `𝓜`. Model and
lattice have size at most `b` (`SizeLE`), so the pair has at most `2 (b + 1)` coordinates. The first
point has no Galois degeneration (`unlinked`; monodromy that imitates its Galois group, with
generators that are small in a basis from `L.frames`) for the bound `σ t`. Only places count at
which `k` has ramification index at most `σ r` and monomial curves resolve `𝓜` (`IsResolvedAt`). -/

open FamilyThroughPair

variable [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι] {L : M.LevelLattice ι}
  {b : ℕ} {H : ℝ} (𝓜 : SmallVarietyThrough (C.affinePoint x) d X (σ t)) (size : L.SizeLE b)
  (unlinked : ¬ L.HasGaloisDegeneration (x false) (σ t)) (top : σ t ≤ H)
  (rational : ∀ i, C.affinePoint x i ∈ k) (hd : d ≤ σ.dim r) (hX : X ≤ σ r)
include size unlinked top rational hd hX

/-- **One monomial curve.** Let the first point have no Galois degeneration (monodromy that imitates
its Galois group) for the bound `σ t`, a term of a fast growing sequence, and let the pair be
generic on `𝓜` up to the same bound. The gap between `r` and `t` pays for spreading out the pair,
the bound on monodromy and Siegel's lemma. Let `𝓜` have dimension `d ≤ σ.dim r`, and degree and
logarithmic height at most `σ r`. Let the point of affine space below the pair be defined over `k`,
with height at most `σ r H`, and fix exponents `a i ≤ σ r`. Take the places at which `k` has
ramification index at most `σ r`, the variety is resolved (`IsResolvedAt`), the coordinates of this
point have the orders `a` in a uniformiser of `k`, so that a curve `(c i T ^ a i)` with units `c i`
passes through it, and inertia makes the two points congruent (`IsDegenerateAt`). Their mass, the
sum of the `log p` by places, is at most `H / σ r`. -/
theorem outsideFewPlaces_not_isDegenerateAt_of_hasOrders (ht : r + 253 + 5000 * b ^ 2 ≤ t)
    (below : ∀ i, 𝓜.image i ∈ k) (low : affineAbsLogHeight 𝓜.image ≤ σ r * H) {a : Fin d → ℕ}
    (ha : ∀ i, a i ≤ σ r) :
    OutsideFewPlaces (H / σ r) fun w ↦ w.v.RamificationLE k (σ r) → 𝓜.IsResolvedAt w.v.ring →
      (∀ i, HasOrder w.v k (𝓜.image i) (a i)) → ¬ C.IsDegenerateAt w.v.ring := by
  -- The level `t` exceeds `5000 b²`, so the pair is generic far beyond the equations of the model,
  -- which have size `b`. Hence it spreads out to a family `R`.
  have large : b + (b + 2) * (b + 1) + 11 ≤ t := by nlinarith only [ht, size.pos]
  obtain ⟨R⟩ := nonempty_familyThroughPair 𝓜 size.toHasEquationsOfSize (σ.mono large)
  -- The monodromy has the level `u`, which leaves `230` steps below `t` for Siegel's lemma. On a
  -- small cover `Λ` few branches glue conjugates on a deeper cover `Λ'`.
  let u := r + 23 + 5000 * b ^ 2
  replace unlinked : ¬ L.HasGaloisDegeneration (x false) (σ u) :=
    fun link ↦ unlinked (link.mono (σ.mono (by omega)))
  obtain ⟨Λ, Λ', le, Λ_size : Λ.size ≤ σ (u + 50), N_le : (Λ'.N : ℕ) ≤ 2 ^ (b + b), few⟩ :=
    size.exists_card_gluingBranches_mul_le (R := R) hd hX le_rfl unlinked ha
  -- Some generic member `𝔮` specialises to the pair on `Λ'`.
  obtain ⟨𝔮, value⟩ := R.exists_toSpecialization_eq Λ'
  obtain ⟨N, e, _, le_N : 𝔮.functionField Λ' ≤ N, branches⟩ :=
    𝓜.exists_forall_isRingOfGerms (k := k) (𝔮.functionField Λ') a
  -- So some small `f ≠ 0` of degree `D` vanishes to the order `D σ (r + 3)` along these branches.
  obtain ⟨D, D_pos, f, f_ne, f_growth : IsIntegralOfGrowth (σ (u + 209)) D 𝓜.t (f : ℂ),
      f_root : (f : ℂ) ∈ smallPolyRoots (σ (u + 219)) (range 𝓜.t),
      vanishes : ∀ φ ∈ gluingBranches (le 𝔮) e a,
        (e * (D * σ (r + 3) : ℕ) : ℤ) ≤ (φ f).orderTop⟩ :=
    exists_auxiliary (r := r + 3) (hb := fun i ↦ by small [ha i]) (hX := by small) (hd := by small)
      (hr := by omega) Λ_size (few 𝔮 e)
  -- Leave out the places where the value of `f` is very divisible, and the bad modulus.
  have value_ne : 𝓜.place.toSpecialization f ≠ 0 :=
    𝓜.toSpecialization_ne_zero (by simpa) f_root (by omega)
  have rare : OutsideFewPlaces (H / σ (r + 2)) fun w ↦ w.v.RamificationLE k (σ r) →
      uniformizerSize w.v k ^ (D * σ (r + 3)) < w.v.ring.valuation (𝓜.place.toSpecialization f) :=
    outsideFewPlaces_pow_lt_valuation below low value_ne top D_pos
      (𝓜.isIntegralOfGrowth_image (f_growth.mono (σ.mono (by omega)) le_rfl))
  have modulus_le : (Λ'.N : ℕ) ≤ 2 ^ σ u := by
    have exponent : b + b ≤ u := by grw [Nat.le_self_pow two_ne_zero b]; omega
    exact N_le.trans (Nat.pow_le_pow_right two_pos (exponent.trans σ.strictMono.le_apply))
  have prime : OutsideFewPlaces (H / σ (r + 2)) (·.v.ring.valuation (Λ'.N : ℕ) = 1) :=
    .valuation_natCast_eq_one top Λ'.N.pos modulus_le (levels := by omega)
  refine (rare.and_of_lt prime (by omega)).mono ?_
  -- At another place take a branch `β` and its germs `A`. If the place were degenerate, the value
  -- of `f` would be very divisible by the uniformisers.
  rintro ⟨p, v⟩ ⟨not_divisible, unit⟩ ramification resolved orders hw
  obtain ⟨β, A, sums, germs, base, apart⟩ := branches resolved orders
  have divisible :
      v.ring.valuation (𝓜.place.toSpecialization f) ≤ uniformizerSize v k ^ (D * σ (r + 3)) :=
    valuation_le_of_le_orderTop_of_gluesConjugates unit hw rational germs sums base apart le_N value
      (f := IntermediateField.inclusion (le 𝔮) f)
      (fun φ branch glues ↦ vanishes _ (mem_gluingBranches.2 ⟨φ, ⟨branch, glues⟩, rfl⟩))
      f_growth.isIntegral
  exact divisible.not_gt (not_divisible ramification)

/-- **Without a Galois degeneration few primes are degenerate.** Let the first point have no Galois
degeneration (a degenerating family whose monodromy imitates the Galois action on the level
structures) for the bound `σ t ≤ H`, a term of a fast growing sequence. Let the pair be generic on
`𝓜` (no further equation) up to the same bound, with `t` large against `r` and the size `b` of the
model. Let `𝓜` have dimension `d ≤ σ.dim r`, and degree and logarithmic height at most `σ r`. As a
point of affine space let the pair be defined over `k`, with height at most `σ r H`. Take the places
at which `k` has ramification index at most `σ r`, a monomial curve resolves the variety
(`IsResolvedAt`), and inertia makes the two points congruent (`IsDegenerateAt`). Their mass, the sum
of the `log p` by places, is at most `H / σ r`. -/
theorem outsideFewPlaces_not_isDegenerateAt_of_isResolvedAt (ht : r + 263 + 5000 * b ^ 2 ≤ t)
    (low : affineAbsLogHeight (C.affinePoint x) ≤ σ r * H) :
    OutsideFewPlaces (H / σ r) fun w ↦
      w.v.RamificationLE k (σ r) → 𝓜.IsResolvedAt w.v.ring → ¬ C.IsDegenerateAt w.v.ring := by
  -- The coordinates of the point below the pair are small roots over those of the pair. So it has
  -- a field `k' = E` of small degree over `k`.
  have root (i) : 𝓜.image i ∈ smallPolyRoots (σ r) (range (C.affinePoint x)) :=
    𝓜.image_mem_smallPolyRoots hX (by omega) i
  let E := adjoin k (range 𝓜.image)
  obtain ⟨_, degree⟩ : FiniteDimensional k E ∧ Module.finrank k E ≤ σ (r + 1) :=
    finrank_adjoin_range_le (range_subset_iff.2 fun i ↦ ⟨⟨_, rational i⟩, rfl⟩) (by simpa) root
  let k' := E.restrictScalars ℚ
  have : NumberField k' := .of_module_finite k E
  have rational' (i) : C.affinePoint x i ∈ k' := E.algebraMap_mem ⟨_, rational i⟩
  have below (i) : 𝓜.image i ∈ k' := subset_adjoin k _ ⟨i, rfl⟩
  -- Its height is a small multiple of `H`, as that of the pair is.
  have one_le : 1 ≤ H := (σ.one_le_cast t).trans top
  have card_le : Fintype.card (Fin d) ≤ σ r := by simpa using by small
  have height : affineAbsLogHeight 𝓜.image ≤ σ (r + 5) * H := calc
    _ ≤ σ (r + 2) * (affineAbsLogHeight (C.affinePoint x) + 1) :=
      affineAbsLogHeight_le_of_mem_smallPolyRoots card_le root fun i ↦
        k.isAlgebraic_of_finiteDimensional (rational i)
    _ ≤ σ (r + 2) * (σ r * H + H) := by grw [low, one_le]
    _ = σ (r + 2) * (σ r + 1) * H := by ring
    _ ≤ σ (r + 5) * H := mul_le_mul_of_nonneg_right (by small) (by positivity)
  -- So at most places its orders lie in a small box `B`.
  let B := Fin d → Fin (σ (r + 8))
  have ne (i) : 𝓜.image i ≠ 0 := 𝓜.toSpecialization_ne_zero (𝓜.algebraicIndependent.ne_zero i)
    (mem_smallPolyRoots_of_mem (mem_range_self i)) (q := 0) (by omega)
  have small_orders : OutsideFewPlaces (H / σ (r + 6)) fun w ↦ w.v.RamificationLE k' (σ (r + 5)) →
      (∀ i, 𝓜.image i ∈ w.v.ring) → ∃ a : B, ∀ i, HasOrder w.v k' (𝓜.image i) (a i) :=
    outsideFewPlaces_exists_hasOrders below height ne (by positivity) (by small)
  -- For each member `a` of `B` few places with the orders `a` are degenerate. Add the masses.
  let P (a : B) (w : PadicPlace.WithPrime) := w.v.RamificationLE k' (σ (r + 10)) →
    𝓜.IsResolvedAt w.v.ring → (∀ i, HasOrder w.v k' (𝓜.image i) (a i)) →
      ¬ C.IsDegenerateAt w.v.ring
  have one_curve (a) : OutsideFewPlaces (H / σ (r + 10)) (P a) :=
    outsideFewPlaces_not_isDegenerateAt_of_hasOrders 𝓜 size unlinked top rational'
      (hd := by small) (hX := by small) ht below
      (low := height.trans <| by
        gcongr
        small)
      fun i ↦ by small [(a i).2.le]
  have few : Fintype.card B ≤ σ (r + 9) := by simpa [B] using by small
  have all_curves : OutsideFewPlaces (H / σ (r + 6)) (∀ a, P a ·) :=
    .forall_of_card_le one_curve (by positivity) few (levels := by omega)
  -- Outside both sets, pass from `k` to `k'` and take the orders `a` at the place.
  refine (small_orders.and_of_lt all_curves (by omega)).mono ?_
  rintro w ⟨exists_orders, not_degenerate⟩ ramification resolved
  have ramification' : w.v.RamificationLE k' (σ (r + 5)) :=
    ramification.of_finrank_mul_le (by small)
  obtain ⟨a, orders⟩ := exists_orders ramification' resolved.1
  exact not_degenerate a (ramification'.mono (by small)) resolved orders

end PairChart

end UniformizedModel


