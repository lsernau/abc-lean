import Lib.Theta.Identities.Addition
import Lib.Definable.Basic
import New.GeneralType.BigPairs.BoundaryPrimes
import New.GeneralType.BigPairs.DimensionInduction
import New.Mixed.Heights.FibreArcs
import New.Mixed.ThetaModel.Effective
import Lib.MixedDomain.Model.Height

/-!
# An inequality of Szpiro type on a mixed Shimura variety

This file bounds the height of an optimal point by its conductor and discriminant; `NoDescent` uses
this in the proof of Zilber–Pink. Let `V` be a subvariety of a mixed Shimura variety, embedded in
projective space by theta functions (`𝒯`). Let `p` be an optimal point of `V`: each subvariety of
`V` of positive dimension through `p` has a larger defect, or codimension in its special closure
(`IsOptimalPoint`). Let `p` be defined over a number field `k` of degree `d`. Call a place of
`ℂ` *bad* if `k` is ramified there or `p` reduces into the boundary, that is, the pure point to a
cusp or a block of theta coordinates to zero (`IsGoodAt`). Let `t` bound the *mass* of the bad
places (`OutsideFewPlaces`); up to `6 d` it bounds the logarithm of conductor times discriminant,
divided by `d`. For `x ∈ 𝔾ₘ(ℚ)` the bad primes are those at which `x` is not a unit, and the mass is
the logarithm of the radical.

Main result (`ConstantsLE.height_le_of_isOptimalPoint`): let `V` have algebraic equations, and let
`k` contain all algebraic numbers up to a size that bounds these and the constants of `𝒯`. Then
`h(p) ≤ c (t + 6 d + d ^ c)`, with `c` effective in `𝒯` and `V`. Optimality is needed, as the points
`2 ^ i` of `𝔾ₘ` show. The pure point `p.y` satisfies such a bound, so its coordinates may serve as
constants. In the fibre over it induct on subvarieties
(`New.GeneralType.BigPairs.DimensionInduction`; this is not a descent in the sense of `IsDescent`).
If `h(p)` exceeds the bound, a nonconstant ratio `a` of logarithmic pluricanonical forms on a
subvariety `X ∋ p` has a value `a(p)` of much smaller height, or `p` satisfies another equation
of low height; so `X` is cut down until `p` itself has low height, which is absurd. This file
supplies the ratio, for `X` of bounded degree and positive dimension on which `p` satisfies no
further small equation. All `m`-canonical forms of bounded `m` come from small ones, so any two
with a nonconstant ratio serve, and `LogKodaira` finds such, with `m = 3`, at an optimal point
(`FibreArcs`). The bound has the shape of a
weak abc inequality, but it says nothing about abc triples: on the line `a + b = 1` in `𝔾ₘ²` only
torsion points are optimal.
-/

open IsDedekindDomain HeightOneSpectrum Module NumberField Size FunctionField

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {p : M.Point} {𝒯 : M.ThetaTower} {V : Set M.Point}
  {k : IntermediateField ℚ ℂ} [NumberField k] {σ : GrowthScale} {s : ℕ} {t : ℝ}

/-! ### The height in a fibre and in the whole variety

Throughout, `σ s` bounds the constants of `𝒯` and the equations of `V`, in a growth scale `σ`
(`GrowthScale`) in which Ackermann's function `ack 9` costs one level. A bound `σ (s + c)` means
effectively bounded in these data; the offsets are not sharp. An integer polynomial has *size* `g`
if its degree is at most `g` and its `ℓ¹`-norm at most `2 ^ g`. The roots of the nonzero ones form
`smallPolyRoots g ∅`, the algebraic numbers of size `g`. The number `t` bounds the mass of the bad
places (`mass`). The letter `𝒮` is a fixed second scale, `Size.𝒮 u = ack 5 u`, in which the
induction on subvarieties counts, and `X` is a subvariety, not the hermitian domain. -/

variable (hσ : σ.Absorbs (ack 9)) (h : 𝒯.ConstantsLE (σ s))
    (hV : 𝒯.model.HasEquationsOfSize (σ s) V)
  (optimal : 𝒯.specialStructure.IsOptimalPoint V p) (hp : 𝒯.IsDefinedOver k p)
  (numbers : smallPolyRoots (σ s) ∅ ⊆ (k : Set ℂ))
  (mass : OutsideFewPlaces t fun w ↦ k ≤ w.v.inertiaField ∧ 𝒯.IsGoodAt p w)

section BoundaryPrimes

variable {x : Option β × ThetaChar α 4 → k}
    (hx : Proportional (M.thetaCoord p) (algebraMap k ℂ ∘ x))
include hx

/-- Let `x` be a multiple in `k` of the theta coordinates of `p`. The block `o` of `x` consists of
the coordinates `x (o, c)`, which carry the same character `o` of the torus. Only at finitely many
primes of `k` does some block contain no largest coordinate (`blockBoundary`). -/
theorem finite_preimage_blockBoundary : (valuationRing ⁻¹' blockBoundary x).Finite := by
  -- Each block has a coordinate `x (o, c o) ≠ 0`. It is a largest one off the poles of the ratios.
  choose c ne using M.exists_coord_ne_zero p
  replace ne (o) : x (o, c o) ≠ 0 := by simpa using hx.apply_ne_zero (ne o)
  have integral : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 k) in .cofinite,
      ∀ o l, x l / x (o, c o) ∈ 𝔭.valuationRing := by
    simp only [Filter.eventually_all, eventually_mem_valuationRing, implies_true]
  exact Filter.eventually_cofinite.1 (integral.mono fun _ mem o ↦ ⟨c o, ne o, mem o⟩)

include mass in
/-- **The mass of the bad places bounds conductor and discriminant.** Let `t` bound the mass of the
places at which `k` is ramified or `p` reduces into the boundary, and let `d = [k : ℚ]`. The sum of
`log N𝔭 / d` (`truncatedCount`) over the primes at which some block of `x` contains no largest
coordinate and `log |D_k| / d` add up to at most `t + 6 d`. -/
theorem truncatedCount_add_log_rootDiscr_le :
    truncatedCount (valuationRing ⁻¹' blockBoundary x) + Real.log (rootDiscr k) ≤
      t + 6 * finrank ℚ k := by
  refine OutsideFewPlaces.truncatedCount_add_log_rootDiscr_le (finite_preimage_blockBoundary hx)
    (mass.mono fun w ↦ .imp_right fun good 𝔭 mem below ↦ mem fun o ↦ ?_)
  -- At a good place above `𝔭` each block has a largest coordinate.
  obtain ⟨e, chart⟩ := (inChart_and_isOffZeroLocus good.2).1 o
  obtain ⟨ne, integral⟩ := chart.of_proportional hx
  rw [← below.comap_valuationSubring]
  exact ⟨e, by simpa using ne, integral⟩

end BoundaryPrimes

/-- A function on the variety `X` over `k` has *level* `t` if it has an equation of size
`𝒮 t = ack 5 t` over the transcendence basis and the constants `C` (`smallFunctions`). Let the
coordinates of `X` have level `u`, let all functions of level `u + 3300` be defined at the point `z`
(`IsGenericAtLevel`), and let the values of the coordinates be theta coordinates of `p`. Then there
are finitely many primes of `k` at which some block of these values has no largest coordinate. At
any other prime `𝔭` the functions of level `u + 300` with `𝔭`-integral values have poles along
`blockBoundary`: each valuation ring in that set omits one of them (`HasPolesAlong`). The levels are
those of `SubvarietiesHaveFormRatio.of_forall_isGenericAtLevel`. -/
theorem meetsBoundaryOnlyAt_blockBoundary {K : Type} [Field K] [Algebra k K] {C : Finset k}
    {X : AffineModel k K (Option β × ThetaChar α 4) C} {z u}
    (tame : X.IsGenericAtLevel 𝒮 u (u + 3300) z)
    (hx : Proportional (M.thetaCoord p) (algebraMap k ℂ ∘ z ∘ X.x)) :
    X.MeetsBoundaryOnlyAt 𝒮 (u + 300) (blockBoundary X.x) z
      (valuationRing ⁻¹' blockBoundary (z ∘ X.x)) := by
  -- Let `𝔭` be another prime (`off`), and let `O` contain the small functions with `𝔭`-integral
  -- values (`mem`). We show that `O` is off the boundary. Each block `o` of values has a largest
  -- coordinate `e`, and the ratios to it are such functions.
  refine ⟨finite_preimage_blockBoundary hx, fun 𝔭 off O mem ↦ not_not.2 fun o ↦
    show ∃ e, InChart X.x (o, e) O from ?_⟩
  obtain ⟨e, ne, integral⟩ : ∃ e, InChart (z ∘ X.x) (o, e) (valuationRing 𝔭) := not_not.1 off o
  have small (l) : X.x l / X.x (o, e) ∈ X.smallFunctions 𝒮 (u + 300) := by small [tame.x_mem]
  have value (l) : 𝔭.valuation k (z (X.x l / X.x (o, e))) ≤ 1 := by
    rw [tame.map_div (tame.x_mem l) (tame.x_mem _)]
    exact integral l
  exact ⟨e, fun zero ↦ ne (by simp [zero]), fun l ↦ mem ⟨small l, value l⟩⟩

include hσ h hV numbers

omit [NumberField k] in
open Set in
/-- **The cone over a fibre is constructible, of bounded size.** Let `k` contain the algebraic
numbers of size `σ s`, and let `r` be homogeneous coordinates, in a set `C ⊆ k`, of a point of the
pure Shimura variety. The fibre of `V` over this point has as its cone the vectors `w` of theta
coordinates with `w ⊗ r` in the cone over `V`. Let `g = 𝒮 u = ack 5 u` be at least `σ (s + 6)`.
Whether `w` lies in the cone depends only on which polynomials of size `g` vanish at `w`
(`IsConstructibleOfSize`); their constants are the numbers in `k` that have an equation of size `g`
over `C`. -/
theorem ConstantsLE.isConstructibleOfSize_fibre {C : Set k} {r : _ → k} (r_mem : ∀ i, r i ∈ C) {u}
    (le : σ (s + 6) ≤ 𝒮 u) :
    IsConstructibleOfSize (𝒮 u) (algebraMap k ℂ '' smallPolyRoots (𝒮 u) C)
      {w | segreProduct w (algebraMap k ℂ ∘ r) ∈ 𝒯.model.cone V} := by
  -- The set `T` of these roots contains the algebraic numbers of size `σ s`, and the `r i`.
  set T := algebraMap k ℂ '' smallPolyRoots (𝒮 u) C
  have small_mem : smallPolyRoots (σ s) ∅ ⊆ T := by
    intro a small
    lift a to k using numbers small
    refine ⟨a, (map_mem_smallPolyRoots_iff (algebraMap k ℂ).injective).1 ?_, rfl⟩
    exact smallPolyRoots_mono (by small) (empty_subset _) small
  have constants : range (algebraMap k ℂ ∘ r) ⊆ T :=
    range_subset_iff.2 fun j ↦ ⟨_, mem_smallPolyRoots_of_mem (r_mem j), rfl⟩
  -- The cone over `V` is cut out of the cone over the whole model, so it is constructible over `T`.
  have absorbs := hσ.id_of_ack
  have cut : 𝒯.model.IsCutOut T (σ (s + 1)) V := hV.mono small_mem (by small)
  have cone : IsConstructibleOfSize (σ (s + 3)) T (𝒯.model.cone V) :=
    cut.isConstructibleOfSize_cone (by small [h.card_le])
      ((h.isConstructibleOfSize_cone hσ (small_mem h.pure.ζ_mem_smallPolyRoots)).mono (by small))
  -- So is its fibre over `r`.
  simp only [← segreProduct_comp_swap (x := algebraMap k ℂ ∘ r)]
  exact (cone.preimage_segreProduct constants Prod.swap).mono le

include optimal hp

open AffineModel Set in
/-- **Subvarieties of a fibre have nonconstant ratios of forms.** Let `σ s` bound the constants of
`𝒯` and the equations of `V`, and let `k` contain the algebraic numbers of size `σ s`. Let `x` be
theta coordinates in `k` of the optimal point `p`, with `x i = 1`, and let the finite set `C ⊆ k`
include coordinates `r` of the pure point below `p`. Take a subvariety of positive dimension through
`x`, with equations of bounded degree and height over a finite set `C' ⊇ C`, that has no proper
subvariety through `x` with such equations for a larger bound. Then
it has two pluricanonical forms, of bounded degree and height, with a nonconstant ratio. The forms
have logarithmic poles where a block of coordinates vanishes (`blockBoundary`).
`SubvarietiesHaveFormRatio` gives the bounds, which start from the size `σ (s + 6)` of the equations
of the fibre. -/
theorem ConstantsLE.subvarietiesHaveFormRatio {x : Option β × ThetaChar α 4 → k}
    (hx : Proportional (M.thetaCoord p) (algebraMap k ℂ ∘ x)) {i} (one : x i = 1)
    {r : _ → k} (hr : Proportional (𝒯.pureTower.baseModel.θ p.y) (algebraMap k ℂ ∘ r))
    {C : Finset k} (r_mem : ∀ i, r i ∈ C) :
    SubvarietiesHaveFormRatio (σ (s + 6)) C x (valuationRing ⁻¹' blockBoundary x) := by
  -- The addition formula of the theta functions is defined over `k`.
  obtain ⟨Γ, F, formula⟩ := (M.τ p.y).exists_isAdditionFormula (fieldOfModuli_le hp.pure)
  -- Let `x` be the point `z` of a variety `X` with coordinates of level `u` (size `𝒮 u`), and let
  -- all functions of level `u + 3300` be defined at `z` (`tame`). At level `u + 300` we need a
  -- boundary `Δ` met only at bad primes, and a nonconstant ratio. `small` compares levels.
  refine .of_forall_isGenericAtLevel fun u (size_le : σ (s + 6) ≤ 𝒮 u) C' (subset : C ⊆ C') K _ _
    X z (tame : X.IsGenericAtLevel 𝒮 u (u + 3300) z) (hom : IsAlgHomOn k z z.domain)
    (point : z ∘ X.x = x) (pos : 0 < X.n) ↦ ?_
  subst point
  -- The functions of level `u + 30`, enough to test constructible sets of size `𝒮 u`, generate
  -- the ring `R` of an affine neighbourhood of `z`. It contains the coordinates `ξ`.
  let R := Algebra.adjoin k (X.smallFunctions 𝒮 (u + 30))
  have : Algebra.FiniteType k R := .adjoin_of_finite (toFinite _)
  have regular : X.smallFunctions 𝒮 (u + 30) ⊆ R := Algebra.subset_adjoin
  have domain : R ≤ hom.subalgebra := Algebra.adjoin_le (tame.generic.mono (by small) le_rfl)
  let z' : ComplexPoint k R := (Algebra.ofId k ℂ).comp (hom.toAlgHom domain)
  let ξ (i) : R := ⟨X.x i, regular (by small [tame.x_mem])⟩
  -- The cone over the fibre is a small constructible set, and points of `R` lie in the same such
  -- sets. So all points `φ` lie in the fibre, since `z` does, and no vector field moves them along
  -- parabolas.
  have fibre : IsConstructibleOfSize (𝒮 u) (algebraMap k ℂ '' smallPolyRoots (𝒮 u) C')
      {w | segreProduct w (algebraMap k ℂ ∘ r) ∈ 𝒯.model.cone V} :=
    h.isConstructibleOfSize_fibre hσ hV numbers (fun j ↦ subset (r_mem j)) size_le
  have at_z : segreProduct (z' ∘ ξ) (algebraMap k ℂ ∘ r) ∈ 𝒯.model.cone V :=
    ⟨p, optimal.mem, hx.segreProduct hr⟩
  have in_fibre (φ : ComplexPoint k R) :
      segreProduct (φ ∘ ξ) (algebraMap k ℂ ∘ r) ∈ 𝒯.model.cone V :=
    tame.comp_mem tame.absorbs fibre z' φ regular rfl at_z
  have unruled : IsNotRuledByParabolas k X.x ((M.τ p.y).unitaryThetaVector 4) :=
    isNotRuledByParabolas (x := ξ) hV.isClosed hr X.adjoin_x in_fibre z' hx optimal
      (Subtype.ext (tame.x_eq_one one))
  -- Two forms have a nonconstant ratio, so the ratios of small forms are not all constant.
  let Δ := blockBoundary X.x
  have avoids := meetsBoundaryOnlyAt_blockBoundary tame hx
  obtain ⟨g, hg, g', hg', moves : g' / g ∉ algebraicClosure k K⟩ :=
    unruled.exists_mem_pluriforms_div_notMem_algebraicClosure formula X.basis pos
  have ratio : ¬ X.tensorRatios 𝒮 (u + 300) Δ X.parameters 0 ⊆ algebraicClosure k K :=
    (tame.mono le_self_add).not_tensorRatios_subset_algebraicClosure absorbs_ack
      avoids.hasPolesAlong (by small) (.of_mem (div_mem_fieldOfRatios hg' hg))
      (mt mem_algebraicClosure_iff.2 moves)
  exact ⟨Δ, avoids, ratio⟩

include mass

/-- **An inequality of Szpiro type, mixed case.** An optimal point `p` of `V` defined over `k` has
height at most `c (t + 6 d + d ^ c)`, with `d = [k : ℚ]` and the effective constant
`c = σ (s + 100)`. Here `t` bounds the mass, a normalised sum of logarithms of primes, of the places
at which `k` is ramified or `p` reduces into the boundary. The term `σ s` of the fast growing
sequence `σ` bounds the degrees and heights in the data of `𝒯` (`ConstantsLE`) and in the equations
of `V` (`HasEquationsOfSize`), and `k` contains the algebraic numbers whose degree and height it
bounds. -/
theorem ConstantsLE.height_le_of_isOptimalPoint :
    𝒯.model.height p ≤ σ (s + 100) * (t + 6 * finrank ℚ k + finrank ℚ k ^ σ (s + 100)) := by
  -- Take coordinates `r` of the pure point and `x` of `p` in `k`, and the primes `S` of the
  -- boundary.
  classical
  have absorbs := hσ.id_of_ack
  obtain ⟨r, j, r_one, hr⟩ :=
    hp.pure.hasRatiosIn.exists_proportional (𝒯.pureTower.baseModel.ne_zero p.y hp.mem)
  obtain ⟨x, i, x_one, hx⟩ := hp.hasRatiosIn_coord.exists_proportional coord_ne_zero
  let S := valuationRing ⁻¹' blockBoundary x
  -- The second factor `E` bounds the count of these primes together with each error term. The
  -- height `H` of the pure point is linear in it.
  set E := t + 6 * finrank ℚ k + (finrank ℚ k : ℝ) ^ σ (s + 100)
  have error {u} (le : u ≤ s + 100) : truncatedCount S + degreeDiscrError k (σ u) ≤ E := by
    grw [degreeDiscrError_mono k (σ.mono le), degreeDiscrError_le]
    linarith [truncatedCount_add_log_rootDiscr_le mass hx]
  have E_nonneg : 0 ≤ E :=
    (add_nonneg truncatedCount_nonneg (zero_le_one.trans (one_le_degreeDiscrError ..))).trans
      (error le_rfl)
  let H := absLogHeight (𝒯.pureTower.baseModel.θ p.y)
  have pure_le : H ≤ σ s * E := by
    grw [← error le_self_add, ← truncatedCount_nonneg, zero_add]
    exact h.pure.hasSzpiroBound k ⟨_, hp.mem⟩ hp.pure.hasRatiosIn
  -- Induct on the subvarieties of the fibre, with the `r i` as constants.
  have few : Nat.card (Option β × ThetaChar α 4) + (Finset.univ.image r).card ≤ σ (s + 6) := by
    have coords : Fintype.card (Option β × ThetaChar α 4) ≤ σ s :=
      (Fintype.card_le_of_surjective _ Prod.fst_surjective).trans h.card_le
    grw [Nat.card_eq_fintype_card, Finset.card_image_le]
    small [h.pure.card_le]
  have low : ∀ a ∈ Finset.univ.image r, absLogHeight₁ a ≤ H := by
    simpa [r_one, H, hr.absLogHeight_eq_of_comp] using (absLogHeight₁_div_le_absLogHeight r · j)
  have step : SubvarietiesHaveFormRatio (σ (s + 6)) (Finset.univ.image r) x S :=
    h.subvarietiesHaveFormRatio hσ hV optimal hp numbers hx x_one hr (by simp)
  have fibre_le : affineAbsLogHeight x ≤ σ (s + 26) * (E + H) := by
    grw [← error (u := s + 26) (by omega), add_right_comm]
    exact step.affineAbsLogHeight_le low (hσ.of_ack_le (by norm_num)) few
      (absLogHeight_nonneg _) (by small)
  calc 𝒯.model.height p = absLogHeight x + H := by rw [hp.height_eq, hx.absLogHeight_eq_of_comp]
    _ ≤ σ (s + 26) * (E + σ s * E) + σ s * E := by
      grw [absLogHeight_le_affineAbsLogHeight, fibre_le, pure_le]
    _ = (σ (s + 26) * (1 + σ s) + σ s) * E := by ring
    _ ≤ σ (s + 100) * E := by
      -- The scale grows faster than any polynomial.
      gcongr
      small

end PolarizedMixedDatum.ThetaTower

