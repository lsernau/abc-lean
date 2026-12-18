import Lib.StableReduction.Families.Polarization
import Lib.StableReduction.Stability.Existence
import Lib.Valuation.ZariskiRiemann.GraphClosure

/-!
# An atlas of nodal plane charts over a projective base

This file constructs the charts of a projective family of nodal curves over `ℚ` whose generic fibre
becomes a given pointed curve over `K`. Here `L / K` is a function field of genus `g` in
characteristic zero and `T` is a finite set of marked places. A *polarised chart*
(`PlaneChart.IsPolarised`) is an open part of a plane curve on which the curve has at worst nodes,
and its coordinates are ratios of sections of a power of the
logarithmic dualising sheaf `ω(T)`. A *polarised atlas* consists of coordinates `r` for the base and
finitely many polarised charts that contain the centres of all valuation rings over `ℚ`. Twisted by
a power of the `r`, the sections of one chart are regular on all others.

If `K` is algebraically closed and `2 g - 2 + #T > 0`, an atlas exists (`nonempty_polarisedAtlas`).
Stable reduction gives a chart at each valuation ring, and finitely many suffice because the
Zariski–Riemann space of `L` is compact. Finitely many elements of `K` define these charts and write
the sections of each on the others, and the base is the closure of the point with these coordinates
in a product of projective lines. `Families.Realization` studies the closure of the curve.

Reference: Temkin, Stable modification of relative curves, 2010, §1; cf. Theorem 1.5.
-/

open Filter IsLocalRing Module FunctionField

noncomputable section

namespace Curve

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [IsFunctionField K L]

/-- The data from which a projective family of nodal curves with the generic fibre `L` (after
extension to `K`) and the
marked points `T` is built. The base is the closure of a point `r` of a projective space over `ℚ`.
Finitely many charts `γ` cover the family, each an open part of a plane curve `G(φ, z) = 0` above a
standard chart `r (j γ) ≠ 0` of the base. Each has a section `e γ · (λ γ)ᵏ` of `ω(T)ᵏ`, where
`λ γ = dφ / (φ G_Y)`. It generates on `γ` (`IsPolarised`), and its product with a power of `r (j γ)`
is regular on all charts. -/
structure PolarisedAtlas (T : Finset (Place K L)) where
  /-- The index set of the charts. -/
  ι : Type
  /-- The index set of the tuple `r`. -/
  κ : Type
  [finite_ι : Finite ι]
  [finite_κ : Finite κ]
  /-- The homogeneous coordinates of the base. -/
  r : κ → K
  r_ne_zero b : r b ≠ 0
  /-- The chart `γ` lies above the locus `r (j γ) ≠ 0`. -/
  j : ι → κ
  /-- The plane chart of the curve with a given index. -/
  planeChart : ι → PlaneChart K L
  /-- The degree `k` of the sections. -/
  degree : ℕ
  /-- The polarising section of the chart `γ` is `e γ · (λ γ)ᵏ`. -/
  e : ι → L
  /-- Each chart is polarised over the ring of the ratios `r b / r (j γ)`. -/
  isPolarised γ : (planeChart γ).IsPolarised (chart ℚ r (j γ)) T degree (e γ)
  /-- The exponent `N` of the twist by the line bundle `𝓛` that `r` generates. -/
  twist : ℕ
  /-- The products of the section of a chart `γ'` with the coordinates of `γ'` and with
  `r (j γ') ^ N` are regular multiples of `r (j γ) ^ N · (λ γ)ᵏ` on each chart `γ`. So they are
  global sections of `ω(T)ᵏ ⊗ 𝓛ᴺ`. -/
  twisted γ γ' i : algebraMap K L (r (j γ') / r (j γ)) ^ twist *
    (e γ' * formRatio (planeChart γ').model.logForm (planeChart γ).model.logForm ^ degree *
      (planeChart γ').coord i) ∈ (planeChart γ).ring (chart ℚ r (j γ))
  /-- Every valuation ring of `L` that contains `ℚ` contains the ring of some chart. -/
  cover (U : ValuationSubring L) : U.IsOver ℚ →
    ∃ γ, ((planeChart γ).ring (chart ℚ r (j γ)) : Set L) ⊆ U

variable {T : Finset (Place K L)}

namespace PolarisedAtlas

attribute [instance] finite_ι finite_κ

variable (A : PolarisedAtlas T) (γ : A.ι)

/-- One of the charts, fixed once: it contains the generic point, as all charts do. -/
def γ₀ : A.ι := (A.cover ⊤ ValuationSubring.isOver_top).choose

/-- The coordinate ring of the affine open set of the base below the chart `γ`. -/
abbrev base : Subalgebra ℚ K := chart ℚ A.r (A.j γ)

/-- The coordinate ring of the chart `γ`: it is generated over the base ring by the two plane
coordinates and the inverse of the function `denom` of the plane chart. -/
abbrev ring : Subalgebra (A.base γ) L := (A.planeChart γ).ring (A.base γ)

end PolarisedAtlas

/-! ### Existence of an atlas -/

omit [IsAlgClosed K] [IsFunctionField K L] in
/-- **Functions extend after a twist from the base.** Let `c` be a plane chart over the standard
chart `r x ≠ 0`, and let `z` be regular on its part above `r x' ≠ 0`: a polynomial in the
coordinates of `c` and in a set `B` of functions on `r x' ≠ 0`. Then `(r x' / r x)ᴺ z` is regular on
`c` for all large `N` (compare Hartshorne, Algebraic Geometry, II.5.14). -/
theorem PlaneChart.eventually_pow_mul_mem_ring (c : PlaneChart K L) {κ : Type} {r : κ → K}
    {x x' : κ} (ne : r x' ≠ 0) {B : Set K} (hB : B ⊆ chart ℚ r x') {z : L}
    (hz : z ∈ Algebra.adjoin (chart ℚ r x) (algebraMap K L '' B ∪ .range c.coord)) :
    ∀ᶠ N in atTop, algebraMap K L (r x' / r x) ^ N * z ∈ c.ring (chart ℚ r x) := by
  -- The functions that a power of `f = r x' / r x` takes into the ring of `c` form a ring `C`. It
  -- contains the `r b / r x'`, hence `B`.
  set f := algebraMap K L (r x' / r x)
  set R := c.ring (chart ℚ r x)
  have ratio (b) : algebraMap K L (r b / r x) ∈ R := R.algebraMap_mem ⟨_, div_mem_chart r b x⟩
  let C := R.saturation (.powers f) (Submonoid.powers_le.2 (ratio x'))
  have base (b) : algebraMap K L (r b / r x') ∈ C := ⟨f, Submonoid.mem_powers f, by
    simpa [f, mul_comm, div_mul_div_cancel₀, ne] using ratio b⟩
  have constants : chart ℚ r x' ≤ (C.restrictScalars ℚ).comap (IsScalarTower.toAlgHom ℚ K L) :=
    chart_le_iff.2 base
  have ring : R ≤ C := Subalgebra.le_saturation
  have generators : algebraMap K L '' B ∪ .range c.coord ⊆ C := Set.union_subset
    (Set.image_subset_iff.2 (hB.trans constants)) (Algebra.subset_adjoin.trans ring)
  obtain ⟨_, ⟨n, rfl⟩, mem⟩ := Algebra.adjoin_le generators hz
  filter_upwards [eventually_ge_atTop n] with N le
  rw [← pow_sub_mul_pow f le, mul_assoc]
  exact mul_mem (pow_mem (ratio x') _) mem

variable (hg : 2 < 2 * genus K L + T.card)
include hg

/-- If `2 g - 2 + #T > 0`, finitely many polarised charts contain the centres of all valuation rings
over `ℚ`. Precisely, there are plane charts `c i` and finite sets `B i ⊆ K` such that `c i` is
polarised (`IsPolarised`), in one degree `k` and by a section with the coefficient `e i`, over
every subring that contains `B i`, and every valuation ring of
`L` that contains `ℚ` contains `B i` and the coordinates of `c i` for some `i`. -/
theorem exists_finite_isPolarised :
    ∃ (I : Type) (_ : Fintype I) (c : I → PlaneChart K L) (B : I → Finset K) (k : ℕ) (e : I → L),
    (∀ i (R : Subring K), ↑(B i) ⊆ (R : Set K) → (c i).IsPolarised R T k (e i)) ∧
    ∀ U : ValuationSubring L, U.IsOver ℚ →
      ∃ i, ↑(B i) ⊆ algebraMap K L ⁻¹' U ∧ .range (c i).coord ⊆ (U : Set L) := by
  -- Take a chart of the stable model over `U ∩ K`. It is polarised over the nearby rings.
  have exists_chart (U : {U : ValuationSubring L // U.IsOver ℚ}) :
      ∃ (c : PlaneChart K L) (k : ℕ) (e : L), .range c.coord ⊆ (U.1 : Set L) ∧
        ∀ᶠ R : Subring K in (U.1.comap (algebraMap K L)).toSubring.zariskiNhds,
          c.IsPolarised R T k e := by
    have := ValuationSubring.charZero_residueField_of_ratCast_mem _ (U.2.comap K)
    obtain ⟨M, hM⟩ := exists_isStable (U.1.comap (algebraMap K L)) T hg
    obtain ⟨b, hb, centre⟩ := M.exists_point_subset (U := U) Subtype.property
    obtain ⟨c, k, e, hc, subset⟩ := hM.exists_isPolarised hb
    exact ⟨c, k, e, subset.trans centre, hc.eventually hM.toIsSemistable⟩
  choose c k e near using exists_chart
  -- By compactness the charts of finitely many rings `U i` suffice.
  obtain ⟨I, _, U, B, valid, cover⟩ := exists_finite_of_eventually
    (p := fun U R ↦ (c U).IsPolarised R T (k U) (e U))
    (fun U ↦ Set.finite_range (c U).coord) fun U hU ↦ ⟨⟨U, hU⟩, near _⟩
  -- Raise each section to the product of the other degrees.
  classical
  refine ⟨I, inferInstance, c ∘ U, B, ∏ i, k (U i),
    fun i ↦ e (U i) ^ ∏ j ∈ Finset.univ.erase i, k (U j), fun i R hR ↦ ?_, cover⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (valid i R hR).pow
    (Finset.prod_ne_zero_iff.2 fun j _ ↦ (valid j ⊤ (by simp)).degree_ne_zero)

/-- **Existence of an atlas.** A pointed curve with `2 g - 2 + #T > 0` over an algebraically closed
field of characteristic zero has a polarised atlas: the finitely many nodal plane charts, above
standard charts of a projective base, from which a family of nodal curves is glued. -/
theorem nonempty_polarisedAtlas : Nonempty (PolarisedAtlas T) := by
  -- Take finitely many charts `c i`, each defined over a finite set `B i` of constants. Let `z i j`
  -- be the products of the section of `c j` with its coordinates, written on `c i`.
  obtain ⟨I, _, c, B, k, e, polarised, exists_chart⟩ := exists_finite_isPolarised hg
  let z (i j l) := e j * formRatio (c j).model.logForm (c i).model.logForm ^ k * (c j).coord l
  -- Call a ring `R` a base for `c i` if it contains `B i` and each `z i j` is a polynomial over `R`
  -- in `B j` and the coordinates of `c i`.
  let IsBase (i) (R : Subring K) := ↑(B i) ⊆ (R : Set K) ∧
    ∀ j l, z i j l ∈ Algebra.adjoin R (algebraMap K L '' B j ∪ .range (c i).coord)
  -- A valuation ring `O` that contains `B i` is one, as both charts are polarised over the
  -- valuation ring `W = O[B j]`.
  have isBase (i) (O : ValuationSubring K) (hO : O.IsOver ℚ) (hi : (B i : Set K) ⊆ O) :
      IsBase i O.toSubring := by
    refine ⟨hi, fun j l ↦ ?_⟩
    have le : O.toSubring ≤ (Algebra.adjoin O.toSubring (B j : Set K)).toSubring :=
      fun a ha ↦ algebraMap_mem (Algebra.adjoin _ _) (⟨a, ha⟩ : O.toSubring)
    let W := O.ofLE _ le
    have := W.charZero_residueField_of_ratCast_mem fun q ↦ le (hO q)
    have regular : z i j l ∈ (c i).ring W :=
      (polarised i _ (hi.trans le)).mul_mem_ring (polarised j _ Algebra.subset_adjoin) l
    rwa [Algebra.adjoin_algebraMap_image_union_eq_adjoin_adjoin]
  -- The rings near a base are bases, as only finitely many constants are involved.
  have near (i R) (hR : IsBase i R) : ∀ᶠ R' in R.zariskiNhds, IsBase i R' := by
    simp only [IsBase, Set.subset_def, Finset.mem_coe, eventually_and, eventually_all,
      eventually_all_finset]
    exact ⟨fun _ mem ↦ R.eventually_mem (hR.1 mem), fun j l ↦ R.eventually_mem_adjoin (hR.2 j l)⟩
  -- So enough standard charts `x` of some model of `K` are bases. Take the `c i` above these.
  obtain ⟨κ, _, r, r_ne_zero, covered⟩ :=
    exists_chart_of_eventually (fun i ↦ Set.finite_range (c i).coord) fun U hU ↦ by
      obtain ⟨i, constants, coord⟩ := exists_chart U hU
      exact ⟨i, coord, near i _ (isBase i _ (hU.comap K) constants)⟩
  let ι := Σ i, {x // IsBase i (chart ℚ r x).toSubring}
  -- One twist `N` serves for all pairs of them.
  obtain ⟨N, twisted⟩ : ∃ N : ℕ, ∀ (γ γ' : ι) l,
      algebraMap K L (r γ'.2 / r γ.2) ^ N * z γ.1 γ'.1 l ∈ (c γ.1).ring (chart ℚ r γ.2) := by
    refine Eventually.exists (f := atTop) ?_
    simp only [eventually_all]
    rintro ⟨i, x, -, polynomial⟩ ⟨j, x', defined, -⟩ l
    exact (c i).eventually_pow_mul_mem_ring (r_ne_zero x') defined (polynomial j l)
  refine ⟨{
    ι, κ, r, r_ne_zero, twisted
    degree := k
    twist := N
    j γ := γ.2
    planeChart γ := c γ.1
    e γ := e γ.1
    isPolarised := fun ⟨i, _, defined, _⟩ ↦ polarised i _ defined
    cover U hU := ?_ }⟩
  -- The ring `U` contains the coordinates of some `c i` and a chart `x` that is a base for it.
  obtain ⟨i, x, coord, constants, base⟩ := covered U hU
  exact ⟨⟨i, x, base⟩, (adjoin_subset_iff constants).2 coord⟩

end Curve
