import Lib.Elimination.Specialization.Irreducible
import Lib.Hermitian.IntegralModel.AffineChart
import New.Period.IntegralModel.GoodPrimes.Smooth

/-!
# The special fibre at a large prime is integral

This file shows that the lowest model of a Shimura variety has an integral reduction at large
primes. Setting: `T` is a canonical tower (the congruence covers of an arithmetic quotient,
the *lowest model*) over a Hermitian datum `D` (a Lie algebra `𝔤` over `ℤ` with a base point of its
symmetric domain). The modular forms `θ_i` embed the lowest model in projective space, and `Λ` is
the valuation ring of a `p`-adic place `v` in its field of definition. The algebra `𝔤` is
quasi-split at every prime, and the data are bounded by a term `σ s` of a fast increasing sequence
(`IsSmall`). *Size* `g` means degree at most `g` and height about `2 ^ g` at most; *small* means of
size `σ (s + c)`, and *large* above `σ (s + c)`, for explicit constants `c`.

Main result: a place of the function field is a Gauss place, one over the generic point modulo a
large `p`, if its centre on a chart `θ_(J 0) ≠ 0` (`WronskianChart`) has full dimension
in the special fibre (`IsSmall.isGaussPlace`). For by the Bertini–Noether theorem this centre
specialises to all points modulo `p`, and the charts are étale, so their fibres are reduced. A
polynomial of small degree vanishes on the special fibre if it vanishes modulo `p` at the *test
points*, the translates of the base point by Hecke maps of small denominator
(`IsSmall.valuation_lt_of_forall_hecke`). The number of independent forms of degree `(dim + 1) c`,
`c ≠ 0`, that the deck maps fix is at most a small multiple of `c ^ dim`
(`IsSmall.not_linearIndependent`). `GoodPrimes.Main` uses them.

Reference: cf. Grothendieck, EGA IV, 1966, §9; qualitative: Bakker, Shankar, Tsimerman, arXiv
2405.12392, 2024.
-/

open IsLocalRing MvPolynomial PadicPlace Size
open Matrix hiding map

noncomputable section

/-- On the chart `X b = 1` a polynomial agrees with a form of the same degree. -/
theorem MvPolynomial.aeval_homogenize_id {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A]
    {b : ι} {P : MvPolynomial ι R} {y : ι → A} (one : y b = 1) :
    aeval y (homogenize b id P.totalDegree P) = aeval y P := by
  simp [aeval_homogenize (x := y) le_rfl, one]

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {σ : GrowthScale}
  {s t j : ℕ} {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {g : D.rationalGroup} {b : T.κ}
  {η : T.Point ℂ} {I : T.WronskianChart} {P : MvPolynomial T.κ (T.baseRing v)}

local notation "Λ" => T.baseRing v
local notation "𝕜" => PadicPlace.Residue v
local notation "π" => algebraMap Λ 𝕜
local notation "𝓘" => MvPolynomial.vanishingIdeal ℂ (Model.cone T.baseModel)

/-- The ideal of the cone is prime, by the identity theorem. -/
instance : (𝓘).IsPrime := T.baseModel.isImmersed_cone.isPrime_vanishingIdeal

/-- Let `𝓘` be the ideal of complex polynomials that vanish on the cone, the nonzero multiples of
the vectors `θ(y)` for `y` in the domain, and let `N` be the dimension of the domain. Every zero of
`𝓘` in an extension field has transcendence degree at most `N + 1` over `ℂ` (`ZerosDimLE`). -/
theorem zerosDimLE_cone : ZerosDimLE 𝓘 (D.dim + 1) := by
  -- The `N + 2` modular forms `θ_(c i)` satisfy a homogeneous relation `P` on the domain.
  refine zerosDimLE_of_rename_mem fun c ↦ ?_
  obtain ⟨_, _, disc⟩ := D.exists_discrLE
  obtain ⟨P, ne, form, root : ∀ y ∈ D.domain, eval (T.θ y ∘ c) P = 0⟩ :=
    exists_isHomogeneous_eval_eq_zero disc (by simp)
      fun i ↦ ‹T.IsCanonical›.mem_automorphicForms (c i)
  -- A form vanishes on the cone if it vanishes at the points `θ(y)`.
  have vanishes : ∀ y ∈ D.domain, eval (T.θ y) (rename c P) = 0 := by simpa [eval_rename]
  exact ⟨P, ne, form.rename_isHomogeneous.mem_vanishingIdeal_coneOver_iff.2 vanishes⟩

/-! ### The test points

Below, `ζ g` is the translate of the base point by the Hecke map of a rational element `g`. -/

local notation:max "ζ " g:max => Point.translate T.basePoint (Symmetry.hecke T g)

/-- The coordinates of the test point `ζ g` are the values at the base point of the forms
`θ_i ∣ g⁻¹`. -/
theorem basePoint_translate_coord (g : D.rationalGroup) (i : T.κ) :
    ζ g (T.coord i) = D.heckeValue T.weight (T.θ · i) g⁻¹.1 := by
  -- Evaluate `g • θ_i = θ_i ∣ g⁻¹` at the point of the cone over the base point.
  rw [Point.translate_apply, Symmetry.hecke_smul]
  simpa [heckeValue] using! hasValues_inv_smul_coord g⁻¹ i (D.basePoint, 1)

namespace IsSmall

variable (hT : T.IsSmall σ s)
include hT

/-- For `s ≤ t`, the ratios of the coordinates of the translate of the base point by a Hecke map of
denominator at most `σ t` are algebraic numbers of size `σ (t + 10 ^ 4)`. -/
theorem hasRatiosIn_smallPolyRoots (ht : s ≤ t) (small : g.1 ∈ D.autDenLE (σ t)) :
    HasRatiosIn (smallPolyRoots (σ (t + 10 ^ 4)) ∅) (ζ g <| T.coord ·) := by
  have coord (i) : ζ g (T.coord i) ∈ smallPolyRoots (σ (t + 3000)) ∅ := by
    rw [basePoint_translate_coord]
    exact hT.isSmall_baseModel.heckeValue_mem_smallPolyRoots ht (inv_mem_autDenLE small)
      (by small [hT.absorbs.id_of_ack]) i
  exact fun i j ↦ mem_smallPolyRoots_of_le (div_mem_smallPolyRoots (coord i) (coord j)) (by omega)

/-- **The test points detect forms of small degree.** Translate the base point by the Hecke maps of
denominator at most `σ (s + 2000)`, a round bound for the estimates in the proof. A complex form of
degree at most `σ s` vanishes on the cone over the model if it vanishes at those translates whose
coordinate `θ_b` can be scaled to `1`. -/
theorem mem_vanishingIdeal_of_forall_hecke (hj : j ≤ σ s) {G : MvPolynomial _ ℂ}
    (hG : G.IsHomogeneous j)
    (zero : ∀ g : D.rationalGroup, g.1 ∈ D.autDenLE (σ (s + 2000)) → ∀ η, (ζ g).IsMultiple η →
      η (T.coord b) = 1 → eval (η <| T.coord ·) G = 0) : G ∈ 𝓘 := by
  -- The translates detect the forms of degree `j + 1`, so those with `θ_b ≠ 0` detect degree `j`.
  have model := hT.isSmall_baseModel
  let W := D.autDenLE (σ (s + 920))
  have detects :
      D.DetectsForms (D.automorphicForms T.Γ (T.weight * (j + 1))) (T.weight * (j + 1)) W :=
    model.detectsForms_mul model.dimAbsorbs model.index_le model.weight_le (by small)
  have nodes : D.DetectsForms (D.automorphicForms T.Γ (T.weight * j)) (T.weight * j)
      {w ∈ W | D.heckeValue T.weight (T.θ · b) w ≠ 0} :=
    detects.sep_ne_zero (model.mem_automorphicForms b) (model.restrict_ne_zero b)
  -- Apply this to the modular form `G(θ)`. Its value at `w` is `G` of the values of the `θ_i`.
  have form : (fun y ↦ eval (T.θ y) G) ∈ D.automorphicForms T.Γ (T.weight * j) :=
    mul_comm j _ ▸ hG.eval_mem_graded model.mem_automorphicForms
  refine hG.mem_vanishingIdeal_coneOver_iff.2 fun y hy ↦
    congrFun (nodes _ form fun w ⟨small, ne⟩ ↦ ?_) ⟨y, hy⟩
  refine (slash_eval hG ..).trans ?_
  lift w to D.rationalGroup using small.1 with g
  -- The values at `g` are the coordinates of the translate `ζ g⁻¹`. Scale it to `θ_b = 1`.
  have coord (i) : D.heckeValue T.weight (T.θ · i) g = ζ g⁻¹ (T.coord i) := by
    rw [basePoint_translate_coord, inv_inv]
  simp only [Pi.one_apply, mul_one, coord] at ne ⊢
  obtain ⟨η, multiple, one⟩ := Point.exists_isMultiple_coord_eq_one ne
  obtain ⟨c, -, scale⟩ := multiple.symm
  have value := zero g⁻¹ (autDenLE_mono (by small) (inv_mem_autDenLE small)) η multiple one
  simp only [scale 1 _ (isHomogeneous_coord _)]
  simpa [value, Pi.smul_def] using hG.eval_smul c (η <| T.coord ·)

variable (large : σ (s + 10 ^ 6) < p)
include large

/-- **A test point is integral.** Let `p > σ (s + 10 ^ 6)`. Let `η` be the translate of the base
point by a Hecke map of denominator at most `σ (s + 2000)`, scaled to `θ_b = 1`. Its coordinates `a`
are algebraic numbers of size `σ (s + 2000 + 10 ^ 4)` that are integral at `v`, and `η` takes `P(θ)`
to `P(a)` for each polynomial `P` over the valuation ring `Λ` of the field of definition. -/
theorem exists_apply_aeval_eq (small : g.1 ∈ D.autDenLE (σ (s + 2000)))
    (multiple : (ζ g).IsMultiple η) (one : η (T.coord b) = 1) :
    ∃ a : T.κ → v.ring, (∀ i, (a i).1 ∈ smallPolyRoots (σ (s + 2000 + 10 ^ 4)) ∅) ∧
      ∀ P : MvPolynomial _ Λ, η (aeval T.coord P) = aeval a P := by
  -- The coordinates are the ratios `θ_i / θ_b` at the translate. They are small, so integral.
  have coords (i) : η (T.coord i) ∈ smallPolyRoots (σ (s + 2000 + 10 ^ 4)) ∅ := by
    rw [multiple.apply_eq_div one (isHomogeneous_coord i)]
    exact hT.hasRatiosIn_smallPolyRoots le_self_add small i b
  let a (i) : v.ring := ⟨_, v.mem_ring_of_mem_smallPolyRoots hT.absorbs.id_of_ack large (coords i)⟩
  -- The translate is a point of the cone, so it fixes the constants.
  have fixes (c : algebraicClosure ℚ ℂ) : η (algebraMap _ _ c) = c := by
    rw [multiple.apply_algebraMap, basePoint, Point.translate_hecke]
    exact Point.ofCone_algebraMap c
  have const : η.toRingHom.comp (algebraMap Λ _) = algebraMap Λ ℂ := RingHom.ext fun _ ↦ fixes _
  exact ⟨a, coords, fun P ↦ by
    rw [P.map_aeval, const]
    exact (P.map_aeval a v.ring.subtype).symm⟩

/-! ### The special fibre is integral -/

/-- **A prime over `p` of a chart is a point of the special fibre.** For `p > σ (s + 10 ^ 6)`, a
prime `𝔮` over `p` of the ring of a chart is given by the polynomials whose reduction vanishes at
some point `z` in an extension of the residue field, and `z` is a zero of the reduced equations of
the cone. -/
theorem exists_aeval_eq_zero_iff_mem (𝔮 : Ideal (I.chartRing v)) [𝔮.IsPrime] (special : ↑p ∈ 𝔮) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra 𝕜 L) (z : T.κ → L),
      (∀ R, aeval z (map π R) = 0 ↔ aeval (I.coordinate v) R ∈ 𝔮) ∧
      ∀ R, map (algebraMap Λ ℂ) R ∈ 𝓘 → aeval z (map π R) = 0 := by
  obtain ⟨L, _, _, z, at_z⟩ :=
    integers.exists_aeval_eq_zero_iff (hT.adjoin_le_inertiaField (v := v) large)
      (𝔮.comap (aeval (I.coordinate v))) (by simpa)
  exact ⟨L, _, _, z, at_z, fun R mem ↦ by simp [at_z, aeval_coordinate_eq_zero mem]⟩

/-- **A polynomial of small degree that vanishes modulo `v` at the test points vanishes on the
special fibre.** Let `p > σ (s + 10 ^ 6)`, and let `P` over `Λ` have degree at most `σ s`. Let
`P(θ)` vanish modulo `v` at each translate of the base point by a Hecke map of denominator at most
`σ (s + 2000)` that can be scaled to `θ_(J 0) = 1`. Then `P(θ / θ_(J 0))`, the value of `P(θ)` at
the generic point `J.ξ` of the chart `J`, vanishes modulo each place `O` of the function field over
the generic point modulo `p` (`IsGaussPlace`). -/
theorem valuation_lt_of_forall_hecke {O} {J : T.WronskianChart} (chart : T.IsGaussPlace v O)
    (degree : P.totalDegree ≤ σ s)
    (tests : ∀ g : D.rationalGroup, g.1 ∈ D.autDenLE (σ (s + 2000)) → ∀ η, (ζ g).IsMultiple η →
      η (T.coord (J 0)) = 1 → v.ring.valuation (η (aeval T.coord P)) < 1) :
    O.valuation (J.ξ (aeval T.coord P)) < 1 := by
  -- Make `P` a form `Q`, and let `G` be the complex counterpart of its reduction: `G` vanishes at
  -- the small points where the reduction does (`points`), and if `G` vanishes on the cone, the
  -- reduction vanishes on the special fibre (`zeros`).
  have hσ := hT.absorbs.id_of_ack
  let Q := homogenize (J 0) id P.totalDegree P
  have form : (map π Q).IsHomogeneous P.totalDegree := (isHomogeneous_homogenize ..).map _
  obtain ⟨G, support : G.support ⊆ (map π Q).support, points : ∀ a : _ → v.ring, _ →
      eval (residue _ ∘ a) (map π Q) = 0 → eval (a · : _ → ℂ) G = 0, zeros⟩ :=
    v.exists_complex_polynomial (s := s + 2000 + 10 ^ 4) hσ (large.trans_le' (σ.mono (by omega)))
      (by small [hT.isSmall_baseModel.card_le])
      (hT.isCutOutBy large (by omega)) zerosDimLE_cone
      (form.totalDegree_le.trans (by small))
  -- A test point has small integral coordinates `a`, where the reduction of `Q` vanishes. So `G`
  -- vanishes at these points, hence on the cone.
  have relation : G ∈ 𝓘 := by
    refine hT.mem_vanishingIdeal_of_forall_hecke (b := J 0) degree
      (form.of_support_subset support) fun g small η multiple one ↦ ?_
    obtain ⟨a, coords, values : ∀ R : MvPolynomial _ Λ, η (aeval T.coord R) = aeval a R⟩ :=
      hT.exists_apply_aeval_eq (v := v) large small multiple one
    have ha (i) : a i = η (T.coord i) := by simpa using (values (X i)).symm
    have lt : v.ring.valuation (aeval a Q).1 < 1 := by
      rw [aeval_homogenize_id (Subtype.ext (by simp [ha, one])), ← values]
      exact tests g small η multiple one
    have zero : eval (residue _ ∘ a) (map π Q) = 0 := by
      rwa [← v.ring.residue_eq_zero_iff_valuation_lt_one, Q.map_aeval, coe_eval₂Hom,
        ← eval_map] at lt
    simpa only [ha] using points a coords zero
  -- So `Q` vanishes at the centre `z` of the place, which is a zero of the reduced equations.
  let 𝔮 := (maximalIdeal O).comap (Subring.inclusion (chart.chartRing_le (J := J)))
  obtain ⟨L, _, _, z, at_z : ∀ R, aeval z (map π R) = 0 ↔ aeval (J.coordinate v) R ∈ 𝔮, z_root⟩ :=
    hT.exists_aeval_eq_zero_iff_mem large 𝔮
      (by simpa [𝔮] using! (O.valuation_lt_one_iff p).2 chart.lt)
  have root : aeval z (map π Q) = 0 := (zeros z_root).1 relation
  rw [← J.coe_aeval_coordinate, ← aeval_homogenize_id J.coordinate_eq_one]
  exact (O.valuation_lt_one_iff _).1 ((at_z Q).1 root)

/-- If `p > σ (s + 10 ^ 6)`, the special fibre meets the chart `I`: the prime `p` is no unit
of the ring of the chart over `Λ`. -/
theorem not_isUnit (I : T.WronskianChart) : ¬ IsUnit (p : I.chartRing v) := fun unit ↦ by
  -- A form that vanishes at all test points of the chart vanishes on the cone. As `1` does not, the
  -- chart contains a test point `η`. Its coordinates `a` are integral.
  obtain ⟨g, small, η, multiple, one⟩ : ∃ g : D.rationalGroup, g.1 ∈ D.autDenLE (σ (s + 2000)) ∧
      ∃ η, (ζ g).IsMultiple η ∧ η (T.coord (I 0)) = 1 := by
    simpa using mt (hT.mem_vanishingIdeal_of_forall_hecke zero_le (isHomogeneous_C _ 1))
      (𝓘).one_notMem
  obtain ⟨a, -, values⟩ := hT.exists_apply_aeval_eq (v := v) large small multiple one
  -- Each function `P(θ)` on the chart has the integral value `P(a)` at `η`.
  have integral (f : I.chartRing v) : ∃ y : v.ring, (f.1, y.1) ∈ evaluationGraph η.toRingHom := by
    obtain ⟨_, P, rfl⟩ := f
    exact ⟨aeval a P, values P ▸ I.ξ_mem_evaluationGraph one _⟩
  -- So evaluation is a ring map to the valuation ring, where `p` is no unit.
  obtain ⟨x : I.chartRing v →+* v.ring, -⟩ :=
    exists_isAbove_of_mem v.ring.subtype_injective integral
  exact (Fact.out : ¬ IsUnit (p : v.ring)) (by simpa using unit.map x)

variable {J : T.WronskianChart} {V : ValuationSubring T.FunctionField}
  (le : J.chartRing v ≤ V.toSubring) (gauss : ∀ P : MvPolynomial _ (T.baseRing v),
    V.valuation (aeval (J.coordinate v ∘ J ∘ .succ) P).1 < 1 ↔ C ↑p ∣ P)
include le gauss

/-- **A form that vanishes at a point of full dimension vanishes on the special fibre.** Let
`p > σ (s + 10 ^ 6)`. Let the valuation ring `V` of the function field contain the ring of the chart
`J`, and let a polynomial in the affine coordinates of `J` vanish modulo `V` just if `p` divides it.
Let `P` over `Λ` be homogeneous, and let `P(θ / θ_(J 0))` vanish modulo `V`. Then for each chart
`I` the function `P(θ / θ_(I 0))` lies in each prime `𝔮` over `p` of the ring of `I`. -/
theorem aeval_mem_of_valuation_lt (𝔮 : Ideal (I.chartRing v)) [𝔮.IsPrime] (special : ↑p ∈ 𝔮)
    (hP : P.IsHomogeneous j) (lt : V.valuation (aeval (J.coordinate v) P).1 < 1) :
    aeval (I.coordinate v) P ∈ 𝔮 := by
  -- The centre `𝔭` and `𝔮` belong to points `y` and `z` over the residue field.
  let 𝔭 := (maximalIdeal V).comap (Subring.inclusion le)
  have mem_iff {a} : V.valuation a.1 < 1 ↔ a ∈ 𝔭 := (V.valuation_lt_one_iff ⟨a, le a.2⟩).symm
  simp only [mem_iff] at gauss lt
  have unramified := hT.adjoin_le_inertiaField (v := v) large
  obtain ⟨L, _, _, y, at_y, y_root⟩ :=
    hT.exists_aeval_eq_zero_iff_mem large 𝔭 (by simpa using gauss p)
  obtain ⟨L', _, _, z, at_z, z_root⟩ := hT.exists_aeval_eq_zero_iff_mem large 𝔮 special
  have first := at_y (X (J 0) - 1)
  have one : y (J 0) = 1 := by simpa [sub_eq_zero] using first
  -- The relations between the affine coordinates are the multiples of `p`, so are stable under
  -- the derivatives.
  have zero_iff (R) : aeval (y ∘ J ∘ .succ) (map π R) = 0 ↔ map π R = 0 := by
    rw [← aeval_rename, ← map_rename, at_y, integers.map_residue_eq_zero_iff unramified, ← gauss]
    simp [aeval_rename]
  have affine : AlgebraicIndependent 𝕜 (y ∘ J ∘ .succ) :=
    integers.algebraicIndependent_of_pderiv Λ fun i R root ↦ by
      simp [← pderiv_map, (zero_iff R).1 root]
  -- Scale `y` by an indeterminate. The new point `t` has the dimension of the cone.
  let ι := IsScalarTower.toAlgHom 𝕜 (Polynomial L) (RatFunc L)
  let t (i) := ι (.X * .C (y i))
  have free : AlgebraicIndependent 𝕜 (t ∘ J) :=
    (AlgebraicIndependent.X_mul_C (x := y ∘ J) affine one).map' (RatFunc.algebraMap_injective L)
  have dim : D.dim < pointDim 𝕜 t := by simpa using! free.card_le_pointDim
  -- It is a zero of the forms that vanish at `y`, so of the reduced equations of the cone.
  have scaled {e} {R : MvPolynomial _ Λ} (hR : R.IsHomogeneous e)
      (zero : aeval y (map π R) = 0) : aeval t (map π R) = 0 := by
    have value := (hR.map π).aeval_monomial_eq y
    rw [← comp_aeval_apply]
    simpa [zero, ← Polynomial.C_mul_X_eq_monomial] using congrArg ι value
  have root (R) (mem : map (algebraMap Λ ℂ) R ∈ 𝓘) : aeval t (map π R) = 0 := by
    have part (e) : map (algebraMap Λ ℂ) (homogeneousComponent e R) ∈ 𝓘 := by
      rw [map_homogeneousComponent]
      exact homogeneousComponent_mem_vanishingIdeal_coneOver mem e
    rw [← R.sum_homogeneousComponent, map_sum, map_sum]
    exact Finset.sum_eq_zero fun e _ ↦
      scaled (homogeneousComponent_isHomogeneous e R) (y_root _ (part e))
  -- As `p` is large for these equations, such a point specialises to each of their roots.
  have hσ := hT.absorbs.id_of_ack
  have equations := hT.isCutOutBy (v := v) large (s.le_add_right 1)
  have specializes : SpecializesOver 𝕜 t z :=
    v.specializesOver_of_le_pointDim hσ (large.trans_le' (σ.mono (by omega)))
      (by small [hT.isSmall_baseModel.card_le]) equations zerosDimLE_cone root dim z_root
  have zero : aeval t (map π P) = 0 := scaled hP ((at_y P).2 lt)
  exact (at_z P).1 (specializes _ zero)

/-- **The special fibre is integral.** Let `p > σ (s + 10 ^ 6)`. Let the valuation ring `V` of the
function field contain the ring of the chart `J` and induce the Gauss norm on the polynomials in the
affine coordinates. Then on each chart its centre consists of the multiples of `p`. -/
theorem isGaussPlace : T.IsGaussPlace v V := by
  -- The first coordinate of a chart `I` lies in no prime `𝔮` of this chart, so it is a unit at `V`.
  have unit (I : T.WronskianChart) : V.valuation (J.ξ (T.coord (I 0))) = 1 := by
    obtain ⟨𝔮, _, special⟩ := exists_max_ideal_of_mem_nonunits (hT.not_isUnit (v := v) large I)
    refine (V.valuation_le_one ⟨_, le (J.coordinate v _).2⟩).eq_of_not_lt fun lt ↦ 𝔮.one_notMem ?_
    simpa using
      hT.aeval_mem_of_valuation_lt large le gauss 𝔮 special (isHomogeneous_X Λ (I 0)) (by simpa)
  -- A function on any chart is the value of a form `Q`, which has the same size on the chart `J`.
  have forms {I : T.WronskianChart} (a : I.chartRing v) : ∃ (e : ℕ) (Q : MvPolynomial _ Λ),
      Q.IsHomogeneous e ∧ aeval (I.coordinate v) Q = a ∧
        V.valuation a = V.valuation (aeval (J.coordinate v) Q).1 := by
    obtain ⟨R, rfl⟩ := I.aeval_surjective v a
    have hQ := isHomogeneous_homogenize (I 0) id R.totalDegree R
    refine ⟨_, _, hQ, aeval_homogenize_id I.coordinate_eq_one, ?_⟩
    rw [← aeval_homogenize_id I.coordinate_eq_one, I.coe_aeval_coordinate, J.coe_aeval_coordinate,
      ← J.ξ_mul_pow I (isHomogeneous_aeval_coord hQ)]
    simp [unit]
  refine ⟨fun {_} a ha ↦ ?_, by simpa using gauss p, fun a lt ↦ ?_⟩
  · obtain ⟨_, Q, -, -, eq⟩ := forms ⟨a, ha⟩
    have integral : (aeval (J.coordinate v) Q).1 ∈ V := le (aeval (J.coordinate v) Q).2
    rwa [← V.valuation_le_one_iff, ← eq, V.valuation_le_one_iff] at integral
  · -- If it is small it lies in all primes over `p`, so `p` divides it as the chart is étale.
    obtain ⟨_, Q, hQ, rfl, eq⟩ := forms a
    have prime := integers.prime (hT.adjoin_le_inertiaField (v := v) large)
    simpa using (hT.isEtaleCoordinates _ large).dvd prime fun 𝔮 _ iff ↦
      hT.aeval_mem_of_valuation_lt large le gauss 𝔮 (by simpa using iff p) hQ (eq ▸ lt)

end IsSmall

/-! ### The number of forms -/

open IntermediateField

/-- **Galois descent.** Forms that the deck group fixes and that are independent over the field of
definition `ℚ(ζ)` are independent over `ℚ̄`. -/
theorem linearIndependent_of_smul_eq {ι : Type} {F : ι → T.formRing}
    (fixed : ∀ i, ∀ κ ∈ T.deckGroup, κ • F i = F i) (free : LinearIndependent ℚ⟮T.ζ⟯ F) :
    LinearIndependent (algebraicClosure ℚ ℂ) F := by
  have : IsScalarTower ℚ⟮T.ζ⟯ (algebraicClosure ℚ ℂ) T.formRing := .of_algebraMap_eq' rfl
  refine free.of_forall_relation_stable
    (fun κ : T.deckGroup ↦ DistribSMul.toAddMonoidHom _ κ.1) (fun c invariant ↦ ?_)
    fun κ s c relation ↦ ?_
  · -- Each automorphism of `ℚ̄` over `ℚ(ζ)` is the action of some deck map on the constants.
    have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
    refine IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun σ ↦ ?_
    obtain ⟨κ, hκ, acts⟩ := exists_mem_deckGroup_smul_const_eq (T := T) (σ := σ)
      (σ.commutes (AdjoinSimple.gen ..))
    exact (acts c).symm.trans (by simpa using invariant ⟨κ, hκ⟩)
  · -- A deck map takes a relation to the relation with the conjugate coefficients.
    simpa [Finset.smul_sum, Algebra.smul_def, κ.1.smul_algebraMap, fixed _ _ κ.2] using
      congr(κ.1 • $relation)

/-- **Many forms of one degree are dependent.** Let the term `σ s` of a fast growing sequence bound
the data of the tower (`IsSmall`), let `N` be the dimension of the domain, and let `c ≠ 0`. Any
`σ (s + 300) c ^ N` or more forms of degree `(N + 1) c` that the deck maps over the lowest model fix
are linearly dependent over `ℚ(ζ)`. The offset counts steps of estimates. -/
theorem IsSmall.not_linearIndependent (hT : T.IsSmall σ s) {ι : Type} [Fintype ι] {c : ℕ}
    {F : ι → T.formRing} (pos : c ≠ 0) (hF : ∀ i, IsHomogeneous ((D.dim + 1) * c) (F i))
    (fixed : ∀ i, ∀ κ ∈ T.deckGroup, κ • F i = F i)
    (many : σ (s + 300) * c ^ D.dim ≤ Fintype.card ι) : ¬ LinearIndependent ℚ⟮T.ζ⟯ F := by
  -- They are more than the dimension of the space `E` of modular forms of their weight.
  have hP := hT.isSmall_baseModel
  have := hP.finiteIndex
  set j := (D.dim + 1) * c
  let E := D.formSpace T.baseModel.Γ (T.weight * j)
  have finrank_lt := calc Module.finrank ℂ E
    _ ≤ σ (s + 80) * σ s * (T.weight * j + 1) ^ D.dim := by
      grw [finrank_formSpace_le hP.discrLE, hP.index_le]
    _ ≤ σ (s + 80) * σ s * (T.weight * (D.dim + 1) + 1) ^ D.dim * c ^ D.dim := by
      rw [mul_assoc (_ * _), ← mul_pow]
      gcongr
      grind
    _ < σ (s + 300) * c ^ D.dim := by
      gcongr
      exact Nat.add_one_le_iff.1
        (by small [hP.weight_le, D.dim_le_rank.trans hP.discrLE.dim_le])
  have forms (i) : formToHolomorphic (F i) ∈ E :=
    have level : HasLevel T.M (F i) :=
      fun _ hx ↦ fixed i _ (show .adelicHecke _ ∈ T.deckGroup from hx)
    (hF i).formToHolomorphic_mem_formSpace
      (‹T.IsCanonical›.group_eq ▸ (hasLevel_iff T.M.pos).1 level)
  -- Independence passes to `ℚ̄`, and then to `ℂ`.
  intro free
  have independent := linearIndependent_of_smul_eq fixed free
  have complex : LinearIndependent ℂ fun i ↦ (⟨_, forms i⟩ : E) :=
    .of_comp E.subtype (linearIndependent_formToHolomorphic hF independent)
  exact (finrank_lt.trans_le many).not_ge complex.fintype_card_le_finrank

end HermitianDatum.CongruenceTower
