import Lib.CommAlg.IntegralExtension.Basic
import Lib.Valuation.Place.Conjugate
import Lib.Valuation.IntegralClosure.HeightOne
import Lib.Polynomial.Homogeneous.Homogenize
import Lib.Polynomial.Multivariate.BoxMonomial
import Lib.Padic.Place.Decomposition
import Lib.Padic.Ring.Rationalization
import Lib.Hermitian.IntegralModel.SmoothModel

/-!
# Gauss places of the function field

This file studies the tower `T` of all congruence covers of a Shimura variety at the generic point
of its fibre modulo `p`. Forms are elements of `T.formRing`, the graded ring of modular forms of all
levels over `ℚ̄`; `θ_i` are the projective coordinates of the lowest level, `v` is a place over `p`,
`Λ` its valuation ring in the field of definition, and `𝒪 = Λ[θ / θ_(J 0)]` the ring of a chart `J`.
A point `ξ` is a ring map from the forms to a field with a valuation ring `O`, of norm
`|ξ| = max |ξ θ_i|`. The functions `F / θ_(J 0) ^ j` of the forms on a chart have values wherever
`θ_(J 0)` is a unit (`exists_value_of_mem_range`).

By Galois theory the invariants of the deck group in the function field are the fractions of `𝒪`
(`isFractionRing_chartRing`). Let the reduction at `v` be good. The ring `𝒪` is Noetherian, so each
function has a denominator in `𝒪` prime to `p` (`exists_not_dvd_mul_mem`). A *Gauss place*
(`IsGaussPlace`) is a valuation ring of the function field over the generic point modulo `p`. A
homogeneous form whose conjugates under
`deckGroup` are integral at one is integral (`mem_allIntegralForms_of_smul`). These known facts are
used in `IntegralModel.WronskianChart`, `GaussChart`, `AffineChart` and `Purity`.
-/

open Matrix MvPolynomial IsLocalRing RingHom nonZeroDivisors

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical]
  {j p : ℕ} [Fact p.Prime] {v : PadicPlace p} {F G : T.formRing} {κ ψ : T.Symmetry}
  {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {ξ : T.Point Ω}

/-! ### Values of the functions on a chart -/

/-- The functions `θ_(J 0) / θ_(I 0)` and `θ_(I 0) / θ_(J 0)` are inverse to each other. -/
theorem _root_.HermitianDatum.Model.WronskianChart.ξ_coord_mul_ξ_coord (I J : T.WronskianChart) :
    I.ξ (T.coord (J 0)) * J.ξ (T.coord (I 0)) = 1 := by
  simpa using J.ξ_mul_pow I (isHomogeneous_coord (J 0))

section

variable {A : Type} [CommRing A] {t : T.formRing →+* A}

/-- Let the ring map `t` on forms take the first coordinate of the chart `J` to a unit. Then the
sums of functions `F / θ_(J 0) ^ j`, the values of forms at the generic point of `J`, have values
at `t`. -/
theorem exists_value_of_mem_range {J : T.WronskianChart} (first : IsUnit (t (T.coord (J 0)))) {f}
    (hf : f ∈ J.ξ.toRingHom.range) : ∃ a, (f, a) ∈ evaluationGraph t := by
  -- The functions that have a value form a ring, so it is enough to treat homogeneous forms.
  suffices f ∈ (evaluationGraph t).map (.fst ..) by simpa
  obtain ⟨F, rfl⟩ := hf
  refine apply_mem_of_isHomogeneous (fun j F hF ↦ ?_) F
  -- A form of degree `j` gives the quotient `F / θ_(J 0) ^ j`.
  have unit : IsUnit (t (T.coord (J 0) ^ j)) := map_pow t .. ▸ first.pow j
  obtain ⟨a, eq : t F = a * t (T.coord (J 0) ^ j)⟩ := exists_eq_mul_left_of_dvd unit.dvd
  have value : (J.ξ F / J.ξ (T.coord (J 0) ^ j), a) ∈ evaluationGraph t :=
    J.div_mem_evaluationGraph hF (isHomogeneous_coord_pow _ j)
      (pow_ne_zero j (coord_ne_zero _)) unit eq.symm
  exact ⟨_, value, by simp⟩

/-- If `t` maps `θ_(J 0)` to a unit, evaluation `x` at `t` is defined on all the functions
`ξ G = G / θ_(J 0) ^ j` on the chart `J`, and `t G = t (θ_(J 0)) ^ j · x (ξ G)` in degree `j`. -/
theorem exists_mem_evaluationGraph_range {J : T.WronskianChart}
    (first : IsUnit (t (T.coord (J 0)))) :
    ∃ x : J.ξ.toRingHom.range →+* A, (∀ f, (f.1, x f) ∈ evaluationGraph t) ∧
      ∀ {j G}, IsHomogeneous j G → t G = t (T.coord (J 0)) ^ j * x ⟨_, G, rfl⟩ := by
  obtain ⟨x, values⟩ := evaluationGraph.exists_ringHom (ι := J.ξ.toRingHom.range.subtype)
    fun f ↦ exists_value_of_mem_range first f.2
  exact ⟨x, values, fun hG ↦ by rw [mul_comm, J.mul_pow_eq hG (values ⟨_, _, rfl⟩)]⟩

end

/-! ### The Galois group over the model -/

@[simp]
theorem Symmetry.smul_natCast {R : Type} [Semiring R] [MulSemiringAction T.Symmetry R]
    (κ : T.Symmetry) (m : ℕ) : κ • (m : R) = m :=
  map_natCast (MulSemiringAction.toRingHom _ _ κ) m

omit [T.IsCanonical] in
/-- An integer multiple `a ^ m * F` of a form of degree `j` has degree `j`. -/
theorem IsHomogeneous.natCast_pow_mul (hF : IsHomogeneous j F) (a m : ℕ) :
    IsHomogeneous j ((a : T.formRing) ^ m * F) := by
  simpa using (isHomogeneous_algebraMap (D := D) (k := T.weight) (a ^ m)).mul hF

omit [T.IsCanonical] in
/-- A form of degree `j` is `m` times a form of degree `j`, for every positive integer `m`. -/
theorem IsHomogeneous.exists_eq_natCast_mul {m : ℕ} (hF : IsHomogeneous j F) (ne : m ≠ 0) :
    ∃ G : T.formRing, IsHomogeneous j G ∧ F = m * G := by
  refine ⟨(m : algebraicClosure ℚ ℂ)⁻¹ • F, SMulMemClass.smul_mem _ hF, ?_⟩
  rw [← map_natCast (algebraMap (algebraicClosure ℚ ℂ) T.formRing), ← Algebra.smul_def,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 ne)]

local notation "Λ" => T.baseRing v
local notation "𝒦" => T.deckGroup

theorem coord_mem_allIntegralForms (i : T.κ) : T.coord i ∈ T.allIntegralForms v :=
  mem_allIntegralForms_iff.2 fun J ↦ isIntegral_algebraMap (x := J.coordinate v i)

/-- The deck maps fix the ring of the chart. -/
theorem _root_.HermitianDatum.Model.WronskianChart.smul_chartRing (J : T.WronskianChart)
    (hκ : κ ∈ 𝒦) (a : J.chartRing v) : κ • a.1 = a := by
  -- They fix `Λ` and the coordinates, so every polynomial over `Λ` in the coordinates.
  obtain ⟨_, P, rfl⟩ := a
  have fixed : aeval T.coord P ∈ FixedPoints.subring T.formRing 𝒦 :=
    eval₂_mem (fun _ _ κ ↦ κ.1.smul_baseRing _) fun i κ ↦ smul_coord_of_mem_deckGroup κ.2 i
  exact (J.smul_ξ hκ _).trans (congrArg _ (fixed ⟨κ, hκ⟩))

/-- So they map integral forms to integral forms. -/
theorem smul_mem_allIntegralForms (hκ : κ ∈ 𝒦) (hF : F ∈ T.allIntegralForms v) :
    κ • F ∈ T.allIntegralForms v := by
  -- On each chart `ξ (κ F) = κ (ξ F)`, and `κ` fixes the coefficients of an equation of `ξ F`.
  rw [mem_allIntegralForms_iff] at hF ⊢
  intro J
  rw [← J.smul_ξ hκ]
  exact (hF J).map_of_comp_eq (.id _) (MulSemiringAction.toRingHom _ _ κ)
    (RingHom.ext fun a ↦ (J.smul_chartRing hκ a).symm)

/-- The deck group is closed, being the preimage of a compact group of adelic matrices. -/
theorem isClosed_deckGroup : IsClosed (𝒦 : Set T.Symmetry) :=
  (FiniteAdele.isCompact_congruenceSubgroup T.M.pos).isClosed.preimage continuous_adelicMatrix

/-- The function field is algebraic over the invariants of its Galois group over the model. -/
instance : Algebra.IsIntegral (FixedPoints.subfield T.deckGroup T.FunctionField)
    T.FunctionField :=
  FunctionField.isIntegral le_rfl

/-- At a place of good reduction every form becomes integral after multiplication by a power of
`p`. -/
theorem exists_pow_mul_mem_allIntegralForms [r : T.GoodReduction v] (F : T.formRing) :
    ∃ m : ℕ, p ^ m * F ∈ T.allIntegralForms v := by
  -- On each of the finitely many charts the value is integral over `A = 𝒪 ⊗ ℚ`.
  simp only [mem_allIntegralForms_iff]
  refine (Filter.eventually_all.2 fun J : T.WronskianChart ↦ ?_).exists (f := .atTop)
  let 𝒪 := J.chartRing v
  let A := Rationalization 𝒪
  let := (𝒪.subtype.rationalize : A →+* T.FunctionField).toAlgebra
  have : IsScalarTower 𝒪 A T.FunctionField :=
    .of_algebraMap_eq fun a ↦ (𝒪.subtype.rationalize_algebraMap a).symm
  have coords (i) : IsIntegral A (J.ξ (T.coord i)) :=
    (isIntegral_algebraMap (R := 𝒪) (x := J.coordinate v i)).tower_top
  have integral : IsIntegral A (J.ξ F) := isIntegral_map_of_mul_coord_eq_one J
    coords isIntegral_one (by simp) F
  -- So a multiple by an integer `N` is integral over `𝒪`, and `N` divides high powers of `p`,
  -- the uniformiser of `Λ`.
  obtain ⟨⟨_, N, N_ne, rfl⟩, multiple : IsIntegral 𝒪 ((N : 𝒪) • J.ξ F)⟩ :=
    integral.exists_multiple_integral_of_isLocalization (Algebra.algebraMapSubmonoid 𝒪 ℤ⁰)
  obtain ⟨l, power⟩ : ∃ l : ℕ, Associated (N : Λ) (p ^ l) :=
    IsDiscreteValuationRing.associated_pow_irreducible (by simpa using N_ne)
      (PadicPlace.integers.prime r.unramified).irreducible
  filter_upwards [Filter.eventually_ge_atTop l] with m le
  obtain ⟨w, eq⟩ : (N : 𝒪) ∣ p ^ m := by
    simpa using map_dvd (algebraMap Λ 𝒪) (power.dvd.trans (pow_dvd_pow _ le))
  have product : J.ξ (p ^ m * F) = w • (N : 𝒪) • J.ξ F := by
    rw [smul_smul, mul_comm w, ← eq]
    simp [Subring.smul_def]
  exact product ▸ multiple.smul w

namespace Point

variable (ξ) in
/-- The inverses of natural numbers are values of constant forms. -/
theorem inv_natCast_mem_range : (j : Ω)⁻¹ ∈ ξ.toRingHom.range :=
  ⟨algebraMap (algebraicClosure ℚ ℂ) _ j⁻¹, by simp [← RingHom.comp_apply]⟩

/-- A point has norm at most one if and only if all its coordinates lie in `O`. -/
theorem norm_le_one_iff : ξ.norm O ≤ 1 ↔ ∀ i, ξ (T.coord i) ∈ O := by
  simp only [norm_le_iff, O.valuation_le_one_iff]

end Point

/-! ### The lowest level -/

section

variable (v) (J : T.WronskianChart)

local notation "𝒪" => Model.WronskianChart.chartRing v J
local notation "K₀" => FixedPoints.subfield T.deckGroup T.FunctionField

/-- The ring of a chart lies in the field `K₀` of the functions that the deck group `𝒦` fixes. -/
instance : Algebra 𝒪 K₀ :=
  ((𝒪).subtype.codRestrict K₀ fun a κ ↦ J.smul_chartRing κ.2 a).toAlgebra

instance : IsScalarTower 𝒪 K₀ T.FunctionField := .of_algebraMap_eq' rfl

/-- **Galois theory of the tower over a chart.** The field `K₀` of the functions that the deck group
`𝒦` fixes is the fraction field of the ring `Λ[θ / θ_(J 0)]` of the chart. -/
instance isFractionRing_chartRing : IsFractionRing 𝒪 K₀ := by
  have : FaithfulSMul 𝒪 K₀ := .tower_bot 𝒪 K₀ T.FunctionField
  refine .of_field _ _ fun ⟨a, fixed⟩ ↦ ?_
  -- It is enough that each automorphism `σ` of an algebraic closure over the field `K` of the
  -- quotients fixes `a`.
  let K := Subfield.closure (𝒪 : Set T.FunctionField)
  let j := algebraMap T.FunctionField (AlgebraicClosure T.FunctionField)
  suffices j a ∈ Set.range (algebraMap K _) by
    obtain ⟨⟨q, mem⟩, eq⟩ := this
    obtain ⟨b, c, quotient⟩ : ∃ b c : 𝒪, b.1 / c.1 = a := by
      simpa [Subfield.mem_closure_iff, K, show q = a from j.injective eq] using mem
    exact ⟨b, c, Subtype.ext quotient.symm⟩
  refine IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun σ ↦ ?_
  let η := J.ξ.map j
  have keeps (P : MvPolynomial _ Λ) : σ (η (aeval T.coord P)) = η (aeval T.coord P) :=
    σ.commutes ⟨_, Subfield.subset_closure ⟨P, rfl⟩⟩
  -- It fixes `ζ` and the coordinates, so moves the point `η` as a deck map `κ` does.
  obtain ⟨ζ, ζ_eq, -⟩ := T.exists_algebraMap_eq_zetaForm v
  have zeta : σ (η T.zetaForm) = η T.zetaForm := by simpa only [aeval_C, ζ_eq] using keeps (C ζ)
  obtain ⟨κ, deck, eq : ∀ F, σ (η F) = η (κ • F)⟩ := exists_mem_deckGroup_eq_comp
    (g := (η.map σ.toRingEquiv.toRingHom).toRingHom) zeta η.exists_ne_zero
    fun i ↦ by simpa using keeps (X i)
  obtain ⟨_, F, G, hF, hG, -, rfl⟩ := J.exists_eq_div a
  calc σ (j (J.ξ F / J.ξ G)) = j (κ • (J.ξ F / J.ξ G)) := by
        rw [J.smul_ξ_div_ξ κ hF hG, map_div₀, map_div₀, map_div₀]
        exact congr($(eq F) / $(eq G))
    _ = j (J.ξ F / J.ξ G) := congrArg j (fixed ⟨κ, deck⟩)

variable [r : T.GoodReduction v]

/-- If the deck group fixes the function `f = F / θ_(J 0) ^ j` of a form, a power of `p` takes it
into the ring `Λ[θ / θ_(J 0)]` of the chart. -/
theorem exists_pow_mul_mem (f) (hf : f ∈ J.ξ.toRingHom.range) (fixed : ∀ κ : 𝒦, κ • f = f) :
    ∃ m : ℕ, p ^ m * f ∈ 𝒪 := by
  -- Some `p ^ m ξ F` is integral. It lies in the fraction field `K₀`, and the ring is normal.
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨m, mem⟩ := exists_pow_mul_mem_allIntegralForms (v := v) F
  let a : K₀ := p ^ m * ⟨J.ξ F, fixed⟩
  have integral : IsIntegral 𝒪 a := .tower_bot_of_field (B := T.FunctionField)
    (by simpa [a] using! mem_allIntegralForms_iff.1 mem J)
  obtain ⟨d, eq⟩ := IsIntegrallyClosed.isIntegral_iff.1 integral
  have value : d.1 = p ^ m * J.ξ F := congr(($eq).1)
  exact ⟨m, value ▸ d.2⟩

variable {v J}

/-- One cannot divide a nonzero member by `p` for ever, as the ring of the chart is Noetherian. -/
theorem exists_eq_pow_mul {a : 𝒪} (ne : a ≠ 0) : ∃ (l : ℕ) (g : 𝒪), ¬ ↑p ∣ g ∧ a = p ^ l * g :=
  have := isNoetherianRing_of_surjective _ 𝒪 _ (J.aeval_surjective v)
  WfDvdMonoid.max_power_factor' ne (r.not_isUnit _)

variable (v J) in
/-- **Denominators prime to `p`.** Each function is `ξ F / g`, for a form `F` of any level and a
member `g` of the ring `Λ[θ / θ_(J 0)]` of the chart that `p` does not divide. -/
theorem exists_not_dvd_mul_mem (a : T.FunctionField) :
    ∃ g : 𝒪, ¬ ↑p ∣ g ∧ a * g ∈ J.ξ.toRingHom.range := by
  -- Write `a = F / G`. Being algebraic over the fraction field `K₀` of `𝒪`, the function `G`
  -- divides a member `b = p ^ l g` of `𝒪`, and the quotient `t` is a polynomial in `G` over `𝒪`.
  obtain ⟨j, F, G, -, hG, ne, rfl⟩ := J.exists_eq_div a
  replace ne : J.ξ G ≠ 0 := J.ξ_ne_zero hG ne
  have algebraic : IsAlgebraic 𝒪 (J.ξ G) :=
    (IsFractionRing.isAlgebraic_iff 𝒪 K₀ _).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨t, polynomial, b, b_ne, eq⟩ := algebraic.exists_ne_zero_eq_adjoin_mul (by simpa)
  have mem : t ∈ J.ξ.toRingHom.range := (RingHom.id _).apply_mem_of_mem_adjoin polynomial
    (J.chartRing_le_range v ·.2) fun _ eq ↦ ⟨G, eq.symm⟩
  obtain ⟨l, g, not_dvd, rfl : b = p ^ l * g⟩ := exists_eq_pow_mul b_ne
  replace eq : t = p ^ l * g.1 / J.ξ G := eq_div_of_mul_eq ne ((mul_comm ..).trans eq)
  -- So `a g = F t / p ^ l`, and `1 / p` is a constant form.
  have product : J.ξ F / J.ξ G * g = J.ξ F * t * (p : T.FunctionField)⁻¹ ^ l := by simp [eq, field]
  exact ⟨g, not_dvd, product ▸ mul_mem (mul_mem ⟨F, rfl⟩ mem) (pow_mem J.ξ.inv_natCast_mem_range l)⟩

end

/-! ### Integral forms at integral points -/

/-- Let the first coordinate of the chart `J` be a largest one at `ξ`. Then the value at `ξ` of the
function `F / θ_(J 0) ^ j` of a form of degree `j` lies in `O` if and only if `|ξ F| ≤ |ξ| ^ j`. -/
theorem Point.value_mem_iff {J : T.WronskianChart}
    (largest : O.valuation (ξ (T.coord (J 0))) = ξ.norm O) (hF : IsHomogeneous j F) {y}
    (value : (J.ξ F, y) ∈ evaluationGraph ξ.toRingHom) :
    y ∈ O ↔ O.valuation (ξ F) ≤ ξ.norm O ^ j := by
  rw [← J.mul_pow_eq hF value, map_mul, map_pow, largest, ← O.valuation_le_one_iff,
    mul_le_iff_le_one_left (pow_pos norm_pos j)]

/-- At an integral point over `v`, an integral form of degree `j` has valuation at most
`|ξ| ^ j`. -/
theorem Point.IsIntegralOver.valuation_le_norm_pow (h : ξ.IsIntegralOver v O)
    (hF : IsHomogeneous j F) (mem : F ∈ T.allIntegralForms v) :
    O.valuation (ξ F) ≤ ξ.norm O ^ j := by
  -- Let `J` be a chart into which the point reduces. The functions `η G = G / θ_(J 0) ^ j` on it
  -- have values `x` at `ξ`, and such a value lies in `O` if and only if `|ξ G| ≤ |ξ| ^ j`.
  obtain ⟨J, largest⟩ := h.isIntegral
  let η := J.ξ
  obtain ⟨x, values, -⟩ := exists_mem_evaluationGraph_range (t := ξ.toRingHom)
    (O.valuation.ne_zero_iff.1 (largest.trans_ne norm_ne_zero)).isUnit
  have mem_iff {j G} (hG : IsHomogeneous j G) :
      x ⟨η G, G, rfl⟩ ∈ O ↔ O.valuation (ξ G) ≤ ξ.norm O ^ j :=
    value_mem_iff largest hG (values ⟨_, G, rfl⟩)
  -- The constants in `Λ` and the coordinates have values in `O`, so the ring of the chart has.
  let := (Subring.inclusion (J.chartRing_le_range v)).toAlgebra
  have constants (c : Λ) : x ⟨η (algebraMap _ _ c.1), _, rfl⟩ ∈ O :=
    (mem_iff (isHomogeneous_algebraMap _)).2 (by simpa using! h.algebraMap_mem c)
  have coords (i) : x ⟨η (T.coord i), _, rfl⟩ ∈ O :=
    (mem_iff (isHomogeneous_coord i)).2 (by simpa using valuation_coord_le_norm i)
  have polynomials : ∀ a : J.chartRing v, x (algebraMap _ _ a) ∈ O :=
    J.mem_of_coordinate_mem (O.toSubring.comap (x.comp (algebraMap (J.chartRing v) _)))
      constants coords
  -- So has `η F`, which is integral over this ring.
  have integral : _root_.IsIntegral (J.chartRing v) (⟨η F, F, rfl⟩ : η.toRingHom.range) :=
    IsIntegralElem.of_map η.toRingHom.range.subtype_injective
      (mem_allIntegralForms_iff.1 mem J)
  exact (mem_iff hF).1 (O.map_mem_of_isIntegral x polynomials integral)

/-! ### The inertia group -/

theorem inertiaGroup_le_deckGroup : T.inertiaGroup p ≤ T.deckGroup :=
  fun _ ↦ And.left

/-- A symmetry of base level at `p` that is trivial away from `p` lies in `inertiaGroup`. -/
theorem mem_inertiaGroup_of_mem_integralGroup {ψ : T.Symmetry} (integral : ψ ∈ T.integralGroup p)
    (away : ψ.away p = 1) : ψ ∈ T.inertiaGroup p :=
  ⟨mem_deckGroup_of_mem_integralGroup integral (ψ.mem_integralAwayGroup_of_away_eq_one away), away⟩

/-- The group `inertiaGroup` is closed, as the components at the primes `q ≠ p` are continuous. -/
theorem isClosed_inertiaGroup : IsClosed (T.inertiaGroup p : Set T.Symmetry) := by
  refine isClosed_deckGroup.and ?_
  simp only [Symmetry.away_eq_one_iff, Set.ofPred_forall, Units.ext_iff]
  exact isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_eq (continuous_component q) continuous_const

/-! ### Gauss places -/

variable (T v) in
/-- At a place of good reduction, some valuation ring of the function field has the generic point of
the special fibre as its centre. -/
theorem exists_isGaussPlace [r : T.GoodReduction v] : ∃ O, T.IsGaussPlace v O := by
  -- A chart is étale and `p` does not divide `1`, so some prime `𝔭` lies over `p Λ[X]`.
  obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
  have not_dvd : ¬ algebraMap Λ (J.chartRing v) p ∣ 1 := by
    simpa [← isUnit_iff_dvd_one] using r.not_isUnit J
  obtain ⟨𝔭, _, mem_iff, -⟩ : ∃ 𝔭 : Ideal (J.chartRing v), 𝔭.IsPrime ∧ (∀ P : MvPolynomial _ Λ,
      aeval (J.coordinate v ∘ J ∘ .succ) P ∈ 𝔭 ↔ C ↑p ∣ P) ∧ 1 ∉ 𝔭 := by
    simpa only [not_forall, exists_prop] using
      mt ((r.etale J).dvd (PadicPlace.integers.prime r.unramified)) not_dvd
  -- It is the centre of a place.
  obtain ⟨V, centre⟩ := 𝔭.exists_valuationSubring_lt_one_iff (Subring.subtype _)
    fun _ ↦ by simp +contextual
  exact ⟨V, r.isGaussPlace (fun a ha ↦ (centre ⟨a, ha⟩).1) fun P ↦ (centre _).2.trans (mem_iff P)⟩

namespace IsGaussPlace

variable {O : ValuationSubring _} {J : T.WronskianChart} (h : T.IsGaussPlace v O)
include h

local notation "𝒪" => Model.WronskianChart.chartRing v J

/-- A member of the ring of the chart that is prime to `p` is a unit at a Gauss place. -/
theorem valuation_eq_one {g : 𝒪} (not_dvd : ¬ ↑p ∣ g) : O.valuation g = 1 :=
  (O.valuation_le_one ⟨_, h.chartRing_le g.2⟩).eq_of_not_lt (mt (h.dvd g) not_dvd)

theorem coord_mem (i) : J.ξ (T.coord i) ∈ O := h.chartRing_le (J.coordinate v i).2

/-- The first coordinates of the charts are units at a Gauss place. -/
theorem valuation_coord (I : T.WronskianChart) : O.valuation (J.ξ (T.coord (I 0))) = 1 :=
  -- The inverse is a coordinate of the generic point of the chart `I`, so it lies in `O` too.
  have inverse : I.ξ (T.coord (J 0)) ∈ O := h.coord_mem _
  (O.valuation_eq_one_iff ⟨_, h.coord_mem _⟩).1 <|
    .of_mul_eq_one ⟨_, inverse⟩ (Subtype.ext (J.ξ_coord_mul_ξ_coord I))

theorem norm_eq : J.ξ.norm O = 1 :=
  (Point.norm_le_one_iff.2 h.coord_mem).antisymm
    ((h.valuation_coord J).ge.trans (Point.valuation_coord_le_norm _))

theorem isIntegralOver : J.ξ.IsIntegralOver v O :=
  ⟨fun a ↦ h.chartRing_le (algebraMap _ 𝒪 a).2, h.lt, J,
    (h.valuation_coord _).trans h.norm_eq.symm⟩

/-- Integral forms have integral values at a Gauss place. -/
theorem valuation_le_one (mem : F ∈ T.allIntegralForms v) : O.valuation (J.ξ F) ≤ 1 :=
  (O.valuation_le_one_iff _).2 <| ValuationSubring.IsOver.mem_of_isIntegral
    (fun a : 𝒪 ↦ h.chartRing_le a.2) (mem_allIntegralForms_iff.1 mem J)

variable [T.GoodReduction v]

/-- Let `f = F / θ_(J 0) ^ j` be the function of a form. If the deck group fixes `f` and `f` lies in
one Gauss place, it lies in the ring of the chart. -/
theorem mem_chartRing {f} (hf : f ∈ J.ξ.toRingHom.range) (fixed : ∀ κ : 𝒦, κ • f = f)
    (mem : f ∈ O) : f ∈ 𝒪 := by
  -- Let `p ^ (m + 1) f` lie in `𝒪`. It is small at the place, so `p` divides it.
  obtain ⟨m, multiple⟩ := exists_pow_mul_mem v J f hf fixed
  induction m with
  | zero => simpa using multiple
  | succ m ih =>
    have small : O.valuation (p ^ (m + 1) * f) < 1 := by
      grw [map_mul, map_pow, (O.valuation_le_one_iff _).2 mem, mul_one]
      exact pow_lt_one₀ zero_le h.lt m.succ_ne_zero
    obtain ⟨g, eq⟩ := h.dvd ⟨_, multiple⟩ small
    have quotient : p ^ m * f = g := by
      simpa [pow_succ', mul_assoc, NeZero.ne p] using congr(($eq).1)
    exact ih (quotient ▸ g.2)

/-- **Gauss places detect integrality.** A homogeneous form is integral if all its conjugates under
`𝒦` have values in one Gauss place. -/
theorem mem_allIntegralForms_of_smul (hF : IsHomogeneous j F)
    (le : ∀ κ ∈ 𝒦, O.valuation (J.ξ (κ • F)) ≤ 1) : F ∈ T.allIntegralForms v := by
  -- At the generic point of any chart `I` the conjugates lie in the ring `S` of the values in `O`.
  refine mem_allIntegralForms_iff.2 fun I ↦ ?_
  let S := I.ξ.toRingHom.range ⊓ O.toSubring
  have orbit : ∀ κ : 𝒦, κ • I.ξ F ∈ S := fun ⟨κ, hκ⟩ ↦ by
    have size : O.valuation (I.ξ (κ • F)) ≤ 1 := by
      simpa [← J.ξ_mul_pow I (hF.smul κ), h.valuation_coord] using le κ hκ
    simpa [S, I.smul_ξ hκ] using size
  -- They are finitely many, and the invariants of `S` lie in the ring of the chart.
  have invariants (a) (ha : a ∈ S) (fixed : ∀ κ : 𝒦, κ • a = a) : a ∈ I.chartRing v :=
    h.mem_chartRing ha.1 fixed ha.2
  exact MulAction.isIntegral_of_finite_orbit (FunctionField.isLocallyConstant_smul _).range_finite
    (Set.range_subset_iff.2 orbit) fun a ⟨mem, fixed⟩ ↦ ⟨⟨a, invariants a mem fixed⟩, rfl⟩

end IsGaussPlace

end HermitianDatum.CongruenceTower
