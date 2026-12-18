import New.Period.Display.DeRhamPrime.Defs
import New.Period.IntegralModel.GoodPrimes.Main
import New.Shimura.SmallForms.JetProductPolynomials

/-!
# Integral bases of the de Rham bundle at large primes

This file shows, with an explicit bound on `p`, that the adjoint de Rham bundle of a Shimura variety
has good reduction at `p`. Here `T` is a canonical tower (`IsCanonical`) of congruence covers of a
quotient of a hermitian symmetric domain, `θ` are the projective coordinates of this quotient, `v`
is a `p`-adic place of `ℂ` and `𝔤'` the sum of the noncompact factors of the Lie algebra. *Jets* are
low derivatives of the gradients of the affine coordinates, meromorphic maps to `𝔤'`. Bounds are
terms `σ s` of a fast growing sequence (`GrowthScale`); a polynomial loss raises `s` by a constant,
and *small* means of degree and logarithmic height at most such a term.

Let `T` have good reduction at `v`, and let a split form of `𝔤'` over `ℤ` match the Hodge grading at
each point. If `T` is small (`IsSmall`: quasi-split, with small level, equations and field of
definition) and `p` exceeds a later term of the sequence, every point that reduces off the boundary
lies on an affine chart on which some jets are a basis of the integral bundle
(`IsSmall.exists_jetChart`). This known result is made effective as follows. The small polynomials
that vanish at the reduction are those that vanish at one complex point `y`. Take a basis of jets at
`y`. Its Killing products are small polynomials on the chart. Its Gram determinant is not zero at
`y`, so a unit at the point, and the chart omits its zeros. `DeRhamPrime.Existence` uses the result.

Reference: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024 (arXiv 2405.12392), Prop 7.1 (de Rham bundle over O_E[1/N], N not explicit).
-/

open IsLocalRing MvPolynomial Size

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n m p s t : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical]
  [Fact p.Prime] {v : PadicPlace p} {σ : GrowthScale} {H : MinusculeChevalleyLattice m D.dim}

local notation "Λ" => T.baseRing v

/-- Let `θ` be the coordinates of the lowest quotient in the tower of covers `T`. For a polynomial
`Q` over `Λ`, the member `Q(θ / θ_(J 0))` of the ring of a chart `J` is this function on the
domain. -/
theorem val_aeval_coordinate (Q : MvPolynomial T.κ Λ) (J : T.WronskianChart) :
    FunctionField.val (aeval (J.coordinate v) Q).1 =
      aeval (fun j ↦ D.meromorphicOfFun (T.θ · j) / D.meromorphicOfFun (T.θ · (J 0)))
        (map (algebraMap Λ ℂ) Q) := by
  -- The ring map `φ`, from forms to functions, keeps the constants and takes `θ_j` to
  -- `θ_j / θ_(J 0)`.
  let φ := FunctionField.val.comp (divCoord T.weight (J 0))
  have constant (a : Λ) : φ (algebraMap Λ _ a) = algebraMap ℂ _ (algebraMap Λ ℂ a) := by
    simpa [formToMeromorphic_algebraMap] using!
      val_divCoord (i := J 0) (isHomogeneous_algebraMap (algebraMap _ _ a))
  have coord (j) :
      φ (T.coord j) = D.meromorphicOfFun (T.θ · j) / D.meromorphicOfFun (T.θ · (J 0)) := by
    simpa [formToMeromorphic_coord] using! val_divCoord (i := J 0) (isHomogeneous_coord j)
  rw [J.coe_aeval_coordinate, aeval_def (R := ℂ), eval₂_map]
  exact (Q.map_aeval _ φ).trans (eval₂Hom_congr (RingHom.ext constant) (funext coord) rfl)

/-- **Integral bases exist.** Let the tower be small (`IsSmall`): canonical, quasi-split at all
primes, with level, equations and field bounded by the term `σ s` of a fast growing sequence, a
level divisible by a large factorial and a field that contains the algebraic numbers of small size.
Let `v` be a place of good reduction with `p > σ (s + 10 ^ 6)`.
Let `H` be a split form over `ℤ` of
the sum `𝔤'` of the noncompact factors of `𝔤`: at each point of the domain some isomorphism
`𝔤' ≅ H ⊗ ℂ` keeps the Hodge grading (`IsHodgeProjection`). Then every point over `v` that reduces
off the boundary lies above an integral point of an affine chart on which some jets, graded by
order, are a basis of the integral de Rham bundle. -/
theorem IsSmall.exists_jetChart (hT : T.IsSmall σ s) [T.GoodReduction v]
    (large : σ (s + 10 ^ 6) < p) (noncompact : H.compactPart ℂ H.μ = ⊥)
    (frames : ∀ y : D.domain, ∃ E S, D.IsHodgeProjection H (hodgeCocharacter y.1) E S)
    ⦃Ω : Type⦄ [Field Ω] ⦃O : ValuationSubring Ω⦄ ⦃η : T.Point Ω⦄
    (above : η.IsIntegralOver v O) : ∃ (c : T.JetChart v H) (x : c.ring →+* O), η.IsAbove x := by
  -- The reduction `f` of the point lies on a chart. It has a complex partner `w`, at which the same
  -- small polynomials vanish; so `w = θ y / θ₀ y` lies on that chart. Take a basis `β` at `y`.
  have hσ := hT.absorbs.id_of_ack
  obtain ⟨c, φ, hφ⟩ := exists_isAbove (inertiaGroup_le_deckGroup (p := p)) above
  let f := (residue O).comp (φ.comp c.ofChartRing)
  let form := aeval (R := Λ) (c.J.coordinate v)
  obtain ⟨w, same : ∀ P ∈ smallPolys (σ (s + 10)) _,
      f (form P) = 0 ↔ eval w (map (algebraMap Λ ℂ) P) = 0⟩ :=
    v.exists_complex_point_map_eq_zero_iff (s := s + 10) hσ large
      (by small [hT.isSmall_baseModel.card_le]) (f.comp form.toRingHom)
  obtain ⟨y, first, rfl : (T.θ y (c.J 0))⁻¹ • T.θ y = w⟩ :=
    hT.exists_chart_point_eq_of_small_equations large
      fun P small relation ↦ (same P small).1 ((congrArg f relation).trans f.map_zero)
  obtain ⟨E, S, frame⟩ := frames y
  let z := D.affineCoord (T.θ · ∘ c.J)
  have coord : D.fixedChart.IsCoordAt z y := c.J.isCoordAt T.weight_pos first
  obtain ⟨β, graded : H.IsGradedByOrder β, gram_ne⟩ :=
    coord.exists_isGradedByOrder frame noncompact
  -- The products are small polynomials in the ratios. These come from polynomials `N` over `Λ`.
  obtain ⟨t, tested, lift⟩ := hT.exists_smallPolys_subset large v
  have regular (o a b) : ∃ N ∈ smallPolys (σ s) T.κ,
      FunctionField.val (form N).1 = D.fixedChart.productMatrix z β o a b := by
    obtain ⟨N, N_small, N_eq⟩ := tested.jetProducts_subset_image c.J hσ T.isFaithful
      (Chart.productMatrix_mem_jetProducts (γ := β) o a b)
    obtain ⟨N', small, rfl⟩ := lift (smallPolys_mono (by omega) N_small)
    exact ⟨N', small, (val_aeval_coordinate ..).trans N_eq⟩
  choose N N_small val_products using regular
  -- So the Gram determinant `Δ` comes from the determinant `Q` of these polynomials. It is small,
  -- having at most `σ s` rows.
  have m_le : m ≤ σ s := frame.dim_le.trans hT.isSmallWithSpecialBasePoint.sizeLE.dim_le
  let Q := (Matrix.of (N (.inl none))).det
  have Q_small : Q ∈ smallPolys (σ (s + 10)) T.κ :=
    smallPolysOver_mono (by small) (by small) (det_mem_smallPolyValues (by small) (N_small _))
  have Δ_eq : FunctionField.val (form Q).1 =
      (D.killingProducts (D.fixedChart.jetMatrix z β) none).det := by
    refine (((FunctionField.val.domRestrict _).comp form.toRingHom).map_det _).trans ?_
    exact congrArg _ (Matrix.ext (val_products (.inl none)))
  -- As `Δ` is not zero at `y`, its polynomial `Q` is not zero at `f`. So it is a unit at `η` and
  -- prime to `p`. Remove its zeros from the chart.
  rw [← Δ_eq, val_aeval_coordinate, Model.value_aeval_div first] at gram_ne
  have Q_ne : f (form Q) ≠ 0 :=
    (same Q Q_small).not.2 (by simpa only [div_eq_inv_mul] using! gram_ne)
  have unit : IsUnit (φ (c.ofChartRing (form Q))) := (residue_ne_zero_iff_isUnit _).1 Q_ne
  have := O.charP_residueField Fact.out above.valuation_prime_lt_one
  let c' : T.AffineChart v (T.inertiaGroup p) :=
    { c with δ := form Q, not_dvd dvd := Q_ne (by simpa using map_dvd f dvd) }
  -- The jets `β`, with the products `N`, are a basis on the new chart.
  exact ⟨{ c' with
    β, isGradedByOrder := graded, products o a b := form (N o a b), val_products
    δ_eq := form.map_det _ },
    c'.exists_isAbove (c.valuation_coord hφ) (hφ (c.ofChartRing (form Q)))
      ((O.valuation_eq_one_iff _).1 unit) above inf_le_left⟩

end HermitianDatum.CongruenceTower
