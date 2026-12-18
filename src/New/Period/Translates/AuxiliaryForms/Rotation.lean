import Lib.Lie.Automorphism.Centralizer
import Lib.Polynomial.Multivariate.Descent
import New.Period.JetConditions.UpperBound
import New.Period.Translates.AuxiliaryForms.Torus
import New.Period.Translates.AuxiliaryForms.Translate

/-!
# Rotations remove derivatives

In the period bound, heights of derivatives of forms on a product of domains are bounded factor by
factor (`Jets`). This file supplies the step that discards the derivatives along some factors. Let
the domain have a CM base point `x₀` of bounded height (`HasSmallSpecialBasePoint`), and let `V` be
the set of the Harish-Chandra coordinates at `x₀` that belong to a direct factor of the complex Lie
algebra. The `τ t` are terms of a growth scale (`GrowthScale`) whose exponents grow exponentially
at each step (`DimAbsorbs`), and offsets only count steps.

Main result (`exists_taylor_hasSmallDenominator`): let `Λ` be a differential operator at `x₀` of
order `m ≤ 2 ^ τ t`, and `L` the sum of its terms with derivatives in `V` only: `L G` is `Λ` of the
Taylor polynomial of `G` with the variables outside `V` put to zero. Let the values of `Λ` on the
translates `G ∣ g` in weight `w`, by rational automorphisms `g` of bounded denominator, have
logarithmic height at most `e > m + w`. Then so has `L G`, with `e` multiplied by a term of `τ`.

On the bidisc, `Λ` applied to `G (z, λ w)` is a polynomial in `λ` with the value `L G` at `λ = 0`,
which its values on a grid bound. The maps `w ↦ λ w` must be rational, so they are taken in the
torus that fixes `x₀`: these are the *rotations* defined below. For an imaginary quadratic field
`λ = u / ū`; treat `u` and `ū` as independent variables and interpolate to `u = 0`, `ū = 1`
(`Torus`).
-/

open Matrix Matrix.Module Size NumberField MvPolynomial

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} (c : D.Chart)

/-- Let `Λ` be a functional of order at most `m` at the base point, and `T(z)` a polynomial in the
coordinates that agrees there with `G` to order `m`. A real automorphism `g` that fixes the base
point acts on `z` by its matrix `M` in the basis of the chart, so its Jacobian determinant is
`det M`. Hence `Λ` of the translate of `G` in weight `w` is `(det M) ^ w Λ (T (M z))`. -/
theorem Chart.dual_slashHom {m} {Λ : Module.Dual ℂ D.holomorphic}
    (order : ∀ F ∈ D.vanishingIdeal D.basePoint (m + 1), Λ F = 0) {G} {T : MvPolynomial _ ℂ}
    (taylor : G - T.aeval c.coordinate ∈ D.vanishingIdeal D.basePoint (m + 1))
    {g : Matrix (Fin n) (Fin n) ℝ} (hg : D.IsRealAut g) (fixes : g *ᵥ D.base = D.base)
    {M : Matrix (Fin D.dim) (Fin D.dim) ℂ}
    (matrix : g.map Complex.ofReal * c.basis = c.basis * M) (w) :
    Λ (hg.slashHom w G) = M.det ^ w * Λ (T.aeval (M • c.coordinate)) := by
  -- The automorphism keeps the order of the remainder.
  have remainder : Λ (hg.slashHom w (G - T.aeval c.coordinate)) = 0 :=
    order _ <| hg.slashHom_mem_vanishingIdeal.2 <| by
      simpa only [IsMorphism.onDomain, basePoint, fixes] using taylor
  -- It acts linearly on the coordinates.
  have linear (p) : hg.pullback (c.coordinate p) = (M • c.coordinate) p :=
    c.pullback_coordinate _ fixes matrix p
  have jacobian : c.autJacobian hg = (algebraMap ℂ _).mapMatrix M := by
    ext1 p q
    simp [autJacobian, linear, derivation_coordinate, Algebra.algebraMap_eq_smul_one]
  rw [map_sub, map_sub, sub_eq_zero] at remainder
  rw [remainder, c.slashHom_eq, jacobian, ← RingHom.map_det, comp_aeval_apply, ← map_pow,
    ← Algebra.smul_def]
  simp [linear, smul_def]

/-- Let `Λ` be a functional, `T` a polynomial in the coordinates `z` and `P` an invertible matrix.
Then `Λ (T (M z))`, for `M = P diag(χ) P⁻¹`, is a polynomial in `χ` of degree at most that of
`T`. -/
theorem Chart.exists_eval_eq_dual_aeval (Λ : Module.Dual ℂ D.holomorphic) (T : MvPolynomial _ ℂ)
    (P : GL (Fin D.dim) ℂ) : ∃ Q : MvPolynomial _ ℂ, Q.totalDegree ≤ T.totalDegree ∧
      ∀ χ, Q.eval χ = Λ (T.aeval (conjDiagonal P χ • c.coordinate)) := by
  -- The entries of `M z` are linear forms `S p` in `χ`, with functions as coefficients.
  let S := (of fun p r => P.1 p r • (P⁻¹.1 • c.coordinate) r).toMvPolynomial
  have eval_S (χ) : conjDiagonal P χ • c.coordinate = fun p => (S p).eval (algebraMap ℂ _ ∘ χ) := by
    rw [conjDiagonal_apply, mul_smul, smul_def]
    simp [S, toMvPolynomial_eval_eq_apply, mulVec, dotProduct, Algebra.smul_def, mul_right_comm]
  -- Apply `Λ` to the coefficients of `T(S)`.
  obtain ⟨Q, support, value⟩ := (T.aeval S).exists_eval_eq_dual ℂ Λ
  refine ⟨Q, (Finset.sup_mono support).trans <|
    (totalDegree_aeval_le_mul (toMvPolynomial_totalDegree_le _) T).trans (by omega), fun χ => ?_⟩
  rw [value, eval_S]
  exact congrArg Λ (comp_aeval_apply S ((aeval _).restrictScalars ℂ) T)

variable {c} {V : Set (Fin D.dim)}

/-!
### Rotations

A point `x` of the domain is a vector of `𝔤_ℝ`, and `ad (i x)` has the eigenvalues `-1, 0, 1`; it is
the Hodge grading, up to sign. In general a *grading* is a vector `h` with `ad h` diagonalisable
with integer eigenvalues, the *degrees*; `IsBoundedGrading 1 h` says that they lie in `{-1, 0, 1}`.
Let `h` have coordinates in a number field `K`. For `u ∈ Kˣ` the automorphism `u ^ h` multiplies the
part of degree `d` by `u ^ d`. The *rotation* `torusNorm h u` is the product `∏_φ φ(u ^ h)` of its
conjugates, over the complex embeddings `φ` of `K`. If `h` lies in a rational torus `𝔷` that fixes
`x₀` (`IsTorusAt`), the factors commute and fix `x₀`, and the product is rational.

For `𝔰𝔩₂`, the base point `i ∈ ℍ` and `K = ℚ(i)`, the rotation for `u = a + b i` is conjugation by
the matrix with the rows `(a, b)` and `(-b, a)`, or by its inverse. It multiplies tangent vectors at
`i` by `u / ū` or `ū / u`.
-/

namespace IsTorusAt

variable {K : IntermediateField ℚ ℂ} [NumberField K] {𝔷 : Submodule ℚ (Fin n → ℚ)} {h : Fin n → K}
  (torus : D.IsTorusAt 𝔷 D.base) (mem : h ∈ 𝔷.piBaseChange K) (short : D.IsBoundedGrading 1 h)
include torus mem short

/-- **Rotations are diagonal on the tangent space.** Let `h` be a grading over `K` with the degrees
`-1, 0, 1`, in a torus that fixes the base point. The columns of `c.basis` are a basis of the
tangent space there; let `ad h` send those with index in `V` to zero and fix the others. For
`u ∈ Kˣ`, the rational matrix `torusNorm h u = ∏_φ φ(u ^ h)` acts in this basis by `P diag(χ) P⁻¹`,
for one `P` and `χ p = ∏_φ φ(u) ^ a p φ`. The exponents `a p φ` lie in `{-1, 0, 1}` and are
nonnegative for the inclusion `φ₀ : K ⊆ ℂ`.

Regard the `φ(u)` as independent variables. Putting `φ₀(u) = 0` and the others to `1` turns `χ p`
into `0 ^ a p φ₀`, and the matrix into the coordinate projection onto the directions `V`. For
`K` imaginary quadratic and `h̄ = -h`, the product is `(u / ū) ^ h`, which fixes the directions `V`
and multiplies the others by `u / ū`. -/
theorem exists_torusNorm_mul_basis (ad_mul_basis :
    D.ad ℂ (algebraMap K ℂ ∘ h) * c.basis = c.basis * (1 - diagonal (α := ℂ) (V.indicator 1))) :
    ∃ (P : GL (Fin D.dim) ℂ) (a : Fin D.dim → (K →+* ℂ) → ℤ),
    (∀ p φ, |a p φ| ≤ 1) ∧ (∀ p, 0 ≤ a p (algebraMap K ℂ)) ∧
      conjDiagonal P (0 ^ a · (algebraMap K ℂ)) = diagonal (V.indicator 1) ∧
      ∀ u, (D.torusNorm h u).1.map (Rat.cast (K := ℂ)) * c.basis =
        c.basis * conjDiagonal P fun p => ∏ φ, φ u.1 ^ a p φ := by
  -- The conjugates of `h` commute with the base point, so they act on `𝔭⁻` by matrices `A φ`.
  have conj_mem (φ : K →+* ℂ) := (Submodule.ringHom_comp_mem_piBaseChange_iff φ).2 mem
  obtain ⟨B, inverse, projection⟩ := c.exists_leftInverse_basis
  let A (φ : K →+* ℂ) := B * D.ad ℂ (φ ∘ h) * c.basis
  have acts (φ : K →+* ℂ) : D.ad ℂ (φ ∘ h) * c.basis = c.basis * A φ := by
    have base : Commute (D.ad ℂ (φ ∘ h)) (D.ad ℂ (hodgeCocharacter D.base)) :=
      .symm <| D.commute_ad_of_lie_eq_zero <|
        Submodule.smul_mem _ _ (ofReal_mem_centralizer torus.le_stabilizer) _ (conj_mem φ)
    have minus : Commute (D.ad ℂ (φ ∘ h)) (D.projMinus D.base) :=
      (base.mul_right (base.sub_right (.one_right _))).smul_right _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projection, ← minus.eq,
      Matrix.mul_assoc, c.projMinus_mul]
  -- These commute and have the eigenvalues `-1, 0, 1`, as the basis cancels. Diagonalise them.
  have cancel {X Y : Matrix (Fin D.dim) (Fin D.dim) ℂ} : c.basis * X = c.basis * Y → X = Y :=
    (mul_right_injective_of_inv B c.basis inverse ·)
  have commute (φ ψ) : Commute (A φ) (A ψ) := cancel <| by
    simp only [← c.basis.mul_assoc, ← acts, Matrix.mul_assoc _ c.basis]
    rw [← Matrix.mul_assoc, D.commute_ad_of_lie_eq_zero (torus.lie_comp_comp mem φ ψ),
      Matrix.mul_assoc]
  have integer (φ) : (A φ).IsDiagonalizable ((↑) '' Set.Icc (-1 : ℤ) 1) := by
    refine isDiagonalizable_iff_pow_three.2 (cancel ?_)
    rw [← pow_mul_eq_mul_pow_of_mul_eq_mul (acts φ), D.isBoundedGrading_one_iff.1 (short.comp φ),
      acts]
  obtain ⟨P, a, le, A_eq : ∀ φ, A φ = conjDiagonal P (a · φ)⟩ :=
    exists_forall_eq_conjDiagonal_intCast commute integer
  -- One minus the matrix of `h` itself is the projection onto `V`. So the eigenvalues `b p` of this
  -- matrix are zero or one.
  set b := (a · (algebraMap K ℂ))
  have onto : conjDiagonal P (1 - fun p => (b p : ℂ)) = diagonal (V.indicator 1) := by
    rw [map_sub, map_one, ← A_eq, sub_eq_iff_comm, eq_comm]
    exact cancel ((acts _).symm.trans ad_mul_basis)
  have weight (p) : b p = 0 ∨ b p = 1 := by
    obtain ⟨r, eq⟩ : 1 - (b p : ℂ) ∈ Set.range (V.indicator 1) := by
      rw [← spectrum_diagonal, ← onto, spectrum_conjDiagonal]
      exact ⟨p, rfl⟩
    simpa [eq, sub_eq_zero, or_comm, eq_comm (a := (1 : ℂ))] using
      V.indicator_eq_zero_or_self (M := ℂ) 1 r
  have nonneg (p) : 0 ≤ b p := by grind
  have limit : conjDiagonal P (0 ^ b ·) = diagonal (V.indicator 1) := by
    rw [← onto]
    congr with p
    obtain eq | eq := weight p <;> simp [eq]
  exact ⟨P, a, (abs_le.2 <| le · ·), nonneg, limit,
    fun u ↦ torus.torusNorm_mul_eq_mul_conjDiagonal (short.mem_cocharacters mem) u
      fun φ ↦ by rw [acts, A_eq]⟩

end IsTorusAt

namespace HasSmallSpecialBasePoint

variable {τ : GrowthScale} {t : ℕ} (small : D.HasSmallSpecialBasePoint τ t)
    (hτ : τ.DimAbsorbs (2 ^ ·))
  (factors : ∃ ε ∈ D.centroid ℂ, IsIdempotentElem ε ∧
    ε * c.basis = c.basis * diagonal (α := ℂ) (V.indicator 1))
include small factors

/-- **The grading of the complementary factor.** Let `ε` be the projection of the complex Lie
algebra onto a direct factor, that is, an idempotent of the centroid. Let it fix the basis vectors
in `V` of the chart and send the others to zero. Then `ad ν` acts on them as `1 - ε`, for a grading
`ν` with the degrees `-1, 0, 1` in a torus that fixes the base point `x₀` and whose centraliser has
denominator at most `τ (t + 19)`. One takes `ν = (1 - ε) μ`, for the Hodge grading `μ = i x₀`. The
main theorem finds a number field `K` for the coordinates of `ν`, and then calls this vector `h`. -/
theorem exists_grading_of_directFactor :
    ∃ 𝔷, D.IsTorusAt 𝔷 D.base ∧ D.den 𝔷.centralizer ≤ τ (t + 19) ∧
    ∃ ν ∈ 𝔷.complexSpan, D.IsBoundedGrading 1 ν ∧
      D.ad ℂ ν * c.basis = c.basis * (1 - diagonal (α := ℂ) (V.indicator 1)) := by
  -- The vector `ν = (1 - ε) μ` has the degrees `-1, 0, 1`, like `μ = i x₀`.
  obtain ⟨ε, central, idem, indicator⟩ := factors
  replace central := sub_mem (one_mem _) central
  let μ := -hodgeCocharacter D.base
  let ν := (1 - ε) *ᵥ μ
  have ad_ν : D.ad ℂ ν = (1 - ε) * D.ad ℂ μ := D.ad_mulVec_of_mem_centroid central μ
  have short : D.IsBoundedGrading 1 ν := by
    rw [D.isBoundedGrading_one_iff, ad_ν, (D.commute_ad_of_mem_centroid central μ).symm.mul_pow,
      idem.one_sub.pow_succ_eq,
      D.isBoundedGrading_one_iff.1 (isBoundedGrading_hodgeCocharacter base_mem_domain).neg]
  -- It commutes with the centraliser of a small torus `U` through `μ`.
  obtain ⟨U, torus, den, mem : D.base ∈ U.realSpan⟩ := small.exists_isTorusAt
  have μ_mem : μ ∈ U.complexSpan := neg_mem (hodgeCocharacter_mem_complexSpan_iff.2 mem)
  have commutes (x) (hx : x ∈ U.centralizer.complexSpan) : ⁅ν, x⁆ = 0 := by
    rw [← D.ad_mulVec, ad_ν, ← mulVec_mulVec, D.ad_mulVec,
      D.lie_eq_zero_of_le_centralizer le_rfl μ_mem hx, mulVec_zero]
  -- The basis lies in `𝔭⁻`, so it has the weight one for `μ`.
  have one : D.ad ℂ μ * c.basis = c.basis := ext_iff_mulVec.2 fun v ↦ by
    simpa [μ, neg_eq_iff_eq_neg, neg_mulVec, ← mulVec_mulVec, -lie_skew] using!
      Cocharacter.mem_tangent_iff.1 (c.basis_mulVec_mem v)
  exact ⟨_, torus.centralizer_centralizer, by rwa [D.centralizer_centralizer_centralizer], ν,
    (D.centralizer_piBaseChange ..).le commutes, short,
    by simp [ad_ν, Matrix.mul_assoc, one, Matrix.sub_mul, Matrix.mul_sub, indicator]⟩

variable {e m w : ℕ} (lt : m + w < e) (hm : m ≤ 2 ^ τ t) {ι : Type}
  {Λ : ι → Module.Dual ℂ D.holomorphic}
  (order : ∀ i, ∀ F ∈ D.vanishingIdeal D.basePoint (m + 1), Λ i F = 0)
include hτ lt hm order

/-- **Derivatives along a factor can be removed.** Let `τ t` bound the Lie algebra and its CM point
`x₀` (`small`), let `2 ^ τ.dim s ≤ τ.dim (s + 1)` for all `s` (`hτ`), and let `V` be the
coordinates of a direct factor (`factors`). Let the `Λ i` be functionals of order at most
`m ≤ 2 ^ τ t` at `x₀`: they are zero on the functions that vanish there to order `m + 1`. For each
rational automorphism `g` of denominator at most `2 ^ τ (t + 114)`, a bound that the rotations obey,
let the values `Λ i (G i ∣ g)` on the translates in weight `w` have a common denominator and
conjugates at most `2 ^ e`, where `m + w < e`. Take Taylor polynomials `T i` of the `G i` of order
`m` at `x₀`. Put the variables outside `V` to zero in `T i` and apply `Λ i`; that is, apply to `G i`
the terms of `Λ i` with derivatives along `V` only. The results have a common denominator and
conjugates at most `2 ^ (e τ (t + 200))`. The hypothesis on `e` lets it absorb the degree `m` of the
polynomial to interpolate and the `w`-th power of the Jacobian determinant of a rotation. -/
theorem exists_taylor_hasSmallDenominator {G : ι → D.holomorphic}
    (translates : ∀ g (hg : g ∈ D.autDenLE (2 ^ τ (t + 114))),
      HasSmallDenominator e fun i => Λ i (hg.1.slashHom w (G i))) :
    ∃ T : ι → MvPolynomial _ ℂ,
      (∀ i, G i - (T i).aeval c.coordinate ∈ D.vanishingIdeal D.basePoint (m + 1)) ∧
      HasSmallDenominator (e * τ (t + 200))
        fun i => Λ i ((T i).aeval (V.indicator c.coordinate)) := by
  choose T degree taylor using fun i => c.exists_taylor_sub_mem_vanishingIdeal D.basePoint (G i) m
  refine ⟨T, taylor, ?_⟩
  -- The grading of the other factor is a vector `h` over a small field `K`. The norm of `u ^ h` has
  -- the characters `χ u` as eigenvalues.
  obtain ⟨𝔷, torus, den, ν, ν_mem, ν_short, graded⟩ := small.exists_grading_of_directFactor factors
  have disc : D.DiscrLE τ (t + 19) := small.discrLE.mono le_self_add
  obtain ⟨K, hK : K.IsSmallNumberField τ (t + 44), h, mem, short, rfl⟩ :=
    torus.exists_isSmallNumberField hτ disc den ν_mem ν_short (by small)
  have := hK.numberField
  obtain ⟨P, a, abs_le, nonneg, limit : conjDiagonal P _ = diagonal (V.indicator 1), matrix⟩ :=
    torus.exists_torusNorm_mul_basis mem short graded
  let χ (u : Kˣ) (p) := ∏ φ : K →+* ℂ, φ u.1 ^ a p φ
  replace matrix (u) : (D.torusNorm h u).1.map (↑) * c.basis = c.basis * conjDiagonal P (χ u) :=
    matrix u
  -- The `Λ i (T i (P diag(x) P⁻¹ z))` are polynomials `Q i` in `x`. We want their values at the
  -- point `χ₀` where `P diag(χ₀) P⁻¹` is the projection onto `V`.
  have polynomial (i) : ∃ Q : MvPolynomial _ ℂ, Q.totalDegree ≤ (T i).totalDegree ∧
      ∀ x, Q.eval x = Λ i ((T i).aeval (conjDiagonal P x • c.coordinate)) :=
    c.exists_eval_eq_dual_aeval (Λ i) (T i) P
  choose Q Q_le value using polynomial
  set χ₀ := fun p ↦ (0 : ℂ) ^ a p (algebraMap K ℂ)
  have collapsed (i) : (Q i).eval χ₀ = Λ i ((T i).aeval (V.indicator c.coordinate)) := by
    rw [value, limit]
    congr with p
    simp [diagonal_apply, Set.indicator]
  -- So it suffices to bound the values at the small integers `u`.
  suffices values : ∀ u : Kˣ, IsIntegral ℤ u.1 → house u.1 ≤ (2 ^ τ (t + 74) : ℕ) →
      HasSmallDenominator (e * τ (t + 106)) fun i => (Q i).eval (χ u) by
    have interpolated : HasSmallDenominator (e * τ (t + 106) * τ (t + 114))
        fun i => (Q i).eval χ₀ :=
      hK.hasSmallDenominator_eval _ abs_le nonneg (fun i => (Q_le i).trans (degree i))
        (lt_mul_of_lt_of_one_le (by omega) (τ.one_le _)) (by small) values
    simpa only [collapsed] using interpolated.of_mul_mul
  -- On the scale `2 ^ τ` the norm has a small denominator. So the `Λ i` are small on the translates
  -- by it.
  intro u integral u_le
  have below : D.torusNorm h u ∈ D.autDenLE (2 ^ τ (t + 114)) :=
    torus.torusNorm_mem_autDenLE_of_house_le (τ := τ.expSameDim) hτ
      ⟨disc.pow_le, τ.le_two_pow_of_le disc.natAbs_det_le⟩ (τ.le_two_pow_of_le den) hK.finrank_le
      mem short integral u_le
  -- These values are `J ^ w Q i (χ u)` (`dual_slashHom`). Divide by the Jacobian determinant `J`,
  -- which is a small algebraic number.
  let J := ∏ p, χ u p
  have fixes : D.torusNorm h u • D.base = D.base :=
    (torus.torusNorm_fixes (short.mem_cocharacters mem) u).1
  have translated (i) : Λ i (below.1.slashHom w (G i)) = J ^ w * (Q i).eval (χ u) := by
    rw [value, c.dual_slashHom (order i) (taylor i) below.1 fixes (by simpa using! matrix u)]
    simp only [conjDiagonal_apply, det_units_conj, det_diagonal, J]
  have rotated (i) : (Q i).eval (χ u) = J⁻¹ ^ w * Λ i (below.1.slashHom w (G i)) := by
    simp [translated, J, χ, Finset.prod_eq_zero_iff, zpow_ne_zero]
  have conjugates (φ : K →+* ℂ) : φ u.1 ∈ smallPolyRoots (τ (t + 76)) ∅ :=
    IntermediateField.map_mem_smallPolyRoots_of_house_le
      (hK.mono (by omega)).finrank_le integral u_le φ
  have exponents (p φ) : (a p φ).natAbs ≤ τ (t + 76) :=
    le_trans (by grind [abs_le p φ]) (τ.one_le _)
  have few : Fintype.card (Fin D.dim × (K →+* ℂ)) ≤ τ.dim (t + 88) := by
    simpa [Embeddings.card] using
      by small [hK.finrank_le, small.dim_domain_le]
  have factor : J⁻¹ ∈ smallPolyRoots (τ (t + 101)) ∅ := by
    simpa only [Fintype.prod_prod_type] using inv_mem_smallPolyRoots
      (prod_mem_smallPolyRoots few fun x _ =>
        zpow_mem_smallPolyRoots (conjugates x.2) (exponents x.1 x.2))
  simpa only [rotated] using (translates _ below).pow_mul factor (by omega : w ≤ e)

omit factors in
/-- **The terms of order zero.** Let `τ t` bound the Lie algebra and its CM point `x₀`. Let the
`Λ i` be functionals of order at most `m ≤ 2 ^ τ t` at `x₀`, and let `m + w < e`. Let `H` be a
function with `H x₀ ≠ 0`. Let this value have a denominator and a numerator with conjugates at most
`2 ^ e` (`HasSmallDenominator`), and likewise the `Λ i (H ∣ g)`, for each translate in weight `w` by
a rational automorphism of denominator at most `2 ^ τ (t + 114)`. Then the same holds for the values
`Λ i 1` on the constant function, with `e τ (t + 210)` for `e`. -/
theorem hasSmallDenominator_apply_one {H} (ne : evalAtPoint D.basePoint H ≠ 0)
    (base : HasSmallDenominator e fun _ : Unit => evalAtPoint D.basePoint H)
    (translates : ∀ g (hg : g ∈ D.autDenLE (2 ^ τ (t + 114))),
      HasSmallDenominator e fun i => Λ i (hg.1.slashHom w H)) :
    HasSmallDenominator (e * τ (t + 210)) (Λ · 1) := by
  -- Put all variables to zero in Taylor polynomials of `H`. This leaves the value of `H`.
  obtain ⟨T, taylor : ∀ i, H - _ ∈ _, collapsed⟩ :=
    small.exists_taylor_hasSmallDenominator (c := D.fixedChart) (V := ∅) hτ
      ⟨0, zero_mem _, .zero, by simp⟩ lt hm order translates
  have value (i) : (T i).constantCoeff = evalAtPoint D.basePoint H := by
    rw [RingHom.sub_mem_ker_iff _ |>.1 (Ideal.pow_le_self m.succ_ne_zero (taylor i)),
      comp_aeval_apply]
    simp [Chart.coordinate]
  replace collapsed :
      HasSmallDenominator (e * τ (t + 200)) (evalAtPoint D.basePoint H • (Λ · 1)) := by
    simpa [value, Algebra.algebraMap_eq_smul_one] using! collapsed
  -- Divide by this value.
  have cost : e * τ (t + 200) + e ≤ e * τ (t + 210) := by
    grw [← mul_add_one, show τ (t + 200) + 1 ≤ τ (t + 210) by small]
  exact .mono (.of_smul collapsed ne base) cost

end HasSmallSpecialBasePoint

end HermitianDatum
