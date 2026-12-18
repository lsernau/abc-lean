import Lib.Height.Transfer.EtaleModel
import Lib.Theta.NullCone.Uniformization

/-!
# The key formula for heights

This file bounds the height of the tangent space at the origin of a torus, embedded by the theta
functions of level `N`, by the height of its theta nulls `y`. The period matrix `τ` has size `g`,
and the level is large: `largeThetaLevel g` divides it. The Plücker coordinates `m` of the tangent
space, placed in the exterior square as `y ∧ dθ`, are the maximal minors of the Wronskians
`θ_a dθ_b - θ_b dθ_a`. They are modular forms of
weight `g + 1`, so `h(m) ≤ (2 g + 2 + 1 / (n + 1)) h(y) + C` for the Weil height `h`, if `n ≤ N` and
`y` has algebraic ratios (`absLogHeight_wronskianMinor_le`). The constant is effective and
independent of `τ`: it is a term of the fixed fast-growing sequence `𝒮 s = ack 5 s` (`Size.𝒮`). The
result is used for the bound on the Faltings height. It takes the place of Moret-Bailly's key
formula, an isomorphism of line bundles, which is not itself proved here.

The Segre products `p = y ⊗ m` form a constructible set of bounded size (`thetaTangentCone`),
on which `y` determines `m`. So `m` is defined over the field of `y` with `exp (π i / N²)` adjoined
(`hasRatiosIn_wronskianMinor`). The bound `‖p‖ ≤ C ‖y‖ ^ (2 g + 3)` on Siegel space passes to
degrees on curves (`isNonnegOnMovableCurves_segreProduct`) and then to heights, by the steps that
also prove Arakelov's inequality.

Reference: Moret-Bailly, *Pinceaux de variétés abéliennes*, 1985 (formule clé), as in Maillot,
Rössler, *On the determinant bundles of abelian schemes*, arXiv math/0611105, §1; cf. Pazuki, *Theta
height and Faltings height*, 2012, Thm 1.1.
-/

open Matrix MvPolynomial NumberField SiegelSpace Size

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N s : ℕ} {τ τ' : SiegelSpace ι}

local notation "g" => Fintype.card ι
local notation "Minor" => ι → ThetaChar ι N × ThetaChar ι N

variable (ι N) in
/-- The cone over the Segre products `y ⊗ m` of the theta nulls `y` of level `N` and the `g × g`
minors `m` of the Wronskians `θ_a dθ_b - θ_b dθ_a` at the origin (`wronskianMinor`). A point of it
is the origin of an embedded torus together with its tangent space. -/
noncomputable abbrev thetaTangentCone : Set (ThetaChar ι N × Minor → ℂ) :=
  coneOver (fun τ : SiegelSpace ι ↦ segreProduct (τ.thetaNull N) (τ.wronskianMinor N)) .univ

namespace SiegelSpace

/-- Each maximal minor `E` of the Wronskians at the origin is an integer polynomial in the theta
nulls and their gradients, of degree at most `b` and `ℓ¹`-norm at most `2 ^ b`. Here
`b = 𝒮 (s + 10)` is ten steps above a bound `𝒮 s` for `g`. -/
theorem exists_eval_thetaNullJet_eq_wronskianMinor (hι : g ≤ 𝒮 s) (E) :
    ∃ Q ∈ smallPolysOver (𝒮 (s + 10)) ∅ _, ∀ τ : SiegelSpace ι,
      eval (τ.thetaNullJet N) Q = τ.wronskianMinor N E := by
  -- The Wronskians `θ_a ∂_j θ_b - θ_b ∂_j θ_a`, times `N / 2πi`, are the values of a matrix `A` of
  -- polynomials in variables for the nulls (`none`) and their scaled derivatives (`some j`).
  let A : Matrix ι (_ × _) (MvPolynomial (ThetaChar ι N × Option ι) ℂ) :=
    of fun j p ↦ X (p.1, none) * X (p.2, some j) - X (p.2, none) * X (p.1, some j)
  refine ⟨A.maximalMinor E, det_mem_smallPolyValues (by small) fun _ _ ↦
    sub_mem_smallPolyValues (by small) (by small), fun τ ↦ ?_⟩
  rw [wronskianMinor, maximalMinor, maximalMinor, RingHom.map_det]
  congr 1 with i j
  simp [A, wronskian, wedge_apply, fderiv_theta, thetaNullJet, thetaNull, theta,
    weightedTheta, mul_assoc, tsum_mul_left]
  field

/-! ### The nulls determine the tangent space -/

variable [NeZero N] (large : largeThetaLevel (Fintype.card ι) ∣ N)
include large

/-- Points with proportional theta nulls have proportional minors. -/
theorem proportional_wronskianMinor (nulls : Proportional (τ.thetaNull N) (τ'.thetaNull N)) :
    Proportional (τ.wronskianMinor N) (τ'.wronskianMinor N) := by
  -- Some `γ` takes `τ` to `τ'` and multiplies all theta functions by one factor `κ`.
  obtain ⟨γ, hγ, rfl⟩ := (proportional_thetaNull_iff large).1 nulls
  let κ := τ.thetaMultiplier γ
  have law : τ.wronskianMinor N =
      ((κ * κ) ^ g * (τ.tangentMap γ).det) • (γ • τ).wronskianMinor N := funext fun E ↦ by
    simpa [mul_assoc] using wronskianMinor_eq (φ := id) (α := fun _ ↦ κ)
      (by simp [κ, τ.unitaryThetaVector_smul hγ]) E
  exact .symm (.of_mem_span (Submodule.mem_span_singleton.2 ⟨_, law.symm⟩)
    (τ.wronskianMinor_ne_zero (even_of_largeThetaLevel_dvd large)))

/-- **The products of the nulls and the minors of the Wronskians are a modular immersion**
(`IsModularImmersion`, whose argument `2 g + 3` is twice the weight): a null has weight `1 / 2` and
a minor has weight `g + 1`. They are integer polynomials in the nulls and their gradients, of
degree at most `b` and `ℓ¹`-norm at most `2 ^ b`. Here `b = 𝒮 (N + 20)` depends on `N` alone, as
`g ≤ N` at a large level. -/
theorem isModularImmersion_segreProduct : IsModularImmersion N (2 * g + 3) (𝒮 (N + 20))
    fun τ : SiegelSpace ι ↦ segreProduct (τ.thetaNull N) (τ.wronskianMinor N) := by
  have even := even_of_largeThetaLevel_dvd large
  refine ⟨four_dvd_of_largeThetaLevel_dvd large, fun (c, E) ↦ ?polynomial, ?law,
    .segreProduct fun τ _ ↦ segreProduct_ne_zero.2
      ⟨τ.thetaNull_ne_zero large, τ.wronskianMinor_ne_zero even⟩⟩
  case polynomial =>
    obtain ⟨Q, small, value⟩ := exists_eval_thetaNullJet_eq_wronskianMinor (N := N)
      ((le_of_largeThetaLevel_dvd large).trans 𝒮.strictMono.le_apply) E
    exact ⟨X (c, none) * Q, by small, by simp [value, thetaNullJet, thetaNull, segreProduct]⟩
  case law =>
    -- The matrix `γ` takes the characteristic `c` to some `φ c`, up to the multiplier `κ` and a
    -- root of unity `ζ c`. A minor has `2 g` such factors, and the factor `det R` of modulus
    -- `|κ|²`.
    choose ζ φ law using (exists_unitaryThetaVector_eq_thetaMultiplier_mul (ι := ι) · even)
    refine ⟨fun γ (c, E) ↦ (ζ γ c * ∏ j, ζ γ (E j).1 * ζ γ (E j).2, φ γ c,
      Prod.map (φ γ) (φ γ) ∘ E), fun γ τ ↦ ?_⟩
    set κ := τ.thetaMultiplier γ
    let a (c) := κ * (ζ γ c : ℂˣ)
    let R := τ.tangentMap γ
    have null (c) : τ.thetaNull N c = a c * (γ • τ).thetaNull N (φ γ c) := by
      simpa only [unitaryThetaVector_zero, mulVec_zero] using law γ c τ 0
    have minor (E) : τ.wronskianMinor N E = (∏ j, a (E j).1 * a (E j).2) *
        (R.det * (γ • τ).wronskianMinor N (Prod.map (φ γ) (φ γ) ∘ E)) :=
      wronskianMinor_eq (law γ · τ) E
    have modulus : ‖κ ^ (2 * g + 1) * R.det‖ = ‖κ‖ ^ (2 * g + 3) := by
      rw [norm_mul, norm_pow, norm_det_tangentMap, ← pow_add]
    refine ⟨_, modulus, funext fun (c, E) ↦ ?_⟩
    simp [segreProduct, Subgroup.smul_def, Units.smul_def, a, null c, minor E,
      Finset.prod_mul_distrib]
    ring

/-- **The cone over the products `y ⊗ m` is constructible.** Whether a vector lies on the cone
depends only on which polynomials over `ℤ[ζ]` of degree and logarithmic height at most `𝒮 (N + 170)`
vanish at it. -/
theorem _root_.isConstructibleOfSize_thetaTangentCone :
    IsConstructibleOfSize (𝒮 (N + 170)) {thetaRootOfUnity N} (thetaTangentCone ι N) :=
  have hN : N ≤ 𝒮 N := 𝒮.strictMono.le_apply
  (isModularImmersion_segreProduct large).isConstructibleOfSize (s := N + 30) absorbs_id (by
    small [absorbs_id, (ZMod.card N).trans_le hN, (le_of_largeThetaLevel_dvd large).trans hN])

/-- **The tangent space at the origin is defined over the field of the nulls** with a root of unity
adjoined. A field that contains `exp (π i / N²)` and the ratios of the theta nulls contains the
ratios of the minors. -/
theorem hasRatiosIn_wronskianMinor {k : IntermediateField ℚ ℂ} (root : thetaRootOfUnity N ∈ k)
    (ratios : HasRatiosIn k (τ.thetaNull N)) : HasRatiosIn k (τ.wronskianMinor N) := by
  -- An automorphism `ρ` over `k` preserves the cone. So it takes the nulls and the minors of `τ` to
  -- those of some `τ'`, up to factors.
  refine .of_forall_ringEquiv fun ρ fixes ↦ ?_
  have cone := isConstructibleOfSize_thetaTangentCone large
  obtain ⟨τ', -, above⟩ :
      segreProduct (ρ ∘ τ.thetaNull N) (ρ ∘ τ.wronskianMinor N) ∈ thetaTangentCone ι N := by
    rw [← comp_segreProduct]
    exact cone.ringHom_comp_mem ρ (by simpa using fixes ⟨_, root⟩) ⟨τ, trivial, .rfl⟩
  rw [proportional_segreProduct_iff (τ'.thetaNull_ne_zero large)
    (τ'.wronskianMinor_ne_zero (even_of_largeThetaLevel_dvd large))] at above
  -- It fixes the nulls, and these determine the minors.
  have fixed : Proportional (τ.thetaNull N) (ρ ∘ τ.thetaNull N) := ratios.proportional_comp fixes
  have nulls : Proportional (τ.thetaNull N) (τ'.thetaNull N) := fixed.trans above.1.symm
  exact (proportional_wronskianMinor large nulls).trans above.2

/-! ### From norms to heights -/

open FunctionField.CartierBDivisor in
/-- **The degree of `y ⊗ m` against that of the nulls `y`.** Let `X` be an affine variety over the
algebraic numbers that is étale over affine space (`EtaleModel`). Let the regular functions `x` map
its points to the cone over the products `y_c m_E` of the theta nulls and the minors of the
Wronskians, with `x (a, E) = 1`. The column `x (·, E)` is a multiple of `y`. Then
`deg x ≤ (2 g + 3) deg y` on all curves through the generic point. -/
theorem isNonnegOnMovableCurves_segreProduct {K : Type} [Field K] [Algebra AlgebraicNumber K] {d}
    {ξ : Fin d → K} {X : EtaleModel AlgebraicNumber ξ} {x : ThetaChar ι N × Minor → X.ring}
    (cone : ∀ q : X.Point, q ∘ x ∈ thetaTangentCone ι N) {a E} (one : x (a, E) = 1) :
    ((2 * g + 3) • hyperplaneDivisor AlgebraicNumber (fun c ↦ x (c, E) : _ → K) -
      hyperplaneDivisor AlgebraicNumber (x · : _ → K)).IsNonnegOnMovableCurves := by
  -- Each point is proportional to some `P τ₀`, and its column `y` to the nulls of `τ₀`.
  let P (τ : SiegelSpace ι) := segreProduct (τ.thetaNull N) (τ.wronskianMinor N)
  have modular := isModularImmersion_segreProduct large
  let y := x ∘ (·, E)
  choose τ₀ _ above using cone
  have column (q : X.Point) : Proportional ((τ₀ q).thetaNull N) (q ∘ y) :=
    ((above q).column_and_row_of_segreProduct (i := a) (by simp [one])).1
  -- On the universal cover `B` the column is proportional to `θ(τ)`, with `τ` holomorphic. As the
  -- nulls determine the minors, `x` is proportional to `P τ`.
  obtain ⟨B⟩ : Nonempty X.Cover := inferInstance
  obtain ⟨τ, hτ, nulls⟩ := B.p.exists_proportional_thetaNull large (B.holomorphic_comp y)
    fun z ↦ ⟨_, trivial, column (B z)⟩
  have products (z) : Proportional (B z ∘ x) (P (τ z)) := by
    have same := (column (B z)).trans (nulls z)
    exact (above _).symm.trans (same.segreProduct (proportional_wronskianMinor large same))
  have hP : B.p.Holomorphic (fun z ↦ P (τ z)) := by
    simpa using hτ.comp_left fun z ↦ modular.analyticAt (τ z)
  -- The bound `‖P‖ ≤ C ‖θ‖ ^ (2 g + 3)` on Siegel space compares the degrees, with the weight `1`.
  obtain ⟨C, P_le⟩ := modular.exists_norm_le
  have bound (z) : ‖(1 : ℂ)‖ * ‖P (τ z)‖ ^ 1 ≤ C * ‖(τ z).thetaNull N‖ ^ (2 * g + 3) := by
    simpa using P_le (τ z)
  have weight : B.p.Plurisubharmonic fun _ ↦ ENNReal.log ‖(1 : ℂ)‖ₑ :=
    fun _ ↦ SeveralVariables.plurisubharmonicAt_log_enorm analyticAt_const
  simpa using! X.isNonnegOnMovableCurves_of_mul_norm_le (S := y) (i₀ := a) one one
    (hτ.thetaNull N) hP
    nulls products fun _ ↦ ⟨fun _ ↦ 1, C, weight, one_ne_zero, bound⟩

/-- **A height bound in place of Moret-Bailly's key formula.** Embed the torus of `τ` by the theta
functions of level `N`, and let `m` be the Plücker coordinates of its tangent space at the origin.
Let `largeThetaLevel g` divide `N`, let `n ≤ N`, and let the nulls `y` have algebraic ratios.
Then the Weil heights satisfy
`h(m) ≤ (2 g + 2 + 1 / (n + 1)) h(y) + 𝒮 (𝒮 (N + 190))`; the offset is generous. -/
theorem absLogHeight_wronskianMinor_le {n : ℕ} (hn : n ≤ N)
    (algebraic : HasRatiosIn (algebraicClosure ℚ ℂ) (τ.thetaNull N)) :
    absLogHeight (τ.wronskianMinor N) ≤
      (2 * g + 2 + 1 / (n + 1 : ℝ)) * absLogHeight (τ.thetaNull N) + 𝒮 (𝒮 (N + 190)) := by
  -- The minors have algebraic ratios too, so the height of `y ⊗ m` is `h(y) + h(m)`.
  have hN : N ≤ 𝒮 N := 𝒮.strictMono.le_apply
  have root := Siegel.thetaRootOfUnity_mem_smallPolyRoots hN
  have minors : HasRatiosIn (algebraicClosure ℚ ℂ) (τ.wronskianMinor N) :=
    hasRatiosIn_wronskianMinor large (smallPolyRoots_subset_algebraicClosure root) algebraic
  have nulls_ne := τ.thetaNull_ne_zero large
  have minors_ne := τ.wronskianMinor_ne_zero (even_of_largeThetaLevel_dvd large)
  have sum := absLogHeight_segreProduct algebraic minors nulls_ne minors_ne
  -- Take algebraic coordinates `p` of `y ⊗ m` with an entry `p (a, E) = 1`. Its column `p (·, E)`
  -- is a multiple of `y`.
  obtain ⟨p, ⟨a, E⟩, one, above⟩ := (algebraic.segreProduct minors).exists_proportional
    (segreProduct_ne_zero.2 ⟨nulls_ne, minors_ne⟩)
  have column : Proportional (τ.thetaNull N) (algebraMap _ ℂ ∘ p ∘ (·, E)) :=
    (above.column_and_row_of_segreProduct (i := a) (by simp [one])).1
  -- The cone has small equations, so the inequality of degrees passes to heights.
  have cone : IsSmallConstructible (𝒮 (N + 170)) (thetaTangentCone ι N) :=
    (isConstructibleOfSize_thetaTangentCone large).mono le_rfl
      (Set.singleton_subset_iff.2 (by small [root]))
  have heights : absLogHeight p ≤
      ((2 * g + 3 : ℕ) + 1 / (n + 1 : ℝ)) * absLogHeight (p ∘ (·, E)) + 𝒮 (𝒮 (N + 190)) :=
    cone.absLogHeight_le_of_degree_le (by
      small [absorbs_id, (ZMod.card N).trans_le hN, (le_of_largeThetaLevel_dvd large).trans hN])
      (degrees := (isNonnegOnMovableCurves_segreProduct large · ·)) (n_le := by small [hn.trans hN])
      (mem := ⟨τ, trivial, above⟩) one
  rw [← above.absLogHeight_eq_of_comp, sum, ← column.absLogHeight_eq_of_comp] at heights
  push_cast at heights
  linear_combination heights

end SiegelSpace
