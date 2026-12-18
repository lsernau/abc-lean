import Lib.BDivisor.CurvatureCriterion
import Lib.Complex.Curvature.Metric
import Lib.Complex.HermitianNorm
import Lib.Derivation.ComplexFlow
import Lib.Resolution.LocalUniformization
import Lib.Valuation.Derivation.LogDual

/-!
# Pluricanonical forms from a negatively curved metric

This file constructs a pluricanonical form with controlled poles on a variety that maps to a
negatively curved space. The variety has the function field `K` over `ℚ`, and functions `F` in
`K` map it to a domain `O` with a negatively curved metric `‖θ‖`. We write `τ` for a transcendence
basis of `K`, `partials ℚ τ a` for the derivations `∂/∂τₐ`, and `f` for an embedding of `K` in `ℂ`,
that is, a generic point.

Poles are measured at places, without a choice of model: a valuation ring `V` of the abstract field
`ℂ` gives a place of `K` through `f`. A form has allowed poles at `V` if it has values in `V` on a
given set `𝓕 V` of derivations. For example, the derivation `z ∂/∂z` allows the pole of `dz / z`.

Let the pulled-back metric be nondegenerate at `f`. For each place let its volume form be at most
`max |ω|²` at all embeddings, for finitely many algebraic top forms `ω` with allowed poles near it
(`IsVolumeBoundedNear`). Then some pluricanonical form `s (dτ) ^ m ≠ 0` and its products with the
`τ j` have allowed poles everywhere
(`exists_pluricanonicalForm_of_isVolumeBoundedNear`). Indeed the logarithm `w` of the volume form
has `det (∂∂̄ w) ≥ exp w`, so a divisor that bounds its growth is big. For
logarithmic poles the hypothesis follows from Schwarz's lemma. This is applied to the moduli of
hypersurfaces.

Reference: Brunebarbe, Cadorel, Hyperbolicity of varieties supporting a variation of Hodge
structure, 2020, Thm 1.6, Prop. 2.4 (arXiv numbering); cf. Zuo, 2000.
-/

open Filter FunctionField CartierBDivisor SeveralVariables Topology

variable {K : Type} [Field K] [CharZero K] {p : ℕ}

variable {ν W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {θ : (ν → ℂ) → (ν → ℂ) →ₗ[ℂ] W} {O : Set (ν → ℂ)}

/-! ### The volume form of an algebraic map -/

variable (θ) in
/-- The density of the volume form of the metric `‖θ‖` pulled back by a tuple `F` of functions in a
`ℚ`-algebra `A`, in the coordinates `τ`, at a complex point `x` of `A`: the Gram determinant of the
partial derivatives `∂F/∂τₐ`. -/
noncomputable def volumeDensity {A : Type} [CommRing A] [Algebra ℚ A] (F : ν → A) (τ : Fin p → A)
    (x : A → ℂ) : ℝ :=
  gramDet fun a ↦ θ (x ∘ F) (x ∘ partials ℚ τ a ∘ F)

namespace IsNegativelyCurved

variable [Fintype ν] {τ : Fin p → K} {M : EtaleModel ℚ τ} {F : ν → M.ring}
  (hθ : IsNegativelyCurved θ O) (mem : ∀ x : M.Point, x ∘ F ∈ O)
include hθ mem

theorem continuous_volumeDensity : Continuous fun x : M.Point ↦ volumeDensity θ F M.coord x :=
  continuous_iff_continuousAt.2 fun x ↦ hθ.continuousAt_gramDet
    (Continuous.continuousAt (by fun_prop)) (mem x) fun _ ↦ Continuous.continuousAt (by fun_prop)

/-- Let `x` be a complex point of an étale model (an affine model of `K`, finite étale over the
complement of a hypersurface in affine space). In the local coordinates at `x` the logarithm `w` of
the volume density is a subsolution of `det (∂∂̄ w) = exp w`: its Levi form dominates the metric,
whose determinant is the density. -/
theorem mongeAmpereGE_log_volumeDensity {x : M.Point} {c : ℝ} :
    letI w (x : M.Point) := ENNReal.log ‖volumeDensity θ F M.coord x‖ₑ
    c ≤ w x → M.etale.domain.MongeAmpereGEAt w c.exp x := by
  -- Let `φ` touch `w`, with a Levi form of at most `1` on the rows of `N`.
  intro le φ touches N small
  set p := M.etale.domain
  have short (j) : leviFormDiag φ (p x) (N j) ≤ 1 := by
    simpa [SeveralVariables.normSq, Pi.single_apply, apply_ite] using! small (Pi.single j 1)
  -- Lift the line in the direction `N j` to a disc `σ` in `M`. The partial derivatives `ξ a` of `F`
  -- are holomorphic fields along it that span the velocity of `F`, so the curvature condition
  -- applies.
  let ξ (a) := partials ℚ M.coord a ∘ F
  let v (j) := ∑ a, N j a • θ (x ∘ F) (x ∘ ξ a)
  have length (j) : ‖v j‖ ^ 2 ≤ leviFormDiag φ (p x) (N j) := by
    let σ (t : ℂ) := p.sheet x (p x + t • N j)
    have analytic (G : ν → M.ring) : AnalyticAt ℂ (σ · ∘ G) 0 :=
      (M.holomorphic_comp G x).comp_of_eq (by fun_prop) (by simp [p])
    have velocity : deriv (σ · ∘ F) 0 = ∑ a, N j a • x ∘ ξ a := by
      rw [(M.holomorphic_comp F).deriv_comp_sheet (by fun_prop) (by simp [p]), M.fderiv_comp]
      simp [ξ, deriv_smul_const]
    have tangent : deriv (σ · ∘ F) 0 ∈ Submodule.span ℂ (Set.range (σ 0 ∘ ξ ·)) :=
      (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨N j, by simp [σ, velocity]⟩
    have curvature : LaplacianGE (fun t ↦ ENNReal.log ‖gramDet fun a ↦ θ (σ t ∘ F) (σ t ∘ ξ a)‖ₑ)
        (‖θ (σ 0 ∘ F) (deriv (σ · ∘ F) 0)‖ ^ 2) :=
      hθ.laplacianGE (analytic F) (mem _) (analytic <| ξ ·) tangent
    -- The Gram determinant is the density, and the squared speed is `‖v j‖²`.
    simpa [v, σ, velocity] using touches.le_leviFormDiag curvature
  -- So the vectors `v j` have length at most one. Take the exponential of `c ≤ w x`.
  have density : c.exp ≤ volumeDensity θ F M.coord x := by
    simpa [← EReal.exp_le_exp_iff, ENNReal.ofReal_le_iff_le_toReal, volumeDensity, gramDet] using le
  calc c.exp * ‖N.det‖ ^ 2 ≤ gramDet v := by
        grw [gramDet_sum_smul, density, mul_comm, volumeDensity]
    _ ≤ 1 := by
        grw [gramDet_le_exp, length, short]
        simp

end IsNegativelyCurved

/-! ### Bounds for the volume on a function field -/

variable {F : ν → K} {τ : Fin p → K} {f : K →ₐ[ℚ] ℂ}
  {V₀ : ValuationSubring ℂ} {𝓕 𝓕' : ValuationSubring ℂ → Set (Derivation ℚ ℂ ℂ)}

variable (θ F τ f V₀ 𝓕) in
/-- The volume form of the metric `‖θ‖`, pulled back by the tuple `F` of functions in `K`, has at
most prescribed poles near the place `V₀`; the model is the bound `|dz / z|²` for the Poincaré area
form near a puncture. Here `τ` is a transcendence basis of `K`. Precisely, there are
finitely many top forms `c dτ` on `K` such that the volume form is at most `max |c dτ|²` at all
embeddings of `K` in `ℂ`. Carried to `ℂ` by the fixed embedding `f`, these forms have values in `V`
on the derivations in `𝓕 V`, for each valuation ring `V` of `ℂ` near `V₀` in the constructible
topology. The sets `𝓕 V` fix the allowed poles: `z ∂/∂z` allows `dz / z`. -/
def IsVolumeBoundedNear : Prop :=
  ∃ S : Finset K, (∀ φ : K →ₐ[ℚ] ℂ, volumeDensity θ F τ φ ≤ ‖fun c : S ↦ φ c‖ ^ 2) ∧
    ∀ᶠ V in 𝓝 V₀, ∀ D, (∀ a, D a ∈ 𝓕 V) → ∀ c ∈ S, jacobian D (f ∘ τ) * f c ∈ V

/-- A bound for the volume form remains valid along smaller sets of derivations. -/
theorem IsVolumeBoundedNear.mono (bounded : IsVolumeBoundedNear θ F τ f V₀ 𝓕)
    (subset : ∀ᶠ V in 𝓝 V₀, 𝓕' V ⊆ 𝓕 V) : IsVolumeBoundedNear θ F τ f V₀ 𝓕' :=
  have ⟨S, le, near⟩ := bounded
  ⟨S, le, (near.and subset).mono fun _ ⟨regular, subset⟩ D mem ↦ regular D (subset <| mem ·)⟩

/-- The chain rule for a tuple `x` of functions at an embedding `φ`: a derivation `D` of `ℂ` acts as
the tangent vector with the coordinates `D (φ τᵢ)`. -/
theorem IsTranscendenceBasis.comp_algHom_eq_sum (hτ : IsTranscendenceBasis ℚ τ) (φ : K →ₐ[ℚ] ℂ)
    (D : Derivation ℚ ℂ ℂ) {ι : Type*} (x : ι → K) :
    D ∘ φ ∘ x = ∑ i, D (φ (τ i)) • φ ∘ partials ℚ τ i ∘ x :=
  funext fun j ↦ by simpa [mul_comm] using hτ.apply_algHom_eq_sum φ D (x j)

/-- **If one-forms bound the metric, their exterior products bound the volume form.** Pull back the
metric `‖θ‖` by the tuple `F` of functions in `K`, and let `τ` be a transcendence basis of `K`. Let
`ω a = ∑ i, A a i • d(x i)` be finitely many one-forms on `K`, given by a matrix `A` and a tuple `x`
of functions. At an embedding `φ : K → ℂ`, a derivation `D` of `ℂ` gives the tangent vector
`D ∘ φ ∘ F` at the point `φ ∘ F`, and `(A.map φ).mulVec (D ∘ φ ∘ x)` is the tuple of the values of
the `ω a` on `D`. Let the tangent vector have length at most `P φ` times the largest of these values
(`bound`), where `P` grows at most polynomially in functions `y` (`growth`) that are regular at the
place `V₀` (`mem`; places are valuation rings of `ℂ`, read on `K` through the fixed embedding `f`).
Then the volume form is at most `max |η|²`, for finitely many top forms `η` on `K` that, at each
place `V` near `V₀`, have values in `V` on all derivations on which the `ω a` do. -/
theorem isVolumeBoundedNear_of_oneForms (hτ : IsTranscendenceBasis ℚ τ)
    {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {A : Matrix α ι K} {x : ι → K} {y : β → K}
    (mem : ∀ b, f (y b) ∈ V₀) {P : (K →ₐ[ℚ] ℂ) → ℝ} (growth : IsPolyBounded ⊤ P (· ∘ y))
    (bound : ∀ (φ : K →ₐ[ℚ] ℂ) (D : Derivation ℚ ℂ ℂ),
      ‖θ (φ ∘ F) (D ∘ φ ∘ F)‖ ≤ P φ * ‖(A.map φ).mulVec (D ∘ φ ∘ x)‖) :
    IsVolumeBoundedNear θ F τ f V₀ fun V ↦ {D | ∀ a, (A.map f).mulVec (D ∘ f ∘ x) a ∈ V} := by
  -- Let `U` be the matrix of the forms in the basis `dτ`. Take their exterior products, the minors
  -- of `U`, times a power of `z = (2, y)`.
  classical
  obtain ⟨m, P_le⟩ := growth.exists_le_pow
  let U := Matrix.of fun i ↦ A.mulVec (partials ℚ τ i ∘ x)
  have value (φ : K →ₐ[ℚ] ℂ) (D : Derivation ℚ ℂ ℂ) :
      (A.map φ).mulVec (D ∘ φ ∘ x) = ∑ i, D (φ (τ i)) • U.map φ i := by
    have row (i) : (A.map φ).mulVec (φ ∘ partials ℚ τ i ∘ x) = U.map φ i :=
      funext fun a ↦ ((φ : K →+* ℂ).map_mulVec A _ a).symm
    simp only [hτ.comp_algHom_eq_sum φ D x, Matrix.mulVec_sum, Matrix.mulVec_smul, row]
  let z (o : Option β) := o.elim 2 y
  let S := Finset.image₂ (fun o I ↦ (z o ^ m) ^ p * U.maximalMinor I) .univ .univ
  refine ⟨S, fun φ ↦ ?bound, ?regular⟩
  case regular =>
    -- The value of an exterior product on `D` is the determinant of the values of its factors.
    have z_mem : ∀ o, f (z o) ∈ V₀ := Option.rec (by simp [z, map_ofNat]) mem
    filter_upwards [eventually_all.2 fun o ↦ V₀.eventually_mem (z_mem o)] with V z_mem D integral
    let J := Matrix.of fun a ↦ D a ∘ f ∘ τ
    have product (I) : jacobian D (f ∘ τ) * f (U.maximalMinor I) ∈ V := by
      rw [show jacobian D (f ∘ τ) = J.det from J.det_transpose, Matrix.maximalMinor, f.map_det,
        ← J.det_mul]
      -- The entry `(a, b)` of this product is the value of `ω (I b)` on `D a`.
      exact Matrix.det_mem_of_forall_mem fun a b ↦ by
        simpa [value, Matrix.mul_apply, J] using integral a (I b)
    refine Finset.forall_mem_image₂.2 fun o _ I _ ↦ ?_
    simpa [mul_left_comm] using mul_mem (pow_mem (pow_mem (z_mem o) m) p) (product I)
  -- Let `z o` have the largest value `R`. Then `P φ ≤ R ^ m`.
  set R := ‖φ ∘ z‖
  obtain ⟨o, largest : ‖φ (z o)‖ = R⟩ := (IsGreatest.pi_norm (φ ∘ z)).1
  have two_le : 2 ≤ R := by simpa [z, map_ofNat] using norm_le_pi_norm (φ ∘ z) none
  have short : P φ ≤ R ^ m :=
    (le_abs_self _).trans (P_le φ R two_le (pi_norm_comp_le (φ ∘ z) some))
  -- Every tangent vector `v` at `φ` is a derivation `D` with `D (φ τ) = v`, so `bound` applies to
  -- it.
  have length (v : Fin p → ℂ) :
      ‖∑ i, v i • θ (φ ∘ F) (φ ∘ partials ℚ τ i ∘ F)‖ ≤ R ^ m * ‖∑ i, v i • U.map φ i‖ := by
    obtain ⟨D, hD : ∀ i, D (φ (τ i)) = v i⟩ :=
      Derivation.exists_apply_eq_of_algebraicIndependent
        (hτ.1.map' φ.injective) v
    grw [← short]
    simpa [value, hτ.comp_algHom_eq_sum φ D F, hD] using bound φ D
  calc _ ≤ ((R ^ m) ^ p * ‖φ ∘ U.maximalMinor‖) ^ 2 := by
        simpa [Matrix.maximalMinor_map] using!
          gramDet_le_mul_norm_maximalMinor (by positivity) length
    _ = ‖(φ (z o) ^ m) ^ p • φ ∘ U.maximalMinor‖ ^ 2 := by simp [norm_smul, largest]
    _ ≤ _ := by
        -- The entries on the left are the values of members of `S`.
        gcongr
        simpa [Function.comp_def, Pi.smul_def] using pi_norm_comp_le (fun c : S ↦ φ c)
          fun I ↦ ⟨(z o ^ m) ^ p * U.maximalMinor I, by simp [S]⟩

namespace IsNegativelyCurved

variable [Fintype ν] (hθ : IsNegativelyCurved θ O) {T : Finset K}
  (regular : ∀ i, F i ∈ Algebra.adjoin ℚ (T : Set K))
  (maps : ∀ x : Algebra.adjoin ℚ (T : Set K) →ₐ[ℚ] ℂ, (fun i ↦ x ⟨F i, regular i⟩) ∈ O)
include hθ regular maps

open PowerSeries in
/-- **Schwarz's lemma** along a derivation. Let the functions `F` lie in `ℚ[T]`, for a finite set
`T`, and map the complex points of `ℚ[T]` into the domain `O` of the metric. If the Lie series
`∑ φ(Dⁿ t) xⁿ / n!` of all `t ∈ ℚ[T]` converge absolutely for `|x| = 1 / ρ`, then at the embedding
`φ` the tangent vector `D F` has length at most `3 ρ`. -/
theorem norm_le_of_mem_convergentAt {D : Derivation ℚ K K} {φ : K →ₐ[ℚ] ℂ}
    {ρ : NNReal} (ρ_pos : 0 < ρ)
    (converges : ∀ t ∈ Algebra.adjoin ℚ T, D.taylorSeries φ t ∈ convergentAt ρ⁻¹) :
    ‖θ (φ ∘ F) (φ ∘ D ∘ F)‖ ≤ 3 * ρ := by
  -- The Lie series of `F` are a disc `γ` in `O`.
  let γ (t : ℂ) (i : ν) := (D.taylorSeries φ (F i)).sumAt t
  have velocity (t) (ht : t ∈ Metric.ball 0 (ρ : ℝ)⁻¹) :
      HasDerivAt γ (fun i ↦ (D.taylorSeries φ (F i)).derivative.sumAt t) t :=
    hasDerivAt_pi.2 fun i ↦ hasDerivAt_sumAt (converges _ (regular i)).choose_spec ht
  have disc (t) (ht : t ∈ Metric.ball 0 (ρ : ℝ)⁻¹) : γ t ∈ O := by
    -- The sums at the time `t` are a complex point `ψ` of `ℚ[T]`.
    obtain ⟨ψ, value⟩ := exists_algHom_eq_sumAt
      ((D.taylorSeries φ).comp (Algebra.adjoin ℚ (T : Set K)).val) (converges _ ·.2) ht
    simpa only [value] using! maps ψ
  have bound : ‖θ (γ 0) (deriv γ 0)‖ ≤ 3 * ρ := hθ.ahlfors_schwarz (by positivity)
    (fun t ht ↦ (velocity t ht).differentiableAt.differentiableWithinAt) disc
  rw [(velocity 0 (by simpa)).deriv] at bound
  simpa [γ, D.derivative_taylorSeries] using! bound

variable [Algebra.EssFiniteType ℚ K] (hτ : IsTranscendenceBasis ℚ τ)
include hτ

open PowerSeries in
/-- **Logarithmic vector fields have polynomially bounded length.** Let the functions `F` lie in
`ℚ[T]`, for a finite set `T`, and map the complex points of `ℚ[T]` into the domain `O` of the
negatively curved metric `‖θ‖`. Let `V ⊇ ℚ` be a valuation ring of `K`. There are a transcendence
basis `z` and finitely many functions `y` in `V` such that the derivative of `F` along each field
`z a ∂/∂(z a)` has a length that is bounded by a polynomial in `‖φ y‖`, at all embeddings
`φ : K → ℂ`. -/
theorem exists_isPolyBounded_logPartials {V : ValuationSubring K} (hV : V.IsOver ℚ) :
    ∃ (z : Fin p → K) (y : Finset K), IsTranscendenceBasis ℚ z ∧ ↑y ⊆ (V : Set K) ∧
      ∀ a, IsPolyBounded ⊤
        (fun φ : K →ₐ[ℚ] ℂ ↦ θ (φ ∘ F) (φ ∘ logPartials ℚ z a ∘ F)) (· ∘ ((↑) : y → K)) := by
  -- Take local coordinates `z` at the centre of `V` on a model `ℚ[S]`, such that the members of `T`
  -- have poles only along the hyperplanes `z a = 0`, of order at most `N`.
  obtain ⟨N, S, z, chart⟩ := exists_isLogResolutionChart hτ T.finite_toSet hV
  -- The fields `D a` preserve the local ring `R`, so also a subring `ℚ[y]` that contains the
  -- members of `T` once their poles are cleared by a power of `w = ∏ z i`.
  have hz := chart.isLocalCoordinates
  let D := logPartials ℚ z
  let w := ∏ i, z i
  have dual := hz.basis.1.logPartials_apply
  classical
  set R := localAt (Algebra.adjoin ℚ (S : Set K)) V
  have preserves (a t) (ht : t ∈ R) : D a t ∈ R := mul_mem (hz.mem a) (hz.partials_mem a ht)
  obtain ⟨y, subset, fraction : (· * w ^ N) '' T ⊆ Algebra.adjoin ℚ (y : Set K), stable⟩ :=
    exists_subset_adjoin_and_mapsTo rfl preserves (T.finite_toSet.image _)
      (Set.image_subset_iff.2 fun _ ↦ chart.mul_pow_mem)
  refine ⟨z, y, hz.basis, subset_trans subset chart.dominates.subset, fun a ↦ ?_⟩
  -- So at `φ` the Lie series of `ℚ[y]` along `D a` converge for a time `1 / ρ φ`, where `ρ φ` is a
  -- polynomial in `‖φ y‖`. We show that the length is at most `3 ρ φ`.
  obtain ⟨e, converges⟩ :=
    (D a).exists_sizeLE_taylorSeries fun t ht ↦ stable a (Algebra.subset_adjoin ht)
  let value (φ : K →ₐ[ℚ] ℂ) := φ ∘ ((↑) : y → K)
  let ρ (φ) := (2 + ‖value φ‖₊) ^ e
  have growth : IsPolyBounded ⊤ (3 * ρ · : _ → ℝ) value :=
    (((isPolyBounded_const 2).add isPolyBounded_self.norm).pow e).const_mul 3
  refine growth.of_le (.of_forall fun φ ↦ ?_)
  let convergent := ((convergentAt (ρ φ)⁻¹).restrictScalars ℚ).comap ((D a).taylorSeries φ)
  have polynomials : Algebra.adjoin ℚ y ≤ convergent := fun b hb ↦
    (converges _ b hb).imp fun _ size ↦ size φ fun t ht ↦ norm_le_pi_norm (value φ) ⟨t, ht⟩
  -- The series of `T` converge too, since `1 / w` is an eigenvector. Apply Schwarz's lemma.
  have eigen : D a w⁻¹ = (-1 : ℚ) • w⁻¹ := by
    have product : D a w = w := by
      simp [w, D, Derivation.leibniz_finsetProd, dual, Finset.prod_erase_mul]
    simp [(D a).leibniz_inv, product, field]
  have inverse : w⁻¹ ∈ convergent := (D a).taylorSeries_mem_convergentAt_of_apply_eq_smul eigen
  have le (t) (ht : t ∈ T) : t ∈ convergent := by
    simpa [w, Finset.prod_eq_zero_iff, hz.basis.1.ne_zero] using
      mul_mem (polynomials (fraction ⟨t, ht, rfl⟩)) (pow_mem inverse N)
  simpa using hθ.norm_le_of_mem_convergentAt regular maps (by positivity) (Algebra.adjoin_le le)

/-- **The volume form has at most logarithmic poles.** Pull back the negatively curved metric `‖θ‖`
by `F`, let `τ` be a transcendence basis of `K`, and read `K` in `ℂ` through the embedding `f`. Let
`V₀ ⊇ ℚ` be a valuation ring of `ℂ`. Then the volume form is at most `max |c dτ|²`, for finitely
many forms `c dτ` of top degree on `K` with this property (`IsVolumeBoundedNear`): for each
valuation ring `V` near `V₀` in the constructible topology, they have values in `V` on the
derivations `D` with `D z / z ∈ V` for all `z` in `K`. -/
theorem isVolumeBoundedNear_logarithmic (hV : V₀.IsOver ℚ) :
    IsVolumeBoundedNear θ F τ f V₀ fun V ↦ {D | ∀ z, D (f z) / f z ∈ V} := by
  -- Take a basis `z` whose logarithmic fields `E` are polynomially bounded in `y`.
  classical
  obtain ⟨z, y, basis, centre : ∀ t ∈ y, f t ∈ V₀, growth⟩ :=
    hθ.exists_isPolyBounded_logPartials regular maps hτ ((V₀.isOver_comap_iff f).2 hV)
  let E := logPartials ℚ z
  let X (φ : K →ₐ[ℚ] ℂ) (a) := θ (φ ∘ F) (φ ∘ E a ∘ F)
  -- As `D F = ∑ ω a (D) • E a F` for the forms `ω a = dz a / z a`, these bound the metric.
  let ω (φ : K →ₐ[ℚ] ℂ) (D : Derivation ℚ ℂ ℂ) := ((Matrix.diagonal z⁻¹).map φ).mulVec (D ∘ φ ∘ z)
  have value (φ D a) : ω φ D a = D (φ (z a)) / φ (z a) := by
    simp [ω, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have expand (φ : K →ₐ[ℚ] ℂ) (D : Derivation ℚ ℂ ℂ) :
      D ∘ φ ∘ F = ∑ a, ω φ D a • φ ∘ E a ∘ F := by
    rw [basis.comp_algHom_eq_sum]
    ext
    simp [value, E, logPartials, ← mul_assoc, basis.1.ne_zero]
  have bound (φ : K →ₐ[ℚ] ℂ) (D : Derivation ℚ ℂ ℂ) :
      ‖θ (φ ∘ F) (D ∘ φ ∘ F)‖ ≤ (∑ a, ‖X φ a‖) * ‖ω φ D‖ := by
    rw [expand, map_sum, Finset.sum_mul]
    exact norm_sum_le_of_le _ fun a _ ↦ by grw [map_smul, norm_smul, norm_le_pi_norm, mul_comm]
  have bounded : IsVolumeBoundedNear θ F τ f V₀ fun V ↦ {D | ∀ a, ω f D a ∈ V} :=
    isVolumeBoundedNear_of_oneForms hτ (fun t : y ↦ centre t t.2)
      (.sum fun a _ ↦ (growth a).norm) bound
  exact bounded.mono (.of_forall fun V D logarithmic a ↦ value f D a ▸ logarithmic (z a))

/-- **Bounds for the volume form give a pluricanonical form.** Pull back the negatively curved
metric `‖θ‖` by the tuple `F` of functions in `K`. Let `τ` be a transcendence basis of `K`, and let
the volume density be positive at the embedding `f : K → ℂ`. Let finitely many finite
families `S b` of top forms `c dτ` each bound the volume form: it is at most `max |c dτ|²` at all
embeddings. Then some form `s (dτ) ^ m ≠ 0` and its products with the `τ j` have no worse poles than
any of the families: for each `b` and each valuation ring of `K` over `ℚ`, each of them is a regular
multiple of `(c dτ) ^ m` for some `c ∈ S b` (`IsValuativelyDominated`). -/
theorem exists_isValuativelyDominated (pos : 0 < volumeDensity θ F τ f) {I : Type} [Fintype I]
    [Nonempty I] {S : I → Finset K}
    (le : ∀ b (φ : K →ₐ[ℚ] ℂ), volumeDensity θ F τ φ ≤ ‖fun c : S b ↦ φ c‖ ^ 2) :
    ∃ (m : ℕ) (s : K), s ≠ 0 ∧ ∀ t ∈ insert 1 (Set.range τ), ∀ b,
      IsValuativelyDominated ℚ (t * s) (((↑) : S b → K) ^ m) := by
  -- Work on an étale model `M` over the `τ`-space on which all functions in sight are regular.
  obtain ⟨M, subset, T_le : Algebra.adjoin ℚ T ≤ M.ring⟩ :=
    (Algebra.adjoin ℚ (T : Set K)).exists_etaleModel hτ (⋃ b, S b)
  let S' (b) (c : S b) : M.ring := ⟨c, subset (Set.mem_iUnion.2 ⟨b, c.2⟩)⟩
  -- The functions `F` and the fields `∂/∂τ` restrict to `M`, with volume density `V`.
  let F' (i) : M.ring := ⟨F i, T_le (regular i)⟩
  let V (x : M.Point) := volumeDensity θ F' M.coord x
  have mem (x : M.Point) : x ∘ F' ∈ O := maps (x.comp (Subalgebra.inclusion T_le))
  have generic (φ) : V (M.genericPoint φ) = volumeDensity θ F τ φ := by
    simp [V, F', volumeDensity, EtaleModel.genericPoint, Function.comp_def, M.coe_partials]
  -- The embeddings are dense, so the bounds hold at all complex points.
  have continuous : Continuous V := hθ.continuous_volumeDensity mem
  have bound (b) (x : M.Point) : V x ≤ ‖x ∘ S' b‖ ^ 2 :=
    M.denseRange_genericPoint.induction_on x (isClosed_le continuous (by fun_prop))
      fun φ ↦ (generic φ).trans_le (le b φ)
  -- No family `S b` is zero, as the volume is positive at `f`. So `w = log V` is a weight on twice
  -- the hyperplane divisor `H b` of each, and on some `E` below all of these.
  let w (x) := ENNReal.log ‖V x‖ₑ
  have S_ne (b) : ((↑) : S b → K) ≠ 0 := fun zero ↦ by
    simpa [congrFun zero, ← Pi.zero_def] using pos.trans_le (le b f)
  let H (b) := hyperplaneDivisor ℚ ((↑) : S b → K)
  have on_bound (b) : M.IsWeightOn w (2 • H b) :=
    M.isWeightOn_log_of_isBigO (S := S' b) (S_ne b) <| .of_norm_le fun x ↦
      (Real.norm_of_nonneg (gramDet_nonneg _)).trans_le (bound b x)
  obtain ⟨E, weight, E_le : ∀ b, E ≤ 2 • H b⟩ := EtaleModel.IsWeightOn.exists_forall_le on_bound
  -- The subsolution `w` is continuous, so near `f` it exceeds some `c`. Hence the divisor `E` is
  -- big: a multiple has sections `s` and `τ j * s`.
  have hw : Continuous w := ENNReal.continuous_log.comp continuous.eNorm
  obtain ⟨c, -, lt⟩ :=
    EReal.exists_between_coe_real (show ⊥ < w (M.genericPoint f) by simp [w, generic, pos.ne'])
  have big : E.IsBig := weight.isBig_of_mongeAmpereGE hw.upperSemicontinuous
    (hθ.mongeAmpereGE_log_volumeDensity mem) ((hw.tendsto _).eventually_const_le lt)
  obtain ⟨m, s, s_ne, section_mem : ∀ t ∈ _, t * s ∈ (m • E).sections⟩ :=
    big.exists_mul_mem_sections_nsmul τ
  refine ⟨m * 2, s, s_ne, fun t ht b ↦ ?_⟩
  have below : m • E ≤ hyperplaneDivisor ℚ (((↑) : S b → K) ^ (m * 2)) := by
    grw [hyperplaneDivisor_pow, mul_smul, E_le b]
  exact isValuativelyDominated_of_mem_sections (pow_ne_zero _ (S_ne b))
    (sections_mono below (section_mem t ht))

/-- **Negative curvature gives a pluricanonical form with no worse poles than the volume form.**
Pull back the negatively curved metric `‖θ‖` by `F`, and let the result be nondegenerate at the
embedding `f : K → ℂ`. Let `τ` be a transcendence basis of `K`. For each valuation ring `U` of `ℂ` a
set `𝓕 U` of derivations is given, and a form has *allowed poles* at `U` if its values on `𝓕 U` lie
in `U`. For each `V₀ ⊇ ℚ` let the volume form be at most `max |η|²`, for finitely many top forms `η`
with allowed poles on a neighbourhood of `V₀` in the constructible topology (`IsVolumeBoundedNear`).
Then some form `ω = s (dτ) ^ m ≠ 0` and its products with the `τ j` have allowed poles at each
`U ⊇ ℚ`. -/
theorem exists_pluricanonicalForm_of_isVolumeBoundedNear
    (indep : LinearIndependent ℂ fun a ↦ θ (f ∘ F) (f ∘ partials ℚ τ a ∘ F))
    (bounded : ∀ V₀, V₀.IsOver ℚ → IsVolumeBoundedNear θ F τ f V₀ 𝓕) :
    ∃ (m : ℕ) (s : K), s ≠ 0 ∧ ∀ U : ValuationSubring ℂ, U.IsOver ℚ → ∀ D, (∀ a, D a ∈ 𝓕 U) →
      ∀ t ∈ insert 1 (Set.range (f ∘ τ)), t * jacobian D (f ∘ τ) ^ m * f s ∈ U := by
  -- Near `b` the forms `c dτ`, `c ∈ S b`, have allowed poles and bound the volume. By compactness a
  -- finite set `I` of valuation rings `b` suffices.
  choose! S le near using bounded
  obtain ⟨I, isOver, cover⟩ : ∃ I : Finset (ValuationSubring ℂ),
      (∀ b ∈ I, b.IsOver ℚ) ∧ ∀ U, U.IsOver ℚ →
      ∃ b ∈ I, ∀ D, (∀ a, D a ∈ 𝓕 U) → ∀ c ∈ S b, jacobian D (f ∘ τ) * f c ∈ U := by
    simpa [Set.subset_def] using!
      (ValuationSubring.isClosed_setOf_forall_mem _).isCompact.elim_nhds_subcover _ near
  have : Nonempty I := (cover ⊤ fun _ ↦ trivial).elim fun b hb ↦ ⟨b, hb.1⟩
  obtain ⟨m, s, s_ne, dominated⟩ := hθ.exists_isValuativelyDominated regular maps hτ
    (gramDet_pos_iff.2 indep) fun b : I ↦ le b (isOver b b.2)
  refine ⟨m, s, s_ne, fun U hU D hD ↦ ?_⟩
  obtain ⟨b, hb, integral⟩ := cover U hU
  rw [Set.range_comp, ← map_one f, ← Set.image_insert_eq]
  rintro _ ⟨t, ht, rfl⟩
  -- At `U` the function `t s` is a regular multiple of some `c ^ m`, and `J c` is regular.
  obtain ⟨c, r, multiple : r.1 * c.1 ^ m = t * s⟩ :=
    dominated t ht ⟨b, hb⟩ _ ((U.isOver_comap_iff f).2 hU)
  set J := jacobian D (f ∘ τ)
  have eq : f t * J ^ m * f s = f r * (J * f c) ^ m := by
    rw [mul_right_comm, ← map_mul, ← multiple, map_mul, map_pow]
    ring
  exact eq ▸ U.mul_mem _ _ r.2 (pow_mem (integral D hD c c.2) _)

end IsNegativelyCurved
