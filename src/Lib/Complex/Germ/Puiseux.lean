import Lib.Complex.Variety.EtaleModelExistence
import Lib.Complex.Multivalued.Germ

/-!
# The Newton–Puiseux theorem

This file proves that algebraic functions become meromorphic after a root of the variable is taken.
The field `meromorphicGerms` consists of the germs at `0` of meromorphic functions of `s`, and
`expand N` is the substitution `s ↦ s ^ N`. Each polynomial over the germs splits after such a
substitution (`exists_splits_map_expand`). Indeed, it divides a polynomial over `ℂ(η)`, for
independent germs `η`. The splitting field of the latter has a model that is a finite cover of an
open part of affine space, and a lift of the arc `η (s)` to this cover closes up after `N` turns.

So an embedding of a field in the germs extends, after a substitution, to any finite extension
(`exists_comp_algebraMap_eq_expand`), and a Laurent series that is integral over the germs converges
(`map_mem_of_isIntegralElem`). On a ring that is finite étale over `k[z, 1 / Δ]`, series solutions
even converge on the punctured unit disc if `z` converges and `Δ(z) ≠ 0` there
(`ComplexPoint.exists_hasQExpansion_apply`). The file is used for arcs in `New.Curves.SharpMordell`
and for branches (`Lib.Ramification.Branch`, `Lib.Valuation.Divisorial.BranchGerm`,
`New.Shimura.GaloisOrbit.Families.FewBranches`).

Reference: Puiseux, Recherches sur les fonctions algébriques, 1850; Forster, Lectures on Riemann
Surfaces, 1981, §8; Demailly, Complex analytic and differential geometry, 2012, II 4.27 and Exercise
11.8.
-/

open UpperHalfPlane LaurentSeries Modular Filter Set
open Function.Periodic (qParam)
open scoped Manifold Topology

/-! ### Series -/

namespace LaurentSeries

variable {R : Type*} [CommRing R]

/-- Substituting `X ^ e` for `X` takes the monomial `c X ^ n` to `c X ^ (e n)`. -/
@[simp] theorem substXPow_single (e : ℕ) [NeZero e] (n : ℤ) (c : R) :
    substXPow e (.single n c) = .single (e * n) c :=
  HahnSeries.embDomain_single

/-- If the Laurent series `φ (X ^ N)` converges on a punctured neighbourhood of zero, then so does
`φ`. -/
theorem mem_meromorphicGerms_of_substXPow {N : ℕ} [NeZero N] {φ : ℂ⸨X⸩}
    (mem : substXPow N φ ∈ meromorphicGerms) : φ ∈ meromorphicGerms :=
  have ⟨_, sum⟩ := mem
  ⟨φ.eval, (Complex.map_pow_nhdsNE_zero N).ge
    (sum.mono fun _ sum ↦ (hasSum_substXPow_iff.1 sum).summable.hasSum)⟩

/-- Let `f` be holomorphic on the upper half plane, with the period `e`. If `f τ` is the sum of the
Laurent series `φ` in `q = exp (2πiτ / e)` when `Im τ` is large, then it is so for all `τ`. -/
theorem HasSumNearZero.hasQExpansion {e : ℕ} [NeZero e] {φ : ℂ⸨X⸩} {g : ℂ → ℂ} {f : ℍ → ℂ}
    (sum : φ.HasSumNearZero g) (hf : MDiff f) (periodic : ∀ τ, f ((e : ℝ) +ᵥ τ) = f τ)
    (eq : ∀ᶠ τ : ℍ in atImInfty, g (qParam e τ) = f τ) : HasQExpansion e f φ := by
  -- The function grows like the first term of `φ`, so it has some expansion `ψ`.
  have limit : Tendsto (fun τ : ℍ ↦ qParam e τ ^ (-φ.order) * f τ) atImInfty
      (𝓝 (φ.coeff φ.order)) :=
    ((sum.tendsto_zpow_mul (startsWith_order φ)).comp (tendsto_qParam e)).congr'
      (eq.mono (by simp +contextual))
  obtain ⟨ψ, hψ, -⟩ := exists_hasQExpansion hf periodic (limit.isBigO_one ℝ)
  -- Distinct series have distinct sums at all small `q`.
  obtain rfl : ψ = φ := by
    by_contra ne
    have apart : ∀ᶠ q in 𝓝[≠] 0, ψ.eval q - g q ≠ 0 :=
      ((hasSumNearZero_eval hψ.mem_convergent).sub sum).eventually_ne_zero (sub_ne_zero.2 ne)
    obtain ⟨τ, apart, eq⟩ := (((tendsto_qParam e).eventually apart).and eq).exists
    simp [eq, hψ.eval_qParam] at apart
  exact hψ

end LaurentSeries

/-! ### Polynomials over the germs -/

namespace meromorphicGerms

open IntermediateField Polynomial

/-- Let `z` be a transcendence basis of a finitely generated field `K / ℂ`, and let the germs `η` be
algebraically independent. Some embedding of `K` in the germs sends `z` to `η (s ^ N)`, for some
`N ≥ 1`. -/
theorem exists_algHom_apply_eq_expand {K σ : Type} [Field K] [Algebra ℂ K]
    [Algebra.EssFiniteType ℂ K] [Fintype σ] {z : σ → K} (basis : IsTranscendenceBasis ℂ z)
    {η : σ → meromorphicGerms} (independent : AlgebraicIndependent ℂ η) :
    ∃ (N : ℕ+) (ψ : K →ₐ[ℂ] meromorphicGerms), ∀ i, ψ (z i) = expand N (η i) := by
  -- Take a model of `K` that is finite étale over `ℂ[z, 1 / Δ]`, with its universal cover `B`.
  obtain ⟨M, -⟩ := EtaleModel.exists_of_isTranscendenceBasis basis ∅
  obtain ⟨B⟩ : Nonempty M.Cover := inferInstance
  -- The arc `c` of the values of `η` misses `Δ = 0`, so it has a lift, on which a turn acts by `γ`.
  choose c hc using fun i ↦ (η i).2
  obtain ⟨γ, τ, lift : IsArcLift B.p (fun s i ↦ c i s) γ τ⟩ :=
    B.p.exists_isArcLift hc (mt (independent.eq_zero_of_aeval_eq_zero _) B.p.discr_ne_zero)
  -- A power `γ ^ N` lies in the group of the model, so `K` has expansions along `c (s ^ N)`.
  obtain ⟨N, closes : ∀ γ, γ ^ (N : ℕ) ∈ B.group⟩ := B.exists_pow_mem_group
  obtain ⟨ψ, coord, -⟩ := (lift.pow N).exists_algHom_cover (h := ⟨_, closes γ⟩)
    (independent.map' (expand N).injective) fun i ↦ (hc i).substXPow N
  exact ⟨N, ψ, coord⟩

/-- **The Newton–Puiseux theorem**, for convergent series. A polynomial over the germs splits after
some substitution `s ↦ s ^ N`, `N ≥ 1`. -/
theorem exists_splits_map_expand (P : meromorphicGerms[X]) :
    ∃ N : ℕ+, (P.map (expand N).toRingHom).Splits := by
  -- The coefficients lie in a field `K` with a finite transcendence basis `ξ`.
  obtain ⟨K, _, _, _, φ, P, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : FinTrdeg ℂ K)
      (φ : K →ₐ[ℂ] meromorphicGerms), P ∈ lifts φ.toRingHom :=
    ⟨adjoin ℂ (P.coeffs : Set meromorphicGerms), _, _, inferInstance, val _,
      (lifts_iff_coeffs_subset_range P).2 fun a ha ↦ ⟨⟨a, subset_adjoin _ _ ha⟩, rfl⟩⟩
  obtain rfl | ne := eq_or_ne P 0
  · simp
  obtain ⟨ξ, basis⟩ := exists_finset_isTranscendenceBasis ℂ K
  -- So `P` divides a polynomial `Q ≠ 0` over `F = ℂ(ξ)`.
  let F := adjoin ℂ (range ((↑) : ξ → K))
  have : Algebra.IsAlgebraic F K := basis.isAlgebraic_field
  obtain ⟨Q, Q_ne, dvd⟩ : ∃ Q ≠ (0 : F[X]), P ∣ Q.map (algebraMap F K) :=
    exists_dvd_map_of_isAlgebraic ne
  -- An embedding `ψ` of its splitting field `E` agrees with `χ = φ (s ^ N)` on `ξ`, hence on `F`.
  let E := Q.SplittingField
  let z (i : ξ) : F := ⟨i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have : Algebra.EssFiniteType ℂ E := .comp ℂ F E
  have basis_E : IsTranscendenceBasis ℂ (algebraMap F E ∘ z) :=
    (basis.of_comp (x := z) F.val F.val.injective).algebraMap_comp
  obtain ⟨N, ψ, coord⟩ := exists_algHom_apply_eq_expand basis_E (basis.1.map' φ.injective)
  let χ := (expand N).comp φ
  have agree : ψ.comp (IsScalarTower.toAlgHom ℂ F E) = χ.comp F.val :=
    adjoin_algHom_ext ℂ <| by
      rintro _ ⟨i, rfl⟩
      exact coord i
  -- Hence the image of `Q` under `χ` splits, and so does that of its divisor `P`.
  have splits : (Q.map (χ.comp F.val).toRingHom).Splits := by
    simpa only [← agree, Polynomial.map_map] using! (SplittingField.splits Q).map ψ.toRingHom
  refine ⟨N, splits.of_dvd (by simpa) ?_⟩
  simpa [Polynomial.map_map] using! map_dvd χ.toRingHom dvd

/-- Let `E / K` be finite. The composition of an embedding `φ` of `K` in the germs with some
substitution `s ↦ s ^ N`, `N ≥ 1`, extends to `E`. -/
theorem exists_comp_algebraMap_eq_expand {K : Type*} [Field K] (φ : K →+* meromorphicGerms)
    (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E] :
    ∃ (N : ℕ+) (ψ : E →+* meromorphicGerms),
      ψ.comp (algebraMap K E) = (expand N).toRingHom.comp φ := by
  -- Let the minimal polynomial of a primitive element `a` split.
  have : CharZero K := φ.charZero
  obtain ⟨a, primitive⟩ := Field.exists_primitive_element K E
  obtain ⟨N, splits⟩ := exists_splits_map_expand ((minpoly K a).map φ)
  let := ((expand N).toRingHom.comp φ).toAlgebra
  obtain ⟨ψ⟩ : Nonempty (E →ₐ[K] meromorphicGerms) := nonempty_algHom_of_adjoin_splits
    (by simpa [Algebra.IsIntegral.isIntegral, Polynomial.map_map] using! splits) primitive
  exact ⟨N, ψ, ψ.comp_algebraMap⟩

/-- **Formal solutions converge.** Let `χ` map a ring `A` to the Laurent series, and the image of
`f : R → A` to convergent series. Then `χ a` converges for each `a` that is integral over `R`. -/
theorem map_mem_of_isIntegralElem {R A : Type*} [CommRing R] [CommRing A] {f : R →+* A}
    {χ : A →+* ℂ⸨X⸩} (mem : ∀ r, χ (f r) ∈ meromorphicGerms) {a : A}
    (integral : f.IsIntegralElem a) : χ a ∈ meromorphicGerms := by
  -- The equation `P` of `a` splits over the germs after the substitution of `X ^ N` for `X`.
  obtain ⟨P, monic, root⟩ := integral
  let g := (χ.comp f).codRestrict _ mem
  obtain ⟨N, splits⟩ := exists_splits_map_expand (P.map g)
  -- So its root `χ' a = (χ a) (X ^ N)` is a germ.
  let χ' := (substXPow N).toRingHom.comp χ
  replace root : P.eval₂ (χ'.comp f) (χ' a) = 0 := by rw [← hom_eval₂, root, map_zero]
  obtain ⟨ψ, eq : ψ.val = χ' a⟩ := splits.mem_range_of_isRoot ((monic.map _).map _).ne_zero
    (i := algebraMap _ ℂ⸨X⸩) (by simpa only [IsRoot, eval_map, eval₂_map] using! root)
  exact mem_meromorphicGerms_of_substXPow (N := N) (eq.subst ψ.2)

end meromorphicGerms

/-! ### Finite étale algebras -/

open MvPolynomial meromorphicGerms

variable {k σ B : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] {z : σ → B}
  {Δ : MvPolynomial σ k} {φ : B →ₐ[k] ℂ⸨X⸩}

/-- Let `B` be finite étale over `k[z, 1 / Δ]`. If a homomorphism from `B` to the Laurent series
sends `z` to convergent series, then all its values converge. -/
theorem Algebra.FiniteEtaleAway.map_mem_meromorphicGerms (hz : FiniteEtaleAway z Δ)
    (mem : ∀ i, φ (z i) ∈ meromorphicGerms) (b : B) : φ b ∈ meromorphicGerms := by
  -- Some `Δ(z) ^ n b` is integral over `k[z]`. Divide its series by that of `Δ(z) ^ n`.
  let C := (meromorphicGerms.toSubalgebra.restrictScalars k).comap φ
  have polynomial (P : MvPolynomial σ k) : φ (aeval z P) ∈ meromorphicGerms :=
    adjoin_le (S := C) (range_subset_iff.2 mem) ((adjoin_range_eq_range_aeval k z).ge ⟨P, rfl⟩)
  obtain ⟨n, integral⟩ := hz.exists_isIntegralElem b
  have quotient : φ b = φ (aeval z Δ ^ n * b) / φ (aeval z Δ) ^ n := by
    rw [map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero n (hz.isUnit.map φ).ne_zero)]
  rw [quotient]
  exact div_mem (map_mem_of_isIntegralElem (χ := φ.toRingHom) polynomial integral)
    (pow_mem (polynomial Δ) n)

/-- The part `Im τ ≥ A` of the upper half plane is connected, as it is convex. -/
theorem UpperHalfPlane.isPreconnected_le_im (A : ℝ) : IsPreconnected {τ : ℍ | A ≤ τ.im} := by
  rw [← isOpenEmbedding_coe.isInducing.isPreconnected_image]
  convert ((convex_halfSpace_im_ge A).inter (convex_halfSpace_im_gt 0)).isPreconnected
  exact (image_preimage_eq_inter_range (t := {w : ℂ | A ≤ w.im})).trans (by simp)

/-- **Formal expansions converge on discs.** Let `B` be finite étale over `k[z, 1 / Δ]`, and
`φ : B → ℂ((X))` a homomorphism over `k`. For each `τ` in the upper half plane let the series
`φ (z i)` in `q = exp (2πiτ / e)` converge to the coordinates of a point `a τ` with `Δ ≠ 0`. Then
all series `φ b` converge, to the values at a complex point `g τ` of `B` above `a τ` that depends
continuously on `τ`. -/
theorem ComplexPoint.exists_hasQExpansion_apply [Fintype σ] (hz : Algebra.FiniteEtaleAway z Δ)
    {e : ℕ} [NeZero e] {a : ℍ → σ → ℂ} (expands : ∀ i, HasQExpansion e (a · i) (φ (z i)))
    (off : ∀ τ, aeval (a τ) Δ ≠ 0) : ∃ g : C(ℍ, ComplexPoint k B),
      hz.etale.domain ∘ g = a ∧ ∀ b, HasQExpansion e (g · b) (φ b) := by
  -- All series converge for small `q`, to the values at a point `x q` that moves continuously.
  have converges : ∀ b, φ b ∈ meromorphicGerms := hz.map_mem_meromorphicGerms
    fun i ↦ ⟨_, hasSumNearZero_eval (expands i).mem_convergent⟩
  have := hz.etale.smooth
  obtain ⟨x, sums : ∀ b, (φ b).HasSumNearZero (x · b), continuous⟩ :=
    exists_complexPoint_family_represents
      (φ.codRestrict (meromorphicGerms.toSubalgebra.restrictScalars k) converges)
  -- On a half plane `U` the map `x ∘ q` is a continuous lift of `a` to the points of `B`.
  let π := hz.etale.domain
  let q (τ : ℍ) := qParam e τ
  have above : ∀ᶠ τ in atImInfty, π (x (q τ)) = a τ :=
    ((tendsto_qParam e).eventually (eventually_all.2 fun i ↦ (sums (z i)).eval_eq)).mono
      fun τ sum ↦ funext fun i ↦ (sum i).symm.trans ((expands i).eval_qParam τ)
  obtain ⟨A, high : ∀ τ : ℍ, A ≤ τ.im → π (x (q τ)) = a τ ∧ ContinuousAt x (q τ)⟩ :=
    (atImInfty_mem _).1 (above.and ((tendsto_qParam e).eventually continuous))
  let U := {τ : ℍ | A ≤ τ.im}
  have hU : U ∈ atImInfty := (atImInfty_mem _).2 ⟨A, fun _ ↦ id⟩
  have moves : ContinuousOn (x ∘ q) U :=
    fun τ hτ ↦ ((high τ hτ).2.comp (f := q) (by fun_prop)).continuousWithinAt
  -- Just one lift `g` on all of `ℍ` meets it at a given point `τ₀`. The two lifts agree on `U`.
  obtain ⟨τ₀, mem⟩ := Filter.nonempty_of_mem hU
  obtain ⟨g, ⟨meet, lifts⟩, unique⟩ : ∃! g : C(ℍ, ComplexPoint k B), g τ₀ = x (q τ₀) ∧ π ∘ g = a :=
    (isCoveringMapOn hz).existsUnique_continuousMap_lifts
      ⟨a, continuous_pi fun i ↦ (expands i).mdifferentiable.continuous⟩ (high τ₀ mem).1 off
  have same : EqOn (x ∘ q) g U :=
    (T2Space.isSeparatedMap π).eqOn_of_comp_eqOn π.isLocalHomeomorph.isLocallyInjective
      (isPreconnected_le_im A) moves g.continuous.continuousOn
      (fun τ hτ ↦ (high τ hτ).1.trans (congrFun lifts τ).symm) mem meet.symm
  -- The translate of `g` by the period `e` is such a lift too, so it is `g`.
  let v : C(ℍ, ℍ) := ⟨_, (isometry_real_vadd e).continuous⟩
  have closes : g (v τ₀) = x (q τ₀) :=
    calc _ = x (q (v τ₀)) := (same (by simpa [U, v] using mem)).symm
      _ = _ := by simp [q, v, qParam, mul_add, add_div, Complex.exp_add, NeZero.ne e]
  have periodic : g.comp v = g :=
    unique _ ⟨closes, funext₂ fun τ i ↦ congr($lifts _ i).trans ((expands i).vadd_eq τ)⟩
  -- The values of `b` along `g` are holomorphic, as the coordinates are.
  subst lifts
  have analytic (b) (τ : ℍ) : AnalyticAt ℂ ((· b) ∘ g ∘ ofComplex) τ :=
    (holomorphic_apply hz.etale b).analyticAt_comp
      ⟨g.continuous.continuousAt.comp (mdifferentiableAt_ofComplex τ.im_pos).continuousAt,
        .pi fun i ↦ analyticAt_ofComplex (expands i).mdifferentiable τ⟩
  exact ⟨g, rfl, fun b ↦ (sums b).hasQExpansion
    (fun τ ↦ mdifferentiableAt_iff.2 (analytic b τ).differentiableAt)
    (fun τ ↦ congr($periodic τ b)) (mem_of_superset hU fun τ mem ↦ congr($(same mem) b))⟩
