import Lib.Complex.Variety.ProperImmersion
import Lib.Definable.SmallSet
import Lib.Height.Ratio
import Lib.LinearAlgebra.BlockMatrix.DirectSum
import Lib.Elimination.Size
import Lib.Theta.NullCone.Immersion
import Lib.Theta.NullCone.Vanishing

/-!
# Cones of modular forms are constructible with bounded degree and height

This file shows that the image of Siegel space under a projective immersion by modular forms is
Zariski closed away from the boundary, and constructible by polynomials of bounded degree and
height. The forms `f τ i` include multiples of the theta nulls (theta constants) of level `M`, with
`4 ∣ M`. They are integer polynomials in the nulls and `M / (2 π i)` times their gradients, and
`Sp(2g, ℤ)` permutes them up to a common factor and powers of `ζ = exp (π i / M²)`
(`IsModularImmersion`). They immerse
Siegel space as the nulls do (`IsModularImmersion.immersion`). The *cone* is the set of nonzero
multiples of the `f τ`. The data are at most a term `σ s` of a fast-growing sequence (`GrowthScale`)
that absorbs the identity (`GrowthScale.Absorbs`). An equation is *small* if its degree and
logarithmic height are at most a fixed later term.

The cone is closed where some product of the nulls that is a cusp form does not vanish
(`IsModularImmersion.isSemiproperAt`). By Siegel's vanishing theorem the equations of one degree
solve a finite linear system. It has few rows, so such a point lies on the cone if it satisfies all
equations of the cone (`mem_coneOver`). Cramer's rule bounds their heights, so the cone is
constructible, with bounded data (`IsModularImmersion.isConstructibleOfSize`). The examples are the
theta nulls themselves (`isSmallConstructible_thetaNullCone`; `Lib.Theta.Marking.Existence`
conjugates tori by their equations) and their products with Plücker coordinates
(`Lib.Theta.HeightComparison.KeyFormula`).

Reference: Siegel's theorem (for cusp forms of full level) as in Poor, Yuen, Linear dependence among
Siegel modular forms, 2000, introduction; Igusa, Theta Functions, 1972, ch. V; Mumford, On the
equations defining abelian varieties II, 1967.
-/

open Complex Filter Matrix MvPolynomial Size Topology
open scoped Real

noncomputable section

namespace SiegelSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {M : ℕ}

variable {f : SiegelSpace ι → κ → ℂ} {w b s : ℕ} {σ : GrowthScale}

variable (M) in
/-- A modular immersion of weight `w / 2` and size `b` is a family `f` of modular forms on Siegel
space that contains multiples of the theta nulls of level `M`. Its members are integer polynomials
of size `b` in the nulls and `M / (2 π i)` times their gradients (`thetaNullJet`), and `Sp(2g, ℤ)`
permutes them up to a common factor and roots of unity. It
immerses Siegel space in projective space because the nulls do. Size `b` means degree at most `b`
and `ℓ¹`-norm at most `2 ^ b`. The simplest example is the family of the theta nulls itself. -/
structure IsModularImmersion (w b : ℕ) (f : SiegelSpace ι → κ → ℂ) : Prop where
  four_dvd : 4 ∣ M
  /-- Each member is a small polynomial in the nulls and their gradients. -/
  polynomial (i) : ∃ Q ∈ smallPolysOver b ∅ _, ∀ τ : SiegelSpace ι,
  eval (τ.thetaNullJet M) Q = f τ i
  /-- The translate of the member `i` by `γ` is a root of unity times a member, both given by
  `t γ i`. -/
  law : ∃ t : symplecticGroup ι ℤ → κ → rootsOfUnity (2 * M ^ 2) ℂ × κ,
    IsModularForm w f fun γ τ i ↦ (t γ i).1 • f τ (t γ i).2
  /-- The family refines the theta nulls: for each point some coordinates are a multiple of the
  nulls everywhere and not zero at this point. -/
  refines : RefinesCoords .univ f (thetaNull · M)

variable [NeZero M]

/-- If `M ≤ σ s`, then `thetaRootOfUnity M` is a root of a nonzero integer polynomial of size
`σ (s + 10)`. -/
theorem _root_.Siegel.thetaRootOfUnity_mem_smallPolyRoots {σ : GrowthScale} {s : ℕ} (hM : M ≤ σ s) :
    thetaRootOfUnity M ∈ smallPolyRoots (σ (s + 10)) ∅ :=
  mem_smallPolyRoots_of_pow_eq_one (NeZero.pos _) (by small)
    isPrimitiveRoot_thetaRootOfUnity.pow_eq_one

/-- The theta nulls are a modular immersion (`IsModularImmersion`) of weight `w / 2` with `w = 1`,
by the transformation law at the origin. -/
theorem _root_.isModularImmersion_thetaNull (dvd : 4 ∣ M) :
    IsModularImmersion M 1 1 (thetaNull (ι := ι) · M) where
  four_dvd := dvd
  polynomial c := ⟨X (c, none), X_mem_smallPolysOver _, by simp [thetaNullJet, thetaNull]⟩
  law := by
    choose ζ φ law using
      (exists_unitaryThetaVector_eq_thetaMultiplier_mul (ι := ι) (M := M) · (by grind))
    have nulls (γ) (τ : SiegelSpace ι) (c) :
        τ.thetaNull M c = τ.thetaMultiplier γ * ζ γ c • (γ • τ).thetaNull M (φ γ c) := by
      simpa [mul_assoc] using! law γ c τ 0
    exact ⟨fun γ c ↦ (ζ γ c, φ γ c), fun γ τ ↦ ⟨τ.thetaMultiplier γ, by simp, funext (nulls γ τ)⟩⟩
  refines := .refl fun τ _ ↦ τ.thetaNull_ne_zero_of_even (by grind)

namespace IsModularImmersion

/-- A modular immersion is holomorphic, as the nulls and their gradients are. -/
theorem analyticAt (hf : IsModularImmersion M w b f) (τ : SiegelSpace ι) :
    AnalyticAt ℂ (f ∘ coord.invFun) τ.coord := .pi fun i ↦ by
  obtain ⟨Q, -, value⟩ := hf.polynomial i
  simpa only [Function.comp_apply, ← value] using!
    (AnalyticOnNhd.eval_mvPolynomial Q _ trivial).comp <|
      .pi fun _ ↦ τ.analyticAt_weightedTheta ..

theorem continuous (hf : IsModularImmersion M w b f) : Continuous f :=
  continuous_iff_continuousAt.2 fun τ => by
    simpa [Function.comp_def] using
      (hf.analyticAt τ).continuousAt.comp isOpenEmbedding_coord.continuous.continuousAt

/-- A modular immersion immerses Siegel space in projective space at every point. -/
theorem immersion (hf : IsModularImmersion M w b f) (τ : SiegelSpace ι) :
    IsProjectiveImmersionAt (f ∘ coord.invFun) τ.coord := by
  -- Some members are a multiple of the nulls, an immersion.
  obtain ⟨e, ne, multiple⟩ := hf.refines (coord.invFun τ.coord) trivial
  exact (τ.isProjectiveImmersionAt_thetaNull hf.four_dvd).of_refines (hf.analyticAt τ) e ne
    (.of_forall fun _ ↦ multiple _ trivial)

/-- A modular immersion of weight `w / 2` is at most a constant times the `w`-th power of the
largest theta null. -/
theorem exists_norm_le (hf : IsModularImmersion M w b f) :
    ∃ C, ∀ τ, ‖f τ‖ ≤ C * ‖τ.thetaNull M‖ ^ w := by
  -- The members, and so their translates, are bounded at reduced points.
  obtain ⟨t, modular⟩ := hf.law
  choose Q _ value using hf.polynomial
  obtain ⟨S, S_pos, bound⟩ := exists_norm_eval_thetaNullJet_le Q
  have le_thetaMax : ∀ τ, ‖f τ‖ / τ.thetaMax ^ w ≤ S :=
    modular.norm_div_le fun γ τ reduced ↦ (pi_norm_le_iff_of_nonneg S_pos.le).2 fun i ↦ by
      simpa [value, Subgroup.smul_def, Units.smul_def,
        norm_eq_one_of_mem_rootsOfUnity (t γ i).1.2] using bound (t γ i).2 τ reduced
  -- The nulls of level `M` bound all theta constants.
  refine ⟨S * Real.exp (Fintype.card ι) ^ w, fun τ ↦ ?_⟩
  have pos := τ.thetaMax_pos
  have even : Even M := by grind [hf.four_dvd]
  calc ‖f τ‖ ≤ S * τ.thetaMax ^ w := (div_le_iff₀ (by positivity)).1 (le_thetaMax τ)
    _ ≤ _ := by grw [τ.thetaMax_le_mul_norm_thetaNull even, mul_pow, mul_assoc]

/-- **A modular immersion is semiproper off the boundary.** Let its coordinates `e` be a multiple of
the theta nulls. Let `y` be a vector at which some product of these coordinates that gives a cusp
form (`cuspSupports`) is not zero. Then near `y` the cone over the image of `f` is already the cone
over the image of a compact part of Siegel space (`IsSemiproperAt`). -/
theorem isSemiproperAt (hf : IsModularImmersion M w b f) {e : ThetaChar ι M → κ}
    (nulls : ∀ τ, f τ ∘ e ∈ ℂ ∙ τ.thetaNull M) {y : κ → ℂ}
    (off : IsOffZeroLocus (cuspSupports ι M) (y ∘ e)) : IsSemiproperAt f .univ y := by
  -- Up to a factor, `f (γ⁻¹ τ)` depends only on `τ` and on `t γ`, which has finitely many values.
  obtain ⟨t, modular⟩ := hf.law
  have translate (γ) (τ : SiegelSpace ι) :
      Proportional (fun i ↦ (t γ i).1 • f τ (t γ i).2) (f (γ⁻¹ • τ)) :=
    have ⟨j, _, law⟩ := modular γ (γ⁻¹ • τ)
    ⟨j, left_ne_zero_of_smul (law.symm.trans_ne (hf.refines.ne_zero _ trivial)), by simpa using law⟩
  have same {γ γ'} (eq : t γ = t γ') (τ) : Proportional (f (γ⁻¹ • τ)) (f (γ'⁻¹ • τ)) :=
    (translate γ τ).symm.trans (by simpa only [eq] using translate γ' τ)
  -- The points that are far from the boundary have representatives in a compact set `K₀`. Move it
  -- back by one matrix `δ q` for each value `q` of `t`.
  obtain ⟨Y, near⟩ := off.exists_eventually_isFarFromZeroLocus
  obtain ⟨K₀, compact, represent⟩ := exists_isCompact_smul_mem (ι := ι) hf.four_dvd Y
  let δ := Function.invFun t
  let K := ⋃ q, ((δ q)⁻¹ • ·) '' K₀
  have moved (γ : symplecticGroup ι ℤ) (τ) (mem : τ ∈ K₀) : f (γ⁻¹ • τ) ∈ coneOver f K :=
    ⟨_, Set.mem_iUnion_of_mem (t γ) ⟨τ, mem, rfl⟩, same Function.apply_invFun_apply τ⟩
  have y_ne : y ≠ 0 :=
    have ⟨_, _, chart⟩ := exists_mem_cuspSupports_iff.1 off 0
    Function.ne_iff.2 ⟨_, chart.1⟩
  refine ⟨y_ne, K, K.subset_univ, isCompact_iUnion fun q => compact.image (continuous_const_smul _),
    ?_⟩
  -- If a multiple `z` of `f τ` is near `y`, then the nulls of `τ` are far from the boundary.
  filter_upwards [(Pi.continuous_precomp e).continuousAt.eventually near] with z far τ _ line
  obtain ⟨γ, mem⟩ := represent τ (far.of_mem_span (mapsTo_comp_span (nulls τ) line))
  simpa using moved γ _ mem

/-- The cone over a modular immersion is immersed, of dimension one more than Siegel space. -/
theorem isImmersed (hf : IsModularImmersion M w b f) :
    (coneOver f .univ).IsImmersed (Fintype.card (Sym2 ι) + 1) := by
  have onto : coord.invFun '' .range (coord (ι := ι)) = .univ :=
    Set.eq_univ_of_forall fun τ => ⟨_, ⟨τ, rfl⟩, τ.invFun_coord⟩
  simpa [← onto, coneOver_image] using isImmersed_coneOver isOpen_range_coord
    (isConnected_range isOpenEmbedding_coord.continuous) (Set.forall_mem_range.2 hf.immersion)

/-- **The cusp forms cut out the boundary.** The products of theta nulls over the sets in
`cuspSupports` have no common zero on Siegel space. Near a vector at which one of them is not zero,
every point of the cone is proportional to the theta nulls of a point in one compact set. -/
theorem _root_.isBoundary_thetaNull (dvd : 4 ∣ M) :
    IsBoundary (thetaNull (ι := ι) · M) .univ (cuspSupports ι M) where
  isOffZeroLocus τ _ := τ.isOffZeroLocus_thetaNull dvd
  isSemiproperAt _ := (isModularImmersion_thetaNull dvd).isSemiproperAt (e := id)
    fun _ ↦ Submodule.mem_span_singleton_self _

/-- Take the sets of indices that contain those of all nonzero coordinates of some value `f τ`.
Their monomials have no common zero on the image of `f`, and `f` is semiproper where one of them is
not zero (`IsBoundary`). -/
theorem isBoundary (hf : IsModularImmersion M w b f) :
    IsBoundary f .univ {T | ∃ τ, ∀ i, f τ i ≠ 0 → i ∈ T} where
  isOffZeroLocus τ _ := ⟨.filter (f τ · ≠ 0) .univ, ⟨τ, by simp⟩, by simp⟩
  isSemiproperAt y := by
    -- At `τ` some coordinates `e` are a nonzero multiple of the nulls, so they are off the boundary
    -- of the cone of the nulls. So are those of `y`.
    rintro ⟨T, ⟨τ, support⟩, off⟩
    obtain ⟨e, ne, nulls⟩ := hf.refines τ trivial
    have mem : f τ ∘ e ∈ thetaNullCone ι M := ⟨τ, trivial, .of_mem_span (nulls τ trivial) ne⟩
    exact hf.isSemiproperAt (nulls · trivial) <|
      (isBoundary_thetaNull hf.four_dvd).isOffZeroLocus_of_forall mem
        fun c ne ↦ (off _ (support _ ne)).1

/-! ### The equations of the cone over a modular immersion

The genus, the number of forms, `M`, `w` and the size `b` add up to at most `σ s`.
In a bound `σ (s + c)` the numeral `c` generously counts steps of the scale, each of which allows
raising a size to the power of a dimension. -/

variable (hf : IsModularImmersion M w b f) (hσ : σ.Absorbs id)
  (data_le : Fintype.card ι + Fintype.card κ + M + w + b ≤ σ s)
include hf hσ data_le

/-- **The equations of one degree are the solutions of a finite linear system.** Let `f` be a
modular immersion. A form `P` of degree `k` vanishes on the cone if and only if `L P = 0`, where
`L` lists the first Fourier coefficients of the translates of `P (f τ)` under `Sp(2g, ℤ)`. Their
number is at most `C (k + 1) ^ n`, with `n` the dimension of Siegel space. For a monomial they are
integer polynomials in `ζ = exp (π i / M²)` of degree at most `C'` and `ℓ¹`-norm at most `2 ^ C'`.
The bounds for `k`, `C` and `C'` are terms of a fast-growing sequence `σ`; only their order matters:
`k` may be far larger than `C`, and `C'` is larger still. -/
theorem exists_linearMap_eq_zero_iff_eval_eq_zero {k : ℕ} (hk : k ≤ σ (s + 110)) :
    ∃ (ρ : Type) (_ : Fintype ρ) (L : MvPolynomial κ ℂ →ₗ[ℂ] ρ → ℂ),
    Fintype.card ρ ≤ σ (s + 30) * (k + 1) ^ Fintype.card (Sym2 ι) ∧
    (∀ m, m.degree = k →
    ∀ r, L (monomial m 1) r ∈ smallPolyValues (σ (s + 130)) {thetaRootOfUnity M}) ∧
    ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous k →
      (L P = 0 ↔ P ∈ vanishingIdeal ℂ (coneOver f .univ)) := by
  classical
  set g := Fintype.card ι
  obtain ⟨hι, hκ, hM, hw, hb⟩ :
      g ≤ σ s ∧ Fintype.card κ ≤ σ s ∧ M ≤ σ s ∧ w ≤ σ s ∧ b ≤ σ s := by omega
  -- The set `G` of the translates `t γ` of `f` is small.
  obtain ⟨t, law⟩ := hf.law
  let G := Set.range t
  have := Fintype.ofFinite (rootsOfUnity (2 * M ^ 2) ℂ)
  have card_G : Fintype.card G ≤ σ (s + 25) := by
    grw [set_fintype_card_le_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_eq_nat_card,
      Complex.card_rootsOfUnity]
    small
  -- The substitution `A q` of members times roots of unity takes `P` to a polynomial in the nulls
  -- and their gradients. These are the translates of `P (f)`.
  choose Q Q_small value using hf.polynomial
  let R : rootsOfUnity (2 * M ^ 2) ℂ × κ → _ := fun (ω, i) ↦ C ((ω : ℂˣ) : ℂ) * Q i
  let A (q : κ → rootsOfUnity (2 * M ^ 2) ℂ × κ) := bind₁ (R <| q ·)
  have modular {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous k) : IsModularForm (w * k)
      (fun τ ↦ eval (f τ) P) fun γ τ ↦ eval (τ.thetaNullJet M) (A (t γ) P) := by
    simpa [A, R, ← value, ← aeval_eq_eval, aeval_bind₁] using! law.eval hP
  -- The map `L` lists the Fourier coefficients of all translates for the set `S` of exponents of
  -- trace at most `B = c (k + 1)`, where `c` is Siegel's bound for the weight `w`.
  let c := 4 * reductionConstant g * M ^ 2 * (36 * reductionConstant g * g * w + 1)
  have hc : c ≤ σ (s + 20) := by small [c, reductionConstant_le σ (hσ.le_dim_succ_of_le_size hι)]
  let B := c * (k + 1)
  obtain ⟨S, mem, card_S⟩ : ∃ S : Finset (FourierExponent ι), (∀ T, T ∈ S ↔ T.1.trace ≤ B) ∧
      S.card ≤ (2 * B + 1) ^ Fintype.card (Sym2 ι) := exists_finset_trace_le B
  -- Let `E P` be the Fourier coefficients of a polynomial `P` in the nulls and their gradients.
  obtain ⟨E, E_small, series⟩ := exists_linearMap_hasFourierSeries (M := M)
    (fun (i : ThetaChar ι M × Option ι) s ↦ (i.1 s).val) Prod.snd
  replace series (P) : HasFourierSeries M (fun τ ↦ eval (τ.thetaNullJet M) P) (E P) := by
    simpa only [twistChar_one, MvPolynomial.map_id, Int.cast_natCast]
      using! series (.id ℂ) 1 (by simp) P
  let L : MvPolynomial κ ℂ →ₗ[ℂ] G × S → ℂ :=
    .pi fun (q, T) => .proj T.1 ∘ₗ E ∘ₗ (A q).toLinearMap
  refine ⟨G × S, inferInstance, L, ?card, ?size, fun P hP => ?siegel⟩
  case card =>
    calc Fintype.card (G × S)
      _ ≤ σ (s + 25) * ((2 * c + 1) * (k + 1)) ^ Fintype.card (Sym2 ι) := by
        grw [Fintype.card_prod, Fintype.card_coe, card_G, card_S]
        gcongr
        lia
      _ ≤ σ (s + 30) * (k + 1) ^ Fintype.card (Sym2 ι) := by
        rw [mul_pow, ← mul_assoc]
        gcongr
        small [card_sym2_le hι]
  case size =>
    -- A translate of a monomial is a small polynomial, so its first coefficients are small.
    rintro m rfl ⟨q, T, hT⟩
    have monomial_small : monomial m 1 ∈ smallPolysOver m.degree {thetaRootOfUnity M} κ := by
      simpa using monomial_mem_smallPolysOver_add (g := 0) (m := m) one_mem_smallPolyValues le_rfl
    have root_small (ω : rootsOfUnity (2 * M ^ 2) ℂ) :
        ((ω : ℂˣ) : ℂ) ∈ smallPolyValues (σ (s + 5)) {thetaRootOfUnity M} :=
      mem_smallPolyValues_of_pow_eq_one (by small) ((mem_rootsOfUnity' ..).1 ω.2)
    have R_small : ∀ p, R p ∈ smallPolysOver (σ (s + 10)) {thetaRootOfUnity M} _ := fun (ω, i) ↦ by
      small [R, smallPolysOver_mono hb subset_rfl (Q_small i), root_small ω]
    have translate_small : A q (monomial m 1) ∈ smallPolysOver (σ (s + 115)) _ _ :=
      smallPolysOver_mono (by small) subset_rfl (bind₁_mem_smallPolysOver monomial_small
        (σ.one_le (s + 10)) fun i ↦ R_small _)
    have trace_le : T.1.trace ≤ σ (s + 115) := ((mem T).1 hT).trans (mod_cast by small [B])
    show E (A q (monomial m 1)) T ∈ smallPolyValues (σ (s + 115 + 15)) _
    exact E_small (by small [(ZMod.card M).trans_le hM]) _ translate_small T trace_le
  case siegel =>
    -- The translates are bounded at reduced points, and Siegel's bound for their weight is at most
    -- `B`.
    obtain ⟨C, -, bound⟩ := exists_norm_eval_thetaNullJet_le (A · P)
    have large : 4 * reductionConstant g * M ^ 2 *
        (36 * reductionConstant g * g * (w * k) + 1) ≤ B := by
      -- Here `B = c (k + 1)`, and `c` is the case `k = 1` of the left side.
      grind
    have siegel : (fun τ ↦ eval (f τ) P) = 0 ↔
        ∀ γ (T : FourierExponent ι), T.1.trace ≤ B → E (A (t γ) P) T = 0 :=
      (modular hP).eq_zero_iff (fun γ ↦ bound (t γ)) (fun _ ↦ series _) large
    -- These coefficients are the coordinates of `L P`.
    have coordinates : L P = 0 ↔
        ∀ γ (T : FourierExponent ι), T.1.trace ≤ B → E (A (t γ) P) T = 0 := by
      simp [L, G, _root_.funext_iff, mem, ↓Set.forall_subtype_range_iff]
    rw [coordinates, ← siegel, hP.mem_vanishingIdeal_coneOver_iff]
    simp [_root_.funext_iff]

/-- Let `n = g (g + 1) / 2` be the dimension of Siegel space, so that the cone of the nonzero
multiples of the `f τ` has dimension `n + 1`. Any `n + 2` or more linear forms satisfy on it a
nonzero homogeneous relation of degree `σ (s + 110)` (`Ideal.ProjectsToDegree`), where `σ s` bounds
the data of `f`. -/
theorem projectsToDegree : (vanishingIdeal ℂ (coneOver f .univ)).ProjectsToDegree
    (Fintype.card (Sym2 ι) + 1) (σ (s + 110)) := by
  -- The equations of this degree `D` are the solutions of a linear system `L` with at most
  -- `δ (D + 1) ^ n` rows, where `δ = σ (s + 30)`.
  have hι : Fintype.card ι ≤ σ s := by omega
  obtain ⟨ρ, _, L, rows, -, vanish⟩ :=
    hf.exists_linearMap_eq_zero_iff_eval_eq_zero hσ data_le le_rfl
  refine projectsToDegree_coneOver (δ := σ (s + 30)) L ?large ?rank ?kernel
  case large =>
    show (Fintype.card (Sym2 ι) + 1).factorial * σ (s + 30) ≤ σ (s + 110)
    small [card_sym2_le hι]
  case rank =>
    grw [Submodule.rank_le, rank_fun']
    exact_mod_cast rows
  case kernel => exact fun P hP zero τ _ => (vanish P hP).1 zero _ ⟨τ, trivial, .rfl⟩

omit hσ data_le in
/-- **The cone fills its Zariski closure where the family is semiproper.** Let the modular forms `f`
immerse Siegel space in projective space, and let the cone consist of the nonzero multiples of their
values. Let the points of the cone near `p` all come from one compact set of period matrices
(`IsSemiproperAt`). Then `p` lies on the cone if it satisfies all equations of the cone. -/
theorem mem_coneOver {p : κ → ℂ} (at_p : IsSemiproperAt f .univ p)
    (zariski : p ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver f .univ))) : p ∈ coneOver f .univ := by
  -- The family is semiproper off a hypersurface `h = 0` that misses a point of the cone.
  have mem : f (imDiagonal 1) ∈ coneOver f .univ := ⟨_, trivial, .rfl⟩
  obtain ⟨h, ne, proper⟩ := hf.isBoundary.exists_isSemiproperAt_off_hypersurface _ mem
  -- Any scale that bounds the data gives a degree in which linear forms are related on the cone.
  exact hf.isImmersed.mem_coneOver_of_isSemiproperAt
    (hf.projectsToDegree Size.absorbs_id Size.𝒮.strictMono.le_apply)
    hf.continuous.continuousOn hf.refines.ne_zero proper (ne <| · _ mem) at_p zariski

/-- **The cone over a modular immersion is constructible.** Whether a vector lies on it depends only
on which polynomials over `ℤ[ζ]` of degree and logarithmic height at most `σ (s + 140)` vanish at
it. Here `σ s` bounds the genus, the level and the number, weight and size of the forms. -/
theorem isConstructibleOfSize :
    IsConstructibleOfSize (σ (s + 140)) {thetaRootOfUnity M} (coneOver f .univ) := by
  -- Let `p` have the same small equations as the point `z` of the cone. The two points have the
  -- same zero coordinates, so `f` is semiproper at `p`.
  intro z p alike mem
  have hκ : Fintype.card κ ≤ σ s := by omega
  have proper : IsSemiproperAt f .univ p := hf.isBoundary.isSemiproperAt p <|
    hf.isBoundary.isOffZeroLocus_of_forall mem fun i ↦ mt (alike.eq_zero_iff (.inr ⟨i, rfl⟩)).2
  -- Forms of degree at most `σ (s + 110)` cut out the Zariski closure of the cone.
  have cut_out : (vanishingIdeal ℂ (coneOver f .univ)).IsCutOutBy
      {P | ∃ k ≤ σ (s + 110), P.IsHomogeneous k} :=
    hf.isImmersed.isCutOutBy_forms (hf.projectsToDegree hσ data_le)
  refine hf.mem_coneOver proper (cut_out p fun P zero ⟨k, hk, hP⟩ => ?_)
  -- The equations of degree `k` solve a linear system `L` with small columns. The small solutions
  -- vanish at `z`, hence at `p`. By Cramer's rule every solution follows from the small ones.
  obtain ⟨ρ, _, L, -, small, vanish⟩ := hf.exists_linearMap_eq_zero_iff_eval_eq_zero hσ data_le hk
  have cramer : HasSmallLinearRelations (σ (s + 128 + 2))
      (smallPolyValues (σ (s + 138)) {thetaRootOfUnity M})
      {c : ρ → ℂ | ∀ r, c r ∈ smallPolyValues (σ (s + 130)) {thetaRootOfUnity M}} :=
    hasSmallLinearRelations_pi ρ (by small)
  have spanned : P ∈ Submodule.span ℂ {Q ∈ smallPolysOver (σ (s + 140)) {thetaRootOfUnity M} κ |
      Q.support ⊆ P.support ∧ L Q = 0} :=
    cramer.mem_span_smallPolysOver (by omega) (by small) (by small [hP.totalDegree_le])
      (fun m hm ↦ small m (hP.degree_eq_sum_deg_support hm).symm) ((vanish P hP).2 zero)
  refine LinearMap.eqOn_span (f := (aeval p).toLinearMap) (g := 0) ?_ spanned
  -- A small solution with monomials among those of `P` is a form of degree `k`.
  intro Q ⟨Q_small, support, solution⟩
  exact (sameSmallRelations_graph_id_union_pairs_iff.1 alike Q Q_small).1
    ((vanish Q (hP.of_support_subset support)).1 solution z mem)

end IsModularImmersion

/-! ### The cone of theta nulls -/

variable (dvd : 4 ∣ M) (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s) (hM : M ≤ σ s)
include hσ hι hM

/-- If `σ` absorbs the identity and `g, M ≤ σ s`, the number `M ^ (2 g)` of characteristics of level
`M` is at most `σ (s + 10)`. -/
theorem _root_.card_thetaChar_le : Fintype.card (ThetaChar ι M) ≤ σ (s + 10) := by
  simp only [Fintype.card_fun, ZMod.card]
  small

include dvd in
/-- Let `4 ∣ M` and `g, M ≤ σ s`, where `σ` absorbs the identity. Whether a vector lies on the cone
of theta nulls depends only on which polynomials of size `σ (s + 150)` over the algebraic numbers of
that size vanish at it; the offset is generous. So the cone is constructible, with bounded data. -/
theorem _root_.isSmallConstructible_thetaNullCone :
    IsSmallConstructible (σ (s + 150)) (thetaNullCone ι M) :=
  -- The polynomials over `ℤ[ζ]` suffice, and `ζ` is a small algebraic number.
  ((isModularImmersion_thetaNull dvd).isConstructibleOfSize (s := s + 10) hσ
    (by small [(ZMod.card M).trans_le hM])).mono le_rfl
      (Set.singleton_subset_iff.2 (by small [Siegel.thetaRootOfUnity_mem_smallPolyRoots hM]))

end SiegelSpace

end

