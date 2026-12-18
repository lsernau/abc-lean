import Lib.Curve.Divisor.Riemann
import Lib.Derivation.Generators
import Lib.Valuation.Derivation.LogDual

/-!
# Differentials of a function field

This file develops the basic theory of differentials on a curve. Here `K / k` is a separably
generated function field of one variable, with `k` perfect wherever orders of differentials or
derivatives at a place occur. We write `diff k f` for `df`, `formRatio ω η` for `ω / η` and
`derivation k t f` for `df/dt`. The valuation of a place `P` is multiplicative:
`P.1 f = exp (-P.ord f)` for `f ≠ 0`, so `P.1 f ≤ 1` says that `f` is regular at `P`.

The differentials form a line over `K` (`finrank_kaehlerDifferential`). Let `k` be perfect. For a
uniformiser `u` at `P` the differential `du` generates those of the local ring, so a derivation that
is regular on the constants and on `u` preserves this ring (`Place.valuation_apply_le_one`). Applied
to `d/du` this shows that the order of a differential does not depend on `u`. A differential has
finitely many zeros and poles (`finite_support_ordForm`), and the Riemann–Roch space of a canonical
divisor has dimension the genus (`ell_divForm_eq_genus`). The file ends with the regular
`n`-canonical forms (`pluricanonical`). The rest of `Lib.Curve.Differential` and the theory of
residues (`Lib.Curve.Residue.Tate`) build on it.

Reference: Stichtenoth, Algebraic Function Fields and Codes, 1993 (2nd ed. 2009), ch. 4.
-/

open FunctionField IntermediateField Module WithZero

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- If some derivation does not vanish on `f`, then `df ≠ 0`. -/
theorem diff_ne_zero_of_apply_ne_zero (D : Derivation k K K) {f : K} (hf : D f ≠ 0) :
    diff k f ≠ 0 := fun zero ↦ hf (by simpa using congrArg D.liftKaehlerDifferential zero)

/-- A separating element has nonzero differential. -/
theorem IsSeparating.diff_ne_zero {t : K} (ht : IsSeparating k t) : diff k t ≠ 0 := by
  have : Algebra.IsSeparable (adjoin k (.range fun _ : Unit ↦ t)) K :=
    Set.range_const (ι := Unit) ▸ ht.separable
  obtain ⟨D, hD⟩ := ht.isTranscendenceBasis.1.exists_derivation_apply_eq_of_isSeparable 1
  exact diff_ne_zero_of_apply_ne_zero D (by simp [hD ()])

/-- A tame transcendental function has nonzero differential; in characteristic zero every function
is tame. -/
theorem _root_.Transcendental.diff_ne_zero [IsFunctionField k K] {t : K} [IsTame k t]
    (ht : Transcendental k t) : diff k t ≠ 0 :=
  (isSeparating_of_tame ht).diff_ne_zero

/-- Subtracting a constant does not change the differential. -/
theorem diff_sub_algebraMap {R : Type*} [CommSemiring R] [Algebra R k] [Algebra R K]
    [IsScalarTower R k K] (f : K) (a : R) : diff k (f - algebraMap R K a) = diff k f := by
  simp [diff, IsScalarTower.algebraMap_apply R k K]

/-- A function with nonzero differential is nonzero. -/
theorem ne_zero_of_diff_ne_zero {f : K} (hf : diff k f ≠ 0) : f ≠ 0 :=
  ne_zero_of_map (f := KaehlerDifferential.D k K) hf

/-- Over a perfect field a function with nonzero differential is transcendental. -/
theorem transcendental_of_diff_ne_zero [PerfectField k] {f : K} (hf : diff k f ≠ 0) :
    Transcendental k f := fun algebraic ↦
  have separable : IsSeparable k f :=
    PerfectField.separable_of_irreducible (minpoly.irreducible algebraic.isIntegral)
  hf <| (KaehlerDifferential.D k K).apply_eq_zero_of_isSeparable (s := ∅)
    (by simp) (separable.tower_top _)

/-! ### Ratios of forms and the derivations `d/dt` -/

section Ratio

variable {ω η θ : Ω[K⁄k]} {t : K}

/-- For `η ≠ 0`, the ratio `(c η) / η` is `c`. -/
theorem formRatio_smul_self (hη : η ≠ 0) (c : K) : formRatio (c • η) η = c :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_toSpanSingleton K hη) c

/-- For `η ≠ 0`, the ratio `η / η` is one. -/
theorem formRatio_self (hη : η ≠ 0) : formRatio η η = 1 := by
  simpa using formRatio_smul_self hη 1

/-- The ratio of differentials is `K`-homogeneous in the numerator. -/
theorem formRatio_smul_left (c : K) (ω η : Ω[K⁄k]) :
    formRatio (c • ω) η = c * formRatio ω η := map_smul ..

/-- The vector field dual to `η` sends `f` to `df / η`. -/
theorem dualVectorField_apply (η : Ω[K⁄k]) (f : K) :
    dualVectorField η f = formRatio (diff k f) η := rfl

/-- The derivative `df/dt` is the ratio of the differentials `df` and `dt`. -/
theorem derivation_apply (t f : K) : derivation k t f = formRatio (diff k f) (diff k t) := rfl

/-- If `dt ≠ 0`, then `dt/dt = 1`. -/
theorem derivation_self (ht : diff k t ≠ 0) : derivation k t t = 1 := formRatio_self ht

variable [IsFunctionField k K]

variable (k K) in
/-- The differentials of a function field of one variable form a line over that field. -/
theorem finrank_kaehlerDifferential : finrank K Ω[K⁄k] = 1 := by
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  -- A derivation that vanishes at `t` vanishes on the separable extension `K` of `k(t)`.
  have spans : Submodule.span K (.range fun _ : Unit ↦ diff k t) = ⊤ :=
    KaehlerDifferential.span_range_D_eq_top_of_separates_tangents (F := K) fun δ kills ↦
      Derivation.ext fun f ↦
        δ.apply_eq_zero_of_isSeparable (by simpa using kills) (ht.separable.1 f)
  rw [← finrank_top, ← spans, Set.range_const, finrank_span_singleton ht.diff_ne_zero]

/-- Every differential is a multiple of a given nonzero differential. -/
theorem exists_smul_eq_of_ne_zero (hη : η ≠ 0) (ω : Ω[K⁄k]) : ∃ c : K, c • η = ω :=
  exists_smul_eq_of_finrank_eq_one (finrank_kaehlerDifferential k K) hη ω

/-- For `η ≠ 0`, every differential `ω` is `(ω / η) η`. -/
theorem formRatio_smul_cancel (hη : η ≠ 0) (ω : Ω[K⁄k]) : formRatio ω η • η = ω := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_ne_zero hη ω
  rw [formRatio_smul_self hη]

/-- Every differential has the form `f dg`. -/
theorem exists_smul_diff_eq (ω : Ω[K⁄k]) : ∃ f g : K, f • diff k g = ω :=
  have ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  ⟨_, t, formRatio_smul_cancel ht.diff_ne_zero ω⟩

/-- For `η ≠ 0`, the ratio `ω / η` is zero if and only if `ω` is. -/
theorem formRatio_eq_zero_iff (hη : η ≠ 0) : formRatio ω η = 0 ↔ ω = 0 := by
  rw [← smul_eq_zero_iff_left hη, formRatio_smul_cancel hη]

/-- The ratio of two nonzero differentials is nonzero. -/
theorem formRatio_ne_zero (hω : ω ≠ 0) (hη : η ≠ 0) : formRatio ω η ≠ 0 :=
  (formRatio_eq_zero_iff hη).not.2 hω

/-- For `η ≠ 0`, the product of `ω / η` and `η / θ` is `ω / θ`. -/
theorem formRatio_mul_formRatio (hη : η ≠ 0) (ω θ : Ω[K⁄k]) :
    formRatio ω η * formRatio η θ = formRatio ω θ := by
  rw [← formRatio_smul_left, formRatio_smul_cancel hη]

/-- Change of the generator: if `y ωⁿ` is a multiple of `ηⁿ` and `η` is a multiple of `θ`, with
coefficients in `A`, then `y ωⁿ` is a multiple of `θⁿ` with its coefficient in `A`. -/
theorem mul_formRatio_pow_mem_of_mem {S : Type*} [SetLike S K] [SubmonoidClass S K] {A : S}
    {y : K} {n : ℕ} (hη : η ≠ 0) (hy : y * formRatio ω η ^ n ∈ A)
    (ratio : formRatio η θ ∈ A) : y * formRatio ω θ ^ n ∈ A := by
  rw [← formRatio_mul_formRatio hη ω θ, mul_pow, ← mul_assoc]
  exact mul_mem hy (pow_mem ratio n)

/-- For nonzero differentials, the inverse of `ω / η` is `η / ω`. -/
theorem inv_formRatio (hω : ω ≠ 0) (hη : η ≠ 0) : (formRatio ω η)⁻¹ = formRatio η ω :=
  inv_eq_of_mul_eq_one_right (by rw [formRatio_mul_formRatio hη, formRatio_self hω])

/-- For nonzero `θ` and `η`, the quotient of `ω / η` by `θ / η` is `ω / θ`. -/
theorem formRatio_div_formRatio (hθ : θ ≠ 0) (hη : η ≠ 0) (ω : Ω[K⁄k]) :
    formRatio ω η / formRatio θ η = formRatio ω θ := by
  rw [div_eq_mul_inv, inv_formRatio hθ hη, formRatio_mul_formRatio hη]

/-- If `dt ≠ 0`, then `df = (df/dt) dt`. -/
theorem derivation_smul_diff (ht : diff k t ≠ 0) (f : K) : derivation k t f • diff k t = diff k f :=
  formRatio_smul_cancel ht _

/-- The chain rule: if `dt ≠ 0`, every `k`-derivation `D` of `K` satisfies `D f = (df/dt) D t`. -/
theorem apply_eq_derivation_mul_apply (ht : diff k t ≠ 0) (D : Derivation k K K) (f : K) :
    D f = derivation k t f * D t := by
  simpa using congrArg D.liftKaehlerDifferential (derivation_smul_diff ht f).symm

/-- If `dt ≠ 0`, then `df/dt = 0` if and only if `df = 0`. -/
theorem derivation_eq_zero_iff {f : K} (ht : diff k t ≠ 0) :
    derivation k t f = 0 ↔ diff k f = 0 :=
  formRatio_eq_zero_iff ht

/-- If `dt` and `df` are nonzero, so is `df/dt`. -/
theorem derivation_ne_zero {f : K} (ht : diff k t ≠ 0) (hf : diff k f ≠ 0) :
    derivation k t f ≠ 0 :=
  formRatio_ne_zero hf ht

end Ratio

/-! ### Separating elements -/

/-- In a finitely generated field, a transcendental element whose differential spans all
differentials is a separating element, since the field is unramified over `k(t)`. -/
theorem IsSeparating.of_span_eq_top [Algebra.EssFiniteType k K] {t : K} (ht : Transcendental k t)
    (span : Submodule.span K {diff k t} = ⊤) : IsSeparating k t :=
  have : Algebra.EssFiniteType k⟮t⟯ K := .of_comp k _ K
  have : Algebra.FormallyUnramified k⟮t⟯ K :=
    KaehlerDifferential.formallyUnramified_of_span_eq_top (u := fun _ : Unit ↦ t)
      (Set.range_const (ι := Unit) ▸ span) k⟮t⟯ fun _ ↦ ⟨AdjoinSimple.gen k t, rfl⟩
  ⟨ht, Algebra.FormallyUnramified.finite_of_free .., Algebra.FormallyUnramified.isSeparable ..⟩

variable [IsFunctionField k K] [PerfectField k]

/-- Over a perfect field, `t` is a separating element if and only if `dt ≠ 0`. -/
theorem isSeparating_iff_diff_ne_zero {t : K} : IsSeparating k t ↔ diff k t ≠ 0 :=
  ⟨IsSeparating.diff_ne_zero, fun hdt ↦ .of_span_eq_top (transcendental_of_diff_ne_zero hdt) <|
    (Submodule.span_singleton_eq_top_iff ..).2 (exists_smul_eq_of_ne_zero hdt)⟩

/-! ### Uniformisers -/

namespace Place

variable (P : Place k K) {f t u : K} {ω η : Ω[K⁄k]}
  {R : Type*} [CommRing R] [Algebra R K]

/-- Over a perfect field, a derivation that maps the constants and one uniformiser `u` to functions
regular at `P` maps every function regular at `P` to such a function. The reason is that `du`
generates the differentials of the local ring. -/
theorem valuation_apply_le_one (D : Derivation R K K)
    (constants : ∀ c, D (algebraMap k K c) ∈ P.ring) (hu : P.ord u = 1) (regular : P.1 (D u) ≤ 1)
    (hf : P.1 f ≤ 1) : P.1 (D f) ≤ 1 :=
  have generates := P.span_D_eq_top (u := ⟨u, P.mem_ring_of_ord_eq_one hu⟩) hu
  D.map_mem_of_span_eq_top generates P.ring.subtype (fun b _ ↦ mul_mem b.2) constants
    (fun _ ↦ regular) ⟨f, hf⟩

/-- Over a perfect field, a uniformiser at a place has nonzero differential. -/
theorem diff_ne_zero_of_ord_eq_one (hu : P.ord u = 1) : diff k u ≠ 0 := fun zero ↦ by
  -- Otherwise `d` vanishes on the local ring, which contains a separating element `t`.
  obtain ⟨t, regular, ht⟩ := IsFunctionField.exists_isSeparating_mem k P.ring
  lift u to P.ring using P.mem_ring_of_ord_eq_one hu
  have kills : (KaehlerDifferential.D k K).compAlgebraMap P.ring = 0 :=
    Derivation.eq_zero_of_span_eq_top (P.span_D_eq_top hu) fun _ ↦ zero
  exact ht.diff_ne_zero congr($kills ⟨t, regular⟩)

/-- Over a perfect field, the chosen uniformiser at `P` has nonzero differential. -/
theorem diff_uniformizer_ne_zero : diff k P.uniformizer ≠ 0 :=
  P.diff_ne_zero_of_ord_eq_one P.ord_uniformizer

/-- If `k` is perfect, `u` is a uniformiser at `P` and `f` is regular at `P`, then `df/du` is
regular at `P`. -/
theorem valuation_derivation_le_one (hu : P.ord u = 1) (hf : P.1 f ≤ 1) :
    P.1 (derivation k u f) ≤ 1 :=
  P.valuation_apply_le_one _ (by simp) hu
    (by simp [derivation_self (P.diff_ne_zero_of_ord_eq_one hu)]) hf

/-! ### The order of a form at a place -/

omit [IsFunctionField k K] [PerfectField k] in
/-- By convention the zero differential has order zero. -/
@[simp] theorem ordForm_zero : P.ordForm (0 : Ω[K⁄k]) = 0 := by
  simp [ordForm, formRatio]

/-- For nonzero `f` and `ω`, the order of `f ω` is the sum of the orders of `f` and `ω`. -/
theorem ordForm_smul (hf : f ≠ 0) (hω : ω ≠ 0) : P.ordForm (f • ω) = P.ord f + P.ordForm ω := by
  rw [ordForm, ordForm, formRatio_smul_left]
  exact P.1.ord_mul hf (formRatio_ne_zero hω P.diff_uniformizer_ne_zero)

omit [IsFunctionField k K] [PerfectField k] in
/-- A nonzero constant factor does not change the order of a form. -/
theorem ordForm_const_smul {c : k} (hc : c ≠ 0) (ω : Ω[K⁄k]) : P.ordForm (c • ω) = P.ordForm ω := by
  rw [ordForm, ← algebraMap_smul K, formRatio_smul_left, ← Algebra.smul_def, P.ord_smul hc, ordForm]

/-- If `df ≠ 0`, the order of `d(1/f) = -df / f²` is `ord df - 2 ord f`. -/
theorem ordForm_diff_inv (hf : diff k f ≠ 0) :
    P.ordForm (diff k f⁻¹) = P.ordForm (diff k f) - 2 * P.ord f := by
  have formula : diff k f⁻¹ = ((-1 : k) • f⁻¹ ^ 2) • diff k f := by simp [Derivation.leibniz_inv]
  rw [formula, P.ordForm_smul (by simp [ne_zero_of_diff_ne_zero hf]) hf, P.ord_smul (by simp)]
  simp [neg_add_eq_sub]

/-- The order of a ratio of nonzero differentials is the difference of their orders. -/
theorem ord_formRatio (hω : ω ≠ 0) (hη : η ≠ 0) :
    P.ord (formRatio ω η) = P.ordForm ω - P.ordForm η := by
  rw [eq_sub_iff_add_eq, ← P.ordForm_smul (formRatio_ne_zero hω hη) hη, formRatio_smul_cancel hη]

/-- For nonzero differentials, `ω / η` has the valuation `exp (ord η - ord ω)`. -/
theorem valuation_formRatio (hω : ω ≠ 0) (hη : η ≠ 0) :
    P.1 (formRatio ω η) = exp (P.ordForm η - P.ordForm ω) := by
  rw [P.valuation_eq_exp_neg_ord (formRatio_ne_zero hω hη), P.ord_formRatio hω hη, neg_sub]

/-- For `η ≠ 0` and any `ω`, zero or not, `ω / η` has valuation at most `exp (ord η - ord ω)`. -/
theorem valuation_formRatio_le (hη : η ≠ 0) (ω : Ω[K⁄k]) :
    P.1 (formRatio ω η) ≤ exp (P.ordForm η - P.ordForm ω) := by
  obtain rfl | hω := eq_or_ne ω 0
  · simp [(formRatio_eq_zero_iff hη).2]
  · exact (P.valuation_formRatio hω hη).le

/-- If `dt` and `df` are nonzero, the order of `df/dt` is `ord df - ord dt`. -/
theorem ord_derivation (ht : diff k t ≠ 0) (hf : diff k f ≠ 0) :
    P.ord (derivation k t f) = P.ordForm (diff k f) - P.ordForm (diff k t) :=
  P.ord_formRatio hf ht

omit [IsFunctionField k K] [PerfectField k] in
/-- The order of `df` is that of `df/du`, for the chosen uniformiser `u`. -/
theorem ordForm_diff_eq_ord_derivation_uniformizer (f : K) :
    P.ordForm (diff k f) = P.ord (derivation k P.uniformizer f) := rfl

/-- The differential of a function that is regular at `P` has no pole at `P`. -/
theorem ordForm_diff_nonneg (hf : P.1 f ≤ 1) : 0 ≤ P.ordForm (diff k f) := by
  rw [ordForm_diff_eq_ord_derivation_uniformizer, ← valuation_le_one_iff]
  exact P.valuation_derivation_le_one P.ord_uniformizer hf

/-- **Regular vector fields.** Let `dt ≠ 0`. The vector field `D = (D t) d/dt` preserves the local
ring of `P` if and only if `D t` vanishes at `P` at least as much as `dt`. -/
theorem mapsTo_ring_iff (ht : diff k t ≠ 0) (D : Derivation k K K) :
    Set.MapsTo D P.ring P.ring ↔ P.1 (D t) ≤ exp (-P.ordForm (diff k t)) := by
  -- Both sides say that `D u` is regular, for the chosen uniformiser `u`, as `D t = (dt/du) D u`.
  have hu := P.diff_uniformizer_ne_zero
  rw [apply_eq_derivation_mul_apply hu D t, map_mul, ordForm_diff_eq_ord_derivation_uniformizer,
    P.valuation_eq_exp_neg_ord (derivation_ne_zero hu ht), mul_le_iff_le_one_right exp_pos]
  exact ⟨fun maps ↦ maps P.uniformizer_mem_ring,
    fun regular _ ↦ P.valuation_apply_le_one D (by simp) P.ord_uniformizer regular⟩

/-- If `t` is regular at `P` and `d/dt` preserves the local ring of `P`, then `dt` has order zero at
`P`. For `dt = 0` this is the convention. -/
theorem ordForm_diff_eq_zero_of_mapsTo (regular : P.1 t ≤ 1)
    (preserves : Set.MapsTo (derivation k t) P.ring P.ring) : P.ordForm (diff k t) = 0 := by
  obtain zero | ht := eq_or_ne (diff k t) 0
  · simp [zero]
  rw [P.mapsTo_ring_iff ht, derivation_self ht, map_one, ← exp_zero, exp_le_exp,
    neg_nonneg] at preserves
  exact preserves.antisymm (P.ordForm_diff_nonneg regular)

/-- The differential of any uniformiser at `P` has order zero at `P`. -/
theorem ordForm_diff_of_ord_eq_one (hu : P.ord u = 1) : P.ordForm (diff k u) = 0 :=
  P.ordForm_diff_eq_zero_of_mapsTo (P.mem_ring_of_ord_eq_one hu)
    fun _ ↦ P.valuation_derivation_le_one hu

/-! ### Regular forms at a place -/

/-- For `ω ≠ 0`, the differential `f ω` has a pole of order at most `n ≥ 0` at `P` if and only if
`f` has a pole of order at most `ord ω + n` there. -/
theorem neg_le_ordForm_smul_iff (hω : ω ≠ 0) {n : ℤ} (hn : 0 ≤ n) :
    -n ≤ P.ordForm (f • ω) ↔ P.1 f ≤ exp (P.ordForm ω + n) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simpa
  · rw [P.ordForm_smul hf hω, P.valuation_le_exp_iff hf]
    omega

/-- For `ω ≠ 0`, the differential `f ω` is regular at `P` if and only if `f` has a pole of order at
most `ord ω` there. -/
theorem ordForm_smul_nonneg_iff (hω : ω ≠ 0) :
    0 ≤ P.ordForm (f • ω) ↔ P.1 f ≤ exp (P.ordForm ω) := by
  simpa using P.neg_le_ordForm_smul_iff hω le_rfl

/-- Multiplication by a function that is regular at `P` does not raise the order of the pole of a
differential. The bound `m` is not positive, as the zero differential has order zero. -/
theorem le_ordForm_smul {m : ℤ} (hf : P.1 f ≤ 1) (hm : m ≤ 0) (hω : m ≤ P.ordForm ω) :
    m ≤ P.ordForm (f • ω) := by
  obtain zero | ne := eq_or_ne (f • ω) 0
  · simpa [zero]
  · grw [P.ordForm_smul (left_ne_zero_of_smul ne) (right_ne_zero_of_smul ne), ← hω,
      ← P.valuation_le_one_iff.1 hf, zero_add]

/-- A differential is a sum of terms `c du`, with `c` and `u` regular at `P`, if and only if it has
no pole at `P`. -/
theorem mem_formsOn_ring_iff : ω ∈ formsOn k (P.ring : Set K) ↔ 0 ≤ P.ordForm ω := by
  refine ⟨fun hω ↦ ?_, fun regular ↦ ?_⟩
  · -- The coefficient of `c df` in the basis `du` is `c (df/du)`.
    let ratio := (LinearMap.toSpanSingleton K _ (diff k P.uniformizer)).leftInverse
    let O := ValuationSubring.IsOver.toSubalgebra P.algebraMap_mem_ring
    have le : formsOn k P.ring ≤ O.toSubmodule.comap (ratio.restrictScalars k) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, f, hf, rfl⟩
      show ratio (c • diff k f) ∈ P.ring
      exact ratio.map_smul c _ ▸ mul_mem hc (P.valuation_derivation_le_one P.ord_uniformizer hf)
    exact P.valuation_le_one_iff.1 (le hω)
  · -- `ω = (ω / du) du` for the uniformiser `u`.
    exact Submodule.subset_span ⟨_, P.valuation_le_one_iff.2 regular, P.uniformizer,
      P.uniformizer_mem_ring, (formRatio_smul_cancel P.diff_uniformizer_ne_zero ω).symm⟩

/-- If `dz ≠ 0` and `f` is regular at `P`, then `df/dz` has a pole of order at most `ord dz` at
`P`. -/
theorem valuation_derivation_le_exp_ordForm {z : K} (hz : diff k z ≠ 0) (hf : P.1 f ≤ 1) :
    P.1 (derivation k z f) ≤ exp (P.ordForm (diff k z)) := by
  rw [← P.ordForm_smul_nonneg_iff hz, derivation_smul_diff hz]
  exact P.ordForm_diff_nonneg hf

/-- Let `ω ≠ 0` and `n ∈ ℤ`. The form `φ ωⁿ` is regular at `P` if and only if its coefficient
`φ (ω / du)ⁿ` with respect to the chosen uniformiser `u` is. -/
theorem valuation_le_iff_mul_zpow_mem (hω : ω ≠ 0) {φ : K} {n : ℤ} :
    P.1 φ ≤ exp (n * P.ordForm ω) ↔ φ * formRatio ω (diff k P.uniformizer) ^ n ∈ P.ring := by
  have ne := zpow_ne_zero n (formRatio_ne_zero hω P.diff_uniformizer_ne_zero)
  simpa [ordForm, mem_ring_iff] using! (P.valuation_mul_le_exp_iff ne (n := 0)).symm

/-! ### Logarithmic derivatives -/

omit [IsFunctionField k K] [PerfectField k] in
/-- If a derivation `D` maps the ring of `P` into itself, then nonzero functions of the same
valuation at `P` have logarithmic derivatives that differ by a function regular at `P`. -/
theorem valuation_logDeriv_sub_le_one {D : Derivation R K K} (regular : Set.MapsTo D P.ring P.ring)
    {g : K} (hf : f ≠ 0) (eq : P.1 f = P.1 g) : P.1 (D f / f - D g / g) ≤ 1 := by
  -- The difference is `D ε / ε` for the unit `ε = f / g`.
  have hg : g ≠ 0 := fun zero ↦ hf (by simpa [zero] using eq)
  have unit : P.1 (f / g) = 1 := by simp [eq, hg]
  rw [← D.logDeriv_div hf hg, map_div₀, unit, div_one]
  exact regular unit.le

omit [IsFunctionField k K] [PerfectField k] in
/-- Let the derivation `D` map the ring of `P` into itself, and let `u` be a uniformiser. Then the
logarithmic derivative `D f / f` is `(ord f) D u / u` plus a function regular at `P`. -/
theorem valuation_apply_div_sub_le_one {D : Derivation R K K} (regular : Set.MapsTo D P.ring P.ring)
    (hu : P.ord u = 1) (f : K) : P.1 (D f / f - P.ord f * (D u / u)) ≤ 1 := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  -- The functions `f` and `u ^ ord f` have the same valuation.
  have same : P.1 f = P.1 (u ^ P.ord f) := by
    simp [P.valuation_eq_exp_neg_one_of_ord_eq_one hu, P.valuation_eq_exp_neg_ord ne, ← exp_zsmul]
  rw [← D.logDeriv_zpow]
  exact P.valuation_logDeriv_sub_le_one regular ne same

omit [IsFunctionField k K] [PerfectField k] in
/-- **A simple pole reads the derivative at a zero.** Let the derivation `D` map the ring of `P`
into itself, let `a` vanish at `P`, and let `D a` have the value `c`. The form `df / f` has at most
a simple pole, of residue `ord f`. So `a D f / f` has the value `(ord f) c` at `P`. -/
theorem mul_logDeriv_mem_fibre {D : Derivation R K K} (regular : Set.MapsTo D P.ring P.ring)
    {a : K} (zero : P.1 a < 1) {c : k} (value : P ∈ fibre k (D a) c) (f : K) :
    P ∈ fibre k (a * D f / f) (P.ord f * c) := by
  -- For a uniformiser `u` the function `a D u / u = D a - u D (a / u)` has the value `c`.
  let u := P.uniformizer
  have quotient : P.1 (D (a / u)) ≤ 1 := regular <| by
    simpa [P.mem_ring_iff, u, div_le_one₀] using P.valuation_le_exp_neg_one zero
  have leibniz : a * (D u / u) - algebraMap k K c = D a - algebraMap k K c - u * D (a / u) := by
    simp only [D.leibniz_div, smul_eq_mul, u]
    field [P.uniformizer_ne_zero]
  have simple : P ∈ fibre k (a * (D u / u)) c := by
    rw [mem_fibre, leibniz]
    refine P.1.map_sub_lt value ?_
    grw [map_mul, quotient]
    simp [u]
  -- Up to a function that vanishes at `P`, `a D f / f` is `ord f` times this function.
  have error : P.1 (a * (D f / f - P.ord f * (D u / u))) < 1 := by
    grw [map_mul, P.valuation_apply_div_sub_le_one regular P.ord_uniformizer, mul_one, zero]
  simpa [mem_fibre, Algebra.smul_def, mul_sub, mul_left_comm a, mul_div_assoc] using
    P.1.map_add_lt error (smul_mem_fibre simple (P.ord f))

/-- For a perfect field `k` and a uniformiser `u`, the logarithmic derivative `u (df/du) / f` has
the value `ord f` at `P`. -/
theorem mul_derivation_div_mem_fibre (hu : P.ord u = 1) (f : K) :
    P ∈ fibre k (u * derivation k u f / f) (P.ord f) := by
  have one : P ∈ fibre k (derivation k u u) 1 := by
    simp [derivation_self (P.diff_ne_zero_of_ord_eq_one hu), mem_fibre]
  simpa using P.mul_logDeriv_mem_fibre (fun _ ↦ P.valuation_derivation_le_one hu)
    (P.valuation_lt_one_of_ord_pos hu.ge) one f

/-- Over a perfect field, differentiation in a uniformiser raises the order of a pole by at most
one. -/
theorem valuation_derivation_le_exp_add_one (hu : P.ord u = 1) {n : ℤ} (hf : P.1 f ≤ exp n) :
    P.1 (derivation k u f) ≤ exp (n + 1) := by
  -- The logarithmic derivative `(df/du) / f` has at most a simple pole.
  have log : P.1 (derivation k u f / f) ≤ exp 1 := by
    simpa [mul_div_assoc, P.valuation_eq_exp_neg_one_of_ord_eq_one hu, exp_neg, inv_mul_le_iff₀,
      -inv_exp, -map_div₀] using fibre.valuation_le_one (P.mul_derivation_div_mem_fibre hu f)
  grw [← (derivation k u).mul_apply_div f, map_mul, hf, log, exp_add]

/-- If `df ≠ 0`, the order of `df` is at least `ord f - 1`. -/
theorem ord_sub_one_le_ordForm_diff (hf : diff k f ≠ 0) : P.ord f - 1 ≤ P.ordForm (diff k f) := by
  have le := P.valuation_derivation_le_exp_add_one P.ord_uniformizer
    (P.valuation_eq_exp_neg_ord (ne_zero_of_diff_ne_zero hf)).le
  rwa [P.valuation_le_exp_iff (derivation_ne_zero P.diff_uniformizer_ne_zero hf), neg_add',
    neg_neg] at le

/-- If `f` vanishes at `P`, and `df` is nonzero and has order zero at `P`, then the zero of `f` is
simple. -/
theorem ord_eq_one_of_ordForm_diff_eq_zero (ne : diff k f ≠ 0) (zero : P.1 f < 1)
    (order : P.ordForm (diff k f) = 0) : P.ord f = 1 := by
  have pos := (P.valuation_lt_one_iff (ne_zero_of_diff_ne_zero ne)).1 zero
  have le := P.ord_sub_one_le_ordForm_diff ne
  omega

variable (hf : (P.ord f : k) ≠ 0)
include hf

/-- If the order of `f` at `P` is nonzero in the perfect field `k`, then `df/du` has order exactly
`ord f - 1` for the chosen uniformiser `u`. -/
theorem valuation_derivation_eq_exp : P.1 (derivation k P.uniformizer f) = exp (1 - P.ord f) := by
  -- The logarithmic derivative has the nonzero value `ord f`, so it is a unit.
  have ne : f ≠ 0 := fun zero ↦ by simp [zero] at hf
  have unit : P.1 (P.uniformizer * derivation k P.uniformizer f / f) = 1 :=
    fibre.valuation_eq_one (P.mul_derivation_div_mem_fibre P.ord_uniformizer f) hf
  simpa [P.valuation_eq_exp_neg_ord ne, exp_neg, inv_mul_eq_iff_eq_mul₀, eq_div_iff, mul_assoc,
    -inv_exp] using unit

/-- If the order of `f` at some place is nonzero in the perfect field `k`, then `df ≠ 0`. -/
theorem diff_ne_zero_of_ord_ne_zero : diff k f ≠ 0 :=
  diff_ne_zero_of_apply_ne_zero _ (P.ne_zero_of_valuation_eq (P.valuation_derivation_eq_exp hf))

/-- If the order of `f` at `P` is nonzero in `k`, then `df` has order exactly `ord f - 1` at `P`. -/
theorem ordForm_diff_eq_ord_sub_one : P.ordForm (diff k f) = P.ord f - 1 :=
  (P.ord_eq_neg_of_valuation_eq_exp (P.valuation_derivation_eq_exp hf)).trans (neg_sub ..)

end Place

/-! ### Canonical divisors -/

omit [PerfectField k] in
/-- A vector field is regular at all but finitely many places. -/
theorem eventually_mapsTo_ring (D : Derivation k K K) :
    ∀ᶠ P : Place k K in Filter.cofinite, Set.MapsTo D P.ring P.ring := by
  -- Let `t` be separating, and let `s` generate the integral closure `A` of `k[t]`. Where `t` and
  -- the values of `D` on `s` are regular, `D` is regular on `A`, hence on the ring of the place, a
  -- localisation of `A`.
  obtain ⟨t, -, finite, separable⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  let A := integralOver k {t}
  obtain ⟨s, generates⟩ : A.FG := (Subalgebra.fg_iff_finiteType _).2 inferInstance
  filter_upwards [eventually_valuation_le_one k t,
    s.eventually_all.2 fun b _ ↦ eventually_valuation_le_one k (D b)] with P regular on_s
  have subset : (A : Set K) ⊆ P.ring := P.integralOver_subset regular
  have eq : (localAt A P.ring : Set K) = P.ring := coe_localAt_eq le_rfl subset
  have on_A (b) (hb : b ∈ A) : D b ∈ P.ring :=
    D.apply_mem_of_smul_mem (generates.ge hb)
      (fun _ hc _ ↦ mul_mem (subset (generates.le hc))) on_s
  exact fun _ ↦ derivation_mem_of_localAt_eq eq on_A

/-- The differential `dt` has order zero at all but finitely many places. -/
theorem eventually_ordForm_diff_eq_zero (t : K) :
    ∀ᶠ P : Place k K in Filter.cofinite, P.ordForm (diff k t) = 0 := by
  -- It has order zero wherever `t` and the vector field `d/dt` are regular.
  filter_upwards [eventually_valuation_le_one k t, eventually_mapsTo_ring (derivation k t)]
    with P using P.ordForm_diff_eq_zero_of_mapsTo

/-- A differential has finitely many zeros and poles. -/
theorem finite_support_ordForm (ω : Ω[K⁄k]) :
    (Function.support fun P : Place k K ↦ P.ordForm ω).Finite := by
  obtain rfl | hω := eq_or_ne ω 0
  · simp
  obtain ⟨f, g, rfl⟩ := exists_smul_diff_eq ω
  simp only [Place.ordForm_smul _ (left_ne_zero_of_smul hω) (right_ne_zero_of_smul hω)]
  exact ((finite_support_ord k f).union (eventually_ordForm_diff_eq_zero g)).subset
    (Function.support_add _ _)

variable {ω : Ω[K⁄k]}

/-- The coefficient of `P` in the divisor of `ω` is the order of `ω` at `P`. -/
@[simp] theorem divForm_apply (ω : Ω[K⁄k]) (P : Place k K) : divForm ω P = P.ordForm ω :=
  Finsupp.finsum_single_apply (finite_support_ordForm ω) P

/-- A differential is regular if and only if its order at each place is at least zero. -/
theorem mem_regularForms_iff : ω ∈ regularForms k K ↔ ∀ P : Place k K, 0 ≤ P.ordForm ω := by
  simp [regularForms, Place.mem_formsOn_ring_iff]

/-- For `ω ≠ 0`, the regular differentials are the `f ω` with `f ∈ L(div ω)`. -/
theorem map_sections_divForm (hω : ω ≠ 0) :
    (divForm ω).sections.map (.smulRight .id ω) = regularForms k K := by
  ext η
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hω η
  simp [mem_regularForms_iff, Place.ordForm_smul_nonneg_iff _ hω, Divisor.mem_sections,
    (smul_left_injective K hω).eq_iff]

/-- The Riemann–Roch space of the divisor of a nonzero differential has dimension the genus. -/
theorem ell_divForm_eq_genus (hω : ω ≠ 0) : (divForm ω).ell = genus k K := by
  rw [genus, ← map_sections_divForm hω]
  exact (Submodule.equivMapOfInjective _ (smul_left_injective K hω) _).finrank_eq

/-! ### Pluricanonical forms -/

omit [IsFunctionField k K] [PerfectField k]

variable (k) in
/-- The regular `n`-canonical forms, represented by their coefficients: the space of functions `φ`
such that `φ (dx)ⁿ` has no pole. It is the Riemann–Roch space `L(n div dx)`, and is meant for
`dx ≠ 0`. -/
abbrev pluricanonical (x : K) (n : ℕ) : Submodule k K := (n • divForm (diff k x)).sections

variable {x φ ψ : K} {n n' : ℕ}

/-- The product of a regular `n`-canonical form and a regular `n'`-canonical form is a regular
`(n + n')`-canonical form. -/
theorem mul_mem_pluricanonical (hφ : φ ∈ pluricanonical k x n) (hψ : ψ ∈ pluricanonical k x n') :
    φ * ψ ∈ pluricanonical k x (n + n') := by
  rw [pluricanonical, add_smul]
  exact Divisor.mul_mem_sections hφ hψ

/-- The `m`-th power of a regular `n`-canonical form is a regular `n m`-canonical form. -/
theorem pow_mem_pluricanonical (hφ : φ ∈ pluricanonical k x n) (m : ℕ) :
    φ ^ m ∈ pluricanonical k x (n * m) := by
  simpa only [pluricanonical, smul_smul, mul_comm] using Divisor.pow_mem_sections hφ m

variable [PerfectField k] [IsFunctionField k K]

/-- If `dx ≠ 0`, the regular forms `φ dx` form a space whose dimension is the genus. -/
theorem finrank_pluricanonical_one (hx : diff k x ≠ 0) :
    finrank k (pluricanonical k x 1) = genus k K := by
  rw [pluricanonical, one_smul, ← Divisor.ell, ell_divForm_eq_genus hx]

/-- The form `φ (dx)ⁿ` is regular if and only if at each place `φ` has a pole of order at most
`n ord dx`. -/
theorem mem_pluricanonical_iff :
    φ ∈ pluricanonical k x n ↔ ∀ P : Place k K, P.1 φ ≤ exp (n * P.ordForm (diff k x)) := by
  simp [pluricanonical, Divisor.mem_sections]

/-- If `dx ≠ 0`, the form `φ (dx)ⁿ` is regular if and only if at every place its coefficient
`φ (dx/du)ⁿ` with respect to the chosen uniformiser `u` is regular. -/
theorem mem_pluricanonical_iff_valuation_le_one (hx : diff k x ≠ 0) :
    φ ∈ pluricanonical k x n ↔
      ∀ P : Place k K, P.1 (φ * derivation k P.uniformizer x ^ n) ≤ 1 := by
  simp [mem_pluricanonical_iff, Place.valuation_le_iff_mul_zpow_mem _ hx, Place.mem_ring_iff,
    derivation_apply]

/-- Regularity of a form does not depend on the coordinate: if `dx` and `dy` are nonzero, then
`φ (dx/dy)ⁿ (dy)ⁿ` is regular if and only if `φ (dx)ⁿ` is. -/
theorem mul_derivation_pow_mem_pluricanonical_iff (hx : diff k x ≠ 0) {y : K} (hy : diff k y ≠ 0) :
    φ * derivation k y x ^ n ∈ pluricanonical k y n ↔ φ ∈ pluricanonical k x n := by
  simp only [mem_pluricanonical_iff_valuation_le_one, hx, hy, mul_assoc, ← mul_pow,
    ← apply_eq_derivation_mul_apply hy, ne_eq, not_false_eq_true]

end Curve
