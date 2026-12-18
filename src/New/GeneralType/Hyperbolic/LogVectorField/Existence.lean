import New.GeneralType.Hyperbolic.LogVectorField.Basic
import Lib.BDivisor.Valuation
import Lib.Field.Transcendence.DifferentialField
import Lib.Pluricanonical.Logarithmic
import Lib.Resolution.TestFrames
import Lib.Valuation.ZariskiRiemann.GraphClosure

/-!
# Existence of models with logarithmic vector fields

This file constructs the model and the vector fields on which one proves that hyperbolic varieties
are of logarithmic general type. The model is not resolved; local uniformisation
(`Lib.Resolution.TestFrames`) takes the place of a resolution. Let `K / k` be a function field of
dimension `n`, where `k` is embedded in `ℂ`. Three boundaries occur. The closed set `Z` lies in the
given projective variety, and `Δ` is the set of the valuation rings of `K` centred on `Z`. A
`ProjectiveModel` `Y` of `K`, with homogeneous coordinates `Y.x` and étale coordinates `ξ` on the
chart `0`, has its own boundary `D`, the common zeros of the *inner* coordinates; in the main result
the inner charts, which cover `Y ∖ D`, miss `Z`. On a singular `Y` the class `K_Y + D` means the
b-divisor `LogVectorFieldModel.logCanonical`, and a section `f` of `m (K_Y + D)` is read as the form
`f (dξ₁ ∧ ⋯ ∧ dξₙ) ^ m`.

Main result (`exists_logVectorFieldModel_sections_le_pluriforms`): above the given variety there is
a `LogVectorFieldModel`, finitely many polynomial vector fields on the cone over `Y` that are
tangent to `D`, for which these forms have at most logarithmic poles along `Δ`, at all prime
divisors of `K`. So `K` is of logarithmic general type if `K_Y + D` is big, which is how
`Hyperbolic.Theorem` uses it.

A form is logarithmic at a divisor `t = 0` of `Δ` if its value on fields like `t ∂/∂t`, `∂/∂s` has
no pole (`IsTangentAt`; `∂/∂t` is not tangent). Finitely many fields test all divisors, on the
closure of the graph of finitely many functions in a product of projective lines
(`exists_projectiveModel`). Take as fields of the cone multiples of these fields by functions that
clear denominators in a chart; finitely many serve because its ring is noetherian
(`ProjectiveModel.exists_logVectorFieldModel`).
-/

open MvPolynomial FunctionField Filter Set Module

namespace Hyperbolic

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} {Δ : Set (ValuationSubring K)}

/-! ### Sections of `K_Y + D` on vector fields -/

open CartierBDivisor in
/-- Sections of `m (K_Y + D)` give forms without poles on the vector fields of the cone. Let the
valuation ring `V` contain the ring of the chart `b`. Let `δ` be `n` derivations such that the
`x b ^ e δ i` are, up to units of `V`, among the derivations of `C`, which have the degree `e`. Then
for a section `f` the value of the form `f (dξ₁ ∧ ⋯ ∧ dξₙ) ^ m` on `δ` lies in `V`. -/
theorem LogVectorFieldModel.mul_jacobian_pow_mem (C : LogVectorFieldModel M) {m : ℕ} {f : K}
    (hf : f ∈ (m • C.logCanonical).sections) {b} {V : ValuationSubring K}
    (le : (chart k C.x b : Set K) ⊆ V) {δ : Fin n → Derivation k K K}
    (lifts : ∀ i, ∃ p s, V.valuation s = 1 ∧ C.derivation p = C.x b ^ C.e • s • δ i) :
    f * jacobian δ ξ ^ m ∈ V := by
  choose φ s unit eq using lifts
  -- The product of `f` with a power of a determinant `g φ` of generating fields is a section of
  -- `N` hyperplanes.
  let g (φ) : K := C.frameDet φ
  let N := C.e * n * m
  have divisor :
      m • C.logCanonical + m • hyperplaneDivisor k g = hyperplaneDivisor k (C.x ^ N) := by
    simp only [hyperplaneDivisor_pow, logCanonical, N]
    module
  have cleared : f * g φ ^ m ∈ (hyperplaneDivisor k (C.x ^ N)).sections :=
    divisor ▸ mul_mem_sections hf (pow_mem_sections (mem_sections_hyperplaneDivisor φ) _)
  -- At `V` the coordinate `x` has the largest poles.
  set x := C.x b
  have regular (l) : x⁻¹ * C.x l ∈ V := le (div_eq_inv_mul (C.x l) _ ▸ div_mem_chart C.x l _)
  have integral : x⁻¹ ^ N * (f * g φ ^ m) ∈ V :=
    mul_mem_of_mem_sections
      (Function.ne_iff.2 ⟨0, by simp [C.x_zero]⟩) cleared (.of_subalgebra_subset le)
      fun l ↦ by simpa only [mul_pow] using! pow_mem (regular l) N
  -- Up to a unit this element is the value of the form on `δ`.
  have value : x⁻¹ ^ N * (f * g φ ^ m) = (∏ i, s i) ^ m * (f * jacobian δ ξ ^ m) := by
    simp only [g, N, coe_frameDet, Function.comp_def, eq, jacobian_smul, Fin.prod_const, mul_pow,
      pow_mul, inv_pow]
    field [show x ≠ 0 from C.x_ne b]
  rw [value] at integral
  simpa [← V.valuation_le_one_iff, unit] using integral

/-! ### Logarithmic fields on a chart -/

namespace ProjectiveModel

variable (Y : ProjectiveModel M) (b : Y.ι)

/-- The derivation `δ` takes each coordinate `x_l / x_b` of the chart `b` to a regular multiple of a
coordinate, and inner ones to multiples of inner ones. So it is a vector field on the chart that is
tangent to the boundary. -/
def IsLogField (δ : Derivation k K K) : Prop :=
  ∀ l, ∃ a, (l ∈ Y.inner → a ∈ Y.inner) ∧ δ (Y.x l / Y.x b) / (Y.x a / Y.x b) ∈ chart k Y.x b

variable {Y b}

/-- Let the valuation ring `V` be a local ring of the chart `b`, and let `b` be inner if `V ∉ Δ`.
Let the derivation `δ` be tangent to `Δ` at `V` (`IsTangentAt`): `δ u / u` lies in `V` for all
units `u` of `V`, and for all `u` if `V ∈ Δ`. It becomes a logarithmic field on the chart after
multiplication by a regular function that is a unit of `V`. -/
theorem exists_isLogField_smul {V : ValuationSubring K} {δ : Derivation k K K}
    (hV : (localAt (chart k Y.x b) V : Set K) = V) (off : V ∉ Δ → b ∈ Y.inner)
    (tangent : IsTangentAt Δ V δ) :
    ∃ s : chart k Y.x b, V.valuation s = 1 ∧ Y.IsLogField b (s • δ) := by
  -- Over `V` the derivative of `y l` is a multiple of `y l` if `V ∈ Δ`, and of `y b = 1` if not.
  let y (l) := Y.x l / Y.x b
  have multiple (l) : ∃ a, (l ∈ Y.inner → a ∈ Y.inner) ∧ δ (y l) / y a ∈ V := by
    by_cases mem : V ∈ Δ
    · exact ⟨l, id, tangent.logDeriv_mem _ mem⟩
    · have regular : δ (y l) ∈ V :=
        tangent.apply_mem (hV.le (le_localAt _ V (div_mem_chart Y.x l b)))
      exact ⟨b, fun _ ↦ off mem, by simpa [y, Y.x_ne] using regular⟩
  choose a inner mem using multiple
  -- Let `s` be a common denominator of the factors `δ (y l) / y (a l)`.
  obtain ⟨s, hs, unit, clears⟩ :=
    exists_forall_mul_mem (finite_range _) ((range_subset_iff.2 mem).trans hV.ge)
  exact ⟨⟨s, hs⟩, unit, fun l ↦ ⟨a l, inner l, by
    simpa only [← mul_div_assoc] using! clears _ ⟨l, rfl⟩⟩⟩

/-- For large `e` the field `x_b ^ e δ`, for `δ` logarithmic on the chart `b`, lifts to the cone:
`x_b ^ (e + 1) δ (x_l / x_b)` is the value at `x` of a form of degree `e + 1`, which lies in the
ideal of the inner coordinates if `l` is inner. -/
theorem IsLogField.eventually_exists_component {δ} (hδ : Y.IsLogField b δ) (l) : ∀ᶠ e in atTop,
    ∃ F : MvPolynomial _ k, F.IsHomogeneous (e + 1) ∧
      (l ∈ Y.inner → F ∈ Ideal.span (X '' Y.inner)) ∧
      aeval Y.x F = Y.x b ^ (e + 1) * δ (Y.x l / Y.x b) := by
  obtain ⟨a, inner, mem⟩ := hδ l
  filter_upwards [eventually_exists_isHomogeneous (Y.x_ne b) mem] with e ⟨Q, hQ, value⟩
  refine ⟨Q * X a, hQ.mul (isHomogeneous_X ..), fun hl ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, inner hl, rfl⟩), ?_⟩
  rw [map_mul, aeval_X, value]
  field [Y.x_ne]

/-- **Logarithmic fields lift to a cone.** Let `η c` be finitely many derivations, each a
logarithmic field on a chart `b c`. In characteristic zero the model underlies a
`LogVectorFieldModel` whose derivations include the `x_b ^ e η c`, where `e` is its degree. On `ℙ¹`
the field `ξ ∂/∂ξ` at `∞` gives `ξ² ∂/∂ξ` if `e = 1`. -/
theorem exists_logVectorFieldModel_of_isLogField [CharZero k] {I : Type} [Fintype I] {b : I → Y.ι}
    {η : I → Derivation k K K} (hη : ∀ c, Y.IsLogField (b c) (η c)) : ∃ C : LogVectorFieldModel M,
      C.toProjectiveModel = Y ∧ ∀ c, ∃ p, C.derivation p = Y.x (b c) ^ C.e • η c := by
  -- Take the partial derivatives and the given fields. The field `δ p` is logarithmic on the
  -- chart `β p`.
  classical
  let β : Fin n ⊕ I → Y.ι := Sum.elim 0 b
  let δ : Fin n ⊕ I → Derivation k K K := Sum.elim (partials k ξ) η
  have regular (j l) : partials k ξ j (Y.x l) ∈ M.ring :=
    mem_of_eq_of_mem (M.coe_partials j (Y.coord l)).symm (Subtype.prop _)
  have partial_mem (j) : Y.IsLogField 0 (partials k ξ j) := fun l ↦
    ⟨0, fun _ ↦ Y.zero_mem, by simpa [Y.x_zero, ← Y.ring_eq] using regular j l⟩
  have logarithmic : ∀ p, Y.IsLogField (β p) (δ p) := Sum.rec partial_mem hη
  -- One degree `e` serves for all lifts `F`.
  obtain ⟨e, e_pos, lifts⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun p ↦
    eventually_all.2 (logarithmic p).eventually_exists_component).exists
  choose F hF tangent
    (value : ∀ p l, aeval Y.x (F p l) = Y.x (β p) ^ (e + 1) * δ p (Y.x l / Y.x (β p))) using lifts
  let C : LogVectorFieldModel M :=
    { Y with
      I, e, e_pos
      derivation p := Y.x (β p) ^ e • δ p
      vectorField p := mkDerivation k (F p)
      derivation_inl := by simp [β, δ, Y.x_zero]
      isHomogeneous_vectorField := by simpa using hF
      vectorField_mem p _ :=
        Derivation.apply_mem_of_mem_span _ Ideal.subset_span (by simpa using tangent p)
      aeval_vectorField p l := by
        -- Apply the quotient rule to `x l / x (β p)` and `1 / x (β p)`.
        simp only [mkDerivation_X, value, Derivation.leibniz_div, Y.x_zero, smul_apply,
          smul_eq_mul, Derivation.map_one_eq_zero]
        field [Y.x_ne] }
  exact ⟨C, rfl, fun c ↦ ⟨.inr c, rfl⟩⟩

variable (Y Δ) in
/-- **Existence of models with logarithmic vector fields.** Let `η c` be finitely many derivations
and `Δ` a set of valuation rings. In characteristic zero each projective model underlies a
`LogVectorFieldModel` with the following property. Let the valuation ring `V` be a local ring of a
chart `b`, one off the boundary (an inner one) if `V ∉ Δ`, and let `η c` be tangent to `Δ` at `V`.
Then `x_b ^ e η c` is, up to a unit of `V`, among the derivations of the cone, where `e` is their
degree. -/
theorem exists_logVectorFieldModel [CharZero k] {I : Type} [Fintype I] (η : I → Derivation k K K) :
    ∃ C : LogVectorFieldModel M, C.toProjectiveModel = Y ∧
      ∀ b V, (localAt (chart k Y.x b) V : Set K) = V → (V ∉ Δ → b ∈ Y.inner) →
        ∀ c, IsTangentAt Δ V (η c) →
          ∃ p s, V.valuation s = 1 ∧ C.derivation p = Y.x b ^ C.e • s • η c := by
  -- The ring of a chart `b` is noetherian. Among the factors that make a field `η c` logarithmic
  -- there, finitely many generate the same ideal as all. Lift these multiples of the fields.
  have noetherian (b) : IsNoetherianRing (chart k Y.x b) :=
    Algebra.EssFiniteType.isNoetherianRing k (Algebra.adjoin ..)
  let S (b c) := {t : chart k Y.x b | Y.IsLogField b (t.1 • η c)}
  choose T hT generates using fun b c ↦ (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (Ideal.span (S b c)).fg_of_isNoetherianRing
  obtain ⟨C, rfl, lifts⟩ :=
    exists_logVectorFieldModel_of_isLogField fun t : Σ p : Y.ι × I, T p.1 p.2 ↦ hT _ _ t.2.prop
  refine ⟨C, rfl, fun b V hV off c tangent ↦ ?_⟩
  -- Some factor `s` is not in the centre of `V`, hence also some generator `t`.
  have le : (chart k C.x b : Set K) ⊆ V := fun _ mem ↦ hV.le (le_localAt _ V mem)
  obtain ⟨s, unit, hs : s ∈ S b c⟩ := exists_isLogField_smul hV off tangent
  have mem : s ∈ Ideal.span (T b c) := (generates b c).le (Ideal.subset_span hs)
  obtain ⟨t, ht, outside⟩ : ∃ t ∈ T b c, t ∉ centre _ V le := by
    by_contra! inside
    exact (notMem_centre le).2 unit (Ideal.span_le.2 inside mem)
  obtain ⟨p, eq⟩ := lifts ⟨(b, c), t, ht⟩
  exact ⟨p, t, (notMem_centre le).1 outside, eq⟩

end ProjectiveModel

/-! ### Cones that test logarithmic forms -/

variable (M) in
/-- **A projective closure of an étale model.** Let `T` be a finite set of regular functions on the
étale model `M`. There is a projective model with the affine chart `M` such that each valuation ring
`V` over `k` contains a chart that contains `T ∩ V`; this places on the model the divisors at which
poles are tested. The inner charts, which cover the complement of the boundary, are those with a
given property `P` that the chart `M` has. -/
theorem exists_projectiveModel {T : Set K} [Finite T] (regular : T ⊆ M.ring) {P : Set K → Prop}
    (hP : P M.ring) : ∃ Y : ProjectiveModel M, Y.inner = {b | P (chart k Y.x b)} ∧
      ∀ V : ValuationSubring K, V.IsOver k →
        ∃ b, (chart k Y.x b : Set K) ⊆ V ∧ T ∩ V ⊆ chart k Y.x b := by
  -- Take generators `W` of the ring of `M` that include `T` and `ξ`.
  classical
  obtain ⟨G, generates : Algebra.adjoin k (G : Set K) = M.ring⟩ : M.ring.FG :=
    (Subalgebra.fg_iff_finiteType _).2 inferInstance
  let W := T ∪ range ξ ∪ G
  have ring_eq : chart k (graphCoordinates W) ∅ = M.ring := by
    rw [chart_graphCoordinates_empty, Algebra.adjoin_union, generates, sup_eq_right]
    exact Algebra.adjoin_le (union_subset regular (range_subset_iff.2 M.coord_mem))
  -- The model is the closure of the graph of `W` in a product of projective lines.
  have := (W \ {0}).toFinite.fintype
  let index (j) : Finset ↥(W \ {0}) := {⟨ξ j, by simp [W], M.isTranscendenceBasis.1.ne_zero j⟩}
  let Y : ProjectiveModel M :=
    { ι := Finset ↥(W \ {0})
      zero := ⟨∅⟩
      x := graphCoordinates W
      coordIndex := index
      inner := {b | P (chart k (graphCoordinates W) b)}
      x_zero := rfl
      x_coordIndex := by simp [graphCoordinates, index]
      x_ne _ := graphCoordinates_ne_zero
      zero_mem := by rwa [← ring_eq] at hP
      ring_eq := ring_eq.symm }
  refine ⟨Y, rfl, fun V hV ↦ ?_⟩
  -- Some chart lies between `W ∩ V` and `V`.
  obtain ⟨b, le, subset_chart⟩ := exists_chart_graphCoordinates_subset (T := W) hV
  exact ⟨b, le, fun t ht ↦ subset_chart ⟨.inl (.inl ht.1), ht.2⟩⟩

/-- **Logarithmic poles can be checked on one model.** Let `k` be embedded in `ℂ`. Let `x ≠ 0` be
homogeneous coordinates of the given variety, and `ξ` a transcendence basis of `K`. Let `Δ` be the
set of valuation rings centred on the common zero set `Z` of forms `B j` of degrees `e j` (unrelated
to the degree `C.e` of the fields), not all zero at `x` (`commonZeroValuations`; homogeneity is not
needed). There is a projective model with logarithmic vector fields (`LogVectorFieldModel`) such
that:
1. the functions of a given finite set `A` are regular on its chart `0`, an étale model `M` over
   `ξ`-space;
2. its inner charts, which cover the complement of its boundary, miss `Z`: on each, for some `j`
   with `B j (x) ≠ 0`, all `x l ^ e j / B j (x)` are regular;
3. for each `m` and each section `f` of `m` times its logarithmic canonical class (`logCanonical`),
   the form `f (dξ₁ ∧ ⋯ ∧ dξₙ) ^ m` has at most logarithmic poles along `Δ` at all prime divisors
   of `K` (`pluriforms`); the converse inclusion is not claimed. -/
theorem exists_logVectorFieldModel_sections_le_pluriforms [Algebra k ℂ] [Algebra.EssFiniteType k K]
    {ι ρ : Type} [Finite ι] [Finite ρ] {x : ι → K} (x_ne : x ≠ 0) {B : ρ → MvPolynomial ι k}
    (B_ne : ∃ j, aeval x (B j) ≠ 0) (e : ρ → ℕ) (hξ : IsTranscendenceBasis k ξ) (A : Set K)
    [Finite A] : ∃ (M : EtaleModel k ξ) (C : LogVectorFieldModel M), A ⊆ M.ring ∧
      (∀ b ∈ C.inner, ∃ j, aeval x (B j) ≠ 0 ∧ ∀ l, x l ^ e j / aeval x (B j) ∈ chart k C.x b) ∧
      ∀ m : ℕ, (m • C.logCanonical).sections ≤ pluriforms k ξ m (commonZeroValuations x B e) := by
  -- Finitely many families of fields test the poles at all valuations. Take a model on which the
  -- divisors of the tests appear and the boundary is closed.
  classical
  set Δ := commonZeroValuations x B e
  -- Say that a set of functions misses `Z` if it holds all `x l ^ e j / B j (x)` for some `j`. The
  -- valuation rings that miss `Z` are those off `Δ`, and their members in a finite set `U` show it.
  let Misses (R : Set K) := ∃ j, aeval x (B j) ≠ 0 ∧ ∀ l, x l ^ e j / aeval x (B j) ∈ R
  have mono {R R'} (le : R ⊆ R') : Misses R → Misses R' :=
    fun ⟨j, ne, mem⟩ ↦ ⟨j, ne, fun l ↦ le (mem l)⟩
  have poles {R} (misses : Misses R) : HasPolesAlong R Δ := fun V le ↦
    (notMem_commonZeroValuations_iff x_ne).2 (mono le misses)
  let U := A ∪ image2 (fun l j ↦ x l ^ e j / aeval x (B j)) univ univ
  have far {O : ValuationSubring K} (off : O ∉ Δ) : Misses (U ∩ O) := by
    simpa [U, Misses] using (notMem_commonZeroValuations_iff x_ne).1 off
  have hU : Misses U := by simpa [U, Misses] using B_ne
  -- The tuples `u` in a finite set `T` test forms at all valuation rings. Let
  -- `η (u, i) = u i ∂/∂u i`.
  obtain ⟨T, atlas⟩ := hξ.exists_finite_forall_div_logJacobian_pow_mem U.toFinite (poles hU)
  let η (c : (Fin n → T) × Fin n) := logPartials k (c.1 · : Fin n → K) c.2
  -- Take an étale model `M` on which `U ∪ T` is regular, its projective closure `Y`, whose inner
  -- charts are those that miss `Z`, and on it fields that include multiples of the `η c`.
  obtain ⟨M, regular : U ∪ T ⊆ M.ring⟩ := EtaleModel.exists_of_isTranscendenceBasis hξ (U ∪ T)
  obtain ⟨Y, inner : Y.inner = {b | Misses (chart k Y.x b)}, exists_chart⟩ :=
    exists_projectiveModel M regular (mono (subset_union_left.trans regular) hU)
  obtain ⟨C, rfl, includes⟩ := Y.exists_logVectorFieldModel Δ η
  refine ⟨M, C, fun _ ha ↦ regular (.inl (.inl ha)), inner.le, fun m f hf O hO ↦ ?_⟩
  -- The atlas gives a tuple `u` for `O`. It is enough that `f (dξ) ^ m` is an `O`-multiple of
  -- `(dlog u) ^ m`, as the `u i` are units of `O` if `O ∉ Δ`.
  obtain ⟨u, test : IsLogFormTest k U Δ O ξ T u⟩ := atlas O hO.isOver
  have units (off : O ∉ Δ) (i) : O.valuation (u i) = 1 := test.valuation_eq_one (poles (far off)) i
  suffices multiple : f / logJacobian (partials k ξ) u ^ m ∈ O from
    IsLogFormAt.mem_formsAt ⟨u, test.logJacobian_ne_zero, multiple, units⟩ hξ
  -- By the atlas, test the form on the fields `u ∂/∂u` at each prime divisor `V` where they are
  -- tangent to `Δ` and that is a local ring of `k[T ∩ V]`.
  refine test.div_pow_mem m f fun V hV inside tangent ↦ ?_
  show f * jacobian (logPartials k u) ξ ^ m ∈ V
  -- Then `V` is a local ring of a chart, and there the cone includes these fields up to units.
  obtain ⟨b, le, holds : (U ∪ T) ∩ V ⊆ chart k C.x b⟩ := exists_chart V hV.isOver
  rw [union_inter_distrib_right, union_subset_iff] at holds
  have off (outside : V ∉ Δ) : b ∈ C.inner := inner.ge (mono holds.1 (far outside))
  have between : Algebra.adjoin k (T ∩ V) ≤ chart k C.x b := Algebra.adjoin_le holds.2
  have local_eq : (localAt (chart k C.x b) V : Set K) = V :=
    (dominates_localAt le).subset.antisymm (inside.trans (localAt_mono between V))
  have lifts (i) :
      ∃ p s, V.valuation s = 1 ∧ C.derivation p = C.x b ^ C.e • s • logPartials k u i :=
    includes b V local_eq off (fun j ↦ ⟨u j, test.mem j⟩, i) (tangent i)
  exact C.mul_jacobian_pow_mem hf le lifts

end Hyperbolic
