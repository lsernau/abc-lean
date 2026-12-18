import Lib.Abelian.Torus.Hom
import Lib.Complex.Holomorphic.Extension
import Lib.Complex.Holomorphic.Osgood
import Lib.Derivation.Jacobian
import Lib.Field.Automorphism.Complex
import Lib.Abelian.Form.TopDegree
import Lib.WittJet.Weight

/-!
# Sections of line bundles on a complex torus

This file describes holomorphic sections of line bundles on a complex torus as functions on its
universal cover. The torus is `ℝ^κ / ℤ^κ`, the real matrix `j` is multiplication by `i`, and the
integer matrix `E`, called the type, stands for the Chern class. A section of type `E` is a
continuous function `f` whose twisted translates `p ↦ exp(πi E(y, p)) f(p + y)` are, on each complex
line `ℂ w`, entire functions of one variable `z` times the factor `exp(πi E(j w, w) z Im z)`
(`IsHolomorphicSection`), whose modulus is `exp(-π E(j w, w) (Im z)²)` (compare `norm_onLine`). A
section is a theta function if the twisted translations by periods `y ∈ ℤ^κ`
multiply it by given constants of absolute value one, by default by `1` (`thetaFunctions`). As no
complex coordinates enter, types plainly add under products and pull back along homomorphisms of
tori. An entire function of complex coordinates times `exp(B(x, x))` is a section of type `E` if the
real bilinear form `B` is complex linear in its second variable and `B(x, y) - B(y, x) = πi E(x, y)`
(`LinearEquiv.isHolomorphicSection`). The other files of `Lib.Theta.LineBundle` build on these
definitions.

Reference: Mumford, Abelian Varieties, 1970, ch. I; Birkenhake, Lange, Complex Abelian Varieties,
2004, Thm 2.2.3 (Appell–Humbert).
-/

open Matrix Complex
open scoped ComplexConjugate Real

noncomputable section

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}

/-! ### Entire functions of one variable -/

open Filter Topology in
/-- **Identity theorem**: an entire function that vanishes on the real axis is zero. -/
theorem Complex.eq_zero_of_forall_ofReal {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (zero : ∀ t : ℝ, F t = 0) : F = 0 := by
  have tendsto : Tendsto ofReal (𝓝[≠] 0) (𝓝[≠] 0) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => ofReal_ne_zero.2 ht
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hF.analyticAt z) analyticOnNhd_const
    (tendsto.frequently (.of_forall zero))

open MeasureTheory Metric in
/-- The integral of a continuous family of entire functions over a compact set is entire. -/
theorem Complex.differentiable_setIntegral {ι : Type} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) {F : (ι → ℝ) → ℂ → ℂ} (hF : Continuous F.uncurry)
    (entire : ∀ t, Differentiable ℂ (F t)) : Differentiable ℂ fun z => ∫ t in K, F t z := by
  -- The family is bounded near each point `c`, so we may differentiate under the integral sign.
  intro c
  obtain ⟨C, bound⟩ := (hK.prod (isCompact_closedBall c 1)).exists_bound_of_continuousOn
    hF.continuousOn
  have dominated : ∀ᵐ t ∂volume.restrict K, ∀ z ∈ closedBall c 1, ‖F t z‖ ≤ C :=
    ae_restrict_of_forall_mem hK.measurableSet fun t ht z hz => bound (t, z) ⟨ht, hz⟩
  exact (hasDerivAt_integral_of_norm_le entire
    (fun z => Continuous.aestronglyMeasurable (by fun_prop)) (integrableOn_const hK.measure_ne_top)
    (closedBall_mem_nhds c one_pos) dominated).2.differentiableAt

/-! ### Sections -/

namespace Heisenberg

/-- The twisted translation `T_y f (p) = exp(πi E(y, p)) f(p + y)`. These operators give the action
of the Heisenberg group of `E` on functions. -/
def twistedTranslation (E : Matrix κ κ ℤ) (y : κ → ℝ) : Module.End ℂ ((κ → ℝ) → ℂ) where
  toFun f p := exp (π * I * bilinForm E y p) * f (p + y)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

/-- The function `f` read on the complex line `ℂ w`, with the Gaussian factor of type `E` divided
out: `z ↦ exp(-πi E(j w, w) z Im z) f(z w)`, where `z w` means `(Re z) w + (Im z) j w`. For real `z`
this is `f(z w)`. -/
def onLine (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (w : κ → ℝ) (f : (κ → ℝ) → ℂ) (z : ℂ) : ℂ :=
  exp (-(π * I * bilinForm E (j *ᵥ w) w * z * z.im)) * f (z.re • w + z.im • j *ᵥ w)

/-- The function `f` on the universal cover is a holomorphic section of type `E`. The model, for `E`
the imaginary part of a Hermitian form `H`, is an entire function times the Gaussian
`exp(-π H(z, z) / 2)`. In this unitary normalisation `‖f x‖` is the Hermitian norm of the
section. -/
@[mk_iff] structure IsHolomorphicSection (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (f : (κ → ℝ) → ℂ) :
    Prop where
  continuous : Continuous f
  /-- On each complex line through the origin, each twisted translate of `f` is an entire function
  times the Gaussian factor that `onLine` divides out. -/
  entire (y w) : Differentiable ℂ (onLine j E w (twistedTranslation E y f))

variable {E E' : Matrix κ κ ℤ} {f g : (κ → ℝ) → ℂ}

theorem twistedTranslation_apply (y p : κ → ℝ) :
    twistedTranslation E y f p = exp (π * I * bilinForm E y p) * f (p + y) := rfl

theorem norm_twistedTranslation (y p : κ → ℝ) : ‖twistedTranslation E y f p‖ = ‖f (p + y)‖ := by
  simp [twistedTranslation_apply, norm_exp]

@[simp] theorem twistedTranslation_zero : twistedTranslation E 0 f = f := by
  simp [funext_iff, twistedTranslation_apply]

@[simp] theorem twistedTranslation_apply_eq_zero_iff {y p} :
    twistedTranslation E y f p = 0 ↔ f (y + p) = 0 := by
  simp [twistedTranslation_apply, add_comm]

@[simp] theorem twistedTranslation_eq_zero_iff {y} : twistedTranslation E y f = 0 ↔ f = 0 := by
  simp [funext_iff, (add_left_surjective y).forall (p := (f · = 0))]

theorem twistedTranslation_mul (y : κ → ℝ) : twistedTranslation (E + E') y (f * g) =
    twistedTranslation E y f * twistedTranslation E' y g := by
  ext p
  simp [twistedTranslation_apply, mul_add, exp_add, field]

/-- Twisted translation commutes with pull-back along an integer matrix `φ`, which replaces the type
`E` by `φᵀ E φ`. -/
theorem twistedTranslation_comp (φ : Matrix κ κ' ℤ) (y : κ' → ℝ) :
    twistedTranslation (φᵀ * E * φ) y (fun x => f (φ.map (↑) *ᵥ x)) =
      fun x => twistedTranslation E (φ.map (↑) *ᵥ y) f (φ.map (↑) *ᵥ x) := by
  ext p
  simp only [twistedTranslation_apply, bilinForm_transpose_mul_mul, mulVec_add]

/-- The law of the Heisenberg group: `T_y T_w = exp(πi E(w, y)) T_{y + w}`. -/
theorem twistedTranslation_twistedTranslation (y w : κ → ℝ) :
    twistedTranslation E y (twistedTranslation E w f) =
      exp (π * I * bilinForm E w y) • twistedTranslation E (y + w) f := by
  ext p
  simp [twistedTranslation_apply, mul_add, exp_add, add_assoc, field]

/-- For an alternating `E`, the inverse of `T_y` is `T_{-y}`. -/
theorem twistedTranslation_neg_twistedTranslation (skew : Eᵀ = -E) (y : κ → ℝ) :
    twistedTranslation E (-y) (twistedTranslation E y f) = f := by
  have alternating : bilinForm E y y = 0 := self_eq_neg.1 (bilinForm_swap skew y y)
  simp [twistedTranslation_twistedTranslation, alternating]

/-- For an alternating `E`, twisted translations commute up to a phase:
`T_y T_w = exp(2πi E(w, y)) T_w T_y`. -/
theorem twistedTranslation_comm (skew : Eᵀ = -E) (y w : κ → ℝ) :
    twistedTranslation E y (twistedTranslation E w f) =
      exp (bilinForm E w y * (2 * π * I)) • twistedTranslation E w (twistedTranslation E y f) := by
  rw [twistedTranslation_twistedTranslation, twistedTranslation_twistedTranslation, smul_smul,
    ← exp_add, bilinForm_swap skew y w, add_comm y]
  push_cast
  ring_nf

/-- For an alternating `E`, the point and the translation may be exchanged up to a phase:
`T_x f (w) = exp(2πi E(x, w)) T_w f (x)`. -/
theorem twistedTranslation_swap (skew : Eᵀ = -E) (x w : κ → ℝ) : twistedTranslation E x f w =
    exp (bilinForm E x w * (2 * π * I)) * twistedTranslation E w f x := by
  simpa [twistedTranslation_apply] using! congrFun (twistedTranslation_comm (f := f) skew w x) 0

theorem onLine_mul (w : κ → ℝ) :
    onLine j (E + E') w (f * g) = onLine j E w f * onLine j E' w g := by
  ext z
  simp [onLine, mul_add, add_mul, exp_add, field]

theorem onLine_ofReal (w : κ → ℝ) (t : ℝ) : onLine j E w f t = f (t • w) := by
  simp [onLine]

/-- On the line the modulus of `f` is multiplied by the Gaussian `exp(π (Im z)² E(j w, w))`. -/
theorem norm_onLine (w : κ → ℝ) (z : ℂ) : ‖onLine j E w f z‖ =
    ‖f (z.re • w + z.im • j *ᵥ w)‖ * Real.exp (π * z.im ^ 2 * bilinForm E (j *ᵥ w) w) := by
  simp [onLine, norm_exp]
  ring_nf

@[simp] theorem onLine_eq_zero_iff {w : κ → ℝ} {z} :
    onLine j E w f z = 0 ↔ f (z.re • w + z.im • j *ᵥ w) = 0 := by
  simp [onLine]

namespace IsHolomorphicSection

open MeasureTheory in
/-- The integral of a continuous family of sections over a compact set is a section. -/
theorem setIntegral {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    {f : (ι → ℝ) → (κ → ℝ) → ℂ} (joint : Continuous f.uncurry)
    (hf : ∀ t, IsHolomorphicSection j E (f t)) :
    IsHolomorphicSection j E fun x => ∫ t in K, f t x where
  continuous := continuous_parametric_integral_of_continuous (by fun_prop) hK
  entire y w := by
    have continuous :
        Continuous (fun t => onLine j E w (twistedTranslation E y (f t))).uncurry := by
      simp only [Function.uncurry_def, onLine, twistedTranslation_apply, bilinForm_apply]
      fun_prop
    simpa only [onLine, twistedTranslation_apply, integral_const_mul] using!
      differentiable_setIntegral hK continuous fun t => (hf t).entire y w

variable (hf : IsHolomorphicSection j E f)
include hf

theorem add (hg : IsHolomorphicSection j E g) : IsHolomorphicSection j E (f + g) :=
  ⟨hf.continuous.add hg.continuous, fun y w => by
    simpa [onLine.eq_unfold, mul_add] using (hf.entire y w).fun_add (hg.entire y w)⟩

theorem smul (c : ℂ) : IsHolomorphicSection j E (c • f) :=
  ⟨hf.continuous.const_smul c, fun y w => by
    simpa [onLine.eq_unfold, mul_left_comm c] using (hf.entire y w).const_mul c⟩

/-- A twisted translate of a section is a section of the same type. -/
theorem twistedTranslation (x : κ → ℝ) : IsHolomorphicSection j E (twistedTranslation E x f) where
  continuous := by
    have := hf.continuous
    have := (bilinForm E x).continuous_of_finiteDimensional
    exact Continuous.mul (by fun_prop) (by fun_prop)
  entire y w := by
    -- Up to a constant phase, `T_y (T_x f)` is `T_{y + x} f`.
    simpa only [onLine.eq_unfold, twistedTranslation_twistedTranslation, map_smul]
      using (hf.smul _).entire (y + x) w

/-- A section that vanishes on a real line `y + ℝ w` vanishes at `y + j w`. -/
theorem apply_add_mulVec_eq_zero {y w : κ → ℝ} (zero : ∀ t : ℝ, f (y + t • w) = 0) :
    f (y + j *ᵥ w) = 0 := by
  simpa using congrFun (eq_zero_of_forall_ofReal (hf.entire y w) (by simp [zero])) I

end IsHolomorphicSection

/-- Let `p` identify `ℝ^κ` with `ℂ^ι`, and let `B`, complex linear in its second variable, satisfy
`B(x, p y) - B(y, p x) = πi E(x, y)`. For an entire function `F` the function
`exp(B(x, p x)) F(p x)` is a section of type `E`. -/
theorem _root_.LinearEquiv.isHolomorphicSection {ι : Type} [Fintype ι] [DecidableEq κ]
    (p : (κ → ℝ) ≃ₗ[ℝ] (ι → ℂ)) {B : (κ → ℝ) →ₗ[ℝ] (ι → ℂ) →L[ℂ] ℂ}
    (alternating : ∀ x y, π * I * bilinForm E x y = B x (p y) - B y (p x)) {F : (ι → ℂ) → ℂ}
    (entire : Differentiable ℂ F) :
    IsHolomorphicSection p.complexStructure E fun x => exp (B x (p x)) * F (p x) where
  continuous := by
    have : Continuous p := p.toLinearMap.continuous_of_finiteDimensional
    have := B.continuous_of_finiteDimensional
    have := entire.continuous
    fun_prop
  entire y w := by
    -- On the line the exponents add up to a polynomial of degree two in `z`.
    set v := p.complexStructure *ᵥ w with hv
    have point (z : ℂ) : p (z.re • w + z.im • v) = z • p w := by
      simp [v, p.apply_complexStructure_mulVec, ← coe_smul, smul_smul, ← add_smul]
    have form : π * I * bilinForm E v w = B v (p w) - I * B w (p w) := by
      simp [v, alternating, p.apply_complexStructure_mulVec]
    have quadratic (z : ℂ) : -(π * I * bilinForm E v w * z * z.im) +
        B (z.re • w + z.im • v) (z • p w) = B w (p w) * z ^ 2 := by
      simp [form]
      grind [re_add_im z]
    have value (z) : onLine p.complexStructure E w
        (twistedTranslation E y fun x => exp (B x (p x)) * F (p x)) z =
        exp (B w (p w) * z ^ 2 + 2 * B y (z • p w) + B y (p y)) * F (z • p w + p y) := by
      simp only [onLine, twistedTranslation_apply, alternating y, map_add _ _ y, map_add (B _),
        ← hv, point, ← quadratic, ← mul_assoc, ← exp_add, _root_.add_apply]
      ring_nf
    rw [funext value]
    fun_prop

/-! ### Theta functions -/

/-- The theta functions of type `E` and semicharacter `χ`: the holomorphic sections of type `E` that
the twisted translation by every period `l ∈ ℤ^κ` multiplies by `χ l`. They are the sections of the
line bundle `L(E, χ)` with Chern class `E`, in the unitary normalisation. By default `χ = 1`, which
is a semicharacter when `E` has even entries. -/
def thetaFunctions (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (χ : (κ → ℤ) → Circle := 1) :
    Submodule ℂ ((κ → ℝ) → ℂ) where
  carrier := {f | IsHolomorphicSection j E f ∧
    ∀ l : κ → ℤ, twistedTranslation E ((↑) ∘ l) f = (χ l : ℂ) • f}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun l => by rw [map_add, hf.2, hg.2, smul_add]⟩
  zero_mem' := by simp [isHolomorphicSection_iff, onLine.eq_unfold, continuous_zero]
  smul_mem' c f hf := ⟨hf.1.smul c, fun l => by rw [map_smul, hf.2, smul_comm]⟩

/-- The twisted translations by periods fix the theta functions with trivial semicharacter. -/
theorem twistedTranslation_eq_self (hf : f ∈ thetaFunctions j E) (l : κ → ℤ) :
    twistedTranslation E ((↑) ∘ l) f = f :=
  (hf.2 l).trans (one_smul ..)

/-- The twisted translation by `u` maps the sections of `L(E, χ)` to those of `L(E, χ')`, where
`χ' l = exp(πi (E(u, l) - E(l, u))) χ l`. -/
theorem twistedTranslation_mem {χ} (hf : f ∈ thetaFunctions j E χ) (u) :
    twistedTranslation E u f ∈ thetaFunctions j E fun l =>
      Circle.exp ((bilinForm E u ((↑) ∘ l) - bilinForm E ((↑) ∘ l) u) * π) * χ l := by
  -- Both `T_l T_u f` and `T_u T_l f = χ l T_u f` are multiples of `T_{u + l} f`.
  refine ⟨hf.1.twistedTranslation u, fun l => ?_⟩
  rw [Circle.coe_mul, mul_smul, ← map_smul _ (χ l : ℂ), ← hf.2]
  simp only [twistedTranslation_twistedTranslation, smul_smul, Circle.coe_exp, ← exp_add,
    add_comm u]
  push_cast
  ring_nf

/-- A product of sections of `L(E, χ)` and `L(E', χ')` is a section of `L(E + E', χ χ')`. -/
theorem mul_mem_thetaFunctions {χ χ'} (hf : f ∈ thetaFunctions j E χ)
    (hg : g ∈ thetaFunctions j E' χ') : f * g ∈ thetaFunctions j (E + E') (χ * χ') :=
  ⟨⟨hf.1.continuous.mul hg.1.continuous,
      fun y w => by
        simpa only [twistedTranslation_mul, onLine_mul] using
          (hf.1.entire y w).mul (hg.1.entire y w)⟩,
    fun l => by simp [twistedTranslation_mul, hf.2, hg.2, smul_smul, mul_comm]⟩

/-- A product of theta functions is a theta function, and the types add. -/
instance : SetLike.GradedMonoid (thetaFunctions j) where
  one_mem := by
    simp [thetaFunctions, isHolomorphicSection_iff, onLine.eq_unfold, funext_iff,
      twistedTranslation_apply, continuous_one]
  mul_mem _ _ _ _ hf hg := by simpa using mul_mem_thetaFunctions hf hg

/-- The sections of the powers of a line bundle form a graded ring. -/
instance gradedMonoid_pow (χ) :
    SetLike.GradedMonoid fun n : ℕ => thetaFunctions j (n • E) (χ ^ n) where
  one_mem := by simpa using SetLike.one_mem_graded (thetaFunctions j)
  mul_mem _ _ _ _ := by simpa only [add_smul, pow_add] using mul_mem_thetaFunctions

open MvPolynomial in
/-- A homogeneous polynomial of degree `k` in sections of `L(E, χ)` is a section of
`L(k E, χ ^ k)`. -/
theorem eval_mem_thetaFunctions {σ : Type} {g : (κ → ℝ) → σ → ℂ} {F : MvPolynomial σ ℂ} {k χ}
    (hg : ∀ i, (g · i) ∈ thetaFunctions j E χ) (hF : F.IsHomogeneous k) :
    (fun x => eval (g x) F) ∈ thetaFunctions j (k • E) (χ ^ k) := by
  convert hF.aeval_mem (fun n : ℕ => thetaFunctions j (n • E) (χ ^ n)) (by simpa using hg)
  simp [aeval_pi_apply]

/-- The pull-back of a section of `L(E, χ)` along a homomorphism `φ` of complex tori is a section
of `L(φᵀ E φ, χ ∘ φ)`. -/
theorem comp_mem_thetaFunctions {φ : Matrix κ κ' ℤ} {χ} (hφ : IsComplexTorusHom j' j φ)
    (hf : f ∈ thetaFunctions j E χ) :
    (fun x => f (φ.map (↑) *ᵥ x)) ∈ thetaFunctions j' (φᵀ * E * φ) (χ ∘ φ.mulVec) := by
  refine ⟨⟨hf.1.continuous.comp (by fun_prop), fun y w => ?_⟩, fun l => ?_⟩
  · -- The line `y + ℂ w` is mapped to the line `φ y + ℂ φ w`.
    have map_j : φ.map (↑) *ᵥ j' *ᵥ w = j *ᵥ φ.map (↑) *ᵥ w := by simp [Eq.symm hφ]
    simpa only [onLine.eq_unfold, twistedTranslation_comp, bilinForm_transpose_mul_mul, mulVec_add,
      mulVec_smul, map_j] using hf.1.entire (φ.map (↑) *ᵥ y) (φ.map (↑) *ᵥ w)
  · simp [twistedTranslation_comp, ← intCast_comp_mulVec, hf.2, Pi.smul_def]

/-- The pull-back along `φ` of a theta function of type `n E` has the type `n φᵀ E φ`. -/
theorem comp_mem_thetaFunctions_nsmul {φ : Matrix κ κ' ℤ} {n : ℕ} (hφ : IsComplexTorusHom j' j φ)
    (hf : f ∈ thetaFunctions j (n • E)) :
    (fun x => f (φ.map (↑) *ᵥ x)) ∈ thetaFunctions j' (n • (φᵀ * E * φ)) := by
  simpa [-nsmul_eq_mul] using comp_mem_thetaFunctions hφ hf

/-- The product `f(x) g(x')` of sections of `L(E, 1)` and `L(E', χ)` on two tori is a section on
their product. -/
theorem mul_mem_thetaFunctions_fromBlocks {E' g χ} (hf : f ∈ thetaFunctions j E)
    (hg : g ∈ thetaFunctions j' E' χ) :
    (fun x => f (x ∘ .inl) * g (x ∘ .inr)) ∈
      thetaFunctions (fromBlocks j 0 0 j') (fromBlocks E 0 0 E') fun l => χ (l ∘ .inr) := by
  -- Pull back along the two projections.
  classical
  let p : Matrix κ (κ ⊕ κ') ℤ := fromCols 1 0
  let q : Matrix κ' (κ ⊕ κ') ℤ := fromCols 0 1
  have ⟨hp, hq⟩ : IsComplexTorusHom (fromBlocks j 0 0 j') j p ∧
      IsComplexTorusHom (fromBlocks j 0 0 j') j' q := by
    simp [p, q, IsComplexTorusHom, fromCols_map, fromCols_mul_fromBlocks]
  have type : pᵀ * E * p + qᵀ * E' * q = fromBlocks E 0 0 E' := by
    ext (_ | _) (_ | _) <;> simp [p, q, transpose_fromCols, fromRows_mul]
  have mem := mul_mem_thetaFunctions (comp_mem_thetaFunctions hp hf) (comp_mem_thetaFunctions hq hg)
  rw [type] at mem
  simpa [p, q, fromCols_map, fromCols_mulVec, Function.comp_def χ] using! mem

/-- If `f` is a section of `L(E, χ)`, then `x ↦ f(N x)` is one of `L(N² E, χ(N ·))`. -/
theorem comp_nsmul_mem_thetaFunctions {χ} (hf : f ∈ thetaFunctions j E χ) (N : ℕ) :
    (fun x => f (N • x)) ∈ thetaFunctions j (N ^ 2 • E) fun l => χ (N • l) := by
  -- Pull back along the scalar matrix `φ = N`.
  classical
  let φ : Matrix κ κ ℤ := (N : ℤ) • 1
  have type : N ^ 2 • E = φᵀ * E * φ := by simp [φ, sq, ← Nat.cast_comm N, mul_assoc]
  rw [type]
  convert comp_mem_thetaFunctions ((isComplexTorusHom_one j).smul N) hf <;>
    simp [Matrix.map_natCast, ← Nat.cast_smul_eq_nsmul ℝ]

/-- If `f` is a section of `L(E, χ)`, then its reflection `x ↦ f(-x)` is one of `L(E, χ(-·))`. -/
theorem comp_neg_mem_thetaFunctions {χ} (hf : f ∈ thetaFunctions j E χ) :
    (fun x => f (-x)) ∈ thetaFunctions j E fun l => χ (-l) := by
  classical
  simpa [Matrix.map_neg, neg_mulVec, Function.comp_def] using
    comp_mem_thetaFunctions ((isComplexTorusHom_one j).smul (-1)) hf

/-- The complex conjugate of a theta function of type `E` is one of type `-E` on the conjugate
torus. -/
theorem star_mem_thetaFunctions (hf : f ∈ thetaFunctions j E) :
    star f ∈ thetaFunctions (-j) (-E) := by
  have translate (y) : twistedTranslation (-E) y (star f) = star (twistedTranslation E y f) := by
    ext
    simp [twistedTranslation_apply, ← exp_conj]
  have reflect (w g) : onLine (-j) (-E) w (star g) = conj ∘ onLine j E w g ∘ conj := by
    ext
    simp [onLine, neg_mulVec, ← exp_conj]
  refine ⟨⟨hf.1.continuous.star, fun y w z => ?_⟩, fun l => by simp [translate, hf.2]⟩
  rw [translate, reflect]
  exact differentiableAt_conj_conj_iff.2 (hf.1.entire ..)

/-- The sum of a Riemann form and the pull-back of another along a homomorphism of complex tori is a
Riemann form. -/
theorem _root_.IsRiemannForm.add_pullback [DecidableEq κ] [DecidableEq κ'] {E' φ}
    (hE' : IsRiemannForm j' E') (hE : IsRiemannForm j E) (hφ : IsComplexTorusHom j' j φ) :
    IsRiemannForm j' (E' + φᵀ * E * φ) :=
  { hE' with
    transpose_eq := by simp [hE.transpose_eq, hE'.transpose_eq, Matrix.mul_assoc, add_comm]
    posDef := by
      rw [Matrix.map_add _ Int.cast_add, mul_add, hφ.transpose_mul_map_transpose_mul_mul]
      exact hE'.posDef.add_posSemidef (hE.posDef.posSemidef.conjTranspose_mul_mul_same _) }

end Heisenberg

end

