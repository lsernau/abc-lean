import Lib.Abelian.Torus.Frame
import Lib.Analysis.Fourier.Torus
import Lib.LinearAlgebra.BaseChange.ClosedSubgroup
import Lib.Projective.Cone.Segre
import Lib.Theta.LineBundle.Section

/-!
# Families of sections of one line bundle

This file proves the basic facts on a system of sections of one line bundle on the torus `ℝ^κ / ℤ^κ`
with complex structure `j`. The type `E` of a section is its Chern class, and periods act on
sections by twisted translation (`Heisenberg.twistedTranslation`). A period `l` multiplies all
sections of the line bundle `L(E, χ)` by a constant `χ l` of absolute value one (`thetaFunctions`).

These constants cancel in `f(w + x) g(w - x)`, which is a section of `L(2 E, 1)` (a form of the
theorem of the square, `add_mul_sub_mem_thetaFunctions`). By Liouville's theorem a theta function is
constant on each line `ℝ w` with `E(j w, w) ≤ 0`. This gives a criterion for `E` to be a Riemann
form (`isRiemannForm_of_mem_thetaFunctions`). It also shows that two systems without common zero
that define the same map to projective space differ by a constant
(`exists_eq_smul_of_proportional`), and so have the same type (`type_eq_of_proportional`). Riemann's
relations, Lefschetz's theorem and the study of Galois conjugates of abelian varieties use these
results.

Reference: Weil, Introduction à l'étude des variétés kählériennes, 1958, ch. VI; Mumford, Abelian
Varieties, 1970, ch. I.
-/

open Complex Filter Function Matrix Topology TorusFourier
open scoped Real

variable {κ α : Type} [Fintype κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {χ : (κ → ℤ) → Circle}

namespace Heisenberg

/-! ### A form of the theorem of the square -/

section

variable {f g : (κ → ℝ) → ℂ}

/-- For alternating `E`, the reflection `x ↦ f(-x)` of a section of `L(E, χ)` is one of
`L(E, χ⁻¹)`. -/
theorem comp_neg_mem_thetaFunctions_inv (skew : Eᵀ = -E) (hf : f ∈ thetaFunctions j E χ) :
    (fun x => f (-x)) ∈ thetaFunctions j E χ⁻¹ := by
  refine ⟨(comp_neg_mem_thetaFunctions hf).1, fun l => funext fun x => ?_⟩
  -- The translation by `-l` multiplies `f` by `(χ l)⁻¹`. Read this at `-x`.
  have back : (χ l : ℂ) • twistedTranslation E (-((↑) ∘ l)) f = f := by
    rw [← map_smul, ← hf.2, twistedTranslation_neg_twistedTranslation skew]
  simpa [twistedTranslation_apply, eq_inv_mul_iff_mul_eq₀, add_comm] using congrFun back (-x)

/-- A form of the theorem of the square, for opposite translates with the second factor reflected.
Let `E` be alternating. If `f` and `g` are sections of `L(E, χ)` and `L(E, χ')`, then
`x ↦ f(w + x) g(w - x)` is a section of `L(2 E, χ / χ')`, whatever `w` is. -/
theorem add_mul_sub_mem_thetaFunctions (skew : Eᵀ = -E) {χ'} (hf : f ∈ thetaFunctions j E χ)
    (hg : g ∈ thetaFunctions j E χ') (w : κ → ℝ) :
    (fun x => f (w + x) * g (w - x)) ∈ thetaFunctions j (2 • E) (χ / χ') := by
  -- It is the product of the translates by `w` at `x` and at `-x`, whose phases cancel.
  convert mul_mem_thetaFunctions (twistedTranslation_mem hf w)
    (comp_neg_mem_thetaFunctions_inv skew (twistedTranslation_mem hg w)) using 2 with x
  · exact two_smul ..
  · exact funext fun _ => ((mul_div_mul_left_eq_div ..).symm.trans (div_eq_mul_inv ..))
  · simp [twistedTranslation_apply, Complex.exp_neg, add_comm, sub_eq_neg_add, field]

end

variable {f : (κ → ℝ) → α → ℂ}

section

variable [DecidableEq κ]

/-- Sections of one line bundle `L(E, χ)` without common zero, where `E` is a polarisation: a base
point free linear system of an ample line bundle. It maps the torus to projective space. By default
`χ = 1`. -/
structure IsAmpleFamily (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (f : (κ → ℝ) → α → ℂ)
    (χ : (κ → ℤ) → Circle := 1) : Prop where
  isRiemannForm : IsRiemannForm j E
  mem (i : α) : (f · i) ∈ thetaFunctions j E χ
  ne_zero (x : κ → ℝ) : f x ≠ 0

theorem IsAmpleFamily.continuous (hf : IsAmpleFamily j E f χ) : Continuous f :=
  continuous_pi fun i => (hf.mem i).1.continuous

/-- The theta functions of the type of an ample family have no common zero. -/
theorem IsAmpleFamily.exists_apply_ne_zero (hf : IsAmpleFamily j E f) (x) :
    ∃ g ∈ thetaFunctions j E, g x ≠ 0 :=
  have ⟨i, ne⟩ := ne_iff.1 (hf.ne_zero x)
  ⟨_, hf.mem i, ne⟩

/-- The `n`-th powers of the members of an ample family form an ample family. -/
theorem IsAmpleFamily.pow (hf : IsAmpleFamily j E f) {n : ℕ} (n_ne : n ≠ 0) :
    IsAmpleFamily j (n • E) (f · · ^ n) where
  isRiemannForm := hf.isRiemannForm.nsmul n_ne
  mem i := SetLike.pow_mem_graded (A := thetaFunctions j) n (hf.mem i)
  ne_zero x := by simpa [funext_iff, n_ne] using hf.ne_zero x

/-- An ample family stays ample if further sections of its line bundle are joined to it. -/
theorem IsAmpleFamily.sumElim (hf : IsAmpleFamily j E f) {β : Type} {g : (κ → ℝ) → β → ℂ}
    (mem : ∀ i, (g · i) ∈ thetaFunctions j E) : IsAmpleFamily j E fun x => Sum.elim (f x) (g x) :=
  ⟨hf.isRiemannForm, Sum.rec hf.mem mem, fun x zero => hf.ne_zero x congr($zero ∘ .inl)⟩

/-- Nonzero multiples of the members of an ample family form an ample family, if each member
occurs. -/
theorem IsAmpleFamily.mul_comp (hf : IsAmpleFamily j E f) {β : Type} {c : β → ℂ} {p : β → α}
    (ne : ∀ i, c i ≠ 0) (onto : p.Surjective) : IsAmpleFamily j E fun x i => c i * f x (p i) where
  isRiemannForm := hf.isRiemannForm
  mem i := Submodule.smul_mem _ _ (hf.mem (p i))
  ne_zero x := by simpa [funext_iff, ne, onto.exists] using hf.ne_zero x

/-- The products `f_i(w + x) f_k(w - x)` of the members of an ample family form an ample family with
trivial semicharacter. -/
theorem IsAmpleFamily.add_mul_sub (hf : IsAmpleFamily j E f χ) (w : κ → ℝ) :
    IsAmpleFamily j (2 • E) fun x => segreProduct (f (w + x)) (f (w - x)) where
  isRiemannForm := hf.isRiemannForm.nsmul two_ne_zero
  mem i := div_self' χ ▸
    add_mul_sub_mem_thetaFunctions hf.isRiemannForm.transpose_eq (hf.mem i.1) (hf.mem i.2) w
  ne_zero _ := segreProduct_ne_zero.2 ⟨hf.ne_zero _, hf.ne_zero _⟩

/-- **The graph of a homomorphism carries an ample family.** Let `φ` be a homomorphism of
tori with ample families `f` and `g`. Then the products `f_i(x) g_k(φ x)` form an ample family. -/
theorem IsAmpleFamily.segreProduct_comp (hf : IsAmpleFamily j E f χ) {μ β : Type} [Fintype μ]
    [DecidableEq μ] {j' E' χ' φ} {g : (μ → ℝ) → β → ℂ} (hg : IsAmpleFamily j' E' g χ')
    (hφ : IsComplexTorusHom j j' φ) : IsAmpleFamily j (E + φᵀ * E' * φ)
      (fun x => segreProduct (f x) (g (φ.map (↑) *ᵥ x))) (χ * χ' ∘ φ.mulVec) where
  isRiemannForm := hf.isRiemannForm.add_pullback hg.isRiemannForm hφ
  mem _ := mul_mem_thetaFunctions (hf.mem _) (comp_mem_thetaFunctions hφ (hg.mem _))
  ne_zero _ := segreProduct_ne_zero.2 ⟨hf.ne_zero _, hg.ne_zero _⟩

/-- A period multiplies all members of an ample family by one nonzero factor. -/
theorem IsAmpleFamily.proportional_of_sub_mem (hf : IsAmpleFamily j E f χ) {x y}
    (period : x - y ∈ intVectors κ) : Proportional (f y) (f x) := by
  obtain ⟨l, period⟩ := period
  rw [← add_eq_of_eq_sub' period]
  have law : Proportional (f (y + (↑) ∘ l)) ((χ l : ℂ) • f y) :=
    ⟨_, Complex.exp_ne_zero _, funext fun i => (congrFun ((hf.mem i).2 l) y).symm⟩
  exact .trans (.smul .rfl (χ l).coe_ne_zero) law.symm

end

/-! ### Positivity -/

/-- The absolute value of a theta function has the periods `ℤ^κ`. -/
theorem isPeriodic_norm {g : (κ → ℝ) → ℂ} (hg : g ∈ thetaFunctions j E χ) :
    IsPeriodic (‖g ·‖) :=
  fun l x ↦ by simpa [norm_twistedTranslation] using congr(‖$(hg.2 l) x‖)

/-- A theta function of type `E` is constant on the real line through `w` if `E(j w, w) ≤ 0`. -/
theorem apply_smul_eq_of_nonpos {g : (κ → ℝ) → ℂ} (hg : g ∈ thetaFunctions j E χ) {w}
    (nonpos : bilinForm E (j *ᵥ w) w ≤ 0) (t : ℝ) : g (t • w) = g 0 := by
  -- The modulus is periodic, so bounded. Hence the entire function `F` of the line is bounded.
  obtain ⟨C, bound⟩ := ((isPeriodic_norm hg).isCompact_range hg.1.continuous.norm).bddAbove
  let F := onLine j E w g
  have entire : Differentiable ℂ F := by simpa using hg.1.entire 0 w
  have bounded (z) := calc ‖F z‖
    _ ≤ ‖g (z.re • w + z.im • j *ᵥ w)‖ * Real.exp (π * z.im ^ 2 * 0) := by
      grw [norm_onLine, nonpos]
    _ ≤ C := by simpa using bound ⟨_, rfl⟩
  have liouville : F t = F (0 : ℝ) := entire.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨C, Set.forall_mem_range.2 bounded⟩) _ _
  simpa [F, onLine_ofReal, -ofReal_zero] using liouville

/-- Let `f` be a system of sections of `L(E, χ)`, where `E` is alternating and `E(j x, y)` is
symmetric. If `f` is constant on no real line through the origin, then `E` is a Riemann form. -/
theorem isRiemannForm_of_mem_thetaFunctions [DecidableEq κ]
    (hf : ∀ i, (f · i) ∈ thetaFunctions j E χ) (skew : Eᵀ = -E) (mul_self : j * j = -1)
    (symm : ∀ x y, bilinForm E (j *ᵥ x) y = bilinForm E (j *ᵥ y) x)
    (moves : ∀ w, (∀ t : ℝ, f (t • w) = f 0) → w = 0) : IsRiemannForm j E := by
  -- The matrix `jᵀ E` of the form `E(j x, y)` is symmetric.
  have form_eq (x y) : x ⬝ᵥ (jᵀ * E.map (↑)) *ᵥ y = bilinForm E (j *ᵥ x) y := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, bilinForm_apply]
  refine ⟨skew, .of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_, mul_self⟩
  · exact isHermitian_iff_isSymm.2 <|
      isSymm_toBilin'_iff_isSymm.1 ⟨by simpa only [toBilin'_apply', form_eq] using symm⟩
  -- If the form is not positive at `w`, the coordinates are constant on its line.
  rw [star_trivial, form_eq]
  by_contra! nonpos
  exact hw <| moves w fun t ↦ funext fun i ↦ apply_smul_eq_of_nonpos (hf i) nonpos t

/-! ### Systems that define the same map -/

variable {E' : Matrix κ κ ℤ} {χ' : (κ → ℤ) → Circle} {g : (κ → ℝ) → α → ℂ}
  (hf : ∀ i, (f · i) ∈ thetaFunctions j E χ) (hg : ∀ i, (g · i) ∈ thetaFunctions j E' χ')
  (ne : ∀ x, g x ≠ 0)
include hf hg ne

/-- Let `f = a g` for systems `f` and `g` of sections of `L(E, χ)` and `L(E', χ')`, where `g` has no
common zero. Then the ratio `a` is a section of `L(E - E', χ / χ')`. -/
theorem ratio_mem_thetaFunctions {a : (κ → ℝ) → ℂ} (eq : ∀ x, f x = a x • g x) :
    a ∈ thetaFunctions j (E - E') (χ / χ') := by
  -- The products `a gᵢ = fᵢ` are sections. At each point `x` cancel a factor `gᵢ` with `gᵢ x ≠ 0`.
  have product (i) : a * (g · i) ∈ thetaFunctions j (E - E' + E') χ := by
    simpa only [sub_add_cancel, eq] using! hf i
  choose i (unit : ∀ x, g x (i x) ≠ 0) using fun x => ne_iff.1 (ne x)
  have continuous (x) : ContinuousAt a x :=
    (tendsto_mul_iff_of_ne_zero ((hg (i x)).1.continuous.tendsto x) (unit x)).1
      ((product (i x)).1.continuous.tendsto x)
  have entire (y w z) :
      DifferentiableAt ℂ (onLine j (E - E') w (twistedTranslation (E - E') y a)) z := by
    -- On the line through `y` the parameter `z` stands for the point `x`.
    let x := y + (z.re • w + z.im • j *ᵥ w)
    let G := onLine j E' w (twistedTranslation E' y (g · (i x)))
    have numerator :
        AnalyticAt ℂ (G * onLine j (E - E') w (twistedTranslation (E - E') y a)) z := by
      simpa only [twistedTranslation_mul, onLine_mul, mul_comm G] using
        ((product (i x)).1.entire y w).analyticAt z
    have denominator : AnalyticAt ℂ G z := ((hg (i x)).1.entire y w).analyticAt z
    have nonzero : G z ≠ 0 := by simpa [G] using unit x
    exact ((analyticAt_iff_analytic_mul denominator nonzero).2 numerator).differentiableAt
  -- A period `l` multiplies `a gᵢ` by `χ l` and `gᵢ` by `χ' l`.
  refine ⟨⟨continuous_iff_continuousAt.2 continuous, entire⟩, fun l => funext fun x => ?_⟩
  have law := congrFun ((product (i x)).2 l) x
  rw [twistedTranslation_mul, (hg _).2] at law
  simpa [unit x, field] using law

variable (same : ∀ x, Proportional (g x) (f x))
include same

/-- Let systems of sections of `L(E, χ)` and of `L(E', χ')` without common zero define the same map
to projective space. Then they differ by a constant factor. -/
theorem exists_eq_smul_of_proportional : ∃ c ≠ (0 : ℂ), f = c • g := by
  -- The ratio `a` and its inverse are theta functions of opposite types.
  choose a a_ne eq using same
  have ratio : a ∈ thetaFunctions j (E - E') (χ / χ') := ratio_mem_thetaFunctions hf hg ne eq
  have inverse : a⁻¹ ∈ thetaFunctions j (E' - E) (χ' / χ) :=
    ratio_mem_thetaFunctions hg hf (by simp [eq, a_ne, ne]) (by simp [eq, a_ne])
  -- On each line one of the two types is not positive, so `a` is constant there.
  have constant (w) : a w = a 0 := by
    obtain le | ge := le_total (bilinForm E (j *ᵥ w) w) (bilinForm E' (j *ᵥ w) w)
    · simpa using apply_smul_eq_of_nonpos ratio (w := w) (by simpa) 1
    · simpa using apply_smul_eq_of_nonpos inverse (w := w) (by simpa) 1
  exact ⟨a 0, a_ne 0, funext fun x => by rw [eq, constant, Pi.smul_apply]⟩

/-- Let systems of sections of `L(E, χ)` and of `L(E', χ')` without common zero define the same map
to projective space. Then `E = E'`. -/
theorem type_eq_of_proportional : E = E' := by
  -- The ratio is a constant theta function of type `D = E - E'`. So for each period `l` the phase
  -- `exp(πi D(l, y))` does not depend on `y`.
  classical
  obtain ⟨c, c_ne, eq⟩ := exists_eq_smul_of_proportional hf hg ne same
  have law := (ratio_mem_thetaFunctions hf hg ne (congrFun eq)).2
  set D := E - E'
  have phase (l : κ → ℤ) (y : κ → ℝ) : exp (π * I * bilinForm D ((↑) ∘ l) y) = 1 := by
    simpa [twistedTranslation_apply, c_ne] using
      (congrFun (law l) y).trans (congrFun (law l) 0).symm
  -- A nonzero entry of `D` would give the phase `-1`.
  refine sub_eq_zero.1 (Matrix.ext fun s t => by_contra fun d_ne : D s t ≠ 0 => ?_)
  simpa [bilinForm_apply, dotProduct, Pi.single_apply, d_ne, neg_eq_self] using
    phase (Pi.single s 1) (Pi.single t (D s t : ℝ)⁻¹)

end Heisenberg



