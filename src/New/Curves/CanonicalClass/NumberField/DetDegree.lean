import Lib.Elimination.Tactic
import Lib.Mass.WedgeNorm
import Lib.NodalModel.Arithmetic.SectionLattice
import Lib.NumberField.Place.Degree
import New.Curves.CanonicalClass.Cover.Volume

/-!
# The degree of the determinant of the global sections of a nodal model

The theorem `Theorems.bogomolov_miyaoka_yau` bounds `d₂ - d₁` by the discriminant
and the bad primes, where `dₘ` is the Arakelov degree of `Γ(ω ^ m)` on a scheme. This file writes
`dₘ` as an average over the places. In this form `isBelowKappa_detDegree_sub`
(`CanonicalClass.Main`) compares `d₂ - d₁` with `ω²` of families.

Let `C` be a curve over a number field `E` with a nodal model `f : 𝒳 ⟶ Spec (𝓞 E)` (`IsModel`), and
let the lattice `Γ = Γ(ω ^ m)` have rank `n`. A *frame* (`IsFrame`; not a tangent frame) is a family
of `n` independent sections `ξ j = s j (dt) ^ m`, for a nonconstant function `t` on `C`. By
definition
  `detDegree C a ξ s t = log [⋀ⁿ Γ : (ξ₁ ∧ ⋯ ∧ ξₙ)] - ∑_τ log ‖ξ₁ ∧ ⋯ ∧ ξₙ‖_τ`,
the sum being over the complex embeddings. The *wedge norm* is the infimum of the products of the
norms `(∫ |φ| ^ (2 / m)) ^ (m / 2)` over changes of basis of determinant one, for `a` times Lebesgue
measure; the theorem takes `a = 2`, the measure `|dt ∧ dt̄|`. **Main result**
(`exists_hasDegree_log_localVolume`): for `m > 0` and any basis `e₁, …, eₙ` of the
`m`-canonical forms over `Ē`,
  `detDegree C 2 ξ s t / [E : ℚ] = -(average of log ‖e₁ ∧ ⋯ ∧ eₙ‖_w over w)`.
At a prime the unit ball of the norm is `Γ(ω ^ m)` of the model over the valuation ring. The change
of basis contributes the logarithm of its determinant, of average zero.
-/

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain Curve AbsoluteValue Set
open NodalModel
open Real (log)
open scoped NNReal nonZeroDivisors Matrix.Module

namespace CanonicalClass

variable {E : Type} [Field E] [NumberField E] {C : SmoothCurve E}
  {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} {m n : ℕ}
  {ξ : Fin n → GlobalSections C f i m} {s : Fin n → C.field} {t x : C.field}

/-- **The degree in terms of a pseudo-basis.** Let `m > 0` and `Γ(ω ^ m) = ⊕ 𝔞ᵢ bᵢ (dx) ^ m`, with
ideals `𝔞ᵢ` of product `B.detIdeal` and functions `bᵢ = B.vector i`; the lattice
`globalSectionCoeffs` consists of the `φ` with `φ (dx) ^ m` in `Γ(ω ^ m)`. The Arakelov degree of
`det Γ(ω ^ m)`, computed from any frame with `a > 0` times Lebesgue measure, is `-log N(∏ 𝔞ᵢ)` minus
the logarithms of the wedge norms of the `bᵢ` at the complex embeddings, for the same measure. In
particular the degree does not depend on the frame. -/
theorem detDegree_eq (model : IsModel C f i) (frame : IsFrame C f i m ξ s t)
    (hx : Transcendental E x) (B : PseudoBasis (model.globalSectionCoeffs x m) n) (hm : 0 < m)
    {a : ℝ≥0} (ha : 0 < a) : detDegree C a ξ s t =
      -(log B.detIdeal.absNorm + ∑ τ, log (wedgeNorm C a τ m B.vector x).toReal) := by
  -- The frame is `g b`. The matrix adds the same `∑ τ, log ‖τ g.det‖` to both terms of the degree.
  obtain ⟨g, ne, eq, index_eq⟩ := frame.exists_matrix model hx B
  have basis := model.isPluricanonicalBasis_vector hx B
  have volume_eq (τ : E →+* ℂ) : log (wedgeNorm C a τ m s t).toReal =
      log ‖τ g.det‖ + log (wedgeNorm C a τ m B.vector x).toReal := by
    rw [toReal_wedgeNorm_eq_mul frame.coordinate hm (frame.isPluricanonicalBasis model) hx basis ne
      eq ha, Real.log_mul (by simpa) (toReal_wedgeNorm_pos hx hm basis ha τ).ne']
  obtain ⟨index_ne, absNorm_ne⟩ := mul_ne_zero_iff.1 (index_eq.trans_ne (by simpa))
  have log_index : log (wedgeIndex (𝓞 E) ξ) + log B.detIdeal.absNorm =
      ∑ τ : E →+* ℂ, log ‖τ g.det‖ := by
    rw [sum_log_norm_embedding, ← Real.log_mul (mod_cast index_ne) (mod_cast absNorm_ne),
      ← Real.log_abs (Algebra.norm ℚ g.det)]
    exact congrArg log (mod_cast index_eq)
  simp only [detDegree, volume_eq, Finset.sum_add_distrib]
  linear_combination log_index

/-! From here on `k` is an algebraic closure of `E`. For a prime `l` of `E`, `valueGroupStep` is
`-log |π| > 0` for a uniformiser `π`, and `𝔡.count E l` is the exponent of `l` in an ideal `𝔡`. So
their product is `-log |𝔡|` at `l`. -/

variable {k K : Type} [Field k] [Algebra E k] [IsAlgClosed k] [Algebra.IsAlgebraic E k] [Field K]
  [Algebra k K] [IsFunctionField k K] [Algebra C.field K]
  (h : IsConstantExtension E C.field k K) (hx : Transcendental E x) {r : ℕ}
include h hx

/-- **The archimedean terms of `detDegree` are local volumes.** Let the `r` forms `φ a (dx) ^ m` be
a basis of the `m`-canonical forms over `E`, `m > 0`. Let `τ` embed the algebraic closure `k` of
`E` in `ℂ`. Their wedge norm at the restriction of `τ` to `E`, as in `detDegree C 2`, is the local
volume at the absolute value `|τ ·|` of `k` (`place τ`): the `L^(2/m)` norm of their wedge on the
complex curve. The statement (`IsLogVolume`) is about its logarithm. -/
theorem isLogVolume_log_wedgeNorm (hm : 0 < m) {φ : Fin r → C.field}
    (basis : IsPluricanonicalBasis E x m φ) (τ : k →+* ℂ) :
    IsLogVolume (algebraMap C.field K x) m (algebraMap C.field K ∘ φ) (place τ)
      (log (wedgeNorm C 2 (τ.comp (algebraMap E k)) m φ x).toReal) := by
  -- Through `τ` the function field of the complex curve `C'` is a constant field extension of `K`.
  algebraize [τ, τ.comp (algebraMap E k)]
  obtain ⟨C', π, base⟩ := C.exists_isBaseChange ℂ
  obtain ⟨ψ, extension, comp_eq⟩ := h.exists_lift (F' := ℂ) base.isConstantExtension
  algebraize [ψ]
  -- The norm `wedgeNorm` is the volume for the mass quasinorm on `C'`.
  have same : (wedgeNorm C 2 (τ.comp (algebraMap E k)) m φ x).toReal =
      NormedLattice.wedgeNorm ℂ (massQuasinorm (ψ (algebraMap C.field K x)) m)
        (ψ ∘ algebraMap C.field K ∘ φ) := by
    simpa [← comp_eq] using! toReal_wedgeNorm_eq hx hm basis base
  exact .infinite extension hm
    ((Real.exp_log (toReal_wedgeNorm_pos hx hm basis two_pos _)).trans same)

/-- **The Arakelov degree as an average of local volumes.** Let `y` be the image over the
algebraic closure `k` of a nonconstant function `x` on `C`. Let `e₁, …, eᵣ` be a basis of the
`m`-canonical forms over `k`, `m > 0`, in the coordinate `y`, and let `d` be the degree of
`det Γ(ω ^ m)` on a nodal model, computed from any frame, divided by `[E : ℚ]`. Then `-d` is the
degree, the average over the places, of `L`, the logarithm of the *local volume*. This is the norm
of `e₁ ∧ ⋯ ∧ eᵣ`: the canonical norm at a prime and the `L^(2/m)` norm at infinity
(`IsLogVolume`). -/
theorem exists_hasDegree_log_localVolume {y : K} (x_eq : algebraMap C.field K x = y)
    (hm : 0 < m) {e : Fin r → K} (he : IsPluricanonicalBasis k y m e) (model : IsModel C f i)
    (frame : IsFrame C f i m ξ s t) :
    ∃ L : AbsoluteValue k ℝ → ℝ, (∀ w, w.IsPlace → IsLogVolume y m e w (L w)) ∧
      arithmeticPlaces.HasDegree L (-(detDegree C 2 ξ s t / finrank ℚ E)) := by
  subst x_eq
  -- Take a pseudo-basis in the coordinate `x`. Over `k` it is a basis `b` of the forms.
  obtain ⟨B⟩ := model.nonempty_pseudoBasis hx frame.rank
  have rational := model.isPluricanonicalBasis_vector hx B
  let b := algebraMap C.field K ∘ B.vector
  have basis : IsPluricanonicalBasis k _ m b := h.isPluricanonicalBasis hx rational
  obtain rfl : r = n := he.finrank_eq.symm.trans basis.finrank_eq
  -- The logarithms of the volumes of `b` come from a function `V` of the places of `E`. It is
  -- `-log |B.detIdeal|` at a prime and `A τ` at an embedding `τ`, so its average is `-d`.
  let A (τ : E →+* ℂ) := log (wedgeNorm C 2 τ m B.vector x).toReal
  let V : NumberField.Place E → ℝ
    | .infinite v => A v.embedding
    | .finite l => B.detIdeal.count E l * (Place.finite l).valueGroupStep
  have V_mk (τ) : V (.infinite (.mk τ)) = A τ := by
    obtain eq | eq := InfinitePlace.embedding_mk_eq τ <;> simp only [V, A, eq, wedgeNorm_conjugate]
  have support : Function.HasFiniteSupport fun l ↦ (B.detIdeal.count E l : ℝ) :=
    B.detIdeal.finite_factors.mono fun _ ↦ Int.cast_eq_zero.2
  have finite : V.HasFiniteSupport :=
    Place.hasFiniteSupport_iff_comp_finite.2 (support.fun_mul_left _)
  have average : placeAverage V = -(detDegree C 2 ξ s t / finrank ℚ E) := by
    rw [placeAverage_eq_embeddings_add_primeAverage fun _ ↦ rfl, primeAverage_count, ← add_div,
      detDegree_eq model frame hx B hm two_pos]
    simp only [V_mk, A, neg_div, neg_neg, add_comm]
  obtain ⟨L, degree, L_eq⟩ := exists_hasDegree_placeAverage k V
  have volume (w : AbsoluteValue k ℝ) :
      w.IsPlace → IsLogVolume (algebraMap C.field K x) m b w (L w) := by
    rintro (τ | padic)
    · rw [L_eq (liesOver_place E τ), V_mk]
      exact isLogVolume_log_wedgeNorm h hx hm rational τ
    · obtain ⟨l, -, below⟩ := padic.exists_liesOver E
      rw [L_eq below]
      exact .finite below.isNonarchimedean (model.wedgeNorm_canonicalNorm_eq_exp hx B h below).symm
  -- The change `T` from `b` to `e` adds `log |det T|`, which has degree zero.
  obtain ⟨T, ne, rfl : e = T • b⟩ := basis.exists_det_ne_zero he
  exact ⟨_, fun w hw ↦ (volume w hw).smul ne,
    by simpa [average] using (PlaceSystem.hasDegree_log _ T.det).add degree⟩

end CanonicalClass
