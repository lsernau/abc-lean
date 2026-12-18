import Lib.Curve.Differential.Basis
import Lib.NodalModel.Sections
import Lib.NumberField.Ideal.ModuleIndex
import Lib.NumberField.Place.AbsoluteValue

/-!
# The lattice `H⁰(𝒳, ωᵐ)`: frames, pseudo-bases and local volumes

Let `C` be a smooth proper curve over a number field `E`, let `𝒳` be a nodal model of `C` over `𝓞 E`
(`IsModel`), and let `ω` be its dualising sheaf. A frame (`IsFrame`) is a maximal independent family
of global sections `ξ j = s j (dt)ᵐ` of `ωᵐ`, for a nonconstant function `t`. Its index
(`wedgeIndex`) is the index of its span in `H⁰(𝒳, ωᵐ)`.

By Steinitz's theorem `H⁰(𝒳, ωᵐ) = ⊕ 𝔞ᵢ bᵢ (dx)ᵐ` for ideals `𝔞ᵢ` and a basis `bᵢ (dx)ᵐ` of the
regular forms on `C` (`PseudoBasis`). Let `𝔡 = ∏ 𝔞ᵢ`. A frame is `g b` for a matrix `g`, and has the
index `|N(det g)| / N(𝔡)` (`IsFrame.exists_matrix`). At a prime the wedge of the `bᵢ` has the norm
`1 / |𝔡|` (`IsModel.wedgeNorm_canonicalNorm_eq_exp`), because a local basis of the lattice has
volume one. Here the norm of a form is the supremum of its absolute values at the Gauss points of
the curve. `New.Curves.CanonicalClass.NumberField.DetDegree` uses this to write the degree of
`det H⁰(𝒳, ωᵐ)` as a sum over all places.
-/

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain NormedLattice Curve
open KaehlerDifferential
open Real (log exp)

noncomputable section

namespace NodalModel

variable {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} {𝒳 : Scheme.{0}}
  {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} {m n : ℕ}
  {ξ : Fin n → GlobalSections C f i m} {s : Fin n → C.field} {t x : C.field}
  {k K : Type} [Field k] [Algebra E k] [Field K] [Algebra k K]
  [Algebra C.field K]

instance : IsTorsionFree (𝓞 E) (GlobalSections C f i m) :=
  have : IsTorsionFree (𝓞 E) (PiTensorProduct C.field fun _ : Fin m ↦ Ω[C.field⁄E]) :=
    .trans_faithfulSMul (𝓞 E) E _
  inferInstance

namespace IsModel

variable (model : IsModel C f i)
include model

/-- An `m`-fold differential form is a global section of `ωᵐ` if and only if, for each generator `ϑ`
on an open set `U`, it is `a ϑᵐ` with `a` regular on `U`. -/
theorem mem_globalSections_iff {ω} : ω ∈ GlobalSections C f i m ↔
    ∀ U hη ϑ, IsGenerator C f i U hη ϑ → ∃ a, ω = restrict C i U hη a • power E m ϑ := by
  simp only [GlobalSections, Submodule.mem_iInf]
  refine forall₄_congr fun U hη ϑ hϑ ↦ ?_
  -- The regular functions are an `𝓞 E`-algebra, so their multiples of `ϑᵐ` are already a module.
  obtain ⟨c, rfl, -⟩ := model.exists_nodalChart_of_isGenerator hϑ
  let multiples := Set.range fun a ↦ restrict C i c.opens hη a • power E m ϑ
  have eq : multiples = c.ring.toSubmodule.map (LinearMap.id.smulRight (power E m ϑ)) := by
    ext
    simp [multiples, c.mem_ring_iff hη]
  calc ω ∈ Submodule.span (𝓞 E) multiples ↔ ω ∈ multiples := by
        rw [eq, Submodule.span_eq, SetLike.mem_coe]
    _ ↔ _ := exists_congr fun _ ↦ eq_comm

/-- The form `φ (dt)ᵐ` is a global section if and only if `φ` lies in the lattice
`globalSectionCoeffs`, which is defined by nodal charts. -/
theorem smul_mem_globalSections_iff {φ : C.field} :
    φ • power E m (diff E t) ∈ GlobalSections C f i m ↔
      φ ∈ model.globalSectionCoeffs t m :=
  model.mem_globalSections_iff.trans model.mem_globalSectionCoeffs_iff_forall.symm

/-- For a nonconstant function `t`, the map `φ (dt)ᵐ ↦ φ` identifies `H⁰(𝒳, ωᵐ)` with the lattice
`globalSectionCoeffs` in the function field. -/
def coeff (ht : Transcendental E t) :
    GlobalSections C f i m ≃ₗ[𝓞 E] model.globalSectionCoeffs t m :=
  have bijective := bijective_smul_power (m := m) ht.diff_ne_zero
  let form := LinearEquiv.ofBijective (.toSpanSingleton C.field _ (power E m (diff E t))) bijective
  (((form.restrictScalars E).restrictScalars (𝓞 E)).ofSubmodule' _).symm ≪≫ₗ
    .ofEq _ _ (Submodule.ext fun _ ↦ model.smul_mem_globalSections_iff)

theorem coeff_eq_iff (ht : Transcendental E t) {ω : GlobalSections C f i m} {φ : C.field} :
    model.coeff ht ω = φ ↔ ω.1 = φ • power E m (diff E t) := by
  simpa [coeff] using! LinearEquiv.symm_apply_eq _

/-- On a nodal model, `H⁰(𝒳, ωᵐ)` is a finitely generated `𝓞 E`-module. -/
theorem finite_globalSections : Module.Finite (𝓞 E) (GlobalSections C f i m) := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_isSeparating (k := E) (K := C.field)
  exact (Module.Finite.equiv_iff (model.coeff hx)).2 (model.finite_globalSectionCoeffs hx)

/-- For every nonconstant function `t` there is a frame `ξ j = s j (dt)ᵐ`. -/
theorem exists_isFrame (ht : Transcendental E t) :
    ∃ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field),
      IsFrame C f i m ξ s t := by
  obtain ⟨ξ, hξ⟩ :=
    exists_linearIndependent_of_le_finrank (R := 𝓞 E) (M := GlobalSections C f i m) le_rfl
  exact ⟨_, ξ, fun j ↦ model.coeff ht (ξ j),
    { rank := rfl, independent := hξ, coordinate := ht, eq _ := (model.coeff_eq_iff ht).1 rfl }⟩

variable (hx : Transcendental E x) (B : PseudoBasis (model.globalSectionCoeffs x m) n)
include hx

/-- A pseudo-basis of `H⁰(𝒳, ωᵐ)` is a basis of the regular `m`-canonical forms on the curve. -/
theorem isPluricanonicalBasis_vector : IsPluricanonicalBasis E x m B.vector :=
  ⟨B.linearIndependent, B.span_eq.trans (model.span_globalSectionCoeffs hx)⟩

/-- On a nodal model, `H⁰(𝒳, ωᵐ)` has a pseudo-basis in each coordinate `x`, with as many members as
its rank. -/
theorem nonempty_pseudoBasis (rank : finrank (𝓞 E) (GlobalSections C f i m) = n) :
    Nonempty (PseudoBasis (model.globalSectionCoeffs x m) n) :=
  have := model.finite_globalSectionCoeffs (n := m) hx
  NumberField.nonempty_pseudoBasis (E := E) _ ((model.coeff hx).finrank_eq.symm.trans rank)

/-- On a nodal model, the rank of `H⁰(𝒳, ωᵐ)` is the dimension of the regular `m`-canonical
forms: both count the members of a pseudo-basis. -/
theorem finrank_globalSections :
    finrank (𝓞 E) (GlobalSections C f i m) = finrank E (pluricanonical E x m) :=
  have ⟨B⟩ := model.nonempty_pseudoBasis (m := m) hx rfl
  (model.isPluricanonicalBasis_vector hx B).finrank_eq.symm

/-- **The volume of a pseudo-basis at a prime.** Let `H⁰(𝒳, ωᵐ) = ⊕ 𝔞ᵢ bᵢ (dx)ᵐ`, and let `v` be an
absolute value of an algebraically closed field `k ⊇ E` above a prime `l` with uniformiser `π`. Then
`b₁ ∧ ⋯ ∧ bₙ` has the norm `|π| ^ (-δ)` at `v`, where `δ` is the exponent of `l` in `∏ 𝔞ᵢ`. The norm
of a form (`canonicalNorm`) is the supremum of its absolute values at the Gauss (type 2) points of
`K = k(C)` over `v`. -/
theorem wedgeNorm_canonicalNorm_eq_exp [IsAlgClosed k]
    [IsFunctionField k K] (h : IsConstantExtension E C.field k K) {l : HeightOneSpectrum (𝓞 E)}
    {v : AbsoluteValue k ℝ} (hv : v.LiesOver (Place.finite l).abs) :
    NormedLattice.wedgeNorm k (canonicalNorm v (algebraMap _ K x) m) (algebraMap _ K ∘ B.vector) =
      exp (B.detIdeal.count E l * (Place.finite l).valueGroupStep) := by
  -- Let `a i` generate `𝔞ᵢ` at `l`. The `e i = a i • bᵢ` are a local basis, so they have volume
  -- one.
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap E k).injective
  choose a mem ne ord_eq using fun j ↦ l.exists_mem_ord_eq_count (B.coe_ideal_ne_zero j)
  let e (j) := a j • B.vector j
  let volume (φ : Fin n → C.field) : ℝ :=
    NormedLattice.wedgeNorm k (canonicalNorm v (algebraMap _ K x) m) (algebraMap _ K ∘ φ)
  have independent : LinearIndependent E e :=
    B.linearIndependent.units_smul fun j ↦ .mk0 _ (ne j)
  obtain ⟨_, _, _⟩ := h.exists_isScalarTower
  let O := v.valuationSubring hv.isNonarchimedean
  have isOver : O.IsOver (𝓞 E) := fun r ↦
    hv.apply_le_one_iff_valuation_le_one.2 (l.valuation_le_one r)
  obtain ⟨_, -, _, _⟩ := isOver.exists_algebra E K C.field
  have ball_eq : canonicalBall O (algebraMap _ K x) m = .span O (.range (algebraMap _ K ∘ e)) := by
    -- By base change the global sections span the unit ball over the valuation ring `O` of `v`.
    rw [model.canonicalBall_eq m hx h]
    refine Submodule.span_eq_span ?_ ?_
    · -- A section is a combination of the `e i` with coefficients integral at `l`.
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨c, integral, eq : φ = _⟩ := B.exists_integral_coeff ne ord_eq ⟨φ, hφ⟩
      refine (Submodule.mem_span_range_iff_exists_fun _).2
        ⟨fun j ↦ ⟨_, hv.apply_le_one_iff_valuation_le_one.2 (integral j)⟩, ?_⟩
      simp [e, eq, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply O k K]
    · -- The `e i` are sections.
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨_, B.smul_mem (mem j), rfl⟩
  have local_basis : volume e = 1 :=
    wedgeNorm_canonicalNorm_eq_one (h.transcendental hx) _ hv.isNontrivial
      (h.linearIndependent independent) ball_eq
  have scaled : volume e = v (algebraMap E k (Matrix.diagonal a).det) * volume B.vector :=
    wedgeNorm_comp h.apply_smul canonicalNorm_smul
      (by simpa [Finset.prod_ne_zero_iff]) (funext (by simp [e, Matrix.diagonal_apply]))
  calc volume B.vector = exp (-∑ j, log (v (algebraMap E k (a j)))) := by
        simpa [Real.exp_neg, Real.exp_sum, Real.exp_log, ne] using
          eq_inv_of_mul_eq_one_right (scaled.symm.trans local_basis)
    _ = _ := by
      rw [FractionalIdeal.count_prod _ _ _ _ fun j _ ↦ B.coe_ideal_ne_zero j]
      simp [hv.apply, Place.log_abs_finite, ord_eq, Finset.sum_mul]

end IsModel

namespace IsFrame

variable (frame : IsFrame C f i m ξ s t) (model : IsModel C f i)
include frame model

/-- On a nodal model, the index of `ξ 1 ∧ ⋯ ∧ ξ n` in the top exterior power of `H⁰(𝒳, ωᵐ)` equals
the index of the span of the frame `ξ` in `H⁰(𝒳, ωᵐ)`. -/
theorem wedgeIndex_eq_card :
    wedgeIndex (𝓞 E) ξ = Nat.card (GlobalSections C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) :=
  have := model.finite_globalSections (m := m)
  card_exteriorPower_quotient_eq frame.independent frame.rank

open scoped Matrix.Module in
/-- **The index of a frame.** Let `H⁰(𝒳, ωᵐ) = ⊕ 𝔞ᵢ bᵢ (dx)ᵐ`. The forms `s j (dt)ᵐ` of a frame
arise from the `bᵢ (dx)ᵐ` by an invertible matrix `g` over `E`, and the index of the frame, times
`N(∏ 𝔞ᵢ)`, is `|N(det g)|`. -/
theorem exists_matrix (hx : Transcendental E x)
    (B : PseudoBasis (model.globalSectionCoeffs x m) n) :
    ∃ g : Matrix (Fin n) (Fin n) E, g.det ≠ 0 ∧
      (s · * derivation E x t ^ m) = g • B.vector ∧
      wedgeIndex (𝓞 E) ξ * B.detIdeal.absNorm = |Algebra.norm ℚ g.det| := by
  -- The matrix `g` expresses the coefficients of the `ξ j` at `(dx)ᵐ` in the `bᵢ`.
  obtain ⟨g, ne, coeff_eq : ∀ j, model.coeff hx (ξ j) = (g • B.vector) j, index_eq⟩ :=
    B.exists_matrix_card_quotient_mul_eq (model.coeff hx) frame.independent
  refine ⟨g, ne, funext fun j ↦ ?_, by rwa [frame.wedgeIndex_eq_card model]⟩
  -- By the chain rule `dt = (dt/dx) dx`, this coefficient is `s j (dt/dx)ᵐ`.
  rw [← coeff_eq, eq_comm, model.coeff_eq_iff]
  calc (ξ j).1 = s j • power E m (diff E t) := frame.eq j
    _ = (s j * derivation E x t ^ m) • power E m (diff E x) := by
      rw [mul_smul, ← power_smul, derivation_smul_diff hx.diff_ne_zero]

/-- On a nodal model, the index of a frame is finite. (The value `0` would stand for an infinite
index.) -/
theorem wedgeIndex_ne_zero : wedgeIndex (𝓞 E) ξ ≠ 0 := by
  obtain ⟨B⟩ := model.nonempty_pseudoBasis frame.coordinate frame.rank
  obtain ⟨g, ne, -, index_eq⟩ := frame.exists_matrix model frame.coordinate B
  exact_mod_cast left_ne_zero_of_mul (index_eq.trans_ne (by simpa))

/-- On a nodal model, the members `s j (dt)ᵐ` of a frame, a maximal independent family of global
sections, are a basis of the regular `m`-canonical forms on the curve. -/
theorem isPluricanonicalBasis : IsPluricanonicalBasis E t m s := by
  -- The `s j` are independent and regular, and there are as many as the dimension.
  have ht := frame.coordinate
  obtain rfl : (fun j ↦ ↑(model.coeff ht (ξ j))) = s :=
    funext fun j ↦ (model.coeff_eq_iff ht).2 (frame.eq j)
  have in_lattice : LinearIndependent (𝓞 E) fun j ↦ model.coeff ht (ξ j) :=
    frame.independent.map' _ (model.coeff ht).ker
  have independent : LinearIndependent E fun j ↦ (model.coeff ht (ξ j)).1 :=
    (in_lattice.map' _ (Submodule.ker_subtype _)).localization E (nonZeroDivisors _)
  have regular (j) : ↑(model.coeff ht (ξ j)) ∈ pluricanonical E t m :=
    model.mem_pluricanonical ht (model.coeff ht (ξ j)).2
  refine ⟨independent, Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 regular)) ?_⟩
  rw [finrank_span_eq_card independent, ← model.finrank_globalSections ht, frame.rank,
    Fintype.card_fin]

end IsFrame

end NodalModel
