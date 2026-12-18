import Definitions.Variety.SmoothProjective
import Lib.Elimination.Variety.Component
import Lib.Projective.Canonical.GeneralType
import Lib.Projective.Hypersurface.Basic

/-!
# From the ideal of a smooth variety to its generic point

This file translates the hypotheses of Shafarevich's finiteness problem for varieties, stated for a
homogeneous ideal, into hypotheses on a generic point. Let the ideal `I`, in `N` variables over a
field `K`, define a smooth geometrically integral projective variety of dimension `n` that is cut
out by forms of degree `d` (`IsSmoothVariety`). A generic point (`IsGenericZero I x`) is a tuple `x`
in a field `R` whose ratios generate `R` over `K` and at which exactly the forms of `I` vanish.

In characteristic zero a generic point exists and `K` is algebraically closed in `R`
(`exists_isGenericZero`). Some `n + 1` coordinates of `x` have no homogeneous relation, so `R` has
transcendence degree at least `n` (`le_trdeg_of_isGenericZero`). By the Jacobian criterion `x` is
a smooth model: its local rings are étale over `n` affine coordinates
(`isSmoothModel_of_isGenericZero`).
`Lib.Projective.Canonical.Uniqueness` and `New.Faltings.Shafarevich.GeneralType.SmallModel`
use these results; `Lib.Projective.IntegralModel` uses the lemmas that lead to them.
-/

open MvPolynomial NumberField IsDedekindDomain FunctionField Matrix.Module Set Module
open ProjectiveIdeal

namespace FunctionField

variable {K R : Type} [Field K] [Field R] [Algebra K R] {N n d : ℕ}
  {I : Ideal (MvPolynomial (Fin N) K)} {x : Fin N → R}

/-! ### Birationality and smoothness in terms of points -/

/-- The coordinates `x` are a birational linear system if and only if their ratios generate `R` over
`K`. -/
theorem isBirationalSystem_range_iff : IsBirationalSystem K (range x) ↔
    IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤ := by
  simp [IsBirationalSystem, fieldOfRatios, ← Set.image2_div, Set.image2, eq_comm]

section Smooth

variable {A : Type} [CommRing A] {J : Ideal (MvPolynomial (Fin N) A)}

theorem mem_saturation {f} : f ∈ saturation J ↔ ∀ l, ∃ e : ℕ, X l ^ e * f ∈ J := .rfl

variable (smooth : HasTangentDimension J n)
include smooth

/-- If an ideal has tangent dimension `n`, the tangent spaces of its cone at nonzero points have
dimension `n + 1`. -/
theorem finrank_zariskiTangentSpace_of_hasTangentDimension [Algebra A R] (ne : x ≠ 0)
    (zero : ∀ f ∈ J, aeval x f = 0) :
    finrank R (zariskiTangentSpace (R := A) J x) = n + 1 := by
  -- Both tangent spaces are cut out by `∑ vᵢ ∂f/∂Xᵢ (x) = 0` for `f ∈ J`.
  have same : coneTangentSpace J (algebraMap A R) x = zariskiTangentSpace (R := A) J x := by
    ext v
    simp only [coneTangentSpace, Submodule.mem_iInf]
    exact forall₂_congr fun f hf ↦ by simp [zero f hf, derivAlong_apply, aeval_def, mul_comm]
  exact same ▸ smooth R _ x ne zero

/-- An ideal of tangent dimension `n` is a smooth system with bound `n + 1`. -/
theorem isSmoothSystem_of_hasTangentDimension :
    IsSmoothSystem (n + 1) (J : Set (MvPolynomial (Fin N) A)) :=
  fun _ _ _ _ ne zero ↦ (finrank_zariskiTangentSpace_of_hasTangentDimension smooth ne zero).le

end Smooth

/-! ### The generic point of a smooth variety -/

section Variety

variable (hI : IsSmoothVariety n d I)
include hI

/-- The ideal `I` is saturated. -/
theorem mem_of_mem_saturation {f} (hf : f ∈ saturation I) : f ∈ I := hI.eq_saturation.ge fun l ↦ by
  obtain ⟨a, ha⟩ := hf l
  obtain ⟨b, hb⟩ := hI.eq_saturation.le ha l
  exact ⟨b + a, by rwa [pow_add, mul_assoc]⟩

/-- A point at which exactly the forms of `I` vanish is not zero. Otherwise `I` would contain all
the variables, hence `1`. -/
theorem ne_zero_of_mem_iff_aeval_eq_zero
    (equations : ∀ f m, f.IsHomogeneous m → (f ∈ I ↔ aeval x f = 0)) : x ≠ 0 := by
  rintro rfl
  have one : 1 ∈ I := mem_of_mem_saturation hI fun l ↦
    ⟨1, by simp [equations _ 1 (isHomogeneous_X K l)]⟩
  simpa [one] using equations 1 0 (isHomogeneous_one ..)

/-- Let `J` be the extension of `I` to a field `C` over `K`. A polynomial over `K` lies in the
saturation of `J` if and only if it lies in `I`. -/
theorem map_mem_saturation_iff (C : Type) [Field C] [Algebra K C] (f : MvPolynomial (Fin N) K) :
    map (algebraMap K C) f ∈ saturation (I.map (map (algebraMap K C))) ↔ f ∈ I := by
  -- By faithful flatness the extension lies over `I`, and `I` is saturated.
  let _ := algebraMvPolynomial (σ := Fin N) (R := K) (S := C)
  have : Module.FaithfullyFlat (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) C) :=
    .of_linearEquiv _ _ (Algebra.IsPushout.equiv K _ C _).symm.toLinearEquiv
  have lies (f) : map (algebraMap K C) f ∈ I.map (map (algebraMap K C)) ↔ f ∈ I :=
    SetLike.ext_iff.1 I.comap_map_eq_self_of_faithfullyFlat f
  calc _ ↔ f ∈ saturation I := by simp [mem_saturation, ← lies]
    _ ↔ f ∈ I := ⟨mem_of_mem_saturation hI, fun hf l ↦ ⟨0, by simpa⟩⟩

/-- A power of each variable multiplies each member of `I` into the ideal of the forms of degree at
most `d` that vanish at a generic point. -/
theorem le_saturation_span_vanishingForms (hx : IsGenericZero I x) :
    I ≤ saturation (Ideal.span (vanishingForms K d x)) :=
  have equations : {g | g ∈ I ∧ g.IsHomogeneous d} ⊆ vanishingForms K d x :=
    fun g ⟨mem, form⟩ ↦ ⟨⟨d, le_rfl, form⟩, (hx.1 g d form).1 mem⟩
  fun _ hf l ↦ (hI.eq_saturation.le hf l).imp fun _ ↦ (Ideal.span_mono equations ·)

variable [CharZero K]

/-- In characteristic zero the variety has a generic point `x`, with a function field `R` in which
`K` is algebraically closed. -/
theorem exists_isGenericZero :
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R),
    IsGenericZero I x ∧ IsIntegrallyClosedIn K R := by
  -- Over the algebraic closure `C` the saturation `P` of the ideal is prime, so it is the ideal of
  -- a point `ξ`. Divide `ξ` by one of its coordinates.
  let C := AlgebraicClosure K
  let P := saturation (I.map (map (algebraMap K C)))
  have : P.IsPrime := hI.isPrime
  obtain ⟨Ω, _, _, ξ, -, ker_eq⟩ := P.exists_ker_aeval_eq
  algebraize [(algebraMap C Ω).comp (algebraMap K C)]
  have generic (f : MvPolynomial (Fin N) K) : aeval ξ f = 0 ↔ f ∈ I := by
    rw [← map_mem_saturation_iff hI C, ← aeval_map_algebraMap C]
    exact SetLike.ext_iff.1 ker_eq _
  obtain ⟨l, ne : ξ l ≠ 0⟩ :=
    Function.ne_iff.1 (ne_zero_of_mem_iff_aeval_eq_zero hI fun f _ _ ↦ (generic f).symm)
  let R := IntermediateField.adjoin K (range fun i ↦ ξ i / ξ l)
  let x (i : Fin N) : R := ⟨ξ i / ξ l, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have equations (f : MvPolynomial (Fin N) K) (m : ℕ) (hf : f.IsHomogeneous m) :
      f ∈ I ↔ aeval x f = 0 := by
    have value : R.val (aeval x f) = aeval ξ f / ξ l ^ m :=
      (comp_aeval_apply ..).trans (hf.aeval_div ..)
    simp [← map_eq_zero R.val, value, ne, generic]
  have top : IntermediateField.adjoin K (range x) = ⊤ :=
    IntermediateField.adjoin_range_coord_eq_top K _
  have birational : IsBirationalSystem K (range x) :=
    .of_one_mem ⟨l, Subtype.ext (div_self ne)⟩ top
  refine ⟨R, _, _, x, ⟨equations, isBirationalSystem_range_iff.1 birational⟩,
    .of_forall_specializesOver_conjugate C R.val top fun g ↦ ?_⟩
  -- It remains to see that each `K`-conjugate of `x` is a specialization of `x` over `C`. The
  -- conjugate `g ∘ ξ` is a zero of `I` and not of the variable, so it is a zero of `P`.
  have zero (f) (hf : f ∈ I) : aeval (g ∘ ξ) (map (algebraMap K C) f) = 0 := by
    rw [aeval_map_algebraMap]
    exact SpecializesOver.algHom_comp ξ g f ((generic f).2 hf)
  have conjugate : SpecializesOver C ξ (g ∘ ξ) := fun f hf ↦
    aeval_eq_zero_of_X_pow_mul_mem (Ideal.map_le_iff_le_comap.2 zero) (by simpa)
      (ker_eq.le hf l)
  have affine : SpecializesOver C (fun i ↦ ξ i / ξ l) fun i ↦ g (ξ i) / g (ξ l) := by
    simpa using conjugate.aeval_div X (fun _ ↦ X l) (by simp [ne])
  simpa [Function.comp_def, x] using affine

variable (hx : IsGenericZero I x)
include hx

/-- In characteristic zero the function field has transcendence degree at least `n`. -/
theorem le_trdeg_of_isGenericZero : n ≤ Algebra.trdeg K R := by
  -- The point `x` is a zero of `I`. Its tangent space has an echelon basis with `n + 1` pivots `τ`.
  have x_ne := ne_zero_of_mem_iff_aeval_eq_zero hI hx.1
  obtain ⟨l, ne : x l ≠ 0⟩ := Function.ne_iff.1 x_ne
  have zero (f) (hf : f ∈ I) : aeval x f = 0 :=
    aeval_eq_zero_of_X_pow_mul_mem (Ideal.span_le.2 fun _ ↦ And.right) ne.isUnit
      (le_saturation_span_vanishingForms hI hx hf l)
  obtain ⟨E⟩ := (zariskiTangentSpace (R := K) I x).nonempty_echelonBasis
  let σ := (finSuccEquiv n).symm.trans <| finCongr
    (finrank_zariskiTangentSpace_of_hasTangentDimension hI.hasTangentDimension x_ne zero).symm
  let τ := E.pivot ∘ σ
  -- These coordinates have no homogeneous relation, because the partial derivatives of such a
  -- relation are again relations.
  let IsRelation (Q : MvPolynomial _ K) := (∃ e, Q.IsHomogeneous e) ∧ aeval (x ∘ τ) Q = 0
  have stable (i Q) : IsRelation Q → IsRelation (pderiv i Q) := fun ⟨⟨e, form⟩, root⟩ ↦ by
    have equation : rename τ Q ∈ I := by rwa [hx.1 _ e form.rename_isHomogeneous, aeval_rename]
    have kills : derivAlong x (E.row (σ i)) (rename τ Q) = 0 :=
      E.mem _ _ equation (zero _ equation)
    rw [derivAlong_rename] at kills
    exact ⟨⟨_, form.pderiv⟩, by simpa [derivAlong_apply, τ, E.row_pivot] using kills⟩
  have free {Q e} (form : Q.IsHomogeneous e) (root : aeval (x ∘ τ) Q = 0) : Q = 0 :=
    eq_zero_of_pderiv_stable stable (by simp [IsRelation]) ⟨⟨e, form⟩, root⟩
  -- So their `n` ratios are algebraically independent.
  have base : x (τ none) ≠ 0 := by simpa using mt (free (isHomogeneous_X K none))
  have ratios : AlgebraicIndependent K fun i ↦ x (τ (some i)) / x (τ none) :=
    (algebraicIndependent_div_iff (y := x ∘ τ) base).2 @free
  simpa using ratios.cardinalMk_le_trdeg

/-- In characteristic zero the local rings of the variety with generic point `x` are étale over `n`
of the affine coordinates: `x` gives a smooth model of its function field. -/
theorem isSmoothModel_of_isGenericZero : IsSmoothModel K n x :=
  -- The equations of degree at most `d` satisfy the Jacobian criterion.
  have equations : IsSmoothSystem (n + 1) (vanishingForms K d x) :=
    (isSmoothSystem_of_hasTangentDimension hI.hasTangentDimension).of_X_pow_mul_mem_span
      (le_saturation_span_vanishingForms hI hx)
  isSmoothModel_of_isSmoothSystem equations
    (ne_zero_of_mem_iff_aeval_eq_zero hI hx.1) (isBirationalSystem_range_iff.2 hx.2)
    (le_trdeg_of_isGenericZero hI hx)

end Variety

end FunctionField
