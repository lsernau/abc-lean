import Definitions.Size.Coefficients
import Lib.Definable.SmallSet
import Lib.Optimal.Complexity.Small

/-!
# Integer equations and equations with algebraic coefficients

This file translates between two measures of equations, for the Zilber–Pink theorems with heights,
pure and mixed. `Q` is a set `Q.carrier` with homogeneous coordinates (`QuasiProjectiveModel`),
such as a hermitian domain with automorphic forms; `Q.cone V` is the affine cone over the image of
`V`.

* *Integer size* `R`, the measure of `Definitions.Size.Coefficients`: integer polynomials of degree
  and coefficients at most `R` (`SizeAtMost`) in the coordinates and one algebraic number, itself a
  root of such a polynomial (`IsCutOutOfSize`, `IsLocallyClosedOfSize`).
* *Size* `g`, the logarithmic measure of the proof: complex polynomials of degree at most `g`
  (`HasEquationsOfSize`, `QuasiProjectiveModel.SizeLE`) whose coefficients are *of size* `g`, that
  is, roots of nonzero integer polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`
  (`Size.smallPolyRoots`).

Take a growth scale with `σ r ≤ σ.dim (r + 1)` for all `r` (`Absorbs id`), so that
`2 ^ σ s ≤ σ (s + 2)`, and at most `σ s` coordinates.
Substituting the algebraic number turns integer size `R` into size `σ (R + s + 23)`
(`IsCutOutOfSize.hasEquationsOfSize`), and for `Q` itself, with at most `s` coordinates, `s` into
`σ (s + 23)` (`IsLocallyClosedOfSize.sizeLE`). Conversely, size `σ s` gives integer size
`σ (s + 138)`: take a primitive element for all numbers of size `σ s` and clear denominators.
-/

open MvPolynomial Set

variable {A κ : Type} {σ : GrowthScale} {s R R' : ℕ} {ζ : ℂ} {Q : QuasiProjectiveModel A}
    {V : Set A}

theorem MvPolynomial.SizeAtMost.mono {P : MvPolynomial κ ℤ} (h : SizeAtMost R P) (le : R ≤ R') :
    SizeAtMost R' P :=
  ⟨h.1.trans le, fun m => (h.2 m).trans (mod_cast le)⟩

/-- An integer polynomial in at most `σ s` variables, of degree and coefficients at most `σ s`,
has degree at most `σ (s + 2)` and `ℓ¹`-norm at most `2 ^ σ (s + 2)`. -/
theorem MvPolynomial.SizeAtMost.polySizeLE [Fintype κ] {P : MvPolynomial κ ℤ}
    (h : SizeAtMost (σ s) P) (card_le : Fintype.card κ ≤ σ s) : Size.PolySizeLE (σ (s + 2)) P := by
  have mem : P ∈ Size.smallPolysOver (σ (s + 2)) ∅ κ :=
    Size.mem_smallPolysOver_of_coeff card_le h.1 fun m =>
      Size.intCast_mem_smallPolyValues (R := ℤ)
      (GrowthScale.le_two_pow_of_le (by zify; exact h.2 m))
  simpa [Size.smallPolysOver, Size.mem_smallPolyValues_range_X] using mem

/-- An integer polynomial of degree at most `σ s` and `ℓ¹`-norm at most `2 ^ σ s` has degree and
coefficients at most `σ (s + 2)`. -/
theorem MvPolynomial.SizeAtMost.of_polySizeLE (hσ : σ.Absorbs id) {P : MvPolynomial κ ℤ}
    (h : Size.PolySizeLE (σ s) P) : SizeAtMost (σ (s + 2)) P := by
  refine .mono (R := 2 ^ σ s) ⟨h.1.trans Nat.lt_two_pow_self.le, fun m => ?_⟩
    (hσ.le_of_le_two_pow le_rfl)
  simpa using Int.ofNat_le.2 (h.natAbs_coeff_le m)

/-- A root of a nonzero integer polynomial of degree and coefficients at most `R` is one for every
larger bound. -/
theorem AlgebraicOfSize.mono (h : AlgebraicOfSize R ζ) (le : R ≤ R') : AlgebraicOfSize R' ζ :=
  h.imp fun _ ⟨ne_zero, size, root⟩ => ⟨ne_zero, size.mono le, root⟩

/-- A root of a nonzero integer polynomial of degree and coefficients at most `σ s` is an
algebraic number of size `σ (s + 2)`. -/
theorem AlgebraicOfSize.mem_smallPolyRoots (h : AlgebraicOfSize (σ s) ζ) :
    ζ ∈ Size.smallPolyRoots (σ (s + 2)) (∅ : Set ℂ) :=
  Size.mem_smallPolyRoots_iff_hasSmallRelation.2 <| Size.hasSmallRelation_empty_iff.2 <|
    h.imp fun _ ⟨ne_zero, size, root⟩ => ⟨ne_zero, size.polySizeLE (σ.one_le s), root⟩

/-- An algebraic number of size `σ s` is a root of a nonzero integer polynomial of degree and
coefficients at most `σ (s + 2)`. -/
theorem AlgebraicOfSize.of_mem_smallPolyRoots (hσ : σ.Absorbs id)
    (h : ζ ∈ Size.smallPolyRoots (σ s) (∅ : Set ℂ)) :
    AlgebraicOfSize (σ (s + 2)) ζ :=
  (Size.hasSmallRelation_empty_iff.1 (Size.mem_smallPolyRoots_iff_hasSmallRelation.1 h)).imp
    fun _ ⟨ne_zero, bounded, root⟩ => ⟨ne_zero, .of_polySizeLE hσ bounded, root⟩

variable (ζ) in
/-- The ring map `ℤ[T, x] → ℂ[x]` that puts `ζ` for the extra variable `T` (indexed by `none`) and
fixes the coordinates `x`. It turns an integer equation into one with coefficients in `ℤ[ζ]`. -/
noncomputable abbrev MvPolynomial.substituteNone :
    MvPolynomial (Option κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ :=
  aeval fun o => o.elim (C ζ) X

/-- There are an algebraic number `η` and integer polynomials `P(T, x)` such that `V` is the common
zero set of the `P(η, x)` on `Q`. The `P` and a nonzero integer polynomial with root `η` have degree
and coefficients at most `R`. -/
protected abbrev QuasiProjectiveModel.IsCutOutOfSize (Q : QuasiProjectiveModel A) (R : ℕ)
    (V : Set A) : Prop :=
  IsCutOutOfSize Q.carrier (Q.cone {·}) R V

variable (hσ : σ.Absorbs id)
include hσ

/-! ### From integer equations to small coefficients -/

/-- Let `P` and an equation of `ζ` have degree and coefficients at most `R ≤ σ s`, with at most
`σ s` coordinates. Then `P(ζ, x)` has degree and coefficients of size at most `σ (s + 23)`. -/
theorem MvPolynomial.SizeAtMost.substitute [Fintype κ] {P : MvPolynomial (Option κ) ℤ}
    (h : SizeAtMost R P) (hζ : AlgebraicOfSize R ζ) (hR : R ≤ σ s)
    (card_le : Fintype.card κ ≤ σ s) :
    (substituteNone ζ P).AlgebraicSizeLE (σ (s + 23)) := by
  have bounded : Size.PolySizeLE (σ (s + 1 + 2)) P :=
    (h.mono (by small)).polySizeLE (by simpa using GrowthScale.add_le card_le (σ.one_le s))
  have root : ζ ∈ Size.smallPolyRoots (σ (s + 3)) ∅ :=
    Size.mem_smallPolyRoots_of_le (hζ.mono hR).mem_smallPolyRoots (by omega)
  have over_ζ : substituteNone ζ P ∈ Size.smallPolysOver (σ (s + 3)) {ζ} κ :=
    Size.mem_smallPolysOver_singleton.2 ⟨P, bounded, rfl⟩
  exact Size.algebraicSizeLE_of_mem_smallPolysOver hσ
    (Size.smallPolysOver_mono le_rfl (singleton_subset_iff.2 root) over_ζ)

/-- **From integer to algebraic coefficients.** With at most `σ s` coordinates, a set with equations
of integer size `R`, over some `ℤ[η]`, has equations whose degrees and coefficients have size at
most `σ (R + s + 23)`. No bound on `R` is assumed; it enters the index because `R ≤ σ R`. -/
theorem QuasiProjectiveModel.IsCutOutOfSize.hasEquationsOfSize (hV : Q.IsCutOutOfSize R V)
    (card_le : Fintype.card Q.κ ≤ σ s) : Q.HasEquationsOfSize (σ (R + s + 23)) V := by
  obtain ⟨η, root, 𝓔, size, rfl⟩ := hV
  refine ⟨substituteNone η '' 𝓔, forall_mem_image.2 fun P hP => (size P hP).substitute hσ root
    (le_self_add.trans σ.strictMono.le_apply) (σ.le_size_of_level_le card_le le_add_self), ?_⟩
  simp only [QuasiProjectiveModel.zeroSet, mem_vanishingIdeal_iff, aeval_eq_eval, forall_mem_image,
    eval_aeval_optionElim]

/-- **From integer to algebraic coefficients, for `Q` itself.** Let `Q` have at most `s`
coordinates, and let the affine cone over its image be given by equations and inequations over
`ℤ[ζ]`. Let these and an equation of `ζ` have degree and integer coefficients at most `s`.
Then the cone is given by equations and inequations of degree at most `σ (s + 23)` with algebraic
coefficients of that size (`QuasiProjectiveModel.SizeLE`). -/
theorem IsLocallyClosedOfSize.sizeLE (h : IsLocallyClosedOfSize s ζ (Q.cone Q.carrier))
    (hζ : AlgebraicOfSize s ζ) (card_le : Fintype.card Q.κ ≤ s) : Q.SizeLE (σ (s + 23)) := by
  have le : s ≤ σ s := σ.strictMono.le_apply
  replace card_le := card_le.trans le
  -- Put `ζ` into the equations and inequations. This keeps their values.
  obtain ⟨𝓔, 𝓧, size, cone_eq⟩ := h
  have small : ∀ F ∈ substituteNone ζ '' 𝓔 ∪ substituteNone ζ '' 𝓧,
      F.AlgebraicSizeLE (σ (s + 23)) := by
    rw [← image_union, forall_mem_image]
    exact fun P hP => (size P hP).substitute hσ hζ le card_le
  refine ⟨card_le.trans (by small), _, _, small, ?_⟩
  simpa only [forall_mem_image, exists_mem_image, eval_aeval_optionElim] using cone_eq

/-! ### From small coefficients to integer equations -/

variable (hR : σ (s + 138) ≤ R)
include hR

/-- **One algebraic number serves all small coefficients.** Let `R ≥ σ (s + 138)`. There is an
algebraic number `ζ` of integer size `R` such that `ℚ(ζ)` contains the algebraic numbers of size
`σ s`, with this property. A polynomial in at most `σ s` variables, of degree and coefficients of
size `σ s`, has the same zeros as an integer polynomial in `ζ` and the variables, of degree and
coefficients at most `R`. -/
theorem exists_sizeAtMost_aeval_eq_zero_iff [Fintype κ] (card_le : Fintype.card κ ≤ σ s) :
    ∃ ζ, AlgebraicOfSize R ζ ∧ Size.smallPolyRoots (σ s) ∅ ⊆
      (IntermediateField.adjoin ℚ {ζ} : Set ℂ) ∧
      ∀ F : MvPolynomial κ ℂ, F.AlgebraicSizeLE (σ s) →
        ∃ P : MvPolynomial (Option κ) ℤ, SizeAtMost R P ∧
          ∀ x, aeval (fun o => o.elim ζ x) P = 0 ↔ eval x F = 0 := by
  -- Take a primitive element `ζ`, of size `σ t`.
  obtain ⟨ζ, hζ, -, generates⟩ := Size.exists_isIntegral_smallPolyRoots_subset_adjoin (s := s) hσ
  set t := s + 70
  -- The few numbers of size `σ s` are quotients of small elements of `ℤ[ζ]`. Let `c` be a common
  -- denominator.
  set K := Size.smallPolyRoots (σ s) (∅ : Set ℂ)
  have quotient (a : K) : a.1 ∈ Size.smallFractions (σ (t + 62)) {ζ} :=
    Size.mem_smallFractions_of_mem_adjoin_simple hζ (Size.mem_smallPolyRoots_of_le a.2 le_self_add)
      (generates a.2)
  obtain ⟨finite, few⟩ : K.Finite ∧ K.ncard ≤ σ (s + 6) :=
    Size.ncard_le_of_subset_smallPolyRoots hσ Set.finite_empty (by simp) subset_rfl
  have := finite.fintype
  obtain ⟨c, -, unit : IsUnit c, clears⟩ := Size.exists_common_denom (I := .univ)
    (g' := σ (t + 64)) (fun a _ => quotient a) (by simpa using by small)
  refine ⟨ζ, (AlgebraicOfSize.of_mem_smallPolyRoots hσ hζ).mono ((σ.mono (by omega)).trans hR),
    generates, fun F hF => ?_⟩
  -- So `c • F` is the value at `T = ζ` of a small integer polynomial `P`.
  rw [AlgebraicSizeLE, degreeLEOver_iff Size.zero_mem_smallPolyRoots] at hF
  have cleared : c • F ∈ Size.smallPolysOver (σ (t + 64 + 2)) {ζ} κ :=
    Size.mem_smallPolysOver_of_coeff (by small) ((totalDegree_smul_le _ F).trans (by small [hF.1]))
      fun m => clears ⟨_, hF.2 m⟩ (by simp)
  obtain ⟨P, bounded, hP : substituteNone ζ P = c • F⟩ :=
    Size.mem_smallPolysOver_singleton.1 cleared
  exact ⟨P, .mono (.of_polySizeLE hσ bounded) hR,
    fun x => by simp [← eval_aeval_optionElim, hP, unit.ne_zero]⟩

/-- **From algebraic to integer coefficients, for `Q` itself.** Let `Q` have size `σ s`
(`QuasiProjectiveModel.SizeLE`) and let `R ≥ σ (s + 138)`. Then the affine cone over the image of
`Q` has equations and inequations over some `ℤ[ζ]`; they and an equation of `ζ` have degree and
integer coefficients at most `R`, and `ℚ(ζ)` contains the algebraic numbers of size `σ s`. -/
theorem exists_isLocallyClosedOfSize (size : Q.SizeLE (σ s)) :
    ∃ ζ, AlgebraicOfSize R ζ ∧ Size.smallPolyRoots (σ s) ∅ ⊆
      (IntermediateField.adjoin ℚ {ζ} : Set ℂ) ∧
      IsLocallyClosedOfSize R ζ (Q.cone Q.carrier) := by
  obtain ⟨ζ, algebraic, generates, integral⟩ :=
    exists_sizeAtMost_aeval_eq_zero_iff hσ hR size.card_le
  obtain ⟨𝓔, 𝓧, small, cone_eq⟩ := size.locallyClosed
  -- Take the integer forms `P F` of the equations and inequations. They have the same zeros.
  choose! P size_P zero_iff using fun F hF => integral F (small F hF)
  have same {𝒢} (subset : 𝒢 ⊆ 𝓔 ∪ 𝓧) (x) :
      (∀ E ∈ P '' 𝒢, aeval (fun o => o.elim ζ x) E = 0) ↔ ∀ F ∈ 𝒢, eval x F = 0 :=
    forall_mem_image.trans (forall₂_congr fun F hF => zero_iff F (subset hF) x)
  refine ⟨ζ, algebraic, generates, P '' 𝓔, P '' 𝓧, by rwa [← image_union, forall_mem_image], ?_⟩
  -- Some member of a family is not zero if and only if not all are zero.
  simp only [cone_eq, ← not_imp, ← not_forall, same subset_union_left, same subset_union_right]

variable (card_le : Fintype.card Q.κ ≤ σ s)
include card_le

/-- **From algebraic to integer coefficients.** With at most `σ s` coordinates, a set whose
equations have degrees and coefficients of size `σ s` has equations of integer size `R`, over some
`ℤ[η]`, for any `R ≥ σ (s + 138)`. -/
theorem QuasiProjectiveModel.IsCutOutOfSize.of_hasEquationsOfSize
    (hV : Q.HasEquationsOfSize (σ s) V) : Q.IsCutOutOfSize R V := by
  obtain ⟨ξ, algebraic, -, integral⟩ := exists_sizeAtMost_aeval_eq_zero_iff hσ hR card_le
  obtain ⟨𝒢, small, rfl⟩ := hV
  choose! P size zero_iff using integral
  refine ⟨ξ, algebraic, P '' 𝒢, forall_mem_image.2 fun F hF => size F (small F hF), ?_⟩
  simp +contextual only [QuasiProjectiveModel.zeroSet, mem_vanishingIdeal_iff, aeval_eq_eval,
    forall_mem_image, zero_iff, small]
