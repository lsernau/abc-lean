import Lib.CommAlg.Localization.UnitIn
import Lib.Elimination.Ideal.ProjectiveNullstellensatz
import Lib.Elimination.Polynomial.Support
import Lib.Elimination.Specialization.Evaluation
import Lib.Polynomial.Derivative.Directional
import Lib.Polynomial.Homogeneous.Form
import Lib.Projective.Smooth.System

/-!
# Smoothness is an open condition

This file certifies the smoothness of a system of forms by one integer polynomial of bounded size in
its coefficients. The forms `y i` have degree `d` in `N` variables, and `y i α` is the coefficient
at the monomial `α`. They are a smooth system if their Zariski tangent space has dimension at most
`t` at each nonzero common zero over each field. A discriminant is an integer polynomial `Δ` in the
coefficients such that `y` is a smooth system whenever `Δ(y)` is a unit.

At a smooth system over a local ring some discriminant is a unit, and its degree and coefficients
are bounded in terms of `N + d` by a term `σ s` of a fast-growing sequence
(`DefinesSmoothSystem.exists_isDiscriminant`). It is a maximal minor of Macaulay's matrix of the
forms and their Jacobian minors, which have no nonzero common zero. So a finite smooth system over
a field is smooth over each subring that contains a certain finite set, and over a number field it
has good reduction at almost all primes
(`DefinesSmoothSystem.eventually_definesSmoothSystemOver`). The files on hypersurfaces and on
integral models use these results.

Reference: resultants: Macaulay, Some formulae in elimination, 1902; openness of smoothness:
Grothendieck, EGA IV, 1964–67.
-/

open MvPolynomial Size Set IsLocalRing Function

namespace FunctionField

variable {A B K L κ : Type} [CommRing A] [CommRing B] [Field K] [Field L] {N t d : ℕ}
  {S : Type} [SetLike S K] [SubringClass S K] {R : S} {O : ValuationSubring K}
  {U : ValuationSubring L} {y : κ → Form K N d} {Δ : MvPolynomial (κ × Exponent N d) ℤ}

variable (t) in
/-- The forms `y i` of degree `d` are a smooth system: their Zariski tangent space has dimension at
most `t` at each nonzero common zero over each field. For one form and `t = N - 1` this says that
the hypersurface is smooth. -/
def DefinesSmoothSystem (y : κ → Form A N d) : Prop := IsSmoothSystem t (range fun i ↦ (y i).poly)

/-- Smoothness is preserved by base change along a ring homomorphism. -/
theorem DefinesSmoothSystem.comp {y : κ → Form A N d} (smooth : DefinesSmoothSystem t y)
    (φ : A →+* B) : DefinesSmoothSystem t (φ ∘ y ·) := by
  simpa only [← range_comp', Form.map_poly] using! smooth.map φ

variable (t R y) in
/-- The forms `y i` have coefficients in the subring `R` of the field and are a smooth system over
`R`. For a valuation ring they are then smooth over the residue field: good reduction in the given
coordinates. -/
structure DefinesSmoothSystemOver : Prop where
  /-- The coefficients lie in `R`. -/
  apply_mem (i α) : y i α ∈ R
  /-- The forms, with coefficients in `R`, are a smooth system. -/
  smooth : DefinesSmoothSystem t fun i α ↦ (⟨y i α, apply_mem i α⟩ : R)

/-- The image of a smooth system over `A` under `φ : A → L` is smooth over every valuation ring of
`L` that contains the image of `A`. -/
theorem DefinesSmoothSystem.isSmoothOver {y : κ → Form A N d} (smooth : DefinesSmoothSystem t y)
    {φ : A →+* L} (mem : ∀ a, φ a ∈ U) :
    DefinesSmoothSystemOver t U (φ ∘ y ·) :=
  ⟨fun _ _ ↦ mem _, smooth.comp (φ.codRestrict U mem)⟩

/-- A system that is smooth over `O` stays smooth over a valuation ring of a larger field that
contains `O`. -/
theorem DefinesSmoothSystemOver.comp (hy : DefinesSmoothSystemOver t O y) (φ : K →+* L)
    (maps : ∀ a ∈ O, φ a ∈ U) :
    DefinesSmoothSystemOver t U (φ ∘ y ·) :=
  hy.smooth.isSmoothOver (φ := φ.comp O.subtype) fun a ↦ maps a a.2

/-- A system that is smooth over a valuation ring is smooth over the field. -/
theorem DefinesSmoothSystemOver.isSmooth (hy : DefinesSmoothSystemOver t O y) :
    DefinesSmoothSystem t y :=
  hy.smooth.comp O.subtype

variable (t Δ) in
/-- The integer polynomial `Δ` in the coefficients is a discriminant: a system of forms over any
ring is smooth if the value of `Δ` at it is a unit. Unlike for the classical discriminant of a
form, the converse is not required. -/
def IsDiscriminantOf : Prop :=
  ∀ {B : Type} [CommRing B] {y : κ → Form B N d},
    IsUnit (aeval (uncurry y) Δ) → DefinesSmoothSystem t y

theorem isUnit_aeval_iff {y : κ × Exponent N d → R} :
    IsUnit (aeval y Δ) ↔ IsUnitIn R (aeval (fun l ↦ (y l : K)) Δ) :=
  isUnitIn_iff_isUnit.symm.trans
    (.of_eq (congrArg _ (comp_aeval_apply y (SubringClass.subtype R).toIntAlgHom Δ)))

/-- A system with coefficients in a subring `R` of a field is smooth over `R` if the value of a
discriminant at it is nonzero with inverse in `R`. -/
theorem IsDiscriminantOf.definesSmoothSystemOver (hΔ : IsDiscriminantOf t Δ)
    (mem : ∀ i α, y i α ∈ R) (ne : aeval (uncurry y) Δ ≠ 0)
    (inv_mem : (aeval (uncurry y) Δ)⁻¹ ∈ R) : DefinesSmoothSystemOver t R y where
  apply_mem := mem
  smooth := hΔ (isUnit_aeval_iff.2 ⟨ne, eval₂_mem (by simp) fun _ ↦ mem _ _, inv_mem⟩)

/-- **Smoothness is an open condition, with bounds.** Let the forms `y i` of degree `d` in `N`
variables over a local ring be a smooth system. Then some discriminant `Δ` is a unit
at `y`. If `N + d ≤ σ s`, for a fast-growing sequence `σ` (`GrowthScale`, with `σ.Absorbs id`), then
`Δ` has degree at most `σ (s + 30)` and `ℓ¹`-norm at most `2 ^ σ (s + 30)`. The number `30` is a
crude count of the operations that build `Δ`. -/
theorem DefinesSmoothSystem.exists_isDiscriminant [IsLocalRing A] {y : κ → Form A N d}
    (smooth : DefinesSmoothSystem t y) :
    ∃ Δ, IsDiscriminantOf t Δ ∧ IsUnit (aeval (uncurry y) Δ) ∧
      ∀ {σ : GrowthScale} {s : ℕ}, σ.Absorbs id → N + d ≤ σ s → PolySizeLE (σ (s + 30)) Δ := by
  -- The singular points are the common zeros of the list `g` of the universal forms `G` and their
  -- minors of size `c`. Take the determinant of Macaulay's matrix of `g`.
  let c := Fintype.card (Fin N) - t
  let G (i : κ) := Form.poly fun α : Exponent N d ↦ (X (i, α) : MvPolynomial _ ℤ)
  let g : κ ⊕ (Fin c → κ) × (Fin c → Fin N) → _ := Sum.elim G fun (I, J) ↦ jacobianMinor G I J
  have smooth_iff {B : Type} [CommRing B] (u : κ → Form B N d) : DefinesSmoothSystem t u ↔
      ∀ (F : Type) [Field F] (χ : B →+* F) p,
      (∀ j, eval₂ (χ.comp (aeval (uncurry u)).toRingHom) p (g j) = 0) → p = 0 := by
    -- The forms `u i` are the universal ones evaluated at `u`.
    have fibre (i) : (u i).poly = (G i).map (aeval (uncurry u)).toRingHom := by
      simp [G, Form.map_poly, comp_def]
    -- By the Jacobian criterion, no nonzero point is a zero of all the forms and all the minors.
    rw [DefinesSmoothSystem, funext fibre, isSmoothSystem_range_iff]
    simp only [← map_jacobianMinor, eval₂_map, g, c, Sum.forall, Prod.forall, Sum.elim_inl,
      Sum.elim_inr, and_imp]
  -- The forms have degree `d` and the minors `c (d - 1)`.
  have hG (i) : (G i).IsHomogeneous d := Form.isHomogeneous_poly _
  have hg : ∀ j, ∃ m ≤ (c + 1) * d, (g j).IsHomogeneous m := by
    rintro (i | ⟨I, J⟩)
    · exact ⟨d, by nlinarith, hG i⟩
    · have minor : (jacobianMinor G I J).IsHomogeneous (c * (d - 1)) := by
        simpa [jacobianMinor] using! isHomogeneous_det_of_rows
          (N := (Derivation.jacobian pderiv G).submatrix I J) fun i _ ↦ (hG (I i)).pderiv
      exact ⟨c * (d - 1), by nlinarith [d.sub_le 1], minor⟩
  -- At `y` the `g j` have no nonzero common zero over the algebraic closure of the residue field.
  -- So by the effective Nullstellensatz a Macaulay determinant in degree `m` is not zero there.
  let ι := algebraMap (ResidueField A) (AlgebraicClosure (ResidueField A))
  let φ := (ι.comp (residue A)).comp (aeval (R := ℤ) (uncurry y)).toRingHom
  have no_zero : ∀ p, (∀ j, eval₂ φ p (g j) = 0) → p = 0 := (smooth_iff y).1 smooth _ _
  let m := ((N + 1) * ((c + 1) * d + 2)) ^ (N + 1)
  obtain ⟨M : Matrix (Exponent N m) (Exponent N m) _, entries, det_ne, vanishes⟩ :=
    exists_macaulay_det_ne_zero (e := m) φ hg no_zero (by simp [m])
  have residue_ne : residue A (aeval (uncurry y) M.det) ≠ 0 := ne_zero_of_map (f := ι) det_ne
  refine ⟨M.det, fun unit ↦ ?smooth, (residue_ne_zero_iff_isUnit _).1 residue_ne,
    fun {σ s} hσ size ↦ mem_smallPolyValues_range_X.1 ?small⟩
  case smooth =>
    -- A singular point would make the determinant, a unit, vanish.
    refine (smooth_iff _).2 fun F _ χ p zero ↦ ?_
    by_contra ne
    exact (unit.map χ).ne_zero (vanishes _ p ne zero)
  case small =>
    -- The entries of `M` are coefficients of `g`. Each operation costs some steps of the scale, and
    -- `30` leaves room for them all.
    have c_le : c ≤ σ s := by grind [Fintype.card_fin]
    have G_small (i) : G i ∈ smallPolysOver (σ (s + 2)) (range X) (Fin N) :=
      Form.poly_mem_smallPolysOver (by omega) fun α ↦ ⟨_, rfl⟩
    have g_small : ∀ j, g j ∈ smallPolysOver (σ (s + 28)) (range X) (Fin N) := by
      rintro (i | ⟨I, J⟩)
      · exact mem_smallPolyValues_of_le (G_small i) (by omega)
      · exact det_mem_smallPolyValues (by small) fun _ _ ↦
          mem_smallPolyValues_of_le (pderiv_mem_smallPolysOver (G_small _) _) (by omega)
    have degree : N + m ≤ σ (s + 23) := by
      unfold m
      small
    refine det_mem_smallPolyValues (card_exponent_le hσ degree) fun a b ↦ ?_
    obtain zero | ⟨j, α, eq⟩ := entries a b
    · exact zero ▸ zero_mem_smallPolyValues
    · exact eq ▸ coeff_mem_smallPolyValues (g_small j) α

/-- At a system that is smooth over the valuation ring `O` some discriminant is a unit of `O`. It
has size `σ (s + 30)` if `N + d ≤ σ s`, for a scale with `σ.Absorbs id`. -/
theorem DefinesSmoothSystemOver.exists_isDiscriminant (hy : DefinesSmoothSystemOver t O y) :
    ∃ Δ, IsDiscriminantOf t Δ ∧ IsUnitIn O (aeval (uncurry y) Δ) ∧
      ∀ {σ : GrowthScale} {s : ℕ}, σ.Absorbs id → N + d ≤ σ s → PolySizeLE (σ (s + 30)) Δ := by
  simpa only [isUnit_aeval_iff] using! hy.smooth.exists_isDiscriminant

section Small

variable {σ : GrowthScale} {s : ℕ} (hσ : σ.Absorbs id) (size : N + d ≤ σ s)
include size

/-- **Smoothness is decided by small quotients.** Let `y'` over `L` and `y` over `K` be two systems
of forms of degree `d` in `N` variables, and let `U ⊆ L` and `O ⊆ K` be valuation rings. Let the
finite set `G ⊆ L × K` contain all pairs `(y' i α, y i α)` of coefficients. Evaluate integer
polynomials at the left and at the right entries of `G`: suppose that they vanish on both sides or
on neither, and that a quotient of two of them lies in `O` whenever it lies in `U`
(`PreservesIntegrality`). If `y'` is smooth over `U`, then `y` is smooth over `O`. Only polynomials
of degree and logarithmic height at most `σ (s + 30)`, the size of a discriminant, are needed; `σ`
is a fast-growing sequence with `σ.Absorbs id` and `N + d ≤ σ s`. -/
theorem DefinesSmoothSystemOver.of_preservesIntegrality {G : Set (L × K)} {y' : κ → Form L N d}
    (smooth : DefinesSmoothSystemOver t U y') (keeps : PreservesIntegrality σ (s + 30) U O G)
    (matched : ∀ i α, (y' i α, y i α) ∈ G) : DefinesSmoothSystemOver t O y := by
  -- The coefficients and the inverse of a discriminant `Δ` are small quotients. They are integral
  -- for `y'`, so they are integral for `y`.
  obtain ⟨Δ, hΔ, unit, bounded⟩ := smooth.exists_isDiscriminant
  let value := (aeval (uncurry y') Δ, aeval (uncurry y) Δ)
  have discriminant : value ∈ smallPolyValues (σ (s + 30)) G :=
    (bounded keeps.absorbs size).aeval_mem_smallPolyValues_pairs fun _ ↦ matched _ _
  have inverse : value⁻¹ ∈ smallFractions (σ (s + 30)) G :=
    keeps.sameSmallRelations.inv_mem_smallFractions (by small)
  have integral (i α) : y i α ∈ O :=
    keeps.mem (y' i α, y i α) (by small [matched i α]) (smooth.apply_mem i α)
  have ne_zero : value.2 ≠ 0 := (keeps.sameSmallRelations _ discriminant).not.1 unit.ne_zero
  exact hΔ.definesSmoothSystemOver integral ne_zero (keeps.mem _ inverse unit.inv_mem)

variable [Finite κ] {W : Set K} (small : ∀ i α, y i α ∈ smallPolyRoots (σ s) W)
include hσ small

/-- **Smoothness is open**: it passes from the values of the coefficients to the coefficients. Say
that an element has complexity `g` over `W` (`smallPolyRoots`) if it is a root of some `P(X, c) ≠
0`, with `c` in `W` and `P` over `ℤ` of degree and log height `≤ g`. Let `σ` be a fast-growing
sequence with `σ.Absorbs id` and `N + d ≤ σ s`, let the coefficients of finitely many forms `y i`
have complexity `σ s`, and let the specialization `z` be defined on the elements of complexity
`σ (s + 60)`. If the forms `z ∘ y i` are smooth over `U`, then the forms `y i` are smooth over each
valuation ring `O` that contains the elements of complexity `σ (s + 60)` with values in `U`. -/
theorem DefinesSmoothSystemOver.of_specialization {z : Specialization K L}
    (smooth : DefinesSmoothSystemOver t U (z ∘ y ·))
    (defined : z.IsGenericUpTo (σ (s + 60)) W)
    (mem : ∀ a ∈ smallPolyRoots (σ (s + 60)) W, z a ∈ U → a ∈ O) :
    DefinesSmoothSystemOver t O y := by
  -- The small quotients in `y` are small roots over `W`, so integrality comes back to them.
  have y_small : range (uncurry y) ⊆ smallPolyRoots (σ s) W := range_subset_iff.2 fun _ ↦ small _ _
  have keeps : PreservesIntegrality σ (s + 30) U O (pairs (z ∘ uncurry y) (uncurry y)) :=
    (defined.of_subset_smallPolyRoots hσ y_small).preservesIntegrality hσ fun a ha ↦ mem a <|
      mem_smallPolyRoots_of_subset_smallPolyRoots hσ
        (mem_smallPolyRoots_of_mem_smallFractions ha) y_small
  exact smooth.of_preservesIntegrality size keeps fun i α ↦ mem_range_self (i, α)

/-- **An effective criterion for good reduction.** Let `σ` be a fast-growing sequence with
`σ.Absorbs id` and `N + d ≤ σ s`. A finite smooth system of forms `y` whose coefficients are roots
of size `σ s` over `W` has good reduction at each valuation ring `O` that contains all roots of size
`σ (s + 60)`. -/
theorem DefinesSmoothSystem.definesSmoothSystemOver_of_smallPolyRoots_subset
    (smooth : DefinesSmoothSystem t y) (integral : smallPolyRoots (σ (s + 60)) W ⊆ O) :
    DefinesSmoothSystemOver t O y :=
  -- Specialize along the identity of `K`, with the trivial valuation ring on the side of the
  -- values.
  have generic : DefinesSmoothSystemOver t (⊤ : ValuationSubring K) y :=
    smooth.isSmoothOver (φ := .id K) fun _ ↦ trivial
  generic.of_specialization (z := .ofRingHom (.id K)) hσ size small (subset_univ _)
    fun _ root _ ↦ integral root

end Small

/-- A system over a field that is smooth over an extension field is smooth. -/
theorem DefinesSmoothSystem.of_comp (φ : K →+* L) (smooth : DefinesSmoothSystem t (φ ∘ y ·)) :
    DefinesSmoothSystem t y :=
  have ⟨Δ, hΔ, unit, _⟩ := smooth.exists_isDiscriminant
  hΔ (ne_zero_of_map ((φ.map_aeval (uncurry y) Δ).trans_ne unit.ne_zero)).isUnit

/-- **Spreading out.** A finite smooth system of forms over a field is smooth over every subring
that contains a certain finite set `T`. -/
theorem DefinesSmoothSystem.exists_finset_definesSmoothSystemOver [Finite κ]
    (smooth : DefinesSmoothSystem t y) :
    ∃ T : Finset K, ∀ R : S, ↑T ⊆ (R : Set K) → DefinesSmoothSystemOver t R y := by
  -- Take the coefficients and the inverse of a discriminant.
  obtain ⟨Δ, hΔ, unit, -⟩ := smooth.exists_isDiscriminant
  refine ⟨((finite_range (uncurry y)).insert (aeval (uncurry y) Δ)⁻¹).toFinset, fun R le ↦ ?_⟩
  rw [Finite.coe_toFinset, insert_subset_iff, range_subset_iff] at le
  exact hΔ.definesSmoothSystemOver (fun i α ↦ le.2 (i, α)) unit.ne_zero le.1

open NumberField IsDedekindDomain HeightOneSpectrum in
/-- A finite smooth system of forms over a number field has good reduction at all but finitely many
primes. -/
theorem DefinesSmoothSystem.eventually_definesSmoothSystemOver [NumberField K] [Finite κ]
    (smooth : DefinesSmoothSystem t y) : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      DefinesSmoothSystemOver t v.valuationRing y := by
  obtain ⟨T, spread⟩ := smooth.exists_finset_definesSmoothSystemOver (S := ValuationSubring K)
  exact (T.eventually_all.2 fun a _ ↦ eventually_mem_valuationRing a).mono fun _ ↦ spread _

end FunctionField
