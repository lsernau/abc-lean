import Lib.Padic.Period.Tilt
import Lib.Padic.Ramification.Unramified

/-!
# Witt vectors and the unramified part of a `p`-adic place of `ℂ`

This file identifies the fixed field of inertia at a `p`-adic place with a field of Witt vectors.
The place `v` is an isomorphism `ℂ ≃ ℂ_p`, with valuation ring `v.ring` and residue field
`v.Residue`, an algebraic closure of `𝔽_p`. Write `W` for the Witt vectors of the residue field and
`K` for the fraction field of `W`. Then `W` embeds in `v.ring` (`PadicPlace.ofWitt`), and every
number fixed by inertia lies in the image of `K` (Ax–Sen–Tate, `PadicPlace.mem_range_ofWittField`).
More generally, an `ε`-th root `ϖ` of `p` has `ε` conjugates under inertia
(`PadicPlace.index_stabilizer_of_pow_eq_prime`), and the integers fixed by its stabiliser form
`W[ϖ]`, digit by digit (`PadicPlace.exists_sum_ofWitt_mul_pow_eq`). The residue field lifts to the
tilt, whose fraction field is algebraically closed (`PadicPlace.toTilt`), and Fontaine's map `θ`
turns this lift into the embedding. A map from `W` is determined by its residues, so Frobenius
elements act on `W` by powers of its Frobenius (`PadicPlace.IsFrobeniusPow.map_ofWitt`).

Reference: Serre, Local Fields, 1979; for Ax–Sen–Tate, Le Borgne 2010, introduction.
-/

open IsLocalRing MulAction

noncomputable section

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)

/-! ### The embedding of the Witt vectors -/

/-- The ring `W` of Witt vectors of the residue field of the place: the ring of integers of the
completed maximal unramified extension of `ℚ_p`. -/
abbrev Witt : Type := WittVector p v.Residue

/-- The fraction field `K` of the Witt vectors `W`: the completed maximal unramified extension of
`ℚ_p`. Its image under `ofWittField` is the fixed field of inertia. -/
abbrev WittField : Type := FractionRing v.Witt

open Polynomial in
/-- Two ring homomorphisms from the Witt vectors `W` to the valuation ring are equal if they agree
modulo the maximal ideal. -/
theorem ringHom_ext_of_residue_eq {j j' : v.Witt →+* v.ring}
    (congruent : ∀ a, residue v.ring (j a) = residue v.ring (j' a)) : j = j' := by
  -- The images of a Teichmüller representative are congruent roots of some `X ^ p ^ f - X`. Its
  -- derivative is `-1` modulo the maximal ideal, so they are equal.
  refine WittVector.ringHom_ext fun c ↦ ?_
  obtain ⟨f, pos, fixed⟩ := v.exists_pow_eq_self c
  have root (j : v.Witt →+* v.ring) : eval (j (.teichmuller p c)) (X ^ p ^ f - X) = 0 := by
    simp [← map_pow, fixed]
  refine eq_of_eval_eq_zero_of_not_isUnit_sub (root j) (root j') ?_ ?_
  · simp [← residue_ne_zero_iff_isUnit, congruent]
  · simp [← residue_ne_zero_iff_isUnit, derivative_X_pow, pos.ne']

/-- The residue field lifts to the tilt `O♭` of the valuation ring `O`: for some embedding `i`, the
map `θ ∘ W(i)` from `W` to `O` induces the identity on residue fields. -/
theorem exists_residue_fontaineTheta_map_eq : ∃ i : v.Residue →+* PreTilt v.ring p,
    ∀ a : v.Witt, residue _ (WittVector.fontaineTheta _ p (a.map i)) = a.coeff 0 := by
  -- The residue field is algebraic over `𝔽_p`, so it embeds in the algebraically closed fraction
  -- field of `O♭`. The values are integral, so this is a map `i` to the valuation ring `O♭`.
  let T := PreTilt v.ring p
  let := ZMod.algebra v.Residue p
  let := ZMod.algebra T p
  let e : v.Residue →ₐ[ZMod p] FractionRing T := IsAlgClosed.lift
  have integral (a) : IsIntegral (ZMod p) (e a) := (Algebra.IsIntegral.isIntegral a).map e
  obtain ⟨i, -⟩ := RingHom.exists_comp_eq_of_forall_mem_range (IsFractionRing.injective T _)
    e.toRingHom fun a ↦ IsIntegrallyClosed.algebraMap_eq_of_integral (integral a).tower_top
  -- Follow `i` by `O♭ → O / p` and the residue map `π`. This makes the algebraically closed residue
  -- field an integral extension of itself, so it is an automorphism `σ`.
  let π : ModP v.ring p →+* v.Residue := Ideal.Quotient.factor (by simpa using Fact.out)
  let ρ := (π.comp (PreTilt.coeff 0)).comp i
  have bijective : Function.Bijective ρ :=
    let := ρ.toAlgebra
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let σ := RingEquiv.ofBijective ρ bijective
  -- Take `i ∘ σ⁻¹`. Modulo `p` the map `θ` is the first component.
  exact ⟨i.comp σ.symm, fun a ↦
    congr(π $(WittVector.mk_fontaineTheta _)).trans (σ.apply_symm_apply (a.coeff 0))⟩

/-- The embedding of the residue field into the tilt of the valuation ring that induces the identity
on residue fields. -/
def toTilt : v.Residue →+* PreTilt v.ring p := v.exists_residue_fontaineTheta_map_eq.choose

/-- The embedding of the Witt vectors `W` into the valuation ring: `toTilt` on the components,
followed by Fontaine's map `θ`. It is the only map that induces the identity on residue fields
(`residue_ofWitt`, `ringHom_ext_of_residue_eq`). -/
def ofWitt : v.Witt →+* v.ring := (WittVector.fontaineTheta _ p).comp (WittVector.map v.toTilt)

variable {v} in
@[simp] theorem fontaineTheta_map_toTilt (a : v.Witt) :
    WittVector.fontaineTheta v.ring p (a.map v.toTilt) = v.ofWitt a := rfl

theorem residue_ofWitt (a : v.Witt) : residue v.ring (v.ofWitt a) = a.coeff 0 :=
  v.exists_residue_fontaineTheta_map_eq.choose_spec a

/-- Every residue of the valuation ring of `v` is the residue of a Witt vector. -/
theorem residue_comp_ofWitt_surjective : Function.Surjective ((residue _).comp v.ofWitt) :=
  fun a ↦ ⟨.teichmuller p a, by simp [v.residue_ofWitt]⟩

/-- The map `ofWitt` is injective modulo `p`, as it keeps residues. -/
theorem isInjectiveMod_ofWitt : v.ofWitt.IsInjectiveMod p := fun a dvd ↦
  WittVector.natCast_dvd_iff_coeff_zero_eq_zero.2
    (by simpa [residue_ofWitt] using map_dvd (residue _) dvd)

theorem ofWitt_injective : Function.Injective v.ofWitt := v.isInjectiveMod_ofWitt.injective

/-- The field `ℂ` is `O ⊗ ℚ` for the valuation ring `O` of the place. -/
instance : IsRationalization v.ring ℂ := ValuationRing.isRationalization p

/-- The embedding of the fraction field `K` of `W` into `ℂ` that extends `ofWitt`. -/
abbrev ofWittField : v.WittField →+* ℂ := v.ofWitt.rationalize

/-- The extension to `K` of the Frobenius of the Witt vectors `W`. -/
abbrev frobenius : v.WittField →+* v.WittField :=
  (WittVector.frobenius : v.Witt →+* v.Witt).rationalize

variable {v}

theorem ofWittField_algebraMap (a : v.Witt) : v.ofWittField (algebraMap _ _ a) = v.ofWitt a :=
  v.ofWitt.rationalize_algebraMap a

variable (v) in
/-- The embedding of the Witt vectors `W` into `ℂ`. -/
def wittEmbedding : v.Witt →+* ℂ := v.ring.subtype.comp v.ofWitt

theorem wittEmbedding_injective : Function.Injective v.wittEmbedding :=
  v.ring.subtype_injective.comp v.ofWitt_injective

/-- The embedding of `K` into `ℂ` extends the embedding of `ℚ_p` given by the place. -/
theorem ofWittField_ofPadic (a : ℚ_[p]) :
    v.ofWittField (WittVector.ofPadic p _ a) = v.ofPadic a := by
  -- Both sides extend a map from `ℤ_p` to the valuation ring, and there is only one such map.
  let i := (v.ofPadic.comp PadicInt.Coe.ringHom).codRestrict v.ring fun z ↦
    (abs_ofPadic z.1).trans_le z.2
  have extension : i.rationalize = v.ofPadic := i.rationalize_eq_of_map_algebraMap fun _ ↦ rfl
  rw [← RingHom.comp_apply, ← RingHom.rationalize_comp, Subsingleton.elim (v.ofWitt.comp _) i,
    extension]

/-! ### The action of Frobenius elements -/

/-- Let `τ` be a Frobenius element of exponent `f`: it preserves the absolute value and raises
residues to the power `p ^ f`. Then `τ` acts on the image of `W` as the `f`-th power of
Frobenius. -/
theorem IsFrobeniusPow.map_ofWitt {f : ℕ} {τ : ℂ ≃+* ℂ}
    (hτ : v.IsFrobeniusPow f τ) (a : v.Witt) :
    τ (v.ofWitt a) = v.ofWitt ((WittVector.frobenius ^ f : v.Witt →+* v.Witt) a) := by
  -- Both sides are maps to the valuation ring with the same residues.
  have comm : hτ.ringHom.comp v.ofWitt = v.ofWitt.comp (WittVector.frobenius ^ f) :=
    v.ringHom_ext_of_residue_eq fun b ↦ by
      simp [hτ.residue_ringHom, residue_ofWitt, WittVector.iterate_frobenius_coeff]
  exact congr(($comm a : ℂ))

/-- A Frobenius element of exponent `f` acts on the image of `K` as the `f`-th power of
Frobenius. -/
theorem IsFrobeniusPow.map_ofWittField {f : ℕ} {τ : ℂ ≃+* ℂ} (hτ : v.IsFrobeniusPow f τ)
    (a : v.WittField) : τ (v.ofWittField a) = v.ofWittField (v.frobenius^[f] a) := by
  have semiconj :
      Function.Semiconj (algebraMap v.Witt v.WittField) WittVector.frobenius v.frobenius :=
    fun b ↦ (RingHom.rationalize_algebraMap _ b).symm
  have on_field : τ.toRingHom.comp v.ofWittField = v.ofWittField.comp (v.frobenius ^ f) :=
    IsFractionRing.ringHom_ext (A := v.Witt) fun b ↦ by
      simpa [ofWittField_algebraMap, ← (semiconj.iterate_right f).eq] using hτ.map_ofWitt b
  simpa using RingHom.congr_fun on_field a

/-- Inertia fixes the Witt field `K` pointwise. -/
theorem smul_ofWittField (γ : v.inertia) (a : v.WittField) :
    γ • v.ofWittField a = v.ofWittField a :=
  γ.2.map_ofWittField a

/-! ### The stabiliser of a root of `p` -/

section Root

open Polynomial

variable {ε : ℕ} {ϖ : ℂ} (hϖ : ϖ ^ ε = p)
include hϖ

/-- An `ε`-th root `ϖ` of `p` has `ε` conjugates under inertia: `X ^ ε - p` is irreducible over
`K`. -/
theorem index_stabilizer_of_pow_eq_prime : (stabilizer v.inertia ϖ).index = ε := by
  -- The conjugates are roots of `X ^ ε - p`, so their number `d` is at most `ε`.
  have roots : orbit v.inertia ϖ ⊆ nthRootsFinset ε (p : ℂ) := by
    rintro _ ⟨γ, rfl⟩
    simp [mem_nthRootsFinset (pos_of_pow_eq_prime hϖ), ← map_pow, hϖ, Subgroup.smul_def]
  have : (stabilizer v.inertia ϖ).FiniteIndex :=
    finite_orbit_iff.1 ((Finset.finite_toSet _).subset roots)
  refine le_antisymm ?_ ?_
  · grw [index_stabilizer, Set.ncard_le_ncard roots, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots ..)
  · -- Conversely `|ϖ| ^ d ≤ |p| = |ϖ| ^ ε`.
    obtain ⟨pos, lt⟩ := v.abs_mem_Ioo_of_pow_eq_prime hϖ
    rw [← pow_le_pow_iff_right_of_lt_one₀ pos lt, ← map_pow _ _ ε, hϖ]
    exact abs_pow_index_le (·.2) lt

theorem finiteIndex_stabilizer_of_pow_eq_prime : (stabilizer v.inertia ϖ).FiniteIndex :=
  ⟨(index_stabilizer_of_pow_eq_prime hϖ).trans_ne (pos_of_pow_eq_prime hϖ).ne'⟩

/-- If the stabiliser of an `ε`-th root of `p` fixes a nonunit `z`, then `p` divides `z ^ ε`. -/
theorem natCast_dvd_pow {z : v.ring} (fixed : z.1 ∈ FixedPoints.subfield (stabilizer v.inertia ϖ) ℂ)
    (small : v.abs z < 1) : ↑p ∣ z ^ ε :=
  have := finiteIndex_stabilizer_of_pow_eq_prime (v := v) hϖ
  dvd_iff_abs_le.2 <| by
    simpa [index_stabilizer_of_pow_eq_prime hϖ] using abs_pow_index_le fixed small

end Root

section Digits

variable {ε : ℕ} {ϖ z : v.ring} (root : ϖ ^ ε = p)
  (fixed : z.1 ∈ FixedPoints.subfield (stabilizer v.inertia ϖ.1) ℂ)
include root fixed

/-- A root `ϖ` of `p` divides each nonunit that its stabiliser fixes, and the quotient is fixed
too. -/
theorem exists_eq_root_mul (small : v.abs z < 1) :
    ∃ y : v.ring, y.1 ∈ FixedPoints.subfield (stabilizer v.inertia ϖ.1) ℂ ∧ z = ϖ * y := by
  -- As `ϖ ^ ε = p` divides `z ^ ε`, we have `z = ϖ y`. The fixed field contains `z` and `ϖ`.
  have hϖ : ϖ.1 ^ ε = p := congr(($root).1)
  obtain ⟨y, rfl⟩ : ϖ ∣ z := (dvd_iff_natCast_dvd_pow root).2 (natCast_dvd_pow hϖ fixed small)
  exact ⟨y, by simpa [ne_zero_of_pow_eq_prime hϖ] using div_mem fixed (y := ϖ.1) (·.2), rfl⟩

/-- **The integers of `K(ϖ)` are `W[ϖ]`.** If `ϖ ^ ε = p`, each element of the valuation ring that
the stabiliser of `ϖ` in inertia fixes is `∑ a i ϖ ^ i` with `a i` in `W` and `i < ε`. -/
theorem exists_sum_ofWitt_mul_pow_eq :
    ∃ a : Fin ε → v.Witt, ∑ i, v.ofWitt (a i) * ϖ ^ i.1 = z := by
  -- Go digit by digit. Let `t` in `W` have the residue of `z`. Then `d = z - t` is
  -- fixed and has absolute value less than one, so `d = ϖ y`.
  let F := FixedPoints.subfield (stabilizer v.inertia ϖ.1) ℂ
  have digit (z : v.ring) (fixed : z.1 ∈ F) : ∃ t y, ↑y ∈ F ∧ z = v.ofWitt t + ϖ * y := by
    obtain ⟨t, same⟩ := v.residue_comp_ofWitt_surjective (residue _ z)
    let d := z - v.ofWitt t
    have invariant : d.1 ∈ F := sub_mem fixed fun γ ↦ γ.1.2.map_ofWitt t
    have small : v.abs d < 1 := residue_eq_residue_iff.1 same.symm
    obtain ⟨y, hy, eq : d = ϖ * y⟩ := exists_eq_root_mul root invariant small
    exact ⟨t, y, hy, eq_add_of_sub_eq' eq⟩
  -- After `k` digits the rest is `ϖ ^ k y`. For `k = ε` it is `p y`, so the `p`-adic limit exists.
  let f (k : ℕ) : (Fin k → v.Witt) →+ v.ring :=
    .mk' (fun a ↦ ∑ i, v.ofWitt (a i) * ϖ ^ i.1) (by simp [add_mul, Finset.sum_add_distrib])
  have digits (k : ℕ) (z : v.ring) (fixed : z.1 ∈ F) : ∃ a y, ↑y ∈ F ∧ z = f k a + ϖ ^ k * y := by
    induction k with
    | zero => exact ⟨0, z, fixed, by simp [f]⟩
    | succ k ih =>
      obtain ⟨a, y, hy, rfl⟩ := ih
      obtain ⟨t, y', hy', rfl⟩ := digit y hy
      refine ⟨Fin.snoc a t, y', hy', ?_⟩
      simp [f, Fin.sum_univ_castSucc]
      ring
  exact (f ε).mem_range_of_eq_add_mul (p := p) (by simpa only [root] using digits ε) fixed

end Digits

/-! ### The fixed field of inertia -/

/-- The restriction of an element of inertia to the valuation ring. Such an element is a Frobenius
element of exponent `0`, so it preserves the absolute value and maps the ring to itself. -/
def inertiaHom (τ : v.inertia) : v.ring →+* v.ring := IsFrobeniusPow.ringHom τ.2

/-- Every element of the valuation ring that is fixed by inertia is the image of a Witt vector. -/
theorem mem_range_ofWitt {z : v.ring} (fixed : z.1 ∈ v.inertiaField) : z ∈ v.ofWitt.range :=
  -- This is the case `ϖ = p`.
  have ⟨a, eq⟩ := exists_sum_ofWitt_mul_pow_eq (pow_one (p : v.ring)) fun τ ↦ fixed τ
  ⟨a 0, by simpa using eq⟩

/-- **Ax–Sen–Tate theorem** for inertia. Every complex number fixed by the inertia group of the
place lies in the image of `K`. -/
theorem mem_range_ofWittField {z : ℂ} (fixed : z ∈ v.inertiaField) :
    z ∈ v.ofWittField.fieldRange := by
  wlog mem : z ∈ v.ring generalizing z
  · exact inv_mem_iff.1 <| this (inv_mem fixed) ((v.ring.mem_or_inv_mem z).resolve_left mem)
  obtain ⟨a, eq⟩ := mem_range_ofWitt (z := ⟨z, mem⟩) fixed
  exact ⟨_, (ofWittField_algebraMap a).trans congr($eq)⟩

/-- A complex number fixed by inertia and by one Frobenius element of exponent `1` lies in the image
of `ℚ_p`. -/
theorem IsFrobeniusPow.mem_range_ofPadic {φ : ℂ ≃+* ℂ} (hφ : v.IsFrobeniusPow 1 φ) {a : ℂ}
    (unramified : a ∈ v.inertiaField) (fixed : φ a = a) : a ∈ v.ofPadic.range := by
  obtain ⟨b, rfl⟩ := v.mem_range_ofWittField unramified
  obtain ⟨z, rfl⟩ := WittVector.FractionRing.frobenius_eq_self_iff.1
    (v.ofWittField.injective ((hφ.map_ofWittField b).symm.trans fixed))
  exact ⟨z, (ofWittField_ofPadic z).symm⟩

/-- **Ax–Sen–Tate theorem** for `ℚ_p`. Every complex number fixed by the decomposition group of the
place lies in the image of `ℚ_p`. -/
theorem mem_range_ofPadic {a : ℂ} (fixed : ∀ ρ ∈ v.decompositionGroup, ρ a = a) :
    a ∈ v.ofPadic.range :=
  have ⟨φ, hφ⟩ := v.exists_isFrobenius
  hφ.mem_range_ofPadic (fun τ ↦ fixed τ τ.2.abs_map) (fixed φ hφ.abs_map)

/-! ### The Witt vectors as the valuation ring of `K` -/

variable (v) in
/-- The Witt vectors `W` of the residue field, as a valuation subring of their fraction field `K`:
the elements whose image in `ℂ` has absolute value at most `1`. -/
def wittIntegers : ValuationSubring v.WittField := v.ring.comap v.ofWittField

/-- The valuation ring of `K` is the image of `W`, as `ofWitt` is injective modulo `p`. -/
theorem wittIntegers_eq_range :
    v.wittIntegers.toSubring = (algebraMap v.Witt v.WittField).range :=
  Subring.ext fun _ ↦ .trans (by simp [wittIntegers])
    v.isInjectiveMod_ofWitt.rationalize_mem_range_iff

variable (v) in
/-- The isomorphism of the Witt vectors with the valuation ring of `K`. -/
def wittIntegersEquiv : v.Witt ≃+* v.wittIntegers :=
  (algebraMap _ _).equivOfRangeEq (IsFractionRing.injective _ _)
    (SetLike.ext'_iff.1 wittIntegers_eq_range.symm)

instance : IsDiscreteValuationRing v.wittIntegers :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing v.wittIntegersEquiv

end PadicPlace
