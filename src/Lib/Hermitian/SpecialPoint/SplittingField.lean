import Lib.Field.Adjoin
import Lib.Hermitian.Slice.Denominator
import Lib.Lie.Grading.Filtration
import Lib.Lie.Lattice.Basic
import Lib.Lie.Norm.Grading
import Lib.Hermitian.SpecialPoint.Cocharacter
import Lib.NumberField.Discriminant.SmallField
import Lib.NumberField.Place.NormOne
import Lib.Valuation.Inertia.FrobeniusLift

/-!
# The splitting field of a torus that fixes a point

This file bounds the denominators and the field of definition of the cocharacters of a rational
torus. Here `D` is a semisimple Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric domain in `𝔤_ℝ`,
and the torus is a commutative `𝔷 ⊆ 𝔤_ℚ` that commutes with a point `x` of the domain
(`IsTorusAt`). A *grading* is a `ν` with `ad ν` diagonalisable with integer eigenvalues, its
*degrees*. The *cocharacters* of `𝔷` are the gradings in `𝔷_ℂ`, and their coordinates generate the
splitting field (`splittingField`). Let `q` be the Killing discriminant times the denominator of the
orthogonal projection onto the centraliser `Z` of `𝔷` (`cocharacterDen`).

Each cocharacter `ν` is imaginary (`IsTorusAt.star_eq_neg`), and `q ν` is integral at all places, as
`ν` pairs integrally with the integral vectors of `Z`. The degree and the discriminant of the
splitting field are bounded in terms of `n` and `q`
(`IsTorusAt.isSmallNumberField_splittingField`): the torus acts by polynomials in one grading with
bounded degrees, which has few conjugates and is fixed by inertia at the large primes that do not
divide `q`. Bounds are terms of two rapidly increasing sequences `τ.dim s ≤ τ s` (`GrowthScale`).
-/

open Matrix Polynomial Submodule

namespace LieLattice

variable {n d l : ℕ} [Fact l.Prime] {L : LieLattice n} {v : PadicPlace l} {ν ν' : Fin n → ℂ}

/-- **Close commuting gradings are equal.** Let `ν` and `ν'` be commuting gradings of a semisimple
Lie algebra with degrees between `-d` and `d`. If their coordinates differ by less than `|(2 d)!|`
at the place `v`, they are equal. -/
theorem IsKilling.eq_of_abs_sub_lt (hL : L.IsKilling) (graded : L.IsBoundedGrading d ν)
    (graded' : L.IsBoundedGrading d ν') (commute : ⁅ν, ν'⁆ = 0)
    (close : ∀ j, v.abs (ν' j - ν j) < v.abs (2 * d).factorial) : ν' = ν := by
  -- The difference is a grading. It suffices to show that each of its degrees `k` is zero.
  have difference := (graded'.sub graded (lie_eq_zero_comm.1 commute)).isDiagonalizable
  refine sub_eq_zero.1 (hL.ad_injective ℂ (difference.ext fun a ha w eigen ↦ ?_))
  obtain ⟨k, le, rfl⟩ := difference.spectrum_subset ha
  suffices k = 0 by simpa [this] using eigen
  -- Otherwise `k` divides `(2 d)!`, and the gradings are far apart.
  by_contra ne
  have dvd : k.natAbs ∣ (2 * d).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 ne) (by grind)
  have large := calc v.abs (2 * d).factorial
    _ ≤ v.abs k.natAbs := IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd
    _ = v.abs k := v.abs.apply_natAbs_eq k
    _ ≤ v.abs.matrixNorm (L.ad ℂ (ν' - ν)) := abs_le_matrixNorm_of_mem_spectrum ha
    _ ≤ v.abs.supNorm (ν' - ν) := matrixNorm_ad_le
  have pos : 0 < v.abs (2 * d).factorial := v.abs.pos (mod_cast Nat.factorial_ne_zero _)
  obtain ⟨j, far⟩ := v.abs.exists_le_of_le_supNorm pos large
  exact far.not_gt (close j)

/-- Let `ν` and `h` be gradings of a semisimple Lie algebra. If `ad ν` is a polynomial in `ad h`,
then each automorphism of `ℂ` that fixes `h` fixes `ν`. -/
theorem IsKilling.comp_eq_self_of_ad_mem_adjoin (hL : L.IsKilling) {h ν : Fin n → ℂ} {S}
    (grading : L.IsGradingElement h S) (graded : L.IsGradingElement ν)
    (polynomial : L.ad ℂ ν ∈ Algebra.adjoin ℂ {L.ad ℂ h}) {φ : ℂ →+* ℂ} (fixes : φ ∘ h = h) :
    φ ∘ ν = ν := by
  -- If `ad ν = P (ad h)`, then `ad ν` multiplies degree `k` of `h` by `P k`.
  obtain ⟨P, P_eq⟩ := Algebra.adjoin_mem_exists_aeval ℂ _ polynomial
  have eigen (k : ℤ) (v) (hv : v ∈ L.degreePart h k) : L.ad ℂ ν *ᵥ v = P.eval (k : ℂ) • v :=
    P_eq ▸ aeval_mulVec_eq_eval_smul (mem_degreePart.1 hv) P
  -- For the degrees that occur this is an integer, so `φ` fixes it and the matrix `ad ν`.
  apply hL.ad_injective ℂ
  rw [← map_ad]
  refine grading.map_eq φ eigen fun k v hv ↦ ?_
  rw [fixes] at hv
  obtain rfl | ne := eq_or_ne v 0
  · simp
  obtain ⟨j, integer⟩ : ∃ j : ℤ, P.eval (k : ℂ) = j := graded.exists_eq_intCast ne (eigen k v hv)
  rw [eigen k v hv, integer, map_intCast]

end LieLattice

/-- Let the rank be less than `d`. At an `l`-adic absolute value the reduction is good if `l`
divides neither `(2 d)!` nor the Killing discriminant. -/
theorem AbsoluteValue.IsPadic.hasGoodReductionUpTo {n d l : ℕ} {L : LieLattice n} {K : Type}
    [Field K] {v : AbsoluteValue K ℝ} (hv : v.IsPadic l) (dim_lt : n < d)
    (not_dvd : ¬ l ∣ (2 * d).factorial * (L.killing ℤ).det.natAbs) : L.HasGoodReductionUpTo v d 1 :=
  ⟨dim_lt, by rw [hv.apply_natCast_eq_one_iff.2 not_dvd, one_mul]⟩

namespace HermitianDatum

variable {n s : ℕ} {D : HermitianDatum n} {𝔷 : Submodule ℚ (Fin n → ℚ)} {x : Fin n → ℝ}
  {ν : Fin n → ℂ} {τ : GrowthScale}

/-- For the absolute value given by an isomorphism `ℂ ≃ ℂ_l`, the projection onto `Z_ℂ` has norm at
most `|d|⁻¹`, where `d` is the common denominator of the projection onto `Z`. -/
theorem matrixNorm_proj_le (Z : Submodule ℚ (Fin n → ℚ)) {l : ℕ} [Fact l.Prime] (v : PadicPlace l) :
    v.abs.matrixNorm (D.proj Z.complexSpan) ≤ (v.abs (D.den Z))⁻¹ := by
  refine (v.abs.matrixNorm_le_iff (by positivity)).2 fun i j ↦
    v.abs_le_inv_of_isIntegral (D.proj Z).den_pos ?_
  have entry : ((D.proj Z).num i j : ℂ) = D.den Z * D.proj Z.complexSpan i j :=
    congr($(map_num_proj Z ℂ) i j)
  exact entry ▸ isIntegral_intCast _

variable (D 𝔷) in
/-- The subfield of `ℂ` generated by the coordinates of the cocharacters of `𝔷_ℂ`. If `𝔷` is the Lie
algebra of an algebraic torus, this is its splitting field. -/
noncomputable def splittingField : IntermediateField ℚ ℂ :=
  .adjoin ℚ (⋃ ν ∈ D.cocharacters 𝔷.complexSpan, Set.range ν)

/-- The splitting field lies in `K` if and only if the coordinates of the cocharacters do. -/
theorem splittingField_le_iff {K : IntermediateField ℚ ℂ} :
    D.splittingField 𝔷 ≤ K ↔ ∀ ν ∈ D.cocharacters 𝔷.complexSpan, ∀ i, ν i ∈ K := by
  simp [splittingField, IntermediateField.adjoin_le_iff, Set.range_subset_iff]

theorem apply_mem_splittingField (hν : ν ∈ D.cocharacters 𝔷.complexSpan) (i) :
    ν i ∈ D.splittingField 𝔷 :=
  splittingField_le_iff.1 le_rfl ν hν i

variable (D 𝔷) in
/-- The Killing discriminant times the denominator of the Killing-orthogonal projection onto the
centraliser of `𝔷`. It is a common denominator of the cocharacters of the torus with Lie algebra `𝔷`
(`IsTorusAt.supNorm_le_inv_abs_of_mem_cocharacters`). -/
noncomputable abbrev cocharacterDen : ℕ := (D.killing ℤ).det.natAbs * D.den 𝔷.centralizer

theorem cocharacterDen_pos : 0 < D.cocharacterDen 𝔷 := by
  positivity [D.isKilling.det_ne_zero, (D.proj 𝔷.centralizer).den_pos]

namespace IsTorusAt

variable (torus : D.IsTorusAt 𝔷 x)
include torus

/-- The cocharacters of the torus are purely imaginary. -/
theorem star_eq_neg (hν : ν ∈ D.cocharacters 𝔷.complexSpan) : star ν = -ν := by
  -- The gradings `ν` and `-ν̄` in `𝔷_ℂ` commute, so their difference is a grading in `𝔷_ℂ`.
  obtain ⟨c, graded⟩ := hν.2.exists_isBoundedGrading
  have conj_mem : -star ν ∈ 𝔷.complexSpan :=
    neg_mem (𝔷.ringEquiv_comp_mem_complexSpan hν.1 starRingAut)
  have conj_graded : D.IsBoundedGrading c (-star ν) := .neg (graded.comp (starRingEnd ℂ))
  have difference := graded.sub conj_graded (torus.lie_eq_zero hν.1 conj_mem)
  have mem := sub_mem hν.1 conj_mem
  -- The difference is a real vector `a`, so it is a grading in `𝔷_ℝ`.
  obtain ⟨a, real⟩ : ∃ a, ν - -star ν = Complex.ofRealHom ∘ a :=
    ⟨fun i ↦ 2 * (ν i).re, funext fun i ↦ by simp [Complex.add_conj]⟩
  rw [real] at difference mem
  replace difference : D.IsBoundedGrading (2 * c) a := (D.isGradingElement_comp_iff _).1 difference
  replace mem : a ∈ 𝔷.realSpan := (ringHom_comp_mem_piBaseChange_iff _).1 mem
  -- If `k` are its degrees, `B(a, a) = ∑ k² ≥ 0`.
  obtain ⟨P, k, ad_eq : D.ad ℝ a = conjDiagonal P k⟩ :=
    difference.isDiagonalizable.exists_eq_conjDiagonal
  have nonneg : 0 ≤ a ⬝ᵥ D.killing ℝ *ᵥ a := by
    rw [D.killing_self_of_ad_eq ad_eq]
    positivity
  -- But `a` commutes with `x`, so `B(a, a) < 0` unless `a = 0`.
  have fixed : ⁅x, a⁆ = 0 := lie_eq_zero_of_le_stabilizer torus.le_stabilizer mem
  obtain rfl : a = 0 := by_contra fun ne ↦
    nonneg.not_gt (D.killing_neg_of_lie_eq_zero (mem_periodPoints torus.mem) fixed ne)
  simpa [eq_neg_iff_add_eq_zero, add_comm] using real

/-- At every `l`-adic place of `ℂ`, a cocharacter of the torus becomes integral on multiplication by
`cocharacterDen`. -/
theorem supNorm_le_inv_abs_of_mem_cocharacters {l : ℕ} [Fact l.Prime] (v : PadicPlace l)
    (hν : ν ∈ D.cocharacters 𝔷.complexSpan) :
    v.abs.supNorm ν ≤ (v.abs (D.cocharacterDen 𝔷))⁻¹ := by
  -- The cocharacter lies in the centre of the centraliser `Z`, so the projection onto `Z` bounds
  -- its pairings with the basis vectors.
  have hZ := torus.isNormalisedSubalgebra.centralizer
  have regular := D.nondegenerateOn_piBaseChange hZ.nondegenerateOn_killing ℂ
  have central : ν ∈ 𝔷.centralizer.complexSpan ⊓ 𝔷.centralizer.complexSpan.centralizer :=
    ⟨piBaseChange_mono torus.le_centralizer hν.1,
      fun _ ↦ D.lie_eq_zero_of_le_centralizer le_rfl hν.1⟩
  have pairing : v.abs.supNorm (D.killing ℂ *ᵥ ν) ≤ (v.abs (D.den 𝔷.centralizer))⁻¹ :=
    (hν.2.supNorm_killing_mulVec_le regular central).trans (matrixNorm_proj_le _ v)
  -- By Cramer's rule these bound the coordinates up to the discriminant.
  have cramer : v.abs (D.killing ℤ).det * v.abs.supNorm ν ≤ (v.abs (D.den 𝔷.centralizer))⁻¹ :=
    (v.abs.abs_det_mul_supNorm_le _ ν).trans (by simpa using! pairing)
  have det_pos : 0 < v.abs (D.killing ℤ).det := v.abs.pos (mod_cast D.isKilling)
  rwa [Nat.cast_mul, map_mul, v.abs.apply_natAbs_eq, mul_inv, le_inv_mul_iff₀ det_pos]

variable (hτ : τ.DimAbsorbs (2 ^ ·)) (disc : D.DiscrLE τ s) (den : D.den 𝔷.centralizer ≤ τ s)
include hτ disc den

/-- **A cocharacter with bounded degrees is defined over a bounded field.** Let `τ.dim s` bound
`3 ^ n` and the degrees of `ν`, let `τ s` bound the Killing discriminant and the denominator of the
centraliser of the torus, and let `2 ^ τ.dim t ≤ τ.dim (t + 1)` for all `t`. Then `ν` is a vector
`h`, with the same degrees (eigenvalues of `ad ν`), over a number field of degree at most
`τ.dim (s + 25)` and discriminant at most `τ (s + 25)`. -/
theorem exists_isSmallNumberField {c} (mem : ν ∈ 𝔷.complexSpan) (graded : D.IsBoundedGrading c ν)
    (le : c ≤ τ.dim s) : ∃ K : IntermediateField ℚ ℂ, K.IsSmallNumberField τ (s + 25) ∧
      ∃ h ∈ 𝔷.piBaseChange K, D.IsBoundedGrading c h ∧ algebraMap K ℂ ∘ h = ν := by
  -- The conjugates of `ν` lie in the small set `𝒮` of such cocharacters.
  have n_le := disc.dim_le
  obtain ⟨𝒮, card_le : 𝒮.card ≤ (2 * c + 1) ^ n, mem_iff⟩ :=
    D.isKilling.exists_finset_isBoundedGrading_card_le (fun _ ha _ ↦ torus.lie_eq_zero ha) c
  have conjugate (φ : ℂ ≃+* ℂ) : φ ∘ ν ∈ 𝒮 :=
    mem_iff.2 ⟨ringEquiv_comp_mem_complexSpan mem φ, graded.comp φ.toRingHom⟩
  -- Away from a small `q` inertia fixes `ν`. For `ν` is integral, so close to its conjugate, which
  -- commutes with it.
  let q := (2 * c).factorial * D.cocharacterDen 𝔷
  have hq : q ∈ Set.Ioc 0 (τ (s + 20)) :=
    ⟨mul_pos (Nat.factorial_pos _) cocharacterDen_pos,
      by small [τ.mul_le disc.natAbs_det_le den]⟩
  have fixed (l) [Fact l.Prime] (v : PadicPlace l) (not_dvd : ¬ l ∣ q) (σ)
      (inertial : σ ∈ v.inertia) : σ ∘ ν = ν := by
    have unit {k : ℕ} (dvd : k ∣ q) : v.abs k = 1 :=
      v.isPadic_abs.apply_natCast_eq_one_iff.2 (mt (·.trans dvd) not_dvd)
    have integral : v.abs.supNorm ν ≤ 1 := by
      simpa only [unit (dvd_mul_left ..), inv_one] using
        torus.supNorm_le_inv_abs_of_mem_cocharacters v (graded.mem_cocharacters mem)
    obtain ⟨mem', graded'⟩ := mem_iff.1 (conjugate σ)
    refine D.isKilling.eq_of_abs_sub_lt (v := v) graded graded' (torus.lie_eq_zero mem mem')
      fun j ↦ ?_
    rw [unit (dvd_mul_right ..)]
    simpa using! inertial.abs_sub_lt _ ((v.abs.le_supNorm j).trans integral)
  -- So the coordinates of `ν` generate a small field.
  let K := IntermediateField.adjoin ℚ (Set.range ν)
  let ι := algebraMap K ℂ
  have small : K.IsSmallNumberField τ (s + 25) :=
    IntermediateField.isSmallNumberField_adjoin_of_inertia_fixed (card_le.trans (by small))
      conjugate hq fixed
  exact ⟨K, small, fun i ↦ ⟨ν i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    (ringHom_comp_mem_piBaseChange_iff ι).1 mem, (D.isGradingElement_comp_iff ι).1 graded, rfl⟩

/-- **A torus acts by polynomials in one cocharacter over a bounded field.** Let `3 ^ n ≤ τ.dim s`,
let `τ s` bound the Killing discriminant and the denominator of the centraliser of the torus, and
let `2 ^ τ.dim t ≤ τ.dim (t + 1)` for all `t`. Then the double centraliser has a point `h` over a
number field of degree at most `τ.dim (s + 35)` and discriminant at most `τ (s + 35)` that is a
grading with degrees at most `8 ^ n` in absolute value, such that `ad z` is a polynomial in `ad h`
for all `z ∈ 𝔷_ℂ`. -/
theorem exists_isSmallNumberField_le_polynomialsIn :
    ∃ K : IntermediateField ℚ ℂ, K.IsSmallNumberField τ (s + 35) ∧
      ∃ h ∈ 𝔷.centralizer.centralizer.piBaseChange K, D.IsBoundedGrading (8 ^ n) h ∧
        𝔷.complexSpan ≤ D.polynomialsIn (D.ad ℂ (algebraMap K ℂ ∘ h)) := by
  -- Such a grading `ν` exists over `ℂ`. The double centraliser is a torus with the centraliser of
  -- `𝔷`, so its denominator is small and `ν` descends to a small field.
  obtain ⟨ν, mem, graded, generates, -⟩ := torus.exists_forall_ad_mem_adjoin
  have den_le : D.den 𝔷.centralizer.centralizer.centralizer ≤ τ (s + 10) := by
    rw [D.centralizer_centralizer_centralizer]
    small
  have degree_le : 8 ^ n ≤ τ.dim (s + 10) := by small [disc.dim_le]
  obtain ⟨K, hK, h, h_mem, h_graded, descends : algebraMap K ℂ ∘ h = ν⟩ :=
    torus.centralizer_centralizer.exists_isSmallNumberField hτ (disc.mono le_self_add) den_le
      mem graded degree_le
  exact ⟨K, hK, h, h_mem, h_graded, descends ▸ generates⟩

/-- **A bound for the splitting field.** Let `3 ^ n ≤ τ.dim s`, let the Killing
discriminant and the denominator of the centraliser of the torus be at most `τ s`, and let
`2 ^ τ.dim t ≤ τ.dim (t + 1)` for all `t`. Then the splitting field is a number field of degree at
most `τ.dim (s + 35)` and absolute discriminant at most `τ (s + 35)`. -/
theorem isSmallNumberField_splittingField :
    (D.splittingField 𝔷).IsSmallNumberField τ (s + 35) := by
  -- The torus acts by polynomials in a bounded grading in its double centraliser, which is a vector
  -- `h` over a small field `K`.
  obtain ⟨K, hK, h, -, graded, generates⟩ :=
    torus.exists_isSmallNumberField_le_polynomialsIn hτ disc den
  refine hK.of_le (splittingField_le_iff.2 fun ν hν i ↦ ?_)
  -- An automorphism of `ℂ` over `K` fixes `h`, so it fixes `ν`, whose coordinates then lie in `K`.
  have invariant (φ : ℂ ≃+* ℂ) (fixes : ∀ a ∈ K, φ a = a) : φ ∘ ν = ν :=
    D.isKilling.comp_eq_self_of_ad_mem_adjoin (graded.comp (algebraMap K ℂ)) hν.2
      (generates hν.1) (φ := φ) (funext fun j ↦ fixes _ (h j).2)
  exact K.mem_of_forall_ringEquiv_eq fun φ fixes ↦ congrFun (invariant φ fixes) i

end IsTorusAt

end HermitianDatum
