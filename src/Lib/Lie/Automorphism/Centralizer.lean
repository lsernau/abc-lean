import Lib.Hermitian.BoundedDomain.Rotation
import Lib.Lie.Semisimple.Jordan
import Lib.LinearAlgebra.BaseChange.MatrixSpan
import Lib.Lie.TorusNorm.Denominator
import Lib.NumberField.Approximation.Independent

/-!
# Rational automorphisms that fix a point

This file constructs automorphisms of `𝔤_ℚ` that fix a point `y` of a hermitian symmetric domain in
`𝔤_ℝ`, where `𝔤 = ℤⁿ` is a semisimple Lie algebra; the pair is the datum `D`. Let `y` lie in the
real span of a rational torus that fixes it. The grading `-i y` gives the circle `exp (t ad y)` of
rotations about `y`. The norms of this cocharacter at small algebraic integers have bounded
denominator. They yield a rational automorphism of bounded denominator near the half-turn
(`IsTorusAt.exists_isHecke_eq_innerAut_mul_cartanInvolution`, which does not state that it fixes
`y`). If a rational `a` commutes with `y`, then `ad a` is a polynomial in a rational automorphism
that fixes `y` (`exists_mem_rationalGroup_ad_mem_adjoin`); the proof takes the norm of another
cocharacter.

Reference: for real approximation, Platonov, Rapinchuk, *Algebraic Groups and Number Theory*, 1994,
ch. 7, and Deligne, *Travaux de Shimura*, 1971, 0.4; for norms of cocharacters, Deligne, ibid.
-/

open Matrix Complex NumberField ComplexEmbedding
open scoped Real

variable {n s : ℕ} {τ : GrowthScale}

namespace HermitianDatum

variable {D : HermitianDatum n} {y : Fin n → ℝ}

/-! ### Rational points near the half-turn

Let `y` lie in the real span of a rational torus `𝔷` that fixes it. Bounds are terms of two fast
growing sequences `τ.dim ≤ τ`. The term `τ.dim s` bounds `3 ^ n`, and `τ s` bounds the Killing
determinant and the denominator of the projection onto the centraliser of `𝔷`. The hypothesis `hτ`
says `2 ^ τ.dim t ≤ τ.dim (t + 1)` for all `t`. -/

namespace IsTorusAt

variable {𝔷} (torus : D.IsTorusAt 𝔷 y) (hτ : τ.DimAbsorbs (2 ^ ·)) (disc : D.DiscrLE τ s)
  (den : D.den 𝔷.centralizer ≤ τ s) (y_mem : y ∈ 𝔷.realSpan)
include torus hτ disc den

/-- **Norms of small integers have small denominators.** Let `K` be a number field, and `h ∈ 𝔷 ⊗ K`
a vector with `ad h` diagonalisable with eigenvalues among `-1, 0, 1`. For an algebraic integer
`u ≠ 0` of `K` let `u ^ h` act as `u ^ k` on the eigenspace for `k`, and let `α` be the product of
its conjugates (`torusNorm`). If `[K : ℚ] ≤ τ.dim (s + 25)` and the conjugates of `u` are at most
`τ (s + 55)`, then `d α` and `d α⁻¹` are integral for some `d ≤ τ (s + 95)`. Here `τ.dim ≤ τ` are
fast growing sequences that bound the torus `𝔷` at the level `s`; the offsets are generous. -/
theorem torusNorm_mem_autDenLE_of_house_le {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K ≤ τ.dim (s + 25)) {h} (mem : h ∈ 𝔷.piBaseChange K)
    (graded : D.IsBoundedGrading 1 h) {u : Kˣ} (integral : IsIntegral ℤ u.1)
    (u_le : house u.1 ≤ τ (s + 55)) : D.torusNorm h u ∈ D.autDenLE (τ (s + 95)) := by
  -- The absolute norm `N = u v` is a denominator of `u⁻¹`.
  obtain ⟨N, pos, ⟨v, eq⟩, N_le⟩ := exists_dvd_natCast_le_pow (z := ⟨u.1, integral⟩)
    (RingOfIntegers.coe_ne_zero_iff.1 u.ne_zero) u_le
  replace N_le : N ≤ τ (s + 56) := Nat.cast_le.1 (N_le.trans (by small [hK]))
  have inverse : IsIntegral ℤ (N * u.1⁻¹) := by
    simpa [show (N : K) = u * v from congr(($eq : K)), mul_right_comm _ (v : K)]
      using v.isIntegral_coe
  -- So the product has the denominator `(q ^ 4 N) ^ [K : ℚ]` (`isHecke_torusNorm`), where `q`
  -- clears the denominators of `h`. It is a bounded power of small numbers.
  let q := (2 * (n + 1)).factorial * (D.killing ℤ).det.natAbs * D.den 𝔷.centralizer
  have le : (q ^ 4 * N) ^ Module.finrank ℚ K ≤ τ (s + 95) := by
    unfold q
    small [hK, N_le, den, disc.dim_le, disc.natAbs_det_le]
  exact (torus.isHecke_torusNorm mem graded pos (.mul (isIntegral_natCast N) integral)
    inverse).mem_autDenLE le

include y_mem

/-- **A rational point near the half-turn** `θ_y = exp (π ad y)`, the Cartan involution of `y`.
There is `c` of Hodge norm at most `1 / τ s` at `y` such that `exp (ad c) θ_y` is a Hecke map of
denominator `d ≤ τ (s + 95)`: it is rational, and `d` times it and `d` times its inverse are both
integral. Here `τ` is a fast growing sequence whose term `τ s` bounds the Killing determinant and
the denominator of the centraliser of `𝔷`; the numeral `95` is generous. -/
theorem exists_isHecke_eq_innerAut_mul_cartanInvolution : ∃ α ∈ D.autDenLE (τ (s + 95)), ∃ c,
    α.1.map (↑) = D.innerAut ℝ c * D.cartanInvolution y ∧ D.hodgeNormSq y c ≤ (τ s : ℝ)⁻¹ ^ 2 := by
  -- The grading `-i y` is a vector `h` over a small field. The angles `± π / 2` at the inclusion
  -- `ι` and its complex conjugate give the axis `π y`.
  classical
  obtain ⟨K, hK, h, mem, graded, h_eq⟩ := torus.exists_isSmallNumberField hτ disc den
    (hodgeCocharacter_mem_complexSpan_iff.2 y_mem) (isBoundedGrading_hodgeCocharacter torus.mem)
    (by small)
  have := hK.numberField
  have hh := graded.mem_cocharacters mem
  let ι := algebraMap K ℂ
  let ψ : (K →+* ℂ) → ℝ := Pi.single ι (π / 2) - Pi.single (conjugate ι) (π / 2)
  have odd (φ) : ψ (conjugate φ) = -ψ φ := by
    simp [ψ, Pi.single_apply, (involutive_conjugate K).eq_iff]
  have axis : rotationAxis h ψ = π • y := by
    ext
    simp [ψ, ι, rotationAxis, torus.conjugate_comp hh, h_eq, hodgeCocharacter_apply, ← add_mul]
  -- Take the norm at a small algebraic integer `u` with nearly these arguments.
  obtain ⟨u, integral, u_le, θ, polar, near : ‖θ - ψ‖ ≤ (τ (s + 40) : ℝ)⁻¹⟩ :=
    (hK.mono (t := s + 40) (by omega)).exists_polar_norm_sub_le odd
  have below : D.torusNorm h u ∈ D.autDenLE (τ (s + 95)) :=
    torus.torusNorm_mem_autDenLE_of_house_le hτ disc den hK.finrank_le mem graded integral u_le
  -- The norm is the rotation with the arguments of `u` as its angles. Split off the angles `ψ`.
  let c := rotationAxis h (θ - ψ)
  have commute : ⁅c, y⁆ = 0 := lie_eq_zero_comm.1 (torus.lie_rotationAxis hh _)
  refine ⟨D.torusNorm h u, below, c, ?_, ?_⟩
  · calc _ = D.innerAut ℝ (c + π • y) := by
          simp [torus.map_torusNorm_eq_innerAut hh polar, c, axis]
      _ = _ := by
          rw [D.innerAut_add_of_commute (by simp [commute]),
            D.innerAut_pi_smul (mem_periodPoints torus.mem).1]
  · calc _ ≤ (n * Module.finrank ℚ K * (τ (s + 40) : ℝ)⁻¹) ^ 2 := by
          grw [torus.hodgeNormSq_rotationAxis_le hh graded, near]
      _ ≤ _ := by grw [GrowthScale.mul_inv_le_inv (s := s) (by small [hK.finrank_le, disc.dim_le])]

end IsTorusAt

/-- Let `a ∈ 𝔤_ℚ` satisfy `[a, y] = 0` for a point `y ∈ 𝔤_ℝ` of the hermitian symmetric domain. Then
`ad a` is a polynomial with rational coefficients in an automorphism of `𝔤_ℚ` that preserves the
domain and fixes `y`. So what commutes with all such automorphisms commutes with `ad a`. -/
theorem exists_mem_rationalGroup_ad_mem_adjoin {a} (hy : y ∈ D.domain) (mem : a ∈ D.stabilizer y) :
    ∃ α ∈ D.rationalGroup, α • y = y ∧ D.ad ℚ a ∈ Algebra.adjoin ℚ {α.1} := by
  -- It is a polynomial in `ad h`, for a grading `h` in the double centraliser of `a` over a number
  -- field `K`. Bounds are not needed, so any fast growth scale `τ` and large level `s` will do.
  have line := isTorusAt_span hy mem
  have torus := line.centralizer_centralizer
  let τ := Size.𝒮
  obtain ⟨s, disc, den⟩ :=
    ((D.eventually_discrLE τ).and (τ.eventually_le (D.den (ℚ ∙ a).centralizer))).exists
  obtain ⟨K, hK, h, h_mem, graded,
      generates : (ℚ ∙ a).complexSpan ≤ D.polynomialsIn (D.ad ℂ (algebraMap K ℂ ∘ h))⟩ :=
    line.exists_isSmallNumberField_le_polynomialsIn Size.absorbs_ack.dimAbsorbs.two_pow_of_ack disc
      (mod_cast den)
  -- Let `α` be the norm at an element with independent conjugates.
  have := hK.numberField
  obtain ⟨u, -, -, independent⟩ := hK.exists_independent
  let α := D.torusNorm h u
  have hh := graded.mem_cocharacters h_mem
  obtain ⟨fixes : α • y = y, rational : α ∈ D.rationalGroup⟩ := torus.torusNorm_fixes hh u
  -- So `ad a` is a polynomial in `α` over `ℂ`, and then over `ℚ`.
  have complex : D.ad ℂ (algebraMap ℚ ℂ ∘ a) ∈ Algebra.adjoin ℂ {α.1.map ((↑) : ℚ → ℂ)} :=
    Algebra.adjoin_singleton_le (torus.ad_mem_adjoin_torusNorm hh independent _)
      (generates (Submodule.algebraMap_comp_mem_piBaseChange_iff.2 (by simp)))
  exact ⟨α, rational, fixes,
    mem_adjoin_of_map_mem ℂ (by rwa [D.map_ad, Set.image_singleton])⟩

end HermitianDatum
