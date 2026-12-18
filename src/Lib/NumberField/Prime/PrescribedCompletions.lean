import Lib.NumberField.Discriminant.SmallField
import Lib.Padic.Place.Decomposition
import Lib.Polynomial.Norm.RootBound
import Lib.Polynomial.Roots.Hensel

/-!
# Totally real fields with large completions

This file shows that the totally real numbers are dense in `ℂ_l`
(`PadicPlace.exists_mem_totallyReal_abs_sub_lt`). By Krasner's lemma this says that every number
algebraic over `ℚ_l` lies in a completion of a totally real number field. Here `l` is a prime and
`v` an `l`-adic place of `ℂ`, that is, an isomorphism of `ℂ` with `ℂ_l`. A complex number is totally
real (imaginary) if all its conjugates are real (purely imaginary).

As `c = √(1 - 4 l)` lies in `ℚ_l`, a rational matrix is `l`-adically close to Hermitian matrices
over `ℚ(c)`, whose eigenvalues are totally real. The results are used in
`New.Shimura.CanonicalTower.QuasiSplit` and `New.Period.GaloisImage.Tate` to choose totally real
extensions of scalars.

Reference: Krasner's lemma and weak approximation; Chenevier, On number fields with given
ramification, 2004, Introduction, footnote 2.
-/

open Matrix Polynomial Topology

variable {l : ℕ} [Fact l.Prime]

namespace Complex

/-- The field of totally real numbers: the complex numbers whose images under all automorphisms of
`ℂ` are real. -/
def totallyReal : IntermediateField ℚ ℂ where
  carrier := {z | ∀ σ : ℂ ≃+* ℂ, star (σ z) = σ z}
  mul_mem' := by simp +contextual
  add_mem' := by simp +contextual
  inv_mem' := by simp +contextual
  algebraMap_mem' := by simp

/-- The images of `z` under all automorphisms of `ℂ` are purely imaginary (or zero). -/
def IsTotallyImaginary (z : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, star (σ z) = -σ z

/-- The product of two totally imaginary numbers is totally real. -/
theorem IsTotallyImaginary.mul_mem_totallyReal {a b : ℂ} (ha : a.IsTotallyImaginary)
    (hb : b.IsTotallyImaginary) :
    a * b ∈ totallyReal := fun σ ↦ by rw [map_mul, star_mul', ha, hb, neg_mul_neg]

/-- A totally imaginary number is a CM number. -/
theorem IsTotallyImaginary.mem_cmNumbers {z : ℂ} (hz : z.IsTotallyImaginary) : z ∈ cmNumbers :=
  fun σ ↦ by rw [hz σ, ← map_neg, ← show star z = -z from hz 1]

/-- A complex number whose conjugates are all real is algebraic. -/
theorem isAlgebraic_of_mem_totallyReal {z : ℂ} (real : z ∈ totallyReal) : IsAlgebraic ℚ z := by
  -- A transcendental `z` is conjugate to `z + i`, and the two cannot both be real.
  by_contra transcendental
  obtain ⟨φ, moves⟩ : ∃ φ : Gal(ℂ/ℚ), φ z = z + I :=
    Transcendental.exists_algEquiv_apply_eq_add transcendental (isIntegral_I ℚ).isAlgebraic
  have im_eq : z.im = 0 := conj_eq_iff_im.1 (real (.refl ℂ))
  simpa [moves, im_eq] using conj_eq_iff_im.1 (real φ)

/-- The square roots of a negative integer are totally imaginary. -/
theorem isTotallyImaginary_of_sq_eq {c : ℂ} {m : ℤ} (neg : m < 0) (sq_eq : c ^ 2 = m) :
    c.IsTotallyImaginary := fun σ ↦ by
  have conj : σ c ^ 2 = m := by rw [← map_pow, sq_eq, map_intCast]
  have re_eq : (σ c).re = 0 := sq_nonpos_iff.1 (by simp [conj, le_def, neg.le])
  simp [Complex.ext_iff, re_eq]

end Complex

/-- **Square roots in `ℚ_l`.** If the integer `m` is prime to `l` and congruent to a square `n²`
modulo `4 l`, then it is a square in `ℚ_l`. -/
theorem Padic.isSquare_intCast {m n : ℤ} (not_dvd : ¬ ↑l ∣ m) (dvd : (4 * l : ℤ) ∣ n ^ 2 - m) :
    IsSquare (m : ℚ_[l]) := by
  -- Write `n² - m = 4 l k`. Zero is a simple root of `X² - n X + l k` modulo `l`, so Hensel's
  -- lemma gives an `l`-adic root `x`, and `(n - 2 x)² = m`.
  obtain ⟨k, eq⟩ := dvd
  have prime_to : ¬ ↑l ∣ n := fun ⟨j, hj⟩ ↦ not_dvd ⟨l * j ^ 2 - 4 * k, by grind⟩
  let F : ℤ[X] := X ^ 2 - C n * X + C (l * k)
  obtain ⟨x, root⟩ := F.exists_padic_root (p := l) (r := 0) (by simp [F]) (by simpa [F])
  replace root : x ^ 2 - n * x + l * k = 0 := by simpa [F] using root
  replace eq : (n ^ 2 - m : ℚ_[l]) = 4 * l * k := mod_cast eq
  exact ⟨n - 2 * x, by linear_combination -eq - 4 * root⟩

namespace PadicPlace

variable (v : PadicPlace l)

/-- The negative integer `1 - 4 l` has a nonzero square root in `ℚ_l`, and the image of this root in
`ℂ` is totally imaginary. -/
theorem exists_sq_eq_one_sub_four_mul :
    ∃ c ≠ 0, v.ofPadic c ^ 2 = 1 - 4 * l ∧ (v.ofPadic c).IsTotallyImaginary := by
  have not_dvd : ¬ (l : ℤ) ∣ 1 - 4 * l := by
    simpa [dvd_sub_left] using mod_cast (Fact.out : l.Prime).not_dvd_one
  obtain ⟨c, root⟩ := Padic.isSquare_intCast (n := 1) not_dvd (by simp)
  have square : v.ofPadic c ^ 2 = (1 - 4 * l : ℤ) := by rw [← map_pow, sq, ← root, map_intCast]
  have neg : (1 - 4 * l : ℤ) < 0 := by linarith [NeZero.pos l]
  have ne : v.ofPadic c ^ 2 ≠ 0 := square.trans_ne (mod_cast neg.ne)
  exact ⟨c, by simpa using ne, mod_cast square, Complex.isTotallyImaginary_of_sq_eq neg square⟩

/-- **The totally real numbers are dense** in `ℂ` for the absolute value of a place. -/
theorem exists_mem_totallyReal_abs_sub_lt (z : ℂ) {ε : ℝ} (pos : 0 < ε) :
    ∃ α ∈ Complex.totallyReal, v.abs (z - α) < ε := by
  -- An algebraic number `θ` near `z` is, read in `ℂ_l`, an eigenvalue of a rational matrix `A`.
  obtain ⟨θ, integral, near⟩ := v.exists_isIntegral_abs_sub_lt z pos
  let P := IntermediateField.adjoin.powerBasis integral
  let A := (Algebra.leftMulMatrix P.basis P.gen).map (algebraMap ℚ ℂ_[l])
  have root : A.charpoly.IsRoot (v θ) := by
    rw [charpoly_map, charpoly_leftMulMatrix]
    simpa [P, IntermediateField.minpoly_gen] using
      aeval_algHom_apply v.toRingHom.toRatAlgHom θ (minpoly ℚ θ)
  -- Multiply the antisymmetric part of `A` by `c q`, for a rational `q` near `1 / c`. The
  -- characteristic polynomial of the new matrix is small at `θ`, so it has a root `α` near `θ`.
  obtain ⟨c, ne, -, imaginary⟩ := v.exists_sq_eq_one_sub_four_mul
  let B (q : ℚ_[l]) := A + ((c * q - 1) / 2) • (A - Aᵀ)
  have continuous : Continuous fun q ↦ ‖(B q).charpoly.eval (v θ)‖ := by
    simp only [eval_charpoly]
    fun_prop
  have small : ∀ᶠ q in 𝓝 c⁻¹, ‖(B q).charpoly.eval (v θ)‖ < ε ^ P.dim :=
    continuous.continuousAt.eventually_lt_const (by simp [B, ne, root.eq_zero, pos])
  obtain ⟨q, small⟩ := (Padic.denseRange_ratCast l).mem_nhds small
  obtain ⟨α, hα, close⟩ := (B q).charpoly_monic.exists_isRoot_norm_sub_lt pos.le (by simpa)
  obtain ⟨α, rfl⟩ := v.surjective α
  have close : v.abs (θ - α) < ε := by rwa [abs_apply, map_sub]
  refine ⟨α, fun φ ↦ ?_, by simpa using v.isPadic_abs.isNonarchimedean.abs_add_lt near close⟩
  -- The images of the new matrix under `Aut ℂ` are Hermitian, so those of `α` are real.
  let ψ := (v.symm.trans φ).toRingHom
  let C := (B q).map ψ
  have hermitian : C.IsHermitian := by
    have conj : star (ψ (algebraMap _ _ c)) = -ψ (algebraMap _ _ c) := imaginary φ
    ext i j
    simp [C, B, A, Algebra.smul_def (A := ℂ_[l]), conj, map_ofNat, -RCLike.star_def]
    ring
  have eigenvalue : C.charpoly.IsRoot (φ α) := by
    rw [charpoly_map]
    simpa [ψ] using hα.map ψ
  obtain ⟨r, -, eq⟩ :=
    hermitian.spectrum_eq_image_range.le (mem_spectrum_iff_isRoot_charpoly.2 eigenvalue)
  simp [← eq]

end PadicPlace
