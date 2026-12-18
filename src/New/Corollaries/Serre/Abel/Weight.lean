import Lib.Analysis.SumBounds
import Lib.Modular.Hecke.Isogeny

/-!
# Weights of isogenies attached to a matrix modulo `p`

The folder `Abel` solves Abel's problem, to find a function with a prescribed divisor, for the proof
of Serre uniformity (outlined in `Conjugates`). The Galois matrices between two conjugates of a
curve with small image lie in at most `12` hyperplanes of `M₂(𝔽_p)` (`Hyperplanes`). For each, we
want a function on the modular curve `X(p)`, regular on its open part `Y(p)`, with small poles at
the cusps and deep zeros at the images of a point `P` under the isogenies whose matrix lies in the
hyperplane. The `P` of this folder and of `HeckeDivisorBounds` is the conjugate `Q` of
`Intersection`, which evaluates the function at the point of small image, there called `P`, to count
the primes at which that point is congruent to the zeros. This file gives real weights,
`HeckeRelation` rounds them to multiplicities, `Series` solves the problem formally, `Pole` bounds
the poles, and `Zeros` has the main theorem (`exists_hasHeckeDivisor`).

An isogeny is an integer matrix `X` of determinant `m > 0`. Multiplicities `c(m, X mod p)` give the
divisor of a function if they are the principal part of a vector-valued modular function. By Serre
duality this means `∑ c(m, X) a(m, X) = 0` for the coefficients `a(m, X)`, after a finite Fourier
transform, of every modular form of weight two; the sum includes the constant terms, `m = 0`.
The weights `w` of isogenies, a word that here does
not mean the weight of a form, are a nonnegative real solution of these equations. Let `p` be a
prime, `ψ ≠ 0` in `M₂(𝔽_p)`, and `T` an integer with `1 ≤ T ≤ √p`, the range of degrees. Then `w`
(`isogenyWeight`) is `exp (-2 π m / T)` if `X mod p` lies in the hyperplane `tr (X adj ψ) = 0`, plus
`(T ^ 2 / p) exp (-2 π m T / p ^ 2)` if it lies on the line `𝔽_p ψ`. The first term asks for zeros
up to degree about `T`. The second cancels it in the equations: the line is the Fourier dual of the
hyperplane, and `∑ w a = 0` is the law of the form under `τ ↦ -1 / τ` at `τ = i p / T`
(`hasSum_hyperplane_add_line`). A larger `T` gives more zeros, and `T ^ 2 ≤ p` keeps the poles
small; later `T` is about `p ^ (1 / 2)` or `p ^ (1 / 4)`.

Main result (`sum_isogenyWeight_multiples_le`, used in `Zeros`): the multiples `k X` all give the
point `X P`, so for cyclic `X` their total weight, times a constant, bounds the order of the zero
there if `P` has no CM. It is `O(1)`, plus
`O(√(T / m))` on the hyperplane, plus `O(√(T ^ 3 / m))` on the line, as it consists of two theta
sums.

## Glossary

* determinant pairing, `detPairing`: the form `⟨X, Y⟩ = tr (X adj Y)`, the polar form of `det`.
* weight of an isogeny, `isogenyWeight`: the indicators of `ψ^⊥` and `𝔽_p ψ` times factors that
  decay with the degree (`decay`).

Defined in other files:

* `MatInt`, `MatMod p`, `reduce p`: the `2 × 2` matrices over `ℤ` and over `𝔽_p`, and reduction.
* sheet (`regularFunctions`): a function on `Y(p)` is a family of functions `f g` on `ℍ`, its
  sheets, for `g ∈ SL₂(𝔽_p)`, permuted by `SL₂(ℤ)`. The cusp `g` is `∞` on the sheet `f g`.
* `rowTransform` (`HeckeRelation`): the Fourier transform on `M₂(𝔽_p)` in the first row.
* pole coefficients, `poleCoeffs` (`HeckeRelation`): the transforms of the principal parts
  of modular functions.
* Borcherds input, `BorcherdsInput` (`HeckeRelation`): integer multiplicities `c`, at most a
  constant times the weights, that are the pole coefficients of a modular function over `ℤ`.
* order at a cusp, `cuspOrder` (`Series`): the number of points `X P`, with multiplicity, that tend
  to the cusp as `P → ∞`.
* `triangularExcess` (`Pole`): the factor `1` or `p` in the bound for this number.
* expected order, `expectedOrder` (`Zeros`): the sum `∑ₖ c(k X)`, the order of the zero at `X P`
  for cyclic `X` and `P` without CM.
* expected norm, `expectedNorm` (`Zeros`): the polynomial in `j` that the product of the sheets is
  to be.
* `HasHeckeDivisor` (`Zeros`): a function on `X(p)` with the zeros `X P`, bounded poles and
  normalised norm.
-/

open UpperHalfPlane Matrix Real Modular Finset

namespace Serre

variable {p : ℕ}

/-- The adjugate of a `2 × 2` matrix is `tr Y - Y`; in particular it is linear in `Y`. -/
theorem _root_.Matrix.adjugate_fin_two_eq_trace_smul_sub {R : Type*} [CommRing R]
    (Y : Matrix (Fin 2) (Fin 2) R) : Y.adjugate = Y.trace • 1 - Y := by
  simp [← Matrix.ext_iff, adjugate_fin_two, trace_fin_two]

/-- The determinant pairing `⟨X, ψ⟩ = tr (X adj ψ)` on `2 × 2` matrices over `𝔽_p`, as a bilinear
form. It is symmetric, with `⟨X, X⟩ = 2 det X`, and every hyperplane of matrices is `ψ^⊥` for some
`ψ`. -/
def detPairing : LinearMap.BilinForm (ZMod p) (MatMod p) where
  toFun ψ := traceLinearMap _ _ _ ∘ₗ .mulRight _ ψ.adjugate
  map_add' := by
    simp [LinearMap.ext_iff, adjugate_fin_two_eq_trace_smul_sub, add_smul, add_sub_add_comm,
      mul_add]
  map_smul' := by simp [LinearMap.ext_iff, adjugate_smul]

theorem detPairing_apply (ψ X : MatMod p) : detPairing ψ X = (X * ψ.adjugate).trace := rfl

/-- The determinant pairing in the entries of the two matrices. -/
theorem detPairing_fin_two (ψ X : MatMod p) :
    detPairing ψ X = X 0 0 * ψ 1 1 + X 1 1 * ψ 0 0 - X 0 1 * ψ 1 0 - X 1 0 * ψ 0 1 := by
  simp [detPairing_apply, trace_fin_two, Matrix.mul_apply, adjugate_fin_two]
  ring

/-! ### The weight -/

/-- The factor `exp (-2 π m / T)`, which is small for degrees `m` beyond `T`. It is `q ^ m` for
`q = exp (2 π i τ)` at `τ = i / T`. -/
noncomputable def decay (T : ℝ) (m : ℕ) : ℝ := exp (-2 * π * m / T)

theorem decay_pos (T : ℝ) (m : ℕ) : 0 < decay T m := exp_pos _

open Classical in
/-- The weight of an isogeny of degree `m` with reduction `X` modulo `p`: the sum of
`exp (-2 π m / T)` if `X` lies in the hyperplane `ψ^⊥`, and of `(T ^ 2 / p) exp (-2 π m T / p ^ 2)`
if it lies on the line `𝔽_p ψ`; so `T` is the range of degrees. It bounds the multiplicities of a
Borcherds input, up to a common factor. The two terms come from the law of weight two under
`τ ↦ -1 / τ`: with `q = exp (2 π i τ / p)` they are `q ^ m` at `τ = i p / T`, and `-p / τ ^ 2` times
`q ^ m` at `-1 / τ`. -/
noncomputable def isogenyWeight (ψ : MatMod p) (T : ℕ) (X : MatMod p) (m : ℕ) : ℝ :=
  (if X ∈ (detPairing ψ).ker then decay T m else 0) +
    if X ∈ ZMod p ∙ ψ then T ^ 2 / p * decay (p ^ 2 / T) m else 0

variable {T : ℕ} {ψ A : MatMod p}

/-- Multiplication by `g ∈ SL₂(𝔽_p)` carries the weights of `ψ` to those of `g ψ`. -/
theorem isogenyWeight_inv_mul (g : SpecialLinearGroup (Fin 2) (ZMod p)) (X : MatMod p) (m : ℕ) :
    isogenyWeight ψ T (g⁻¹.1 * X) m = isogenyWeight (g.1 * ψ) T X m := by
  have pairing : detPairing ψ (g⁻¹.1 * X) = detPairing (g.1 * ψ) X := by
    simp only [detPairing_apply, adjugate_mul_distrib, ← mul_assoc, trace_mul_cycle X, g.coe_inv]
  have multiple (t : ZMod p) : t • ψ = g⁻¹.1 * X ↔ t • (g.1 * ψ) = X := by
    rw [← mul_smul_comm]
    exact Units.eq_inv_mul_iff_mul_eq g.toGL
  classical
  simp only [isogenyWeight, LinearMap.mem_ker, pairing, Submodule.mem_span_singleton, multiple]

/-! ### The weight of the multiples of a matrix -/

/-- A partial theta sum is at most the Gaussian integral: for `b > 0` the `exp (-π (k / b) ^ 2)` for
`1 ≤ k ≤ M` add up to at most `b / 2`. -/
theorem sum_gaussian_le {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ∑ k ∈ Icc 1 M, exp (-(π / b ^ 2) * k ^ 2) ≤ b / 2 := by
  let f (x : ℝ) := exp (-(π / b ^ 2) * x ^ 2)
  have antitone : AntitoneOn f (Set.Icc 0 M) := fun x ⟨hx, _⟩ y _ le ↦ by
    simp only [f, neg_mul]
    gcongr
  calc _ = ∑ k ∈ range M, f (k + 1 : ℕ) := by
        rw [range_eq_Ico, sum_Ico_add' (fun k : ℕ ↦ f k), Ico_add_one_right_eq_Icc]
    _ ≤ ∫ x in Set.Ioi 0, f x := antitone.sum_range_le_integral
        (integrableOn_Ioi_exp_neg_mul_sq_iff.2 (by positivity)) fun _ _ ↦ exp_nonneg _
    _ = b / 2 := by rw [integral_gaussian_Ioi, div_div_cancel₀ pi_ne_zero, sqrt_sq hb.le]

variable [Fact p.Prime]

open Classical in
/-- Let `V` be a space of matrices modulo `p`, and let `0 < T ≤ p ^ 2` and `b, d ≥ 1`. The
`exp (-2 π k ^ 2 d / T)` over the `1 ≤ k ≤ M` with `k A ∈ V` add up to at most `b / 2`, provided
that `T ≤ b ^ 2 d` in case `A ∈ V`. The hypothesis `T ≤ p ^ 2` serves the case `A ∉ V`, where only
multiples `k` of `p` occur. -/
theorem sum_decay_multiples_le {V : Submodule (ZMod p) (MatMod p)} {T b : ℝ} {d : ℕ} (pos : 0 < T)
    (hT : T ≤ p ^ 2) (hb : 1 ≤ b) (hd : 1 ≤ d) (le : A ∈ V → T ≤ b ^ 2 * d) (M : ℕ) :
    ∑ k ∈ Icc 1 M with k • A ∈ V, decay T (k ^ 2 * d) ≤ b / 2 := by
  -- Only the multiples `k = e l` occur, where `e = 1` if `A ∈ V`, and `e = p` otherwise.
  obtain ⟨e, e_pos, T_le, dvd⟩ : ∃ e : ℕ, 0 < e ∧ T ≤ e ^ 2 * (b ^ 2 * d) ∧
      ∀ k : ℕ, k • A ∈ V → e ∣ k := by
    by_cases mem : A ∈ V
    · exact ⟨1, one_pos, by simpa using le mem, by simp⟩
    refine ⟨p, NeZero.pos p, by grw [← hb, ← hd]; simpa, fun k hk ↦ ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    exact by_contra fun ne ↦ mem ((V.smul_mem_iff ne).1 (by rwa [Nat.cast_smul_eq_nsmul]))
  calc _ ≤ ∑ k ∈ Icc 1 M with e ∣ k, decay T (k ^ 2 * d) := by
        gcongr with k
        · exact fun _ _ _ ↦ (decay_pos ..).le
        · exact dvd k
    _ ≤ ∑ l ∈ Icc 1 M, exp (-(π / b ^ 2) * l ^ 2) := by
        -- Half of the decay is enough.
        grw [sum_Icc_filter_dvd_le (fun _ ↦ (decay_pos ..).le) e_pos]
        unfold decay
        gcongr with l
        grw [neg_mul, neg_mul, neg_div, T_le, ← one_le_two (α := ℝ)]
        exact le_of_eq (by push_cast; field)
    _ ≤ b / 2 := sum_gaussian_le (by positivity) M

/-- **The weight of the multiples.** Consider an isogeny of degree `d ≥ 1` with reduction `A` modulo
`p`, and let `c ≥ 1`. Suppose that `T ≤ c ^ 2 d` if `A` is orthogonal to `ψ`, and `T ^ 3 ≤ c ^ 2 d`
if it is a multiple of `ψ`. Then the weights of its first `M` multiples add up to at most `c`. So
one may take `c = ⌈√(T ^ 3 / d)⌉` on the line, `c = ⌈√(T / d)⌉` elsewhere on the hyperplane, and
`c = 1` off both. -/
theorem sum_isogenyWeight_multiples_le (hT : 1 ≤ T) (hTp : T ^ 2 ≤ p) {c d : ℕ} (hc : 1 ≤ c)
    (hd : 1 ≤ d) (orthogonal : detPairing ψ A = 0 → T ≤ c ^ 2 * d)
    (parallel : A ∈ ZMod p ∙ ψ → T ^ 3 ≤ c ^ 2 * d) (M : ℕ) :
    ∑ k ∈ Icc 1 M, isogenyWeight ψ T (k • A) (k ^ 2 * d) ≤ c := by
  -- The weights are the terms of two theta sums, one for the hyperplane and one for the line.
  classical
  have p_pos := NeZero.pos p
  let θ (V : Submodule (ZMod p) (MatMod p)) (R : ℝ) :=
    ∑ k ∈ Icc 1 M with k • A ∈ V, decay R (k ^ 2 * d)
  have hyperplane : θ (detPairing ψ).ker T ≤ c / 2 :=
    sum_decay_multiples_le (by positivity) (mod_cast (by nlinarith : T ≤ p ^ 2))
      (mod_cast hc) hd (mod_cast orthogonal) M
  have line : θ (ZMod p ∙ ψ) (p ^ 2 / T) ≤ c * p / T ^ 2 / 2 := by
    have one_le : (1 : ℝ) ≤ c * p / T ^ 2 :=
      (one_le_div (by positivity)).2 (mod_cast (by nlinarith : T ^ 2 ≤ c * p))
    refine sum_decay_multiples_le (by positivity) (by grw [← hT]; simp) one_le hd (fun mem ↦ ?_) M
    field_simp
    exact mod_cast parallel mem
  calc _ = θ (detPairing ψ).ker T + T ^ 2 / p * θ (ZMod p ∙ ψ) (p ^ 2 / T) := by
        simp only [θ, isogenyWeight, sum_add_distrib, ← sum_filter, mul_sum]
    _ ≤ c / 2 + T ^ 2 / p * (c * p / T ^ 2 / 2 : ℝ) := by grw [hyperplane, line]
    _ = c := by field

/-- The weights fall fast beyond the degree `p ^ 2`: in degree `m > 0` they are at most
`2 (p ^ 2 / m) ^ 5`. -/
theorem isogenyWeight_le (hT : 1 ≤ T) (hTp : T ^ 2 ≤ p) {m : ℕ} (hm : 0 < m) :
    isogenyWeight ψ T A m ≤ 2 * (p ^ 2 / m) ^ 5 := by
  -- Use `x ^ 5 / 5! ≤ exp x` for both terms.
  have p_pos := NeZero.pos p
  have decay_le {R : ℝ} (pos : 0 < R) (le : R ≤ p ^ 2) : decay R m ≤ (p ^ 2 / m) ^ 5 := by
    grw [decay, neg_mul, neg_mul, neg_div, exp_neg, ← pow_div_factorial_le_exp _ (by positivity) 5,
      le, ← two_le_pi]
    field_simp
    norm_num [Nat.factorial]
  have hyperplane : decay T m ≤ (p ^ 2 / m) ^ 5 :=
    decay_le (by positivity) (mod_cast (by nlinarith : T ≤ p ^ 2))
  have line : T ^ 2 / p * decay (p ^ 2 / T) m ≤ (p ^ 2 / m) ^ 5 := by
    grw [decay_le (by positivity) (by grw [← hT]; simp), ← Nat.cast_pow T, hTp]
    simp [p_pos.ne']
  unfold isogenyWeight
  split_ifs <;> linarith [show 0 ≤ (p ^ 2 / m : ℝ) ^ 5 by positivity]

end Serre
