import Lib.Analysis.Fourier.Torus
import Lib.Combinatorics.CardBound
import Lib.Elimination.Ideal.Cramer
import Lib.Elimination.Tactic
import Lib.Theta.Identities.Level

/-!
# Fourier series of theta constants

This file expands theta constants in Fourier series, so that the relations between them can be
conjugated and their coefficients bounded. The theta nulls of level `M` are the theta constants with
characteristics in `(1 / M) ℤ ^ (2 g)`, as functions of `τ` in Siegel space of genus `g = |ι|`. A
Fourier series is a sum of terms `a T exp (π i tr (T τ) / M²)` over positive semidefinite integer
matrices `T` (`HasFourierSeries`).

A product of theta series is a series over tuples of integer vectors, and `T` is the Gram matrix
`Vᵀ V` of the columns of the matrix `V` whose rows are the vectors of the tuple.
So polynomials in the theta nulls and in `M / (2 π i)` times their gradients have Fourier
series (`exists_linearMap_hasFourierSeries`). For a polynomial over `ℤ[ζ]`, where
`ζ = exp (π i / M²)`, the first coefficients lie in `ℤ[ζ]` and are small: their degrees and
logarithmic heights are bounded by a term `σ s` of a fast-growing sequence (`GrowthScale`). The
substitution `ζ ↦ ζ ^ k` replaces the characteristic `(a, b)` by `(a, k b)`, so relations between
theta nulls can be conjugated (`eval_map_theta_twistChar_eq_zero`). The series are used for Siegel's
vanishing theorem and for the equations of the cone of theta nulls.

Reference: Igusa, Theta Functions, 1972; rationality and bounded denominators: Shimura, On the
Fourier coefficients of modular forms of several variables, 1975.
-/

open Complex Matrix MvPolynomial Size
open scoped FourierTransform Real

noncomputable section

namespace SiegelSpace

variable {ι L : Type} {M : ℕ} [NeZero M]

local notation "ζ" => thetaRootOfUnity M

/-! ### The terms of a theta series -/

/-- The twist `(a, k b)` of an integer vector `l = (a, b)`. Raising the roots of unity in the
Fourier series of a theta constant to the power `k` twists the numerator of its characteristic. -/
def twistChar (k : ℕ) (l : ι ⊕ ι → ℤ) : ι ⊕ ι → ℤ := Sum.elim (l ∘ .inl) (k • l ∘ .inr)

@[simp] theorem twistChar_one (l : ι ⊕ ι → ℤ) : twistChar 1 l = l := by
  simp [twistChar]

/-- A root of unity of order dividing `2 M²` is a power of `ζ`, so it has size `b` over `ζ` for
`b ≥ 2 M²`. -/
theorem _root_.Size.mem_smallPolyValues_of_pow_eq_one {b : ℕ} (hb : 2 * M ^ 2 ≤ b) {a : ℂ}
    (root : a ^ (2 * M ^ 2) = 1) : a ∈ smallPolyValues b {ζ} := by
  obtain ⟨k, lt, rfl⟩ := isPrimitiveRoot_thetaRootOfUnity.eq_pow_of_pow_eq_one root
  exact smallPolyValues_mono (by omega) subset_rfl
    (pow_mem_smallPolyValues_mul (mem_smallPolyValues_self le_rfl rfl) k)

variable [Fintype ι]

/-- If the genus `g` is at most `σ s`, the dimension `g (g + 1) / 2` of Siegel space is at most
`σ (s + 3)`. -/
theorem card_sym2_le {σ : GrowthScale} {s : ℕ} (hι : Fintype.card ι ≤ σ s) :
    Fintype.card (Sym2 ι) ≤ σ (s + 3) := by
  grw [Sym2.card, Nat.choose_le_pow]
  small

/-- Let `l = (a, b)` be an integer vector. The term of index `n` of the theta constant with the
characteristic `(a, k b) / M` is `(ζ ^ k) ^ ((2 v - a)·b) exp (π i v·τv / M²)`. Here `v = M n + a`
and `ζ = exp (π i / M²)`. -/
theorem thetaTerm_twistChar (τ : SiegelSpace ι) (k : ℕ) (l : ι ⊕ ι → ℤ) (n : ι → ℤ) :
    letI v := M • n + l ∘ .inl
    τ.thetaTerm (twistChar k l · / M) 0 n =
      (ζ ^ k) ^ ((2 • v - l ∘ .inl) ⬝ᵥ l ∘ .inr) *
        exp (π * I / M ^ 2 * ((↑) ∘ v ⬝ᵥ τ.val *ᵥ (↑) ∘ v)) := by
  -- The index of the term is `v / M`. Compare the exponents, coordinate by coordinate.
  have M_ne : (M : ℂ) ≠ 0 := NeZero.ne _
  set v := M • n + l ∘ .inl
  have index : (fun j ↦ (n j + (twistChar k l (.inl j) / M : ℝ) : ℂ)) = (M : ℂ)⁻¹ • (↑) ∘ v := by
    simp [v, twistChar, _root_.funext_iff, field]
  simp only [thetaTerm, index, thetaRootOfUnity, ← exp_int_mul, ← exp_nat_mul, ← exp_add,
    mulVec_smul, dotProduct, Int.cast_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine congrArg exp (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [twistChar, v]
  field

/-! ### Exponents -/

variable (ι) in
/-- The exponents of Fourier series on Siegel space: the positive semidefinite integer matrices. -/
abbrev FourierExponent : Type := {T : Matrix ι ι ℤ // T.PosSemidef}

variable [Fintype L]

/-- At most `(2 B + 1) ^ n` exponents have trace at most `B`, where `n` is the dimension of Siegel
space. -/
theorem exists_finset_trace_le (B : ℕ) : ∃ S : Finset (FourierExponent ι),
    (∀ T, T ∈ S ↔ T.1.trace ≤ B) ∧ S.card ≤ (2 * B + 1) ^ Fintype.card (Sym2 ι) := by
  -- Such a matrix is symmetric, and the trace bounds its diagonal, hence all its entries.
  let entries (T : FourierExponent ι) : Sym2 ι → ℤ :=
    Sym2.lift ⟨T.1, fun j k ↦ (T.2.isHermitian.apply j k).symm⟩
  have injective : entries.Injective := fun _ _ eq ↦ Subtype.ext (congrArg ofSym2 eq)
  have diag_le (T : FourierExponent ι) (j) : T.1 j j ≤ T.1.trace :=
    Finset.single_le_sum (fun j _ ↦ T.2.diag_nonneg) (Finset.mem_univ j)
  obtain ⟨S, eq, card_le⟩ := injective.injOn.exists_finset_card_le_of_abs_le
    fun T (le : T ∈ {T : FourierExponent ι | T.1.trace ≤ B}) ↦
      Sym2.ind fun j k ↦ (T.2.abs_apply_le (diag_le T) j k).trans le
  exact ⟨S, Set.ext_iff.1 eq, card_le⟩

/-- The entries of integer vectors are at most the trace of their Gram matrix, the sum of their
squares. -/
theorem abs_le_trace_gram (v : L → ι → ℤ) (i j) : |v i j| ≤ ((of v)ᵀ * of v).trace :=
  calc |v i j| ≤ v i j ^ 2 := by grw [← sq_abs, ← Int.le_self_sq]
    _ ≤ ∑ p : ι × L, v p.2 p.1 ^ 2 :=
      Finset.single_le_sum (fun p _ ↦ sq_nonneg (v p.2 p.1)) (Finset.mem_univ (j, i))
    _ = _ := by simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, sq]

/-! ### Fourier series -/

variable {F : SiegelSpace ι → ℂ} {a : FourierExponent ι → ℂ}

variable (M) in
/-- The function `exp (π i tr (T τ) / M²)` on Siegel space. In genus one it is the power `T` of
`exp (π i τ / M²)`. -/
def fourierMonomial (τ : SiegelSpace ι) (T : FourierExponent ι) : ℂ :=
  exp (π * I / M ^ 2 * (T.1.map Int.cast * τ.val).trace)

variable (M F a) in
/-- The function `F` on Siegel space has a Fourier series of level `M` with the coefficients `a`:
the series converges absolutely to `F` at every point. -/
def HasFourierSeries : Prop :=
  ∀ τ : SiegelSpace ι, HasSum (fun T ↦ a T * τ.fourierMonomial M T) (F τ)

/-- A function with a Fourier series is zero if and only if all coefficients are zero. -/
theorem HasFourierSeries.eq_zero_iff (hF : HasFourierSeries M F a) : F = 0 ↔ a = 0 := by
  refine ⟨fun zero ↦ funext fun T ↦ ?_, fun zero ↦ funext fun τ ↦ (hF τ).unique (by simp [zero])⟩
  -- Add a real matrix `M² (x + xᵀ)` to a point `τ`. As a function of `x`, `F` has the terms at `τ`
  -- as its Fourier coefficients.
  classical
  let τ : SiegelSpace ι := imDiagonal 1
  suffices ‖a T * τ.fourierMonomial M T‖ ≤ 0 by
    simpa [fourierMonomial] using norm_le_zero_iff.1 this
  refine TorusFourier.norm_le_of_hasSum (c := fun T ↦ a T * τ.fourierMonomial M T)
    (e := fun T (p : ι × ι) ↦ T.1 p.1 p.2)
    (fun _ _ eq ↦ Subtype.ext (ext fun j k ↦ congrFun eq (j, k))) (fun x ↦ ?_) T
  let X : Matrix ι ι ℂ := .of fun j k ↦ M ^ 2 * x (j, k)
  have im_eq : (τ.val + (X + Xᵀ)).map im = τ.imPart := by
    ext
    simp [X, imPart, sq]
  let τ' : SiegelSpace ι :=
    ⟨_, τ.isSymm.add (isSymm_add_transpose_self X), by simpa only [im_eq] using! τ.posDef_im⟩
  refine ⟨_, (hF τ').congr_fun fun ⟨T, hT⟩ ↦ ?_, by simp [zero]⟩
  -- The exponent changes by `π i tr (T (x + xᵀ)) = 2 π i ∑ T j k * x j k`.
  have transpose : (T.map Int.cast * Xᵀ).trace = M ^ 2 * ∑ p : ι × ι, (T p.1 p.2 * x p : ℂ) := by
    simp [X, trace, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm]
  have symm : (T.map Int.cast * X).trace = (T.map Int.cast * Xᵀ).trace := by
    rw [← trace_transpose_mul, ← transpose_map, show Tᵀ = T from hT.isHermitian]
  simp only [fourierMonomial, mul_assoc, Real.fourierChar_apply, ← exp_add, τ', mul_add, trace_add,
    symm, transpose]
  congr 2
  push_cast
  field [NeZero.ne (M : ℂ)]

/-! ### Polynomials in theta constants -/

/-- **Products of theta constants have Fourier series over `ℤ[ζ]`**, where `ζ = exp (π i / M²)`. For
each `i` take the characteristic `l i / M`, and the theta constant (`o i = none`) or `M / (2 π i)`
times the derivative of the theta function in `z j` at `z = 0` (`o i = some j`). Write `θ k τ i` for
this factor at the point `τ` and the characteristic twisted by `k` (`twistChar`). The untwisted
product `∏ i, θ 1 τ i` has Fourier coefficients `a T` with two properties.
* The first coefficients are small. Let a term `σ s` of a fast-growing sequence bound the genus `g`,
  the number of factors, the level `M` and the trace of `T`. Then `a T` is an integer polynomial in
  `ζ` of degree at most `n = σ (s + 10)` and `ℓ¹`-norm at most `2 ^ n`.
* An endomorphism `φ` of `ℂ` with `φ ζ = ζ ^ k` takes the `a T` to the coefficients of
  `∏ i, θ k τ i`. -/
theorem exists_hasFourierSeries_prod (l : L → ι ⊕ ι → ℤ) (o : L → Option ι) :
    letI θ (k : ℕ) (τ : SiegelSpace ι) (i : L) : ℂ :=
      τ.weightedTheta ((o i).elim 1 (M • X ·)) (twistChar k (l i) · / M) 0
    ∃ a : FourierExponent ι → ℂ,
      (∀ {σ : GrowthScale} {s : ℕ}, Fintype.card ι ≤ σ s → Fintype.card L ≤ σ s → M ≤ σ s →
        ∀ T : FourierExponent ι, T.1.trace ≤ σ s → a T ∈ smallPolyValues (σ (s + 10)) {ζ}) ∧
      ∀ (φ : ℂ →+* ℂ) (k : ℕ), φ ζ = ζ ^ k →
        HasFourierSeries M (fun τ ↦ ∏ i, θ k τ i) (φ ∘ a) := by
  -- Multiply out. A tuple `n` of indices gives integer vectors `v n`. Its term is a product `c n`
  -- of integers and roots of unity times the monomial of their Gram matrix. The coefficient of `T`
  -- comes from the finite set `S T` of the tuples with this Gram matrix.
  let v (n : L → ι → ℤ) (i) := M • n i + l i ∘ .inl
  let ω (n i) := ζ ^ ((2 • v n i - l i ∘ .inl) ⬝ᵥ l i ∘ .inr)
  let d (n i) : ℂ := ((o i).elim 1 (v n i) : ℤ) * ω n i
  let c (n) := ∏ i, d n i
  let gram (n) : FourierExponent ι := ⟨_, posSemidef_conjTranspose_mul_self (of (v n))⟩
  -- The sets `S T` are finite, because the trace of the Gram matrix bounds the entries.
  have injective : Function.Injective fun n ↦ (v n).uncurry :=
    fun n n' eq ↦ by simpa [v, _root_.funext_iff, NeZero.ne M] using eq
  have abs_le (T) (n) (eq : n ∈ gram ⁻¹' {T}) (p : L × ι) : |v n p.1 p.2| ≤ T.1.trace.toNat :=
    eq ▸ (abs_le_trace_gram (v n) ..).trans (Int.self_le_toNat _)
  choose S (fibre : ∀ T, ↑(S T) = gram ⁻¹' {T})
    (card_le : ∀ T, (S T).card ≤ (2 * T.1.trace.toNat + 1) ^ Fintype.card (L × ι))
    using fun T ↦ injective.injOn.exists_finset_card_le_of_abs_le (abs_le T)
  refine ⟨fun T ↦ ∑ n ∈ S T, c n, fun {σ s} hι hL hM T low ↦ ?_, fun φ k hφ τ ↦ ?_⟩
  · -- A coefficient is a sum of few products of small factors.
    replace low : T.1.trace.toNat ≤ σ s := Int.toNat_le.2 low
    suffices ∀ n ∈ S T, c n ∈ smallPolyValues (σ (s + 9)) {ζ} from
      sum_mem_smallPolyValues ((card_le T).trans (by small)) this
    intro n hn
    have entry_le (i j) : (v n i j).natAbs ≤ σ s := by
      grind [abs_le T n ((fibre T).le hn) (i, j)]
    have factor_le (i) : ((o i).elim 1 (v n i)).natAbs ≤ σ s := by
      cases o i <;> simp [entry_le, σ.one_le]
    have root_small (i) : ω n i ∈ smallPolyValues (σ (s + 5)) {ζ} :=
      mem_smallPolyValues_of_pow_eq_one (by small) (thetaRootOfUnity_zpow_pow _)
    small [c, d, factor_le, root_small]
  · -- Group the terms by their Gram matrices `T`, for which `tr (T τ) = ∑ v i·τ v i`.
    have pairing (n) : ((gram n).1.map Int.cast * τ.val).trace =
        ∑ i, (↑) ∘ v n i ⬝ᵥ τ.val *ᵥ (↑) ∘ v n i := by
      let V := (of (v n)).map (Int.cast : ℤ → ℂ)
      have cast : (gram n).1.map Int.cast = Vᵀ * V := Matrix.map_mul (f := Int.castRingHom ℂ)
      rw [cast, Matrix.mul_assoc, trace_mul_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (dotProduct_mulVec ..).symm
    let x (i s) : ℝ := twistChar k (l i) s / M
    have term (n i) : eval (fun j ↦ (n i j + x i (.inl j) : ℂ)) ((o i).elim 1 (M • X ·)) *
        τ.thetaTerm (x i) 0 (n i) =
          φ (d n i) * exp (π * I / M ^ 2 * ((↑) ∘ v n i ⬝ᵥ τ.val *ᵥ (↑) ∘ v n i)) := by
      -- The weight has the value `1` or `v n i j`, and `φ ζ = ζ ^ k`.
      rw [thetaTerm_twistChar, map_mul, map_intCast, map_zpow₀, hφ, mul_assoc]
      congr 1
      cases o i <;> simp [v, x, twistChar, mul_add, mul_div_cancel₀, NeZero.ne M]
    -- So the product of the series is the series of the `f n`.
    let f (n) := φ (c n) * τ.fourierMonomial M (gram n)
    have product : HasSum f (∏ i, τ.weightedTheta ((o i).elim 1 (M • X ·)) (x i) 0) := by
      refine (RCLike.hasSum_pi_prod fun i ↦
        (τ.summable_eval_mul_thetaTerm _ (x i) 0).hasSum).congr_fun fun n ↦ ?_
      simp only [f, c, term, fourierMonomial, pairing, Finset.prod_mul_distrib, Finset.mul_sum,
        exp_sum, map_prod]
    refine (product.tsum_fiberwise gram).congr_fun fun T ↦ ?_
    calc φ (∑ n ∈ S T, c n) * τ.fourierMonomial M T
        = ∑ n ∈ S T, φ (c n) * τ.fourierMonomial M T := by rw [map_sum, Finset.sum_mul]
      _ = ∑ n ∈ S T, f n :=
        Finset.sum_congr rfl fun n hn ↦ by rw [← show gram n = T from (fibre T).le hn]
      _ = ∑' n : gram ⁻¹' {T}, f n := by rw [← fibre, Finset.tsum_subtype']

/-- **Polynomials in theta constants have Fourier series over `ℤ[ζ]`.** For each variable `c` take
the theta constant with characteristic `l c / M` (`o c = none`) or `M / (2 π i)` times a derivative
at `z = 0` (`o c = some j`). Write `θ k τ c` for this number at the point `τ` and the characteristic
`(a, k b)` in place of `(a, b)` (`twistChar`). For a polynomial `Q`, the function `Q(θ 1 τ)` of `τ`
has Fourier coefficients `E Q T` that are linear in `Q`, with two properties.
* The first coefficients are small. Size `n` means degree at most `n` and `ℓ¹`-norm at most `2 ^ n`.
  If a term `σ s` of a fast-growing sequence (`GrowthScale`) bounds the sum of `g`, `M` and the
  number of variables, the size of `Q` over `ℤ[ζ]` and the trace of `T`, then `E Q T` has size
  `σ (s + 15)`.
* An endomorphism `φ` of `ℂ` with `φ ζ = ζ ^ k` takes the `E Q T` to the coefficients of the image
  of `Q` at `θ k τ`. -/
theorem exists_linearMap_hasFourierSeries {κ : Type} [Fintype κ] (l : κ → ι ⊕ ι → ℤ)
    (o : κ → Option ι) :
    letI θ (k : ℕ) (τ : SiegelSpace ι) (c : κ) : ℂ :=
      τ.weightedTheta ((o c).elim 1 (M • X ·)) (twistChar k (l c) · / M) 0
    ∃ E : MvPolynomial κ ℂ →ₗ[ℂ] FourierExponent ι → ℂ,
      (∀ {σ : GrowthScale} {s : ℕ}, Fintype.card ι + Fintype.card κ + M ≤ σ s →
        ∀ Q ∈ smallPolysOver (σ s) {ζ} κ, ∀ T : FourierExponent ι, T.1.trace ≤ σ s →
          E Q T ∈ smallPolyValues (σ (s + 15)) {ζ}) ∧
      ∀ (φ : ℂ →+* ℂ) (k : ℕ), φ ζ = ζ ^ k → ∀ Q : MvPolynomial κ ℂ,
        HasFourierSeries M (fun τ ↦ eval (θ k τ) (Q.map φ)) (φ ∘ E Q) := by
  -- The monomial `m` is a product with `m c` factors for each `c`. Let `A m` be its coefficients.
  choose A A_small series using fun m : κ →₀ ℕ ↦
    exists_hasFourierSeries_prod (M := M) (L := Σ c, Fin (m c)) (l ·.1) (o ·.1)
  let E := (basisMonomials κ ℂ).constr ℂ A
  have value (Q T) : E Q T = ∑ m ∈ Q.support, Q.coeff m * A m T :=
    (congrFun (Module.Basis.constr_apply ..) T).trans (Finset.sum_apply ..)
  refine ⟨E, fun {σ s} data_le Q hQ T low ↦ ?_, fun φ k hφ Q τ ↦ ?_⟩
  · -- A small polynomial has few terms, of small degree and with small coefficients.
    have degree_le : Q.totalDegree ≤ σ s := totalDegree_le_of_mem_smallPolysOver hQ
    rw [value]
    refine sum_mem_smallPolyValues (s := s + 14)
      ((card_support_le_pow_of_totalDegree_le degree_le).trans (by small)) fun m hm ↦ ?_
    have factors : Fintype.card (Σ c, Fin (m c)) ≤ σ s := by
      simpa [Finsupp.sum_fintype] using (le_totalDegree hm).trans degree_le
    have coeff_small : Q.coeff m ∈ smallPolyValues (σ s) {ζ} := coeff_mem_smallPolyValues hQ m
    have term_small : A m T ∈ smallPolyValues (σ (s + 10)) {ζ} :=
      A_small m (by omega) factors (by omega) T low
    exact smallPolyValues_mono (by small) subset_rfl
      (mul_mem_smallPolyValues_add coeff_small term_small)
  · -- Add up the series of the monomials, times the images of the coefficients of `Q`.
    let θ (c) := τ.weightedTheta ((o c).elim 1 (M • X ·)) (twistChar k (l c) · / M) 0
    have product (m) : HasSum (fun T ↦ φ (A m T) * τ.fourierMonomial M T) (∏ c, θ c ^ m c) := by
      simpa [θ, Fintype.prod_sigma] using! series m φ k hφ τ
    simpa [θ, value, eval₂_eq', Finset.sum_mul, mul_assoc] using
      hasSum_sum fun m _ ↦ (product m).mul_left (φ (Q.coeff m))

/-- **Conjugation of relations.** Let `σ` be an automorphism of `ℂ` whose inverse raises
`ζ = exp (π i / M²)` to the power `k`. If a complex polynomial `P` vanishes on the theta
constants with characteristics `l c / M` at every period matrix, then it also vanishes on the
images under `σ` of the theta constants with characteristics `twistChar k (l c) / M`. -/
theorem eval_map_theta_twistChar_eq_zero {σ : ℂ ≃+* ℂ} {k : ℕ} (hσ : σ.symm ζ = ζ ^ k)
    {κ : Type} [Fintype κ] (l : κ → ι ⊕ ι → ℤ) {P : MvPolynomial κ ℂ}
    (hP : ∀ τ : SiegelSpace ι, eval (fun c => τ.theta (l c · / M) 0) P = 0) (τ : SiegelSpace ι) :
    eval (fun c => σ (τ.theta (twistChar k (l c) · / M) 0)) P = 0 := by
  -- The Fourier coefficients of the relation are zero. Their conjugates are those of the conjugate
  -- relation between the twisted constants.
  obtain ⟨E, -, series⟩ := exists_linearMap_hasFourierSeries (M := M) l fun _ ↦ none
  simp only [Option.elim_none, weightedTheta_one] at series
  have zero : E P = 0 := (series (.id ℂ) 1 (by simp) P).eq_zero_iff.1 (funext (by simpa using hP))
  have conjugate : eval (fun c => τ.theta (twistChar k (l c) · / M) 0) (P.map σ.symm) = 0 :=
    congrFun ((series σ.symm k hσ P).eq_zero_iff.2 (by simp [zero])) τ
  -- Apply `σ` to this value.
  rw [eval_eq']
  simpa [eval₂_eq'] using congr(σ $conjugate)

end SiegelSpace

end
