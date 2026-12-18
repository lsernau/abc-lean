import Lib.Field.Automorphism.Complex
import Lib.LinearAlgebra.BaseChange.RationalRelation
import New.Corollaries.Serre.Abel.Weight
import Lib.Modular.Forms.Duality

/-!
# The Borcherds input: a linear relation among Hecke correspondences

This file finds the multiplicities of the zeros of the auxiliary function on `X(p)` for Serre
uniformity. As for a Borcherds product, they must be the principal part of a vector-valued modular
function. In level one every principal part occurs: that of `j - 744` is `q⁻¹`, and gives the
function `j(P) - j(τ)` with simple zeros at the images of `P` of degree one. In level `p` the forms
of weight two obstruct. Let `p` be a prime, `ψ ≠ 0` in `M₂(𝔽_p)` and `1 ≤ T ≤ √p`. The weight `w`
of an isogeny `X` (`isogenyWeight`) lives on the hyperplane `ψ^⊥` and the line `𝔽_p ψ`, and decays
with the degree `m`. A modular function over `ℤ` is a family `f Y` indexed by all `Y ∈ M₂(𝔽_p)`.

Main result (`nonempty_borcherdsInput`): there are `L > 0` and multiplicities `c(m, X mod p) ∈ ℕ`,
zero for large `m`, at most `20000 L w`, and at least `L` on `ψ^⊥` for `m ≤ T`, that are a
finite Fourier transform (`rowTransform`) of the principal part of a modular function over `ℤ`. This
is a *Borcherds input*. It gives a linear relation among Hecke correspondences: for every `P`
without CM the divisor `∑ c(X) [X P]` on `Y(p)` is principal (`Abel.Zeros`). Proof:
* By Serre duality, the obstructions are the pairings with forms of weight two.
* The law of such a form under `τ ↦ -1 / τ`, at `τ = i p / T`, says that it pairs to zero with
  `w` (`hasSum_hyperplane_add_line`).
* The obstructions are finitely many rational linear conditions. So a multiple of `w` can be cut off
  and rounded to an exact solution in integers (`exists_sum_nsmul_mem_of_hasSum`).
-/

open UpperHalfPlane Matrix Modular Real Finset
open ProfiniteInt (cyclotomic isUnit_cyclotomic)
open ZMod (stdAddChar dft)
open scoped MatrixGroups

namespace Serre

variable {p : ℕ} [Fact p.Prime]

/-- Orthogonality of characters in two variables: the `e(y ⬝ v / p)`, `y ∈ 𝔽_p²`, add up to `p ^ 2`
for `v = 0` and to `0` otherwise. Here and below `e(z) = exp (2 π i z)`. -/
theorem sum_stdAddChar_dotProduct (v : Fin 2 → ZMod p) :
    ∑ y, stdAddChar (y ⬝ᵥ v) = if v = 0 then (p ^ 2 : ℂ) else 0 := by
  calc _ = (∑ s, stdAddChar (s * v 0)) * ∑ t, stdAddChar (t * v 1) := by
        simp [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type, sum_mul_sum, dotProduct,
          AddChar.map_add_eq_mul]
    _ = _ := by simp [↓sum_stdAddChar, funext_iff, ← ite_and, and_comm, sq]

/-! ### The Fourier transform in the first row

A Borcherds product reads the multiplicities of its zeros off the principal part of a function with
values in a Weil representation. The family `f Y` is only permuted by `SL₂(𝔽_p)`, and
`rowTransform` turns this action into the Weil representation of `det`. The rest of this comment
derives its formula and can be skipped on a first reading.

`Abel.Series` matches two series in `x = e(P / p)` and `y = e(τ / p)`. One is the logarithm of
`∏ (1 - ζ ^ b x ^ a / y ^ d) ^ c(a d, !![a, b; 0, d])`, with `ζ = e(1 / p)`; its `k`-th terms for
`a`, `d` are `-k⁻¹ ∑_b c ζ ^ (b k) x ^ (k a) / y ^ (k d)`. The other is `-∑ η_M x ^ M / M`, where
the Hecke transform `η_M` of a modular function `f` is the sum of the `f Z (Z τ)` over
`Z = !![k, v; 0, a]` with `k a = M`, `0 ≤ v < a`. Let `φ Y` be the coefficient of `q ^ (-a d)` in
`f Y`. The diagonal `(k, a)` contributes to the coefficient of `y ^ (-k d)` in `η_M` the number `a`
times the mean of `e(-v d / p) φ !![k, v; 0, a]` over `v` modulo `p` (`heckeCoeff`). The series
match if this mean equals `∑_b c ζ ^ (b k)` for every residue `k`, and Fourier inversion in `k`
gives `c = rowTransform !![a, b; 0, d] φ`. All residues `k` and `a` occur, so singular indices `Y`
are needed. In level one there is no sum, and `c(m)` is the coefficient of `q ^ (-m)`. -/

variable (ψ X : MatMod p) (φ : MatMod p → ℂ)

/-- The Fourier transform in the first row: for a function `φ` on `M₂(𝔽_p)`, `rowTransform X φ` is
the mean of the `e(-(Y X)₁₂ / p) φ Y` over the `p ^ 2` matrices `Y` with the same second row as the
adjugate of `X`. At `X = !![a, b; 0, d]` it is the mean of the
`e(-(u b + v d) / p) φ !![u, v; 0, a]` over `u` and `v`, the expression derived above; the general
form respects the action of `SL₂(𝔽_p)` on the sheets (`rowTransform_inv_mul`). It turns the
permutations `Y ↦ γ Y`, `γ ∈ SL₂(𝔽_p)`, into the Weil representation of the quadratic form `det X`:
the translation `T` acts by the factor `e(det X / p)` (`rowTransform_T_mul`), and `S` by the
Fourier transform of `M₂(𝔽_p)`. -/
@[simps -isSimp]
noncomputable def rowTransform : (MatMod p → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := (p ^ 2 : ℂ)⁻¹ * ∑ y, stdAddChar (-(y ᵥ* X) 1) * φ (of ![y, X.adjugate.row 1])
  map_add' := by simp [mul_add, sum_add_distrib]
  map_smul' := by simp [mul_sum, mul_left_comm]

/-- For `det g = 1` the transform of `φ` at `g⁻¹ X` is that of `Y ↦ φ (Y g)` at `X`. -/
theorem rowTransform_inv_mul (g : SL(2, ZMod p)) :
    rowTransform (g⁻¹.1 * X) φ = rowTransform X fun Y => φ (Y * g.1) := by
  -- Substitute `y g` for the first row `y`. The second row is right, as `adj (g⁻¹ X) = adj X g`.
  rw [rowTransform_apply, rowTransform_apply,
    ← (vecMul_injective_of_isUnit g.toGL.isUnit).bijective_of_finite.sum_comp]
  simp [row_mul_eq_vecMul_row, adjugate_mul_distrib, adjugate_adjugate, ← mul_assoc, mul_adjugate]

/-- The translation `T = !![1, 1; 0, 1]` multiplies the transform at `X` by `e(det X / p)`. -/
theorem rowTransform_T_mul :
    rowTransform X (fun Y => φ (!![1, 1; 0, 1] * Y)) = stdAddChar X.det * rowTransform X φ := by
  -- It adds the second row `r` of `adj X` to the first row, and `(r X)₂ = det X`.
  have det_eq : (X.adjugate.row 1 ᵥ* X) 1 = X.det := by simpa using! congr($(adjugate_mul X) 1 1)
  rw [rowTransform_apply, rowTransform_apply, mul_left_comm, mul_sum _ _ (stdAddChar _)]
  refine congrArg _ (Fintype.sum_equiv (.addRight (X.adjugate.row 1)) _ _ fun y => ?_)
  simp [add_vecMul, det_eq, ← mul_assoc, ← AddChar.map_add_eq_mul]

/-- **Fourier inversion** in one entry. The transforms of `φ` at the `!![a, u; 0, d]`, summed over
`u` against `e(k u / p)`, give the mean over `b` of the `φ !![k, b; 0, a] e(-b d / p)`. -/
theorem sum_rowTransform_mul (k a d : ZMod p) :
    ∑ u, rowTransform !![a, u; 0, d] φ * stdAddChar (k * u) =
      (p : ℂ)⁻¹ * ∑ b, φ !![k, b; 0, a] * stdAddChar (b * -d) := by
  -- As a function of `u` the transform is the discrete Fourier transform of the right side `h k`.
  let h (k) := (p : ℂ)⁻¹ * ∑ b, φ !![k, b; 0, a] * stdAddChar (b * -d)
  have transform (u) : rowTransform !![a, u; 0, d] φ = (p : ℂ)⁻¹ * dft h u := by
    simp [rowTransform_apply, adjugate_fin_two, ← (finTwoArrowEquiv _).symm.sum_comp,
      Fintype.sum_prod_type, ZMod.dft_apply, h, mul_sum, AddChar.map_add_eq_mul]
    congr! 2
    ring
  calc _ = dft.symm (dft h) k := by
        simp only [transform, ZMod.invDFT_apply, smul_eq_mul, mul_sum]
        congr! 1
        ring_nf
    _ = h k := by rw [dft.symm_apply_apply]

/-- **The matrix `S` exchanges line and hyperplane.** For `ψ ≠ 0` there is an even function `K`
whose transform is the indicator of the line `𝔽_p ψ`, such that the transform of `Y ↦ p K(S Y)` is
the indicator of the hyperplane `ψ^⊥`. Here `S = !![0, -1; 1, 0]`. In the Weil representation `S`
acts as the Fourier transform of `M₂(𝔽_p)`, which exchanges the two indicators. -/
theorem exists_rowTransform_eq_indicator (hψ : ψ ≠ 0) : ∃ K : MatMod p → ℂ, (∀ Y, K (-Y) = K Y) ∧
    (∀ X, (Set.indicator (ZMod p ∙ ψ) 1 X : ℚ) = rowTransform X K) ∧
      ∀ X, (Set.indicator (detPairing ψ).ker 1 X : ℚ) =
        rowTransform X ((p : ℂ) • fun Y => K (reduce p ModularGroup.S * Y)) := by
  classical
  -- The indicator of a single matrix `Z` is the transform of the function `D Z`, which is
  -- `e((Y Z)₁₂ / p)` if `Y` has the second row of `adj Z`, and zero otherwise.
  let D (Z Y : MatMod p) : ℂ :=
    if Y.row 1 = Z.adjugate.row 1 then stdAddChar ((Y.row 0 ᵥ* Z) 1) else 0
  have point (X Z) : rowTransform X (D Z) = if X = Z then 1 else 0 := by
    -- The condition compares the first columns, and orthogonality the second columns.
    have eq_iff : X = Z ↔ X.adjugate.row 1 = Z.adjugate.row 1 ∧ Z.col 1 - X.col 1 = 0 := by
      simp [← Matrix.ext_iff, funext_iff, adjugate_fin_two]
      grind
    have term (y) : stdAddChar (-(y ᵥ* X) 1) * D Z (of ![y, X.adjugate.row 1]) =
        if X.adjugate.row 1 = Z.adjugate.row 1 then stdAddChar (y ⬝ᵥ (Z.col 1 - X.col 1))
        else 0 := by
      simp [D, ← AddChar.map_add_eq_mul, vecMul, dotProduct]
      ring_nf
    calc rowTransform X (D Z) = (p ^ 2 : ℂ)⁻¹ * if X.adjugate.row 1 = Z.adjugate.row 1 then
            ∑ y, stdAddChar (y ⬝ᵥ (Z.col 1 - X.col 1)) else 0 := by
          simp only [rowTransform_apply, term, sum_ite_irrel, sum_const_zero]
      _ = _ := by simp [↓sum_stdAddChar_dotProduct, eq_iff, ite_and, NeZero.ne]
  -- In `D Z (S Y)` the condition fixes the first row of `Y`, so the transform has a single term.
  have wave (X Z) : rowTransform X (fun Y => D Z (reduce p ModularGroup.S * Y)) =
      (p ^ 2 : ℂ)⁻¹ * stdAddChar (-detPairing Z X) := by
    have rows (y z) : reduce p ModularGroup.S * of ![y, z] = of ![-z, y] := by
      simp [← Matrix.ext_iff, Matrix.mul_apply]
    have phase : -detPairing Z X = -(Z.adjugate.row 1 ᵥ* X) 1 + -(X.adjugate.row 1 ᵥ* Z) 1 := by
      simp [detPairing_fin_two, adjugate_fin_two, vecMul, dotProduct]
      ring
    calc _ = (p ^ 2 : ℂ)⁻¹ * (stdAddChar (-(Z.adjugate.row 1 ᵥ* X) 1) *
            stdAddChar (-(X.adjugate.row 1 ᵥ* Z) 1)) := by
          simp [rowTransform_apply, rows, D, neg_vecMul, -ModularGroup.coe_S]
      _ = _ := by rw [phase, AddChar.map_add_eq_mul]
  -- Sum over the `Z = t ψ`. The points fill the line, and the waves cancel off the hyperplane.
  refine ⟨∑ t : ZMod p, D (t • ψ), fun Y => ?even, fun X => ?line, fun X => ?hyperplane⟩
  case even =>
    have neg (t : ZMod p) : D (t • ψ) (-Y) = D (-t • ψ) Y := by
      simp [D, adjugate_fin_two, funext_iff, neg_eq_iff_eq_neg, vecMul, dotProduct]
    simpa using Fintype.sum_equiv (.neg (ZMod p)) _ _ neg
  case line =>
    obtain ⟨t, rfl⟩ | none := em (∃ t : ZMod p, t • ψ = X)
    · -- Exactly one point of the sum is `X`, as `ψ ≠ 0`.
      simp [point, (smul_left_injective _ hψ).eq_iff, Submodule.smul_mem]
    · simp [point, Submodule.mem_span_singleton, eq_comm (a := X), not_exists.1 none]
  case hyperplane =>
    symm
    calc _ = p * ∑ t : ZMod p, rowTransform X fun Y => D (t • ψ) (reduce p ModularGroup.S * Y) := by
          simp [← sum_fn, -ModularGroup.coe_S]
      _ = p * ((p ^ 2 : ℂ)⁻¹ * ∑ t, stdAddChar (t * -detPairing ψ X)) := by
          simp only [wave, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum, mul_neg]
      _ = if detPairing ψ X = 0 then 1 else 0 := by simp [↓sum_stdAddChar, sq, NeZero.ne]
      _ = _ := by simp [Set.indicator_apply, apply_ite Rat.cast]

/-! ### Pole coefficients

A *form* of weight `k` (`forms p (MatMod p) k`) is a family `f Y`, `Y ∈ M₂(𝔽_p)`, of functions on
`ℍ` with expansions in `q = exp (2 π i τ / p)` (`QSeriesFunction`), such that
`f (γ Y) (γ τ) = (c τ + d) ^ k f Y τ` for `γ ∈ SL₂(ℤ)`. It is *arithmetic*, or *over `ℤ`*
(`arithmeticForms p k`), if its coefficients lie in `ℤ[ζ_p]` and `ζ_p ↦ ζ_p ^ s` takes `f Y` to
`f (diag(s, 1) Y)`. The case `k = 0` is that of modular functions. Think of `f Y τ` as a function of
the curve of `τ` and of two `p`-torsion points, the columns of `Y`, independent or not. The members
with `Y ∈ SL₂(𝔽_p)` are the sheets of a function on `Y(p)` (`regularFunctions`). -/

variable {f : MatMod p → QSeriesFunction p} {i : ℤ}

/-- For a modular function `f` the transform of the coefficients of `q ^ i` vanishes at `X` unless
`i + det X = 0` modulo `p`. This is the law under `τ ↦ τ + 1`. -/
theorem rowTransform_coeff_eq_zero (hf : f ∈ forms p (MatMod p) 0) (ne : i + X.det ≠ 0) :
    rowTransform X (fun Y => (f Y).series.coeff i) = 0 := by
  -- The transform is fixed by the factor `e((i + det X) / p) ≠ 1`.
  let φ (Y) := (f Y).series.coeff i
  have law : φ = stdAddChar (1 * i : ZMod p) • fun Y => φ (!![1, 1; 0, 1] * Y) :=
    funext (coeff_series_eq_stdAddChar_mul hf 1 · i)
  refine eq_zero_of_eq_stdAddChar_mul ne ?_
  simpa [rowTransform_T_mul, AddChar.map_add_eq_mul, mul_assoc, -cons_mul] using
    congr(rowTransform X $law)

/-- For a modular function `f` over `ℤ`, the Fourier transform (`rowTransform`) of the coefficient
of `q ^ i` in `f Y`, as a function of `Y`, is rational. So its pole coefficients are rational. -/
theorem exists_ratCast_eq_rowTransform (hf : f ∈ arithmeticForms p 0) :
    ∃ r : ℚ, r = rowTransform X fun Y => (f Y).series.coeff i := by
  -- The automorphism `ζ ↦ ζ ^ s` permutes the terms, multiplying the first row by `s`.
  refine Complex.mem_range_of_forall_ringEquiv_eq (algebraMap ℚ ℂ) fun σ _ => ?_
  let term (y) := stdAddChar (-(y ᵥ* X) 1) * (f (of ![y, X.adjugate.row 1])).series.coeff i
  have map_term (y) : σ (term y) = term ((cyclotomic σ).reduce p • y) := by
    simp [term, (hf.isConjugate σ _).map_coeff, map_stdAddChar, smul_vecMul]
  change σ ((p ^ 2 : ℂ)⁻¹ * ∑ y, term y) = (p ^ 2 : ℂ)⁻¹ * ∑ y, term y
  simp [map_term, ((isUnit_cyclotomic σ).map _).smul_bijective.sum_comp]

variable (p) in
/-- The arrays of *pole coefficients* of the modular functions over `ℤ`. An array is indexed by a
degree `m ≥ 0` and a matrix `X` modulo `p`. It belongs to the function `f Y`, `Y ∈ M₂(𝔽_p)`, if its
entry at `det X = m`, as for the reduction of an isogeny of degree `m`, is the Fourier transform
(`rowTransform`) at `X` of the coefficient of `q ^ (-m)` as a function of `Y`; the constant terms,
`m = 0`, are included. The entries with `det X ≠ m` are free. -/
def poleCoeffs : AddSubgroup (ℕ → MatMod p → ℚ) where
  carrier := {c | ∃ f ∈ arithmeticForms p 0, ∀ (m : ℕ) (X : MatMod p), X.det = m →
    rowTransform X (fun Y => (f Y).series.coeff (-m)) = c m X}
  zero_mem' := ⟨0, zero_mem _, by simp [← Pi.zero_def]⟩
  add_mem' := fun ⟨f, hf, eq_f⟩ ⟨g, hg, eq_g⟩ => ⟨f + g, add_mem hf hg, fun m X det_eq => by
    simp [← eq_f m X det_eq, ← eq_g m X det_eq, ← Pi.add_def]⟩
  neg_mem' := fun ⟨f, hf, eq_f⟩ => ⟨-f, neg_mem hf, fun m X det_eq => by
    simp [← eq_f m X det_eq, ← Pi.neg_def]⟩

/-- Let `f` be a modular function over `ℤ`, and let `k` be zero or prime to `p`. The Fourier
transforms (`rowTransform`) of the coefficients of `q ^ (k - m)` in `f Y`, for `m ≥ 0`, form a
rational array in `poleCoeffs p` that vanishes for large `m`. These `k` are the shifts in the
hypothesis of Serre duality (`exists_hasSum_dual`). -/
theorem exists_mem_poleCoeffs_eq_rowTransform (hf : f ∈ arithmeticForms p 0) {k : ℤ}
    (hk : k = 0 ∨ ¬(p : ℤ) ∣ k) : ∃ r ∈ poleCoeffs p, (∃ B, ∀ m ∉ Iic B, r m = 0) ∧
      ∀ m X, r m X = rowTransform X fun Y => (f Y).series.coeff (k - m) := by
  choose r hr using fun (m : ℕ) X => exists_ratCast_eq_rowTransform (i := k - m) X hf
  refine ⟨r, ?mem, ?finite, hr⟩
  case mem =>
    obtain rfl | not_dvd := hk
    · -- The array belongs to `f`.
      exact ⟨f, hf, fun m X _ => by simp [hr]⟩
    -- For `k` prime to `p` it vanishes where `det X = m`, so it belongs to the function `0`.
    refine ⟨0, zero_mem _, fun m X det_eq => ?_⟩
    have shifted : (k - m : ℤ) + X.det ≠ 0 := by
      simpa [det_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using not_dvd
    simp [hr, rowTransform_coeff_eq_zero X hf.mem_forms shifted, ← Pi.zero_def]
  case finite =>
    -- The coefficients vanish beyond the pole order `A`.
    obtain ⟨A, pole_le⟩ := LaurentSeries.exists_neg_le_orderTop_of_finite fun Y => (f Y).series
    refine ⟨A + k.toNat, fun m hm => funext fun X => ?_⟩
    have coeff_eq (Y) : (f Y).series.coeff (k - m) = 0 :=
      LaurentSeries.le_orderTop_iff.1 (pole_le Y) (k - m) (by grind)
    simpa [coeff_eq, ← Pi.zero_def] using hr m X

variable {l₀ : Module.Dual ℚ (ℕ → MatMod p → ℚ)} (hl₀ : ∀ c ∈ poleCoeffs p, l₀ c = 0)

include hl₀ in
open Function.Periodic in
/-- **An obstruction to principal parts is a form of weight two.** Let the `ℚ`-linear form `l₀`
vanish on the pole coefficients (`poleCoeffs`) of all arithmetic modular functions. Then there is a
form `u` of weight two with the following property. If `K` is even and its transform `r` is
rational, then the coefficient of `q ^ m` in `∑ K Y * u Y` is the value of `l₀` at the array that is
`r` in the degree `m` and zero in the other degrees. -/
theorem exists_hasSum_of_map_poleCoeffs_eq_zero : ∃ u ∈ forms p (MatMod p) 2,
    ∀ {K} {r : MatMod p → ℚ}, (∀ Y, K (-Y) = K Y) → (∀ X, r X = rowTransform X K) → ∀ τ : ℍ,
      HasSum (fun m : ℕ => qParam p τ ^ m * l₀ (Pi.single m r)) (∑ Y, K Y * u Y τ) := by
  -- In each degree `m` the form, composed with the transform, gives a complex linear form `l m`.
  -- The two agree where the transform is rational.
  let l (m : ℕ) := ∑ X, (l₀ (Pi.single m (Pi.single X 1)) : ℂ) • rowTransform X
  have l_eq (m : ℕ) {φ} {r : MatMod p → ℚ} (hr : ∀ X, r X = rowTransform X φ) :
      l m φ = l₀ (Pi.single m r) := by
    rw [pi_eq_sum_univ' r, ← LinearMap.coe_single ℚ]
    simp [l, ← hr, mul_comm]
  -- The sum of the `l m` kills the principal parts of functions, so Serre duality applies.
  have kills (f) (hf : f ∈ arithmeticForms p 0) (k) (hk : k = 0 ∨ ¬(p : ℤ) ∣ k) :
      HasSum (fun m : ℕ => l m fun Y => (f Y).series.coeff (k - m)) 0 := by
    -- The terms are the values of `l₀` at the finitely many parts of an array `r` that it kills.
    obtain ⟨r, mem, ⟨B, zero⟩, hr⟩ := exists_mem_poleCoeffs_eq_rowTransform hf hk
    have total : ∑ m ∈ Iic B, Pi.single m (r m) = r := funext fun m => by
      simpa [eq_comm] using zero m
    have sum_eq : ∑ m ∈ Iic B, (l₀ (Pi.single m (r m)) : ℂ) = 0 := by
      rw [← Rat.cast_sum, ← map_sum, total, hl₀ r mem, Rat.cast_zero]
    simp only [l_eq _ (hr _), ← sum_eq]
    exact hasSum_sum_of_ne_finset_zero fun m hm => by simp [zero m hm]
  obtain ⟨u, hu, expansion⟩ := exists_hasSum_dual kills
  exact ⟨u, hu, fun {K r} even hr τ => by simpa only [l_eq _ hr] using expansion K even τ⟩

include hl₀ in
open Function.Periodic ModularGroup in
/-- **The weights pair to zero with every obstruction.** Let `ψ ≠ 0` and `T > 0`, and let the
`ℚ`-linear form `l₀` vanish on the pole coefficients of all arithmetic modular functions. Write
`a m` and `b m` for its values at the indicators of the hyperplane `ψ^⊥` and of the line `𝔽_p ψ` in
the degree `m`. Then `∑ exp (-2 π m / T) a m + ∑ (T ^ 2 / p) exp (-2 π m T / p ^ 2) b m = 0`. The
factors are the two terms of `isogenyWeight`. -/
theorem hasSum_hyperplane_add_line (hψ : ψ ≠ 0) {T : ℝ} (pos : 0 < T) : HasSum (Sum.elim
      (fun m => decay T m * l₀ (Pi.single m (Set.indicator (detPairing ψ).ker 1)))
      fun m => T ^ 2 / p * decay (p ^ 2 / T) m * l₀ (Pi.single m (Set.indicator (ZMod p ∙ ψ) 1)))
    0 := by
  -- The two series are values of a form of weight two, at `τ = i p / T` and at `S τ = -1 / τ`.
  have p_pos := NeZero.pos p
  have p_ne : (p : ℂ) ≠ 0 := NeZero.ne _
  have T_ne : (T : ℂ) ≠ 0 := mod_cast pos.ne'
  obtain ⟨u, hu, expansion⟩ := exists_hasSum_of_map_poleCoeffs_eq_zero hl₀
  obtain ⟨K, even, line, hyperplane⟩ := exists_rowTransform_eq_indicator ψ hψ
  let τ : ℍ := ⟨(p / T : ℝ) * Complex.I, by rw [Complex.mul_I_im, Complex.ofReal_re]; positivity⟩
  have Sτ_eq : ((S • τ : ℍ) : ℂ) = (p / (p ^ 2 / T) : ℝ) * Complex.I := by
    rw [modular_S_smul]
    simp [τ]
    grind [Complex.I_sq]
  -- At `z = i p / R` we have `q ^ m = exp (2 π i m z / p) = exp (-2 π m / R)`.
  have q_eq {z : ℂ} {R : ℝ} (hz : z = (p / R : ℝ) * Complex.I) (m : ℕ) :
      qParam p z ^ m = decay R m := by
    simp only [hz, qParam, ← Complex.exp_nat_mul, decay]
    push_cast
    grind [Complex.I_sq]
  -- Substitute `S Y` for `Y`. The factor of automorphy is `τ ^ 2 = -p ^ 2 / T ^ 2`.
  have transform : ∑ Y, u Y (S • τ) * K Y = τ ^ 2 * ∑ Y, u Y τ * K (reduce p S * Y) := by
    rw [sum_apply_smul_mul hu, denom_S, zpow_ofNat]
  have τ_sq : (τ : ℂ) ^ 2 = -(p ^ 2 / T ^ 2) := by simp [τ, mul_pow, div_pow]
  have law : ∑ Y, p * K (reduce p S * Y) * u Y τ + T ^ 2 / p * ∑ Y, K Y * u Y (S • τ) = 0 := by
    simp only [mul_assoc, mul_comm (K _), transform, τ_sq, ← mul_sum]
    field
  rw [← Complex.hasSum_ofReal, Complex.ofReal_zero, ← law]
  refine HasSum.sum ?_ ?_
  · -- The terms of the hyperplane are the expansion of the first value.
    simpa [q_eq (z := τ) rfl, Function.comp_def] using expansion (by simp [even]) hyperplane τ
  · -- The terms of the line are the expansion of the second.
    simpa [q_eq Sτ_eq, Function.comp_def, mul_assoc, -sl_moeb] using
      (expansion even line (S • τ)).mul_left (T ^ 2 / p : ℂ)

/-! ### The Borcherds input -/

/-- A *Borcherds input*: multiplicities `c m X` for the isogenies of degree `m` with reduction `X`
modulo `p`, finitely many nonzero, that are the Fourier transforms (`rowTransform`) of the principal
part of a modular function over `ℤ`, as for the input form of a Borcherds product. They are at least
`L` on the hyperplane `ψ^⊥`, `tr (X adj ψ) = 0`, for `m ≤ T`, and at most `20000 L` times the
weights `isogenyWeight`, so zero off `ψ^⊥ ∪ 𝔽_p ψ`. The Hecke images of a point without CM, so
counted, are the divisor of a function on `Y(p)` (`exists_hasHeckeDivisor`): this is a linear
relation among Hecke correspondences. -/
structure BorcherdsInput (T : ℕ) (ψ : MatMod p) where
  /-- The lower bound for the multiplicities on the hyperplane `ψ^⊥` up to the degree `T`. -/
  L : ℕ
  /-- The degree beyond which all multiplicities vanish. -/
  m₀ : ℕ
  /-- The multiplicity of the isogenies of degree `m` with reduction `X` modulo `p`. No isogeny has
  the degree `0`: the `c 0 X` are transformed constant terms and do not enter the divisor. -/
  c : ℕ → MatMod p → ℕ
  /-- The range of degrees in `le_c` is positive. -/
  one_le : 1 ≤ T
  /-- This makes the factor `T ^ 2 / p` in the weight of the line `𝔽_p ψ` at most `1`. -/
  le_p : T ^ 2 ≤ p
  /-- So `ψ^⊥` is a hyperplane and `𝔽_p ψ` is a line. -/
  ne_zero : ψ ≠ 0
  /-- This excludes the input with all multiplicities zero. -/
  L_pos : 0 < L
  /-- The defining condition: the multiplicities are the transformed polar coefficients and constant
  terms of an arithmetic modular function, where `det X = m`. -/
  mem_poleCoeffs : (fun m X => (c m X : ℚ)) ∈ poleCoeffs p
  /-- The multiplicities vanish beyond the degree `m₀`. -/
  eq_zero {m : ℕ} (hm : m₀ < m) (X : MatMod p) : c m X = 0
  /-- Up to the degree `T` the multiplicities on the hyperplane `ψ^⊥` are at least `L`. -/
  le_c {m : ℕ} (hm : m ≤ T) {X : MatMod p} (orthogonal : detPairing ψ X = 0) : L ≤ c m X
  /-- The multiplicities are at most `20000 L` times the weights `isogenyWeight`: the indicators of
  `ψ^⊥` and `𝔽_p ψ` times factors that fall exponentially in `m`. The factor exceeds `4 exp (2 π)`,
  the loss from the decay up to the degree `T` and from rounding. -/
  c_le (m : ℕ) (X : MatMod p) : c m X ≤ 20000 * L * isogenyWeight ψ T X m

variable {ψ} {T : ℕ}

/-- The bound `N = 10 ^ 6 L` for the pole order: the function with the Hecke divisor
(`HasHeckeDivisor`) has poles of order at most `N` in `exp (2 π i τ)`. The factor is `20000`, from
`c_le`, times a crude `50` from the count of the Hecke points at a cusp (`cuspOrder_le`). -/
def BorcherdsInput.poleOrderBound (F : BorcherdsInput T ψ) : ℕ := 10 ^ 6 * F.L

theorem BorcherdsInput.poleOrderBound_pos (F : BorcherdsInput T ψ) : 0 < F.poleOrderBound :=
  mul_pos (by norm_num) F.L_pos

/-- The multiplicities are at most `N / 50` times the weights. -/
theorem BorcherdsInput.c_le_poleOrderBound_div_mul (F : BorcherdsInput T ψ) (m : ℕ) (X : MatMod p) :
    F.c m X ≤ F.poleOrderBound / 50 * isogenyWeight ψ T X m :=
  (F.c_le m X).trans_eq (by push_cast [poleOrderBound]; ring)

/-- **A Borcherds input exists.** For a prime `p`, a matrix `ψ ≠ 0` modulo `p` and `1 ≤ T ≤ √p`,
there are `L > 0` and natural numbers `c m X` that are the pole coefficients (`poleCoeffs`) of a
modular function over `ℤ`, are at least `L` on the hyperplane `ψ^⊥` for `m ≤ T`, and are at most
`20000 L` times the weights `isogenyWeight`. The bound `T ^ 2 ≤ p` is only recorded, for the
estimates in `Pole` and `Zeros`. -/
theorem nonempty_borcherdsInput (hT : 1 ≤ T) (hTp : T ^ 2 ≤ p) (hψ : ψ ≠ 0) :
    Nonempty (BorcherdsInput T ψ) := by
  -- Modulo the pole coefficients of functions, the indicators `v` of the hyperplane and of the line
  -- satisfy a linear relation with real coefficients `w`. Round these to integers `b`, almost all
  -- zero, that are at most twice `10 ^ 4 L w`, and at least half of it for the hyperplane in the
  -- degrees up to `T`.
  classical
  have p_pos := NeZero.pos p
  let v : ℕ ⊕ ℕ → ℕ → MatMod p → ℚ := Sum.elim (Pi.single · (Set.indicator (detPairing ψ).ker 1))
    (Pi.single · (Set.indicator (ZMod p ∙ ψ) 1))
  let w : ℕ ⊕ ℕ → ℝ := Sum.elim (decay T) fun m => T ^ 2 / p * decay (p ^ 2 / T) m
  have relation (l : Module.Dual ℚ _) (hl : ∀ c ∈ poleCoeffs p, l c = 0) :
      HasSum (fun i => 10 ^ 4 * w i * l (v i)) 0 := by
    convert (hasSum_hyperplane_add_line ψ hl hψ (T := T) (by positivity)).mul_left (10 ^ 4)
      using 1
    · ext (m | m) <;> simp [v, w, mul_assoc]
    · simp
  obtain ⟨L, L_pos, b, le_b, b_le, mem⟩ :=
    exists_sum_nsmul_mem_of_hasSum (by rintro (m | m) <;> dsimp [w, decay] <;> positivity) relation
      ((Iic T).image .inl)
  refine ⟨{
    L, L_pos, m₀ := b.support.sup (Sum.elim id id)
    c m X :=
      (if X ∈ (detPairing ψ).ker then b (.inl m) else 0) +
        if X ∈ ZMod p ∙ ψ then b (.inr m) else 0
    one_le := hT, le_p := hTp, ne_zero := hψ
    mem_poleCoeffs := ?poles
    eq_zero {m} hm X := ?zero
    le_c {m} hm X orthogonal := ?lower
    c_le m X := ?upper }⟩
  case poles =>
    -- Only the two terms of the degree `m` contribute to the entry of `∑ b i • v i` at `m` and `X`.
    convert mem with m X
    rw [Finsupp.sum, Finset.sum_apply, Finset.sum_apply, sum_eq_add (.inl m) (.inr m)] <;>
      simp +contextual [v, Set.indicator_apply]
  case zero =>
    have zero (i) (eq : i.elim id id = m) : b i = 0 :=
      Finsupp.notMem_support_iff.1 fun mem => hm.not_ge (eq.ge.trans (le_sup mem))
    simp [zero (.inl m) rfl, zero (.inr m) rfl]
  case lower =>
    -- Here the weight is at least `exp (-2 π) ≥ 3 ^ (-7)`.
    have le_decay : (3 ^ 7)⁻¹ ≤ w (.inl m) := by
      change _ ≤ exp (-2 * π * m / T)
      grw [neg_mul, neg_mul, neg_div, exp_neg, hm, mul_div_cancel_right₀ _ (by positivity),
        show 2 * π ≤ (7 : ℕ) by grind [pi_lt_d2], ← exp_one_pow, exp_one_lt_three]
    have L_le : L ≤ b (.inl m) := by
      rify
      grw [← le_b (.inl m) (by simpa), ← le_decay]
      linarith [L.cast_nonneg (α := ℝ)]
    simpa [orthogonal] using le_add_right L_le
  case upper =>
    have hyperplane := b_le (.inl m)
    have line := b_le (.inr m)
    simp only [isogenyWeight, w, Sum.elim_inl, Sum.elim_inr] at hyperplane line ⊢
    split_ifs <;> push_cast <;> linarith

end Serre
