import Lib.Abelian.Theta.Coordinates

/-!
# Derivatives of theta ratios as quadratic forms with bounded coefficients

This file constructs an analogue, at any absolute value `w` of `ℂ`, of an integral basis of the
tangent space of the torus `ℂ^g / (τ ℤ^g + ℤ^g)`. The `θ_c` are the theta functions of level `M`,
and the theta ratios are their quotients. The minors are the maximal minors of the matrix of the
Wronskians `θ_b dθ_c - θ_c dθ_b` at the origin. We assume that `2 N ∣ M` for an even `N`. Then in
each class modulo two some theta null is as large as the largest of all, up to the factor
`exp E`, where `E` is the error of the naive local height of level `N` (`localHeightError`).

The main result gives `g` directions along which each Wronskian is a quadratic form in the theta
functions, with coefficients of size at most one at `w` (`exists_hasBoundedQuadraticDerivs`); so the
derivatives of the theta ratios are quadratic forms in the ratios. The directions are dual to the
`g` Wronskians in the largest minor, and the forms come from Riemann's theta relation. At the
complex place the determinant of such directions is bounded above
(`norm_det_sq_le_of_isQuadricAlong`). Both results serve to compare theta heights with the Faltings
height.

Reference: Mumford, *On the equations defining abelian varieties I*, 1966, §3 (Riemann's relation);
cf. David, Philippon, *Minorations des hauteurs normalisées des sous-variétés de variétés abéliennes
II*, 2002, Prop. 4.1; David, *Fonctions thêta et points de torsion*, 1991.
-/

open Matrix MeasureTheory Real
open Function (update)

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {M N : ℕ} [NeZero M]
  [NeZero N] {W : Matrix ι ι ℂ}

local notation "g" => Fintype.card ι

variable (ι M) in
/-- The factor `g! (M ^ (2 g) 4 ^ g) ^ g` that is lost at a complex place when a determinant of
tangent directions is bounded by means of the theta functions of level `M`. -/
def archimedeanLoss : ℕ := Nat.factorial g * (Fintype.card (ThetaChar ι M) * 4 ^ g) ^ g

/-- Let `M` be even, and `θ` a family of `M ^ (2 g)` theta functions of order `M²` without common
zero. Let the forms `θ_b dθ_c - θ_c dθ_b` along the rows of `W` be sums of `4 ^ g` products of two
members, with complex coefficients of modulus at most one. Then `|det W|² ≤ C² det (Im τ)`, where
`C = g! (M ^ (2 g) 4 ^ g) ^ g`. -/
theorem norm_det_sq_le_of_isQuadricAlong (even : Even M) {θ : _ → ThetaChar ι M → ℂ}
    (mem : ∀ c, (θ · c) ∈ τ.thetaSpace (M ^ 2)) (ne : ∀ y, θ y ≠ 0)
    (quadrics : ∀ j e, ∃ r p q, (∀ η, ‖r η‖ ≤ 1) ∧ τ.IsQuadricAlong θ (W j) e r p q) :
    ‖W.det‖ ^ 2 ≤ archimedeanLoss ι M ^ 2 * τ.imPart.det := by
  -- Each form is a sum of `4 ^ g` terms of modulus at most `‖θ y‖²`.
  let form (y v) := wedge (θ y) (fderiv ℝ θ y (τ.periodMap.symm v))
  have small (y j) : ‖form y (W j)‖ ≤ 4 ^ g * ‖θ y‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonempty _).2 fun e ↦ ?_
    obtain ⟨r, p, q, r_le, quadric : ∀ y, form y (W j) e = _⟩ := quadrics j e
    grw [quadric y, norm_sum_le]
    simp only [norm_mul]
    grw [r_le, norm_le_pi_norm _ (p _), norm_le_pi_norm _ (q _)]
    simp [sq, ← two_mul, pow_mul]
  -- At a point `y` where the forms are large in every direction one sees that the rows of
  -- `W Y^{-1/2}` are short, where `Y = Im τ`.
  obtain ⟨y, large⟩ : ∃ y, ∀ v,
      ‖v ᵥ* τ.sqrtIm⁻¹‖ * ‖θ y‖ ^ 2 ≤ Fintype.card (ThetaChar ι M) * ‖form y v‖ := by
    simpa [τ.periodMap.surjective.forall, form] using τ.exists_norm_le_norm_wedge_fderiv mem
      fun y ↦ (analyticAt_of_mem_thetaSpace even mem y).differentiableAt
  have pos := norm_pos_iff.2 (ne y)
  have short (j l) : ‖(W j ᵥ* τ.sqrtIm⁻¹) l‖ ≤ Fintype.card (ThetaChar ι M) * 4 ^ g := by
    refine le_of_mul_le_mul_right ?_ (pow_pos pos 2)
    grw [norm_le_pi_norm, large, small, mul_assoc]
  have det_le : ‖(W * τ.sqrtIm⁻¹).det‖ ≤ archimedeanLoss ι M := by
    simpa [archimedeanLoss, -det_mul] using! det_le (abv := NormedField.toAbsoluteValue ℂ) short
  grw [← τ.sqrtIm.inv_mul_cancel_right_of_invertible W, det_mul, norm_mul, mul_pow,
    norm_det_sqrtIm_sq, det_le]
  exact τ.posDef_im.det_pos.le

/-- **Riemann's relation makes each Wronskian a quadratic form.** Let `M` be even, let the
characteristics `p`, `q`, `b`, `c` add up to zero modulo two, and let the theta nulls `θ_p(0)` and
`θ_q(0)` not vanish. Then along each direction `v` the form `θ_b dθ_c - θ_c dθ_b` is a sum of
`4 ^ g` multiples of products of two theta functions. Each coefficient is a root of unity times `M`
times an entry of the matrix `wronskian` at the origin along `v`, divided by `2 ^ g θ_p(0) θ_q(0)`.
The factor `M` comes from the chain rule, as `thetaBasis` evaluates the theta functions at `M y`. -/
theorem exists_isQuadricAlong_of_parity_eq (even : Even M) {p q b c : ThetaChar ι M}
    (parity : p.parity = q.parity + (b.parity + c.parity)) (p_ne : τ.thetaNull M p ≠ 0)
    (q_ne : τ.thetaNull M q ≠ 0) (v : ι → ℂ) :
    ∃ (n : ThetaChar ι 2 → ℕ) (s : ThetaChar ι 2 → _) (p' q' : _),
      τ.IsQuadricAlong (τ.thetaBasis M) v (b, c)
        (fun η ↦ thetaRootOfUnity M ^ n η * (M * (v ᵥ* τ.wronskian M 0) (s η)) /
          (2 ^ g * (τ.thetaNull M p * τ.thetaNull M q))) p' q' := by
  -- The relation exchanges the points `0` and `x = M y`, and has factors at `-x`. By the symmetry
  -- of theta functions they are roots of unity times values at `x`.
  obtain ⟨n, e, riemann⟩ := τ.riemann_relation_wronskian even (c := ![p, q, b, c])
    (by simp [Fin.sum_univ_succ, parity, ZModModule.add_self])
  choose m opposite using τ.exists_unitaryThetaVector_neg_eq (M := M)
  refine ⟨fun η ↦ n η + m (e η 1), fun η ↦ (e η 2, e η 3), (e · 0), (-e · 1), fun y ↦ ?_⟩
  let x := M • y
  set θ := τ.unitaryThetaVector M
  have relation : 2 ^ g * (τ.thetaNull M p * τ.thetaNull M q) * (v ᵥ* τ.wronskian M x) (b, c) =
      ∑ η, thetaRootOfUnity M ^ n η * (θ x (e η 0) * θ (-x) (e η 1)) *
        (v ᵥ* τ.wronskian M 0) (e η 2, e η 3) := by
    simpa [θ] using riemann 0 0 x v
  -- Divide by the factor on the left, and compare the sums term by term.
  rw [wedge_fderiv_thetaBasis, Pi.smul_apply,
    eq_div_of_mul_eq (by simp [p_ne, q_ne]) ((mul_comm ..).trans relation)]
  simp only [Finset.sum_div, Finset.smul_sum, opposite, thetaBasis]
  exact Finset.sum_congr rfl fun η _ ↦ by ring

/-- **Bases of the tangent space along which the theta ratios have bounded derivatives.** Let `N` be
even, with `2 N ∣ M`. Let the field `k ⊆ ℂ` contain `exp (π i / M²)`, the ratios of the theta nulls
`y`, and the ratios of the maximal minors `d` of the Wronskians at the origin. Then at each absolute
value `w` there is a `g × g` matrix `W` along whose rows the Wronskians are sums of `4 ^ g` products
of two theta functions of level `M`, with coefficients in `k` of size at most one at `w`. Its
determinant is large: `|det W| max |d| ≥ |t| (exp (-D) max |y|) ^ (2 g)` at `w`, stated here in
logarithms (`logMaxTheta` at `0` is `log max |y|`), for a number `t` that does not depend on `w`.
The loss `D` is the error of the naive local height of level `N` (`localHeightError`), which is
small at high powers of two up to a term that depends only on `g` and `w`. -/
theorem exists_hasBoundedQuadraticDerivs (even_N : Even N) (dvd : 2 * N ∣ M) {K : Type} [Field K]
    [Algebra K ℂ] {k : IntermediateField K ℂ} (root : thetaRootOfUnity M ∈ k)
    (hy : HasRatiosIn k (τ.thetaNull M)) (hd : HasRatiosIn k (τ.wronskianMinor M)) :
    ∃ t : ℂ, ∀ w : AbsoluteValue ℂ ℝ, ∃ W : Matrix ι ι ℂ,
      W.det ≠ 0 ∧ τ.HasBoundedQuadraticDerivs k M w W ∧
      -log (w W.det) ≤ log (⨆ I, w (τ.wronskianMinor M I)) -
        2 * g * τ.logMaxTheta w M 0 + 2 * g * τ.localHeightError w N - log (w t) := by
  let c : ℂ := 2 ^ g / (2 * π * .I)
  refine ⟨c ^ g, fun w ↦ ?_⟩
  -- Let `d E` be the largest minor. Each parity class `γ` has a large null `y (p γ)`; the least of
  -- these is at `q = p γ₀`.
  have even : Even M := (even_two_mul N).trans_dvd dvd
  set y := τ.thetaNull M
  set d := τ.wronskianMinor M
  obtain ⟨E, E_ne, d_le⟩ := exists_ne_zero_forall_map_le w (c := d) (τ.wronskianMinor_ne_zero even)
  choose p parity large using τ.exists_parity_eq_and_le w even_N dvd
    fun _ ↦ τ.localHeightDiff_le_localHeightError w _ even_N
  have ne (γ) : y (p γ) ≠ 0 := by simpa using (exp_pos _).trans_le (large γ)
  obtain ⟨γ₀, least⟩ : ∃ γ₀, ∀ γ, w (y (p γ₀)) ≤ w (y (p γ)) := Finite.exists_min _
  set q := p γ₀
  -- The `d` are the minors of a matrix `A`. Let the rows of `W` be dual to its columns `E`, up to
  -- a factor. By Cramer's rule the Wronskians along them are ratios of minors.
  have c_ne : c ≠ 0 := by simp [c]
  let A := (M / (2 * π * .I) : ℂ) • τ.wronskian M 0
  let W := (c * y q ^ 2) • (A.submatrix id E)⁻¹
  have cramer (j s) := calc M * (W j ᵥ* τ.wronskian M 0) s
    _ = 2 ^ g * y q ^ 2 * ((A.submatrix id E)⁻¹ * A) j s := by
      simp only [W, A, c, ← mul_apply_eq_vecMul, smul_mul, Matrix.mul_smul, Matrix.smul_apply,
        smul_eq_mul]
      ring
    _ = 2 ^ g * y q ^ 2 * (d (update E j s) / d E) := congr(_ * $(A.inv_submatrix_mul_apply E j s))
  have det_eq : W.det = c ^ g * y q ^ (2 * g) / d E := by
    have minor : (A.submatrix id E).det = d E := rfl
    simp [W, minor, mul_pow, pow_mul, div_eq_mul_inv]
  refine ⟨W, by simp [det_eq, c_ne, E_ne, q, ne], fun j s ↦ ?quadrics, ?determinant⟩
  case determinant =>
    have q_large : τ.logMaxTheta w M 0 - τ.localHeightError w N ≤ log (w (y q)) :=
      (le_log_iff_exp_le (w.pos (ne γ₀))).2 (large γ₀)
    have minor_le : log (w (d E)) ≤ log (⨆ I, w (d I)) :=
      log_le_log (w.pos E_ne) (Finite.le_ciSup (w <| d ·) E)
    have log_eq : log (w W.det) = log (w (c ^ g)) + 2 * g * log (w (y q)) - log (w (d E)) := by
      simp [det_eq, log_div, log_mul, c_ne, E_ne, q, ne]
    linear_combination minor_le - log_eq + (2 * g : ℝ) * q_large
  -- Use Riemann's relation with `y (p γ)` and `y q`, for the parity `γ` that it asks for. The
  -- coefficients `r` are products of a root of unity and two ratios of size at most one.
  let γ := q.parity + (s.1.parity + s.2.parity)
  obtain ⟨n, s', p', q', quadric⟩ :=
    τ.exists_isQuadricAlong_of_parity_eq even (parity γ) (ne γ) (ne γ₀) (W j)
  set ζ := thetaRootOfUnity M
  have rational (η) : ζ ^ n η * (y q / y (p γ)) * (d (update E j (s' η)) / d E) ∈ k :=
    mul_mem (mul_mem (pow_mem root _) (hy ..)) (hd ..)
  let r (η) : k := ⟨_, rational η⟩
  have r_le (η) : w (algebraMap k ℂ (r η)) ≤ 1 := calc
    _ = w (y q) / w (y (p γ)) * (w (d (update E j (s' η))) / w (d E)) := by
      simp [r, ζ, apply_thetaRootOfUnity]
    _ ≤ 1 := by grw [least γ, d_le, div_self_le_one, div_self_le_one, one_mul]
  have coefficient (η) : algebraMap k ℂ (r η) =
      ζ ^ n η * (M * (W j ᵥ* τ.wronskian M 0) (s' η)) / (2 ^ g * (y (p γ) * y q)) := by
    simp only [cramer, r, IntermediateField.algebraMap_apply]
    field [ne γ, show y q ≠ 0 from ne γ₀]
  exact ⟨r, p', q', r_le, by simpa only [coefficient] using quadric⟩

end SiegelSpace
