import Lib.Derivation.Basic
import Lib.Arithmetic.BinaryValues
import New.Corollaries.IntegerValues.TermCancellation

/-!
# Valuations of `ℚ[x, y]` that bound Jacobians

This file supplies the inductive step of the descent in `Main`, which lowers the degree of `f(x, y)`
by automorphisms of the plane, as in Vénéreau's proof of Jung's theorem (see `TermCancellation`).
Let `w = |·|` be a valuation of `ℚ[x, y]` with the *Jacobian bound* (`HasJacobianBound`): `|g| ≥ 1`
for `g ≠ 0`, and `|f| |Jac (g, h)| ≤ |g| |h|`. As `deg Jac (g, h) ≤ deg g + deg h - 2`, the bound
makes `f ≠ 0` behave as if it had degree two. The file `Jacobian` proves it for the order of
magnitude at integer points `z` that go to infinity with typical values `f(z)`, unless `z = q(f(z))`
for polynomials `q`.

The bound holds in any coordinates `u`, `v` (`IsCoordinateChange`, `HasJacobianBound.comap`). Let
`|v| ≤ |v - c(u)|` for all `c`. By `TermCancellation` the terms of `f` are at most `|u v| ^ m`, if
its degree in `v` is `2 m` or `2 m + 1` with `m ≥ 1`. For such `f` a comparison of exponents gives:
* `|v| ≤ |u|` (`le_of_two_le`);
* if `|v| < |u|`, the degree of `f` in `u` is less than that in `v` (`natDegree_swap_lt`), so
  exchanging `u` and `v` lowers the degree on which `Main` inducts, until it is at most one;
* if `|v| = |u| > 1` and `f` is no `P(n)` with `deg P ≠ 1`, its total degree is at most two
  (`totalDegree_le_two_of_indecomposable`), and the descent ends.
-/

open Valuation hiding map_add map_sub
open Polynomial Polynomial.Bivariate
open FunctionField (jacobian jacobian_fin_two)
open MvPolynomial (pderiv)

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-! ### The Jacobian bound in the coordinates `u = X`, `v = Y`

Here `ℚ[u, v]` is `ℚ[X][Y]`: `|u|` is `w (C X)`, `|v|` is `w Y`, the degree of `f` in `v` is
`f.natDegree`, and that in `u` is `(swap f).natDegree`. The valuation `w` has the Jacobian bound for
`f`, and `|v| ≤ |v - c(u)|` for all `c` (`nearest`).
-/

namespace BinaryValues.HasJacobianBound

variable {w : Valuation ℚ[X][Y] Γ} {f g : ℚ[X][Y]} {j : ℕ} (h : HasJacobianBound partials w f)
include h

/-- The largest term of `f` is at least `|v| ^ n`, for the degree `n` in `v`. -/
theorem pow_natDegree_le_termNorm : w Y ^ f.natDegree ≤ w.termNorm f := by
  grw [← mul_pow_le_termNorm f f.natDegree, ← h.one_le (C _) (by simpa using h.ne_zero), one_mul]

variable (nearest : ∀ c, w Y ≤ w (Y - C c))
include nearest

/-- **Bound for the terms.** If `g` has degree at most `2 j + 1` in `v` and `|g| ≤ |f| ^ j`, then
its terms are at most `|u v| ^ j`. For `j ≠ 0` one may take `g = f`. -/
theorem termNorm_le_pow (degree : g.natDegree / 2 ≤ j) (le : w g ≤ w f ^ j) :
    w.termNorm g ≤ (w (C X) * w Y) ^ j := by
  grw [← mul_termRatio h.one_le, le, h.pow_mul_termRatio_le nearest degree]

/-- Let `f` have degree `n ≥ 2` in `v`. If `|u v| < x ^ 2`, all terms of `f` are less than
`x ^ n`. -/
theorem termNorm_lt_pow (hv : 2 ≤ f.natDegree) {x : Γ} (one_le : 1 ≤ x)
    (lt : w (C X) * w Y < x * x) : w.termNorm f < x ^ f.natDegree := by
  let m := f.natDegree / 2
  have hm : m ≠ 0 := by omega
  calc w.termNorm f ≤ (w (C X) * w Y) ^ m :=
        h.termNorm_le_pow nearest le_rfl (le_self_pow h.one_le_self hm)
    _ < x ^ (2 * m) := by rw [pow_mul, sq]; exact pow_lt_pow_left₀ lt zero_le hm
    _ ≤ x ^ f.natDegree := pow_le_pow_right₀ one_le (by omega)

/-- **The degree in `v` bounds `|v|`.** If `|v| ≤ |v - c(u)|` for all `c`, and `f` has degree at
least two in `v`, then `|v| ≤ |u|`. Otherwise the leading term would be too large. -/
theorem le_of_two_le (hv : 2 ≤ f.natDegree) : w Y ≤ w (C X) :=
  le_of_not_gt fun lt ↦ h.pow_natDegree_le_termNorm.not_gt
    (h.termNorm_lt_pow nearest hv (h.one_le Y X_ne_zero) (mul_lt_mul_of_pos_right lt lt.pos))

/-- **Exchanging the variables lowers the degree.** Let `|v| ≤ |v - c(u)|` for all `c`. If
`|v| < |u|` and `f` has degree at least two in `v`, then the degree of `f` in `u` is less than its
degree in `v`. This is the step of the descent. -/
theorem natDegree_swap_lt (lt : w Y < w (C X)) (hv : 2 ≤ f.natDegree) :
    (swap f).natDegree < f.natDegree := by
  -- All terms are less than `|u| ^ deg f`, so all coefficients have degree less than `deg f`.
  have one_le : 1 ≤ w Y := h.one_le Y X_ne_zero
  have terms : w.termNorm f < w (C X) ^ f.natDegree :=
    h.termNorm_lt_pow nearest hv (one_le.trans lt.le) (mul_lt_mul_of_pos_left lt lt.pos)
  have coeff_lt (i) (hi : f.coeff i ≠ 0) : (f.coeff i).natDegree < f.natDegree := by
    grw [← pow_mul_pow_le_termNorm h.one_le hi, ← one_le, one_pow, mul_one] at terms
    exact (pow_lt_pow_iff_right₀ (one_le.trans_lt lt)).1 terms
  refine Nat.lt_of_le_sub_one (by omega) ?_
  conv_lhs => rw [f.as_sum_support, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  grw [swap_monomial, natDegree_mul_C_le, natDegree_map_le]
  exact Nat.le_sub_one_of_lt (coeff_lt i (mem_support_iff.1 hi))

/-! ### Variables of the same size -/

variable (same : w (C X) = w Y) (one_lt : 1 < w Y)
include same one_lt

/-- Let `|u| = |v| > 1`. If `g` has degree at most `2 j + 1` in `v` and `|g| ≤ |f| ^ j`, then its
total degree is at most `2 j`. -/
theorem natDegree_coeff_add_le (degree : g.natDegree / 2 ≤ j) (le : w g ≤ w f ^ j) {i : ℕ}
    (hi : g.coeff i ≠ 0) : (g.coeff i).natDegree + i ≤ 2 * j := by
  rw [← pow_le_pow_iff_right₀ one_lt]
  calc w Y ^ ((g.coeff i).natDegree + i) ≤ w.termNorm g := by
        simpa [same, pow_add] using pow_mul_pow_le_termNorm h.one_le hi
    _ ≤ w Y ^ (2 * j) := by grw [h.termNorm_le_pow nearest degree le, same, ← sq, pow_mul]

/-- Let `|u| = |v| > 1`. If `f` has degree at least three in `v`, some polynomial of degree at most
two in `v` has term ratio (largest term over value) at least `|v| ^ 2`. -/
theorem exists_sq_le_termRatio (degree : 3 ≤ f.natDegree) :
    ∃ g : ℚ[X][Y], g.natDegree ≤ 2 ∧ w Y ^ 2 ≤ w.termRatio g := by
  -- Lower the even degree `2 j + 2` of `f²` to two.
  obtain ⟨j, eq⟩ : ∃ j, f.natDegree = j + 1 := Nat.exists_eq_add_one.2 (by omega)
  obtain ⟨g, lower, le⟩ := h.exists_pow_mul_termRatio_le nearest (f ^ 2) j
  rw [natDegree_pow] at lower
  refine ⟨g, by omega, le_of_mul_le_mul_left ?_ (pow_pos one_lt.pos (2 * j))⟩
  calc w Y ^ (2 * j) * w Y ^ 2 = (w Y ^ f.natDegree) ^ 2 := by
        rw [eq, pow_succ _ j, mul_pow, pow_mul']
    _ ≤ w f ^ 2 * w.termRatio (f ^ 2) := by
      grw [h.pow_natDegree_le_termNorm, ← map_pow, ← map_pow, mul_termRatio h.one_le]
    _ ≤ w f ^ j * w.termRatio (f ^ 2) := by grw [pow_le_pow_right₀ h.one_le_self (by omega : 2 ≤ j)]
    _ ≤ w Y ^ (2 * j) * w.termRatio g := by rwa [same, ← sq, ← pow_mul] at le

/-- Let `|u| = |v| > 1`, and let `g` have degree at most two in `v` and term ratio at least
`|v| ^ 2`. Then some polynomial that is monic of degree two in `v` has value at most one. -/
theorem exists_isMonicOfDegree_two (degree : g.natDegree ≤ 2) (close : w Y ^ 2 ≤ w.termRatio g) :
    ∃ n : ℚ[X][Y], n.IsMonicOfDegree 2 ∧ w n ≤ 1 := by
  -- We show `|g| ≤ |a|` for the leading coefficient `a`, and divide `g` by `a` with remainder.
  have pos : 0 < w g := zero_lt_iff.2 fun zero ↦ by simp [termRatio, zero, one_lt.ne_zero] at close
  obtain ⟨a, b, c, hg⟩ : ∃ a b c, g = C a * Y ^ 2 + (C b * Y + C c) :=
    ⟨_, _, _, (eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le degree)).trans
      (add_assoc ..)⟩
  have g_le : w g ≤ w (C a) := by
    -- The leading term is the largest, since the linear part is as large as its terms.
    have terms : w g * w Y ^ 2 ≤ w.termNorm g := (le_div_iff₀' pos).1 close
    have lt : w g < w.termNorm g :=
      (lt_mul_of_one_lt_right pos (one_lt_pow₀ one_lt two_ne_zero)).trans_le terms
    have leading : w.termNorm g ≤ w.termNorm (g - (C b * Y + C c)) :=
      termNorm_le_termNorm_sub lt (h.termNorm_le nearest natDegree_linear_le)
    simpa [hg, one_lt.pos] using terms.trans leading
  have a_pos : 0 < w (C a) := pos.trans_le g_le
  have ha : a ≠ 0 := by rintro rfl; simp at a_pos
  have remainder (x : ℚ[X]) : w (C (x % a) * Y) ≤ w (C a) := by
    rw [map_mul, ← same]
    exact map_mul_le_of_degree_lt (one_le_comap h.one_le C_injective) (degree_mod_lt x ha)
  let n := Y ^ 2 + C (b / a) * Y + C (c / a)
  refine ⟨n, isMonicOfDegree_add_add_two .., ?_⟩
  rw [← mul_le_iff_le_one_right a_pos]
  calc w (C a) * w n = w (g - C (b % a) * Y - C (c % a)) := by
        simp only [hg, n, ← w.map_mul, EuclideanDomain.mod_eq_sub_mul_div, C_sub, C_mul]
        ring_nf
    _ ≤ w (C a) := w.map_sub_le (w.map_sub_le g_le (remainder b))
        (by grw [← remainder c, map_mul, ← one_lt, mul_one])

/-- Let `|u| = |v| > 1`, and let `n` be monic of degree two in `v` with `|n| ≤ 1`. Then every `g`
with `|g| ≤ 1` is a polynomial in `n`. -/
theorem mem_adjoin_of_le_one {n : ℚ[X][Y]} (quadratic : n.IsMonicOfDegree 2) (n_le : w n ≤ 1)
    (g_le : w g ≤ 1) : g ∈ Algebra.adjoin ℚ {n} := by
  induction g using degree_lt_wf.induction with | _ g ih
  obtain rfl | ne := eq_or_ne g 0
  · exact zero_mem _
  -- The total degree of `g` is at most `2 j`, where `j = ⌊deg g / 2⌋`. So the leading term is
  -- `a v ^ (2 j)` with a constant `a`.
  let j := g.natDegree / 2
  have leading : g.leadingCoeff.natDegree + g.natDegree ≤ 2 * j :=
    h.natDegree_coeff_add_le nearest same one_lt le_rfl (g_le.trans (one_le_pow₀ h.one_le_self))
      (leadingCoeff_ne_zero.2 ne)
  obtain ⟨a, ha⟩ : ∃ a, C a = g.leadingCoeff := natDegree_eq_zero.1 (by omega)
  -- Subtract `p = a n ^ j`, which has the same leading term and value at most one.
  let p := a • n ^ j
  have scaled : p = C g.leadingCoeff * n ^ j := ha ▸ Algebra.smul_def ..
  have power : (n ^ j).IsMonicOfDegree g.natDegree := by convert quadratic.pow j; omega
  have same_degree : g.degree = p.degree := by
    rw [scaled, degree_C_mul (by simpa), degree_eq_natDegree ne, ← power.natDegree_eq,
      degree_eq_natDegree power.monic.ne_zero]
  have lower : (g - p).degree < g.degree :=
    degree_sub_lt_left same_degree ne (by rw [scaled, power.monic.leadingCoeff_C_mul])
  have p_le : w p ≤ 1 := by grw [map_smul_le_of_one_le h.one_le, map_pow, n_le, one_pow]
  have p_mem : p ∈ Algebra.adjoin ℚ {n} :=
    Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ n) j) a
  simpa using add_mem (ih _ lower (w.map_sub_le g_le p_le)) p_mem

/-- **Variables of the same size force a conic.** Let `w` have the Jacobian bound for `f`, let
`|v| ≤ |v - c(u)|` for all polynomials `c`, and let `|u| = |v| > 1`. If `f` is no composition `P(n)`
with `deg P ≠ 1`, it has total degree at most two. This last assumption excludes `f = (v² - 2 u²)²`
at a point so near the line `v = √2 u` that `|v² - 2 u²| = 1`. -/
theorem totalDegree_le_two_of_indecomposable
    (indecomposable : ∀ n (P : ℚ[X]), aeval n P = f → P.natDegree = 1) :
    (equivMvPolynomial ℚ f).totalDegree ≤ 2 := by
  obtain lt | three_le := lt_or_ge f.natDegree 3
  · -- In degree at most two in `v`, each term has degree at most two by the bound for the terms.
    refine MvPolynomial.totalDegree_le_iff_fin_two.2 fun m hm ↦ ?_
    rw [MvPolynomial.mem_support_iff, coeff_equivMvPolynomial] at hm
    calc m 0 + m 1 ≤ (f.coeff (m 1)).natDegree + m 1 := by grw [← le_natDegree_of_ne_zero hm]
      _ ≤ 2 * 1 := h.natDegree_coeff_add_le nearest same one_lt (by omega) (pow_one _).ge (by aesop)
  -- Otherwise a quadratic `g` has term ratio at least `|v| ^ 2`, and at most `|v| ^ 2 / |f|`. So
  -- `|f| ≤ 1`, and `f` is a polynomial `P(n)` in some `n` of degree two in `v`. But `deg P = 1`.
  obtain ⟨g, degree, close⟩ := h.exists_sq_le_termRatio nearest same one_lt three_le
  have small : w f ≤ 1 := (mul_le_iff_le_one_left (pow_pos one_lt.pos 2)).1 <|
    calc w f * w Y ^ 2 ≤ w f ^ 1 * w.termRatio g := by grw [close, pow_one]
      _ ≤ w Y ^ 2 := by grw [h.pow_mul_termRatio_le nearest (by omega), same, pow_one, sq]
  obtain ⟨n, quadratic, n_le⟩ := h.exists_isMonicOfDegree_two nearest same one_lt degree close
  obtain ⟨P, eq⟩ := Algebra.adjoin_mem_exists_aeval ℚ n
    (h.mem_adjoin_of_le_one nearest same one_lt quadratic n_le small)
  have two : f.natDegree = 2 := by
    rw [← eq, ← aeval_map_algebraMap ℚ[X], ← comp_eq_aeval, natDegree_comp]
    simp [indecomposable n P eq, quadratic.natDegree_eq]
  omega

end BinaryValues.HasJacobianBound

namespace BinaryValues

/-! ### Changes of coordinates -/

variable {w : Valuation Poly Γ} {f u v : Poly} {F : ℚ[X][Y]}

attribute [-simp] aevalAevalEquiv_apply_apply
attribute [local simp] aevalAeval_C aevalAeval_Y

/-- The polynomials `u`, `v` generate the polynomial ring freely, so they are coordinates of the
plane after a polynomial automorphism, and `f = F (u, v)`. Here `F` is written as a polynomial in
`Y` (for `v`) over `ℚ[X]` (for `u`). For example `f = x + y²` has `F = Y` for `u = y`,
`v = x + y²`. In `Main` hypotheses of this kind are named `chart`. -/
structure IsCoordinateChange (f u v : Poly) (F : ℚ[X][Y]) : Prop where
  /-- Every polynomial is a polynomial in `u` and `v`, in one way only. -/
  bijective : Function.Bijective (aevalAeval (R := ℚ) u v)
  /-- `F` expresses `f` in the new coordinates. -/
  eq : aevalAeval u v F = f

/-- The variables are coordinates. -/
theorem isCoordinateChange_X (f : Poly) :
    IsCoordinateChange f (.X 0) (.X 1) ((equivMvPolynomial ℚ).symm f) :=
  ⟨(equivMvPolynomial ℚ).bijective, (equivMvPolynomial ℚ).apply_symm_apply f⟩

/-- Let `e` be an automorphism of `ℚ[X][Y]` with `(e G)(u', v') = G(u, v)` for all `G`. If `u`, `v`
are coordinates, so are `u'`, `v'`. -/
theorem IsCoordinateChange.of_comp_eq (h : IsCoordinateChange f u v F) {u' v' : Poly}
    (e : ℚ[X][Y] ≃ₐ[ℚ] ℚ[X][Y]) (eq : (aevalAeval u' v').comp e.toAlgHom = aevalAeval u v) :
    IsCoordinateChange f u' v' (e F) := by
  obtain ⟨bijective, rfl⟩ := h
  rw [← eq] at bijective ⊢
  exact ⟨(e.bijective.of_comp_iff _).1 bijective, rfl⟩

/-- If `u`, `v` are coordinates, so are `v`, `u`. -/
theorem IsCoordinateChange.swap (h : IsCoordinateChange f u v F) :
    IsCoordinateChange f v u (swap F) :=
  h.of_comp_eq Bivariate.swap (by ext <;> simp [aevalAeval_swap])

/-- If `u`, `v` are coordinates, so are `u`, `v - c(u)`; in them `f` is `F (X, Y + c(X))`. -/
theorem IsCoordinateChange.shear (h : IsCoordinateChange f u v F) (c : ℚ[X]) :
    IsCoordinateChange f u (v - aeval u c) (taylor c F) :=
  h.of_comp_eq ((taylorEquiv c).restrictScalars ℚ) (by ext <;> simp)

/-- If `u`, `v` are coordinates, so are `v - r u`, `u` for a constant `r`. -/
theorem IsCoordinateChange.sub_smul (h : IsCoordinateChange f u v F) (r : ℚ) :
    IsCoordinateChange f (v - r • u) u (Bivariate.swap (taylor (r • X) F)) := by
  have sheared := (h.shear (r • X)).swap
  rwa [map_smul, aeval_X] at sheared

/-- For `a`, `b` in a `ℚ`-algebra `A` exactly one `A`-valued point of the plane has `u = a`,
`v = b`. -/
theorem IsCoordinateChange.existsUnique_point (h : IsCoordinateChange f u v F) {A : Type*}
    [CommRing A] [Algebra ℚ A] (a b : A) : ∃! x : Fin 2 → A, u.aeval x = a ∧ v.aeval x = b := by
  -- A point is a homomorphism on `ℚ[x, y]`, namely evaluation at it.
  have points : Function.Bijective (MvPolynomial.aeval : (Fin 2 → A) → (Poly →ₐ[ℚ] A)) :=
    ⟨fun x y eq ↦ funext fun i ↦ by simpa using congr($eq (.X i)),
      fun ψ ↦ ⟨_, (MvPolynomial.aeval_unique ψ).symm⟩⟩
  -- As `ℚ[x, y] = ℚ[u, v]`, a homomorphism is given freely by its values at `u` and `v`.
  let values : (Poly →ₐ[ℚ] A) ≃ A × A :=
    ((AlgEquiv.ofBijective _ h.bijective).symm.arrowCongr .refl).trans (aevalAevalEquiv ℚ A).symm
  have values_apply (ψ) : values ψ = (ψ u, ψ v) := by simp [values, aevalAevalEquiv]
  simpa [values_apply] using (values.bijective.comp points).existsUnique (a, b)

/-- **The Jacobian bound does not depend on the coordinates.** If `f = F(u, v)`, the valuation, read
on `ℚ[X][Y]` in these coordinates, has the Jacobian bound for `F`. -/
theorem HasJacobianBound.comap (h : HasJacobianBound pderiv w f)
    (chart : IsCoordinateChange f u v F) :
    HasJacobianBound partials (w.comap (aevalAeval u v).toRingHom) F := by
  -- By the chain rule the Jacobian in `x`, `y` is that in `u`, `v` times `Jac (u, v)`. This factor
  -- is not zero, as it divides `Jac (x, y) = 1`.
  have ne : jacobian pderiv ![u, v] ≠ 0 := fun zero ↦ by
    choose G hG using fun i ↦ chart.bijective.2 (.X i)
    have chain : jacobian pderiv ![.X 0, (.X 1 : Poly)] = 0 := by
      rw [← hG, ← hG, jacobian_aevalAeval, zero, mul_zero]
    simp [jacobian_fin_two] at chain
  have le (G H : ℚ[X][Y]) : w f * w (aevalAeval u v (jacobian partials ![G, H])) ≤
      w (aevalAeval u v G) * w (aevalAeval u v H) := by
    grw [← h.mul_jacobian_le, jacobian_aevalAeval, map_mul, ← h.one_le _ ne, mul_one]
  exact {
    ne_zero zero := h.ne_zero (by simp [← chart.eq, zero])
    one_le := one_le_comap h.one_le chart.bijective.1
    mul_jacobian_le := by simpa [chart.eq] using le }

end BinaryValues
