import Theorems.Bridge.Curves
import Theorems.Bridge.Northcott
import New.Corollaries.Mordell.SpecialCurves

/-!
# Mordell's conjecture

A curve of genus at least two over a number field `K` has finitely many rational points
(`mordell`). Their number is bounded in terms of the genus and the degree of `K`
(`mordell_uniform`), and their heights are bounded explicitly in terms of an equation of the curve
and the degree and discriminant of `K` (`mordell_effective`).

Curves are smooth, proper and geometrically integral schemes (`SmoothCurve`), and the genus is the
dimension of the space of regular differentials. For smooth plane curves and for superelliptic,
hyperelliptic and Fermat curves the theorem is also stated with Mathlib's notions alone.

Heights are absolute and logarithmic, `d` is the degree of `K` and `D` its discriminant, so that
`log (rootDiscr K) = log |D| / d`; `ack` is the Ackermann function.
-/

open NumberField Module Real Curve

namespace Theorems

/-! ### Finiteness and the number of points -/

/-- **Mordell's conjecture** (Mordell, 1922; Faltings, 1983). A smooth, proper, geometrically
integral curve of genus at least two over a number field `K` has finitely many `K`-points. -/
theorem mordell {K : Type} [Field K] [NumberField K] (C : SmoothCurve K) (two_le : 2 ≤ C.genus) :
    Finite C.Point :=
  ENat.card_lt_top.1 ((Bridge.card_point_le C two_le).trans_lt (ENat.natCast_lt_top _))

/-- **The uniform boundedness conjecture for rational points on curves.** The number of `K`-points
of a curve of genus `g ≥ 2` over a number field `K` is bounded in terms of `g` and the degree of `K`
alone. From the Bombieri–Lang conjecture, Caporaso, Harris and Mazur (1997) deduced a bound in terms
of `g` and `K`, and Pacelli (1997) one in terms of `g` and the degree. -/
theorem mordell_uniform (g d : ℕ) (two_le : 2 ≤ g) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (C : SmoothCurve K),
      finrank ℚ K = d → C.genus = g → ENat.card C.Point ≤ B := by
  refine ⟨ack 11 (g + d + 1), ?_⟩
  rintro K _ _ C rfl rfl
  exact Bridge.card_point_le C two_le

/-- **Uniform boundedness with an explicit bound.** A curve of genus `g ≥ 2` over a number field of
degree `d` has at most `ack 11 (g + d + 1)` rational points. -/
theorem mordell_uniform_explicit {K : Type} [Field K] [NumberField K] (C : SmoothCurve K)
    (two_le : 2 ≤ C.genus) : ENat.card C.Point ≤ ack 11 (C.genus + finrank ℚ K + 1) :=
  Bridge.card_point_le C two_le

open CategoryTheory in
/-- **Strong uniform boundedness.** For `g ≥ 2` there is a number `N`, depending on `g` alone, such
that over each number field `K` only finitely many curves of genus `g`, up to isomorphism over `K`,
have more than `N` rational points. Caporaso, Harris and Mazur (1997, corrected 2022) deduced this
from the strong Lang conjecture. -/
theorem mordell_uniform_strong (g : ℕ) (two_le : 2 ≤ g) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K], ∃ T : Set (SmoothCurve K), T.Finite ∧
      ∀ C : SmoothCurve K, C.genus = g → N < ENat.card C.Point →
        ∃ C' ∈ T, ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom := by
  -- These curves have plane models of bounded degree and height.
  refine ⟨ack 9 (g + 1), fun K _ _ ↦ ?_⟩
  obtain ⟨T, finite, mem⟩ := Bridge.exists_finite_of_isPlaneModel K (ack 9 (g + 1))
    (ack 9 (g + 1) * degreeDiscrError K (ack 9 (g + 1)))
  refine ⟨T, finite, ?_⟩
  rintro C rfl many
  exact mem C (Bridge.exists_isPlaneModel_of_lt_card C two_le many)

/-- **Effective strong uniform boundedness.** Let `K` have degree `d` and discriminant `D`. If a
curve of genus `g ≥ 2` over `K` has more than `A = ack 9 (g + 1)` rational points, then it has a
plane model over `K`, possibly singular, of degree at most `A`, the heights of whose coefficients
sum to at most `A ((1 + log d) ^ A + log |D| / d)`. -/
theorem mordell_uniform_strong_effective {K : Type} [Field K] [NumberField K] (C : SmoothCurve K)
    (two_le : 2 ≤ C.genus) (many : ack 9 (C.genus + 1) < ENat.card C.Point) :
    ∃ (G : MvPolynomial (Fin 2) K) (x y : C.field), IsPlaneModel G x y ∧
      G.totalDegree ≤ ack 9 (C.genus + 1) ∧
      ∑ m ∈ G.support, absLogHeight₁ (G.coeff m) ≤ ack 9 (C.genus + 1) *
        ((1 + log (finrank ℚ K)) ^ ack 9 (C.genus + 1) + log (rootDiscr K)) :=
  Bridge.exists_isPlaneModel_of_lt_card C two_le many

/-! ### Plane curves and the heights of points -/

open MvPolynomial in
/-- **Mordell's conjecture for affine plane curves** (Faltings, 1983). Let `G (x, y) = 0` be a plane
curve over a number field `K`, singular or not, which over an algebraic closure `k` is irreducible
and birational to a smooth proper curve `C` of genus at least two. Then it has finitely many
`K`-points. -/
theorem mordell_affine_plane_curve {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k]
    [IsAlgClosure K k] {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field}
    (model : IsPlaneModel (G.map (algebraMap K k)) x y) (two_le : 2 ≤ C.genus) :
    {P : Fin 2 → K | eval P G = 0}.Finite :=
  -- The points have bounded height, and Northcott's theorem applies.
  (Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le K _).subset fun _ ↦
    Bridge.absLogHeight₁_le_of_two_le_genus model two_le le_rfl (Bridge.le_coeffHeight G)

open MvPolynomial in
/-- **Effective Mordell.** Let `G (x, y) = 0` be a plane curve, singular or not, over a number field
`K` of degree `d` and discriminant `D`, which over an algebraic closure `k` is irreducible and
birational to a smooth proper curve `C` of genus at least two. Let `G` have degree at most `δ` and
coefficients of height at most `H`. Then the coordinates of a `K`-point have height at most
`(15 δ) ^ (2 · 10⁸) (H + log |D| / d) + (15 δ (1 + log d)) ^ 10 ^ 15`. The bound is linear in `H`
and in the logarithmic root discriminant, with a factor that does not depend on `K`. Every
geometrically irreducible plane curve other than a vertical line is birational in this way to some
smooth proper curve (`Theorems.exists_smoothCurve_isPlaneModel`). -/
theorem mordell_effective {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k]
    [IsAlgClosure K k] {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field}
    (model : IsPlaneModel (G.map (algebraMap K k)) x y) (two_le : 2 ≤ C.genus)
    {δ : ℕ} (degree_le : G.totalDegree ≤ δ)
    {H : ℝ} (height_le : ∀ m, absLogHeight₁ (G.coeff m) ≤ H)
    {P : Fin 2 → K} (on_curve : eval P G = 0) (j : Fin 2) :
    absLogHeight₁ (P j) ≤ (15 * δ) ^ (2 * 10 ^ 8) * (H + log (rootDiscr K)) +
      (15 * δ * (1 + log (finrank ℚ K))) ^ 10 ^ 15 :=
  Bridge.absLogHeight₁_le_of_two_le_genus model two_le degree_le height_le on_curve j

open MvPolynomial in
/-- **Mordell's conjecture for smooth plane curves** (Faltings, 1983). Over a number field, a
projective plane curve of degree at least four with no singular point over the algebraic closure has
finitely many rational points. -/
theorem mordell_plane_curve {K : Type} [Field K] [NumberField K] {G : MvPolynomial (Fin 3) K}
    {N : ℕ} (homogeneous : G.IsHomogeneous N) (four_le : 4 ≤ N)
    (smooth : ∀ P : Fin 3 → AlgebraicClosure K, P ≠ 0 → aeval P G = 0 →
      ∃ i, aeval P (pderiv i G) ≠ 0) :
    {P : Projectivization K (Fin 3 → K) | eval P.rep G = 0}.Finite := by
  -- The ratios of the coordinates have bounded height, and Northcott's theorem applies.
  obtain ⟨B, height_le⟩ : ∃ B, ∀ P : Fin 3 → K, eval P G = 0 → ∀ i, P i ≠ 0 → ∀ j,
      absLogHeight₁ (P j / P i) ≤ B :=
    ⟨_, fun _ hP _ ↦ PlaneModel.absLogHeight₁_div_le_of_smooth homogeneous four_le smooth
      (Bridge.le_coeffHeight G) hP⟩
  refine (Bridge.finite_setOf_logHeight₁_div_le K _ (finrank ℚ K * B)).subset fun P hP i j hi ↦ ?_
  grw [← finrank_mul_absLogHeight₁, height_le P.rep hP i hi j]

open MvPolynomial in
/-- **Effective Mordell for smooth plane curves.** Let `G = 0` be a projective plane curve of degree
`N ≥ 4` over `K` with no singular point over the algebraic closure, and with coefficients of height
at most `H`. The ratios of the coordinates of a `K`-point have height at most
`(15 N) ^ (2 · 10⁸) (H + log |D| / d) + (15 N (1 + log d)) ^ 10 ^ 15`. -/
theorem mordell_plane_curve_effective {K : Type} [Field K] [NumberField K]
    {G : MvPolynomial (Fin 3) K} {N : ℕ} (homogeneous : G.IsHomogeneous N) (four_le : 4 ≤ N)
    (smooth : ∀ P : Fin 3 → AlgebraicClosure K, P ≠ 0 → aeval P G = 0 →
      ∃ i, aeval P (pderiv i G) ≠ 0)
    {H : ℝ} (height_le : ∀ m, absLogHeight₁ (G.coeff m) ≤ H)
    {P : Fin 3 → K} (on_curve : eval P G = 0) {i : Fin 3} (ne_zero : P i ≠ 0) (j : Fin 3) :
    absLogHeight₁ (P j / P i) ≤ (15 * N) ^ (2 * 10 ^ 8) * (H + log (rootDiscr K)) +
      (15 * N * (1 + log (finrank ℚ K))) ^ 10 ^ 15 :=
  PlaneModel.absLogHeight₁_div_le_of_smooth homogeneous four_le smooth height_le on_curve ne_zero j

/-! ### Superelliptic, hyperelliptic and Fermat curves -/

open Polynomial in
/-- **Mordell's conjecture for superelliptic curves** (Faltings, 1983). For `f` squarefree with
`(N - 1) deg f > 2 N`, which makes the genus at least two, `y ^ N = f (x)` has finitely many
solutions in a number field. The condition leaves out quadratic `f` with `N ≥ 5`, where completing
the square gives a hyperelliptic equation. -/
theorem mordell_superelliptic {K : Type} [Field K] [NumberField K] {f : K[X]} {N : ℕ}
    (squarefree : Squarefree f) (large : 2 * N < (N - 1) * f.natDegree) :
    {(x, y) : K × K | y ^ N = f.eval x}.Finite := by
  -- The solutions have bounded height, and Northcott's theorem applies.
  obtain ⟨B, height_le⟩ : ∃ B, ∀ x y : K, y ^ N = f.eval x → ∀ j,
      absLogHeight₁ (![x, y] j) ≤ B :=
    ⟨_, fun _ _ ↦ PlaneModel.absLogHeight₁_le_of_superelliptic squarefree large le_self_add
      le_add_self (f.coeff.single_eval_le_sum absLogHeight₁_zero absLogHeight₁_nonneg)⟩
  have northcott := finite_setOf_absLogHeight₁_le K B
  exact (northcott.prod northcott).subset fun (x, y) hxy ↦
    ⟨height_le x y hxy 0, height_le x y hxy 1⟩

open Polynomial in
/-- **Effective Mordell for superelliptic curves.** Let `f` be squarefree with
`(N - 1) deg f > 2 N` and with coefficients of height at most `H`, and let `δ` be at least `N` and
`deg f`. For a solution of `y ^ N = f (x)` in `K`, both `x` and `y` have height at most
`(15 δ) ^ (2 · 10⁸) (H + log |D| / d) + (15 δ (1 + log d)) ^ 10 ^ 15`. -/
theorem mordell_superelliptic_effective {K : Type} [Field K] [NumberField K] {f : K[X]} {N : ℕ}
    (squarefree : Squarefree f) (large : 2 * N < (N - 1) * f.natDegree)
    {δ : ℕ} (exponent_le : N ≤ δ) (degree_le : f.natDegree ≤ δ)
    {H : ℝ} (height_le : ∀ n, absLogHeight₁ (f.coeff n) ≤ H)
    {x y : K} (on_curve : y ^ N = f.eval x) :
    max (absLogHeight₁ x) (absLogHeight₁ y) ≤
      (15 * δ) ^ (2 * 10 ^ 8) * (H + log (rootDiscr K)) +
        (15 * δ * (1 + log (finrank ℚ K))) ^ 10 ^ 15 :=
  have bound := PlaneModel.absLogHeight₁_le_of_superelliptic squarefree large exponent_le degree_le
    height_le on_curve
  max_le (bound 0) (bound 1)

open Polynomial in
/-- **Mordell's conjecture for hyperelliptic curves** (Faltings, 1983). For `f` squarefree of degree
at least five, `y ^ 2 = f (x)` has finitely many solutions in a number field. -/
theorem mordell_hyperelliptic {K : Type} [Field K] [NumberField K] {f : K[X]}
    (squarefree : Squarefree f) (five_le : 5 ≤ f.natDegree) :
    {(x, y) : K × K | y ^ 2 = f.eval x}.Finite :=
  mordell_superelliptic squarefree (by omega)

open Polynomial in
/-- **Fermat curves** (Faltings, 1983). For `n ≥ 4` and nonzero `a`, `b` the equation
`a x ^ n + b y ^ n = 1` has finitely many solutions in a number field. -/
theorem fermat_curve_finite {K : Type} [Field K] [NumberField K] {n : ℕ} (four_le : 4 ≤ n)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : {(x, y) : K × K | a * x ^ n + b * y ^ n = 1}.Finite := by
  -- This is the curve `y ^ n = f (x)` for the squarefree polynomial `f = -a / b * (X ^ n - 1 / a)`.
  let f : K[X] := C (-a / b) * (X ^ n - C a⁻¹)
  have leading_ne_zero : -a / b ≠ 0 := div_ne_zero (neg_ne_zero.2 ha) hb
  have separable : f.Separable :=
    (separable_X_pow_sub_C a⁻¹ (Nat.cast_ne_zero.2 (by omega)) (inv_ne_zero ha)).unit_mul
      (isUnit_C.2 leading_ne_zero.isUnit)
  have large : 2 * n < (n - 1) * f.natDegree := by
    rw [natDegree_C_mul leading_ne_zero, natDegree_X_pow_sub_C]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  refine (mordell_superelliptic separable.squarefree large).subset ?_
  rintro ⟨x, y⟩ (hxy : a * x ^ n + b * y ^ n = 1)
  have on_curve : y ^ n = -a / b * (x ^ n - a⁻¹) := by
    field_simp
    linear_combination hxy
  simpa [f] using on_curve

end Theorems
