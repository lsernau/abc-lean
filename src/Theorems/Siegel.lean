import Theorems.Bridge.SiegelDescent
import Theorems.Mordell

/-!
# Siegel's theorem on integral points

An affine plane curve of genus `g` with `n` points at infinity, where `2 g + n > 2`, has finitely
many `S`-integral points (`siegel`), and their heights are bounded explicitly (`siegel_effective`).
Genus and points at infinity are those of a smooth proper model (`SmoothCurve`) over an algebraic
closure. The other forms use Mathlib's notions alone.

A curve `y ^ 2 = f (x)` with `f` squarefree of degree at least three has finitely many points with
`S`-integral `x`; in particular so has an elliptic curve. If `r` is a root of `f`, then over
`K (r)` the number `x - r` is a square up to finitely many factors `a`, and `x = r + a t ^ 2`
raises the degree from `m` to `2 m - 2`. After at most two such steps `mordell_hyperelliptic`
applies.
-/

open NumberField IsDedekindDomain

namespace Theorems

open MvPolynomial Module Real Curve in
open AlgebraicGeometry.Scheme (localRing) in
/-- **Siegel's theorem** (Siegel, 1929; for `S`-integers, Mahler, 1934, in genus one over `ℚ`, and
Lang, 1960). Let `G (x, y) = 0` be a plane curve over a number field `K`, singular or not, which
over an algebraic closure `k` is irreducible and birational to a smooth proper curve `C` of genus
`g`. Let `n` be the number of points at infinity, the points of `C` at which `x` or `y` has a pole.
If `2 g + n > 2` and `S` is a finite set of primes, the curve has finitely many `S`-integral
points. Every geometrically irreducible plane curve other than a vertical line has such a model `C`
(`Theorems.exists_smoothCurve_isPlaneModel`). Only plane curves are treated. -/
theorem siegel {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k] [IsAlgClosure K k]
    {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field}
    (model : IsPlaneModel (G.map (algebraMap K k)) x y)
    (two_lt : 2 < 2 * C.genus + {Q : C.X | x ∉ localRing Q ∨ y ∉ localRing Q}.encard)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    {P : Fin 2 → K | (∀ j, P j ∈ S.integer K) ∧ eval P G = 0}.Finite :=
  -- The `S`-integral points have bounded height, and Northcott's theorem applies.
  (Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le K _).subset fun _ ⟨integral, on_curve⟩ ↦
    Bridge.absLogHeight₁_le_of_points_at_infinity model two_lt le_rfl
      (Bridge.le_coeffHeight G) hS integral on_curve

open MvPolynomial Module Real Curve in
open AlgebraicGeometry.Scheme (localRing) in
/-- **Effective Siegel.** In the situation of `siegel`, let `G` have degree at most `δ` and
coefficients of absolute logarithmic height at most `H`, and let `K` have degree `d` and
discriminant `D`. Then the coordinates of an `S`-integral point have height at most
`(225 δ³) ^ (2 · 10⁸) (H + ∑_{v ∈ S} log N(v) / d + log |D| / d)` plus
`(225 δ³ (1 + log d)) ^ (10¹⁵)`; here `log (rootDiscr K) = log |D| / d`. Baker's method gives
effective bounds only for special classes of curves, such as those of genus at most one. -/
theorem siegel_effective {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k]
    [IsAlgClosure K k] {G : MvPolynomial (Fin 2) K} {C : SmoothCurve k} {x y : C.field}
    (model : IsPlaneModel (G.map (algebraMap K k)) x y)
    (two_lt : 2 < 2 * C.genus + {Q : C.X | x ∉ localRing Q ∨ y ∉ localRing Q}.encard)
    {δ : ℕ} (degree_le : G.totalDegree ≤ δ)
    {H : ℝ} (height_le : ∀ m, absLogHeight₁ (G.coeff m) ≤ H)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {P : Fin 2 → K}
    (integral : ∀ j, P j ∈ Set.integer (S : Set (HeightOneSpectrum (𝓞 K))) K)
    (on_curve : eval P G = 0) (j : Fin 2) :
    absLogHeight₁ (P j) ≤ (225 * δ ^ 3) ^ (2 * 10 ^ 8) *
        (H + (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + log (rootDiscr K)) +
      (225 * δ ^ 3 * (1 + log (finrank ℚ K))) ^ 10 ^ 15 := by
  have bound := Bridge.absLogHeight₁_le_of_points_at_infinity model two_lt degree_le
    height_le S.finite_toSet integral on_curve j
  rwa [truncatedCount_coe] at bound

/-- **Siegel's theorem for hyperelliptic equations** (Siegel, 1926, over `ℤ`). Let `f` be a
squarefree polynomial of degree at least three over a number field `K`, and `S` a finite set of
primes. Then `f (x)` is a square in `K` for only finitely many `S`-integers `x` of `K`. -/
theorem siegel_hyperelliptic {K : Type} [Field K] [NumberField K] {f : Polynomial K}
    (squarefree : Squarefree f) (three_le : 3 ≤ f.natDegree)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    {x : K | x ∈ S.integer K ∧ IsSquare (f.eval x)}.Finite := by
  -- Degree at least five follows from Mordell's conjecture; degree four is reduced to degree six,
  -- and degree three to degree four.
  have five_le (L : Type) [Field L] [NumberField L] (g : Polynomial L) (hg : Squarefree g)
      (degree : 5 ≤ g.natDegree) : {x : L | IsSquare (g.eval x)}.Finite :=
    ((mordell_hyperelliptic hg degree).image Prod.fst).subset
      fun x ⟨y, hy⟩ ↦ ⟨(x, y), (hy.trans (sq y).symm).symm, rfl⟩
  obtain ⟨p, hp, clears⟩ := Bridge.exists_isIntegral_pow_mul hS
  have four (L : Type) [Field L] [NumberField L] (g : Polynomial L) (hg : Squarefree g)
      (degree : g.natDegree = 4) :
      {x : L | (∃ N : ℕ, IsIntegral ℤ (p ^ N * x)) ∧ IsSquare (g.eval x)}.Finite :=
    Bridge.finite_isSquare_eval_of_double hp (n := 3)
      (fun M _ _ h hh six ↦ (five_le M h hh (by omega)).subset fun _ ↦ And.right) hg degree
  obtain degree | degree | degree : f.natDegree = 3 ∨ f.natDegree = 4 ∨ 5 ≤ f.natDegree := by omega
  · exact (Bridge.finite_isSquare_eval_of_double hp (n := 2) four squarefree degree).subset
      fun x ↦ And.imp_left (clears x)
  · exact (four K f squarefree degree).subset fun x ↦ And.imp_left (clears x)
  · exact (five_le K f squarefree degree).subset fun _ ↦ And.right

/-- **Siegel's theorem for elliptic curves** (Siegel, 1929; for `S`-integers, Mahler, 1934, over `ℚ`
and Lang, 1960). For a finite set `S` of primes, an elliptic curve over a number field has finitely
many points whose `x`-coordinate is an `S`-integer. -/
theorem siegel_elliptic {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    [W.IsElliptic] {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    {(x, y) : K × K | x ∈ S.integer K ∧ W.toAffine.Equation x y}.Finite := by
  -- Complete the square: `(2 y + a₁ x + a₃) ^ 2` is the cubic `4 x ^ 3 + b₂ x ^ 2 + 2 b₄ x + b₆`,
  -- whose discriminant is `16 Δ`.
  let P := W.twoTorsionPolynomial
  have lead : P.a ≠ 0 := (by norm_num : (4 : K) ≠ 0)
  have separable : P.toPoly.Separable := by
    have splits := Polynomial.SplittingField.splits P.toPoly
    rw [← Polynomial.nodup_aroots_iff_of_splits (Cubic.ne_zero_of_a_ne_zero lead) splits,
      Polynomial.aroots_def, ← Cubic.map_roots, ← Cubic.discr_ne_zero_iff_roots_nodup lead splits]
    exact W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic two_ne_zero.isUnit
  have finite_x :=
    siegel_hyperelliptic separable.squarefree (Cubic.natDegree_of_a_ne_zero lead).ge hS
  refine .of_finite_fibers Prod.fst (finite_x.subset ?_) fun x _ ↦ ?_
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
    refine ⟨hx, 2 * y + W.a₁ * x + W.a₃, ?_⟩
    rw [W.eval_toPoly_twoTorsionPolynomial, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    linear_combination -4 * (W.toAffine.equation_iff x y).1 hxy
  · -- For given `x` the equation is a monic quadratic in `y`.
    have monic := W.toAffine.monic_polynomial.map (Polynomial.evalRingHom x)
    refine ((Polynomial.finite_setOfPred_isRoot monic.ne_zero).image (x, ·)).subset ?_
    rintro ⟨_, y⟩ ⟨⟨-, hxy⟩, rfl⟩
    exact ⟨y, (Polynomial.map_evalRingHom_eval ..).trans hxy, rfl⟩

/-- **Siegel's theorem for elliptic curves over `ℤ`** (Mordell, 1922; Siegel, 1926). A Weierstrass
equation with integer coefficients and nonzero discriminant has finitely many integer solutions. -/
theorem siegel_elliptic_int (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    {(x, y) : ℤ × ℤ | W.toAffine.Equation x y}.Finite := by
  have : (W.map (Int.castRingHom ℚ)).IsElliptic := ⟨by simpa using hΔ⟩
  have injective : Function.Injective (Prod.map Int.cast Int.cast : ℤ × ℤ → ℚ × ℚ) :=
    Int.cast_injective.prodMap Int.cast_injective
  refine ((siegel_elliptic (W.map (Int.castRingHom ℚ)) Set.finite_empty).preimage
    injective.injOn).subset ?_
  rintro ⟨x, y⟩ hxy
  exact ⟨intCast_mem _ x, WeierstrassCurve.Affine.Equation.map (Int.castRingHom ℚ) hxy⟩

end Theorems
