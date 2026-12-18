import Theorems.Bridge.Curves
import Theorems.Bridge.Reduction
import New.Curves.Shafarevich.Main

/-!
# Shafarevich's conjecture for curves

Up to isomorphism, a number field has finitely many curves of given genus `g ≥ 2` with good
reduction outside a given finite set `S` of primes (`shafarevich`): each has an equation of bounded
degree and explicitly bounded height (`shafarevich_effective`). Curves are smooth, proper and
geometrically integral schemes (`SmoothCurve`), and the genus is the dimension of the space of
regular differentials. Good reduction at a prime means that the curve is the generic fibre of a
smooth proper scheme over the local ring of that prime.

Shafarevich's own theorem for elliptic curves is stated over `ℚ` with Mathlib's notions alone
(`shafarevich_elliptic`). The invariants `c₄`, `c₆` of such a curve scale to integers `x`, `y`
such that every prime factor of `x ^ 3 - y ^ 2` is `2`, `3` or in `S`. By `abc` there are
finitely many such pairs up to the scaling `(u ^ 4 x, u ^ 6 y)`.
-/

namespace Theorems

open NumberField IsDedekindDomain CategoryTheory Module Real Curve in
/-- **Shafarevich's conjecture for curves** (posed by Shafarevich, 1962; proved by Faltings, 1983).
Let `K` be a number field, `S` a finite set of primes and `g ≥ 2`. Up to isomorphism over `K` there
are finitely many smooth, proper, geometrically integral curves of genus `g` with good reduction
outside `S`. -/
theorem shafarevich {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    {g : ℕ} (two_le : 2 ≤ g) :
    ∃ T : Set (SmoothCurve K), T.Finite ∧ ∀ C : SmoothCurve K, C.genus = g → C.IsGoodOutside S →
      ∃ C' ∈ T, ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom := by
  -- These curves have plane models of bounded degree and height.
  obtain ⟨B, small⟩ : ∃ B, ∀ C : SmoothCurve K, C.genus = g → C.IsGoodOutside S →
      ∃ (G : MvPolynomial (Fin 2) K) (x y : C.field), IsPlaneModel G x y ∧
        G.totalDegree ≤ 8 * g - 8 ∧ G.coeffHeight ≤ B :=
    ⟨_, fun C genus good ↦
      genus ▸ Shafarevich.exists_isPlaneModel_coeffHeight_le C good (two_le.trans_eq genus.symm)⟩
  obtain ⟨T, finite, mem⟩ := Bridge.exists_finite_of_isPlaneModel K (8 * g - 8) B
  exact ⟨T, finite, fun C genus good ↦ mem C (small C genus good)⟩

open NumberField IsDedekindDomain CategoryTheory Module Real Curve in
/-- **Effective Shafarevich.** Let a curve of genus `g ≥ 2` over a number field `K` of degree `d`
and discriminant `D` have good reduction outside a finite set `S` of primes. Then it has a plane
model over `K`, possibly singular: the irreducible equation `G(x, y) = 0` of two generators of its
function field. The degree of `G` is at most `8 g - 8`, and the absolute logarithmic heights of its
coefficients sum to at most `ack 6 (g + d + 2) · (1 + ∑_{v ∈ S} log N(v) + log |D|) / d`, where
`ack` is the Ackermann function. -/
theorem shafarevich_effective {K : Type} [Field K] [NumberField K] (C : SmoothCurve K)
    (two_le : 2 ≤ C.genus) {S : Finset (HeightOneSpectrum (𝓞 K))} (good : C.IsGoodOutside S) :
    ∃ (G : MvPolynomial (Fin 2) K) (x y : C.field), IsPlaneModel G x y ∧
      G.totalDegree ≤ 8 * C.genus - 8 ∧
      ∑ m ∈ G.support, absLogHeight₁ (G.coeff m) ≤ ack 6 (C.genus + finrank ℚ K + 2) *
        ((1 + ∑ v ∈ S, log (Ideal.absNorm v.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K) :=
  Shafarevich.exists_isPlaneModel_coeffHeight_le C good two_le

open WeierstrassCurve in
/-- **Shafarevich's theorem** (1962) over `ℚ`. For a finite set `S` of primes there is a finite set
`T` of curves such that every elliptic curve over `ℚ` with good reduction at all primes outside `S`
is isomorphic over `ℚ` to a member of `T`. Good reduction at `p` is read on a minimal Weierstrass
equation over `ℤ_[p]`. Number fields other than `ℚ` are not covered. -/
theorem shafarevich_elliptic (S : Finset ℕ) :
    ∃ T : Finset (WeierstrassCurve ℚ), ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (∀ (p : ℕ) [Fact p.Prime], p ∉ S →
        ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) →
      ∃ u : VariableChange ℚ, u • E ∈ T := by
  -- Write `(c₄, c₆) = (v ^ 4 a, v ^ 6 b)` with the prime factors of `a ^ 3 - b ^ 2` in a fixed
  -- finite set. Then `(a, b) = (u ^ 4 x, u ^ 6 y)` for one of finitely many pairs `(x, y)`, and the
  -- curve is isomorphic to `Y ^ 2 = X ^ 3 - x / 48 * X - y / 864`.
  classical
  obtain ⟨T, hT⟩ :=
    Bridge.exists_finite_cube_sub_sq_primeFactors_subset (Nat.primeFactors 1728 ∪ S)
  refine ⟨T.image fun (x, y) ↦ ⟨0, 0, 0, -x / 48, -y / 864⟩, fun E _ good ↦ ?_⟩
  obtain ⟨v, a, b, hv, c₄_eq, c₆_eq, dvd_of_good⟩ := Bridge.exists_scaling_dvd_of_hasGoodReduction E
  have hab : a ^ 3 ≠ b ^ 2 := by
    qify
    grind [E.c_relation, E.isUnit_Δ.ne_zero]
  obtain ⟨u, x, y, hu, ha, hb, mem⟩ := hT a b hab fun p mem ↦ by
    obtain ⟨hp, dvd_sub, -⟩ := Nat.mem_primeFactors.1 mem
    have := Fact.mk hp
    refine Finset.mem_union.2 (or_iff_not_imp_right.2 fun notMem ↦ ?_)
    exact hp.mem_primeFactors (dvd_of_good p (good p notMem) (Int.natCast_dvd.2 dvd_sub)) (by simp)
  have hx : (x : ℚ) = E.c₄ / (v * u) ^ 4 := by simp [c₄_eq, ha, field]
  have hy : (y : ℚ) = E.c₆ / (v * u) ^ 6 := by simp [c₆_eq, hb, field]
  -- Complete the square and the cube, and scale by `v * u`.
  refine ⟨⟨Units.mk0 (v * u) (by positivity), -E.b₂ / 12, -E.a₁ / 2, E.a₁ * E.b₂ / 24 - E.a₃ / 2⟩,
    Finset.mem_image.2 ⟨(x, y), mem, ?_⟩⟩
  simp only [hx, hy, variableChange_def, c₄, c₆, b₂, b₄, b₆, Units.val_inv_eq_inv_val,
    Units.val_mk0]
  congr 1 <;> ring

end Theorems
