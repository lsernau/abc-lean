import Lib.Arithmetic.NormFormValues
import New.Corollaries.IntegerValues.Jacobian
import New.Corollaries.IntegerValues.Section

/-!
# Few values on a sector, or a section

This is the main file of the folder, a corollary of the short tangent theorem; the glossary
is in `Derivations`. Let `f ∈ ℚ[x, y]`, and let `S` be a closed sector with
vertex at the origin, of any positive angle; it may be the plane (`IsPlaneSector`). A *section* is a
polynomial path `q` with `f(q(T)) = T` that passes through infinitely many integer points of `S`
(`IsSection`); in the plane `x + y²` has the section `(T, 0)`, and `x² + y²` has none. Main result
(`hasLandauBound_image`): if `deg f ≥ 3` or `S` is the plane, and there is no section, then `f`
takes `O(N / √(log N))` values in `[-N, N]` on `S ∩ ℤ²`.

1. Otherwise, along some ultrafilter on `S ∩ ℤ²`, the values avoid all sets of so few elements.
2. Let `L` be the logarithmic height of the point `z`, and `w g = lim |g(z)| ^ (1 / L)`, a
   valuation like `2 ^ degree`. The short tangent theorem gives derivations on these families of
   numbers. With them `Jacobian` shows that the points lie on a section, or
   `w f * w (Jac (g, h)) ≤ w g * w h` for all `g`, `h`; for `w = 2 ^ degree` this would say
   `deg f ≤ 2`. As it has many values, `f` is no `P(g)` with `deg P ≠ 1` and no norm form.
3. In coordinates `u`, `v` with `w u < w v` induct on the degree of `f` in `v`, if it is at least
   two. Let `c(u)` minimise `w (v - c(u))`. By `JacobianBound`, `t = v - c(u)` has `w t ≤ w u`. If
   `w t < w u`, then `f` has a smaller degree in `u` over `t`, so pass to `(t, u)`. If `w t = w u`,
   then `f` is a conic, linear in `u` over some `t - r u`. For `f = u + (v - u²)²` one step gives
   `f = u + t²`.
4. Once `f` is linear in `v`, it is linear along a path `u = a T ^ n`, `v = b T ^ (n + 1)` through
   one of the points. On it `u = o(v)`, and `u`, `v` keep the signs that they have at the points.
   This passes back to the first coordinates, linear if `deg f ≥ 3`, where it fixes the sign of
   every linear form, so the path ends in `S` (`Section`).
-/

open Asymptotics Filter Set SignType

namespace BinaryValues

variable {f u v : Poly} {S : Set (ℝ × ℝ)} {𝒰 : Ultrafilter (ℤ × ℤ)}

section

open Polynomial Polynomial.Bivariate

attribute [-simp] aevalAevalEquiv_apply_apply
attribute [local simp] aevalAeval_C aevalAeval_Y

variable {F : ℚ[X][Y]}

/-! ### Polynomials that are linear in one coordinate

Notation: `Poly` is `ℚ[x, y]`, `value f z` is `f(z)`, and `toReal z` is the integer point `z` in the
real plane. `IsCoordinateChange f u v F` says that `ℚ[x, y] = ℚ[u, v]` and
`f = F(u, v)`. We say that `f` *has many values* if it does not take only `O(N / √(log N))` values
in `[-N, N]` on `ℤ²` (`HasLandauBound`); this excludes `g²` and `x² + y²`. A *path with the signs of
`𝒰`* (`IsLinearPathWithSigns`) is a polynomial path through an integer point along which `f` has
degree one, `u = o(v)` as `T → +∞`, and `u`, `v` have for large `T` the signs that they have along
`𝒰`. The hypothesis `IsCoordinateChange` is named `chart`.
-/

section

variable (many : ¬ (range (value f)).HasLandauBound)
include many

/-- If `f = P(g)` has many values, then `P` has degree one. -/
theorem natDegree_eq_one_of_aeval_eq {g : Poly} {P : ℚ[X]} (eq : aeval g P = f) : P.natDegree = 1 :=
  by_contra fun ne ↦ many (eq ▸ hasLandauBound_aeval g ne)

/-- Let `f` be a conic of degree two in `v` that takes more than `O(N / √(log N))` values in
`[-N, N]`. By Landau's bound its quadratic part is no multiple of the norm form of a quadratic
field, so it has a rational factor `v - r u`. Then `f` has degree at most one in `u` for the
coordinates `v - r u`, `u`: it is `α(v - r u) u + β(v - r u)` for polynomials `α`, `β`. -/
theorem exists_eq_linear_of_totalDegree_le_two (chart : IsCoordinateChange f u v F)
    (degree : (equivMvPolynomial ℚ F).totalDegree ≤ 2) (hv : 2 ≤ F.natDegree) :
    ∃ (r : ℚ) (α β : ℚ[X]), IsCoordinateChange f (v - r • u) u (C α * Y + C β) := by
  -- Write `f = a u² + b u v + c v² + d u + e v + g`. As `f` is no norm form, its discriminant is a
  -- square, so that `c r² + b r + a = 0` has a rational root `r`.
  obtain ⟨a, b, c, d, e, g, eq⟩ := exists_eq_conic degree
  have hc : c ≠ 0 := fun zero ↦ hv.not_gt <| by
    simp [(equivMvPolynomial ℚ).eq_symm_apply.2 eq, conic, zero]
    compute_degree
  replace eq : f = MvPolynomial.aeval ![u, v] (conic a b c d e g) := by
    rw [← eq, aeval_equivMvPolynomial, chart.eq]
  have square : IsSquare (discrim c b a) := by
    -- Complete the square in `v`, then in `u`; the factor `-4 c Δ` clears the denominators.
    let Δ := discrim c b a
    let t := b * e - 2 * c * d
    have norm_form : (-4 * c * Δ) • f = (Δ • u + .C t) ^ 2 -
        Δ • ((2 * c) • v + b • u + .C e) ^ 2 + .C (Δ * (e ^ 2 - 4 * c * g) - t ^ 2) := by
      refine MvPolynomial.funext fun x ↦ ?_
      simp [eq, conic, Δ, t, discrim]
      ring
    by_contra nonsquare
    have ne : Δ ≠ 0 := ne_of_apply_ne IsSquare (by simpa)
    exact many (hasLandauBound_of_smul_eq_norm (by simp [hc, ne]) nonsquare norm_form)
  obtain ⟨r, root⟩ : ∃ r, c * (r * r) + b * r + a = 0 := exists_quadratic_eq_zero hc square
  -- In terms of `v - r u` and `u` the term in `u²` drops out.
  refine ⟨r, C (2 * c * r + b) * X + C (e * r + d), C c * X ^ 2 + C e * X + C g,
    (chart.sub_smul r).bijective, MvPolynomial.funext fun x ↦ ?_⟩
  simp [eq, conic]
  linear_combination -u.eval x ^ 2 * root

/-- The case of degree at most one in `v`. Let `f = α(u) v + β(u)` in coordinates `u`, `v`, and let
`f` take more than `O(N / √(log N))` values in `[-N, N]`. Let `𝒰` be an ultrafilter of integer
points along which no nonzero polynomial vanishes. Then `f` has degree one along a polynomial path
through an integer point on which `u = o(v)`, and `u`, `v` end with the signs that they have along
`𝒰`. The proof takes a line in the coordinates `u`, `v`, or a parabola if `α = 0`. -/
theorem exists_isLinearPathWithSigns_of_eq_linear {α β : ℚ[X]}
    (chart : IsCoordinateChange f u v (C α * Y + C β))
    (generic : ∀ g ≠ (0 : Poly), ∀ᶠ z in 𝒰, value g z ≠ 0) :
    ∃ q, IsLinearPathWithSigns f u v 𝒰 q := by
  -- At almost all points `u` and `v` are not zero, nor is `α(u)` unless `α = 0`.
  have ne (G : ℚ[X][Y]) : ∀ᶠ z in 𝒰, G ≠ 0 → value (aevalAeval u v G) z ≠ 0 :=
    eventually_imp_distrib_left.2 fun hG ↦ generic _ ((map_ne_zero_iff _ chart.bijective.1).2 hG)
  have nonzero :
      ∀ᶠ z in 𝒰, value u z ≠ 0 ∧ value v z ≠ 0 ∧ (α ≠ 0 → α.eval (value u z) ≠ 0) := by
    simpa [value_aeval] using (ne (C X)).and ((ne Y).and (ne (C α)))
  -- Along `𝒰` the signs of `u` and `v` are constant. Take such a point `z` with these signs.
  have constant (g : Poly) : ∃ σ, ∀ᶠ z in 𝒰, sign (value g z) = σ :=
    𝒰.eventually_exists_iff.1 (by simp)
  obtain ⟨⟨_, sign_u⟩, _, sign_v⟩ := And.intro (constant u) (constant v)
  obtain ⟨z, ⟨ha, hb, hα⟩, rfl, rfl⟩ := (nonzero.and (sign_u.and sign_v)).exists
  set a := value u z
  set b := value v z
  -- For some `n`, `f` has degree one along the path `u = a T ^ n`, `v = b T ^ (n + 1)`.
  obtain ⟨n, linear⟩ :
      ∃ n, (α.comp (monomial n a) * monomial (n + 1) b + β.comp (monomial n a)).natDegree = 1 := by
    obtain rfl | α_ne := eq_or_ne α 0
    · -- If `f = β(u)`, then `β` is linear. Take a parabola, on which `f` is `β(a T)`.
      have degree : β.natDegree = 1 := natDegree_eq_one_of_aeval_eq many (by simpa using chart.eq)
      exact ⟨1, by simp [natDegree_comp, degree, ha]⟩
    · -- Otherwise take a line, on which `f` is `α(a) b T + β(a)`.
      exact ⟨0, by simp [hα α_ne, hb]⟩
  obtain ⟨q, q_u, q_v⟩ := (chart.existsUnique_point (monomial n a) (monomial (n + 1) b)).exists
  -- At time one it is at `z`, since the values of `u` and `v` determine a point.
  have same_point : ![(z.1 : ℚ), z.2] = fun i ↦ (q i).eval 1 :=
    (chart.existsUnique_point a b).unique ⟨rfl, rfl⟩ (by simp [← eval_aeval_path, q_u, q_v])
  exact ⟨q, {
    mem_range := ⟨z, toReal_eq_pathPoint_iff.2 same_point⟩
    linear := by
      simpa [← chart.eq, ← aeval_algHom_apply, ← comp_eq_aeval, q_u, q_v] using linear
    natDegree_lt := by simpa [q_u, q_v, hb, Nat.lt_succ_iff] using natDegree_monomial_le a
    sign_left := by simpa [q_u] using sign_u
    sign_right := by simpa [q_v] using sign_v }⟩

end

/-! ### Descent on the degree -/

namespace HasJacobianBound

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation Poly Γ}
  (h : HasJacobianBound MvPolynomial.pderiv w f) (chart : IsCoordinateChange f u v F)
include h chart

/-- If `w` has the Jacobian bound for `f`, then the coordinate `u` has value at least one. -/
theorem one_le_left : 1 ≤ w u := by simpa using (h.comap chart).one_le (C X) (by simp)

/-- Let `w` have the Jacobian bound for `f`, and let `u` be a coordinate. If `w (g - c(u)) < w g`,
then `w g = w (c(u)) = w u ^ deg c`. -/
theorem eq_pow_natDegree {g : Poly} {c : ℚ[X]} (near : w (g - aeval u c) < w g) :
    w g = w u ^ c.natDegree := by
  have hc : c ≠ 0 := by rintro rfl; simp at near
  have power : w (aeval u c) = w u ^ c.natDegree := by
    simpa using Valuation.map_C_eq_pow_natDegree (h.comap chart).one_le hc
  simpa [power] using (w.map_sub_eq_of_lt_left near).symm

/-- Let `w` have the Jacobian bound for `f = F(u, v)`. Then the distance `w (v - c(u))` attains a
minimum over `c ∈ ℚ[u]`: no `c'(u)` is nearer to `v - c(u)` than zero. -/
theorem exists_nearest_polynomial :
    ∃ c : ℚ[X], ∀ c' : ℚ[X], w (v - aeval u c) ≤ w (v - aeval u c - aeval u c') := by
  -- Otherwise each distance is a power of `w u`. Take the least power.
  by_contra! nearer
  choose c' lt using nearer
  let n (c : ℚ[X]) := (c' c).natDegree
  have power (c : ℚ[X]) : w (v - aeval u c) = w u ^ n c := h.eq_pow_natDegree chart (lt c)
  let c := Function.argmin n
  apply (lt c).not_ge
  calc w (v - aeval u c) = w u ^ n c := power c
    _ ≤ w u ^ n (c + c' c) := pow_le_pow_right₀ (h.one_le_left chart) (Function.argmin_le n _)
    _ = w (v - aeval u c - aeval u (c' c)) := by rw [← power, map_add, sub_sub]

variable (many : ¬ (range (value f)).HasLandauBound)
include many

/-- Let `w` have the Jacobian bound for `f = F(u, v)`, let `w u = w v > 1`, and let
`w v ≤ w (v - c(u))` for all polynomials `c`. If `f` has many values, it has total degree at most
two in `u`, `v`: it is indecomposable, so `totalDegree_le_two_of_indecomposable` applies. -/
theorem totalDegree_le_two (nearest : ∀ c : ℚ[X], w v ≤ w (v - aeval u c))
    (same : w u = w v) (one_lt : 1 < w v) : (equivMvPolynomial ℚ F).totalDegree ≤ 2 :=
  (h.comap chart).totalDegree_le_two_of_indecomposable (by simpa) (by simpa) (by simpa)
    fun n P eq ↦ natDegree_eq_one_of_aeval_eq many (by rw [← chart.eq, ← eq, ← aeval_algHom_apply])

/-- Let `w` have the Jacobian bound for `f = F(u, v)`, and let `f` have many values. If `f` has
total degree at least three in `u`, `v`, and `w v ≤ w u` and `w u > 1`, then `w (v - r u) < w u` for
some rational `r`. -/
theorem exists_sub_smul_lt (degree : 3 ≤ (equivMvPolynomial ℚ F).totalDegree) (le : w v ≤ w u)
    (one_lt : 1 < w u) : ∃ r : ℚ, w (v - r • u) < w u := by
  obtain lt | same := le.lt_or_eq
  · exact ⟨0, by simpa using lt⟩
  -- For `|v| = |u|` some `c(u)` is near to `v`. By its size, `c` is linear.
  obtain ⟨c, near⟩ : ∃ c : ℚ[X], w (v - aeval u c) < w v := by
    by_contra! nearest
    exact (h.totalDegree_le_two chart many nearest same.symm (same ▸ one_lt)).not_gt degree
  have power : w u ^ c.natDegree = w u ^ 1 := by rw [← h.eq_pow_natDegree chart near, same, pow_one]
  obtain ⟨r, b, rfl⟩ : ∃ r b, c = C r * X + C b :=
    exists_eq_X_add_C_of_natDegree_le_one (pow_right_injective₀ one_lt.pos one_lt.ne' power).le
  refine ⟨r, ?_⟩
  calc w (v - r • u) = w (v - aeval u (C r * X + C b) + b • 1) := by
        simp [Algebra.smul_def, sub_add]
    _ < w u := w.map_add_lt (near.trans_eq same)
        ((w.map_smul_le_of_one_le h.one_le b 1).trans_lt (by simpa))

omit chart in
/-- Starting coordinates for the descent. Let `f` take more than `O(N / √(log N))` values in
`[-N, N]`. Let the valuation `w` be at least one on nonzero polynomials, have
`w f * w (Jac (g, h)) ≤ w g * w h` (`HasJacobianBound`) and exceed one at `x` or `y`. Then
`ℚ[x, y] = ℚ[u, v]` for some `u`, `v` with `w u < w v`, and if `deg f ≥ 3` the change of coordinates
is linear. -/
theorem exists_isCoordinateChange_map_lt (one_lt : ∃ i, 1 < w (.X i)) :
    ∃ u v F, IsCoordinateChange f u v F ∧ w u < w v ∧
      (3 ≤ f.totalDegree → ∀ i, .X i ∈ Submodule.span ℚ {u, v}) := by
  have chart := isCoordinateChange_X f
  simp only [Fin.forall_fin_two, Submodule.mem_span_pair]
  set x : Poly := .X 0
  set y : Poly := .X 1
  obtain lt | le := lt_or_ge (w x) (w y)
  · exact ⟨x, y, _, chart, lt, fun _ ↦ ⟨⟨1, 0, by simp⟩, 0, 1, by simp⟩⟩
  have large : 1 < w x := (Fin.exists_fin_two.1 one_lt).elim id (·.trans_le le)
  by_cases degree : 3 ≤ f.totalDegree
  · -- In degree at least three take `y - r x` and `x`.
    obtain ⟨r, lt : w (y - r • x) < w x⟩ := h.exists_sub_smul_lt chart many (by simpa) le large
    exact ⟨y - r • x, x, _, chart.sub_smul r, lt, fun _ ↦ ⟨⟨0, 1, by simp⟩, 1, r, by simp⟩⟩
  · -- Otherwise take `x` and `y - x ^ 2`.
    have lt_sq : w x < w (aeval x (X ^ 2 : ℚ[X])) := by simpa using lt_self_pow₀ large one_lt_two
    have lt : w x < w (y - aeval x (X ^ 2 : ℚ[X])) := by
      rwa [w.map_sub_eq_of_lt_right (le.trans_lt lt_sq)]
    exact ⟨x, _, _, chart.shear (X ^ 2), lt, degree.elim⟩

variable (compatible : ∀ {g k}, w g < w k → ∀ᶠ z in 𝒰, |value g z| < |value k z|)
include compatible

omit h chart many in
/-- Let `w` be compatible with the ultrafilter `𝒰` of integer points: `w g < w k` implies
`|g(z)| < |k(z)|` for almost all `z`. Then `w g < w k` implies `g = o(k)` along `𝒰`. -/
theorem isLittleO_value {g k : Poly} (lt : w g < w k) : value g =o[𝒰] value k := by
  -- An integer `n` has value at most one, so `|n g(z)| < |k(z)|` too.
  refine isLittleO_iff_nat_mul_le.2 fun n ↦ ?_
  have le : w (n * g) ≤ w g := by
    grw [map_mul, show w n ≤ 1 from natCast_mem w.integer n, one_mul]
  filter_upwards [compatible (le.trans_lt lt)] with z lt
  have scaled : n * |value g z| ≤ |value k z| := by simpa [value] using lt.le
  simp only [← Rat.norm_cast_real, Real.norm_eq_abs]
  exact mod_cast scaled

omit chart many in
/-- Let `w` have the Jacobian bound for `f` and be compatible with `𝒰`. Then a nonzero polynomial
`g` is nonzero at almost all points, since `w 0 < 1 ≤ w g`. -/
theorem eventually_value_ne_zero (g : Poly) (hg : g ≠ 0) : ∀ᶠ z in 𝒰, value g z ≠ 0 := by
  have pos : w 0 < w g := by simpa using one_pos.trans_le (h.one_le g hg)
  simpa [value] using compatible pos

/-- **Descent on the degree in `v`.** Let `f` take more than `O(N / √(log N))` values in `[-N, N]`,
and let the valuation `w` be at least one on nonzero polynomials and have
`w f * w (Jac (g, h)) ≤ w g * w h` (`HasJacobianBound`). Let `𝒰` be an ultrafilter of integer points
along which `w g < w k` implies `|g(z)| < |k(z)|`. If `u`, `v` are coordinates with `w u < w v`,
then `f` has degree one along a polynomial path through an integer point on which `u = o(v)`, and
`u`, `v` end with the signs that they have along `𝒰`. -/
theorem exists_isLinearPathWithSigns (lt : w u < w v) : ∃ q, IsLinearPathWithSigns f u v 𝒰 q := by
  have generic := h.eventually_value_ne_zero compatible
  -- Induct on the degree `d` in `v`. Each step passes to coordinates `v - c(u)`, `u`.
  induction degree : F.natDegree using Nat.strong_induction_on generalizing u v F with
  | _ d smaller_degree
  obtain linear | two_le := lt_or_ge F.natDegree 2
  · obtain ⟨α, β, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ linear)
    exact exists_isLinearPathWithSigns_of_eq_linear many chart generic
  -- Let `c(u)` be nearest to `v`, in that it minimises `w (v - c(u))`. No polynomial in `u` is
  -- nearer to `t = v - c(u)` than zero, so `|t| ≤ |u|` by the Jacobian bound.
  obtain ⟨c, nearest⟩ := h.exists_nearest_polynomial chart
  set t := v - aeval u c
  let G := taylor c F
  have sheared : IsCoordinateChange f u t G := chart.shear c
  have degree_G : G.natDegree = d := by rw [natDegree_taylor, degree]
  have hG : 2 ≤ G.natDegree := by omega
  have bound := h.comap sheared
  have t_le : w t ≤ w u := by simpa using bound.le_of_two_le (by simpa) hG
  -- A polynomial in `u` that is so near to `v` is not linear, and `|u| > 1`.
  have pow_lt {c : ℚ[X]} (near : w (v - aeval u c) ≤ w u) : w u ^ 1 < w u ^ c.natDegree := by
    rwa [pow_one, ← h.eq_pow_natDegree chart (near.trans_lt lt)]
  have large : 1 < w u :=
    (h.one_le_left chart).lt_of_ne fun one ↦ by simpa [← one] using pow_lt t_le
  -- So it is enough to find a path for the coordinates `v - c(u)`, `u`, with such a `c`.
  suffices ∃ c : ℚ[X], w (v - aeval u c) ≤ w u ∧
      ∃ q, IsLinearPathWithSigns f (v - aeval u c) u 𝒰 q by
    obtain ⟨c, near, q, path⟩ := this
    exact ⟨q, path.of_sub_aeval ((pow_lt_pow_iff_right₀ large).1 (pow_lt near))
      (isLittleO_value compatible (by simpa)) (isLittleO_value compatible (near.trans_lt lt))⟩
  obtain smaller | same := t_le.lt_or_eq
  · -- For `|t| < |u|` the exchange of the variables lowers the degree.
    have swap_lt : (swap G).natDegree < d :=
      degree_G ▸ bound.natDegree_swap_lt (by simpa) (by simpa) hG
    exact ⟨c, t_le, smaller_degree _ swap_lt sheared.swap smaller rfl⟩
  · -- For `|t| = |u|` we have a conic, which is linear in `u` over some `t - r u`.
    have conic : (equivMvPolynomial ℚ G).totalDegree ≤ 2 :=
      h.totalDegree_le_two sheared many nearest same.symm (large.trans_eq same.symm)
    obtain ⟨r, α, β, linear⟩ := exists_eq_linear_of_totalDegree_le_two many sheared conic hG
    refine ⟨c + r • X, ?_⟩
    rw [show v - aeval u (c + r • X) = t - r • u by simp [t, sub_sub]]
    exact ⟨w.map_sub_le t_le (w.map_smul_le_of_one_le h.one_le r u),
      exists_isLinearPathWithSigns_of_eq_linear many linear generic⟩

omit chart in
/-- **The Jacobian bound gives a section.** Let `f` take more than `O(N / √(log N))` values in
`[-N, N]`. Let `𝒰` be an ultrafilter of integer points of the sector `S`. Let the valuation `w`
measure growth along `𝒰`, in that `w g < w k` implies `|g(z)| < |k(z)|`, and let it exceed one at
`x` or `y`. Assume that `w` is at least one on nonzero polynomials, and that
`w f * w (Jac (g, h)) ≤ w g * w h` for all polynomials `g`, `h` (`HasJacobianBound`). If `deg f ≥ 3`
or `S` is the plane, then `f(q(T)) = T` for a polynomial path `q` through infinitely many integer
points of `S` (`IsSection`). -/
theorem exists_isSection (hS : IsPlaneSector S) (degree : 3 ≤ f.totalDegree ∨ S = univ)
    (one_lt : ∃ i, 1 < w (.X i)) (mem : ∀ᶠ z in 𝒰, toReal z ∈ S) : ∃ q, IsSection f S q := by
  obtain ⟨u, v, F, chart, lt, linear⟩ := h.exists_isCoordinateChange_map_lt many one_lt
  obtain ⟨q, path⟩ := h.exists_isLinearPathWithSigns chart many compatible lt
  have ends : ∀ᶠ t in atTop, pathPoint q t ∈ S := by
    obtain degree | rfl := degree
    · exact path.eventually_mem hS (linear degree) (isLittleO_value compatible lt) mem.frequently
    · simp
  exact exists_isSection_of_eventually path.mem_range path.linear ends

end HasJacobianBound

end

/-! ### The main theorem

An ultrafilter `𝒰` on `ℤ²` is a point `x` over `Hyperrat L`, the field of the families of rational
numbers of height `O(L)` modulo `𝒰`; the terms of `x` are the integer points.
-/

open MvPolynomial Hyperrat
open scoped Polynomial

/-- **Few values on a sector.** Let `deg f ≥ 3` or `S` be the plane. If `f` has no section
in the sector `S`, it takes `O(N / √(log N))` values of absolute value at most `N` on `S ∩ ℤ²`. The
rate cannot be improved, as `x² + y²` shows (Landau). The hypothesis on the degree is needed:
Cantor's polynomials take every value in `ℕ` on the quadrant and have no section there. `Packing`
applies the theorem. -/
theorem hasLandauBound_image (hS : IsPlaneSector S) (degree : 3 ≤ f.totalDegree ∨ S = univ)
    (not_isSection : ∀ q, ¬ IsSection f S q) :
    (value f '' (toReal ⁻¹' S)).HasLandauBound := by
  -- Otherwise, along some ultrafilter on `S ∩ ℤ²` the values leave every set with few elements. So
  -- the points leave every finite set. Read them as one integer point `x` over `Hyperrat L`, whose
  -- height is not `o(L)`. The values of `g` then represent `g(x)`.
  by_contra many
  obtain ⟨𝒰, tendsto, mem : ∀ᶠ z in 𝒰, toReal z ∈ S⟩ := exists_tendsto_coLandau many
  have infinite : Tendsto (value f) 𝒰 cofinite := tendsto.mono_right coLandau_le_cofinite
  let p (z : ℤ × ℤ) : Fin 2 → ℚ := ![z.1, z.2]
  have leave : Tendsto p 𝒰 cofinite :=
    infinite.of_tendsto_comp (g := (eval · f)) (comap_cofinite_le _)
  obtain ⟨L, x, coordinates, o, high⟩ : ∃ (L : 𝒰.Scale) (x : Fin 2 → Hyperrat L),
      (∀ l, (p · l) = (x l).1) ∧ ∃ o, x o ∉ smallHeightField L :=
        exists_notMem_smallHeightField leave
  have hx (g : Poly) : value g = (aeval x g).1 := coe_aeval coordinates g
  have integral : ∀ l, x l ∈ integers L :=
    Fin.forall_fin_two.2 ⟨⟨_, coordinates 0⟩, _, coordinates 1⟩
  have near (l) : x l ∈ smallDenominatorRing L := integers_le_smallDenominatorRing (integral l)
  have typical : IsTypical (aeval x f) :=
    { mem := eval₂_mem (fun _ _ ↦ Subalgebra.algebraMap_mem ..) near
      tendsto_coLandau := tendsto.congr' (term_eq (hx f)) }
  -- As `f(x)` is typical, `x` lies on a section or the growth rate at `x` has the Jacobian bound.
  let w : Valuation Poly _ := growthRate.comap (aeval x).toRingHom
  have dichotomy : (∃ q : Fin 2 → ℚ[X], f.aeval q = .X ∧ ∀ i, (q i).aeval (aeval x f) = x i) ∨
      HasJacobianBound pderiv w f := typical.exists_section_or_hasJacobianBound near high
  obtain ⟨q, linear, on_section⟩ | bound := dichotomy
  · -- If `x = q(f(x))`, then `z = q(f(z))` for almost all points `z`, at infinitely many times.
    have on_graph (i) : ∀ᶠ z in 𝒰, p z i = value ((q i).aeval f) z :=
      (eq_iff (coordinates i) (hx _)).1 (by rw [← Polynomial.aeval_algHom_apply, on_section])
    have on_path : ∀ᶠ z in 𝒰, pathPoint q (value f z) ∈ S ∩ range toReal := by
      filter_upwards [eventually_all.2 on_graph, mem] with z on mem
      have eq : toReal z = pathPoint q (value f z) :=
        toReal_eq_pathPoint_iff.2 (funext fun i ↦ (on i).trans (value_aeval ..))
      exact ⟨by rwa [← eq], z, eq⟩
    exact not_isSection q ⟨linear, infinite.frequently on_path.frequently⟩
  -- Otherwise descend. The valuation `w g = growthRate (g(x))` compares the values of polynomials.
  have compatible {g k : Poly} (lt : w g < w k) : ∀ᶠ z in 𝒰, |value g z| < |value k z| :=
    by_contra fun fails ↦ lt.not_ge <|
      growthRate_mono (hx k) (hx g) ((𝒰.eventually_not.2 fails).mono fun _ ↦ le_of_not_gt)
  -- A number with a small denominator that is not low has growth rate above one.
  have large : 1 < growthRate (x o) := lt_of_not_ge fun le ↦ high ⟨near o, le⟩
  replace many : ¬ (range (value f)).HasLandauBound := mt (·.mono (image_subset_range ..)) many
  obtain ⟨q, isSection⟩ : ∃ q, IsSection f S q :=
    bound.exists_isSection many compatible hS degree ⟨o, by simpa [w] using large⟩ mem
  exact not_isSection q isSection

end BinaryValues
