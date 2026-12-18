import New.Corollaries.IntegerValues.Packing

/-!
# The Fueter–Pólya theorem and conjecture

A packing polynomial (`IsPackingPolynomial`) maps the integer points of a plane sector bijectively
onto `ℕ`. It has degree two (`IsPackingPolynomial.totalDegree_eq_two`, in `Packing`). This file
adds the known results on quadratic packing polynomials of the sector `0 ≤ y`, `β y ≤ x`
(`slopeSector β`), which so hold in every degree: `β` is rational
(`IsPackingPolynomial.not_irrational`), and a bijection `ℕ² → ℕ` is one of Cantor's two polynomials,
`((x + y)² + 3 x + y) / 2` and its mirror image (`fueter_polya_conjecture`).

A conic with a centre takes a value twice, so `f = c (x + r y)² + linear` with `c`, `r` rational.
Counting the points of the triangle `x + r y ≤ t` gives `2 c (β + r) = 1`, so `β` is rational; so
far the argument is Gjaldbæk's. For `β = 0` integrality forces `c = 1 / 2`, `r = 1`, and the values
`0`, `1`, `2` fix the linear part. The sources speak of `0 ≤ y ≤ α x` with `α > 0`; here `β = 1 / α`
may be any real number. `Theorems.fueter_polya_conjecture` and
`Theorems.not_irrational_of_bijOn_sector` use the results.

Reference: Fueter, Pólya, Rationale Abzählung der Gitterpunkte, 1923; Gjaldbæk, Non-injectivity of
nonzero discriminant polynomials and applications to packing polynomials, 2021, Thms 2, 5, Cor. 6.
-/

open MvPolynomial Filter Set Topology

namespace BinaryValues

/-- The closed sector `0 ≤ y`, `β y ≤ x` between the rays through `(1, 0)` and `(β, 1)`. For `β = 0`
it is the first quadrant. -/
def slopeSector (β : ℝ) : Set (ℝ × ℝ) := {z | 0 ≤ z.2 ∧ β * z.2 ≤ z.1}

variable {F : MvPolynomial (Fin 2) ℝ} {f : Poly} {S : Set (ℝ × ℝ)} {β : ℝ}

open Real in
theorem isPlaneSector_slopeSector (β : ℝ) : IsPlaneSector (slopeSector β) := by
  -- The sides have the angles `0` and `π / 2 - arctan β`. Compare the two half-planes.
  have pos : 0 < π / 2 - arctan β := sub_pos.2 (arctan_lt_pi_div_two β)
  have sin_eq : sin (arctan β) = β * cos (arctan β) := by rw [sin_arctan, cos_arctan, mul_one_div]
  refine ⟨0, _, pos, ?_⟩
  rw [sector_eq_inter pos (by linarith [neg_pi_div_two_lt_arctan β])]
  ext z
  simp [slopeSector, sin_pi_div_two_sub, cos_pi_div_two_sub, sin_eq, mul_comm β, mul_assoc,
    cos_arctan_pos]

/-- Let `β ≥ 0`. A real polynomial that maps the points of `ℕ²` with `β y ≤ x` bijectively onto `ℕ`
is a packing polynomial of the sector. -/
theorem isPackingPolynomial_slopeSector (hβ : 0 ≤ β)
    (bij : BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), z.2] F) {z | β * z.2 ≤ z.1}
      (range (Nat.cast : ℕ → ℝ))) :
    IsPackingPolynomial F (slopeSector β) := by
  refine ⟨isPlaneSector_slopeSector β, ?_⟩
  have image_eq : Prod.map Nat.cast Nat.cast '' {z : ℕ × ℕ | β * z.2 ≤ z.1} =
      toReal ⁻¹' slopeSector β := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨m, n⟩, le, ⟨⟩⟩
      simpa [toReal, slopeSector] using le
    · rintro ⟨hv, le⟩
      lift u to ℕ using Int.cast_nonneg_iff.mp ((mul_nonneg hβ hv).trans le)
      lift v to ℕ using Int.cast_nonneg_iff.mp hv
      exact ⟨(u, v), by simpa [toReal] using le, rfl⟩
  rwa [← image_eq, ← bijOn_comp_iff (Nat.cast_injective.prodMap Nat.cast_injective).injOn]

/-! ### Injective conics

The polynomial `conic a b c d e g` is `a x² + b x y + c y² + d x + e y + g`.
-/

/-- A rational linear form in two variables vanishes at a nonzero integer point. -/
theorem exists_ne_zero_mul_add_mul_eq_zero (r s : ℚ) :
    ∃ W : ℤ × ℤ, W ≠ 0 ∧ r * W.1 + s * W.2 = 0 := by
  -- Two rational numbers are linearly dependent over `ℤ`.
  have dependent : ¬ LinearIndependent ℤ ![r, s] := fun independent ↦ by
    simpa using ((LinearIndependent.iff_fractionRing ℤ ℚ).1 independent).fintype_card_le_finrank
  simpa [LinearIndependent.pair_iff, mul_comm, and_comm] using dependent

/-- **Gjaldbæk's theorem** (2021, Theorem 2). If a rational polynomial of degree at most two is
injective on the integer points of a sector, its quadratic part has discriminant zero.
The source has integer-valued polynomials and convex cones with any vertex. -/
theorem discrim_eq_zero_of_injOn {a b c d e g : ℚ} (hS : IsPlaneSector S)
    (inj : InjOn (value (conic a b c d e g)) (toReal ⁻¹' S)) : b ^ 2 - 4 * a * c = 0 := by
  -- Otherwise the conic has a centre `z₀`. It takes equal values at `z + W` and `z - W` when
  -- `B(z - z₀, W) = 0`, for the bilinear form `B` of its quadratic part.
  by_contra disc_ne
  obtain ⟨x₀, y₀, hd, he⟩ : ∃ x₀ y₀, 2 * a * x₀ + b * y₀ + d = 0 ∧ b * x₀ + 2 * c * y₀ + e = 0 :=
    ⟨(2 * c * d - b * e) / (b ^ 2 - 4 * a * c), (2 * a * e - b * d) / (b ^ 2 - 4 * a * c),
      by grind, by grind⟩
  -- Seen from the centre, some integer point `m` lies in an interior direction `A = D (m - z₀)`.
  -- The points `z = k A + m` lie on the same ray, and deep in the sector.
  obtain ⟨u, v, D, hu, D_pos, hv⟩ : ∃ u v D : ℤ, u = D * x₀ ∧ 0 < D ∧ v = D * y₀ := by
    simpa [eq_comm, mul_comm] using IsLocalization.surj₂ (Submonoid.pos ℤ) ℚ x₀ y₀
  obtain ⟨m, hA⟩ : ∃ m, toReal (D • m - (u, v)) ∈ interior S := by
    obtain ⟨w, -, hw⟩ := exists_smul_mem_interior hS D_pos
    obtain ⟨n, mem⟩ := (eventually_nsmul_add_mem hS hw (-(u, v))).exists
    exact ⟨n • w, by rwa [smul_comm, sub_eq_add_neg]⟩
  set A := D • m - (u, v)
  obtain ⟨W, W_ne, conjugate⟩ := exists_ne_zero_mul_add_mul_eq_zero
    (2 * a * (m.1 - x₀) + b * (m.2 - y₀)) (b * (m.1 - x₀) + 2 * c * (m.2 - y₀))
  obtain ⟨k, add_mem, sub_mem⟩ :=
    ((eventually_nsmul_add_mem hS hA (m + W)).and (eventually_nsmul_add_mem hS hA (m - W))).exists
  have same_value : value (conic a b c d e g) (k • A + (m + W)) =
      value (conic a b c d e g) (k • A + (m - W)) := by
    -- The difference is twice the derivative at `z` along `W`, a multiple of the one at `m`.
    simp [value, conic, A, hu, hv]
    linear_combination 2 * (k * D + 1) * conjugate + 2 * W.1 * hd + 2 * W.2 * he
  have same_point : k • A + (m + W) = k • A + (m - W) :=
    inj (interior_subset add_mem : _ ∈ S) (interior_subset sub_mem : _ ∈ S) same_value
  exact W_ne (by simpa [sub_eq_add_neg, self_eq_neg] using same_point)

namespace IsPackingPolynomial

/-- The quadratic part of a packing polynomial is positive at the nonzero integer points of the
sector. -/
theorem quadraticPart_pos {a b c d e g : ℚ} (h : IsPackingPolynomial (conic a b c d e g) S)
    {A : ℤ × ℤ} (A_ne : A ≠ 0) (mem : toReal A ∈ S) :
    0 < a * A.1 ^ 2 + b * A.1 * A.2 + c * A.2 ^ 2 := by
  -- It is the coefficient of `T²` in `f(T A)`, which has degree two and takes no negative values.
  refine lt_of_le_of_ne ?_ fun vanish ↦ ?_
  · rify
    refine le_of_eventually_mul_sq_le (d * A.1 + e * A.2) g (.of_forall fun n ↦ ?_)
    have nonneg := h.value_nonneg (z := n • A)
      (by simpa [toReal] using h.isPlaneSector.smul_mem mem n.cast_nonneg)
    simp [value, conic] at nonneg
    rify at nonneg
    linear_combination nonneg
  · have linear : onLine (0 : Fin 2 → ℚ) ![(A.1 : ℚ), A.2] (conic a b c d e g) =
        .C (d * A.1 + e * A.2) * .X + .C g := by
      refine Polynomial.funext fun t ↦ ?_
      simp [conic]
      linear_combination -t ^ 2 * vanish
    have two_le := h.two_le_natDegree_onLine A_ne mem
    grw [linear, Polynomial.natDegree_linear_le] at two_le
    omega

/-! ### The area of a triangle -/

/-- Let `f` be a packing polynomial of `S` with `f = c ℓ² + O(ℓ + 1)`, `c > 0`, for a function
`ℓ ≥ 0` on the integer points of `S`. Then `ℓ ≤ t` has `c t² + O(t + 1)` solutions. -/
theorem abs_ncard_sublevel_sub_le (h : IsPackingPolynomial f S) {ℓ : ℤ × ℤ → ℝ} {c K t : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (approx : ∀ z ∈ toReal ⁻¹' S, 0 ≤ ℓ z ∧ |value f z - c * ℓ z ^ 2| < K * (ℓ z + 1)) :
    |{z ∈ toReal ⁻¹' S | ℓ z ≤ t}.ncard - c * t ^ 2| ≤ K * (t + 1) + 1 := by
  -- The solutions lie between the two sets `f < c t² ∓ K (t + 1)`, whose sizes are known.
  set Z := toReal ⁻¹' S
  have upper : {z ∈ Z | ℓ z ≤ t} ⊆ {z ∈ Z | value f z < c * t ^ 2 + K * (t + 1)} := by
    refine fun z ⟨hz, le⟩ ↦ ⟨hz, ?_⟩
    obtain ⟨nonneg, near⟩ := approx z hz
    grw [← le]
    linarith [lt_of_abs_lt near]
  have lower : {z ∈ Z | value f z < c * t ^ 2 - K * (t + 1)} ⊆ {z ∈ Z | ℓ z ≤ t} := by
    refine fun z ⟨hz, lt⟩ ↦ ⟨hz, le_of_not_gt fun gt ↦ ?_⟩
    -- The bound `c t² - K (t + 1)` is positive, so it increases from `t` on.
    have nonneg : (0 : ℝ) ≤ value f z := mod_cast h.value_nonneg hz
    have large : K < c * t := by nlinarith
    have increase : c * t ^ 2 - K * (t + 1) < c * ℓ z ^ 2 - K * (ℓ z + 1) := by
      nlinarith [mul_pos hc (ht.trans_lt gt)]
    linarith [neg_lt_of_abs_lt (approx z hz).2]
  obtain ⟨finite, card_upper⟩ := h.ncard_lt (c * t ^ 2 + K * (t + 1))
  obtain ⟨-, card_lower⟩ := h.ncard_lt (c * t ^ 2 - K * (t + 1))
  have card_lt : {z ∈ Z | ℓ z ≤ t}.ncard < c * t ^ 2 + K * (t + 1) + 1 := by
    grw [ncard_le_ncard upper finite, card_upper, Nat.ceil_lt_add_one (by positivity)]
  have le_card : c * t ^ 2 - K * (t + 1) ≤ {z ∈ Z | ℓ z ≤ t}.ncard := by
    grw [← ncard_le_ncard lower (finite.subset upper), card_lower, ← Nat.le_ceil]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If `c (x + r y)² + linear` is a packing polynomial of the sector, with `c > 0` and `β + r > 0`,
then `c` is the area `1 / (2 (β + r))` of the part `x + r y ≤ 1` of the sector (Gjaldbæk 2021,
Theorem 5). -/
theorem two_mul_coeff_mul_eq_one {c r d e g : ℚ}
    (h : IsPackingPolynomial (conic c (2 * c * r) (c * r ^ 2) d e g) (slopeSector β)) (hc : 0 < c)
    (pos : 0 < β + r) : 2 * c * (β + r) = 1 := by
  -- Count the integer points of the triangle `ℓ = x + r y ≤ γ n` of the sector in two ways. The
  -- linear part of `f` is `d ℓ + e' y + g`.
  set f := conic c (2 * c * r) (c * r ^ 2) d e g
  set γ := β + r with hγ
  let ℓ (z : ℤ × ℤ) : ℝ := z.1 + r * z.2
  let e' : ℝ := e - d * r
  let K : ℝ := |(d : ℝ)| + |e'| / γ + |(g : ℝ)| + 1
  have approx (z) (mem : z ∈ toReal ⁻¹' slopeSector β) :
      0 ≤ ℓ z ∧ |value f z - c * ℓ z ^ 2| < K * (ℓ z + 1) := by
    obtain ⟨y_nonneg : 0 ≤ (z.2 : ℝ), le : β * z.2 ≤ z.1⟩ := mem
    have y_le : z.2 ≤ ℓ z / γ := (le_div_iff₀ pos).2 (by grind)
    have nonneg : 0 ≤ ℓ z := by nlinarith
    refine ⟨nonneg, ?_⟩
    calc |value f z - c * ℓ z ^ 2| = |d * ℓ z + e' * z.2 + g| := by
          simp [f, value, conic, ℓ, e']
          ring_nf
      _ ≤ |(d : ℝ)| * ℓ z + |e'| * (ℓ z / γ) + |(g : ℝ)| := by
        grw [abs_add_three, abs_mul, abs_mul, abs_of_nonneg nonneg, abs_of_nonneg y_nonneg, y_le]
      _ < K * (ℓ z + 1) := by
        linear_combination (by positivity : 0 < |(d : ℝ)| + |e'| / γ + (|(g : ℝ)| + 1) * ℓ z + 1)
  have same_count : |c * γ ^ 2 - γ / 2| ≤ 0 := by
    refine le_of_eventually_mul_sq_le (K * γ + γ + 1) (K + 2) (.of_forall fun n ↦ ?_)
    let T := {z ∈ toReal ⁻¹' slopeSector β | ℓ z ≤ γ * n}
    have by_values : |T.ncard - c * (γ * n) ^ 2| ≤ K * (γ * n + 1) + 1 :=
      h.abs_ncard_sublevel_sub_le (mod_cast hc) (by positivity) (by positivity) approx
    have by_rows : |T.ncard - γ / 2 * n * (n + 1)| ≤ n + 1 := by
      simpa [T, slopeSector, toReal] using Int.abs_ncard_triangle_sub_le pos n
    rw [← abs_sq (n : ℝ), ← abs_mul, abs_le]
    rw [abs_le] at by_values by_rows
    constructor <;> linarith [show 0 ≤ γ * n by positivity]
  -- Divide `c γ² = γ / 2` by `γ`.
  grind [abs_nonpos_iff]

/-- A real packing polynomial of the sector `0 ≤ y`, `β y ≤ x` is `c (x + r y)² + d x + e y + g`
with rational coefficients, `c > 0` and `2 c (β + r) = 1`. -/
theorem exists_eq_sq_add_linear (hF : IsPackingPolynomial F (slopeSector β)) :
    ∃ c r d e g : ℚ, 0 < c ∧ 2 * c * (β + r) = 1 ∧
      F = map (algebraMap ℚ ℝ) (conic c (2 * c * r) (c * r ^ 2) d e g) := by
  -- The quadratic part is a square, positive at `(1, 0)`; its zero `(-r, 1)` is outside the sector.
  obtain ⟨f, rfl, h⟩ := hF.exists_map_eq
  obtain ⟨c, b, c', d, e, g, rfl⟩ := exists_eq_conic h.totalDegree_eq_two.le
  have disc_eq : b ^ 2 - 4 * c * c' = 0 := discrim_eq_zero_of_injOn h.isPlaneSector h.bijOn.injOn
  have hc : 0 < c := by
    simpa using h.quadraticPart_pos (A := (1, 0)) (by simp) (by simp [slopeSector, toReal])
  obtain ⟨r, rfl, rfl⟩ : ∃ r, b = 2 * c * r ∧ c' = c * r ^ 2 := ⟨b / (2 * c), by grind, by grind⟩
  have pos : 0 < β + r := by
    -- Otherwise the sector contains an integer multiple of `(-r, 1)`, where `c (x + r y)²` is zero.
    by_contra! nonpos
    have num_eq : (r.num : ℚ) = r.den * r := r.den_mul_eq_num.symm
    have mem : toReal (-r.num, r.den) ∈ slopeSector β := by
      rify at num_eq
      simpa [slopeSector, toReal] using (by nlinarith : β * r.den ≤ -r.num)
    refine (h.quadraticPart_pos (by simp) mem).ne' ?_
    push_cast [num_eq]
    ring
  exact ⟨c, r, d, e, g, hc, h.two_mul_coeff_mul_eq_one hc pos, rfl⟩

/-- **Rational slope** (Gjaldbæk 2021, Corollary 6, for degree two). If the sector `0 ≤ y`,
`β y ≤ x` has a real packing polynomial, `β` is rational. -/
theorem not_irrational (h : IsPackingPolynomial F (slopeSector β)) : ¬ Irrational β := by
  obtain ⟨c, r, -, -, -, -, area, -⟩ := h.exists_eq_sq_add_linear
  exact not_not.2 ⟨(2 * c)⁻¹ - r, by push_cast; grind⟩

end IsPackingPolynomial

/-! ### The quadrant

Here `e` is the bijection `ℕ² → ℕ` that the polynomial gives.
-/

variable (e : ℕ × ℕ ≃ ℕ)

/-- A real polynomial that gives a bijection `ℕ² → ℕ` is the triangular number
`(x + y) (x + y - 1) / 2` plus a polynomial of degree at most one with integer coefficients. -/
theorem exists_eq_triangular_add_linear (he : ∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] F = e (x, y)) :
    ∃ a b g : ℤ, 2 * F =
      (X 0 + X 1) ^ 2 - (X 0 + X 1) + 2 * (C (a : ℝ) * X 0 + C (b : ℝ) * X 1 + C (g : ℝ)) := by
  have bij : BijOn (fun z : ℕ × ℕ ↦ (e z : ℝ)) univ (range (Nat.cast : ℕ → ℝ)) := by
    rw [← image_univ]
    exact Nat.cast_injective.injOn.bijOn_image.comp e.bijective.bijOn_univ
  have h := isPackingPolynomial_slopeSector (F := F) le_rfl (by simpa [he])
  obtain ⟨c, r, d, d', g, hc, area, rfl⟩ := h.exists_eq_sq_add_linear
  -- The second differences `2 c` and `2 c r²` are integers, and by the area their product is `1`.
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : ℤ, (a : ℝ) = 2 * c ∧ (b : ℝ) = 2 * c * r ^ 2 := by
    refine ⟨e (2, 0) - 2 * e (1, 0) + e (0, 0), e (0, 2) - 2 * e (0, 1) + e (0, 0), ?_, ?_⟩ <;>
      simp [← he, conic] <;> ring
  have mul_eq : a * b = 1 := by
    -- The product is `(2 c r)²`.
    rify [ha, hb]
    grind
  obtain rfl : a = 1 := Int.eq_one_of_mul_eq_one_right (by rify [ha]; positivity) mul_eq
  obtain ⟨c_eq, r_eq⟩ : (c : ℝ) = 1 / 2 ∧ (r : ℝ) = 1 := by grind
  -- The linear part is read off at three points.
  refine ⟨e (1, 0) - e (0, 0), e (0, 1) - e (0, 0), e (0, 0), MvPolynomial.funext fun z ↦ ?_⟩
  simp [← he, conic, c_eq, r_eq]
  ring

/-- If `(x + y) (x + y - 1) / 2 + a x + b y + g` is a bijection `ℕ² → ℕ`, then `g = 0`, and `a`, `b`
are `2`, `1` in some order. -/
theorem coeff_eq_of_triangular_add_linear {a b g : ℤ}
    (formula : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) = (x + y) ^ 2 - (x + y) + 2 * (a * x + b * y + g)) :
    g = 0 ∧ (a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2) := by
  -- Along the axes the values go up by `n + a` and `n + b`. No step is zero, so `a, b > 0`.
  have steps (n : ℕ) : n + a ≠ 0 ∧ n + b ≠ 0 := by
    have distinct :
        2 * (e (n + 1, 0) : ℤ) ≠ 2 * e (n, 0) ∧ 2 * (e (0, n + 1) : ℤ) ≠ 2 * e (0, n) := by simp
    simp only [formula] at distinct
    lia
  obtain ⟨a_pos, b_pos⟩ : 0 < a ∧ 0 < b := by
    have at_a := steps (-a).toNat
    have at_b := steps (-b).toNat
    omega
  -- So the values for `x + y ≥ 2` are at least `g + 3`, and `0`, `1`, `2` are among the other
  -- three.
  have origin : e (0, 0) = g := by simpa using formula 0 0
  have values (n : ℕ) : n = g ∨ n = g + a ∨ n = g + b ∨ g + 3 ≤ n := by
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective n
    have eq := formula x y
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | large :
      x = 0 ∧ y = 0 ∨ x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1 ∨ (2 : ℤ) ≤ x + y := by omega
    · exact .inl origin
    · lia
    · lia
    · exact .inr (.inr (.inr (by nlinarith)))
  have at_zero := values 0
  have at_one := values 1
  have at_two := values 2
  omega

/-- **The Fueter–Pólya conjecture**, a theorem of theirs (1923) in degree two. A real polynomial of
any degree that gives a bijection `ℕ² → ℕ` is one of Cantor's two, `((x + y)² + 3 x + y) / 2` and
`((x + y)² + x + 3 y) / 2`. -/
theorem fueter_polya_conjecture (he : ∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] F = e (x, y)) :
    2 * F = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * F = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1 := by
  obtain ⟨a, b, g, hF⟩ := exists_eq_triangular_add_linear e he
  have formula (x y : ℕ) :
      2 * (e (x, y) : ℤ) = (x + y) ^ 2 - (x + y) + 2 * (a * x + b * y + g) := by
    rify
    simpa [he] using congr(eval ![(x : ℝ), y] $hF)
  obtain ⟨rfl, coeffs⟩ := coeff_eq_of_triangular_add_linear e formula
  refine coeffs.imp ?_ ?_ <;> rintro ⟨rfl, rfl⟩ <;> simp [hF, map_ofNat] <;> ring

end BinaryValues
