import Lib.GeometryOfNumbers.Transference
import Lib.PowerSeries.Exponential

/-!
# Kronecker's approximation theorem with explicit bounds

This file studies how closely the multiples `k θ` of a real vector approach a given vector `η`
modulo integers. Through `𝐞 x = exp (2 π i x)` this is a question on the powers `z ^ k` of a point
of a torus, and integer linear forms become monomials (`prod_fourierChar_zpow`). A *relation* of `z`
is an integer vector `c` with `∏ zᵢ ^ cᵢ = 1`.

If every short vector that is nearly a relation of `z` is one, then each interval of an explicit
length contains a `k` with `z ^ k` near `1` (`Circle.exists_norm_zpow_sub_one_le`). This is
transference for the lattice of the points `(k θ + a, k)`, where a further coordinate records the
time `k`. The limits of the powers of `z` are the points that satisfy the relations of `z`
(`Circle.mem_closure_range_pow_iff`). In one variable, if `θ` is within
`1 / q ^ 2` of a reduced fraction with denominator `q`, the first `q` multiples of `θ` come within
`1 / q` of every point (`exists_abs_add_mul_sub_le_one_div`; on the circle,
`Circle.exists_norm_pow_sub_one_le`). Last, the infimum of a real sequence `∑ aᵢ zᵢ ^ m` is a
critical value on the closure of the orbit (`Circle.sum_mul_eq_zero_of_isMinOn`). The results are
used in `Lib.Recurrence.Orbit`, `Lib.Recurrence.StableClass` and `Lib.Lie.TorusNorm.Rotation`.

Reference: Cassels, An Introduction to Diophantine Approximation, 1957, ch. III, Thm IV (Kronecker),
ch. V, Thm XVII (Khintchine).
-/

open Finset FourierTransform
open Fintype (card)

/-- The integers among the real numbers. -/
local notation "𝐙" => AddSubgroup.zmultiples (1 : ℝ)

namespace Real

variable {ι : Type} [Fintype ι]

/-! ### The map `𝐞 x = exp (2 π i x)` -/

theorem fourierChar_surjective : Function.Surjective 𝐞 :=
  Circle.exp_surjective.comp (mul_left_surjective₀ two_pi_pos.ne')

theorem fourierChar_eq_one {x : ℝ} : (𝐞 x : ℂ) = 1 ↔ x ∈ 𝐙 := by
  rw [Circle.coe_eq_one]
  simp [fourierChar_apply', Circle.exp_eq_one, mul_comm _ x, eq_comm (a := x),
    AddSubgroup.mem_zmultiples_iff]

theorem coe_fourierChar_pow (θ : ℝ) (m : ℕ) : (𝐞 θ : ℂ) ^ m = 𝐞 (m * θ) := by
  simp [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

theorem prod_fourierChar_zpow (θ : ι → ℝ) (c : ι → ℤ) :
    ∏ i, (𝐞 (θ i) : ℂ) ^ c i = 𝐞 (∑ i, c i * θ i) := by
  simp [fourierChar_apply, ← Complex.exp_int_mul, ← Complex.exp_sum, mul_sum, sum_mul, mul_assoc,
    mul_left_comm]

/-- A chord of the unit circle is at most as long as any arc between its ends. -/
theorem norm_fourierChar_sub_one_le (x : ℝ) (n : ℤ) : ‖(𝐞 x : ℂ) - 1‖ ≤ 2 * π * |x - n| :=
  calc _ = ‖(𝐞 (x - n) : ℂ) - 1‖ := by
        simp [AddChar.map_sub_eq_div, fourierChar_eq_one.2 ⟨n, zsmul_one n⟩]
    _ ≤ _ := by
        grw [fourierChar_apply, mul_comm, norm_exp_I_mul_ofReal_sub_one_le, norm_eq_abs, abs_mul,
          abs_of_pos two_pi_pos]

/-! ### One rotation -/

/-- **Rotations of the circle** (Chebyshev). Let `r = p / q` be a reduced fraction with
`|q θ - p| ≤ 1 / q`. Then for each `u` there is `m < q` with `u + m θ` within `1 / q` of an
integer. -/
theorem exists_abs_add_mul_sub_le_one_div {θ : ℝ} {r : ℚ} (close : |r.den * θ - r.num| ≤ 1 / r.den)
    (u : ℝ) : ∃ m < r.den, ∃ n : ℤ, |u + m * θ - n| ≤ 1 / r.den := by
  -- Move `q u` by half the largest error `q ε` to `v`. Let `k` be the integer nearest to `v`, and
  -- choose `m < q` such that `p m + k` is a multiple `q n` of `q`.
  set q := r.den
  have : NeZero q := ⟨r.den_ne_zero⟩
  set ε := q * θ - r.num with hε
  let v := q * u + q / 2 * ε
  let k := round v
  obtain ⟨a, ha⟩ : (r.num : ZMod q) ∣ -k :=
    ((ZMod.isUnit_intCast_iff_isCoprime ..).2 r.isCoprime_num_den.symm).dvd
  let m := a.val
  obtain ⟨n, hn⟩ : (q : ℤ) ∣ r.num * m + k :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simp [m, ← ha])
  have pos : (0 : ℝ) < q := mod_cast r.pos
  have eq : u + m * θ - n = (v - k + (m - q / 2) * ε) / q := by
    rify at hn
    rw [eq_div_iff pos.ne']
    linear_combination hn - m * hε
  have middle : |(m : ℝ) - q / 2| ≤ q / 2 :=
    abs_sub_le_iff.2 ⟨by simpa [-ZMod.natCast_val] using a.val_le, by simp⟩
  refine ⟨m, a.val_lt, n, ?_⟩
  calc _ ≤ ((1 / 2 + q / 2 * (1 / q)) / q : ℝ) := by
        grw [eq, abs_div, abs_of_pos pos, abs_add_le, abs_sub_round, abs_mul, middle, close]
    _ = 1 / q := by field

end Real

/-! ### Powers of a point of a torus -/

namespace Circle

open Real
variable {ι : Type} [Fintype ι] {z y : ι → Circle}

/-- **Returns to the origin have bounded gaps**, for a point `z` of an `n`-dimensional torus. Let
each integer vector `l` with entries at most `R` in absolute value and `∏ zᵢ ^ lᵢ` within `2 π / X`
of `1` be a relation of `z`. Then within `(n + 1) ^ 3 X` of each integer `t` there is a `k` for
which each `zᵢ ^ k` is within `2 π (n + 1) ^ 3 / R` of `1`. -/
theorem exists_norm_zpow_sub_one_le {R X : ℕ} (hR : 0 < R) (hX : 0 < X)
    (gap : ∀ l : ι → ℤ, (∀ i, (l i).natAbs ≤ R) →
      ‖∏ i, (z i : ℂ) ^ l i - 1‖ ≤ 2 * π / X → ∏ i, (z i : ℂ) ^ l i = 1) (t : ℤ) :
    ∃ k : ℤ, |t - k| ≤ (card ι + 1) ^ 3 * X ∧
      ∀ i, ‖(z i : ℂ) ^ k - 1‖ ≤ 2 * π * ((card ι + 1) ^ 3 / R) := by
  -- Let `z = 𝐞 θ`. Record the time `k` in a further coordinate, in units of `R X`. The points
  -- `f (k, a) = k θ + a` at time `k`, for integers `k` and `aᵢ`, form a lattice.
  classical
  obtain ⟨θ, rfl⟩ := fourierChar_surjective.comp_left z
  simp only [Function.comp_apply, prod_fourierChar_zpow, fourierChar_eq_one] at gap ⊢
  let point (k : ℝ) (x : ι → ℝ) : Option ι → ℝ := (·.elim (k / (R * X)) x)
  let f : ℤ × (ι → ℤ) →+ (Option ι → ℝ) :=
    .mk' (fun (k, a) ↦ point k fun i ↦ k * θ i + a i) fun _ _ ↦ by
      ext (_ | i) <;> simp [point, add_div, add_mul, add_add_add_comm]
  have dot_eq (c k x) :
      c ⬝ᵥ point k x = k * (c none / (R * X)) + ∑ i, c (some i) * x i := by
    simp [point, dotProduct, field]
  -- A short dual vector is an integer vector `l` that is nearly a relation of `z`, so it is one.
  -- Hence it has an integer product with the origin at time `t`.
  have dual (c : Option ι → ℝ) (le : ∀ o, |c o| ≤ R) (integer : ∀ z ∈ f.range, c ⬝ᵥ z ∈ 𝐙) :
      c ⬝ᵥ point t 0 ∈ 𝐙 := by
    simp only [AddSubgroup.mem_zmultiples_iff, zsmul_one] at integer
    -- Test `c` on the generators `f (0, eᵢ)` and `f (1, 0)`.
    have coordinate (i) : ∃ n : ℤ, n = c (some i) := by
      simpa [f, dot_eq, Pi.single_apply] using integer _ ⟨(0, Pi.single i 1), rfl⟩
    choose l space using coordinate
    obtain ⟨n, time⟩ : ∃ n : ℤ, c none / (R * X) = n - ∑ i, l i * θ i := by
      simpa [f, dot_eq, space, eq_sub_iff_add_eq, eq_comm] using integer _ ⟨(1, 0), rfl⟩
    have near : |∑ i, l i * θ i - n| ≤ 1 / X := by
      grw [abs_sub_comm, ← time, abs_div, le]
      simp [field]
    obtain ⟨p, hp⟩ : ∑ i, l i * θ i ∈ 𝐙 := gap l (fun i ↦ by rify [space, le])
      (by grw [norm_fourierChar_sub_one_le _ n, near, mul_one_div])
    exact ⟨t * (n - p), by simp [dot_eq, time, ← hp]⟩
  -- By transference this point is near a point of the lattice.
  obtain ⟨_, ⟨⟨k, a⟩, rfl⟩, near⟩ := f.range.exists_pi_norm_sub_le (by positivity) dual
  have close (o) : ‖(f (k, a) - point t 0) o‖ ≤ (card ι + 1) ^ 3 / R := by
    grw [norm_le_pi_norm, norm_sub_rev, near]
    simp
  -- The last coordinate of the difference is `(k - t) / (R X)`, the others are `k θᵢ + aᵢ`.
  refine ⟨k, ?_, fun i ↦ ?_⟩
  · simpa [f, point, ← sub_div, abs_div, field, ← Int.cast_le (R := ℝ), mul_comm, abs_sub_comm]
      using close none
  · grw [← close (some i), ← Circle.coe_zpow, ← AddChar.map_zsmul_eq_zpow,
      norm_fourierChar_sub_one_le _ (-a i)]
    simp [f, point]

/-- **Rotations of the circle** (Dirichlet, Chebyshev). For each `M > 0` there is `q` with
`1 ≤ q ≤ M` such that `l ^ q` is within `2 π / M` of `1`, and one of the powers `l ^ m`, `m < q`,
turns any given point of the circle to within `2 π / q` of `1`. -/
theorem exists_norm_pow_sub_one_le (l : Circle) {M : ℕ} (hM : 0 < M) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ ‖(l : ℂ) ^ q - 1‖ ≤ 2 * π / M ∧
      ∀ ξ : Circle, ∃ m < q, ‖(ξ : ℂ) * l ^ m - 1‖ ≤ 2 * π / q := by
  -- Let `l = 𝐞 θ`. By Dirichlet's theorem `θ` is very near a fraction `r`. Take its denominator.
  obtain ⟨θ, rfl⟩ := fourierChar_surjective l
  obtain ⟨r, near, q_le⟩ := exists_rat_abs_sub_le_and_den_le θ hM
  have small : |r.den * θ - r.num| ≤ 1 / M := by
    have numerator : (r.num : ℝ) = r.den * r := mod_cast r.den_mul_eq_num.symm
    grw [numerator, ← mul_sub, abs_mul, near]
    simp [field]
  refine ⟨r.den, r.pos, q_le, ?_, fun ξ ↦ ?_⟩
  · grw [coe_fourierChar_pow, norm_fourierChar_sub_one_le _ r.num, small, mul_one_div]
  -- Let `ξ = 𝐞 u`, and let `u + m θ` be within `1 / q` of an integer.
  obtain ⟨u, rfl⟩ := fourierChar_surjective ξ
  obtain ⟨m, m_lt, n, close⟩ :=
    exists_abs_add_mul_sub_le_one_div (small.trans (by gcongr)) u
  refine ⟨m, m_lt, ?_⟩
  grw [coe_fourierChar_pow, ← coe_mul, ← AddChar.map_add_eq_mul, norm_fourierChar_sub_one_le _ n,
    close, mul_one_div]

/-- **Kronecker's theorem.** The limits of the powers `z ^ m`, `m : ℕ`, are the points that satisfy
every relation of `z`. -/
theorem mem_closure_range_pow_iff : y ∈ closure (.range fun m : ℕ ↦ z ^ m) ↔
    ∀ c : ι → ℤ, ∏ i, (z i : ℂ) ^ c i = 1 → ∏ i, (y i : ℂ) ^ c i = 1 := by
  -- In a compact group we may allow negative exponents.
  rw [← closure_range_zpow_eq_pow]
  refine ⟨fun hy (c : ι → ℤ) hc ↦ ?_, fun hy ↦ ?_⟩
  · -- A relation of `z` holds for the powers of `z`, and it defines a closed set.
    have closed : IsClosed {w : ι → Circle | ∏ i, (w i : ℂ) ^ c i = 1} :=
      isClosed_eq (by fun_prop (disch := simp)) continuous_const
    refine closure_minimal (Set.range_subset_iff.2 fun k ↦ ?_) closed hy
    simp [zpow_comm _ k, prod_zpow, hc]
  -- Let `z = 𝐞 θ` and `y = 𝐞 η`. Then `η` is in the closure of the group `H` of the `x` for which
  -- `𝐞 x` is a power of `z`.
  obtain ⟨θ, rfl⟩ := fourierChar_surjective.comp_left z
  obtain ⟨η, rfl⟩ := fourierChar_surjective.comp_left y
  simp only [Function.comp_apply, prod_fourierChar_zpow, fourierChar_eq_one] at hy
  let e := 𝐞.toAddMonoidHom.compLeft ι
  let H := (AddSubgroup.zmultiples (e θ)).comap e
  have lattice (a : ι → ℤ) : (↑) ∘ a ∈ H :=
    ⟨0, funext fun i ↦ Circle.ext (fourierChar_eq_one.2 ⟨a i, zsmul_one _⟩).symm⟩
  have limit : η ∈ closure H := H.mem_closure_of_intCast_mem lattice fun l integer ↦
    hy l (integer θ (AddSubgroup.mem_zmultiples _))
  exact map_mem_closure (f := (𝐞 ∘ ·)) (by fun_prop) limit fun _ ↦ id

/-! ### Linear forms on the closure of an orbit -/

variable (z) in
/-- For constant coefficients `aᵢ` and `zᵢ` on the unit circle, `Re ∑ aᵢ zᵢ ^ m` is bounded
below. -/
theorem bddBelow_re_sum (a : ι → ℂ) : BddBelow (.range fun m : ℕ ↦ (∑ i, a i * z i ^ m).re) :=
  ⟨-∑ i, ‖a i‖, Set.forall_mem_range.2 fun m ↦ neg_le_of_abs_le <|
    (Complex.abs_re_le_norm _).trans (norm_sum_le_of_le _ (by simp))⟩

variable (z) in
/-- The infimum of `Re ∑ aᵢ zᵢ ^ m` is that of `Re ∑ aᵢ wᵢ` on the closure of the orbit. -/
theorem iInf_re_sum_eq_sInf (a : ι → ℂ) : ⨅ m : ℕ, (∑ i, a i * z i ^ m).re =
    sInf ((fun w ↦ (∑ i, a i * w i).re) '' closure (.range fun m : ℕ ↦ z ^ m)) := by
  -- The values on the closure are limits of values on the orbit, so the lower bounds are the same.
  refine (IsGLB.csInf_eq ?_ ((Set.range_nonempty _).closure.image _)).symm
  rw [← isGLB_iff_of_subset_of_subset_closure (Set.image_mono subset_closure)
    (image_closure_subset_closure_image (by fun_prop)), ← Set.range_comp]
  exact isGLB_ciInf (bddBelow_re_sum z a)

/-- The infimum of `Re ∑ aᵢ zᵢ ^ m` is continuous in the coefficients, as the closure of the orbit
is compact. -/
theorem continuous_iInf_re_sum : Continuous fun a : ι → ℂ ↦ ⨅ m : ℕ, (∑ i, a i * z i ^ m).re := by
  simp only [iInf_re_sum_eq_sInf]
  exact isClosed_closure.isCompact.continuous_sInf (by fun_prop)

variable {a : ι → ℂ} (real : ∀ m : ℕ, (∑ i, a i * z i ^ m).im = 0)
include real

/-- If `∑ aᵢ wᵢ` is real on the powers of `z`, it is real on their limits. -/
theorem im_sum_eq_zero (hy : y ∈ closure (.range fun m : ℕ ↦ z ^ m)) :
    (∑ i, a i * y i).im = 0 :=
  closure_minimal (t := {w : ι → Circle | (∑ i, a i * w i).im = 0}) (Set.range_subset_iff.2 real)
    (isClosed_eq (by fun_prop) continuous_const) hy

/-- Let `∑ aᵢ wᵢ` be real on the powers of `z`, and least at `y` on their closure. Its derivative
vanishes in each real direction `t` that is orthogonal to the relations of `z`. -/
theorem sum_mul_eq_zero_of_isMinOn (hy : y ∈ closure (.range fun m : ℕ ↦ z ^ m))
    (least : IsMinOn (fun w ↦ (∑ i, a i * w i).re) (closure (.range fun m : ℕ ↦ z ^ m)) y)
    {t : ι → ℝ} (ht : ∀ c : ι → ℤ, ∏ i, (z i : ℂ) ^ c i = 1 → ∑ i, c i * t i = 0) :
    ∑ i, a i * y i * t i = 0 := by
  -- The curve `γ` through `y` keeps the relations, so it stays in the closure.
  let γ (r : ℝ) (i) := y i * 𝐞 (r * t i)
  have mem (r) : γ r ∈ closure (.range fun m : ℕ ↦ z ^ m) := by
    rw [mem_closure_range_pow_iff] at hy ⊢
    simp +contextual [γ, mul_zpow, prod_mul_distrib, prod_fourierChar_zpow, hy,
      mul_left_comm _ r, ← mul_sum, ht]
  have velocity (i) : HasDerivAt (a i * γ · i) (a i * y i * (t i * (2 * π * .I))) 0 := by
    simpa [γ, mul_assoc] using!
      ((hasDerivAt_fourierChar _).scomp 0 (hasDerivAt_mul_const (t i))).const_mul (a i * y i)
  -- Along `γ` the real part of the form is least at `y`, and the imaginary part is zero.
  have critical (L : ℂ →L[ℝ] ℝ) (min : IsLocalMin (fun r ↦ L (∑ i, a i * γ r i)) 0) :
      L (∑ i, a i * y i * (t i * (2 * π * .I))) = 0 :=
    min.hasDerivAt_eq_zero (L.hasFDerivAt.comp_hasDerivAt 0 (.fun_sum fun i _ ↦ velocity i))
  have zero : ∑ i, a i * y i * (t i * (2 * π * .I)) = 0 := Complex.ext
    (critical Complex.reCLM (.of_forall fun r ↦ by simpa [γ] using least (mem r)))
    (critical Complex.imCLM (.of_forall fun r ↦ by
      simp only [Complex.imCLM_apply, im_sum_eq_zero real (mem _), le_rfl]))
  simpa [← mul_assoc, ← sum_mul] using zero

end Circle

/-- **Kronecker's theorem** for complex numbers of absolute value one. The point `z` is a limit of
powers of `x` if it satisfies every relation of `x`. -/
theorem Complex.mem_closure_range_pow {ι : Type} [Fintype ι] {x z : ι → ℂ} (hx : ∀ i, ‖x i‖ = 1)
    (hz : ∀ i, ‖z i‖ = 1) (relations : ∀ c : ι → ℤ, ∏ i, x i ^ c i = 1 → ∏ i, z i ^ c i = 1) :
    z ∈ closure (.range fun m : ℕ ↦ x ^ m) := by
  let x' (i) : Circle := ⟨x i, mem_sphere_zero_iff_norm.2 (hx i)⟩
  let z' (i) : Circle := ⟨z i, mem_sphere_zero_iff_norm.2 (hz i)⟩
  have limit : z' ∈ closure (.range fun m : ℕ ↦ x' ^ m) :=
    Circle.mem_closure_range_pow_iff.2 relations
  exact map_mem_closure (f := fun (w : ι → Circle) i ↦ (w i : ℂ)) (by fun_prop) limit
    (Set.forall_mem_range.2 fun m ↦ ⟨m, rfl⟩)
