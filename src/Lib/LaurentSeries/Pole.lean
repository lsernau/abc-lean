import Lib.LaurentSeries.Basic

/-!
# Orders of poles of Laurent series

This file is the calculus of pole orders and leading terms of formal Laurent series `R⸨X⸩` over a
commutative ring `R`. As `R` may have zero divisors, it works with lower bounds: `n ≤ y.orderTop`
says that `y` has no terms below degree `n`, and `StartsWith y n c` that `y = c Xⁿ + ⋯`, the dots
standing for higher powers of `X`. A *monic pole* of order `j` is a series `y = X ^ (-j) + ⋯`,
that is `StartsWith y (-j) 1`.

Under multiplication these orders add and the leading coefficients multiply (`le_orderTop_mul`,
`StartsWith.mul`). Subtracting multiples of monic poles cancels the polar terms of a series
(`exists_coeff_sub_eq_zero`). Two residues, that is coefficients of `X⁻¹`, are computed. The form
`y ^ m dy` has residue zero, by lifting to characteristic zero, as `m + 1` times it is exact
(`coeff_neg_one_pow_mul_derivative_eq_zero`). Over a field the residue of `dy / y` is the order of
`y` (`coeff_neg_one_inv_mul_derivative_eq_order`).

The file is used for expansions of functions at a point of a curve and of modular forms at a cusp.
-/

open Finset
open scoped LaurentSeries

noncomputable section

namespace LaurentSeries

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- An algebra homomorphism to Laurent series commutes with the coefficientwise action of scalars,
which is not by definition the action through the algebra structure. -/
theorem algHom_smul {A : Type*} [Semiring A] [Algebra R A] (j : A →ₐ[R] R⸨X⸩) (c : R) (a : A) :
    j (c • a) = c • j a := by
  rw [Algebra.smul_def, map_mul, j.commutes, smul_eq_algebraMap_mul]

/-! ### Lower bounds for the order -/

section Order

variable {i j n : ℤ} {y z : R⸨X⸩}

/-- Every Laurent series has a pole of order at most `d`, for some natural number `d`. -/
theorem exists_neg_le_orderTop (y : R⸨X⸩) : ∃ d : ℕ, (-d : ℤ) ≤ y.orderTop :=
  ⟨(-y.order).toNat,
    le_orderTop_iff.2 fun _ hm ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

/-- Only exponents `m ≥ n` occur in a series of order at least `n`. -/
theorem le_of_le_orderTop (hy : n ≤ y.orderTop) {m : ℤ} (hm : y.coeff m ≠ 0) : n ≤ m :=
  mod_cast hy.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hm)

/-- A series over a field has order at least `n` if and only if its `X`-adic valuation is at most
`exp (-n)`. -/
theorem le_orderTop_iff_valuation_le {F : Type*} [Field F] {f : F⸨X⸩} :
    n ≤ f.orderTop ↔ Valued.v f ≤ .exp (-n) :=
  le_orderTop_iff.trans (valuation_le_iff_coeff_lt_eq_zero F).symm

/-- A power series has no pole. -/
theorem zero_le_orderTop_coe (g : PowerSeries R) : 0 ≤ (g : R⸨X⸩).orderTop :=
  le_orderTop_iff.2 fun _ hm ↦ by rw [PowerSeries.coeff_coe, ite_eq_left hm]

theorem le_orderTop_mono (hy : i ≤ y.orderTop) (le : n ≤ i := by omega) : n ≤ y.orderTop :=
  (WithTop.coe_le_coe.2 le).trans hy

/-- If the coefficients that vanish in `y` vanish in `w`, then `w` has at least the order of `y`. -/
theorem le_orderTop_of_coeff_eq_zero (hy : n ≤ y.orderTop) {w : R'⸨X⸩}
    (zero : ∀ m, y.coeff m = 0 → w.coeff m = 0 := by simp +contextual) : n ≤ w.orderTop :=
  le_orderTop_iff.2 fun m hm ↦ zero m (le_orderTop_iff.1 hy m hm)

theorem le_orderTop_add {n : WithTop ℤ} (hy : n ≤ y.orderTop) (hz : n ≤ z.orderTop) :
    n ≤ (y + z).orderTop :=
  (le_min hy hz).trans HahnSeries.min_orderTop_le_orderTop_add

theorem le_orderTop_sub {n : WithTop ℤ} (hy : n ≤ y.orderTop) (hz : n ≤ z.orderTop) :
    n ≤ (y - z).orderTop :=
  (le_min hy hz).trans HahnSeries.min_orderTop_le_orderTop_sub

theorem le_orderTop_smul {n : WithTop ℤ} (hy : n ≤ y.orderTop) (c : R) : n ≤ (c • y).orderTop :=
  hy.trans (HahnSeries.orderTop_le_orderTop_smul c y)

/-- A product of series of orders at least `i` and `j` has order at least `i + j`. -/
theorem le_orderTop_mul (hy : i ≤ y.orderTop) (hz : j ≤ z.orderTop) (le : n ≤ i + j := by omega) :
    n ≤ (y * z).orderTop :=
  le_orderTop_mono ((add_le_add hy hz).trans HahnSeries.orderTop_add_le_mul) le

end Order

/-! ### Leading terms -/

section LeadingTerm

variable {φ ψ : R⸨X⸩}

/-- `φ = c Xⁿ + ⋯`: the Laurent series `φ` has no terms below degree `n` and has the coefficient `c`
in degree `n`. The coefficient `c` may be zero, so `n` is only a lower bound for the order. -/
structure StartsWith (φ : R⸨X⸩) (n : ℤ) (c : R) : Prop where
  /-- There are no terms below degree `n`. -/
  le : n ≤ φ.orderTop
  /-- The coefficient in degree `n` is `c`. -/
  coeff_eq : φ.coeff n = c

/-- A series starts with its leading term, in the degree given by its order. -/
theorem startsWith_order (φ : R⸨X⸩) : StartsWith φ φ.order (φ.coeff φ.order) :=
  ⟨le_orderTop_iff.2 fun _ => HahnSeries.coeff_eq_zero_of_lt_order, rfl⟩

/-- The monomial `c Xⁿ` starts with `c Xⁿ`. -/
theorem startsWith_single (n : ℤ) (c : R) : StartsWith (HahnSeries.single n c) n c :=
  ⟨HahnSeries.orderTop_single_le, HahnSeries.coeff_single_same n c⟩

/-- A power series starts with its constant term, in degree zero. -/
theorem startsWith_ofPowerSeries (P : PowerSeries R) :
    StartsWith (HahnSeries.ofPowerSeries ℤ R P) 0 (P.coeff 0) :=
  ⟨zero_le_orderTop_coe P, coeff_coe_powerSeries P 0⟩

/-- A series starts with `0 Xⁿ` if and only if it has order at least `n + 1`. -/
theorem startsWith_zero_iff {n : ℤ} : StartsWith φ n 0 ↔ (n + 1 : ℤ) ≤ φ.orderTop := by
  grind [StartsWith, le_orderTop_iff]

namespace StartsWith

variable {n k : ℤ} {c d : R}

theorem eq_zero (hφ : StartsWith φ n c) : ∀ m < n, φ.coeff m = 0 := le_orderTop_iff.1 hφ.le

/-- A series `c Xⁿ + ⋯` has order at least `k` if `k ≤ n`. -/
theorem le_orderTop (hφ : StartsWith φ n c) (le : k ≤ n := by omega) : k ≤ φ.orderTop :=
  le_orderTop_mono hφ.le le

/-- The product of `c Xⁿ + ⋯` and `d Xᵏ + ⋯` is `c d X ^ (n + k) + ⋯`. -/
theorem mul (hφ : StartsWith φ n c) (hψ : StartsWith ψ k d) :
    StartsWith (φ * ψ) (n + k) (c * d) :=
  ⟨le_orderTop_mul hφ.le hψ.le, by
    -- Each other product has a factor of too low a degree.
    rw [HahnSeries.coeff_mul, sum_eq_single (n, k)] <;>
      grind [StartsWith, eq_zero, Finset.mem_antidiagonal, HahnSeries.mem_support]⟩

theorem add (hφ : StartsWith φ n c) (hψ : StartsWith ψ n d) : StartsWith (φ + ψ) n (c + d) :=
  ⟨le_orderTop_add hφ.le hψ.le, by simp [hφ.coeff_eq, hψ.coeff_eq]⟩

theorem smul (hφ : StartsWith φ n c) (d : R) : StartsWith (d • φ) n (d * c) :=
  ⟨le_orderTop_smul hφ.le d, by simp [hφ.coeff_eq]⟩

/-- Let `ψ = c Xⁿ + ⋯`. Then `φ` has the same first term if and only if `φ - ψ` has order at least
`n + 1`. -/
theorem le_orderTop_sub_iff (hψ : StartsWith ψ n c) :
    (n + 1 : ℤ) ≤ (φ - ψ).orderTop ↔ StartsWith φ n c := by
  have agree : (n + 1 : ℤ) ≤ (φ - ψ).orderTop ↔ ∀ m ≤ n, φ.coeff m = ψ.coeff m := by
    grind [le_orderTop_iff, HahnSeries.coeff_sub]
  grind [StartsWith, le_orderTop_iff]

/-- If two series both start with `c Xⁿ`, their difference has order at least `n + 1`. -/
theorem le_orderTop_sub (hφ : StartsWith φ n c) (hψ : StartsWith ψ n c)
    (le : k ≤ n + 1 := by omega) : k ≤ (φ - ψ).orderTop :=
  le_orderTop_mono (hψ.le_orderTop_sub_iff.2 hφ) le

theorem map (hφ : StartsWith φ n c) (e : R →+* R') : StartsWith (mapRingHom e φ) n (e c) :=
  ⟨le_orderTop_of_coeff_eq_zero hφ.le, by simp [hφ.coeff_eq]⟩

/-- The substitution of `μ X` for `X`, with a unit `μ`, takes `c Xⁿ + ⋯` to `μⁿ c Xⁿ + ⋯`. -/
theorem rescale_unit (hφ : StartsWith φ n c) (μ : Rˣ) :
    StartsWith (rescale μ φ) n (↑(μ ^ n) * c) :=
  ⟨le_orderTop_of_coeff_eq_zero hφ.le, by simp [hφ.coeff_eq]⟩

/-- The derivative of `c Xⁿ + ⋯` is `n c X ^ (n - 1) + ⋯`. -/
theorem derivative (hφ : StartsWith φ n c) : StartsWith (derivative R φ) (n - 1) (n * c) :=
  ⟨le_orderTop_iff.2 fun m hm ↦ by simp [hφ.eq_zero (m + 1) (by omega)], by simp [hφ.coeff_eq]⟩

/-- A finite product of series starts with the product of their first terms. -/
theorem prod {ι : Type*} {s : Finset ι} {φ : ι → R⸨X⸩} {n : ι → ℤ} {c : ι → R}
    (hφ : ∀ i ∈ s, StartsWith (φ i) (n i) (c i)) :
    StartsWith (∏ i ∈ s, φ i) (∑ i ∈ s, n i) (∏ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact startsWith_single 0 1
  | cons i s hi ih => simp_all [mul]

theorem pow (hφ : StartsWith φ n c) (e : ℕ) : StartsWith (φ ^ e) (e * n) (c ^ e) := by
  simpa using prod (s := .range e) fun _ _ => hφ

theorem ne_zero (hφ : StartsWith φ n c) (hc : c ≠ 0) : φ ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (hφ.coeff_eq.trans_ne hc)

theorem order_eq (hφ : StartsWith φ n c) (hc : c ≠ 0) : φ.order = n :=
  (HahnSeries.order_le_of_coeff_ne_zero (hφ.coeff_eq.trans_ne hc)).antisymm <|
    (HahnSeries.le_order_iff_forall (hφ.ne_zero hc)).2 hφ.eq_zero

/-- For `c ≠ 0`, a series is `c Xⁿ + ⋯` if and only if it has the order `n` and the leading
coefficient `c`. -/
theorem _root_.LaurentSeries.startsWith_iff_order_eq (hc : c ≠ 0) :
    StartsWith φ n c ↔ φ.order = n ∧ φ.leadingCoeff = c := by
  rw [HahnSeries.leadingCoeff_eq]
  exact ⟨fun hφ ↦ by simp [hφ.order_eq hc, hφ.coeff_eq], by grind [startsWith_order φ]⟩

/-- A series `c Xⁿ + ⋯` is a unit if `c` is. -/
theorem isUnit (hφ : StartsWith φ n c) (hc : IsUnit c) : IsUnit φ := by
  nontriviality R
  refine HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder ?_ (AddGroup.isAddUnit _)
  rwa [HahnSeries.leadingCoeff_eq, hφ.order_eq hc.ne_zero, hφ.coeff_eq]

variable {K : Type*} [Field K] {φ ψ : K⸨X⸩} {c d : K}

/-- Over a field, the inverse of `c Xⁿ + ⋯` with `c ≠ 0` is `c⁻¹ X ^ (-n) + ⋯`. -/
theorem inv (hφ : StartsWith φ n c) (hc : c ≠ 0) : StartsWith φ⁻¹ (-n) c⁻¹ := by
  -- The first term of `φ` times that of `φ⁻¹` is the first term of `1`.
  have ne := hφ.ne_zero hc
  have start := startsWith_order φ⁻¹
  have one := hφ.mul start
  rw [mul_inv_cancel₀ ne, startsWith_iff_order_eq (by simp [hc, ne])] at one
  convert start <;> grind [HahnSeries.order_one, HahnSeries.leadingCoeff_one]

/-- Over a field, `c Xⁿ + ⋯` divided by `d Xᵏ + ⋯` with `d ≠ 0` is `(c / d) X ^ (n - k) + ⋯`. -/
theorem div (hφ : StartsWith φ n c) (hψ : StartsWith ψ k d) (hd : d ≠ 0) :
    StartsWith (φ / ψ) (n - k) (c / d) := by
  simpa [div_eq_mul_inv, sub_eq_add_neg] using hφ.mul (hψ.inv hd)

/-- Over a field, the `k`-th power of `Xⁿ + ⋯` is `X ^ (k n) + ⋯` for every integer `k`. -/
theorem zpow (hφ : StartsWith φ n 1) (k : ℤ) : StartsWith (φ ^ k) (k * n) 1 := by
  obtain ⟨e, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hφ.pow e
  · simpa using (hφ.pow e).inv (by simp)

/-- A series `c Xⁿ + ⋯` with `n ≠ 0` and `c ≠ 0` is transcendental over the field of
coefficients. -/
theorem transcendental (hφ : StartsWith φ n c) (hn : n ≠ 0) (hc : c ≠ 0 := by simp) :
    Transcendental K φ := by
  -- The `X`-adic valuation is trivial on constants, so on all algebraic elements.
  have : (Valued.v : Valuation K⸨X⸩ _).IsTrivialOn K :=
    ⟨fun c hc ↦ by simp [valuation_eq_exp_neg_order, hc, algebraMap_apply]⟩
  have ne := hφ.ne_zero hc
  exact Valued.v.transcendental_of_ne_one K φ ne
    (by simp [valuation_eq_exp_neg_order ne, hφ.order_eq hc, hn])

end StartsWith

end LeadingTerm

theorem order_mapRingHom {e : R →+* R'} (he : Function.Injective e) (f : R⸨X⸩) :
    (mapRingHom e f).order = f.order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · exact ((startsWith_order f).map e).order_eq (by simpa [map_eq_zero_iff e he])

theorem le_orderTop_pow {i n : ℤ} {y : R⸨X⸩} (hy : i ≤ y.orderTop) (m : ℕ)
    (le : n ≤ m * i := by omega) : n ≤ (y ^ m).orderTop :=
  (StartsWith.pow ⟨hy, rfl⟩ m).le_orderTop le

/-- A ring homomorphism applied to the coefficients does not lower the order. -/
theorem le_orderTop_map {n : ℤ} {y : R⸨X⸩} (hy : n ≤ y.orderTop) (e : R →+* R') :
    n ≤ (mapRingHom e y).orderTop :=
  le_orderTop_of_coeff_eq_zero hy

/-! ### Algebras of functions expanded in Laurent series -/

/-- Over a field `F`, if the expansion `j a` is nonzero of order `m`, then a constant multiple of
`a` expands to `X ^ m + ⋯`. -/
theorem exists_startsWith_smul {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {j : A →ₐ[F] F⸨X⸩} {a : A} (ne : j a ≠ 0) {m : ℤ} (order_eq : (j a).order = m) :
    ∃ c : F, StartsWith (j (c • a)) m 1 := by
  subst order_eq
  let c := (j a).coeff (j a).order
  exact ⟨c⁻¹, by simpa [algHom_smul, c, ne] using (startsWith_order (j a)).smul c⁻¹⟩

/-- **Gaussian elimination of polar terms.** Let `M` be an `R`-module of functions, identified with
their expansions under `ι`, let `Γ` be a set of natural numbers, and let `ξ` be a series. Suppose
that `M` contains a monic pole of each order `j ∈ Γ`, and that for all `e ∈ M` and `j ∈ Γ` the
coefficient of `X ^ (-j)` in `ξ - e` comes from `R`. Then some `e ∈ M` has the same coefficient of
`X ^ (-j)` as `ξ`, for every `j ∈ Γ`. -/
theorem exists_coeff_sub_eq_zero {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] [Algebra R K] [Algebra R L] [IsScalarTower R K L] {ι : L →ₐ[K] K⸨X⸩}
    (M : Submodule R L) {Γ : Set ℕ} (ξ : K⸨X⸩)
    (monic : ∀ j ∈ Γ, ∃ e ∈ M, StartsWith (ι e) (-j) 1)
    (rational : ∀ e ∈ M, ∀ j ∈ Γ, (ξ - ι e).coeff (-j) ∈ (algebraMap R K).range) :
    ∃ e ∈ M, ∀ j ∈ Γ, (ξ - ι e).coeff (-j) = 0 := by
  -- Cancel the terms `X ^ (-j)` with `j ∈ Γ` and `j ≥ i`, by descending induction on `i`.
  obtain ⟨d, pole⟩ := exists_neg_le_orderTop ξ
  suffices ∀ i ≤ d + 1, ∃ e ∈ M, ∀ j ∈ Γ, i ≤ j → (ξ - ι e).coeff (-j) = 0 by simpa using this 0
  intro i le
  induction le using Nat.decreasingInduction with
  | self => exact ⟨0, zero_mem M, fun j _ le ↦ by simpa using le_orderTop_iff.1 pole _ (by omega)⟩
  | of_succ i _ ih =>
    obtain ⟨e, mem, zero⟩ := ih
    obtain hi | hi := em' (i ∈ Γ)
    · exact ⟨e, mem, by grind⟩
    -- Add to `e` the multiple of a monic pole of order `i` that cancels the term `X ^ (-i)`.
    obtain ⟨a, ha, leading⟩ := monic i hi
    obtain ⟨c, hc⟩ := rational e mem i hi
    refine ⟨e + c • a, add_mem mem (M.smul_mem c ha), fun j hj le ↦ ?_⟩
    rw [map_add, ← sub_sub, HahnSeries.coeff_sub, ← algebraMap_smul K, algHom_smul, hc]
    obtain rfl | lt := le.eq_or_lt
    · simp [leading.coeff_eq]
    · simp [zero j hj lt, leading.eq_zero (-j) (by omega)]

/-! ### Derivatives and residues -/

/-- The divided derivatives of a series without a pole have no pole. -/
theorem zero_le_orderTop_hasseDeriv {y : R⸨X⸩} (hy : 0 ≤ y.orderTop) (n : ℕ) :
    0 ≤ (hasseDeriv R n y).orderTop := le_orderTop_iff.2 fun k lt ↦ by
  obtain neg | nonneg := lt_or_ge (k + n) 0
  · simp [le_orderTop_iff.1 hy _ neg]
  · lift k + n to ℕ using nonneg with i i_eq
    simp [← i_eq, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (show i < n by omega)]

/-- Over a ring of characteristic zero without zero divisors, if `y'` has at most a simple pole and
`y` has no constant term, then `y` vanishes at `0`. -/
theorem one_le_orderTop_of_derivative [CharZero R] [NoZeroDivisors R] {y : R⸨X⸩}
    (simple : (-1 : ℤ) ≤ (derivative R y).orderTop) (zero : y.coeff 0 = 0) :
    1 ≤ y.orderTop := le_orderTop_iff.2 fun m _ ↦ by
  obtain rfl | ne := eq_or_ne m 0
  · exact zero
  · simpa [ne] using le_orderTop_iff.1 simple (m - 1) (by omega)

/-- The form `y ^ m dy` has residue zero, over any commutative ring and for every `m ≥ 0`. -/
theorem coeff_neg_one_pow_mul_derivative_eq_zero (y : R⸨X⸩) (m : ℕ) :
    (y ^ m * derivative R y).coeff (-1) = 0 := by
  -- Lift the coefficients to a domain of characteristic zero, where `m + 1` times the form is
  -- `d (y ^ (m + 1))`.
  let S := MvPolynomial R ℤ
  let e : S →+* R := MvPolynomial.counit R
  obtain ⟨z, rfl⟩ : ∃ z, mapRingHom e z = y :=
    exists_mapRingHom_eq fun _ ↦ MvPolynomial.counit_surjective R _
  have exact : derivative S (z ^ (m + 1)) = (m + 1) • (z ^ m * derivative S z) :=
    derivation.leibniz_pow z (m + 1)
  have zero : (z ^ m * derivative S z).coeff (-1) = 0 := by
    simpa [-nsmul_eq_mul] using congr(($exact).coeff (-1)).symm
  have commutes : derivative R (mapRingHom e z) = mapRingHom e (derivative S z) := by
    ext
    simp
  rw [commutes, ← map_pow, ← map_mul, coeff_mapRingHom, zero, map_zero]

/-- Over a field `F`, the residue of `dy / y` is the order of `y`, as an element of `F`. For `y = 0`
both sides are zero. -/
theorem coeff_neg_one_inv_mul_derivative_eq_order {F : Type*} [Field F] (y : F⸨X⸩) :
    (y⁻¹ * derivative F y).coeff (-1) = y.order := by
  obtain rfl | ne := eq_or_ne y 0
  · simp
  -- Divide the leading term of `dy` by that of `y`.
  have start := startsWith_order y
  simpa [ne, inv_mul_eq_div] using (start.derivative.div start (by simpa)).coeff_eq

end LaurentSeries
