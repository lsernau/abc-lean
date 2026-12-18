import Mathlib

/-!
# Laurent series: orders, change of coefficients, the derivative

This file collects elementary facts on the ring `R⸨X⸩` of formal Laurent series over a commutative
ring `R`; the letter `F` stands for a field. That `f` has order at least `m` is written
`m ≤ f.orderTop`, which includes `f = 0`, and `single m c` is the monomial `c X ^ m`.

It computes the coefficients of a product and the `X`-adic valuation. It defines the ring
homomorphisms `mapRingHom`, which changes the coefficients, and `twist`, which also substitutes
`μ X` for `X`. Gauss's lemma gives the largest value of a coefficient of a
product (`isGreatest_valuation_coeff_mul`). The main result is the Leibniz rule `hasseDeriv_mul`
for the divided derivatives `(d / dX) ^ n / n!`, which on monomials is Vandermonde's identity; it
makes `d / dX` a derivation (`derivation`). The files `Convergent` and `Pole` of this folder build
on this file.
-/

open HahnSeries (single)
open scoped LaurentSeries PowerSeries

noncomputable section

namespace LaurentSeries

variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]

/-! ### Scalars -/

/-- The structure map sends a scalar to the constant series of its image. -/
theorem algebraMap_eq_hahnSeriesC [Algebra R S] (a : R) :
    algebraMap R S⸨X⸩ a = .C (algebraMap R S a) := by
  simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]

/-- The scalar action is multiplication by the constant series. -/
theorem smul_eq_algebraMap_mul (a : R) (f : R⸨X⸩) : a • f = algebraMap R R⸨X⸩ a * f := by
  simp [algebraMap_eq_hahnSeriesC]

/-- Scalars move out of the second factor of a product (`mul_smul_comm`). -/
instance : SMulCommClass R R⸨X⸩ R⸨X⸩ where
  smul_comm a f g := by simp only [smul_eq_algebraMap_mul a, smul_eq_mul, mul_left_comm]

/-- A tower of algebras `R → S → T` gives a tower `R → S → T⸨X⸩`, where `R` and `S` act by
multiplication by constant series (the actions of the `Algebra` structures). -/
instance isScalarTower_algebra_of_tower {T : Type*} [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] : @IsScalarTower R S T⸨X⸩ _ Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a ↦ by
    simp [algebraMap_eq_hahnSeriesC, IsScalarTower.algebraMap_apply R S T]

/-! ### Orders -/

/-- A series has order at least `n` (the order of zero being `⊤`) if and only if it has no terms
below degree `n`. For `n = -j` this says that it has a pole of order at most `j`. -/
theorem le_orderTop_iff {n : ℤ} {y : R⸨X⸩} : n ≤ y.orderTop ↔ ∀ m < n, y.coeff m = 0 :=
  HahnSeries.le_orderTop_iff_forall.trans (by simp)

/-- The coefficient of `X ^ m` in `f * g` is the sum of `f.coeff k * g.coeff (m - k)` over all
`k : ℤ`. Only finitely many terms are nonzero, so this holds for every topology on `R`; with the
discrete one it lets such sums be rearranged without naming their ranges. -/
theorem hasSum_coeff_mul [TopologicalSpace R] (f g : R⸨X⸩) (m : ℤ) :
    HasSum (fun k ↦ f.coeff k * g.coeff (m - k)) ((f * g).coeff m) := by
  -- The `(k, m - k)` are the pairs of degrees with the sum `m`.
  rw [HahnSeries.coeff_mul, ← Finset.sum_preimage (fun k ↦ (k, m - k)) _
    (Set.injOn_of_injective fun _ _ ↦ congrArg Prod.fst) _ (by simp; grind)]
  exact hasSum_sum_of_ne_finset_zero fun k _ ↦ by by_cases f.coeff k = 0 <;> simp_all

/-- A Laurent series of order at least `m` is `X ^ m` times a power series. -/
theorem exists_eq_single_mul_coe {f : R⸨X⸩} {m : ℤ} (hf : m ≤ f.orderTop) :
    ∃ g : R⟦X⟧, f = single m 1 * (g : R⸨X⸩) := by
  refine ⟨.mk fun n ↦ f.coeff (n + m), ?_⟩
  ext n
  simp only [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, PowerSeries.coeff_mk]
  grind [le_orderTop_iff] -- both sides vanish for `n < m`

/-- A Laurent series without a pole is a power series. -/
theorem exists_eq_coe {f : R⸨X⸩} (hf : 0 ≤ f.orderTop) : ∃ g : R⟦X⟧, f = g := by
  simpa using exists_eq_single_mul_coe (m := 0) hf

/-- The `X`-adic valuation of a nonzero Laurent series, written multiplicatively, is
`exp (-order)`. -/
theorem valuation_eq_exp_neg_order {f : F⸨X⸩} (hf : f ≠ 0) :
    Valued.v f = WithZero.exp (-f.order) := by
  -- Both sides are at most `exp m` if and only if the coefficients below `-m` vanish.
  refine eq_of_forall_ge_iff (WithZero.expRecOn · (by simp [hf]) fun m ↦ ?_)
  simp [valuation_le_iff_coeff_lt_log_eq_zero, ← HahnSeries.le_order_iff_forall hf, neg_le]

/-! ### Extension of scalars -/

/-- The ring homomorphism on Laurent series that applies `e` to each coefficient. -/
def mapRingHom (e : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map e
  map_one' := HahnSeries.map_one e.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul e.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero e.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add e.toAddMonoidHom

@[simp]
theorem coeff_mapRingHom (e : R →+* S) (f : R⸨X⸩) (n : ℤ) :
    (mapRingHom e f).coeff n = e (f.coeff n) := rfl

@[simp]
theorem mapRingHom_single (e : R →+* S) (n : ℤ) (a : R) :
    mapRingHom e (single n a) = single n (e a) :=
  HahnSeries.map_single e.toAddMonoidHom.toZeroHom

theorem mapRingHom_algebraMap (e : R →+* S) (a : R) :
    mapRingHom e (algebraMap R R⸨X⸩ a) = algebraMap S S⸨X⸩ (e a) := by
  simp [algebraMap_eq_hahnSeriesC, HahnSeries.C_apply]

theorem mapRingHom_injective {e : R →+* S} (he : Function.Injective e) :
    Function.Injective (mapRingHom e) :=
  fun _ _ eq ↦ HahnSeries.ext (funext fun n ↦ he congr(($eq).coeff n))

/-- If all coefficients of `f` lie in the range of `e`, then `f` is the image of a series under
`mapRingHom e`. -/
theorem exists_mapRingHom_eq {e : R →+* S} {f : S⸨X⸩} (coeff_mem : ∀ n, f.coeff n ∈ e.range) :
    ∃ g : R⸨X⸩, mapRingHom e g = f := by
  -- Choose preimages of the nonzero coefficients.
  choose c hc using coeff_mem
  refine ⟨⟨f.support.indicator c, f.isPWO_support.mono (by simp)⟩, HahnSeries.ext ?_⟩
  ext n
  by_cases hn : n ∈ f.support <;> simp_all

/-- **Gauss's lemma** for Laurent series. Let `v` be a valuation of `R`. If `a` and `b` are the
largest values of the coefficients of `f` and of `g`, then `a b` is the largest value of the
coefficients of `f g`. -/
theorem isGreatest_valuation_coeff_mul {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation R Γ} {f g : R⸨X⸩} {a b : Γ} (ha : IsGreatest (.range (v <| f.coeff ·)) a)
    (hb : IsGreatest (.range (v <| g.coeff ·)) b) :
    IsGreatest (.range (v <| (f * g).coeff ·)) (a * b) := by
  -- Each coefficient of `f g` is a sum of products with values at most `a b`.
  simp only [IsGreatest, mem_upperBounds, Set.forall_mem_range] at *
  have upper (n) : v ((f * g).coeff n) ≤ a * b :=
    v.map_sum_le fun p _ ↦ (map_mul ..).trans_le (mul_le_mul' (ha.2 _) (hb.2 _))
  refine ⟨?_, upper⟩
  obtain zero | ne := eq_or_ne (a * b) 0
  · exact ⟨0, by simpa [zero] using upper 0⟩
  -- Let `i` and `j` be the first degrees with the values `a` and `b`.
  have first {y : R⸨X⸩} {c} (ne : c ≠ 0) (le : ∀ k, v (y.coeff k) ≤ c)
      (mem : ∃ i, v (y.coeff i) = c) : ∃ i, v (y.coeff i) = c ∧ ∀ k < i, v (y.coeff k) < c :=
    (Int.exists_least_of_bdd ⟨y.order, fun _ _ ↦ y.order_le_of_coeff_ne_zero (by grind)⟩ mem).imp
      fun _ ↦ .imp_right fun least k lt ↦ (le k).lt_of_ne (mt (least k) lt.not_ge)
  rw [mul_ne_zero_iff] at ne
  obtain ⟨⟨i, rfl, below⟩, j, rfl, below'⟩ := first ne.1 ha.2 ha.1, first ne.2 hb.2 hb.1
  -- In degree `i + j` each other product has a factor of lower degree, so has a smaller value.
  refine ⟨i + j, ?_⟩
  simp only [HahnSeries.coeff_mul, ← map_mul]
  refine v.map_sum_eq_of_lt (j := (i, j)) (by simp; grind) fun p _ ↦ ?_
  rw [map_mul, map_mul]
  obtain lt | lt : p.1 < i ∨ p.2 < j := by grind [Finset.mem_antidiagonal]
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (below _ lt) (hb.2 _) zero_le ne.2.pos
  · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (ha.2 _) (below' _ lt) zero_le ne.1.pos

/-- The ring homomorphism that applies `σ` to the coefficients and substitutes `μ X` for `X`: it
sends `∑ aₙ X ^ n` to `∑ μ ^ n σ(aₙ) X ^ n`. -/
def twist (σ : R →+* S) (μ : Sˣ) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := ⟨fun n : ℤ ↦ ↑(μ ^ n) * σ (f.coeff n),
    f.isPWO_support.mono fun n ↦ mt (by simp +contextual)⟩
  map_one' := by
    ext
    simp +contextual [HahnSeries.coeff_one, apply_ite σ]
  map_mul' f g := by
    ext n
    -- Both sides are the sum of the `μ ^ n σ(fₖ gₙ₋ₖ)`, as a series in the discrete topology.
    let : TopologicalSpace R := ⊥
    let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    refine (((hasSum_coeff_mul f g n).map σ continuous_bot).mul_left _).unique
      ((hasSum_coeff_mul ..).congr_fun fun k ↦ ?_)
    simp [mul_mul_mul_comm _ (σ _), ← Units.val_mul, ← zpow_add]
  map_zero' := by
    ext
    simp
  map_add' f g := by
    ext
    simp [mul_add]

@[simp]
theorem coeff_twist (σ : R →+* S) (μ : Sˣ) (f : R⸨X⸩) (n : ℤ) :
    (twist σ μ f).coeff n = ↑(μ ^ n) * σ (f.coeff n) := rfl

@[simp]
theorem twist_single (σ : R →+* S) (μ : Sˣ) (n : ℤ) (c : R) :
    twist σ μ (single n c) = single n (↑(μ ^ n) * σ c) := by
  ext
  simp +contextual [HahnSeries.coeff_single, apply_ite σ]

/-- The substitution of `μ X` for `X`, as an algebra homomorphism. -/
abbrev rescale (μ : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  ⟨twist (.id R) μ, by simp [algebraMap_eq_hahnSeriesC, HahnSeries.C_apply]⟩

/-! ### The derivative -/

/-- On power series the derivative of Laurent series is the formal derivative. -/
theorem derivative_coe (g : PowerSeries R) :
    derivative R (g : R⸨X⸩) = (g.derivative : PowerSeries R) := by
  ext (n | _ | n) <;> simp [PowerSeries.coeff_coe, PowerSeries.coeff_derivative, mul_comm]
  all_goals grind

open Finset in
/-- **The Leibniz rule** for the divided derivatives `Dₙ = (d / dX) ^ n / n!`: the series `Dₙ (f g)`
is the sum of `Dᵢ f * Dⱼ g` over `i + j = n`. -/
theorem hasseDeriv_mul (n : ℕ) (f g : R⸨X⸩) :
    hasseDeriv R n (f * g) = ∑ p ∈ antidiagonal n, hasseDeriv R p.1 f * hasseDeriv R p.2 g := by
  -- On both sides the coefficient of `X ^ l` is a sum of multiples of the `fₖ gₘ` with
  -- `k + m = l + n`. These finite sums are handled as series in the discrete topology.
  ext l
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have term (p) (hp : p ∈ antidiagonal n) : HasSum (fun k ↦
      (Ring.choose k p.1 * Ring.choose (l + n - k) p.2) • (f.coeff k * g.coeff (l + n - k)))
      ((hasseDeriv R p.1 f * hasseDeriv R p.2 g).coeff l) := by
    -- Shift `k` by the order `p.1` of the first derivative.
    obtain rfl := mem_antidiagonal.1 hp
    refine (Equiv.addRight (p.1 : ℤ)).hasSum_iff.1 ((hasSum_coeff_mul ..).congr_fun fun k ↦ ?_)
    simp [smul_smul, mul_comm, add_sub_add_comm, sub_add_eq_add_sub, -zsmul_eq_mul]
  -- The multiples agree by Vandermonde's identity.
  rw [HahnSeries.coeff_sum, hasseDeriv_coeff]
  refine ((hasSum_coeff_mul ..).const_smul _).unique ((hasSum_sum term).congr_fun fun k ↦ ?_)
  rw [← sum_smul, ← Ring.add_choose_eq n (Commute.all ..), add_sub_cancel]

/-- The derivative `d / dX` as an `R`-derivation of `R⸨X⸩`. -/
def derivation : Derivation R R⸨X⸩ R⸨X⸩ where
  toFun f := derivative R f
  map_add' := map_add _
  map_smul' a f := by
    rw [Algebra.smul_def, ← smul_eq_algebraMap_mul, map_smul]
    rfl
  map_one_eq_zero' := by
    simp [← HahnSeries.single_zero_one]
  leibniz' f g := by
    simpa [Finset.Nat.antidiagonal_succ, mul_comm g] using hasseDeriv_mul 1 f g

end LaurentSeries
