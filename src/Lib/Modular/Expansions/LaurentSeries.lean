import Lib.LaurentSeries.Basic
import Lib.LaurentSeries.Pole
import Lib.Valuation.Congruence

/-!
# Operations on Laurent series, and the ring `ℤ[ζ_N]`

This file collects the algebra of formal Laurent series in `X`, over a commutative ring `R` or a
field `K`, that is needed for `q`-expansions. The series with coefficients in a subring `S` form a
ring `coeffSubring S`, which contains all integer powers of each member whose leading coefficient
is a unit of `S` (`StartsWith.zpow_mem_coeffSubring`). The file also treats the substitution
`X ↦ X ^ e` (`substXPow`) and `p`-th powers in characteristic `p` (`pow_char_eq`).

The last section is on the usual ring of coefficients `ℤ[ζ_N]` (`cyclotomicIntegers`), where
`ζ_N = exp (2 π i / N)` and `stdAddChar t = ζ_N ^ t`. It lies in every valuation subring of `ℂ`. The
file is used for `q`-expansions (`Lib.Modular.Expansions.Holomorphic`,
`Lib.Modular.Functions.Fricke`), for Eisenstein's lemma and for the Cartier operator.
-/

open scoped LaurentSeries

/-! ### Lower bounds for orders -/

namespace LaurentSeries

variable {R : Type*} [CommRing R] {φ : R⸨X⸩} {n : ℤ}

/-- Finitely many series have a common bound for their pole orders. -/
theorem exists_neg_le_orderTop_of_finite {ι : Type*} [Finite ι] (φ : ι → R⸨X⸩) :
    ∃ A : ℕ, ∀ i, (-A : ℤ) ≤ (φ i).orderTop := by
  choose A hA using fun i => exists_neg_le_orderTop (φ i)
  exact (Finite.exists_le A).imp fun a ha i => le_orderTop_mono (hA i) (by grind [ha i])

/-- Lower bounds for the orders add up in a finite product. -/
theorem le_orderTop_prod {ι : Type*} {s : Finset ι} {φ : ι → R⸨X⸩} {k : ι → ℤ}
    (hφ : ∀ i ∈ s, k i ≤ (φ i).orderTop) (le : n ≤ ∑ i ∈ s, k i) : n ≤ (∏ i ∈ s, φ i).orderTop :=
  (StartsWith.prod fun i hi => ⟨hφ i hi, rfl⟩).le_orderTop le

/-- The coefficient of `Xⁿ` in `φ * ∑ gₘ Xᵐ` is the sum of the `φₙ₋ₘ gₘ`, which is finite. -/
theorem hasSum_coeff_mul_ofPowerSeries [TopologicalSpace R] (φ : R⸨X⸩) (g : ℕ → R) (n : ℤ) :
    HasSum (fun m : ℕ => φ.coeff (n - m) * g m)
      ((φ * HahnSeries.ofPowerSeries ℤ R (.mk g)).coeff n) := by
  -- In the sum over all integers the terms with `m < 0` vanish.
  have sum := hasSum_coeff_mul (.ofPowerSeries ℤ R (.mk g)) φ n
  rw [← Nat.cast_injective.hasSum_iff (by rintro (_ | _) <;> simp [PowerSeries.coeff_coe])] at sum
  simpa [mul_comm, Function.comp_def] using sum

/-! ### Substituting a power of `X` -/

variable (e : ℕ) [NeZero e]

/-- The substitution of `X ^ e` for `X` in a Laurent series: the passage to a cover with
ramification index `e`, or to `e` times the level of a `q`-expansion. -/
noncomputable def substXPow : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  __ := HahnSeries.embDomainRingHom (.mulLeft (e : ℤ)) (mul_right_injective₀ (NeZero.ne _))
    fun _ _ ↦ mul_le_mul_iff_right₀ (mod_cast NeZero.pos e)
  commutes' c := by simpa only [algebraMap_eq_hahnSeriesC] using! HahnSeries.embDomainRingHom_C

theorem coeff_substXPow (f : R⸨X⸩) (n : ℤ) : (substXPow e f).coeff (e * n) = f.coeff n :=
  HahnSeries.embDomain_coeff

theorem coeff_substXPow_eq_ite (f : R⸨X⸩) (n : ℤ) :
    (substXPow e f).coeff n = if (e : ℤ) ∣ n then f.coeff (n / e) else 0 := by
  split_ifs with dvd
  · rw [← coeff_substXPow e f, Int.mul_ediv_cancel' dvd]
  · exact HahnSeries.embDomain_of_notMem_range fun ⟨m, eq⟩ ↦ dvd ⟨m, eq.symm⟩

/-- On power series the substitution of `X ^ e` for `X` is `PowerSeries.expand`. -/
theorem substXPow_coe (g : PowerSeries R) :
    substXPow e (g : R⸨X⸩) = g.expand e (NeZero.ne e) := by
  ext n
  obtain neg | nonneg := lt_or_ge n 0
  · simp [coeff_substXPow_eq_ite, PowerSeries.coeff_coe, neg,
      Int.ediv_neg_of_neg_of_pos neg (Nat.cast_pos.2 (NeZero.pos e))]
  · lift n to ℕ using nonneg
    simp only [coeff_substXPow_eq_ite, ← Int.natCast_ediv, Int.natCast_dvd_natCast,
      coeff_coe_powerSeries, PowerSeries.coeff_expand]

variable {e} in
/-- The series `φ (X ^ e)` has order at least `e n` if and only if `φ` has order at least `n`. -/
theorem le_orderTop_substXPow_iff :
    (e * n : ℤ) ≤ (substXPow e φ).orderTop ↔ n ≤ φ.orderTop := by
  have order_eq : (substXPow e φ).orderTop = φ.orderTop.map ((e : ℤ) * ·) :=
    HahnSeries.orderTop_embDomain
  rw [order_eq, ← WithTop.map_coe ((e : ℤ) * ·), WithTop.map_le_iff _ (by simp [NeZero.pos e])]

/-- The substitution of `X ^ e` for `X` takes `c Xⁿ + ⋯` to `c X ^ (e n) + ⋯`. -/
theorem StartsWith.substXPow {n : ℤ} {c : R} (hφ : StartsWith φ n c) :
    StartsWith (substXPow e φ) (e * n) c where
  le := le_orderTop_substXPow_iff.2 hφ.le
  coeff_eq := by rw [coeff_substXPow, hφ.coeff_eq]

/-- The substitution of `ζ X` for `X` takes a power series `c Xⁿ + ⋯` to `ζⁿ c Xⁿ + ⋯`. -/
theorem StartsWith.rescale {g : PowerSeries R} {n : ℕ} {c : R} (hg : StartsWith (g : R⸨X⸩) n c)
    (ζ : R) : StartsWith (g.rescale ζ : R⸨X⸩) n (ζ ^ n * c) where
  le := le_orderTop_of_coeff_eq_zero hg.le fun _ _ ↦ by simp_all [PowerSeries.coeff_coe]
  coeff_eq := by simp [← hg.coeff_eq]

/-- A homomorphism applied to the coefficients commutes with the substitution of `X ^ e`. -/
theorem mapRingHom_substXPow {S : Type*} [CommRing S] (ρ : R →+* S) (φ : R⸨X⸩) :
    mapRingHom ρ (substXPow e φ) = substXPow e (mapRingHom ρ φ) := by
  ext
  simp [coeff_substXPow_eq_ite, apply_ite ρ]

/-- In characteristic `p`, `(∑ aₙ Xⁿ) ^ p = ∑ aₙ ^ p X ^ (p n)`. -/
theorem pow_char_eq {p : ℕ} [Fact p.Prime] [CharP R p] (φ : R⸨X⸩) :
    φ ^ p = mapRingHom (frobenius R p) (substXPow p φ) := by
  -- Both sides are ring homomorphisms in `φ`, and they agree on power series.
  have : CharP R⸨X⸩ p := charP_of_injective_ringHom HahnSeries.C_injective p
  have eq : frobenius R⸨X⸩ p = (mapRingHom (frobenius R p)).comp (substXPow p).toRingHom :=
    IsLocalization.ringHom_ext (.powers (PowerSeries.X (R := R))) <| RingHom.ext fun g ↦ by
      ext m
      simp [coe_algebraMap, frobenius_def, ← map_pow, ← g.map_frobenius_expand p (NeZero.ne p),
        substXPow_coe, PowerSeries.coeff_coe, PowerSeries.coeff_expand, NeZero.ne p]
  exact congr($eq φ)

end LaurentSeries

namespace Modular

open LaurentSeries

section Coefficients

variable {R : Type*} [CommRing R] {φ : R⸨X⸩}

/-! ### Coefficients in a subring -/

/-- The ring of the Laurent series all of whose coefficients lie in the subring `S`. -/
noncomputable def coeffSubring (S : Subring R) : Subring R⸨X⸩ :=
  (mapRingHom S.subtype).range.copy {φ | ∀ n, φ.coeff n ∈ S} <| Set.ext fun _ =>
    ⟨fun mem => exists_mapRingHom_eq fun n => ⟨⟨_, mem n⟩, rfl⟩,
      fun ⟨g, eq⟩ n => eq ▸ (g.coeff n).2⟩

/-- The series with coefficients in `S` are those that come from `S⸨X⸩`. -/
theorem coeffSubring_eq_range (S : Subring R) : coeffSubring S = (mapRingHom S.subtype).range :=
  Subring.copy_eq ..

/-- A monomial `c Xⁿ` with `c ∈ S` has its coefficients in `S`. -/
theorem single_mem_coeffSubring {S : Subring R} (n : ℤ) {c : R} (hc : c ∈ S) :
    HahnSeries.single n c ∈ coeffSubring S :=
  fun m => by simp [HahnSeries.coeff_single, ite_mem, hc]

/-- A multiple of a series over `S` by a member of `S` has its coefficients in `S`. -/
theorem smul_mem_coeffSubring {S : Subring R} {c : R} (hc : c ∈ S) (hφ : φ ∈ coeffSubring S) :
    c • φ ∈ coeffSubring S :=
  fun n => mul_mem hc (hφ n)

/-- A power series with coefficients in `S` has them in `S` also as a Laurent series. -/
theorem ofPowerSeries_mem_coeffSubring {S : Subring R} {g : PowerSeries R}
    (hg : ∀ n, g.coeff n ∈ S) : HahnSeries.ofPowerSeries ℤ R g ∈ coeffSubring S :=
  fun n => by simp [PowerSeries.coeff_coe, ite_mem, hg]

/-- A homomorphism to a field commutes with the integer powers of a unit. -/
theorem _root_.map_units_zpow {A K : Type*} [Ring A] [Field K] (f : A →+* K) (u : Aˣ) (k : ℤ) :
    f (u ^ k : Aˣ) = f u ^ k :=
  map_zpow (f.toMonoidHom.comp (Units.coeHom A)) u k

/-- If a series has its coefficients in `S` and its leading coefficient `c` is a unit of `S`, then
all its integer powers have their coefficients in `S`. -/
theorem _root_.LaurentSeries.StartsWith.zpow_mem_coeffSubring {K : Type*} [Field K] {S : Subring K}
    {φ : K⸨X⸩} {n : ℤ} {c : K} (start : StartsWith φ n c) (hφ : φ ∈ coeffSubring S) (k : ℤ)
    (inv : c⁻¹ ∈ S := by simp) (ne : c ≠ 0 := by simp) : φ ^ k ∈ coeffSubring S := by
  -- It comes from a unit of `S⸨X⸩`.
  obtain ⟨g, rfl⟩ := (coeffSubring_eq_range S).le hφ
  obtain ⟨pole, rfl⟩ := start
  have start : StartsWith g n (g.coeff n) :=
    ⟨le_orderTop_of_coeff_eq_zero pole fun _ zero => Subtype.ext zero, rfl⟩
  obtain ⟨u, rfl⟩ : IsUnit g :=
    start.isUnit (.of_mul_eq_one ⟨_, inv⟩ (Subtype.ext (mul_inv_cancel₀ ne)))
  exact (coeffSubring_eq_range S).ge ⟨_, map_units_zpow ..⟩

theorem substXPow_mem_coeffSubring {S : Subring R} (e : ℕ) [NeZero e] (hφ : φ ∈ coeffSubring S) :
    substXPow e φ ∈ coeffSubring S :=
  fun n => by simp [coeff_substXPow_eq_ite, ite_mem, hφ _]

end Coefficients

/-! ### Roots of unity -/

open ZMod (stdAddChar)

variable {N : ℕ} [NeZero N]

/-- The roots of unity of two levels are compatible: `ζ_(N a) ^ (a t) = ζ_N ^ t`. -/
theorem stdAddChar_natCast_mul (a : ℕ) [NeZero a] (t : ℤ) :
    stdAddChar (a * t : ZMod (N * a)) = stdAddChar (t : ZMod N) := by
  simp only [← Int.cast_natCast (R := ZMod _) a, ← Int.cast_mul, ZMod.stdAddChar_coe]
  exact congrArg _ (by push_cast; field [NeZero.ne (a : ℂ)])

/-- Orthogonality of characters: the `ζ_N ^ (t x)`, `t ∈ ℤ / N`, add up to `N` for `x = 0` and to
`0` otherwise. -/
theorem sum_stdAddChar (x : ZMod N) : ∑ t, stdAddChar (t * x) = if x = 0 then (N : ℂ) else 0 := by
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]

/-- If `z = ζ_N ^ t z` and `t ≠ 0` modulo `N`, then `z = 0`. -/
theorem eq_zero_of_eq_stdAddChar_mul {t : ZMod N} (ht : t ≠ 0) {z : ℂ}
    (eigen : z = stdAddChar t * z) : z = 0 :=
  eq_zero_of_mul_eq_self_left
    (((ZMod.isPrimitive_stdAddChar N).zmod_char_eq_one_iff _ _).not.2 ht) eigen.symm

/-- The powers of `ζ_N` are `N`-th roots of unity. -/
theorem stdAddChar_pow_eq_one (t : ZMod N) : stdAddChar t ^ N = 1 := by
  simp [← AddChar.map_nsmul_eq_pow]

variable (N) in
/-- The ring `ℤ[ζ_N]`: the subring of `ℂ` generated by the `N`-th roots of unity. It is the
ring of coefficients of the modular forms of level `N` over `ℤ`. For `N = 0` it is all of `ℂ`. -/
noncomputable def cyclotomicIntegers : Subring ℂ :=
  (Algebra.adjoin ℤ {z | z ^ N = 1}).toSubring

theorem stdAddChar_mem_cyclotomicIntegers (t : ZMod N) : stdAddChar t ∈ cyclotomicIntegers N :=
  Algebra.subset_adjoin (stdAddChar_pow_eq_one t)

/-- The ring `ℤ[ζ_N]` is contained in every valuation subring of `ℂ`, as roots of unity are. -/
theorem cyclotomicIntegers_le (O : ValuationSubring ℂ) : cyclotomicIntegers N ≤ O.toSubring :=
  Algebra.adjoin_le (S := subalgebraOfSubring O.toSubring) fun _ root =>
    (O.pow_mem_iff (NeZero.ne N)).1 (root.symm ▸ one_mem O)

end Modular
