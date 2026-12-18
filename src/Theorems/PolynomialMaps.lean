import New.Corollaries.IntegerValues.FueterPolya
import New.Corollaries.PowerSum.InjectivePolynomial
import New.Corollaries.RationalValues.NoBijection

/-!
# Polynomial pairing functions and values of binary polynomials

A polynomial that maps `ℕ × ℕ` bijectively onto `ℕ` is one of the two Cantor polynomials. For a
closed plane sector of positive angle, a polynomial that maps its integer points bijectively onto
`ℕ` (a *packing polynomial*) is quadratic, and the sector `0 ≤ y ≤ α x` has one only if `α` is
rational.

A polynomial with rational coefficients that is bounded below on `ℤ × ℤ` takes few values, so none
maps `ℤ × ℤ` onto `ℕ`. None maps `ℤ × ℤ` bijectively onto `ℤ`, and none maps `ℚ × ℚ` bijectively
onto `ℚ`, but `x ^ n + 3 y ^ n` is injective on `ℚ × ℚ` for large odd `n`.
-/

open MvPolynomial

namespace Theorems

/-! ### Packing polynomials -/

/-- **The Fueter–Pólya conjecture.** A real polynomial that maps `ℕ × ℕ` bijectively onto `ℕ` is one
of the two Cantor pairing polynomials. Fueter and Pólya proved this for quadratic polynomials in
1923. -/
theorem fueter_polya_conjecture {f : MvPolynomial (Fin 2) ℝ}
    (bijective : Set.BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f) Set.univ
      (Set.range ((↑) : ℕ → ℝ))) :
    f = C (1 / 2) * ((X 0 + X 1) ^ 2 + 3 * X 0 + X 1) ∨
      f = C (1 / 2) * ((X 0 + X 1) ^ 2 + X 0 + 3 * X 1) := by
  -- The values of `f` define a bijection `e : ℕ × ℕ → ℕ`.
  choose e he using fun z ↦ bijective.mapsTo (Set.mem_univ z)
  have e_bijective : Function.Bijective e := by
    refine ⟨fun z w eq ↦ bijective.injOn trivial trivial ?_, fun n ↦ ?_⟩
    · exact (he z).symm.trans ((congrArg _ eq).trans (he w))
    · obtain ⟨z, -, hz⟩ := bijective.surjOn ⟨n, rfl⟩
      exact ⟨z, Nat.cast_injective ((he z).trans hz)⟩
  have f_eq : f = C (1 / 2) * (2 * f) := by
    rw [← mul_assoc, ← map_ofNat C 2, ← C_mul]
    norm_num
  obtain h | h := BinaryValues.fueter_polya_conjecture (.ofBijective e e_bijective)
    fun x y ↦ (he (x, y)).symm
  · exact .inl (by rwa [h] at f_eq)
  · exact .inr (by rwa [h] at f_eq)

/-- Conversely, Cantor's polynomial `((x + y)² + 3 x + y) / 2` maps `ℕ × ℕ` bijectively onto `ℕ`.
The other one is its mirror image. -/
theorem bijOn_cantor_pairing :
    Set.BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)]
      (C (1 / 2) * ((X 0 + X 1) ^ 2 + 3 * X 0 + X 1))) Set.univ (Set.range ((↑) : ℕ → ℝ)) := by
  -- It numbers the points one diagonal `x + y = d` after the other, from `(0, d)` to `(d, 0)`.
  refine ⟨fun ⟨x, y⟩ _ ↦ ⟨(x + y + 1).choose 2 + x, ?_⟩, fun ⟨x, y⟩ _ ⟨u, v⟩ _ eq ↦ ?_, ?_⟩
  · simp [Nat.cast_choose_two]
    ring
  · have same : (x + y) ^ 2 + 3 * x + y = (u + v) ^ 2 + 3 * u + v := by
      rify
      simpa using eq
    have diagonal : x + y = u + v := by nlinarith
    rw [diagonal] at same
    ext <;> lia
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, y, eq⟩ : ∃ x y : ℕ, (x + y) ^ 2 + 3 * x + y = 2 * n := by
      induction n with
      | zero => exact ⟨0, 0, rfl⟩
      | succ n ih =>
        obtain ⟨x, _ | y, eq⟩ := ih
        · exact ⟨0, x + 1, by linarith⟩
        · exact ⟨x + 1, y, by linarith⟩
    rify at eq
    exact ⟨(x, y), trivial, by simp [eq]⟩

/-- **Packing polynomials are quadratic.** Let `s < t`, and consider the closed sector of the points
`(r cos θ, r sin θ)` with `r ≥ 0` and `s ≤ θ ≤ t`. A real polynomial that maps its integer points
bijectively onto `ℕ` has total degree two. For the first quadrant Lew and Rosenberg (1978) excluded
the degrees three and four. The quadratic packing polynomials are not classified here. -/
theorem totalDegree_eq_two_of_bijOn_sector {s t : ℝ} (hst : s < t) {f : MvPolynomial (Fin 2) ℝ}
    (bijective : Set.BijOn (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | ∃ r ≥ (0 : ℝ), ∃ θ ∈ Set.Icc s t, z.1 = r * Real.cos θ ∧ z.2 = r * Real.sin θ}
      (Set.range ((↑) : ℕ → ℝ))) :
    f.totalDegree = 2 := by
  refine BinaryValues.IsPackingPolynomial.totalDegree_eq_two ⟨⟨s, t, hst, rfl⟩, ?_⟩
  simpa [Real.sector, BinaryValues.toReal, and_assoc] using! bijective

/-- **Sectors with a packing polynomial have rational slope.** Let `α > 0`. If a real polynomial
maps the points `(x, y)` of `ℕ × ℕ` with `y ≤ α x` bijectively onto `ℕ`, then `α` is rational.
(The polynomial is quadratic, by the case `s = 0`, `t = arctan α` of the theorem above.) Nathanson
(2014) studied these sectors, and Gjaldbæk (2021) proved this for quadratic polynomials. It is not
claimed that every rational slope occurs. -/
theorem not_irrational_of_bijOn_sector {α : ℝ} (pos : 0 < α) {f : MvPolynomial (Fin 2) ℝ}
    (bijective : Set.BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | z.2 ≤ α * z.1}
      (Set.range ((↑) : ℕ → ℝ))) :
    ¬Irrational α := by
  have packing := BinaryValues.isPackingPolynomial_slopeSector (F := f) (inv_pos.2 pos).le
    (by simpa [inv_mul_le_iff₀ pos] using bijective)
  simpa using packing.not_irrational

/-! ### Values at integer points -/

/-- No polynomial with rational coefficients maps `ℤ × ℤ` onto exactly the nonnegative integers. -/
theorem range_eval_int_ne_range_nat (f : MvPolynomial (Fin 2) ℚ) :
    Set.range (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f) ≠ Set.range ((↑) : ℕ → ℚ) := by
  -- It would be bounded below, and so take too few values.
  intro (onto : Set.range (BinaryValues.value f) = Set.range Nat.cast)
  have bounded : BddBelow (Set.range (BinaryValues.value f)) := ⟨0, by simp [onto, lowerBounds]⟩
  exact (BinaryValues.hasLandauBound_of_bddBelow bounded).not_range_natCast_subset onto.ge

/-- **A polynomial bounded below on `ℤ × ℤ` takes few values.** If a polynomial with rational
coefficients is bounded below on `ℤ × ℤ`, then for all `N ≥ 2` it takes there at most
`c N / √(log N)` distinct values of absolute value at most `N`. By Landau's theorem (1908) this is
the true order for `x² + y²`. The constant `c` depends on the polynomial and is not explicit. -/
theorem encard_range_eval_int_le_of_bddBelow {f : MvPolynomial (Fin 2) ℚ}
    (bounded : BddBelow (Set.range fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f)) :
    ∃ c > (0 : ℝ), ∀ N ≥ (2 : ℝ),
      {r ∈ Set.range fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f | |(r : ℝ)| ≤ N}.encard ≤
        ⌊c * N / √(Real.log N)⌋₊ := by
  obtain ⟨c, few⟩ := BinaryValues.hasLandauBound_of_bddBelow bounded
  refine ⟨max c 1, by positivity, fun N hN ↦ ?_⟩
  obtain ⟨finite, card_le⟩ := few N hN
  grw [le_max_left c 1] at card_le
  exact Set.encard_le_coe_iff_finite_ncard_le.2 ⟨finite, Nat.le_floor card_le⟩

/-- No polynomial with rational coefficients maps `ℤ × ℤ` bijectively onto `ℤ`. -/
theorem not_bijOn_eval_int (f : MvPolynomial (Fin 2) ℚ) :
    ¬Set.BijOn (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f) Set.univ
      (Set.range ((↑) : ℤ → ℚ)) :=
  BinaryValues.not_bijOn_intCast f

/-! ### Values at rational points -/

/-- No polynomial with rational coefficients maps `ℚ × ℚ` bijectively onto `ℚ`. Bresciani (2021)
deduced this from the Bombieri–Lang conjecture. -/
theorem not_bijective_eval_rat (f : MvPolynomial (Fin 2) ℚ) :
    ¬Function.Bijective fun z : ℚ × ℚ ↦ eval ![z.1, z.2] f :=
  RationalValues.not_bijective_eval f

/-- There is a polynomial with rational coefficients that is injective on `ℚ × ℚ`. Friedman asked
for one, and Poonen (2010) deduced its existence from the Bombieri–Lang conjecture. -/
theorem exists_injective_eval_rat :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun z : ℚ × ℚ ↦ eval ![z.1, z.2] f := by
  -- Take `x ^ n + 3 y ^ n` for a large odd `n`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 324 ≤ m := ⟨_, le_rfl⟩
  obtain ⟨n, large, odd⟩ : ∃ n : ℕ, 2 ^ 2 ^ 2 ^ m ≤ n ∧ Odd n :=
    ⟨2 * 2 ^ 2 ^ 2 ^ m + 1, by omega, odd_two_mul_add_one _⟩
  refine ⟨X 0 ^ n + 3 * X 1 ^ n, ?_⟩
  simpa using PowerSum.injective_pow_add_three_mul_pow hm large odd

/-- **An explicit injective polynomial.** For every odd `n ≥ 2 ^ 2 ^ 2 ^ 324` the polynomial
`x ^ n + 3 y ^ n` is injective on `ℚ × ℚ`. Cornelissen (1999) deduced this for large odd `n` from
the abc conjecture with four terms. Zagier suggested `n = 7`, which this does not reach. -/
theorem injective_pow_add_three_mul_pow {n : ℕ} (odd : Odd n) (large : 2 ^ 2 ^ 2 ^ 324 ≤ n) :
    Function.Injective fun z : ℚ × ℚ ↦ z.1 ^ n + 3 * z.2 ^ n :=
  PowerSum.injective_pow_add_three_mul_pow le_rfl large odd

end Theorems
