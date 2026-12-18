import New.Vojta.Abc.Centre
import New.WittVanishing.Atlas.OrderWithModulus

/-!
# Approximation by elements of a subring at the primes of its modulus

This file supplies one number for the changes of coordinate `x = c + U ^ k w` in the proof of abc
(`Chart`); it is not needed for `F = ℚ`. Let `F` be a number field of degree `d`. The Witt vanishing
theorem bounds the derivatives only of numbers congruent modulo an ideal `I`, the *modulus*, to
elements of a subring `R ⊆ 𝓞 F`. In `OrderWithModulus` ("order" means this ring) `I ⊆ R`, membership
in `R` is decided modulo `I` prime by prime, and `R` meets all residue classes at the primes of `I`;
an example is `ℤ[2 i]` with `I = (2)`. The coordinate `w` need not be such a number. Main result
(`exists_mem_logHouseBall_abs_sub_lt_one`): if `w` is integral, one element `y` of `R` with small
conjugates is congruent to `w` at all primes `v ∣ I`. Then `w = y + b` with `v ∣ b`, so that
powers of `b` lie in `I`.

`SlopeTwo` takes for `R` the ring `criticalValues F 2`, for Witt vectors of length `2`: the values
of polynomials over `ℤ`, in several variables, at points over `𝓞 F` where all their first
derivatives vanish. They play the part of the constants, `dx = 0`. The modulus is by definition
the different times the ramified primes. The resulting bound
(`differentialOrder_modulusSize_criticalValues_two_le`) gives the discriminant the same coefficient
as the radical. For `F = ℚ(√2)` the ring is `ℤ[4 √2]` and `I = (4)`; the number `-4 √2` is the value
of `T ^ 3 - 6 T` at its critical point `√2`.

Reference: strong approximation, with sizes uniform in the degree; order as in Colmez, Une
construction de B_dR^+, 2012, §3.1 (the intended form of the appendix to Fontaine, Le corps des
périodes p-adiques, 1994).
-/

open Real NumberField IsDedekindDomain

namespace WittVanishing.OrderWithModulus

variable {F : Type} [Field F] [NumberField F]

/-- At each place the order of the modulus `I` of the ring `criticalValues F 2`, less that of a
uniformiser at the primes of `I` (`differentialOrder`), is at most the order of the different `𝔇`
(`differentSize`). Indeed `I` is the product of `𝔇` and the ramified primes. -/
theorem differentialOrder_modulusSize_criticalValues_two_le (v : Place F) :
    Abc.differentialOrder (criticalValues F 2).modulusSize v ≤ v.differentSize := by
  -- For the orders `d ≥ 0` of `I` and `σ` of a uniformiser, `d - min d σ = max 0 (d - σ)`.
  rw [Abc.differentialOrder, abs_of_nonneg (modulusSize_nonneg ..), ← max_sub_sub_left, sub_self]
  refine max_le (Place.divisorSize_nonneg (by simp) v) ?_
  obtain _ | v := v
  · simp
  -- The exponent of `v` in `I` exceeds that in `𝔇` by at most one.
  have exponent_le : criticalValueExponent 2 v ≤ v.differentExponent ℚ + 1 := by
    rw [criticalValueExponent]
    split_ifs <;> simp
  -- The orders of `I` and `𝔇` are these exponents times `σ`.
  set σ := (Place.finite v).valueGroupStep
  have σ_nonneg : 0 ≤ σ := Place.valueGroupStep_nonneg _
  change criticalValueExponent 2 v * σ - σ ≤ v.differentExponent ℚ * σ
  grw [exponent_le, Nat.cast_succ, add_one_mul, add_sub_cancel_right]

/-- **Approximation by elements of `R`.** Let `R` have the modulus `I`, and let a number `w v` with
`|w v|_v ≤ 1` be given for each place `v`. There is an element `y` of `R` whose conjugates are at
most `exp φ`, for
`φ = 8 (1 + log d) + (log |disc F| + log N(I)) / d` (`minkowskiThreshold`, the radius from which
Minkowski's theorem finds elements of `I`), such that `y ≡ w v` modulo `v` at each prime `v ∣ I`
(that is, `modulusSize v = -log |I|_v` is not zero). -/
theorem exists_mem_logHouseBall_abs_sub_lt_one (R : OrderWithModulus F) {w : Place F → F}
    (integral : ∀ v : Place F, v.abs (w v) ≤ 1) :
    ∃ y ∈ R.logHouseBall R.minkowskiThreshold,
      ∀ v, R.modulusSize v ≠ 0 → v.abs (w v - y) < 1 := by
  -- Take integers `β v ≡ w v` modulo `v`, and one `y₀ ∈ R` congruent to them.
  have exists_near (v : HeightOneSpectrum (𝓞 F)) :
      ∃ β : 𝓞 F, v.valuation F (β - w (.finite v)) < 1 :=
    v.exists_valuation_sub_lt_of_integer ((Place.abs_finite_le_one_iff v).1 (integral _)) 1
  choose β β_near using exists_near
  obtain ⟨y₀, mem, congruent⟩ := R.exists_sub_mem β
  -- Reduce `y₀` modulo the modulus to a small number, which is again an element `y` of `R`.
  obtain ⟨A, close⟩ := R.strong_approximation (by fun_prop) (by simp)
    (placeAverage_arch_mul R.minkowskiThreshold).ge (.range .finite) y₀
  have near (v) : (Place.finite v).abs (A - y₀) ≤ exp (-R.modulusSize (.finite v)) := by
    simpa using close (.finite v)
  obtain ⟨y, small, rfl⟩ : ∃ y ∈ R.logHouseBall R.minkowskiThreshold, y = A :=
    exists_mem_logHouseBall_of_forall_isNear fun
      | .infinite w => by simpa using! close (.infinite w)
      | .finite v => ⟨y₀, mem, near v⟩
  refine ⟨y, small, ?_⟩
  -- At a prime `v` of the modulus `y ≡ y₀ ≡ β v ≡ w v`.
  rintro (_ | v) ne
  · exact absurd rfl ne
  have pos : R.exponent v ≠ 0 := Nat.cast_ne_zero.1 (left_ne_zero_of_mul ne)
  have reduced : y - y₀ ∈ v.asIdeal := Ideal.pow_le_self pos (abs_le_iff_mem.1 (near v))
  have y_near : v.valuation F (y - β v : 𝓞 F) < 1 := (v.valuation_lt_one_iff_mem _).2 <| by
    simpa using add_mem reduced (congruent v pos)
  rw [Place.abs_finite_lt_one_iff, Valuation.map_sub_swap]
  simpa using Valuation.map_add_lt _ y_near (β_near v)

end WittVanishing.OrderWithModulus
