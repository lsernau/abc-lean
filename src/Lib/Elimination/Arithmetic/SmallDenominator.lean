import Lib.Elimination.Integral.Dominates
import Lib.Elimination.Tactic

/-!
# Families of algebraic numbers with a bounded common denominator

This file bounds a family of complex algebraic numbers together with a common denominator, in the
manner of the size of an algebraic number in transcendence theory. An *integer of size `e`*
(`IsSmallInteger e`) is an algebraic integer all of whose conjugates have absolute value at most
`2 ^ e`. A family has a *denominator of size `e`* (`HasSmallDenominator e`) if one nonzero integer
of size `e` multiplies all its members to integers of size `e`.

Finitely many roots of integer polynomials have a denominator, the leading coefficient of the
product of the polynomials (`HasSmallDenominator.of_mem_smallPolyRoots`). Sizes add under division
by a nonzero number (`IntegrallyDominatesUpToDenominator.of_smul`), since denominators can be
multiplied. If functions are integral over given coordinates, with bounds, then a denominator for
the coordinates of a point gives one for the values of the functions there
(`IntegrallyDominatesUpToDenominator.hasSmallDenominator`). The notion measures the values of the
auxiliary forms in `New.Period.Translates.AuxiliaryForms`.
-/

namespace Size

variable {ι ι' : Type} {e e' : ℕ} {x : ι → ℂ} {a : ℂ}

/-- The numbers `x i` have a denominator of size `e`: there is a nonzero algebraic integer `d` such
that `d` and all `d * x i` are algebraic integers with conjugates of absolute value at most `2 ^ e`.
This is domination up to a denominator by the empty family in degree zero. An example is a family of
fractions `n / d` with one denominator `d` and `|n|, |d| ≤ 2 ^ e`. The notion bounds the joint
height of the members, however many they are. -/
abbrev HasSmallDenominator (e : ℕ) (x : ι → ℂ) : Prop :=
  IntegrallyDominatesUpToDenominator e 0 Empty.elim x

namespace HasSmallDenominator

/-- Any `n` roots of nonzero integer polynomials of degree at most `e` and `ℓ¹`-norm at most `2 ^ e`
have a common denominator: it and the numerators are algebraic integers with conjugates at most
`2 ^ e'`, for each `e' ≥ n e + 1`. -/
theorem of_mem_smallPolyRoots {κ : Type} [Fintype κ] {x : κ → ℂ}
    (hx : ∀ i, x i ∈ smallPolyRoots e ∅)
    (le : Fintype.card κ * e + 1 ≤ e') : HasSmallDenominator e' x := by
  -- Take the leading coefficient of a common equation `P`, which has integer coefficients.
  obtain ⟨P, small, ne, root⟩ :=
    exists_forall_isRoot_of_mem_smallPolyRoots (I := .univ) (fun i _ => hx i) le_rfl
  have coeff (j) : IsSmallInteger (Fintype.card κ * e) (P.coeff j) := by
    obtain ⟨n, n_le, eq⟩ :=
      mem_smallPolyValues_empty.1 (polynomial_coeff_mem_smallPolyValues small j)
    exact eq ▸ .intCast n_le
  exact ⟨P.leadingCoeff, by simpa, (coeff _).mono (by omega),
    fun i => .mono (.leadingCoeff_mul (root i (by simp)) coeff) le⟩

/-- If the two halves of a family have denominators of sizes `e` and `e'`, the family has one of
size `e + e'`. -/
theorem of_sum {x : ι ⊕ ι' → ℂ} (h : HasSmallDenominator e (x <| .inl ·))
    (h' : HasSmallDenominator e' (x <| .inr ·)) : HasSmallDenominator (e + e') x :=
  have ⟨d, ne, small, clears⟩ := h
  have ⟨d', ne', small', clears'⟩ := h'
  ⟨d * d', mul_ne_zero ne ne', small.mul small', Sum.rec
    (fun i => by simpa only [smul_eq_mul, mul_right_comm d] using (clears i).mul small')
    fun i => by simpa only [smul_eq_mul, mul_assoc] using small.mul (clears' i)⟩

/-- Let the `x i` have a denominator of size `e`, and let `a` be a root of a nonzero integer
polynomial of degree at most `τ t` and `ℓ¹`-norm at most `2 ^ τ t`, for a growth scale `τ`. For
`j ≤ e`, the `a ^ j * x i` have a denominator of size `e * τ (t + 5)`. -/
theorem pow_mul (h : HasSmallDenominator e x) {τ : GrowthScale} {t j : ℕ}
    (ha : a ∈ smallPolyRoots (τ t) ∅) (le : j ≤ e) :
    HasSmallDenominator (e * τ (t + 5)) fun i => a ^ j * x i := by
  have cost : j * τ (t + 4) + e ≤ e * τ (t + 5) := by
    grw [le, ← mul_add_one, show τ (t + 4) + 1 ≤ τ (t + 5) by small]
  have power : HasSmallDenominator (j * τ (t + 4)) fun _ : ι => a ^ j :=
    ((of_mem_smallPolyRoots (fun _ : Unit => ha) (by small)).pow j).comp fun _ => ()
  exact (power.mul h).mono cost

/-- In a size, two terms of a growth scale may be replaced by one later term. -/
theorem of_mul_mul {τ : GrowthScale} {s t r : ℕ} (h : HasSmallDenominator (e * τ s * τ t) x)
    (lt : max s t < r := by omega) : HasSmallDenominator (e * τ r) x :=
  h.mono (by grw [mul_assoc, τ.mono (le_max_left s t), τ.mono (le_max_right s t), τ.mul_self_le,
    τ.mono lt])

end HasSmallDenominator

namespace IntegrallyDominatesUpToDenominator

variable {R κ : Type} [CommRing R] [Algebra ℂ R] {b : κ → R} {a : ι → R} {j : ℕ}

/-- Division by a nonzero number `q` with a denominator of size `e'` adds `e'` to the cost: if the
`q a i` are dominated up to a denominator, so are the `a i`. -/
theorem of_smul {q : ℂ} (h : IntegrallyDominatesUpToDenominator e j b (q • a ·)) (ne : q ≠ 0)
    (hq : HasSmallDenominator e' fun _ : Unit => q) :
    IntegrallyDominatesUpToDenominator (e + e') j b a := by
  obtain ⟨d, d_ne, small_d, dominates⟩ := h
  obtain ⟨c, c_ne, small_c, clears⟩ := hq
  refine ⟨d * (c * q), by positivity, small_d.mul (clears ()), fun i => ?_⟩
  have regroup : (d * (c * q)) • a i = d • q • a i * algebraMap ℂ R c := by
    simp [Algebra.smul_def, mul_comm, mul_left_comm]
  exact regroup ▸ (dominates i).mul (small_c.map_of_empty _)

/-- Let the functions `a` be dominated by `b` in degree `j`: up to a denominator of size `e`, they
satisfy `|a| ≤ 2 ^ e ‖b‖ ^ j` at infinite places and `|a| ≤ ‖b‖ ^ j` at finite ones. Let `f` be a
complex point whose coordinates `b` have a common denominator of size `e'`. Then the values
`f (a i)` have a common denominator of size `e + j * e'`. -/
theorem hasSmallDenominator (h : IntegrallyDominatesUpToDenominator e j b a) (f : R →ₐ[ℂ] ℂ)
    (point : HasSmallDenominator e' fun l => f (b l)) :
    HasSmallDenominator (e + j * e') fun i => f (a i) := by
  obtain ⟨c, c_ne, small_c, dominates⟩ := h
  obtain ⟨d, d_ne, small_d, clears⟩ := point
  refine ⟨c * d ^ j, by positivity, small_c.mul (small_d.pow j), fun i => ?_⟩
  -- The numerators `d * f (b l)` dominate the new numerator, and they are small integers.
  have scaled : IntegrallyDominates e j (fun l => d * f (b l)) (c * d ^ j * f (a i)) := by
    simpa [mul_assoc, mul_left_comm c] using (dominates i).pow_mul_map f.toRingHom d
  simpa using! scaled.trans clears

end IntegrallyDominatesUpToDenominator

open Pointwise in
/-- At a point whose coordinates `b` have a denominator of size `e`, the monomials of degree `j`
have one of size `j e`. -/
theorem HasSmallDenominator.of_mem_pow {R κ : Type} [CommRing R] [Algebra ℂ R] {b : κ → R}
    {f : R →ₐ[ℂ] ℂ} {j : ℕ} {r : ι → R} (point : HasSmallDenominator e (f ∘ b))
    (mem : ∀ i, r i ∈ Set.range b ^ j) : HasSmallDenominator (j * e) (f <| r ·) := by
  simpa using (IntegrallyDominatesUpToDenominator.of_integrallyDominates
    fun i => .of_mem_pow (mem i)).hasSmallDenominator f point

end Size
