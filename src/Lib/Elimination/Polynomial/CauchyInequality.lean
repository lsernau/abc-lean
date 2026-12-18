import Lib.Elimination.Tactic

/-!
# Cauchy's inequality at any absolute value

This file bounds the Taylor terms of a polynomial by one of its values, with one proof for
archimedean and nonarchimedean absolute values. Let `K` be an algebraically closed field and
`v = |·|` a multiplicative map to an ordered group with zero. In place of the triangle inequality
assume *Artin's inequality* `|a + b| ≤ c max(|a|, |b|)`; a valuation has `c = 1`, and `ℂ` has
`c = 2`.

Write `P(d) = ∑ p_k d ^ k`. If `|d| ≤ c ^ n |d - y|` for each root `y` of `P`, then
`|p_k d ^ k| ≤ c ^ (deg P * (n + 2)) |P(d)|` for all `k` (`map_coeff_le_pow_mul_eval`),
by induction on the linear factors. By the pigeonhole principle for roots of unity, each circle
about `α` has a point that is far in this sense from finitely many given points
(`exists_forall_radius_le_pow_mul`). An integer polynomial has *size* `g` if its degree is at most
`g` and its `ℓ¹`-norm at most `2 ^ g`; the version for quotients is uniform in polynomials of size
`g`. `Lib.Elimination.Specialization.Bounds` uses it to transfer upper bounds between two valued
fields.
-/

open Set Polynomial

namespace Size

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : K →*₀ Γ} {c : Γ}
  {g n N : ℕ} {a b : K}

/-- If `|a| ≤ c |b|` and `a ≠ 0`, then `b ≠ 0`. -/
theorem ne_zero_of_map_le_mul (le : v a ≤ c * v b) (ne : a ≠ 0) : b ≠ 0 := by
  rintro rfl
  simp [ne] at le

variable (add_le : ∀ a b, v (a + b) ≤ c * max (v a) (v b))
include add_le

theorem one_le_of_map_add_le : 1 ≤ c := by
  simpa using add_le 1 0

theorem map_sub_le_mul_max (a b : K) : v (a - b) ≤ c * max (v a) (v b) := by
  have neg : v (-b) = v b := v.toMonoidHom.map_neg b
  simpa [sub_eq_add_neg, neg] using add_le a (-b)

theorem le_pow_mul_of_map_add_le {B : Γ} : B ≤ c ^ n * B :=
  le_mul_of_one_le_left' (one_le_pow₀ (one_le_of_map_add_le add_le))

/-- A sum of `n` terms of absolute value at most `B` has absolute value at most `c ^ n * B`. -/
theorem map_sum_le_pow_card_mul {I : Finset ι} {x : ι → K} {B : Γ} (le : ∀ i ∈ I, v (x i) ≤ B) :
    v (∑ i ∈ I, x i) ≤ c ^ I.card * B := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons i I _ ih =>
    obtain ⟨first, rest⟩ := (Finset.forall_mem_cons ..).1 le
    grw [Finset.sum_cons, add_le, first, ih rest, max_eq_right (le_pow_mul_of_map_add_le add_le),
      Finset.card_cons, pow_succ', mul_assoc]

/-- A nonzero sum `y` of at most `n` terms has a nonzero term with `|y| ≤ c ^ n |x i|`. -/
theorem exists_map_le_pow_mul_of_sum_eq {I : Finset ι} {x : ι → K} {y : K} (eq : ∑ j ∈ I, x j = y)
    (ne : y ≠ 0) (few : I.card ≤ n) : ∃ i ∈ I, x i ≠ 0 ∧ v y ≤ c ^ n * v (x i) := by
  subst eq
  obtain ⟨i, hi, largest⟩ := I.exists_max_image (v <| x ·) (Finset.nonempty_of_sum_ne_zero ne)
  have one_le := one_le_of_map_add_le add_le
  have le : v (∑ j ∈ I, x j) ≤ c ^ n * v (x i) := by
    grw [map_sum_le_pow_card_mul add_le largest, few]
  exact ⟨i, hi, ne_zero_of_map_le_mul le ne, le⟩

variable [IsAlgClosed K]

/-- **An analogue of Cauchy's inequality.** If `d` is far from all roots of `P = ∑ p_k X ^ k`, the
value `P(d)` dominates the terms `p_k d ^ k`. Precisely, let `|d| ≤ c ^ n |d - y|` for each root
`y`. Then `|p_k d ^ k| ≤ c ^ (deg P * (n + 2)) |P(d)|` for each `k`. -/
theorem map_coeff_le_pow_mul_eval {P : K[X]} {d : K}
    (far : ∀ y ∈ P.roots, v d ≤ c ^ n * v (d - y)) (k : ℕ) :
    v (P.coeff k * d ^ k) ≤ c ^ (P.natDegree * (n + 2)) * v (P.eval d) := by
  -- Write `P = a ∏ (X - y)`, and induct on the roots `y`.
  have split := (IsAlgClosed.splits P).eq_prod_roots
  rw [← IsAlgClosed.card_roots_eq_natDegree]
  generalize P.roots = roots, P.leadingCoeff = a at far split
  subst split
  induction roots using Multiset.induction generalizing k with
  | empty => cases k <;> simp
  | cons y roots ih =>
    obtain ⟨near, rest⟩ := Multiset.forall_mem_cons.1 far
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    set Q := C a * (roots.map (X - C ·)).prod
    set B := c ^ (roots.card * (n + 2)) * v (Q.eval d)
    have terms (k : ℕ) : v (Q.coeff k * d ^ k) ≤ B := ih k rest
    -- Both terms `d` and `y` of `X - y` are at most `c r`, where `r` is `c ^ n` times its value.
    set r := c ^ n * v (d - y)
    have linear : v d ≤ c * r := near.trans (le_mul_of_one_le_left' (one_le_of_map_add_le add_le))
    have constant := calc v y = v (d - (d - y)) := by simp
      _ ≤ c * max r (v (d - y)) := by grw [map_sub_le_mul_max add_le, near]
      _ = c * r := by rw [max_eq_left (le_pow_mul_of_map_add_le add_le)]
    -- A term of `P` is a difference of two products of terms, which costs one more factor `c`.
    have shifted : v ((X * Q).coeff k * d ^ k) ≤ v d * B := by
      obtain _ | k := k
      · simp
      · grw [coeff_X_mul, pow_succ', mul_left_comm, map_mul, terms]
    calc _ = v ((X * Q).coeff k * d ^ k - y * (Q.coeff k * d ^ k)) := by simp [sub_mul, mul_assoc]
      _ ≤ c * (c * r * B) := by
          grw [map_sub_le_mul_max add_le, shifted, map_mul v y, linear, constant, terms, max_self]
      _ = _ := by
          simp [r, B, add_mul, pow_add, pow_two]
          ac_rfl

/-- **Cauchy's inequality for quotients.** One Taylor term of `Q` serves as denominator for all
numerators `P` of bounded size. Here a polynomial has size `g` over `S` (`smallUnivariatePolys`) if
it arises from an integer polynomial of size `g` by substituting `X` and constants from `S`.
Elements of `A` are mapped to `K` by `φ`.

Let `|d| ≤ c ^ n |α + d - y|` for each root `y` of a nonzero polynomial of size `g` over `φ S`. Let
`Q` have size `g` over `S`, with `Q(α + d) ≠ 0`. Then `Q` has a Taylor coefficient `q_l ≠ 0` at `α`,
with `l ≤ g`, such that `|p_k d ^ k / (q_l d ^ l)| ≤ c ^ N |P(α + d) / Q(α + d)|` for each Taylor
coefficient `p_k` of each `P` of size `g` over `S`. The exponent is any `N ≥ g (n + 2) + (g + 1)`:
the first summand comes from Cauchy's inequality for `P`, and the second bounds the number of terms
of `Q`. -/
theorem exists_forall_map_taylor_div_le {A : Type*} [CommRing A] (φ : A →+* K) {S : Set A} {α d : A}
    (far : ∀ y ∈ smallPolyRoots g (φ '' S), v (φ d) ≤ c ^ n * v (φ d + φ α - y))
    (large : g * (n + 2) + (g + 1) ≤ N) {Q : A[X]} (small : Q ∈ smallUnivariatePolys g S)
    (ne : φ (Q.eval (d + α)) ≠ 0) :
    ∃ l ≤ g, φ ((taylor α Q).coeff l) ≠ 0 ∧ ∀ P ∈ smallUnivariatePolys g S, ∀ k : ℕ,
      v (φ ((taylor α P).coeff k * d ^ k) / φ ((taylor α Q).coeff l * d ^ l)) ≤
        c ^ N * v (φ (P.eval (d + α)) / φ (Q.eval (d + α))) := by
  -- Take the largest of the `g + 1` terms of `Q`.
  have degree : (taylor α Q).natDegree < g + 1 := by
    simpa [Nat.lt_succ_iff] using natDegree_le_of_mem_smallPolyValues small
  have expand : ∑ k ∈ Finset.range (g + 1), φ ((taylor α Q).coeff k * d ^ k) =
      φ (Q.eval (d + α)) := by rw [← taylor_eval, eval_eq_sum_range' degree, map_sum]
  obtain ⟨l, hl, term_ne, largest⟩ :=
    exists_map_le_pow_mul_of_sum_eq add_le expand ne (Finset.card_range _).le
  refine ⟨l, Finset.mem_range_succ_iff.1 hl, left_ne_zero_of_mul (map_mul φ .. ▸ term_ne),
    fun P hP k ↦ ?_⟩
  -- The roots of `P` have size `g`, so Cauchy's inequality applies to `P(α + X)`.
  have one_le := one_le_of_map_add_le add_le
  have image : P.map φ ∈ smallUnivariatePolys g (φ '' S) :=
    (image_polynomialMap_smallPolyValues φ).le ⟨P, hP, rfl⟩
  have roots (y) (hy : y ∈ (taylor (φ α) (P.map φ)).roots) : v (φ d) ≤ c ^ n * v (φ d - y) := by
    simpa using far (y + φ α) ⟨_, image, by simpa [taylor_eval] using hy⟩
  have cauchy :
      v (φ ((taylor α P).coeff k * d ^ k)) ≤ c ^ (g * (n + 2)) * v (φ (P.eval (d + α))) := by
    grw [← natDegree_le_of_mem_smallPolyValues image]
    simpa [← coeff_map, map_taylor, taylor_eval, ← eval_map_apply] using
      map_coeff_le_pow_mul_eval add_le roots k
  -- Clear denominators, and multiply the two inequalities.
  have pos {x : K} (ne : x ≠ 0) : 0 < v x := by simpa [zero_lt_iff]
  rw [map_div₀, map_div₀, ← mul_div_assoc, div_le_div_iff₀ (pos term_ne) (pos ne)]
  grw [largest, cauchy, mul_mul_mul_comm, ← pow_add, large, mul_assoc]

/-- Each circle has a point that is far from finitely many given points. Let `K` be algebraically
closed, let `Y ⊆ K` have at most `n - 3` elements, and let `α, ρ ∈ K`. Then there is a `ζ` with
`|ζ| = 1` such that `|ρ| ≤ c ^ n |α + ρ ζ - y|` for each `y ∈ Y`, and `ζ` is a root of an integer
polynomial of size `n` that is nonzero over `K`. The numeral allows for roots of unity of order up
to `#Y + 2`. -/
theorem exists_forall_radius_le_pow_mul {Y : Set K} (finite : Y.Finite) (few : Y.ncard + 3 ≤ n)
    (α ρ : K) :
    ∃ ζ ∈ smallPolyRoots n ∅, v ζ = 1 ∧ ∀ y ∈ Y, v ρ ≤ c ^ n * v (ρ * ζ + α - y) := by
  -- One of `#Y + 1`, `#Y + 2` has absolute value at least `1 / c`. Take `ζ` among the roots of
  -- unity of that order.
  have one_le := one_le_of_map_add_le add_le
  obtain ⟨m, hm, unit⟩ : ∃ m ∈ ({Y.ncard + 1, Y.ncard} : Set ℕ), 1 ≤ c * v (m + 1) := by
    simpa [mul_max] using map_sub_le_mul_max add_le (Y.ncard + 1 + 1) (Y.ncard + 1)
  have : NeZero ((m + 1 : ℕ) : K) := ⟨fun zero ↦ by simp_all⟩
  obtain ⟨ω, primitive⟩ : ∃ ω : K, IsPrimitiveRoot ω (m + 1) := HasEnoughRootsOfUnity.prim
  have size {ζ : K} (hζ : ζ ^ (m + 1) = 1) : v ζ = 1 := by simpa using congr(v $hζ)
  have small {ζ : K} (hζ : ζ ^ (m + 1) = 1) : ζ ∈ smallPolyRoots n ∅ :=
    mem_smallPolyRoots_of_pow_eq_one m.succ_pos (by grind) hζ
  -- Those other than `1` are far from `1`, since the product of the `1 - ω ^ (k + 1)` is `m + 1`.
  have apart {μ : K} (hμ : μ ^ (m + 1) = 1) (ne : μ ≠ 1) : 1 ≤ c ^ (m + 1) * v (1 - μ) := by
    obtain ⟨_ | i, hi, rfl⟩ := primitive.eq_pow_of_pow_eq_one hμ
    · simp at ne
    have factor (k : ℕ) : v (1 - ω ^ k) ≤ c := by
      simpa [size primitive.pow_eq_one] using map_sub_le_mul_max add_le 1 (ω ^ k)
    have others : v (∏ k ∈ (Finset.range m).erase i, (1 - ω ^ (k + 1))) ≤ c ^ m := by
      grw [map_prod, Finset.prod_le_pow_card _ _ c fun k _ ↦ factor _, Finset.card_erase_le,
        Finset.card_range]
    grw [unit, ← primitive.prod_one_sub_pow_eq_order,
      ← Finset.prod_erase_mul _ _ (a := i) (by grind),
      map_mul, others, pow_succ' c, mul_assoc]
  -- If no root `ζ` will do, each `ρ ζ + α` is too near to some `y ζ ∈ Y`. There are more roots than
  -- points, so two of them fail at the same point.
  by_contra! all_fail
  choose! y mem near using fun ζ hζ ↦ all_fail ζ (small hζ) (size hζ)
  have count : Y.ncard < (nthRootsFinset (m + 1) (1 : K) : Set K).ncard := by
    grind [ncard_coe_finset, primitive.card_nthRootsFinset]
  obtain ⟨ζ, hζ, η, hη, ne, same⟩ :
      ∃ ζ, ζ ^ (m + 1) = 1 ∧ ∃ η, η ^ (m + 1) = 1 ∧ ζ ≠ η ∧ y ζ = y η := by
    simpa using exists_ne_map_eq_of_ncard_lt_of_maps_to count (by simpa using mem) finite
  -- But the two are far apart, so one of their distances from this point is large.
  let distance (ζ : K) := ρ * ζ + α - y ζ
  have difference : distance ζ - distance η = ρ * ζ * (1 - η / ζ) := by grind
  refine lt_irrefl (v ρ) ?_
  calc v ρ ≤ c ^ (m + 1) * v (distance ζ - distance η) := by
        simpa [difference, size hζ, mul_left_comm] using mul_le_mul_right
          (apart (μ := η / ζ) (by simp [div_pow, hζ, hη]) (div_ne_one_of_ne ne.symm)) (v ρ)
    _ ≤ c ^ n * max (v (distance ζ)) (v (distance η)) := by
        grw [map_sub_le_mul_max add_le, ← mul_assoc, ← pow_succ, show m + 1 + 1 ≤ n by grind]
    _ < v ρ := by simpa [mul_max] using ⟨near ζ hζ, near η hη⟩

end Size
