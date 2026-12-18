import Lib.Cartier.Period.Cech
import Lib.Cartier.Period.Bounded

/-!
# Splitting and gluing along Laurent covers, with poles of bounded order

This file proves that the functions with bounded poles split and glue along Laurent covers of the
space of valuation rings of a function field `L / k` of characteristic zero. Here `R` reduces `L`
modulo almost all primes `p`, and `R.boundedPoleRing S` consists of the `L`-linear combinations, in
the ultraproduct of the reductions, of polynomials of degree `O(p)` in finitely many members of
`S ⊆ L`. A Laurent cover of `S` consists of the parts where `f` and where `f⁻¹` is regular.

On the overlap, Laurent polynomials in `f` split (`exists_sub_mem_internalSpan`). If `y` has
bounded poles on both parts, then `y^p` still has degree `O(p)` in `f`, and the Cartier operator,
which recovers `y` from `y^p`, divides this degree by `p` (`mem_mul_of_mem_self_of_mem_inv`). So
bounded poles glue (`mem_boundedPoleRing_of_insert_of_insert_inv`). From these two facts
`Lib.Cartier.Period.Cocycle` deduces the vanishing of Čech cohomology by Tate's argument, and so
finds primitives with bounded poles.

Reference: Tate, Rigid analytic spaces, 1971, Thm 8.2.
-/

open Filter FunctionField Set Submodule Cech Ultrafilter.Ultraproduct

namespace Cartier

/-! ### Laurent polynomials modulo one prime -/

section OnePrime

variable {κ Λ : Type} [Field κ] [Field Λ] [Algebra κ Λ] {f g y : Λ} {S : Set Λ}

/-- An affine form in `S` and `f` is a sum of products of an affine form in `S` and one in `f`. -/
theorem affineForms_insert_le : affineForms κ (insert f S) ≤ affineForms κ S * affineForms κ {f} :=
  calc _ ≤ affineForms κ S ⊔ affineForms κ {f} := (span_mono (by grind)).trans (span_union ..).le
    _ ≤ _ := sup_le (le_mul_of_one_le_right' (one_le.2 one_mem_affineForms))
      (le_mul_of_one_le_left' (one_le.2 one_mem_affineForms))

/-- A Laurent polynomial in `f` with exponents from `-b` to `a` is the sum of a polynomial of degree
at most `a` in `f` and one of degree at most `b` in `g = f⁻¹`. -/
theorem affineForms_pow_mul_pow_le_sup (inverse : f * g = 1) (a b : ℕ) :
    affineForms κ {f} ^ a * affineForms κ {g} ^ b ≤
      affineForms κ {f} ^ a ⊔ affineForms κ {g} ^ b := by
  have mono (x : Λ) (n : ℕ) : affineForms κ {x} ^ n ≤ affineForms κ {x} ^ (n + 1) :=
    affineForms_pow_mono subset_rfl n.le_succ
  set P := affineForms κ {f}
  set Q := affineForms κ {g}
  have one : P * Q ≤ P ⊔ Q := by
    simp only [P, Q, affineForms, span_mul_span, ← span_union]
    exact span_mono (by simp [mul_subset_iff, inverse])
  induction a, b using Nat.pincerRecursion with
  | ind a b ih ih' =>
    calc P ^ (a + 1) * Q ^ (b + 1) = P ^ a * Q ^ b * (P * Q) := by ring
      _ ≤ P ^ (a + 1) * Q ^ b ⊔ P ^ a * Q ^ (b + 1) := by
        grw [one, Submodule.mul_sup]
        exact le_of_eq (by ring_nf)
      _ ≤ P ^ (a + 1) ⊔ Q ^ (b + 1) := sup_le (by grw [ih', mono g b]) (by grw [ih, mono f a])
  | _ => simp

/-- A polynomial of degree at most `n` in `S`, `f` and `g = f⁻¹` is the sum of one in `S` and `f`
and one in `S` and `g`, both of degree at most `2 n`. -/
theorem affineForms_insert_insert_pow_le_sup (inverse : f * g = 1) (n : ℕ) :
    affineForms κ (insert f (insert g S)) ^ n ≤
      affineForms κ (insert f S) ^ (n + n) ⊔ affineForms κ (insert g S) ^ (n + n) :=
  calc _ ≤ affineForms κ S ^ n * (affineForms κ {f} ^ n * affineForms κ {g} ^ n) := by
        grw [affineForms_insert_le, affineForms_insert_le, mul_right_comm, mul_assoc, mul_pow,
          mul_pow]
    _ ≤ _ := by
        grw [affineForms_pow_mul_pow_le_sup inverse, Submodule.mul_sup, pow_add, pow_add]
        gcongr <;> exact span_mono (by grind)

/-- Let `y` be a polynomial of degree at most `e` in `f`, and also one in `g = 1 / f`, with
coefficients in a space `A`. Then all powers `y^n` have degree at most `2 e` in `f`, with
coefficients in `A^n`. -/
theorem pow_mem_of_mem_self_of_mem_inv (inverse : f * g = 1) {A : Submodule κ Λ} {e : ℕ}
    (pos : y ∈ A * affineForms κ {f} ^ e) (neg : y ∈ A * affineForms κ {g} ^ e) (n : ℕ) :
    y ^ n ∈ A ^ n * affineForms κ {f} ^ (e + e) := by
  -- Multiplication by `y` maps the Laurent polynomials `P Q = P + Q` into `A P Q`: use the
  -- expansion in `g` on `P` and the expansion in `f` on `Q`.
  rw [← span_singleton_le_iff_mem] at pos neg ⊢
  rw [pow_add]
  set P := affineForms κ {f} ^ e
  set Q := affineForms κ {g} ^ e
  have laurent : (κ ∙ y) * (P * Q) ≤ A * (P * Q) :=
    calc _ ≤ (κ ∙ y) * P ⊔ (κ ∙ y) * Q := by
          grw [affineForms_pow_mul_pow_le_sup inverse, Submodule.mul_sup]
      _ ≤ _ := sup_le (by grw [neg, mul_assoc, mul_comm Q]) (by grw [pos, mul_assoc])
  -- A power of `f` turns `Q` into `P`.
  have shift : Q * (κ ∙ f) ^ e = P := by
    simp [P, Q, ← mul_pow, affineForms, span_mul_span, mul_comm g, inverse, pair_comm]
  have stable : (κ ∙ y) * (P * P) ≤ A * (P * P) := by
    simpa only [mul_assoc, shift] using mul_le_mul_left laurent ((κ ∙ f) ^ e)
  have one_le : 1 ≤ P := Left.one_le_pow_of_le (one_le.2 one_mem_affineForms) _
  grw [← pow_mul_le_pow_mul_of_mul_le_mul stable, ← one_le]
  simp [span_pow]

/-- **Gluing modulo `p`.** Let `κ` be perfect. Let `y` be a polynomial of degree at most `N p` in
`s` and `f`, and also one in `s` and `g = 1 / f`, with coefficients in the span of a set `U`
containing `s` and `f`. Let the polynomials of degree at most `(#s + 1 + 2 N) p` in `U` be sums
`∑ a_α^p z^α` with `a_α ∈ W`, for `p`-independent `z`. Then `y` has degree at most `N p` in `s`
alone, with coefficients in `W`. -/
theorem mem_mul_of_mem_self_of_mem_inv {p : ℕ} [Fact p.Prime] [CharP κ p] [PerfectField κ]
    [CharP Λ p] {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] {s : ι → Λ} {z : σ → Λ}
    {U : Set Λ} {N : ℕ} {W : Submodule κ Λ} (independent : IsPIndependent p z)
    (inverse : f * g = 1) (subset : insert f (range s) ⊆ U)
    (divides : affineForms κ U ^ ((Fintype.card ι + (1 + 2 * N)) * p) ≤ pthExpansions p W z)
    (pos : y ∈ affineForms κ (insert f (range s)) ^ (N * p) * span κ U)
    (neg : y ∈ affineForms κ (insert g (range s)) ^ (N * p) * span κ U) :
    y ∈ affineForms κ (range s) ^ (N * p) * W := by
  -- Separate `s` from `f` and `g`. The power `y^p` still has degree `O(p)` in `f`.
  grw [affineForms_insert_le, mul_pow, mul_right_comm,
    show span κ U ≤ affineForms κ U from span_mono (subset_insert ..)] at pos neg
  set H := affineForms κ (range s) ^ (N * p) with hH
  set V := affineForms κ U
  have power : y ^ p ∈ (H * V) ^ p * affineForms κ {f} ^ (N * p + N * p) :=
    pow_mem_of_mem_self_of_mem_inv inverse pos neg p
  -- Divide the exponents of `s` by `p`. The rest has degree `O(p)` in `U`; expand it in the `z^α`.
  classical
  have expansion := calc (H * V) ^ p * affineForms κ {f} ^ (N * p + N * p)
    _ ≤ H ^ p * V ^ ((1 + 2 * N) * p) := by
      grw [show affineForms κ {f} ≤ V from span_mono (by grind)]
      exact le_of_eq (by ring)
    _ ≤ pthExpansions p H s * V ^ ((1 + 2 * N) * p) := by
      grw [hH, ← pow_mul, affineForms_pow_le_pthExpansions]
    _ ≤ H.map (.frobenius ..) * V ^ ((Fintype.card ι + (1 + 2 * N)) * p) := by
      grw [pthExpansions_le (x := U) (by grind), mul_assoc, ← pow_add, ← add_mul]
    _ ≤ pthExpansions p (H * W) z := by grw [divides, map_frobenius_mul_pthExpansions_le]
  -- The constant term is the image of `y^p z^(p-1)` under the Cartier operator, which is `y`.
  have constant : cartierOperator p z (y ^ p * ∏ i, z i ^ (p - 1)) ∈ H * W := by
    simpa using independent.cartierOperator_mul_monomial_mem (expansion power) fun _ ↦ .rev 0
  rwa [independent.cartierOperator_pow_mul_prod_pow_sub_one] at constant

end OnePrime

/-! ### Splitting and gluing in the ultraproduct -/

namespace Reduction

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {R : Reduction k L} {S M : Set L} {f : L} {x : R.Ultraproduct}

/-- The members of `M S°` (`internalSpan`) obey explicit degree bounds. Here `S°` (`internalRing`)
consists of the classes in the ultraproduct of polynomials in finitely many members of `S`, reduced
modulo `p`, whose degrees are at most a constant times `p`. A member of `M S°` is the class of
functions `y p` such that, for all large finite sets `T ⊆ L`, all large `N` and almost all `p`, the
function `y p` is a polynomial of degree at most `N p` in `S ∩ T` modulo `p`, with coefficients in
the span of `M ∩ T` modulo `p`. -/
theorem exists_degree_le_of_mem_internalSpan (hx : x ∈ R.internalSpan M S) :
    ∃ y, primeUltrafilter.classOf y = x ∧
      ∀ᶠ T : Finset L in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ p : Nat.Primes in primeUltrafilter,
        y p ∈ affineForms (R.κ p) (R.red p '' (S ∩ T)) ^ (N * p) *
          span (R.κ p) (R.red p '' (M ∩ T)) := by
  refine closure_induction ⟨0, map_zero _, by simp⟩ ?sum ?product hx
  case product =>
    -- Let `w` have degree at most `n p` in `U`. For `w a` let `T` hold `a` and `U`, and let
    -- `n ≤ N`.
    rintro ⟨_, w, rfl, U, subset, finite, n, degree⟩ _ ⟨a, ha, rfl⟩
    refine ⟨fun p ↦ w p * R.red p a, rfl, ?_⟩
    filter_upwards [eventually_ge_atTop (finite.insert a).toFinset] with T holds
    filter_upwards [eventually_ge_atTop n] with N le
    filter_upwards [degree] with p mem
    rw [Finite.toFinset_subset] at holds
    exact mul_mem_mul (affineForms_pow_mono (by grind) (by grw [le]) mem)
      (subset_span ⟨a, ⟨ha, holds (mem_insert ..)⟩, rfl⟩)
  case sum =>
    rintro _ _ - - ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    refine ⟨u + v, map_add .., ?_⟩
    filter_upwards [hu, hv] with T hu hv
    filter_upwards [hu, hv] with N hu hv
    filter_upwards [hu, hv] with p using add_mem

variable (hf : f ≠ 0)
include hf

theorem red_mul_red_inv : ∀ᶠ p in primeUltrafilter, R.red p f * R.red p f⁻¹ = 1 := by
  filter_upwards [R.hom.map_mul f f⁻¹, R.hom.map_one] with p mul one
  rw [← mul, mul_inv_cancel₀ hf, one]

/-- **A Laurent polynomial in `f` splits into a polynomial in `f` and one in `f⁻¹`.** For `f ≠ 0`,
each polynomial of degree `O(p)` in `S ∪ {f, f⁻¹}` with coefficients in `M` is the sum of one in
`S ∪ {f}` and one in `S ∪ {f⁻¹}`, both with coefficients in `M`. This is the vanishing of the Čech
`H¹` for the cover by the two open sets where `f` and where `f⁻¹` is regular. -/
theorem exists_sub_mem_internalSpan (hx : x ∈ R.internalSpan M (insert f (insert f⁻¹ S))) :
    ∃ u ∈ R.internalSpan M (insert f S), x - u ∈ R.internalSpan M (insert f⁻¹ S) := by
  -- Let a representative `y` have degree `N p` in a finite part `T`. Split it modulo each `p`.
  obtain ⟨y, rfl, large⟩ := exists_degree_le_of_mem_internalSpan hx
  obtain ⟨T, N, degree⟩ := large.exists.imp fun _ ↦ Eventually.exists
  let P (g) (p : Nat.Primes) := affineForms (R.κ p) (R.red p '' insert g (S ∩ T)) ^ ((N + N) * p) *
    span (R.κ p) (R.red p '' (M ∩ T))
  have split : ∀ᶠ p in primeUltrafilter, ∃ u ∈ P f p, ∃ v ∈ P f⁻¹ p, u + v = y p := by
    filter_upwards [degree, R.red_mul_red_inv hf] with p mem inverse
    simp only [P, image_insert_eq, add_mul]
    grw [← Submodule.mem_sup, ← Submodule.sup_mul, ← affineForms_insert_insert_pow_le_sup inverse]
    exact mul_le_mul_left (affineForms_pow_mono (by grind) le_rfl) _ mem
  -- The classes of the two parts are polynomials in `S ∪ {g}` over `M`, for `g = f` and `g = f⁻¹`.
  have bounded {g} {w : ∀ p, R.Λ p} (hw : ∀ᶠ p in primeUltrafilter, w p ∈ P g p) :
      primeUltrafilter.classOf w ∈ R.internalSpan M (insert g S) :=
    classOf_mem_internalSpan (insert_subset_insert inter_subset_left) (toFinite _)
      inter_subset_left (toFinite _) hw
  simp only [skolem, eventually_and] at split
  obtain ⟨u, hu, v, hv, sum : ∀ᶠ p in primeUltrafilter, u p + v p = y p⟩ := split
  rw [← (classOf_eq_iff (a := u + v)).2 sum]
  exact ⟨_, bounded hu, by simpa using bounded hv⟩

variable [CharZero k]

/-- **Gluing** from the two open sets where `f` and where `f⁻¹` is regular. Call `x` a *polynomial
in `X`* if modulo almost all `p` it is one in finitely many members of `X`, of degree at most a
constant times `p` (`internalRing`). Let `g : B → L` map a local ring that is unramified over
independent functions `z` onto a ring `M` that contains `f` and `S`. A polynomial in `S ∪ {f}` that
is also one in `S ∪ {f⁻¹}`, with coefficients in `M`, is a polynomial in `S` with coefficients in
`M`. -/
theorem mem_internalSpan_of_insert_of_insert_inv {B σ : Type} [CommRing B] [Algebra k B]
    [IsLocalRing B] [Algebra.EssFiniteType k B] [Fintype σ] {g : B →ₐ[k] L} {z : σ → B}
    (hz : AlgebraicIndependent k (g ∘ z))
    (hB : span B (range fun i ↦ KaehlerDifferential.D k B (z i)) = ⊤)
    (hM : range g = M) (subset : insert f S ⊆ M)
    (pos : x ∈ R.internalSpan M (insert f S)) (neg : x ∈ R.internalSpan M (insert f⁻¹ S)) :
    x ∈ R.internalSpan M S := by
  -- Take `T ∋ f, f⁻¹` and `N` that serve for both expansions `y` and `y'` of `x`.
  obtain ⟨y, rfl, large⟩ := exists_degree_le_of_mem_internalSpan pos
  obtain ⟨y', same, large'⟩ := exists_degree_le_of_mem_internalSpan neg
  obtain ⟨T, large, large', holds, holds'⟩ := (large.and <| large'.and <|
    (eventually_finset_mem_atTop f).and (eventually_finset_mem_atTop f⁻¹)).exists
  obtain ⟨N, in_f, in_inv⟩ := (large.and large').exists
  -- The polynomials of degree `O(p)` in `M ∩ T` are sums `∑ a_α^p z^α` with the `a_α` in the span
  -- of a finite set `T'`.
  classical
  have := (toFinite (S ∩ T)).fintype
  obtain ⟨T', T'_le, finite, divides⟩ := R.hom.exists_finite_affineForms_pow_le g hB
    (toFinite (M ∩ T : Set L)) (by grind) (Fintype.card (S ∩ T :) + (1 + 2 * N))
  -- Glue modulo each `p`, with the letters `S ∩ T` and the coefficients `M ∩ T ∋ f`.
  have glued : ∀ᶠ p : Nat.Primes in primeUltrafilter,
      y p ∈ affineForms (R.κ p) (R.red p '' (S ∩ T)) ^ (N * p) * span (R.κ p) (R.red p '' T') := by
    filter_upwards [in_f, in_inv, divides, R.red_mul_red_inv hf, R.isPIndependent hz,
      classOf_eq_iff.1 same] with p pos neg divides inverse independent same
    rw [same] at neg
    rw [insert_inter_of_mem ‹_ ∈ T›, image_insert_eq] at pos neg
    rw [image_eq_range _ (S ∩ T)] at pos neg ⊢
    exact mem_mul_of_mem_self_of_mem_inv independent inverse (by grind) divides pos neg
  exact classOf_mem_internalSpan inter_subset_left (toFinite _) (T'_le.trans hM.le) finite glued

/-- A function with bounded poles on the parts of `S` where `f` and where `f⁻¹` is regular has
bounded poles on `S`. -/
theorem mem_boundedPoleRing_of_insert_of_insert_inv (pos : x ∈ R.boundedPoleRing (insert f S))
    (neg : x ∈ R.boundedPoleRing (insert f⁻¹ S)) : x ∈ R.boundedPoleRing S := by
  -- Glue with coefficients in `L`, which has the coordinates `z`.
  have := R.fg
  obtain ⟨z, hz⟩ := exists_finset_isTranscendenceBasis k L
  rw [mem_boundedPoleRing_iff] at pos neg ⊢
  exact mem_internalSpan_of_insert_of_insert_inv hf (g := .id k L) hz.1
    hz.span_range_kaehlerDifferential_eq_top (by simp) (by simp) pos neg

omit hf

/-- Having bounded poles is a local condition: a function that has bounded poles on each valuation
ring that contains `S` has bounded poles on `S`. -/
theorem mem_boundedPoleRing_of_valuationSubring
    (hx : ∀ W : ValuationSubring L, S ⊆ W → x ∈ R.boundedPoleRing (W : Set L)) :
    x ∈ R.boundedPoleRing S := by
  -- A bound at `W` involves only finitely many members of `W`, so it holds on a neighbourhood.
  have cover : IsCover k S (fun U ↦ U) {U : Finset L | x ∈ R.boundedPoleRing U} := by
    intro W _ subset
    obtain ⟨T, inside, mem⟩ := exists_finite_forall_mem_boundedPoleRing fun _ : Unit ↦ hx W subset
    exact ⟨T, mem (), inside⟩
  -- Bounds glue along Laurent covers, and a bound on a member of the cover holds on smaller sets.
  exact cover.laurent_induction (Q := (x ∈ R.boundedPoleRing ·))
    (glue := fun T f ne pos neg _ ↦ mem_boundedPoleRing_of_insert_of_insert_inv ne pos neg)
    (near := fun U mem T le ↦ boundedPoleRing_mono le mem)

end Reduction

end Cartier
