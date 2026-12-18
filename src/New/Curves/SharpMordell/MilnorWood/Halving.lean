import Lib.BDivisor.HilbertFunction
import Lib.BDivisor.LogCanonical
import Lib.Cartier.Order

/-!
# Halving the canonical class by the Cartier operator

The Milnor–Wood bound (`MilnorWood.Pseudoeffective`) says that `K_Δ - ψ` is pseudo-effective, for
the log canonical class `K_Δ` of a boundary `Δ` and the Euler class `ψ` of a generically large
tower of covers `L / K` that ramify only along `Δ`. It compares two counts in dimension `n`. The
upper count
`h⁰(L, X) ≲ [L : K] vol (X - ψ / 2) / n!` is in `MilnorWood.CliffordSeveri`. This file gives the
lower count, for `L / K` Galois and a divisor `Λ` with integer coefficients off `Δ`. On a curve,
for integral `Λ`, it is `h⁰(L, Λ + K_Δ / 2) ≥ [L : K] deg Λ`, where `K_Δ / 2` stands for
`θ + Δ / 2` with a theta characteristic `θ`, by Riemann–Roch and Hurwitz's formula
`2 g_L - 2 + r = [L : K] deg K_Δ`, with `r` points above `Δ`;
for `L = K(z ^ (1 / m))` on the line `K_Δ` has degree zero. In any
dimension `K_Δ` splits into two *halves* `x` and `K_Δ - x`, in a bounded range, such that `Λ + x`
and `Λ + K_Δ - x` have on `L` in the mean at least `[L : K] vol Λ / n!` sections
(`ProjectiveModel.exists_logCanonical_halves`).

Here `K / k` is a function field with transcendence basis `z`, and `k` is algebraically closed of
characteristic zero with `#k = 𝔠`; a b-divisor is a `ℚ`-divisor on all models at once. Expand
sections of `p Λ` modulo `p` as `∑ g_a^p z^a`. If `f`, `f'` have the last coefficients `g`, `g'` at
*opposite* exponents `a`, `p - 1 - a`, then the Cartier operator, which divides pole orders by `p`,
takes `f f' dz` to `g g' dz`. So the poles of `g` and `g'` add up to at most `2 Λ + K_Δ`, by
Hurwitz's formula at each prime divisor. Take the best pair of exponents, lift the last coefficients
to `L` (`Reduction.IsLastCoeff`), and let `Λ + x` bound the poles at `a`. The last section
explains this passage from `L` down to `K`.
-/

open Filter Module Set Submodule
open scoped Cardinal

/-- Each real number `x` has a smaller one `v` so close to it that every natural number that is at
least `2 v` is at least `2 x`. -/
theorem Real.exists_lt_forall_two_mul_le_natCast (x : ℝ) :
    ∃ v < x, ∀ m : ℕ, 2 * v ≤ m → 2 * x ≤ m := by
  have gap : (⌈2 * x⌉ - 1) / 2 < x := by linarith [Int.ceil_lt_add_one (2 * x)]
  obtain ⟨v, close, below⟩ := exists_between gap
  exact ⟨v, below, fun m le ↦ Int.ceil_le (z := m).1 (Int.le_of_sub_one_lt (by rify; linarith))⟩

namespace Cartier

/-!
### Last coefficients modulo one prime

In characteristic `p` a function is a sum `f = ∑ u_a^p z^a` over the exponents `0 ≤ aᵢ < p`, and the
Cartier operator takes `f dz` to `u_a dz` for `a = (p - 1, …, p - 1)`. For `n = 1` it takes
`z^(p-1) dz` to `dz`, and `z^a dz` to `0` for `a < p - 1`. The opposite exponent `p - 1 - a` is
written `Fin.rev ∘ a`.

For a subspace `V`, the power `V ^ j` is spanned by the products of `j` members, and
`pthExpansions p V z` consists of the sums `∑ u_a^p z^a` with `u_a ∈ V`, the values of the map
`expansion κ z`. The space `affineForms κ T` is spanned by `1` and `T`.
-/

section Prime

variable {κ B B' : Type} [Field κ] [CommRing B] [CommRing B'] [Algebra κ B] [Algebra κ B']
  {p n : ℕ} [Fact p.Prime] [CharP κ p] [CharP B p] [CharP B' p] {z : Fin n → B}
  {Y : Submodule κ B} {a : Fin n → Fin p}

variable (z Y a) in
/-- The *last coefficients* of `Y` at the exponent `a`: the `u_a`, for the members `∑ u_b^p z^b` of
`Y` (all `bᵢ < p`) that have no term after `a` in the lexicographic order. They imitate the leading
coefficients of polynomials in `z` over the ring of `p`-th powers. For `n = 1` the function
`u₀^p + u₁^p z` has the last coefficient `u₁` at the exponent `1`. -/
def lastCoeffs : Submodule κ B :=
  (Y.comap (expansion κ z) ⊓ .pi {b | toLex a < toLex b} ⊥).map (.proj a)

/-- A homomorphism maps last coefficients of `Y` to last coefficients of the image of `Y`. -/
theorem map_mem_lastCoeffs (φ : B →ₐ[κ] B') {g : B} (hg : g ∈ lastCoeffs z Y a) :
    φ g ∈ lastCoeffs (φ ∘ z) (Y.map φ.toLinearMap) a := by
  obtain ⟨u, ⟨mem, later⟩, rfl⟩ := hg
  refine ⟨φ ∘ u, ⟨⟨_, mem, by simp [expansion]⟩, fun b lt ↦ ?_⟩, rfl⟩
  simpa using congrArg φ (later b lt)

/-- The product of last coefficients of `Y` and `Y'` at the opposite exponents `a` and `p - 1 - a`
is the Cartier image of a member of `Y Y'`. -/
theorem IsPIndependent.mul_mem_image_cartierOperator {Λ : Type} [Field Λ] [Algebra κ Λ] [CharP Λ p]
    {z : Fin n → Λ} (independent : IsPIndependent p z) {Y Y' : Submodule κ Λ} {g g' : Λ}
    (hg : g ∈ lastCoeffs z Y a) (hg' : g' ∈ lastCoeffs z Y' (Fin.rev ∘ a)) :
    g * g' ∈ cartierOperator p z '' (Y * Y' :) := by
  -- The operator pairs the coefficients of two factors at opposite exponents.
  obtain ⟨u, ⟨mem, later⟩, rfl⟩ := hg
  obtain ⟨u', ⟨mem', later'⟩, rfl⟩ := hg'
  let f' := expansion κ z u'
  have coeff (b : Fin n → Fin p) :
      cartierOperator p z (f' * ∏ i, z i ^ (b i : ℕ)) = u' (Fin.rev ∘ b) :=
    independent.cartierOperator_sum_mul_monomial_eq_coeff u' b
  refine ⟨expansion κ z u * f', mul_mem_mul mem mem', ?_⟩
  calc _ = ∑ b, cartierOperator p z (u b ^ p * (f' * ∏ i, z i ^ (b i : ℕ))) := by
        simp [expansion, Finset.sum_mul, mul_assoc, mul_comm f']
    _ = ∑ b, u b * u' (Fin.rev ∘ b) := by simp only [cartierOperator_pow_mul, coeff]
    _ = u a * u' (Fin.rev ∘ a) := Fintype.sum_eq_single a fun b ne ↦ ?_
  -- Passing to the opposite exponents reverses the order, so one factor comes after the last term.
  obtain ⟨i, same, lt⟩ | lt := (toLex.injective.ne ne).lt_or_gt
  · have lt : toLex (Fin.rev ∘ a) < toLex (Fin.rev ∘ b) :=
      ⟨i, fun l hl ↦ congrArg Fin.rev (same l hl).symm, Fin.rev_lt_rev.2 lt⟩
    exact mul_eq_zero_of_right _ (later' _ lt)
  · exact mul_eq_zero_of_left (later b lt) _

/-- The polynomials of degree `n (p - 1)` in `z` have the last coefficient `1` at every exponent
`a`, that of the monomial `z^a`. -/
theorem one_mem_lastCoeffs : 1 ∈ lastCoeffs z (affineForms κ (range z) ^ (n * (p - 1))) a := by
  refine ⟨Pi.single a 1, ⟨?_, fun b (lt : toLex a < _) ↦ Pi.single_eq_of_ne lt.ne' _⟩, by simp⟩
  simpa [expansion, Pi.single_apply, NeZero.ne p] using
    prod_pow_mem_affineForms_pow_card_mul mem_range_self fun i ↦ Nat.le_sub_one_of_lt (a i).2

variable [PerfectField κ] {U : Submodule κ B} [FiniteDimensional κ U] (le : Y ≤ pthExpansions p U z)
include le

/-- **Counting by last terms.** Let the members of `Y` be sums `∑ u_a^p z^a` with `u_a ∈ U` and all
`aᵢ < p`. Then the last coefficients in `U` have total dimension at least `dim Y`. -/
theorem finrank_le_sum_finrank_lastCoeffs :
    finrank κ Y ≤ ∑ a : Fin n → Fin p, finrank κ ↥(U ⊓ lastCoeffs z Y a) := by
  -- The vectors of coefficients of the members of `Y` form a space `P` that maps onto `Y`.
  let e := (expansion (p := p) κ z).comp (U.subtype.compLeft _)
  let P := Y.comap e
  have onto : P.map e = Y := map_comap_eq_self le
  -- Project the coefficients onto the spaces `G a` of last coefficients. This map `φ` is injective:
  -- if it kills `u`, then from the last exponent down each `u a` lies in `G a`, so it is zero.
  let G (a : Fin n → Fin p) := U ⊓ lastCoeffs z Y a
  choose π fixes using fun a ↦ (G a).subtype.exists_leftInverse_of_injective (ker_subtype _)
  let φ := LinearMap.pi fun a ↦ π a ∘ₗ U.subtype ∘ₗ .proj a ∘ₗ P.subtype
  have injective : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun u killed ↦ by
    ext (a : Lex _)
    induction a using WellFoundedGT.induction with | _ a later
    have last : ↑(u.1 a) ∈ G a := ⟨(u.1 a).2, (u.1 ·), ⟨u.2, later⟩, rfl⟩
    have fixed : π a (u.1 a) = ⟨u.1 a, last⟩ := congr($(fixes a) ⟨_, last⟩)
    exact (mk_eq_zero _ last).1 (fixed.symm.trans (congrFun killed a))
  calc finrank κ Y ≤ finrank κ P := by
        simpa [finrank_eq_spanFinrank_of_free, spanFinrank_top, onto] using
          spanFinrank_map_le_of_fg e (p := P) .of_finite
    _ ≤ finrank κ (∀ a, G a) := φ.finrank_le_finrank_of_injective injective
    _ = _ := finrank_pi_fintype ..

/-- Let the members of `Y` be sums `∑ u_a^p z^a` with `u_a ∈ U` and all `aᵢ < p`, and let
`dim Y ≥ w pⁿ`. At some pair of opposite exponents the spaces of last coefficients in `U` have mean
dimension at least `w`. -/
theorem exists_two_mul_le_finrank_lastCoeffs_add {w : ℝ} (many : w * p ^ n ≤ finrank κ Y) :
    ∃ a : Fin n → Fin p, 2 * w ≤
      finrank κ ↥(U ⊓ lastCoeffs z Y a) + finrank κ ↥(U ⊓ lastCoeffs z Y (Fin.rev ∘ a)) := by
  let d (a : Fin n → Fin p) : ℝ := finrank κ ↥(U ⊓ lastCoeffs z Y a)
  let ρ : Equiv.Perm (Fin n → Fin p) := .arrowCongr (.refl _) Fin.revPerm
  have total : ∑ _ : Fin n → Fin p, w ≤ ∑ a, d a := by
    grw [finrank_le_sum_finrank_lastCoeffs le] at many
    simpa [mul_comm] using many
  have mean : ∑ _ : Fin n → Fin p, 2 * w ≤ ∑ a, (d a + d (ρ a)) := by
    grw [← Finset.mul_sum, total, Finset.sum_add_distrib, Equiv.sum_comp ρ d, two_mul]
  exact (Finset.exists_le_of_sum_le Finset.univ_nonempty mean).imp fun _ ↦ And.right

end Prime

/-!
### Last coefficients in characteristic zero

A `Reduction` `R` of `L` takes the place of spreading out a variety over a finitely generated ring
and passing to its fibres modulo `p`, as `ℚ(z)` reduces to `𝔽_p(z)` away from the denominators. It
consists of maps `R.red p` from `L` to fields of characteristic `p`, with the constants `R.κ p`,
that respect any given sum or product for *almost all* `p`, that is, along the fixed ultrafilter
`primeUltrafilter`. The field `k` *maps onto the ultraproduct* if every family of constants modulo
the primes is, for almost all `p`, the reduction of one constant in `k`; this is how coefficients
modulo `p` lift. A subspace `V` *reduces to* spaces `V' p` (`IsAlmostAlgHom.Reduces`) if it is
spanned by a finite set whose reductions span `V' p` for almost all `p`.

Only finitely many functions can be reduced at once, while the sections of `p X` change with `p`. So
we fix a finite set of sections of a divisor near `t X`. Almost all primes have the form
`p = t j + 1`, and modulo `p` we use the products of `j` of these sections. Their poles are about
`p X`, which the Cartier operator divides by `p`.
-/

namespace Reduction

open FunctionField CartierBDivisor

variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L]
  (R : Reduction k L) {n : ℕ} {y : Fin n → L}

variable (y) in
/-- The function `g` of `L` is a *last coefficient for* `X` at the exponents `a p`. Informally,
modulo almost all `p` it is the coefficient `u_a` of a section `∑ u_b^p y^b` of `p X - n (y)` that
ends at `b = a p` (`lastCoeffs`); here `(y)` is the divisor of poles of `y`. Such functions play the
part of sections of `X` plus half the log canonical divisor (`IsLastCoeff.neg_ord_sub_ord_lt`).
Precisely: `t > 0` is a fixed integer, and `p = t j + 1`. Some space `V` of common sections of `t X`
and `(t + 1) X - n (y)`, so that `V ^ j` consists of sections of `p X - n (y)`, reduces to spaces
`V' p` (`Reduces`), and `g` reduces to a last coefficient of `V' p ^ j`. -/
def IsLastCoeff (t : ℕ) (X : CartierBDivisor k L) (a : ∀ p : Nat.Primes, Fin n → Fin p) (g : L) :
    Prop :=
  ∃ V ≤ (t • X).sections ⊓ ((t + 1) • X - n • poleDivisor k y).sections,
    ∃ V', R.hom.Reduces V V' ∧ ∀ᶠ p in primeUltrafilter,
      R.red p g ∈ lastCoeffs (R.red p ∘ y) (V' p ^ ((p - 1 : ℕ) / t)) (a p)

variable {t : ℕ} {X X' : CartierBDivisor k L} {a : ∀ p : Nat.Primes, Fin n → Fin p}

omit [CharZero k] in
/-- The function `1` is a last coefficient (`IsLastCoeff`) for `n` times the divisor of poles of
`y`, at any family `a` of exponents. -/
theorem isLastCoeff_one (ht : 0 < t) : R.IsLastCoeff y t (n • poleDivisor k y) a 1 := by
  -- Let `V` consist of the polynomials of degree `n t` in `y`.
  refine ⟨affineForms k (range y) ^ (n * t), ?_, _,
    (R.hom.reduces_affineForms (finite_range y)).pow (n * t), ?_⟩
  · -- Both divisors equal `n t (y)`.
    rw [succ_nsmul, add_sub_cancel_right, inf_idem, ← mul_nsmul]
    exact affineForms_pow_le_sections (n * t)
  -- Then `V' p ^ j` consists of those of degree `n t j = n (p - 1)` in the reduction of `y`.
  filter_upwards [R.hom.map_one, eventually_eq_mul_div_add_one ht] with p one eq
  have degree : n * t * ((p - 1 : ℕ) / t) = n * (p - 1) := by
    rw [mul_assoc, Nat.eq_sub_of_add_eq eq.symm]
  rw [one, ← pow_mul, degree, ← range_comp]
  exact one_mem_lastCoeffs

variable {R} in
/-- **The poles of two opposite last coefficients.** Let `g` and `g'` be nonzero last coefficients
for `X` and `X'` at the opposite exponents `a` and `p - 1 - a`. Then their poles at a prime divisor
`O` add up to less than `X + X' + ord dy + 1` there. -/
theorem IsLastCoeff.neg_ord_sub_ord_lt [IsAlgClosed k] (hy : IsTranscendenceBasis k y)
    (ht : 0 < t) {g g' : L}
    (hg : R.IsLastCoeff y t X a g) (hg' : R.IsLastCoeff y t X' (Fin.rev ∘ a ·) g')
    (ne : g ≠ 0) (ne' : g' ≠ 0) {O : ValuationSubring L} (hO : IsDivisorial k O) :
    -ord O g - ord O g' <
      X (O.realValuation k) + X' (O.realValuation k) + (canonicalOrder k y O + 1) := by
  -- The product is the Cartier image of a member of `(V V') ^ j`.
  obtain ⟨U, U_le, V, hV, last⟩ := hg
  obtain ⟨U', U'_le, V', hV', last'⟩ := hg'
  let j (p : Nat.Primes) := (p - 1 : ℕ) / t
  have image : ∀ᶠ p : Nat.Primes in primeUltrafilter,
      R.red p (g * g') ∈ cartierOperator p (R.red p ∘ y) '' ((V p * V' p) ^ j p :) := by
    filter_upwards [last, last', R.hom.map_mul g g', R.isPIndependent hy.1]
      with p last last' product independent
    rw [product, mul_pow]
    exact independent.mul_mem_image_cartierOperator last last'
  -- Let `x` be the coefficient of `X + X'` at `O`. There `U U'` has poles at most `t x`, and at
  -- most `(t + 1) x` less the pole of `dy`, which is bounded by `2 n (y)`.
  set u := O.realValuation k
  set x := X u + X' u
  have poles {A A' : CartierBDivisor k L} (le : U ≤ A.sections) (le' : U' ≤ A'.sections) {f}
      (hf : f ∈ U * U') (ne : f ≠ 0) : -ord O f ≤ A u + A' u :=
    (realValuation_le_exp_iff hO.isOver).1
      (mul_le.2 (fun _ hf _ hf' ↦ mul_mem_sections (le hf) (le' hf')) hf u) ne
  have dy_poles : -canonicalOrder k y O ≤ 2 * n * poleDivisor k y u :=
    have := R.fg
    neg_canonicalOrder_le_mul_coeff hy hO
  -- So for a product `f` of `j ≥ 1` factors the pole of `f dy` is at most `(t j + 1) x = p x`. The
  -- Cartier operator divides this pole by `p`.
  have pole : -ord O (g * g') ≤ canonicalOrder k y O + ⌈x⌉ := by
    refine R.neg_ord_le_of_mem_image_cartierOperator ht (hV.mul hV') hy hO
      (fun f hf ne ↦ ?_) image (mul_ne_zero ne ne')
    -- The two bounds for `f ∈ U U'` add those of `IsLastCoeff` for `U` and `U'`.
    show -ord O f ≤ t * ⌈x⌉ ∧ -ord O f ≤ canonicalOrder k y O + (t + 1) * ⌈x⌉
    have first : -ord O f ≤ t * x := by
      simpa [x, mul_add] using poles (U_le.trans inf_le_left) (U'_le.trans inf_le_left) hf ne
    have second : -ord O f ≤ (t + 1) * x - 2 * n * poleDivisor k y u := by
      convert poles (U_le.trans inf_le_right) (U'_le.trans inf_le_right) hf ne using 1
      simp only [x, CartierBDivisor.sub_apply, nsmul_apply, Nat.cast_succ]
      ring
    rify
    grw [← Int.le_ceil x]
    exact ⟨first, by linarith [second, dy_poles]⟩
  -- Rounding up adds less than `1`.
  simp only [Valuation.ord_mul _ ne ne', neg_add'] at pole
  calc (-ord O g - ord O g' : ℝ) ≤ canonicalOrder k y O + ⌈x⌉ := mod_cast pole
    _ < x + (canonicalOrder k y O + 1) := by linarith [Int.ceil_lt_add_one x]

/-- **Fujita's bound modulo `p`.** Let `v < vol X`. For each b-divisor `E` there are `t > 0` and
finitely many sections of `(t + 1) X - E` such that, for almost all `p`, the products of
`(p - 1) / t` of their reductions span a space of dimension at least `v pⁿ / n!`. -/
theorem exists_mul_pow_le_finrank_span_pow [IsAlgClosed k] [HasDimension k L n]
    {v : ℝ} (lt : v < X.volume) (E : CartierBDivisor k L) :
    ∃ t > 0, ∃ T ⊆ (((t + 1) • X - E).sections : Set L), T.Finite ∧
      ∀ᶠ p : Nat.Primes in primeUltrafilter, v / n.factorial * (p : ℕ) ^ n ≤
        finrank (R.κ p) ↥(span (R.κ p) (R.red p '' T) ^ ((p - 1 : ℕ) / t)) := by
  -- Take a transcendence basis `y` that stays independent modulo almost all `p`.
  obtain ⟨ι, _, y, hy, separating⟩ := R.exists_isSeparable
  obtain ⟨e⟩ : Nonempty (Fin n ≃ ι) :=
    Cardinal.eq.1 (by simp [hy.cardinalMk_eq_trdeg, HasDimension.trdeg_eq])
  have := Fintype.ofFinite ι
  -- Some `Y t = (t + 1) X - E - n (y)` has more than `v (t + 1)ⁿ / n!` sections. A basis `f` of
  -- them stays independent, and its products with polynomials of degree `n` in `y` are sections of
  -- `(t + 1) X - E`.
  let Y (t : ℕ) := (t + 1) • X + (-E - n • poleDivisor k y)
  have limit : Tendsto (fun t ↦ (n.factorial * (Y t).ell / (t + 1 : ℕ) ^ n : ℝ)) atTop
      (nhds X.volume) := (tendsto_volume ..).comp (tendsto_add_atTop_nat 1)
  obtain ⟨t, ht, many⟩ : ∃ t > 0, v < n.factorial * (Y t).ell / (t + 1 : ℕ) ^ n :=
    ((eventually_gt_atTop 0).and (limit.eventually_const_lt lt)).exists
  have h := R.hom
  obtain ⟨f, -, f_spans, hf⟩ := exists_fun_fin_finrank_span_eq k ((Y t).sections : Set L)
  have basis : ∀ᶠ p in primeUltrafilter, LinearIndependent (R.κ p) (R.red p ∘ f) := by
    -- If one member reduced into the span of the others, it would lie in their span.
    simp only [linearIndependent_iff_notMem_span, eventually_all, image_comp] at hf ⊢
    exact fun i ↦ Ultrafilter.eventually_not.2 fun mem ↦ hf i
      (R.mem_span_of_red_mem_span (toFinite _) mem)
  let W (p) := span (R.κ p) (range (R.red p ∘ f))
  let H (p) := affineForms (R.κ p) (range (R.red p ∘ y))
  obtain ⟨T, hT, spans, reduced⟩ :
      h.Reduces (span k (range f) * affineForms k (range y) ^ n) fun p ↦ W p * H p ^ n := by
    simpa only [← range_comp] using
      (h.reduces_span (finite_range f)).mul ((h.reduces_affineForms (finite_range y)).pow n)
  have products_le : span k (range f) * affineForms k (range y) ^ n ≤
      ((t + 1) • X - E).sections :=
    calc _ ≤ (Y t).sections * (n • poleDivisor k y).sections := by
          grw [f_spans, span_eq, affineForms_pow_le_sections]
      _ ≤ (Y t + n • poleDivisor k y).sections := mul_le.2 fun _ hf _ ↦ mul_mem_sections hf
      _ = _ := by rw [show Y t + n • poleDivisor k y = (t + 1) • X - E by module]
  refine ⟨t, ht, T, span_le.1 (spans.ge.trans products_le), hT, ?_⟩
  -- Modulo `p = t j + 1` the products of `j` factors span at least `jⁿ h⁰(Y t)` dimensions.
  filter_upwards [basis, reduced, separating, eventually_eq_mul_div_add_one ht]
    with p basis reduced ⟨independent, _⟩ eq
  set j := (p - 1 : ℕ) / t
  have ⟨ne, p_le⟩ : j ≠ 0 ∧ p ≤ (t + 1) * j := by grind [p.2.one_lt]
  have : FiniteDimensional (R.κ p) (W p) := .span_of_finite _ (finite_range _)
  have dim_eq : finrank (R.κ p) (W p) = (Y t).ell := by
    rw [finrank_span_eq_card basis, Fintype.card_fin, span_eq, ell]
  have fujita : j ^ n * finrank (R.κ p) (W p) ≤ finrank (R.κ p) ↥((W p * H p ^ n) ^ j) :=
    pow_mul_finrank_le_of_algebraicIndependent ne (independent.comp e e.injective)
      one_mem_affineForms (fun i ↦ mem_affineForms (mem_range_self (e i))) _
  calc v / n.factorial * (p : ℕ) ^ n
    _ ≤ n.factorial * (Y t).ell / (t + 1 : ℕ) ^ n / n.factorial * ((t + 1) * j : ℕ) ^ n := by
      grw [many, ← p_le]
    _ = (j ^ n * finrank (R.κ p) (W p) : ℕ) := by
      push_cast [dim_eq, mul_pow]
      field
    _ ≤ finrank (R.κ p) ↥(span (R.κ p) (R.red p '' T) ^ j) := by grw [fujita, reduced]

/-- **Many last coefficients in characteristic zero.** Choose for each prime `p` an exponent
`a p ∈ [0, p)ⁿ`. For each such family `a` there is a subspace `W a` of `L` whose conjugates are last
coefficients for `X` at `a` (`IsLastCoeff`): modulo `p` they are the coefficients of `z ^ a p` in
sections of `p X` that have no lexicographically later term. These sections are sums of products of
sections of `t X`, for one integer `t`. For some `a` the spaces at `a` and at the opposite exponents
`p - 1 - a` have mean dimension at least `[L : K] vol X / n!`. The hypothesis `onto` lets constants
lift from characteristic `p`. -/
theorem exists_forall_isLastCoeff [IsAlgClosed k] [HasDimension k K n] {z : Fin n → K}
    (onto : Function.Surjective R.constHom)
    (hz : IsTranscendenceBasis k (algebraMap K L ∘ z)) (X : CartierBDivisor k K) :
    ∃ t > 0, ∃ W : (∀ p : Nat.Primes, Fin n → Fin p) → Submodule k L,
      (∃ a, 2 * (finrank K L * X.volume) ≤
        n.factorial * (finrank k (W a) + finrank k (W (Fin.rev ∘ a ·)))) ∧
      ∀ a (σ : L →ₐ[K] L), ∀ g ∈ W a,
        R.IsLastCoeff (algebraMap K L ∘ z) t (pullback k L X) a (σ g) := by
  -- Dimensions are integers, so it is enough to reach a number `v` just below the volume on `L`.
  have : HasDimension k L n := .of_finite K L
  obtain ⟨v, below, enough⟩ := Real.exists_lt_forall_two_mul_le_natCast (pullback k L X).volume
  -- Fujita's bound gives sections `T` with at least `w pⁿ` independent products modulo `p`.
  let E := X ⊔ n • poleDivisor k z
  obtain ⟨t, ht, T, T_le, hT, many⟩ :=
    R.exists_mul_pow_le_finrank_span_pow below (pullback k L E)
  rw [← map_nsmul, ← map_sub] at T_le
  set w := v / n.factorial
  -- Reduce all conjugates at once, by a map `ρ` to vectors. Let `F p` be the span of the products
  -- of `j p` members of `ρ p '' T`.
  let y := algebraMap K L ∘ z
  let j (p : Nat.Primes) := (p - 1 : ℕ) / t
  let ρ (p a) (σ : L →ₐ[K] L) := R.red p (σ a)
  have hρ : IsAlmostAlgHom R.constHom ρ :=
    .pi fun σ : L →ₐ[K] L ↦ R.hom.comp_algHom (σ.restrictScalars k)
  let F (p) := span (R.κ p) (ρ p '' T) ^ j p
  -- Members of `F p` have their coefficients in the span of the reductions of one finite set `S`.
  obtain ⟨S, hS, expansions⟩ : ∃ S : Set L, S.Finite ∧ ∀ᶠ p : Nat.Primes in primeUltrafilter,
      F p ≤ pthExpansions p (span (R.κ p) (ρ p '' S)) (ρ p ∘ y) := by
    obtain ⟨S, -, hS, divides⟩ := hρ.exists_finite_affineForms_pow_le (.id k L)
      hz.span_range_kaehlerDifferential_eq_top hT (by simp) 1
    refine ⟨S, hS, divides.mono fun p divides ↦ .trans ?_ divides⟩
    exact pow_le_pow (span_mono (subset_insert ..)) (one_le.2 one_mem_affineForms)
      ((Nat.div_le_self ..).trans (by omega))
  -- The entries at `σ` of the vectors in `F p` form the span of the products for `σ T`.
  let φ (σ p) := Pi.evalAlgHom (R.κ p) (fun _ : L →ₐ[K] L ↦ R.Λ p) σ
  have entries (σ p) : (F p).map (φ σ p).toLinearMap = span (R.κ p) (R.red p '' σ '' T) ^ j p := by
    simp [F, φ, ρ, Submodule.map_pow, map_span, image_image]
  -- Find the best exponents `a p` for the spaces `U p a` of last coefficients.
  let U (p : Nat.Primes) (a : Fin n → Fin p) :=
    span (R.κ p) (ρ p '' S) ⊓ lastCoeffs (ρ p ∘ y) (F p) a
  have best : ∀ᶠ p in primeUltrafilter,
      ∃ a, 2 * w ≤ finrank (R.κ p) (U p a) + finrank (R.κ p) (U p (Fin.rev ∘ a)) := by
    filter_upwards [expansions, many] with p expansions many
    have : FiniteDimensional (R.κ p) (span (R.κ p) (ρ p '' S)) := .span_of_finite _ (hS.image _)
    have : FiniteDimensional (R.κ p) (F p) := .of_fg ((fg_span (hT.image _)).pow _)
    refine exists_two_mul_le_finrank_lastCoeffs_add expansions ?_
    calc w * (p : ℕ) ^ n ≤ finrank (R.κ p) ((F p).map (φ (.id K L) p).toLinearMap) := by
          rwa [entries, AlgHom.coe_id, image_id]
      _ ≤ finrank (R.κ p) (F p) := mod_cast finrank_map_le ..
  obtain ⟨a, best⟩ := skolem.1 best
  -- Lift the spaces `U p (b p)` to a space `W b`, as `k` maps onto the ultraproduct. No dimension
  -- is lost.
  have lifts (b : ∀ p : Nat.Primes, Fin n → Fin p) : ∃ W, hρ.Reduces W fun p ↦ U p (b p) :=
    hρ.exists_reduces_of_le_span onto hS fun _ ↦ inf_le_left
  choose W reduces using lifts
  have large : 2 * v ≤ (n.factorial * (finrank k (W a) + finrank k (W (Fin.rev ∘ a ·))) : ℕ) := by
    obtain ⟨p, best, first, second⟩ :=
      (best.and ((reduces a).finrank_le.and (reduces (Fin.rev ∘ a ·)).finrank_le)).exists
    push_cast
    grw [← div_le_iff₀' (by positivity), mul_div_assoc, best, first, second]
  refine ⟨t, ht, W, ⟨a, by simpa [volume_pullback] using enough _ large⟩, fun b σ g hg ↦ ?_⟩
  -- The conjugates of `T` are sections of `(t + 1) X - A` for `A = X` and `A = n (z)`. The entry at
  -- `σ` of a last coefficient of `F p` is a last coefficient of the span of their products.
  have conjugates {A} (le : A ≤ E) :
      span k (σ '' T) ≤ ((t + 1) • pullback k L X - pullback k L A).sections := by
    rw [← map_nsmul, ← map_sub, span_le, image_subset_iff]
    exact fun f hf ↦ sections_mono (pullback_mono (sub_le_sub_left le _))
      (map_mem_sections_pullback σ (T_le hf))
  refine ⟨_, le_inf ?_ ?_, _, R.hom.reduces_span (hT.image σ), ?_⟩
  · simpa [succ_nsmul] using conjugates le_sup_left
  · simpa using conjugates le_sup_right
  filter_upwards [(reduces b).eventually_mem hg] with p mem
  have last : ρ p g ∈ lastCoeffs (ρ p ∘ y) (F p) (b p) := mem.2
  simpa [entries, Function.comp_def, φ, ρ, y] using map_mem_lastCoeffs (φ σ p) last

end Reduction

end Cartier

/-!
### The main theorem

The divisor `K_Δ = div (dz) + Δ` need not be a b-divisor, so we work on a projective model `M`, with
the prime divisors `M.primes`. The *trace* `M.trace X` is the Weil divisor formed by the
coefficients of the b-divisor `X` at these primes; it has the volume `M.volume X` and the sections
of the b-divisor `M.hull X`. The group `M.integralOff Δ` consists of the real Weil divisors that
have coefficients in `ℤ`, the subring `⊥` of `ℝ`, outside `Δ`.

Above each prime `O` of `M` fix one prime `O'` of `L`, with the ramification index `e`. The primes
above `O` are conjugate, and all conjugates of the lifted functions are last coefficients. So a
bound for the poles at `O'` makes these functions sections of a divisor pulled back from `M`. At
`O'` the poles of `g` and `g'` add up to less than `2 e Λ + ord dz + 1`
(`IsLastCoeff.neg_ord_sub_ord_lt`), and Hurwitz's bound is
`ord_{O'} dz + 1 ≤ e (ord_O dz + 1)`. Divide by `e`: beyond `2 Λ` the poles add up to less than
`ord_O dz + 1`. On `Δ` this is the coefficient of `K_Δ`. Off `Δ` one has `e = 1` and all numbers are
integers, so the sum is at most `ord_O dz`, again that coefficient.
-/

namespace FunctionField.ProjectiveModel

open Cartier CartierBDivisor

variable {k K L : Type} [Field k] [CharZero k] [IsAlgClosed k] [card : Fact (#k = 𝔠)] [Field K]
  [Algebra k K] {n : ℕ} [HasDimension k K n] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L] {M : ProjectiveModel k K}
  {z : Fin n → K} {Δ : Set (ValuationSubring K)}
  {κ Λ : CartierBDivisor k K}

/-- **Many sections on a cover, for two parts of the log canonical divisor.** On a projective model
of dimension `n` let the log canonical divisor `K_Δ = div (dz) + Δ` be the trace of `κ`. Let the
divisor `Λ` have integer coefficients off `Δ`, and let the Galois extension `L / K` be unramified
off `Δ`. Then `K_Δ` splits into two real Weil divisors `x` and `K_Δ - x`, its *halves* (in general
unequal), such that `2 [L : K] vol Λ ≤ n! (h⁰(L, Λ + s) + h⁰(L, Λ + s'))` for all `s ≥ x` and
`s' ≥ K_Δ - x`. The divisor `x` is integral off `Δ` and lies between `-Z` and `K_Δ + Z`, where `Z`
is `n` times the divisor of poles of `z`; so after rounding it takes finitely many values, whatever
`Λ` and `L` are. With `#k = 𝔠` the field `k` is an ultraproduct of fields of characteristic `p`. -/
theorem exists_logCanonical_halves (hz : IsTranscendenceBasis k z)
    (hκ : ∀ O, M.trace κ O = logCanonicalOrder k z Δ O)
    (unramified : ∀ O : M.primes, O.1 ∉ Δ →
      ∃ O' : ValuationSubring L, HasRamificationIndex O' O.1 1)
    (integral : M.trace Λ ∈ M.integralOff Δ) :
    letI Z := n • poleDivisor k z
    ∃ x ∈ Icc (M.trace (-Z)) (M.trace (κ + Z)), x ∈ M.integralOff Δ ∧
      ∀ s s', x ≤ M.trace s → M.trace κ - x ≤ M.trace s' →
        2 * (finrank K L * M.volume Λ) ≤ n.factorial *
          ((pullback k L (M.hull (Λ + s))).ell + (pullback k L (M.hull (Λ + s'))).ell) := by
  -- Reduce `L` modulo the primes, over constants whose ultraproduct is `k`. The spaces `W a` and
  -- `W a'` of last coefficients for `Λ` are large.
  have hz' : IsTranscendenceBasis k (algebraMap K L ∘ z) := hz.algebraMap_comp
  have : HasDimension k L n := .of_finite K L
  obtain ⟨c, onto⟩ := exists_reductionOfConstants_onto k card.out
  obtain ⟨R, rfl, -⟩ := exists_reduction c inferInstance hz'
  obtain ⟨t, ht, W, ⟨a, large⟩, last⟩ := R.exists_forall_isLastCoeff onto hz' (M.hull Λ)
  set a' := (Fin.rev ∘ a ·)
  change 2 * (finrank K L * M.volume Λ) ≤ n.factorial * (finrank k (W a) + finrank k (W a'))
    at large
  -- Above each prime `O` fix a prime `O' O` of `L`, with ramification index `e O = 1` if `O ∉ Δ`.
  have extension (O : M.primes) : ∃ (O' : ValuationSubring L) (e : ℕ),
      HasRamificationIndex O' O.1 e ∧ (O.1 ∉ Δ → e = 1) := by
    by_cases on : O.1 ∈ Δ
    · simpa [on] using (M.isDivisorial O).exists_hasRamificationIndex
    · simpa [on] using unramified O on
  choose O' e above e_eq using extension
  -- Let `poles b O` consist of the poles there, divided by `e O` and beyond `X`, of the last
  -- coefficients for `X` at `b`.
  let poles (b O) : Set ℝ := {y | ∃ X, M.trace X ∈ M.integralOff Δ ∧ ∃ g ≠ 0,
    R.IsLastCoeff (algebraMap K L ∘ z) t (pullback k L X) b g ∧
      y = -ord (O' O) g / e O - M.trace X O}
  have poles_subset (b O) (off : O.1 ∉ Δ) : poles b O ⊆ (⊥ : Subring ℝ) := by
    rintro _ ⟨X, hX, g, -, -, rfl⟩
    exact sub_mem (by simp [e_eq O off]) (hX O off)
  -- The function `1` is a last coefficient for `Z`, so `-Z` is such a pole.
  set Z := n • poleDivisor k z
  have neg_mem (b O) : M.trace (-Z) O ∈ poles b O := by
    have Z_mem : M.trace Z ∈ M.integralOff Δ :=
      map_nsmul M.trace .. ▸ nsmul_mem (M.hyperplaneDivisor_mem_integralOff _) n
    have one : R.IsLastCoeff (algebraMap K L ∘ z) t (pullback k L Z) b 1 := by
      simpa only [Z, map_nsmul, pullback_poleDivisor] using R.isLastCoeff_one ht
    exact ⟨Z, Z_mem, 1, one_ne_zero, one, by simp⟩
  -- If `s` bounds the poles at `b`, all conjugates of `g ∈ W b` have poles at most `Λ + s`.
  have sections {b s} (le : ∀ O, ∀ y ∈ poles b O, y ≤ M.trace s O) :
      W b ≤ (pullback k L (M.hull (Λ + s))).sections := fun g hg ↦ by
    obtain rfl | ne := eq_or_ne g 0
    · exact zero_mem _
    refine M.mem_sections_pullback_hull above fun O σ ↦ ?_
    have pole_mem : -ord (O' O) (σ g) / e O - M.trace Λ O ∈ poles b O :=
      ⟨M.hull Λ, by simpa, σ g, by simpa, last b σ g hg, by simp⟩
    simpa [add_comm] using le O _ pole_mem
  -- Two poles at opposite exponents add up to at most the coefficient of `K_Δ`: use the bound on
  -- `L` and Riemann–Hurwitz.
  have le_sub {O y y'} (hy : y ∈ poles a O) (hy' : y' ∈ poles a' O) : y ≤ M.trace κ O - y' := by
    rw [le_sub_iff_add_le, hκ]
    refine le_logCanonicalOrder_of_lt ?_ fun off ↦
      add_mem (poles_subset a O off hy) (poles_subset a' O off hy')
    obtain ⟨X, -, g, ne, hg, rfl⟩ := hy
    obtain ⟨X', -, g', ne', hg', rfl⟩ := hy'
    have hO' : IsDivisorial k (O' O) := (M.isDivisorial O).of_liesOver (above O).liesOver
    have on_cover : -ord (O' O) g - ord (O' O) g' < e O * M.trace X O + e O * M.trace X' O +
        (canonicalOrder k (algebraMap K L ∘ z) (O' O) + 1) := by
      simpa only [pullback_realValuation hO'.isOver (M.isDivisorial O).isOver (above O).ord_eq]
        using! hg.neg_ord_sub_ord_lt hz' ht hg' ne ne' hO'
    have hurwitz : (canonicalOrder k (algebraMap K L ∘ z) (O' O) + 1 : ℝ) ≤
        e O * (canonicalOrder k z O + 1) :=
      mod_cast canonicalOrder_add_one_le hz (M.isDivisorial O) (above O)
    have pos : (0 : ℝ) < e O := mod_cast (above O).pos
    -- Add the two bounds and divide by `e O`.
    show -ord (O' O) g / e O - M.trace X O + (-ord (O' O) g' / e O - M.trace X' O) <
      canonicalOrder k z O + 1
    field_simp
    linarith
  -- Let `x O` be the supremum of `poles a O`. Then `K_Δ - x` bounds the poles at `a'`.
  have bounded (O) : BddAbove (poles a O) := ⟨_, fun _ hy ↦ le_sub hy (neg_mem a' O)⟩
  choose x (sup : ∀ O, IsLUB (poles a O) (x O)) using fun O ↦
    Real.exists_isLUB ⟨_, neg_mem a O⟩ (bounded O)
  have x_le {O y'} (hy' : y' ∈ poles a' O) : x O ≤ M.trace κ O - y' :=
    (sup O).2 fun _ hy ↦ le_sub hy hy'
  have lower : M.trace (-Z) ≤ x := fun O ↦ (sup O).1 (neg_mem a O)
  have upper : x ≤ M.trace (κ + Z) := fun O ↦ by simpa using x_le (neg_mem a' O)
  -- Off `Δ` the supremum is an integer, as the integers are closed in `ℝ`.
  have x_mem : x ∈ M.integralOff Δ := fun O off ↦
    closure_minimal (poles_subset a O off) Real.isClosed_range_intCast
      ((sup O).mem_closure ⟨_, neg_mem a O⟩)
  refine ⟨x, ⟨lower, upper⟩, x_mem, fun s s' first second ↦ ?_⟩
  -- So `W a` consists of sections of `Λ + s`, and `W a'` of sections of `Λ + s'`.
  have le : W a ≤ (pullback k L (M.hull (Λ + s))).sections :=
    sections fun O _ hy ↦ ((sup O).1 hy).trans (first O)
  have le' : W a' ≤ (pullback k L (M.hull (Λ + s'))).sections :=
    sections fun O _ hy' ↦ (le_sub_comm.1 (x_le hy')).trans (second O)
  grw [large, Submodule.finrank_mono le, Submodule.finrank_mono le', ell, ell]

end FunctionField.ProjectiveModel
